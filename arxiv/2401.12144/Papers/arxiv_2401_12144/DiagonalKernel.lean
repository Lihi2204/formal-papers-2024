module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2401_12144.Multishift
public import Papers.arxiv_2401_12144.PochhammerAsymptotics

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Diagonal Operator-Valued Kernels and Power Series Evaluation

Inverse positive square root weights $B_\alpha = C_\alpha^{-1/2}$, pointwise evaluation of
weighted formal power series on open domains $\Omega \subseteq \mathbb{C}^d$, the open Euclidean
unit ball $\mathbb{B}_d$ with its $\mathcal{U}(d)$-action, convergent diagonal operator-valued
kernels $\kappa(z, w) = \sum_{\alpha \in \mathbb{N}^d} C_\alpha z^\alpha \bar{w}^\alpha$, and
analyticity and coefficient uniqueness on $\Omega$, supporting Section 3 of Ghara–Kumar–Trivedi
(`arXiv:2401.12144v1`).

## Main declarations

* **Inverse positive square root weights and formal series evaluation (`InnerProductSpace`)**:
  - `InnerProductSpace.invSqrtWeights`, `InnerProductSpace.isPositive_invSqrtWeights`,
    `InnerProductSpace.isSelfAdjoint_invSqrtWeights`,
    `InnerProductSpace.invSqrtWeights_comp_self`,
    `InnerProductSpace.adjoint_invSqrtWeights_comp_self`,
    `InnerProductSpace.gramOp_invSqrtWeights`, `InnerProductSpace.coe_invSqrtWeights_symm`:
    operator weights $B_\alpha = C_\alpha^{-1/2}$ associated with positive invertible operators
    $C_\alpha$ via the continuous functional calculus square root `CFC.sqrt`.
  - `InnerProductSpace.evalPowerSeries`, `InnerProductSpace.evalPowerSeries_def`,
    `InnerProductSpace.evalPowerSeries_zero`, `InnerProductSpace.evalPowerSeries_monomial`:
    pointwise evaluation $\sum_{\alpha \in \mathbb{N}^d} z^\alpha f_\alpha$ of weighted formal power
    series on $\mathbb{C}^d$.
  - `InnerProductSpace.unitBall`, `InnerProductSpace.unitBall_def`,
    `InnerProductSpace.isOpen_unitBall`, `InnerProductSpace.zero_mem_unitBall`,
    `InnerProductSpace.isConnected_unitBall`, `InnerProductSpace.unitaryBallAct`:
    the open Euclidean unit ball $\mathbb{B}_d \subseteq \mathbb{C}^d$ and the action of the
    unitary group $\mathcal{U}(d)$.
* **Diagonal operator-valued kernels and power-series analysis (`RKHS`)**:
  - `RKHS.IsConvergentDiagonalKernel`, `RKHS.diagonalKernel`, `RKHS.isHermitian_diagonalKernel`,
    `RKHS.posSemidef_diagonalKernel`: convergent diagonal operator-valued kernels
    $\kappa(z, w) = \sum_{\alpha \in \mathbb{N}^d} C_\alpha z^\alpha \bar{w}^\alpha$ and positive
    semidefiniteness.
  - `RKHS.summable_evalPowerSeries`, `RKHS.evalPowerSeries_add`, `RKHS.evalPowerSeries_smul`,
    `RKHS.exists_norm_evalPowerSeries_le`, `RKHS.differentiableOn_evalPowerSeries`,
    `RKHS.eq_zero_of_evalPowerSeries_eq_zero`: polydisc majorant bounds, linearity, bounded point
    evaluation, complex differentiability, and coefficient uniqueness at $0 \in \Omega$ for
    $\mathcal{H}^2(\mathscr{B})$ with $B_\alpha = C_\alpha^{-1/2}$.

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`, Section 3):
  - Lines 315–321 (diagonal operator-valued kernels and $B_\alpha = C_\alpha^{-1/2}$):
    `InnerProductSpace.invSqrtWeights`, `RKHS.IsConvergentDiagonalKernel`, `RKHS.diagonalKernel`,
    `RKHS.posSemidef_diagonalKernel`, `RKHS.differentiableOn_evalPowerSeries`,
    `RKHS.eq_zero_of_evalPowerSeries_eq_zero`.
  - Lines 357–368 and 476–482 (the open unit ball $\mathbb{B}_d$ and $\mathcal{U}(d)$-action):
    `InnerProductSpace.unitBall`, `InnerProductSpace.unitaryBallAct`.
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2401_12144

namespace InnerProductSpace

/-! ### Inverse positive square root weights $B_\alpha = C_\alpha^{-1/2}$ -/

section InvSqrtWeights

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def sqrtUnit (T : E ≃L[ℂ] E) (hT : (T : E →L[ℂ] E).IsPositive) : (E →L[ℂ] E)ˣ :=
  let S : E →L[ℂ] E := CFC.sqrt (T : E →L[ℂ] E)
  let Tinv : E →L[ℂ] E := (T.symm : E →L[ℂ] E)
  have hT0 : 0 ≤ (T : E →L[ℂ] E) := (ContinuousLinearMap.nonneg_iff_isPositive).mpr hT
  have hSS : S * S = (T : E →L[ℂ] E) := CFC.sqrt_mul_sqrt_self (T : E →L[ℂ] E) hT0
  have hTTinv : (T : E →L[ℂ] E) * Tinv = 1 := by ext x; simp [Tinv]
  have hTinvT : Tinv * (T : E →L[ℂ] E) = 1 := by ext x; simp [Tinv]
  have hSR : S * (S * Tinv) = 1 := by rw [← mul_assoc, hSS, hTTinv]
  have hLS : (Tinv * S) * S = 1 := by rw [mul_assoc, hSS, hTinvT]
  have hLR : Tinv * S = S * Tinv := by
    calc Tinv * S = (Tinv * S) * 1 := (mul_one _).symm
      _ = (Tinv * S) * (S * (S * Tinv)) := by rw [hSR]
      _ = ((Tinv * S) * S) * (S * Tinv) := by simp only [mul_assoc]
      _ = S * Tinv := by rw [hLS, one_mul]
  ⟨S, S * Tinv, hSR, by rw [← hLR, hLS]⟩

private lemma coe_sqrtUnit (T : E ≃L[ℂ] E) (hT : (T : E →L[ℂ] E).IsPositive) :
    ((sqrtUnit T hT : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = CFC.sqrt (T : E →L[ℂ] E) := rfl

private lemma coe_sqrtUnit_inv_mul_self (T : E ≃L[ℂ] E) (hT : (T : E →L[ℂ] E).IsPositive) :
    (((sqrtUnit T hT)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
      (((sqrtUnit T hT)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (T.symm : E →L[ℂ] E) := by
  let u := sqrtUnit T hT
  have hT0 : 0 ≤ (T : E →L[ℂ] E) := (ContinuousLinearMap.nonneg_iff_isPositive).mpr hT
  have hu2 : ((u * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (T : E →L[ℂ] E) :=
    CFC.sqrt_mul_sqrt_self (T : E →L[ℂ] E) hT0
  have h1 : (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) *
      (T : E →L[ℂ] E) = 1 := by
    rw [← hu2, ← Units.val_mul, ← mul_inv_rev, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E))
      = (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) *
          ((T : E →L[ℂ] E) * (T.symm : E →L[ℂ] E)) := by
        have hTT : (T : E →L[ℂ] E) * (T.symm : E →L[ℂ] E) = 1 := by ext x; simp
        rw [hTT, mul_one]
    _ = ((((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) *
          (T : E →L[ℂ] E)) * (T.symm : E →L[ℂ] E) := by simp only [mul_assoc]
    _ = (T.symm : E →L[ℂ] E) := by rw [h1, one_mul]

/-- The inverse positive square root operator weights $B_\alpha = C_\alpha^{-1/2}$ associated with a
family `C : (Fin d → ℕ) → (E ≃L[ℂ] E)` of positive invertible operators on a complex Hilbert space
`E`. -/
def invSqrtWeights (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) : (Fin d → ℕ) → (E ≃L[ℂ] E) :=
  fun α ↦ ContinuousLinearEquiv.unitsEquiv ℂ E (sqrtUnit (C α) (hpos α))⁻¹

/-- The inverse of `invSqrtWeights C hpos α` coerces to `CFC.sqrt (C α : E →L[ℂ] E)`. -/
@[simp, grind =]
theorem coe_invSqrtWeights_symm (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    ((invSqrtWeights C hpos α).symm : E →L[ℂ] E) = CFC.sqrt (C α : E →L[ℂ] E) := by
  ext x
  change ((ContinuousLinearEquiv.unitsEquiv ℂ E ((sqrtUnit (C α) (hpos α))⁻¹⁻¹)) : E →L[ℂ] E) x = _
  rw [inv_inv]
  rfl

/-- Each weight `invSqrtWeights C hpos α` is a positive operator on `E`. -/
theorem isPositive_invSqrtWeights (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (invSqrtWeights C hpos α : E →L[ℂ] E).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  have hu : 0 ≤ ((sqrtUnit (C α) (hpos α) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) :=
    CFC.sqrt_nonneg (C α : E →L[ℂ] E)
  exact CFC.inv_nonneg_of_nonneg (sqrtUnit (C α) (hpos α)) hu

/-- Each weight `invSqrtWeights C hpos α` is self-adjoint. -/
theorem isSelfAdjoint_invSqrtWeights (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    IsSelfAdjoint (invSqrtWeights C hpos α : E →L[ℂ] E) :=
  (isPositive_invSqrtWeights C hpos α).isSelfAdjoint

@[simp]
theorem adjoint_invSqrtWeights (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (invSqrtWeights C hpos α : E →L[ℂ] E).adjoint = (invSqrtWeights C hpos α : E →L[ℂ] E) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_invSqrtWeights C hpos α).star_eq]

/-- Squaring `invSqrtWeights C hpos α` yields `(C α).symm`. -/
@[grind =]
theorem invSqrtWeights_comp_self (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (invSqrtWeights C hpos α : E →L[ℂ] E) ∘L (invSqrtWeights C hpos α : E →L[ℂ] E) =
      ((C α).symm : E →L[ℂ] E) :=
  coe_sqrtUnit_inv_mul_self (C α) (hpos α)

/-- Gram identity `B_\alpha^* B_\alpha = C_\alpha^{-1}` for `B = invSqrtWeights C hpos`. -/
@[grind =]
theorem adjoint_invSqrtWeights_comp_self (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (invSqrtWeights C hpos α : E →L[ℂ] E).adjoint ∘L (invSqrtWeights C hpos α : E →L[ℂ] E) =
      ((C α).symm : E →L[ℂ] E) := by
  rw [adjoint_invSqrtWeights, invSqrtWeights_comp_self]

/-- The Gram equivalence `gramOp (invSqrtWeights C hpos α)` equals `(C α).symm`. -/
@[simp, grind =]
theorem gramOp_invSqrtWeights (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    gramOp (invSqrtWeights C hpos α) = (C α).symm := by
  ext x
  have h := DFunLike.congr_fun (adjoint_invSqrtWeights_comp_self C hpos α) x
  simpa only [gramOp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h

/-- The inverse Gram equivalence `(gramOp (invSqrtWeights C hpos α)).symm` equals `C α`. -/
@[grind =]
theorem gramOp_invSqrtWeights_symm (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (gramOp (invSqrtWeights C hpos α)).symm = C α := by
  rw [gramOp_invSqrtWeights, ContinuousLinearEquiv.symm_symm]

/-- Positivity of `(invSqrtWeights C hpos α).symm = C_α^{1/2}`. -/
theorem isPositive_invSqrtWeights_symm (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    ((invSqrtWeights C hpos α).symm : E →L[ℂ] E).IsPositive := by
  rw [coe_invSqrtWeights_symm, ← ContinuousLinearMap.nonneg_iff_isPositive]
  exact CFC.sqrt_nonneg (C α : E →L[ℂ] E)

theorem adjoint_invSqrtWeights_symm (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    ((invSqrtWeights C hpos α).symm : E →L[ℂ] E).adjoint =
      ((invSqrtWeights C hpos α).symm : E →L[ℂ] E) := by
  rw [← ContinuousLinearMap.star_eq_adjoint,
    (isPositive_invSqrtWeights_symm C hpos α).isSelfAdjoint.star_eq]

theorem invSqrtWeights_symm_comp_self (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    ((invSqrtWeights C hpos α).symm : E →L[ℂ] E) ∘L
        ((invSqrtWeights C hpos α).symm : E →L[ℂ] E) = (C α : E →L[ℂ] E) := by
  rw [coe_invSqrtWeights_symm]
  exact CFC.sqrt_mul_sqrt_self (C α : E →L[ℂ] E)
    ((ContinuousLinearMap.nonneg_iff_isPositive).mpr (hpos α))

theorem norm_invSqrtWeights_symm_sq (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    ‖((invSqrtWeights C hpos α).symm : E →L[ℂ] E)‖ ^ 2 = ‖(C α : E →L[ℂ] E)‖ := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, adjoint_invSqrtWeights_symm,
    invSqrtWeights_symm_comp_self]

@[simp]
theorem invSqrtWeights_apply_coe (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) (v : E) :
    invSqrtWeights C hpos α (C α v) = (invSqrtWeights C hpos α).symm v := by
  have h : (C α : E →L[ℂ] E) v =
      (invSqrtWeights C hpos α).symm ((invSqrtWeights C hpos α).symm v) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      (DFunLike.congr_fun (invSqrtWeights_symm_comp_self C hpos α) v).symm
  change invSqrtWeights C hpos α ((C α : E →L[ℂ] E) v) = _
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

/-- Congruence of `invSqrtWeights` at a single multi-index `α`. -/
theorem invSqrtWeights_congr_at {C₁ C₂ : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {hpos₁ : ∀ α, (C₁ α : E →L[ℂ] E).IsPositive}
    {hpos₂ : ∀ α, (C₂ α : E →L[ℂ] E).IsPositive}
    {α : Fin d → ℕ} (h : C₁ α = C₂ α) :
    invSqrtWeights C₁ hpos₁ α = invSqrtWeights C₂ hpos₂ α := by
  apply ContinuousLinearEquiv.symm_bijective.injective
  ext x
  change ((invSqrtWeights C₁ hpos₁ α).symm : E →L[ℂ] E) x =
    ((invSqrtWeights C₂ hpos₂ α).symm : E →L[ℂ] E) x
  rw [coe_invSqrtWeights_symm, coe_invSqrtWeights_symm, h]

end InvSqrtWeights

/-! ### Pointwise evaluation of weighted formal power series -/

section EvalPowerSeries

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {B : (Fin d → ℕ) → (E ≃L[ℂ] E)}

/-- Pointwise evaluation $\sum_{\alpha \in \mathbb{N}^d} z^\alpha f_\alpha$ of a weighted formal
power series `f : WeightedFormalSeries B` at `z : EuclideanSpace ℂ (Fin d)`. -/
def evalPowerSeries (f : WeightedFormalSeries B) (z : EuclideanSpace ℂ (Fin d)) : E :=
  ∑' α : Fin d → ℕ, (multiIndexMonomial z α) • f.coeff α

/-- Definitional unfolding of `InnerProductSpace.evalPowerSeries`. -/
theorem evalPowerSeries_def (f : WeightedFormalSeries B) (z : EuclideanSpace ℂ (Fin d)) :
    evalPowerSeries f z = ∑' α : Fin d → ℕ, (multiIndexMonomial z α) • f.coeff α := by
  rw [evalPowerSeries]

@[simp]
theorem evalPowerSeries_zero_series (z : EuclideanSpace ℂ (Fin d)) :
    evalPowerSeries (0 : WeightedFormalSeries B) z = 0 := by
  simp [evalPowerSeries_def]

@[simp]
theorem evalPowerSeries_zero (f : WeightedFormalSeries B) :
    evalPowerSeries f 0 = f.coeff 0 := by
  rw [evalPowerSeries_def, tsum_eq_single (0 : Fin d → ℕ)]
  · simp
  · intro α hα
    have hex : ∃ j : Fin d, α j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hmon : multiIndexMonomial (0 : EuclideanSpace ℂ (Fin d)) α = 0 := by
      rw [multiIndexMonomial_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    simp [hmon]

@[simp]
theorem evalPowerSeries_monomial (B : (Fin d → ℕ) → (E ≃L[ℂ] E)) (α : Fin d → ℕ) (x : E)
    (z : EuclideanSpace ℂ (Fin d)) :
    evalPowerSeries (WeightedFormalSeries.monomial B α x) z = (multiIndexMonomial z α) • x := by
  classical
  rw [evalPowerSeries_def, tsum_eq_single α]
  · simp
  · intro β hβ
    simp [WeightedFormalSeries.monomial_coeff_ne B hβ]

end EvalPowerSeries

/-! ### Open Euclidean unit ball $\mathbb{B}_d$ and unitary group action -/

section UnitBall

/-- The open Euclidean unit ball $\mathbb{B}_d := \{z \in \mathbb{C}^d : \|z\| < 1\}$ in
`EuclideanSpace ℂ (Fin d)`. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Metric.ball 0 1

/-- Definitional unfolding of `InnerProductSpace.unitBall`. -/
theorem unitBall_def (d : ℕ) :
    unitBall d = Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  rw [unitBall]

@[simp, grind =]
theorem mem_unitBall_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ unitBall d ↔ ‖z‖ < 1 := by
  simp [unitBall_def, Metric.mem_ball, dist_zero_right]

/-- The open unit ball `unitBall d` is open in `EuclideanSpace ℂ (Fin d)`. -/
theorem isOpen_unitBall (d : ℕ) : IsOpen (unitBall d) := by
  rw [unitBall_def]; exact Metric.isOpen_ball

/-- The origin belongs to `unitBall d`. -/
theorem zero_mem_unitBall (d : ℕ) : (0 : EuclideanSpace ℂ (Fin d)) ∈ unitBall d := by
  rw [unitBall_def]; exact Metric.mem_ball_self one_pos

/-- The open unit ball `unitBall d` is connected. -/
theorem isConnected_unitBall (d : ℕ) : IsConnected (unitBall d) :=
  ⟨⟨0, zero_mem_unitBall d⟩, by
    rw [unitBall_def]
    exact (convex_ball (0 : EuclideanSpace ℂ (Fin d)) 1).isPreconnected⟩

/-- Fact instance recording openness of `unitBall d`. -/
instance instFactIsOpenUnitBall (d : ℕ) : Fact (IsOpen (unitBall d)) :=
  ⟨isOpen_unitBall d⟩

/-- Fact instance recording `0 ∈ unitBall d`. -/
instance instFactZeroMemUnitBall (d : ℕ) : Fact ((0 : EuclideanSpace ℂ (Fin d)) ∈ unitBall d) :=
  ⟨zero_mem_unitBall d⟩

/-- Action of a unitary matrix `u : Matrix.unitaryGroup (Fin d) ℂ` preserves `unitBall d`. -/
theorem mem_unitBall_toEuclideanCLM {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : unitBall d) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u : Matrix (Fin d) (Fin d) ℂ) z.1 ∈
      unitBall d := by
  rw [mem_unitBall_iff]
  have heq : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u : Matrix (Fin d) (Fin d) ℂ) z.1 =
      Matrix.UnitaryGroup.toLinearIsometryEquiv u z.1 := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  rw [heq, (Matrix.UnitaryGroup.toLinearIsometryEquiv u).norm_map]
  exact mem_unitBall_iff.mp z.2

/-- Action of `u : Matrix.unitaryGroup (Fin d) ℂ` on the open unit ball `unitBall d`. -/
def unitaryBallAct {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) : unitBall d :=
  ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u : Matrix (Fin d) (Fin d) ℂ) z.1,
    mem_unitBall_toEuclideanCLM u z⟩

/-- Definitional unfolding of `InnerProductSpace.unitaryBallAct`. -/
theorem unitaryBallAct_def {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) :
    unitaryBallAct u z =
      ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u : Matrix (Fin d) (Fin d) ℂ) z.1,
        mem_unitBall_toEuclideanCLM u z⟩ := by
  rw [unitaryBallAct]

@[simp, grind =]
theorem coe_unitaryBallAct {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) :
    (unitaryBallAct u z : EuclideanSpace ℂ (Fin d)) =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u : Matrix (Fin d) (Fin d) ℂ) z.1 := by
  rw [unitaryBallAct_def]

@[simp]
theorem unitaryBallAct_one {d : ℕ} (z : unitBall d) :
    unitaryBallAct 1 z = z := by
  apply Subtype.ext
  rw [coe_unitaryBallAct, OneMemClass.coe_one, map_one, one_apply_eq_self]

theorem unitaryBallAct_mul {d : ℕ} (u v : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) :
    unitaryBallAct (u * v) z = unitaryBallAct u (unitaryBallAct v z) := by
  apply Subtype.ext
  rw [coe_unitaryBallAct, coe_unitaryBallAct, coe_unitaryBallAct, Submonoid.coe_mul,
    Matrix.toEuclideanCLM_comp, ContinuousLinearMap.comp_apply]

@[simp]
theorem unitaryBallAct_inv_apply {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) :
    unitaryBallAct u⁻¹ (unitaryBallAct u z) = z := by
  rw [← unitaryBallAct_mul, inv_mul_cancel, unitaryBallAct_one]

@[simp]
theorem unitaryBallAct_apply_inv {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z : unitBall d) :
    unitaryBallAct u (unitaryBallAct u⁻¹ z) = z := by
  rw [← unitaryBallAct_mul, mul_inv_cancel, unitaryBallAct_one]

theorem inner_unitaryBallAct {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) (z w : unitBall d) :
    ⟪(unitaryBallAct u z : EuclideanSpace ℂ (Fin d)),
      (unitaryBallAct u w : EuclideanSpace ℂ (Fin d))⟫_ℂ = ⟪z.1, w.1⟫_ℂ := by
  rw [coe_unitaryBallAct, coe_unitaryBallAct]
  exact (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp u.2) z.1 w.1

end UnitBall

end InnerProductSpace

/-! ### Diagonal operator-valued kernels and power-series analysis -/

open Papers.arxiv_2401_12144.InnerProductSpace

namespace RKHS

section DiagonalKernel

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pointwise convergence of the diagonal operator-valued kernel series
$\sum_{\alpha \in \mathbb{N}^d} z^\alpha \bar{w}^\alpha C_\alpha$ on $\Omega \times \Omega$. -/
@[expose]
def IsConvergentDiagonalKernel (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) : Prop :=
  ∀ z ∈ Ω, ∀ w ∈ Ω,
    Summable fun α : Fin d → ℕ ↦
      (multiIndexMonomial z α * star (multiIndexMonomial w α)) • (C α : E →L[ℂ] E)

/-- Definitional unfolding of `RKHS.IsConvergentDiagonalKernel`. -/
theorem isConvergentDiagonalKernel_def (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) :
    IsConvergentDiagonalKernel Ω C ↔
      ∀ z ∈ Ω, ∀ w ∈ Ω,
        Summable fun α : Fin d → ℕ ↦
          (multiIndexMonomial z α * star (multiIndexMonomial w α)) • (C α : E →L[ℂ] E) :=
  Iff.rfl

@[simp, grind =]
theorem isConvergentDiagonalKernel_iff (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) :
    IsConvergentDiagonalKernel Ω C ↔
      ∀ z ∈ Ω, ∀ w ∈ Ω,
        Summable fun α : Fin d → ℕ ↦
          (multiIndexMonomial z α * star (multiIndexMonomial w α)) • (C α : E →L[ℂ] E) :=
  Iff.rfl

/-- The diagonal operator-valued reproducing kernel
$\kappa(z, w) = \sum_{\alpha \in \mathbb{N}^d} C_\alpha z^\alpha \bar{w}^\alpha$ on $\Omega$. -/
@[expose]
def diagonalKernel (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) : Matrix (↥Ω) (↥Ω) (E →L[ℂ] E) :=
  Matrix.of fun z w ↦
    ∑' α : Fin d → ℕ,
      (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E)

/-- Definitional unfolding of `RKHS.diagonalKernel`. -/
theorem diagonalKernel_def (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) (z w : ↥Ω) :
    diagonalKernel Ω C z w =
      ∑' α : Fin d → ℕ,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E) :=
  rfl

@[simp]
theorem diagonalKernel_apply (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E)) (z w : ↥Ω) :
    diagonalKernel Ω C z w =
      ∑' α : Fin d → ℕ,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E) :=
  rfl

variable [CompleteSpace E]

/-- Hermitian symmetry of a convergent diagonal kernel with positive operator coefficients. -/
theorem isHermitian_diagonalKernel {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    (diagonalKernel Ω C).IsHermitian := by
  ext z w
  rw [Matrix.conjTranspose_apply, diagonalKernel_apply, diagonalKernel_apply,
    ContinuousLinearMap.star_eq_adjoint]
  have hsum : Summable fun α : Fin d → ℕ ↦
      (multiIndexMonomial w.1 α * star (multiIndexMonomial z.1 α)) • (C α : E →L[ℂ] E) :=
    hconv w.1 w.2 z.1 z.2
  have hadj : ContinuousLinearMap.adjoint
      (∑' α : Fin d → ℕ,
        (multiIndexMonomial w.1 α * star (multiIndexMonomial z.1 α)) • (C α : E →L[ℂ] E)) =
      ∑' α : Fin d → ℕ,
        ContinuousLinearMap.adjoint
          ((multiIndexMonomial w.1 α * star (multiIndexMonomial z.1 α)) •
            (C α : E →L[ℂ] E)) :=
    (hsum.hasSum.map (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).toAddMonoidHom
      ContinuousLinearMap.adjoint.continuous).tsum_eq.symm
  have htsum :
      (∑' α : Fin d → ℕ,
        ContinuousLinearMap.adjoint
          ((multiIndexMonomial w.1 α * star (multiIndexMonomial z.1 α)) •
            (C α : E →L[ℂ] E))) =
      ∑' α : Fin d → ℕ,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E) := by
    refine tsum_congr fun α ↦ ?_
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul,
      (hpos α).isSelfAdjoint.star_eq, star_mul, star_star, mul_comm]
  rw [hadj, htsum]

/-- Every convergent diagonal kernel with positive invertible operator coefficients is positive
semidefinite on `↥Ω`. -/
theorem posSemidef_diagonalKernel {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    (diagonalKernel Ω C).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨isHermitian_diagonalKernel hconv hpos, fun vv ↦ ?_⟩
  let S : (Fin d → ℕ) → (E →L[ℂ] E) := fun α ↦ ((invSqrtWeights C hpos α).symm : E →L[ℂ] E)
  have hS_adj : ∀ α, (S α).adjoint = S α := fun α ↦ adjoint_invSqrtWeights_symm C hpos α
  have hS_sq : ∀ α, S α ∘L S α = (C α : E →L[ℂ] E) :=
    fun α ↦ invSqrtWeights_symm_comp_self C hpos α
  have hterm_hasSum : ∀ x y : ↥Ω, ∀ u v : E,
      HasSum (fun α : Fin d → ℕ ↦
        (multiIndexMonomial x.1 α * star (multiIndexMonomial y.1 α)) *
          ⟪(C α : E →L[ℂ] E) u, v⟫_ℂ)
        ⟪diagonalKernel Ω C y x u, v⟫_ℂ := by
    intro x y u v
    have hsumOp : HasSum (fun α : Fin d → ℕ ↦
        (multiIndexMonomial y.1 α * star (multiIndexMonomial x.1 α)) • (C α : E →L[ℂ] E))
        (diagonalKernel Ω C y x) :=
      (hconv y.1 y.2 x.1 x.2).hasSum
    have hsumApply : HasSum (fun α : Fin d → ℕ ↦
        ((multiIndexMonomial y.1 α * star (multiIndexMonomial x.1 α)) • (C α : E →L[ℂ] E)) u)
        (diagonalKernel Ω C y x u) :=
      hsumOp.map (ContinuousLinearMap.apply ℂ E u).toLinearMap
        (ContinuousLinearMap.apply ℂ E u).continuous
    have hsumInnerR : HasSum (fun α : Fin d → ℕ ↦
        ⟪v, ((multiIndexMonomial y.1 α * star (multiIndexMonomial x.1 α)) •
          (C α : E →L[ℂ] E)) u⟫_ℂ)
        ⟪v, diagonalKernel Ω C y x u⟫_ℂ :=
      hsumApply.map (innerSL ℂ v).toLinearMap (innerSL ℂ v).continuous
    have hsumInnerL : HasSum (fun α : Fin d → ℕ ↦
        ⟪((multiIndexMonomial y.1 α * star (multiIndexMonomial x.1 α)) •
          (C α : E →L[ℂ] E)) u, v⟫_ℂ)
        ⟪diagonalKernel Ω C y x u, v⟫_ℂ := by
      have h' : HasSum (fun α : Fin d → ℕ ↦
          Complex.conjCLE ⟪v, ((multiIndexMonomial y.1 α * star (multiIndexMonomial x.1 α)) •
            (C α : E →L[ℂ] E)) u⟫_ℂ)
          (Complex.conjCLE ⟪v, diagonalKernel Ω C y x u⟫_ℂ) :=
        hsumInnerR.map Complex.conjCLE.toLinearMap Complex.conjCLE.continuous
      simpa only [Complex.conjCLE_apply, inner_conj_symm] using h'
    refine hsumInnerL.congr_fun fun α ↦ ?_
    rw [smul_apply, inner_smul_left, starRingEnd_apply,
      star_mul, star_star, mul_comm]
  have hquad_hasSum :
      HasSum (fun α : Fin d → ℕ ↦
        vv.sum fun x w ↦ vv.sum fun y v ↦
          (multiIndexMonomial x.1 α * star (multiIndexMonomial y.1 α)) *
            ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ)
        (vv.sum fun x w ↦ vv.sum fun y v ↦ ⟪diagonalKernel Ω C y x w, v⟫_ℂ) := by
    refine hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ ?_
    exact hterm_hasSum x y (vv x) (vv y)
  have hre_hasSum :
      HasSum (fun α : Fin d → ℕ ↦
        RCLike.re (vv.sum fun x w ↦ vv.sum fun y v ↦
          (multiIndexMonomial x.1 α * star (multiIndexMonomial y.1 α)) *
            ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ))
        (RCLike.re (vv.sum fun x w ↦ vv.sum fun y v ↦ ⟪diagonalKernel Ω C y x w, v⟫_ℂ)) :=
    hquad_hasSum.map Complex.reCLM.toLinearMap Complex.reCLM.continuous
  rw [← hre_hasSum.tsum_eq]
  refine tsum_nonneg fun α ↦ ?_
  let vec : E := vv.sum fun x w ↦ (star (multiIndexMonomial x.1 α)) • S α w
  have hid : (vv.sum fun x w ↦ vv.sum fun y v ↦
      (multiIndexMonomial x.1 α * star (multiIndexMonomial y.1 α)) *
        ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ) = ⟪vec, vec⟫_ℂ := by
    have hinner : ∀ x y : ↥Ω, ∀ w v : E,
        (multiIndexMonomial x.1 α * star (multiIndexMonomial y.1 α)) *
          ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ =
          ⟪(star (multiIndexMonomial x.1 α)) • S α w,
            (star (multiIndexMonomial y.1 α)) • S α v⟫_ℂ := by
      intro x y w v
      have hC : ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ = ⟪S α w, S α v⟫_ℂ := by
        calc ⟪(C α : E →L[ℂ] E) w, v⟫_ℂ
            = ⟪S α (S α w), v⟫_ℂ := by
                rw [← hS_sq α]; rfl
          _ = ⟪S α w, (S α).adjoint v⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪S α w, S α v⟫_ℂ := by rw [hS_adj α]
      rw [hC, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
      ring
    dsimp only [vec]
    rw [Finsupp.sum_inner]
    simp_rw [Finsupp.inner_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hinner x y (vv x) (vv y)
  rw [hid]
  exact inner_self_nonneg

end DiagonalKernel

section EvalPowerSeriesAnalysis

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma exists_nonneg_le_of_tendsto_cofinite_zero {α : Type*} (g : α → ℝ)
    (hg : Tendsto g cofinite (𝓝 0)) :
    ∃ M ≥ (0 : ℝ), ∀ a, g a ≤ M := by
  classical
  have hev : ∀ᶠ a in cofinite, g a < 1 := hg (Iio_mem_nhds one_pos)
  let s : Finset α := (eventually_cofinite.mp hev).toFinset
  refine ⟨1 + ∑ b ∈ s, max (g b) 0, by positivity, fun a ↦ ?_⟩
  by_cases ha : a ∈ s
  · have hle : max (g a) 0 ≤ ∑ b ∈ s, max (g b) 0 :=
      Finset.single_le_sum (fun b _ ↦ le_max_right (g b) 0) ha
    linarith [le_max_left (g a) 0]
  · have hlt : g a < 1 := by
      have ha' : a ∉ {x | ¬ g x < 1} := by simpa [s] using ha
      simpa using ha'
    have hsum_nonneg : 0 ≤ ∑ b ∈ s, max (g b) 0 :=
      Finset.sum_nonneg fun b _ ↦ le_max_right (g b) 0
    linarith

private lemma exists_majorant_ball {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    {z₀ : EuclideanSpace ℂ (Fin d)} (hz₀ : z₀ ∈ Ω) :
    ∃ (r₀ M : ℝ) (R W : Fin d → ℝ),
      0 < r₀ ∧ 0 ≤ M ∧ Metric.ball z₀ r₀ ⊆ Ω ∧
      (∀ j, 0 < R j ∧ R j < W j) ∧
      (∀ z ∈ Metric.ball z₀ r₀, ∀ j, ‖z j‖ ≤ R j) ∧
      (∀ (f : WeightedFormalSeries (invSqrtWeights C hpos)) (α : Fin d → ℕ),
        (∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖ ≤ M * ‖f‖) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let η : ℝ := δ / (2 * (Real.sqrt d + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  let w₀ : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 fun j ↦
      z₀ j + if z₀ j = 0 then (η : ℂ) else ((η / ‖z₀ j‖ : ℝ) : ℂ) * z₀ j
  have hw₀_diff : ∀ j : Fin d, ‖(w₀ - z₀) j‖ = η := fun j ↦ by
    change ‖(z₀ j + if z₀ j = 0 then (η : ℂ) else ((η / ‖z₀ j‖ : ℝ) : ℂ) * z₀ j) - z₀ j‖ = η
    rw [add_sub_cancel_left]
    by_cases hzj : z₀ j = 0
    · simp [hzj, Complex.norm_real, Real.norm_of_nonneg hη.le]
    · simp only [hzj, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hη.le (norm_nonneg _))]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzj)]
  have hw₀_dist : dist w₀ z₀ < δ := by
    rw [dist_eq_norm]
    have hsq : ‖w₀ - z₀‖ ^ 2 = (d : ℝ) * η ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin d, ‖(w₀ - z₀) j‖ ^ 2 = η ^ 2 := fun j ↦
        congrArg (· ^ 2) (hw₀_diff j)
      change ∑ j : Fin d, ‖(w₀ - z₀) j‖ ^ 2 = (d : ℝ) * η ^ 2
      simp_rw [hcoord]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm : ‖w₀ - z₀‖ = Real.sqrt d * η := by
      have h1 : Real.sqrt (‖w₀ - z₀‖ ^ 2) = Real.sqrt ((d : ℝ) * η ^ 2) := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq hη.le] at h1
    rw [hnorm]
    have hlt : Real.sqrt d / (2 * (Real.sqrt d + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.sqrt_nonneg d]
    calc Real.sqrt d * η = (Real.sqrt d / (2 * (Real.sqrt d + 1))) * δ := by
          dsimp [η]; ring
      _ < 1 * δ := mul_lt_mul_of_pos_right hlt hδ
      _ = δ := one_mul δ
  have hw₀_mem : w₀ ∈ Ω := hball hw₀_dist
  have hw₀_norm : ∀ j : Fin d, ‖w₀ j‖ = ‖z₀ j‖ + η := fun j ↦ by
    change ‖z₀ j + if z₀ j = 0 then (η : ℂ) else ((η / ‖z₀ j‖ : ℝ) : ℂ) * z₀ j‖ = _
    by_cases hzj : z₀ j = 0
    · simp [hzj, Complex.norm_real, Real.norm_of_nonneg hη.le]
    · simp only [hzj, ↓reduceIte]
      have hfac : z₀ j + ((η / ‖z₀ j‖ : ℝ) : ℂ) * z₀ j =
          ((1 + η / ‖z₀ j‖ : ℝ) : ℂ) * z₀ j := by
        push_cast; ring
      have hpos_fac : 0 < 1 + η / ‖z₀ j‖ := by positivity
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_fac.le, add_mul, one_mul,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzj)]
  have hconv_w₀ : Summable fun α : Fin d → ℕ ↦
      (multiIndexMonomial w₀ α * star (multiIndexMonomial w₀ α)) • (C α : E →L[ℂ] E) :=
    hconv w₀ hw₀_mem w₀ hw₀_mem
  obtain ⟨M₀, hM₀, hM₀_le⟩ :=
    exists_nonneg_le_of_tendsto_cofinite_zero _ (by simpa using hconv_w₀.tendsto_cofinite_zero.norm)
  let r₀ : ℝ := min (η / 2) (δ / 2)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
  let R : Fin d → ℝ := fun j ↦ ‖z₀ j‖ + η / 2
  let W : Fin d → ℝ := fun j ↦ ‖w₀ j‖
  refine ⟨r₀, Real.sqrt M₀, R, W, hr₀, Real.sqrt_nonneg M₀, ?_, fun j ↦ ?_, ?_, fun f α ↦ ?_⟩
  · exact (Metric.ball_subset_ball (min_le_right _ _ |>.trans (by linarith))).trans hball
  · refine ⟨by dsimp [R]; positivity, ?_⟩
    dsimp [R, W]
    rw [hw₀_norm j]
    linarith
  · intro z hz j
    have hz_dist : ‖z - z₀‖ < η / 2 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
    have hcoord : ‖(z - z₀) j‖ ≤ ‖z - z₀‖ := PiLp.norm_apply_le (z - z₀) j
    have htri : ‖z j‖ ≤ ‖z₀ j‖ + ‖(z - z₀) j‖ := by
      have hsub := norm_add_le (z₀ j) (z j - z₀ j)
      simpa [sub_eq_add_neg, add_sub_cancel] using hsub
    dsimp [R]
    linarith
  · let B := invSqrtWeights C hpos
    have hmon_norm : ‖multiIndexMonomial w₀ α‖ = ∏ j : Fin d, (W j) ^ (α j) := by
      simp [W, multiIndexMonomial_def, norm_prod, norm_pow]
    have hcoeff_norm : ‖f.coeff α‖ ≤
        ‖((B α).symm : E →L[ℂ] E)‖ * ‖B α (f.coeff α)‖ := by
      have h1 : ((B α).symm : E →L[ℂ] E) (B α (f.coeff α)) = f.coeff α :=
        (B α).symm_apply_apply (f.coeff α)
      calc ‖f.coeff α‖
          = ‖((B α).symm : E →L[ℂ] E) (B α (f.coeff α))‖ := by rw [h1]
        _ ≤ ‖((B α).symm : E →L[ℂ] E)‖ * ‖B α (f.coeff α)‖ :=
            ((B α).symm : E →L[ℂ] E).le_opNorm _
    have hB_le : ‖B α (f.coeff α)‖ ≤ ‖f‖ :=
      WeightedFormalSeries.norm_evalCoeff_apply_le B α f
    have hC_bound : ‖multiIndexMonomial w₀ α‖ ^ 2 * ‖(C α : E →L[ℂ] E)‖ ≤ M₀ := by
      have hterm := hM₀_le α
      have hmul : multiIndexMonomial w₀ α * star (multiIndexMonomial w₀ α) =
          ((‖multiIndexMonomial w₀ α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [← Complex.star_def] at hterm
      rw [hmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hterm
      exact hterm
    have hsqrt_bound :
        ‖multiIndexMonomial w₀ α‖ * ‖((B α).symm : E →L[ℂ] E)‖ ≤ Real.sqrt M₀ := by
      have hsq_eq : (‖multiIndexMonomial w₀ α‖ * ‖((B α).symm : E →L[ℂ] E)‖) ^ 2 =
          ‖multiIndexMonomial w₀ α‖ ^ 2 * ‖(C α : E →L[ℂ] E)‖ := by
        rw [mul_pow, norm_invSqrtWeights_symm_sq C hpos α]
      have hsqrt := Real.sqrt_le_sqrt (hsq_eq ▸ hC_bound)
      rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt
    calc (∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖
        = ‖multiIndexMonomial w₀ α‖ * ‖f.coeff α‖ := by rw [hmon_norm]
      _ ≤ ‖multiIndexMonomial w₀ α‖ *
            (‖((B α).symm : E →L[ℂ] E)‖ * ‖B α (f.coeff α)‖) :=
          mul_le_mul_of_nonneg_left hcoeff_norm (norm_nonneg _)
      _ ≤ (‖multiIndexMonomial w₀ α‖ * ‖((B α).symm : E →L[ℂ] E)‖) * ‖f‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hB_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.sqrt M₀ * ‖f‖ := mul_le_mul_of_nonneg_right hsqrt_bound (norm_nonneg f)

/-- On an open domain `Ω`, every weighted formal power series `f` in $\mathcal{H}^2(\mathscr{B})$
with $B_\alpha = C_\alpha^{-1/2}$ converges pointwise on `Ω`. -/
theorem summable_evalPowerSeries {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (f : WeightedFormalSeries (invSqrtWeights C hpos))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Ω) :
    Summable fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • f.coeff α := by
  obtain ⟨r₀, M, R, W, hr₀, hM, _, hRW, hzR, hfW⟩ :=
    exists_majorant_ball hΩ hconv hpos hz
  let q : Fin d → ℝ := fun j ↦ R j / W j
  have hq : ∀ j, ‖q j‖ < 1 := fun j ↦ by
    have hWj : 0 < W j := (hRW j).1.trans (hRW j).2
    rw [Real.norm_of_nonneg (div_nonneg (hRW j).1.le hWj.le), div_lt_one hWj]
    exact (hRW j).2
  have hsum_q : Summable fun α : Fin d → ℕ ↦ (M * ‖f‖) * ∏ j : Fin d, (q j) ^ (α j) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one hq).summable.mul_left (M * ‖f‖)
  refine Summable.of_norm_bounded hsum_q fun α ↦ ?_
  have hnorm_z : ‖multiIndexMonomial z α‖ ≤ ∏ j : Fin d, (R j) ^ (α j) := by
    rw [multiIndexMonomial_def, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hzR z (Metric.mem_ball_self hr₀) j) _
  have hprod_eq : ∏ j : Fin d, (R j) ^ (α j) =
      (∏ j : Fin d, (q j) ^ (α j)) * ∏ j : Fin d, (W j) ^ (α j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hWj : W j ≠ 0 := ((hRW j).1.trans (hRW j).2).ne'
    dsimp [q]
    rw [← mul_pow, div_mul_cancel₀ _ hWj]
  rw [norm_smul]
  calc ‖multiIndexMonomial z α‖ * ‖f.coeff α‖
      ≤ (∏ j : Fin d, (R j) ^ (α j)) * ‖f.coeff α‖ :=
        mul_le_mul_of_nonneg_right hnorm_z (norm_nonneg _)
    _ = (∏ j : Fin d, (q j) ^ (α j)) * ((∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖) := by
        rw [hprod_eq, mul_assoc]
    _ ≤ (∏ j : Fin d, (q j) ^ (α j)) * (M * ‖f‖) :=
        mul_le_mul_of_nonneg_left (hfW f α)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (div_nonneg (hRW j).1.le
            ((hRW j).1.trans (hRW j).2).le) _)
    _ = (M * ‖f‖) * ∏ j : Fin d, (q j) ^ (α j) := mul_comm _ _

/-- Additivity of pointwise power-series evaluation on `Ω`. -/
theorem evalPowerSeries_add {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (f g : WeightedFormalSeries (invSqrtWeights C hpos))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Ω) :
    evalPowerSeries (f + g) z = evalPowerSeries f z + evalPowerSeries g z := by
  rw [evalPowerSeries_def, evalPowerSeries_def, evalPowerSeries_def]
  have hf := summable_evalPowerSeries hΩ hconv hpos f hz
  have hg := summable_evalPowerSeries hΩ hconv hpos g hz
  have hcongr : (fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • (f + g).coeff α) =
      fun α ↦ (multiIndexMonomial z α) • f.coeff α + (multiIndexMonomial z α) • g.coeff α := by
    funext α
    simp [smul_add]
  rw [hcongr]
  exact hf.tsum_add hg

/-- Scalar linearity of pointwise power-series evaluation on `Ω`. -/
theorem evalPowerSeries_smul {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (c : ℂ) (f : WeightedFormalSeries (invSqrtWeights C hpos))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Ω) :
    evalPowerSeries (c • f) z = c • evalPowerSeries f z := by
  rw [evalPowerSeries_def, evalPowerSeries_def]
  have hf := summable_evalPowerSeries hΩ hconv hpos f hz
  have hcongr : (fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • (c • f).coeff α) =
      fun α ↦ c • ((multiIndexMonomial z α) • f.coeff α) := by
    funext α
    change (multiIndexMonomial z α) • (c • f.coeff α) = c • ((multiIndexMonomial z α) • f.coeff α)
    rw [smul_comm]
  rw [hcongr]
  exact hf.tsum_const_smul c

/-- Bounded point evaluation on $\mathcal{H}^2(\mathscr{B})$ at every point `z ∈ Ω`. -/
theorem exists_norm_evalPowerSeries_le {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Ω) :
    ∃ K ≥ (0 : ℝ), ∀ f : WeightedFormalSeries (invSqrtWeights C hpos),
      ‖evalPowerSeries f z‖ ≤ K * ‖f‖ := by
  obtain ⟨r₀, M, R, W, hr₀, hM, _, hRW, hzR, hfW⟩ :=
    exists_majorant_ball hΩ hconv hpos hz
  let q : Fin d → ℝ := fun j ↦ R j / W j
  have hq : ∀ j, ‖q j‖ < 1 := fun j ↦ by
    have hWj : 0 < W j := (hRW j).1.trans (hRW j).2
    rw [Real.norm_of_nonneg (div_nonneg (hRW j).1.le hWj.le), div_lt_one hWj]
    exact (hRW j).2
  have hsum_q : Summable fun α : Fin d → ℕ ↦ ∏ j : Fin d, (q j) ^ (α j) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one hq).summable
  let K : ℝ := M * ∑' α : Fin d → ℕ, ∏ j : Fin d, (q j) ^ (α j)
  have hK : 0 ≤ K := mul_nonneg hM (tsum_nonneg fun α ↦ Finset.prod_nonneg fun j _ ↦
    pow_nonneg (div_nonneg (hRW j).1.le ((hRW j).1.trans (hRW j).2).le) _)
  refine ⟨K, hK, fun f ↦ ?_⟩
  rw [evalPowerSeries_def]
  have hle_term : ∀ α : Fin d → ℕ,
      ‖(multiIndexMonomial z α) • f.coeff α‖ ≤
        (M * ‖f‖) * ∏ j : Fin d, (q j) ^ (α j) := fun α ↦ by
    have hnorm_z : ‖multiIndexMonomial z α‖ ≤ ∏ j : Fin d, (R j) ^ (α j) := by
      rw [multiIndexMonomial_def, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hzR z (Metric.mem_ball_self hr₀) j) _
    have hprod_eq : ∏ j : Fin d, (R j) ^ (α j) =
        (∏ j : Fin d, (q j) ^ (α j)) * ∏ j : Fin d, (W j) ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hWj : W j ≠ 0 := ((hRW j).1.trans (hRW j).2).ne'
      dsimp [q]
      rw [← mul_pow, div_mul_cancel₀ _ hWj]
    rw [norm_smul]
    calc ‖multiIndexMonomial z α‖ * ‖f.coeff α‖
        ≤ (∏ j : Fin d, (R j) ^ (α j)) * ‖f.coeff α‖ :=
          mul_le_mul_of_nonneg_right hnorm_z (norm_nonneg _)
      _ = (∏ j : Fin d, (q j) ^ (α j)) * ((∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖) := by
          rw [hprod_eq, mul_assoc]
      _ ≤ (∏ j : Fin d, (q j) ^ (α j)) * (M * ‖f‖) :=
          mul_le_mul_of_nonneg_left (hfW f α)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (div_nonneg (hRW j).1.le
              ((hRW j).1.trans (hRW j).2).le) _)
      _ = (M * ‖f‖) * ∏ j : Fin d, (q j) ^ (α j) := mul_comm _ _
  have hsum_f : Summable fun α : Fin d → ℕ ↦ ‖(multiIndexMonomial z α) • f.coeff α‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term (hsum_q.mul_left (M * ‖f‖))
  calc ‖∑' α : Fin d → ℕ, (multiIndexMonomial z α) • f.coeff α‖
      ≤ ∑' α : Fin d → ℕ, ‖(multiIndexMonomial z α) • f.coeff α‖ := norm_tsum_le_tsum_norm hsum_f
    _ ≤ ∑' α : Fin d → ℕ, (M * ‖f‖) * ∏ j : Fin d, (q j) ^ (α j) :=
        Summable.tsum_le_tsum hle_term hsum_f (hsum_q.mul_left (M * ‖f‖))
    _ = K * ‖f‖ := by rw [tsum_mul_left]; dsimp [K]; ring

/-- Every weighted formal power series `f` in $\mathcal{H}^2(\mathscr{B})$ (with
$B_\alpha = C_\alpha^{-1/2}$) evaluates to a complex-differentiable function on `Ω`. -/
theorem differentiableOn_evalPowerSeries {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (f : WeightedFormalSeries (invSqrtWeights C hpos)) :
    DifferentiableOn ℂ (evalPowerSeries f) Ω := by
  intro z₀ hz₀
  obtain ⟨r₀, M, R, W, hr₀, hM, _, hRW, hzR, hfW⟩ :=
    exists_majorant_ball hΩ hconv hpos hz₀
  let q : Fin d → ℝ := fun j ↦ R j / W j
  let q' : Fin d → ℝ := fun j ↦ (q j + 1) / 2
  have hq : ∀ j, 0 ≤ q j ∧ q j < 1 := fun j ↦ by
    have hWj : 0 < W j := (hRW j).1.trans (hRW j).2
    exact ⟨div_nonneg (hRW j).1.le hWj.le, (div_lt_one hWj).mpr (hRW j).2⟩
  have hq' : ∀ j, 0 < q' j ∧ q' j < 1 ∧ q j < q' j := fun j ↦ by
    dsimp [q']
    exact ⟨by linarith [(hq j).1], by linarith [(hq j).2], by linarith [(hq j).2]⟩
  have hC_ex : ∀ j : Fin d, ∃ Cj ≥ (0 : ℝ), ∀ n : ℕ, (n : ℝ) * (q j) ^ n ≤ Cj * (q' j) ^ n := by
    intro j
    have hr : ‖q j / q' j‖ < 1 := by
      have hpos_q' := (hq' j).1
      rw [Real.norm_of_nonneg (div_nonneg (hq j).1 hpos_q'.le), div_lt_one hpos_q']
      exact (hq' j).2.2
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q j / q' j) ^ n) atTop (𝓝 0) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (q j / q' j) ^ n < 1 := htend (Iio_mem_nhds one_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let Cj : ℝ := 1 + ∑ k ∈ Finset.range N, (k : ℝ) * (q j / q' j) ^ k
    refine ⟨Cj, add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (div_nonneg (hq j).1 (hq' j).1.le) _)),
      fun n ↦ ?_⟩
    have hle_Cj : (n : ℝ) * (q j / q' j) ^ n ≤ Cj := by
      by_cases hn : n < N
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hle := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) * (q j / q' j) ^ k)
          (s := Finset.range N) (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k)
            (pow_nonneg (div_nonneg (hq j).1 (hq' j).1.le) k)) hmem
        dsimp [Cj]; linarith
      · have hlt := hN n (not_lt.mp hn)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (k : ℝ) * (q j / q' j) ^ k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k)
            (pow_nonneg (div_nonneg (hq j).1 (hq' j).1.le) _)
        dsimp [Cj]; linarith
    have hq'_pos : 0 < (q' j) ^ n := pow_pos (hq' j).1 n
    calc (n : ℝ) * (q j) ^ n
        = ((n : ℝ) * (q j / q' j) ^ n) * (q' j) ^ n := by
          rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (hq' j).1.ne']
      _ ≤ Cj * (q' j) ^ n := mul_le_mul_of_nonneg_right hle_Cj hq'_pos.le
  choose Cfun hCfun_nn hCfun_le using hC_ex
  let Kderiv : ℝ := (∑ j : Fin d, (R j)⁻¹ * Cfun j) * (M * ‖f‖)
  have hu : Summable fun α : Fin d → ℕ ↦ Kderiv * ∏ k : Fin d, (q' k) ^ (α k) := by
    have hq'_norm : ∀ k, ‖q' k‖ < 1 := fun k ↦ by
      rw [Real.norm_of_nonneg (hq' k).1.le]; exact (hq' k).2.1
    exact (TauCeti.hasSum_prod_geometric_of_norm_lt_one hq'_norm).summable.mul_left Kderiv
  let p : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℂ) j
  have hp_norm : ∀ j, ‖p j‖ ≤ 1 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [p] using PiLp.norm_apply_le z j
  let term : (Fin d → ℕ) → EuclideanSpace ℂ (Fin d) → E :=
    fun α z ↦ (multiIndexMonomial z α) • f.coeff α
  let term' : (Fin d → ℕ) → EuclideanSpace ℂ (Fin d) →
      (EuclideanSpace ℂ (Fin d) →L[ℂ] E) :=
    fun α z ↦
      (∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (z k) ^ (α k)) •
        (((α j : ℂ) * (z j) ^ (α j - 1)) • p j)).smulRight (f.coeff α)
  have hderiv : ∀ α z, z ∈ Metric.ball z₀ r₀ → HasFDerivAt (term α) (term' α z) z := by
    intro α z _
    have hcoord : ∀ j ∈ Finset.univ, HasFDerivAt (fun y : EuclideanSpace ℂ (Fin d) ↦ (y j) ^ (α j))
        (((α j : ℂ) * (z j) ^ (α j - 1)) • p j) z := fun j _ ↦ by
      simpa [p, PiLp.proj_apply] using ((p j).hasFDerivAt (x := z)).pow (α j)
    have hmon : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin d) ↦ multiIndexMonomial y α)
        (∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (z k) ^ (α k)) •
          (((α j : ℂ) * (z j) ^ (α j - 1)) • p j)) z := by
      simpa only [multiIndexMonomial_def] using HasFDerivAt.finsetProd hcoord
    exact hmon.smul_const (f.coeff α)
  have hbound : ∀ α z, z ∈ Metric.ball z₀ r₀ →
      ‖term' α z‖ ≤ Kderiv * ∏ k : Fin d, (q' k) ^ (α k) := by
    intro α z hz
    have hsum_le :
        ‖∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (z k) ^ (α k)) •
            (((α j : ℂ) * (z j) ^ (α j - 1)) • p j)‖ ≤
          ∑ j : Fin d, ((α j : ℝ) * (R j)⁻¹) * (∏ k : Fin d, (R k) ^ (α k)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hterm_le :
          ‖(∏ k ∈ Finset.univ.erase j, (z k) ^ (α k)) •
              (((α j : ℂ) * (z j) ^ (α j - 1)) • p j)‖ ≤
            (∏ k ∈ Finset.univ.erase j, (R k) ^ (α k)) *
              ((α j : ℝ) * (R j) ^ (α j - 1)) := by
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_prod]
        have h1 : ∏ k ∈ Finset.univ.erase j, ‖(z k) ^ (α k)‖ ≤
            ∏ k ∈ Finset.univ.erase j, (R k) ^ (α k) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hzR z hz k) _
        have h2 : (α j : ℝ) * ‖z j‖ ^ (α j - 1) * ‖p j‖ ≤
            (α j : ℝ) * (R j) ^ (α j - 1) := by
          have h2a : (α j : ℝ) * ‖z j‖ ^ (α j - 1) * ‖p j‖ ≤
              (α j : ℝ) * ‖z j‖ ^ (α j - 1) * 1 :=
            mul_le_mul_of_nonneg_left (hp_norm j)
              (mul_nonneg (Nat.cast_nonneg (α j)) (pow_nonneg (norm_nonneg (z j)) _))
          rw [mul_one] at h2a
          exact h2a.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hzR z hz j) _) (Nat.cast_nonneg _))
        exact mul_le_mul h1 h2 (by positivity)
          (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hRW k).1.le _)
      refine hterm_le.trans_eq ?_
      by_cases hαj : α j = 0
      · simp [hαj]
      · have hR_pos : 0 < R j := (hRW j).1
        have hpow : (R j) ^ (α j - 1) = (R j)⁻¹ * (R j) ^ (α j) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hαj
          rw [hm, Nat.succ_sub_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]
        rw [hpow, ← Finset.mul_prod_erase Finset.univ (fun k ↦ (R k) ^ (α k)) (Finset.mem_univ j)]
        ring
    have hprod_R : ∏ k : Fin d, (R k) ^ (α k) =
        (∏ k : Fin d, (q k) ^ (α k)) * ∏ k : Fin d, (W k) ^ (α k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hWk : W k ≠ 0 := ((hRW k).1.trans (hRW k).2).ne'
      dsimp [q]
      rw [← mul_pow, div_mul_cancel₀ _ hWk]
    have hterm'_le : ‖term' α z‖ ≤
        (∑ j : Fin d, ((α j : ℝ) * (R j)⁻¹) * (∏ k : Fin d, (R k) ^ (α k))) * ‖f.coeff α‖ := by
      calc ‖term' α z‖
          ≤ ‖∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (z k) ^ (α k)) •
                (((α j : ℂ) * (z j) ^ (α j - 1)) • p j)‖ * ‖f.coeff α‖ :=
            (ContinuousLinearMap.norm_smulRight_apply _ _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
    calc ‖term' α z‖
        ≤ (∑ j : Fin d, ((α j : ℝ) * (R j)⁻¹) *
              ((∏ k : Fin d, (q k) ^ (α k)) * ∏ k : Fin d, (W k) ^ (α k))) *
            ‖f.coeff α‖ := by
          simpa only [hprod_R] using hterm'_le
      _ = (∑ j : Fin d, (R j)⁻¹ * ((α j : ℝ) * ∏ k : Fin d, (q k) ^ (α k))) *
            ((∏ k : Fin d, (W k) ^ (α k)) * ‖f.coeff α‖) := by
          have h1 : ∑ j : Fin d, ((α j : ℝ) * (R j)⁻¹) *
              ((∏ k : Fin d, (q k) ^ (α k)) * ∏ k : Fin d, (W k) ^ (α k)) =
              (∑ j : Fin d, (R j)⁻¹ * ((α j : ℝ) * ∏ k : Fin d, (q k) ^ (α k))) *
                ∏ k : Fin d, (W k) ^ (α k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [h1, mul_assoc]
      _ ≤ (∑ j : Fin d, (R j)⁻¹ * (Cfun j * ∏ k : Fin d, (q' k) ^ (α k))) * (M * ‖f‖) := by
          refine mul_le_mul (Finset.sum_le_sum fun j _ ↦ ?_) (hfW f α)
            (mul_nonneg (Finset.prod_nonneg fun k _ ↦ pow_nonneg ((hRW k).1.trans (hRW k).2).le _)
              (norm_nonneg _))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hRW j).1.le)
              (mul_nonneg (hCfun_nn j) (Finset.prod_nonneg fun k _ ↦
                pow_nonneg (hq' k).1.le _)))
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hRW j).1.le)
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (q k) ^ (α k)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun k ↦ (q' k) ^ (α k)) (Finset.mem_univ j),
            ← mul_assoc, ← mul_assoc]
          refine mul_le_mul (hCfun_le j (α j)) ?_
            (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hq k).1 _) (mul_nonneg (hCfun_nn j)
              (pow_nonneg (hq' j).1.le _))
          exact Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hq k).1 _) fun k _ ↦
            pow_le_pow_left₀ (hq k).1 (hq' k).2.2.le _
      _ = Kderiv * ∏ k : Fin d, (q' k) ^ (α k) := by
          simp only [← mul_assoc, ← Finset.sum_mul, Kderiv]; ring
  have hFDeriv : HasFDerivAt (evalPowerSeries f) (∑' α : Fin d → ℕ, term' α z₀) z₀ := by
    have hev : evalPowerSeries f = fun y ↦ ∑' α : Fin d → ℕ, term α y := by
      ext y; rw [evalPowerSeries_def]
    rw [hev]
    exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball z₀ r₀).isPreconnected hderiv hbound (Metric.mem_ball_self hr₀)
      (summable_evalPowerSeries hΩ hconv hpos f hz₀) (Metric.mem_ball_self hr₀)
  exact hFDeriv.differentiableAt.differentiableWithinAt

/-- Coefficient uniqueness on open domains containing `0`: if `evalPowerSeries f z = 0` for all
`z ∈ Ω`, then `f = 0`. -/
theorem eq_zero_of_evalPowerSeries_eq_zero {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    {f : WeightedFormalSeries (invSqrtWeights C hpos)}
    (hf : ∀ z ∈ Ω, evalPowerSeries f z = 0) : f = 0 := by
  obtain ⟨r₀, M, R, W, hr₀, hM, hball, hRW, hzR, hfW⟩ :=
    exists_majorant_ball hΩ hconv hpos h0
  let ρ : ℝ := r₀ / (2 * (Real.sqrt d + 1))
  have hρ : 0 < ρ := div_pos hr₀ (by positivity)
  have hρ_lt_r₀ : ρ < r₀ := by
    have hgt : (1 : ℝ) < 2 * (Real.sqrt d + 1) := by linarith [Real.sqrt_nonneg d]
    exact div_lt_self hr₀ hgt
  have hρ_le_W : ∀ j : Fin d, ρ < W j := fun j ↦ by
    let zj : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j (ρ : ℂ)
    have hzj_ball : zj ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [zj, PiLp.norm_single, Real.norm_of_nonneg hρ.le] using hρ_lt_r₀
    have hzj_R : ‖zj j‖ ≤ R j := hzR zj hzj_ball j
    have hzj_norm : ‖zj j‖ = ρ := by
      simp [zj, EuclideanSpace.single, Real.norm_of_nonneg hρ.le]
    rw [hzj_norm] at hzj_R
    exact hzj_R.trans_lt (hRW j).2
  have htorus_ball : ∀ θ : Fin d → ℝ,
      WithLp.toLp 2 (torusMap 0 (fun _ ↦ ρ) θ) ∈
        Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r₀ := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (torusMap 0 (fun _ ↦ ρ) θ)‖ ^ 2 =
        (d : ℝ) * ρ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin d,
          ‖(WithLp.toLp 2 (torusMap 0 (fun _ ↦ ρ) θ)).ofLp j‖ ^ 2 = ρ ^ 2 := fun j ↦ by
        simp [torusMap, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          Real.norm_of_nonneg hρ.le]
      simp [hcoord, Finset.sum_const, nsmul_eq_mul]
    have hnorm : ‖WithLp.toLp 2 (torusMap 0 (fun _ ↦ ρ) θ)‖ =
        Real.sqrt d * ρ := by
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq hρ.le] at h1
    rw [hnorm]
    have hlt : Real.sqrt d / (2 * (Real.sqrt d + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.sqrt_nonneg d]
    calc Real.sqrt d * ρ = (Real.sqrt d / (2 * (Real.sqrt d + 1))) * r₀ := by
          dsimp [ρ]; ring
      _ < 1 * r₀ := mul_lt_mul_of_pos_right hlt hr₀
      _ = r₀ := one_mul r₀
  have hq_norm : ∀ j : Fin d, ‖ρ / W j‖ < 1 := fun j ↦ by
    have hWj : 0 < W j := hρ.trans (hρ_le_W j)
    rw [Real.norm_of_nonneg (div_nonneg hρ.le hWj.le), div_lt_one hWj]
    exact hρ_le_W j
  have hq_sum : Summable fun α : Fin d → ℕ ↦ ∏ j : Fin d, (ρ / W j) ^ (α j) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one hq_norm).summable
  ext β
  have hcoeff_zero :
      ((2 * (Real.pi : ℂ) * Complex.I) ^ d) • f.coeff β = 0 := by
    let rad : Fin d → ℝ := fun _ ↦ ρ
    let zE : (Fin d → ℝ) → EuclideanSpace ℂ (Fin d) :=
      fun θ ↦ WithLp.toLp 2 (torusMap 0 rad θ)
    let jac : (Fin d → ℝ) → ℂ :=
      fun θ ↦ ∏ i : Fin d, (rad i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I
    let cauchyDenom : (Fin d → ℂ) → ℂ := fun z ↦ ∏ i : Fin d, (z i) ^ (β i + 1)
    let term : (Fin d → ℕ) → (Fin d → ℂ) → E := fun α z ↦
      ((∏ i : Fin d, (z i) ^ (α i)) / cauchyDenom z) • f.coeff α
    let K : ℝ := (∏ i : Fin d, (ρ ^ (β i + 1))⁻¹) * (ρ ^ d) * (M * ‖f‖)
    let bound : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
      fun α _ ↦ K * ∏ j : Fin d, (ρ / W j) ^ (α j)
    have hjac_norm : ∀ θ : Fin d → ℝ, ‖jac θ‖ = ρ ^ d := fun θ ↦ by
      simp [jac, rad, norm_prod, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        Real.norm_of_nonneg hρ.le]
    have hdenom_norm : ∀ θ : Fin d → ℝ,
        ‖cauchyDenom (torusMap 0 rad θ)‖ = ∏ i : Fin d, ρ ^ (β i + 1) :=
      fun θ ↦ by
        simp [cauchyDenom, torusMap, rad, norm_prod, norm_pow, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hρ.le]
    have hdenom_ne : ∀ θ : Fin d → ℝ, cauchyDenom (torusMap 0 rad θ) ≠ 0 :=
      fun θ ↦ by
        rw [← norm_ne_zero_iff, hdenom_norm θ]
        exact (Finset.prod_pos fun _ _ ↦ pow_pos hρ _).ne'
    have hbound_le : ∀ α : Fin d → ℕ, ∀ θ : Fin d → ℝ,
        ‖jac θ • term α (torusMap 0 rad θ)‖ ≤ bound α θ := by
      intro α θ
      have hnum_norm : ‖∏ i : Fin d, (torusMap 0 rad θ i) ^ (α i)‖ =
          ∏ j : Fin d, ρ ^ (α j) := by
        simp [torusMap, rad, norm_prod, norm_pow, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hρ.le]
      have hprod_eq : ∏ j : Fin d, ρ ^ (α j) =
          (∏ j : Fin d, (ρ / W j) ^ (α j)) * ∏ j : Fin d, (W j) ^ (α j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hWj : W j ≠ 0 := (hρ.trans (hρ_le_W j)).ne'
        rw [← mul_pow, div_mul_cancel₀ _ hWj]
      rw [norm_smul, hjac_norm θ, norm_smul, norm_div, hnum_norm, hdenom_norm θ, div_eq_inv_mul,
        ← Finset.prod_inv_distrib, hprod_eq]
      calc ρ ^ d * ((∏ i : Fin d, (ρ ^ (β i + 1))⁻¹) *
              ((∏ j : Fin d, (ρ / W j) ^ (α j)) * ∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖)
          = ((∏ i : Fin d, (ρ ^ (β i + 1))⁻¹) * ρ ^ d) *
              ((∏ j : Fin d, (ρ / W j) ^ (α j)) *
                ((∏ j : Fin d, (W j) ^ (α j)) * ‖f.coeff α‖)) := by ring
        _ ≤ ((∏ i : Fin d, (ρ ^ (β i + 1))⁻¹) * ρ ^ d) *
              ((∏ j : Fin d, (ρ / W j) ^ (α j)) * (M * ‖f‖)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hfW f α)
                (Finset.prod_nonneg fun j _ ↦
                  pow_nonneg (div_nonneg hρ.le (hρ.trans (hρ_le_W j)).le) _))
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (pow_nonneg hρ.le _))
                (pow_nonneg hρ.le d))
        _ = bound α θ := by dsimp [bound, K]; ring
    have hmeas : ∀ α : Fin d → ℕ, MeasureTheory.AEStronglyMeasurable
        (fun θ ↦ jac θ • term α (torusMap 0 rad θ))
        (MeasureTheory.volume.restrict (Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi)) := by
      intro α
      refine Continuous.aestronglyMeasurable ?_
      apply Continuous.smul
      · dsimp [jac]
        fun_prop
      · apply Continuous.smul _ continuous_const
        apply Continuous.div
        · apply continuous_finsetProd _ fun i _ ↦ ?_
          dsimp [torusMap]
          fun_prop
        · dsimp [cauchyDenom]
          apply continuous_finsetProd _ fun i _ ↦ ?_
          dsimp [torusMap]
          fun_prop
        · exact hdenom_ne
    have hsum_θ : ∀ θ : Fin d → ℝ,
        HasSum (fun α : Fin d → ℕ ↦ jac θ • term α (torusMap 0 rad θ)) 0 := by
      intro θ
      have hz_mem : zE θ ∈ Ω := hball (htorus_ball θ)
      have heval_zero : evalPowerSeries f (zE θ) = 0 := hf (zE θ) hz_mem
      have hsum_f : HasSum (fun α : Fin d → ℕ ↦
          (multiIndexMonomial (zE θ) α) • f.coeff α) 0 := by
        rw [← heval_zero, evalPowerSeries_def]
        exact (summable_evalPowerSeries hΩ hconv hpos f hz_mem).hasSum
      have hscale :=
        (hsum_f.const_smul (cauchyDenom (torusMap 0 rad θ))⁻¹).const_smul (jac θ)
      rw [smul_zero, smul_zero] at hscale
      refine hscale.congr_fun fun α ↦ ?_
      dsimp [term, zE]
      simp only [smul_smul]
      congr 1
      have hmon : multiIndexMonomial (WithLp.toLp 2 (torusMap 0 rad θ)) α =
          ∏ i : Fin d, (torusMap 0 rad θ i) ^ (α i) := by
        simp [multiIndexMonomial_def]
      rw [hmon, div_eq_mul_inv]
      ring
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi))
      (F := fun α θ ↦ jac θ • term α (torusMap 0 rad θ))
      (f := fun _ ↦ (0 : E)) bound hmeas (fun α ↦ MeasureTheory.ae_of_all _ (hbound_le α))
      (MeasureTheory.ae_of_all _ fun θ ↦ hq_sum.mul_left K)
      (by
        have hint_const : MeasureTheory.Integrable
            (fun _ : Fin d → ℝ ↦ K * ∑' α : Fin d → ℕ, ∏ j : Fin d, (ρ / W j) ^ (α j))
            (MeasureTheory.volume.restrict (Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi)) :=
          MeasureTheory.integrableOn_const
            (s := Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi)
            (μ := MeasureTheory.volume)
            (C := K * ∑' α : Fin d → ℕ, ∏ j : Fin d, (ρ / W j) ^ (α j))
            (hs := isCompact_Icc.measure_lt_top.ne)
        simpa only [bound, tsum_mul_left] using hint_const
        ) (MeasureTheory.ae_of_all _ hsum_θ)
    have htorus_eq : ∀ α : Fin d → ℕ,
        (∫ θ in Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi,
          jac θ • term α (torusMap 0 rad θ)) =
          (if α = β then (2 * (Real.pi : ℂ) * Complex.I) ^ d else 0) • f.coeff α := fun α ↦ by
      have hint :
          (∫ θ in Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi,
            jac θ • term α (torusMap 0 rad θ)) =
            ∯ z in T(0, rad), (∏ i : Fin d, z i ^ α i / z i ^ (β i + 1)) • f.coeff α := by
        rw [torusIntegral]
        congr 1
        funext θ
        dsimp [jac, term, cauchyDenom]
        rw [← Finset.prod_div_distrib]
      rw [hint, TauCeti.torusIntegral_smul_const,
        TauCeti.torusIntegral_prod_pow_div_pow β α (fun _ ↦ hρ)]
    simp only [MeasureTheory.integral_zero] at hdom
    have hdom' := hdom.congr_fun fun α ↦ (htorus_eq α).symm
    have hite : HasSum (fun α : Fin d → ℕ ↦
        (if α = β then (2 * (Real.pi : ℂ) * Complex.I) ^ d else 0) • f.coeff α)
        (((2 * (Real.pi : ℂ) * Complex.I) ^ d) • f.coeff β) := by
      refine (hasSum_ite_eq β (((2 * (Real.pi : ℂ) * Complex.I) ^ d) • f.coeff β)).congr_fun
        fun α ↦ ?_
      by_cases h : α = β <;> simp [h]
    exact (hdom'.unique hite).symm
  have hc_ne : ((2 * (Real.pi : ℂ) * Complex.I) ^ d) ≠ 0 :=
    pow_ne_zero d
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  exact (smul_eq_zero.mp hcoeff_zero).resolve_left hc_ne

end EvalPowerSeriesAnalysis

end RKHS

end Papers.arxiv_2401_12144

