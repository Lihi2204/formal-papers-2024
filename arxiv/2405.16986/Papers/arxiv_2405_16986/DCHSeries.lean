module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v1),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexLinear.DiskContinuation
public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import PaperLib.RingTheory.PowerSeries.OpenDiscCalculus
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.Analysis.Calculus.AbsolutelyMonotone.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FinCases

/-!
# Double-Confluent Heun Equation: Formal Series, Recurrence, Matrix System, and Convergence

Formalization of Section 3 ("General form of the double-confluent Heun equation") and the DCH
part of Appendix A of Baysazan, Birkandan, and Ünver (`arXiv:2405.16986v1`) under standard Lean
axioms:

1. **DCH ODE (`heund`)**: rational normal-form predicate `IsDCHODESolOn` and cleared-denominator
   predicate `IsClearedDCHODESolOn`, with equivalence `isDCHODESolOn_iff_isClearedDCHODESolOn`
   away from the singular points `u = ±1`.
2. **Formal power series operator and 7-term recurrence (`recur`)**: linear differential operator
   `dchDiffOp` on `R⟦X⟧` and exact equivalence `dchDiffOp_eq_zero_iff_recurrence` with the four
   initial relations (`k = 0, 1, 2, 3`) and the 7-term recurrence.
3. **Unique formal solution and initial coefficients**: coefficient recursion `dchCoeff` and
   formal series `dchSeries`, verification `dchDiffOp_dchSeries_eq_zero`, uniqueness
   `eq_dchSeries_of_dchDiffOp_eq_zero`, explicit formulas `dchCoeff_two`–`dchCoeff_five` for
   `(b₀, b₁) = (1, 0)`, and the source-erratum counterexample `dch_init_zero_one_discrepancy`
   exposing the swapped `(b₀, b₁) = (0, 1)` typo in the source text.
4. **Matrix formulation and Appendix A coefficients for `α = 0`**: `13 × 13` lower-triangular
   matrix `dchMatrix13` (`M_DCH`), right-hand vector `dchRhs13` (`v_DCH`), nonzero determinant
   `dchMatrix13_det`, linear system verification `dchMatrix13_mulVec_eq_rhs`, and explicit
   coefficients `dchCoeff_zero_six`–`dchCoeff_zero_fourteen`.
5. **Analytic convergence on `|u| < 1`, root test, and partial-sum Cauchy criterion**:
   `dchSeries_onOpenDisc_one` via holomorphic disk continuation (`DiskContinuation`) and Taylor
   extraction (`OpenDiscCalculus`), radius bound `dchSeries_one_le_radius`, genuine complex/real
   ODE solutions `dchSeries_evalSeries_isDCHODESolOn` and `dchSeries_evalAt_isDCHODESolOn`,
   partial-sum convergence and Cauchy equivalence `dchSeries_partialSum_tendsto_and_cauchySeq`,
   and Cauchy–Hadamard root-test theorem `dchSeries_radius_eq_of_tendsto_root`.
-/

public section

namespace Papers.arxiv_2405_16986

open Filter Metric PowerSeries Set
open scoped BigOperators ENNReal Matrix NNReal PowerSeries Topology

/-! ### 1. Double-Confluent Heun Differential Equation -/

section DCHODE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Solution predicate for the general double-confluent Heun differential equation (`heund`) in
normal form on `S ⊆ 𝕜`:
$H'' + \frac{2u^5 - \alpha u^4 - 4u^3 + 2u + \alpha}{(u-1)^3 (u+1)^3} H'
  + \frac{\beta u^2 + (\gamma + 2\alpha) u + \delta}{(u-1)^3 (u+1)^3} H = 0$. -/
def IsDCHODESolOn (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun u ↦ (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
      ((u - 1) ^ 3 * (u + 1) ^ 3))
    (fun u ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3))
    H S

/-- Definitional unfolding of `IsDCHODESolOn`. -/
theorem isDCHODESolOn_def (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsDCHODESolOn α β γ δ H S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun u ↦ (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))
        (fun u ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3))
        H S := by
  rfl

/-- Pointwise characterization of `IsDCHODESolOn`. -/
@[simp, grind =]
theorem isDCHODESolOn_iff (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsDCHODESolOn α β γ δ H S ↔
      ∀ u ∈ S, DifferentiableAt 𝕜 H u ∧ DifferentiableAt 𝕜 (deriv H) u ∧
        deriv (deriv H) u +
          ((2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
            ((u - 1) ^ 3 * (u + 1) ^ 3)) * deriv H u +
          ((β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3)) * H u = 0 := by
  rw [isDCHODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
  simp only [one_mul]

/-- Cleared-denominator form of the general double-confluent Heun differential equation on `S`:
$(u-1)^3 (u+1)^3 H'' + (2u^5 - \alpha u^4 - 4u^3 + 2u + \alpha) H'
  + (\beta u^2 + (\gamma + 2\alpha) u + \delta) H = 0$. -/
def IsClearedDCHODESolOn (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3)
    (fun u ↦ 2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α)
    (fun u ↦ β * u ^ 2 + (γ + 2 * α) * u + δ)
    H S

/-- Definitional unfolding of `IsClearedDCHODESolOn`. -/
theorem isClearedDCHODESolOn_def (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsClearedDCHODESolOn α β γ δ H S =
      ODE.IsSecondOrderLinearODESolOn (fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3)
        (fun u ↦ 2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α)
        (fun u ↦ β * u ^ 2 + (γ + 2 * α) * u + δ)
        H S := by
  rfl

/-- Pointwise characterization of `IsClearedDCHODESolOn`. -/
@[simp, grind =]
theorem isClearedDCHODESolOn_iff (α β γ δ : 𝕜) (H : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsClearedDCHODESolOn α β γ δ H S ↔
      ∀ u ∈ S, DifferentiableAt 𝕜 H u ∧ DifferentiableAt 𝕜 (deriv H) u ∧
        ((u - 1) ^ 3 * (u + 1) ^ 3) * deriv (deriv H) u +
          (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) * deriv H u +
          (β * u ^ 2 + (γ + 2 * α) * u + δ) * H u = 0 := by
  rw [isClearedDCHODESolOn_def]
  exact ODE.isSecondOrderLinearODESolOn_iff _ _ _ H S

/-- Domain monotonicity for `IsDCHODESolOn`. -/
theorem IsDCHODESolOn.mono {α β γ δ : 𝕜} {H : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hH : IsDCHODESolOn α β γ δ H T) (hST : S ⊆ T) :
    IsDCHODESolOn α β γ δ H S :=
  ODE.IsSecondOrderLinearODESolOn.mono hH hST

private lemma dch_denom_ne_zero {u : 𝕜} (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := by
  have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
  exact mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 3 h2)

/-- Away from the irregular singular points `u = 1` and `u = -1`, the normal-form DCH ODE is
equivalent to its cleared-denominator polynomial form. -/
theorem isDCHODESolOn_iff_isClearedDCHODESolOn {α β γ δ : 𝕜} {H : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : ∀ u ∈ S, u ≠ 1 ∧ u ≠ -1) :
    IsDCHODESolOn α β γ δ H S ↔ IsClearedDCHODESolOn α β γ δ H S := by
  rw [isDCHODESolOn_def, isClearedDCHODESolOn_def]
  have hm : ∀ u ∈ S, (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := fun u hu ↦
    dch_denom_ne_zero (hS u hu).1 (hS u hu).2
  have hiff := ODE.isSecondOrderLinearODESolOn_mul_left_iff
    (p₂ := fun _ ↦ (1 : 𝕜))
    (p₁ := fun u ↦ (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
      ((u - 1) ^ 3 * (u + 1) ^ 3))
    (p₀ := fun u ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3))
    (m := fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3) (y := H) hm
  refine hiff.symm.trans ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩ <;>
  · obtain ⟨d1, d2, heq⟩ := h u hu
    refine ⟨d1, d2, ?_⟩
    have hnz := hm u hu
    simp only [mul_one, mul_div_cancel₀ _ hnz] at heq ⊢
    exact heq

end DCHODE

/-! ### 2. Formal Power Series Operator and 7-Term Recurrence -/

section FormalOperator

/-- Formal power series of the leading polynomial `(X - 1)^3 * (X + 1)^3` in the cleared DCH
operator. -/
noncomputable def dchPolyP2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  (X - C 1) ^ 3 * (X + C 1) ^ 3

/-- Definitional unfolding of `dchPolyP2`. -/
theorem dchPolyP2_def (R : Type*) [CommRing R] :
    dchPolyP2 R = (X - C 1) ^ 3 * (X + C 1) ^ 3 := by
  rfl

/-- Expanded polynomial form of `dchPolyP2`. -/
theorem dchPolyP2_eq_expanded (R : Type*) [CommRing R] :
    dchPolyP2 R = (X : R⟦X⟧) ^ 6 - C 3 * X ^ 4 + C 3 * X ^ 2 - 1 := by
  rw [dchPolyP2_def, map_one, show (C (3 : R) : R⟦X⟧) = 3 from map_ofNat C 3]
  ring

variable {R : Type*} [CommRing R]

/-- Formal power series of the first-derivative polynomial coefficient in the cleared DCH
operator. -/
noncomputable def dchPolyP1 (α : R) : R⟦X⟧ :=
  C 2 * X ^ 5 - C α * X ^ 4 - C 4 * X ^ 3 + C 2 * X + C α

/-- Definitional unfolding of `dchPolyP1`. -/
theorem dchPolyP1_def (α : R) :
    dchPolyP1 α = C 2 * X ^ 5 - C α * X ^ 4 - C 4 * X ^ 3 + C 2 * X + C α := by
  rfl

/-- Formal power series of the zero-order polynomial coefficient in the cleared DCH operator. -/
noncomputable def dchPolyP0 (α β γ δ : R) : R⟦X⟧ :=
  C β * X ^ 2 + C (γ + 2 * α) * X + C δ

/-- Definitional unfolding of `dchPolyP0`. -/
theorem dchPolyP0_def (α β γ δ : R) :
    dchPolyP0 α β γ δ = C β * X ^ 2 + C (γ + 2 * α) * X + C δ := by
  rfl

/-- Formal linear differential operator on `R⟦X⟧` corresponding to the cleared double-confluent
Heun equation (`heund`). -/
noncomputable def dchDiffOp (α β γ δ : R) : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.mulLeft R (dchPolyP2 R) ∘ₗ
      (PowerSeries.derivative.toLinearMap ∘ₗ PowerSeries.derivative.toLinearMap) +
    LinearMap.mulLeft R (dchPolyP1 α) ∘ₗ PowerSeries.derivative.toLinearMap +
    LinearMap.mulLeft R (dchPolyP0 α β γ δ)

/-- Definitional unfolding of `dchDiffOp`. -/
theorem dchDiffOp_def (α β γ δ : R) :
    dchDiffOp α β γ δ =
      LinearMap.mulLeft R (dchPolyP2 R) ∘ₗ
          (PowerSeries.derivative.toLinearMap ∘ₗ PowerSeries.derivative.toLinearMap) +
        LinearMap.mulLeft R (dchPolyP1 α) ∘ₗ PowerSeries.derivative.toLinearMap +
        LinearMap.mulLeft R (dchPolyP0 α β γ δ) := by
  rfl

/-- Action of `dchDiffOp` on a formal power series `H : R⟦X⟧`. -/
@[simp]
theorem dchDiffOp_apply (α β γ δ : R) (H : R⟦X⟧) :
    dchDiffOp α β γ δ H =
      ((X - C 1) ^ 3 * (X + C 1) ^ 3) * d⁄dX (d⁄dX H) +
        (C 2 * X ^ 5 - C α * X ^ 4 - C 4 * X ^ 3 + C 2 * X + C α) * d⁄dX H +
        (C β * X ^ 2 + C (γ + 2 * α) * X + C δ) * H := by
  rfl

private lemma coeff_C_mul_X_pow_mul (a : R) (k m : ℕ) (f : R⟦X⟧) :
    coeff m (C a * X ^ k * f) = if k ≤ m then a * coeff (m - k) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul (a : R) (m : ℕ) (f : R⟦X⟧) :
    coeff m (C a * X * f) = if 1 ≤ m then a * coeff (m - 1) f else 0 := by
  simpa using coeff_C_mul_X_pow_mul a 1 m f

private lemma coeff_dchDiffOp_expanded (α β γ δ : R) (H : R⟦X⟧) (m : ℕ) :
    coeff m (dchDiffOp α β γ δ H) =
      coeff m (X ^ 6 * d⁄dX (d⁄dX H)) - coeff m (C 3 * X ^ 4 * d⁄dX (d⁄dX H)) +
        coeff m (C 3 * X ^ 2 * d⁄dX (d⁄dX H)) - coeff m (d⁄dX (d⁄dX H)) +
      (coeff m (C 2 * X ^ 5 * d⁄dX H) - coeff m (C α * X ^ 4 * d⁄dX H) -
        coeff m (C 4 * X ^ 3 * d⁄dX H) + coeff m (C 2 * X * d⁄dX H) +
        coeff m (C α * d⁄dX H)) +
      (coeff m (C β * X ^ 2 * H) + coeff m (C (γ + 2 * α) * X * H) + coeff m (C δ * H)) := by
  rw [dchDiffOp_apply, ← dchPolyP2_def, dchPolyP2_eq_expanded]
  have h1 : ((X : R⟦X⟧) ^ 6 - C 3 * X ^ 4 + C 3 * X ^ 2 - 1) * d⁄dX (d⁄dX H) =
      X ^ 6 * d⁄dX (d⁄dX H) - C 3 * X ^ 4 * d⁄dX (d⁄dX H) +
        C 3 * X ^ 2 * d⁄dX (d⁄dX H) - d⁄dX (d⁄dX H) := by ring
  have h2 : (C 2 * X ^ 5 - C α * X ^ 4 - C 4 * X ^ 3 + C 2 * X + C α) * d⁄dX H =
      C 2 * X ^ 5 * d⁄dX H - C α * X ^ 4 * d⁄dX H - C 4 * X ^ 3 * d⁄dX H +
        C 2 * X * d⁄dX H + C α * d⁄dX H := by ring
  have h3 : (C β * X ^ 2 + C (γ + 2 * α) * X + C δ) * H =
      C β * X ^ 2 * H + C (γ + 2 * α) * X * H + C δ * H := by ring
  rw [h1, h2, h3]
  simp only [map_add, map_sub]

/-- Degree-0 coefficient of `dchDiffOp α β γ δ H`. -/
theorem coeff_dchDiffOp_zero (α β γ δ : R) (H : R⟦X⟧) :
    coeff 0 (dchDiffOp α β γ δ H) =
      δ * coeff 0 H + α * coeff 1 H - 2 * coeff 2 H := by
  rw [coeff_dchDiffOp_expanded]
  simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
    coeff_derivative]
  norm_num
  ring

/-- Degree-1 coefficient of `dchDiffOp α β γ δ H`. -/
theorem coeff_dchDiffOp_one (α β γ δ : R) (H : R⟦X⟧) :
    coeff 1 (dchDiffOp α β γ δ H) =
      (γ + 2 * α) * coeff 0 H + (δ + 2) * coeff 1 H + 2 * α * coeff 2 H - 6 * coeff 3 H := by
  rw [coeff_dchDiffOp_expanded]
  simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
    coeff_derivative]
  norm_num
  ring

/-- Degree-2 coefficient of `dchDiffOp α β γ δ H`. -/
theorem coeff_dchDiffOp_two (α β γ δ : R) (H : R⟦X⟧) :
    coeff 2 (dchDiffOp α β γ δ H) =
      β * coeff 0 H + (γ + 2 * α) * coeff 1 H + (δ + 10) * coeff 2 H +
        3 * α * coeff 3 H - 12 * coeff 4 H := by
  rw [coeff_dchDiffOp_expanded]
  simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
    coeff_derivative]
  norm_num
  ring

/-- Degree-3 coefficient of `dchDiffOp α β γ δ H`. -/
theorem coeff_dchDiffOp_three (α β γ δ : R) (H : R⟦X⟧) :
    coeff 3 (dchDiffOp α β γ δ H) =
      (β - 4) * coeff 1 H + (γ + 2 * α) * coeff 2 H + (δ + 24) * coeff 3 H +
        4 * α * coeff 4 H - 20 * coeff 5 H := by
  rw [coeff_dchDiffOp_expanded]
  simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
    coeff_derivative]
  norm_num
  ring

/-- Degree-`(n + 4)` coefficient of `dchDiffOp α β γ δ H`, yielding the 7-term DCH recurrence
(`recur`). -/
theorem coeff_dchDiffOp_add_four (α β γ δ : R) (H : R⟦X⟧) (n : ℕ) :
    coeff (n + 4) (dchDiffOp α β γ δ H) =
      (n : R) * (n + 1) * coeff n H - α * (n + 1) * coeff (n + 1) H -
        ((n + 2) * (3 * n + 7) - β) * coeff (n + 2) H + (2 * α + γ) * coeff (n + 3) H +
        ((n + 4) * (3 * n + 11) + δ) * coeff (n + 4) H + α * (n + 5) * coeff (n + 5) H -
        (n + 5) * (n + 6) * coeff (n + 6) H := by
  rw [coeff_dchDiffOp_expanded]
  rcases n with _ | _ | k
  · simp only [zero_add, coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
      coeff_derivative]
    norm_num
    ring
  · simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
      coeff_derivative]
    norm_num
    ring
  · simp only [coeff_X_pow_mul', coeff_C_mul_X_pow_mul, coeff_C_mul_X_mul, coeff_C_mul,
      coeff_derivative]
    have h6 : 6 ≤ k + 2 + 4 := by omega
    have h5 : 5 ≤ k + 2 + 4 := by omega
    have h4 : 4 ≤ k + 2 + 4 := by omega
    have h3 : 3 ≤ k + 2 + 4 := by omega
    have h2 : 2 ≤ k + 2 + 4 := by omega
    have h1 : 1 ≤ k + 2 + 4 := by omega
    simp only [h6, h5, h4, h3, h2, h1, ↓reduceIte]
    have hs6 : k + 2 + 4 - 6 = k := by omega
    have hs5 : k + 2 + 4 - 5 = k + 1 := by omega
    have hs4 : k + 2 + 4 - 4 = k + 2 := by omega
    have hs3 : k + 2 + 4 - 3 = k + 3 := by omega
    have hs2 : k + 2 + 4 - 2 = k + 4 := by omega
    have hs1 : k + 2 + 4 - 1 = k + 5 := by omega
    rw [hs6, hs5, hs4, hs3, hs2, hs1]
    push_cast
    ring

/-- **7-term DCH recurrence equivalence (`recur`)**: `dchDiffOp α β γ δ H = 0` holds in `R⟦X⟧`
if and only if the coefficients `b k = coeff k H` satisfy the four initial equations (`k = 0..3`)
and the 7-term recurrence relation for every `n : ℕ`. -/
theorem dchDiffOp_eq_zero_iff_recurrence (α β γ δ : R) (H : R⟦X⟧) :
    dchDiffOp α β γ δ H = 0 ↔
      (δ * coeff 0 H + α * coeff 1 H - 2 * coeff 2 H = 0) ∧
      ((γ + 2 * α) * coeff 0 H + (δ + 2) * coeff 1 H + 2 * α * coeff 2 H -
        6 * coeff 3 H = 0) ∧
      (β * coeff 0 H + (γ + 2 * α) * coeff 1 H + (δ + 10) * coeff 2 H +
        3 * α * coeff 3 H - 12 * coeff 4 H = 0) ∧
      ((β - 4) * coeff 1 H + (γ + 2 * α) * coeff 2 H + (δ + 24) * coeff 3 H +
        4 * α * coeff 4 H - 20 * coeff 5 H = 0) ∧
      ∀ n : ℕ,
        (n : R) * (n + 1) * coeff n H - α * (n + 1) * coeff (n + 1) H -
          ((n + 2) * (3 * n + 7) - β) * coeff (n + 2) H + (2 * α + γ) * coeff (n + 3) H +
          ((n + 4) * (3 * n + 11) + δ) * coeff (n + 4) H + α * (n + 5) * coeff (n + 5) H -
          (n + 5) * (n + 6) * coeff (n + 6) H = 0 := by
  rw [PowerSeries.ext_iff]
  simp only [map_zero]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, fun n ↦ ?_⟩
    · rw [← coeff_dchDiffOp_zero]; exact h 0
    · rw [← coeff_dchDiffOp_one]; exact h 1
    · rw [← coeff_dchDiffOp_two]; exact h 2
    · rw [← coeff_dchDiffOp_three]; exact h 3
    · rw [← coeff_dchDiffOp_add_four]; exact h (n + 4)
  · rintro ⟨h0, h1, h2, h3, hrec⟩ m
    match m with
    | 0 => rw [coeff_dchDiffOp_zero]; exact h0
    | 1 => rw [coeff_dchDiffOp_one]; exact h1
    | 2 => rw [coeff_dchDiffOp_two]; exact h2
    | 3 => rw [coeff_dchDiffOp_three]; exact h3
    | n + 4 => rw [coeff_dchDiffOp_add_four]; exact hrec n

end FormalOperator

/-! ### 3. Unique Formal Power Series Solution and Initial Coefficients -/

section FormalSeriesSolution

variable {𝕜 : Type*} [Field 𝕜]

/-- Coefficient sequence of the formal power series solution to the DCH equation with initial
conditions `b₀, b₁ : 𝕜`. -/
def dchCoeff (α β γ δ b₀ b₁ : 𝕜) : ℕ → 𝕜
  | 0 => b₀
  | 1 => b₁
  | 2 => (δ * b₀ + α * b₁) / 2
  | 3 => ((γ + 2 * α) * b₀ + (δ + 2) * b₁ + 2 * α * dchCoeff α β γ δ b₀ b₁ 2) / 6
  | 4 => (β * b₀ + (γ + 2 * α) * b₁ + (δ + 10) * dchCoeff α β γ δ b₀ b₁ 2 +
      3 * α * dchCoeff α β γ δ b₀ b₁ 3) / 12
  | 5 => ((β - 4) * b₁ + (γ + 2 * α) * dchCoeff α β γ δ b₀ b₁ 2 +
      (δ + 24) * dchCoeff α β γ δ b₀ b₁ 3 + 4 * α * dchCoeff α β γ δ b₀ b₁ 4) / 20
  | n + 6 =>
      ((n : 𝕜) * (n + 1) * dchCoeff α β γ δ b₀ b₁ n -
        α * (n + 1) * dchCoeff α β γ δ b₀ b₁ (n + 1) -
        ((n + 2) * (3 * n + 7) - β) * dchCoeff α β γ δ b₀ b₁ (n + 2) +
        (2 * α + γ) * dchCoeff α β γ δ b₀ b₁ (n + 3) +
        ((n + 4) * (3 * n + 11) + δ) * dchCoeff α β γ δ b₀ b₁ (n + 4) +
        α * (n + 5) * dchCoeff α β γ δ b₀ b₁ (n + 5)) / (((n : 𝕜) + 5) * ((n : 𝕜) + 6))

/-- Constant term of `dchCoeff`. -/
@[simp]
theorem dchCoeff_zero (α β γ δ b₀ b₁ : 𝕜) : dchCoeff α β γ δ b₀ b₁ 0 = b₀ := by rfl

/-- Linear term of `dchCoeff`. -/
@[simp]
theorem dchCoeff_one (α β γ δ b₀ b₁ : 𝕜) : dchCoeff α β γ δ b₀ b₁ 1 = b₁ := by rfl

/-- Recursion equation for `dchCoeff ... 2`. -/
theorem dchCoeff_two_eq (α β γ δ b₀ b₁ : 𝕜) :
    dchCoeff α β γ δ b₀ b₁ 2 = (δ * b₀ + α * b₁) / 2 := by rfl

/-- Recursion equation for `dchCoeff ... 3`. -/
theorem dchCoeff_three_eq (α β γ δ b₀ b₁ : 𝕜) :
    dchCoeff α β γ δ b₀ b₁ 3 =
      ((γ + 2 * α) * b₀ + (δ + 2) * b₁ + 2 * α * dchCoeff α β γ δ b₀ b₁ 2) / 6 := by rfl

/-- Recursion equation for `dchCoeff ... 4`. -/
theorem dchCoeff_four_eq (α β γ δ b₀ b₁ : 𝕜) :
    dchCoeff α β γ δ b₀ b₁ 4 =
      (β * b₀ + (γ + 2 * α) * b₁ + (δ + 10) * dchCoeff α β γ δ b₀ b₁ 2 +
        3 * α * dchCoeff α β γ δ b₀ b₁ 3) / 12 := by rfl

/-- Recursion equation for `dchCoeff ... 5`. -/
theorem dchCoeff_five_eq (α β γ δ b₀ b₁ : 𝕜) :
    dchCoeff α β γ δ b₀ b₁ 5 =
      ((β - 4) * b₁ + (γ + 2 * α) * dchCoeff α β γ δ b₀ b₁ 2 +
        (δ + 24) * dchCoeff α β γ δ b₀ b₁ 3 + 4 * α * dchCoeff α β γ δ b₀ b₁ 4) / 20 := by rfl

/-- 7-term recursion equation for `dchCoeff ... (n + 6)`. -/
theorem dchCoeff_add_six (α β γ δ b₀ b₁ : 𝕜) (n : ℕ) :
    dchCoeff α β γ δ b₀ b₁ (n + 6) =
      ((n : 𝕜) * (n + 1) * dchCoeff α β γ δ b₀ b₁ n -
        α * (n + 1) * dchCoeff α β γ δ b₀ b₁ (n + 1) -
        ((n + 2) * (3 * n + 7) - β) * dchCoeff α β γ δ b₀ b₁ (n + 2) +
        (2 * α + γ) * dchCoeff α β γ δ b₀ b₁ (n + 3) +
        ((n + 4) * (3 * n + 11) + δ) * dchCoeff α β γ δ b₀ b₁ (n + 4) +
        α * (n + 5) * dchCoeff α β γ δ b₀ b₁ (n + 5)) / (((n : 𝕜) + 5) * ((n : 𝕜) + 6)) := by
  rfl

/-- Formal power series solution `∑ bₙ Xⁿ` to the general DCH equation with `b₀, b₁`. -/
noncomputable def dchSeries (α β γ δ b₀ b₁ : 𝕜) : 𝕜⟦X⟧ :=
  PowerSeries.mk (dchCoeff α β γ δ b₀ b₁)

/-- Definitional unfolding of `dchSeries`. -/
theorem dchSeries_def (α β γ δ b₀ b₁ : 𝕜) :
    dchSeries α β γ δ b₀ b₁ = PowerSeries.mk (dchCoeff α β γ δ b₀ b₁) := by rfl

/-- Coefficients of `dchSeries` are given by `dchCoeff`. -/
@[simp]
theorem coeff_dchSeries (α β γ δ b₀ b₁ : 𝕜) (n : ℕ) :
    coeff n (dchSeries α β γ δ b₀ b₁) = dchCoeff α β γ δ b₀ b₁ n := by
  rw [dchSeries_def, coeff_mk]

/-- `dchSeries α β γ δ b₀ b₁` formally satisfies the cleared DCH differential equation. -/
theorem dchDiffOp_dchSeries_eq_zero [CharZero 𝕜] (α β γ δ b₀ b₁ : 𝕜) :
    dchDiffOp α β γ δ (dchSeries α β γ δ b₀ b₁) = 0 := by
  rw [dchDiffOp_eq_zero_iff_recurrence]
  simp only [coeff_dchSeries, dchCoeff_zero, dchCoeff_one]
  refine ⟨?_, ?_, ?_, ?_, fun n ↦ ?_⟩
  · rw [dchCoeff_two_eq]; field_simp; ring
  · rw [dchCoeff_three_eq]; field_simp; ring
  · rw [dchCoeff_four_eq]; field_simp; ring
  · rw [dchCoeff_five_eq]; field_simp; ring
  · rw [dchCoeff_add_six]
    have hnz : (((n : 𝕜) + 5) * ((n : 𝕜) + 6)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (show n + 5 ≠ 0 by omega))
        (by exact_mod_cast (show n + 6 ≠ 0 by omega))
    rw [show ((n : 𝕜) + 5) * ((n : 𝕜) + 6) * (_ / (((n : 𝕜) + 5) * ((n : 𝕜) + 6))) = _ from
      mul_div_cancel₀ _ hnz]
    ring

/-- **Uniqueness of the formal DCH power series solution**: any formal series `H : 𝕜⟦X⟧`
annihilated by `dchDiffOp α β γ δ` with `coeff 0 H = b₀` and `coeff 1 H = b₁` equals
`dchSeries α β γ δ b₀ b₁`. -/
theorem eq_dchSeries_of_dchDiffOp_eq_zero [CharZero 𝕜] {α β γ δ b₀ b₁ : 𝕜} {H : 𝕜⟦X⟧}
    (hH : dchDiffOp α β γ δ H = 0) (hb₀ : coeff 0 H = b₀) (hb₁ : coeff 1 H = b₁) :
    H = dchSeries α β γ δ b₀ b₁ := by
  obtain ⟨e0, e1, e2, e3, erec⟩ := (dchDiffOp_eq_zero_iff_recurrence α β γ δ H).mp hH
  ext k
  rw [coeff_dchSeries]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact hb₀
    | 1 => exact hb₁
    | 2 =>
      rw [dchCoeff_two_eq, ← hb₀, ← hb₁]
      linear_combination -(1 / 2 : 𝕜) * e0
    | 3 =>
      have h2 := ih 2 (by omega)
      rw [dchCoeff_three_eq, ← h2, ← hb₀, ← hb₁]
      linear_combination -(1 / 6 : 𝕜) * e1
    | 4 =>
      have h2 := ih 2 (by omega)
      have h3 := ih 3 (by omega)
      rw [dchCoeff_four_eq, ← h2, ← h3, ← hb₀, ← hb₁]
      linear_combination -(1 / 12 : 𝕜) * e2
    | 5 =>
      have h2 := ih 2 (by omega)
      have h3 := ih 3 (by omega)
      have h4 := ih 4 (by omega)
      rw [dchCoeff_five_eq, ← h2, ← h3, ← h4, ← hb₁]
      linear_combination -(1 / 20 : 𝕜) * e3
    | n + 6 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n + 2) (by omega)
      have h3 := ih (n + 3) (by omega)
      have h4 := ih (n + 4) (by omega)
      have h5 := ih (n + 5) (by omega)
      rw [dchCoeff_add_six, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
      have hnz : (((n : 𝕜) + 5) * ((n : 𝕜) + 6)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (show n + 5 ≠ 0 by omega))
          (by exact_mod_cast (show n + 6 ≠ 0 by omega))
      have heq := erec n
      apply eq_of_sub_eq_zero
      apply (mul_eq_zero.mp ?_).resolve_left hnz
      rw [mul_sub, mul_div_cancel₀ _ hnz]
      linear_combination -heq

/-- Explicit formula for `b₂` when `b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_two (α β γ δ : 𝕜) :
    dchCoeff α β γ δ 1 0 2 = δ / 2 := by
  rw [dchCoeff_two_eq]; ring

/-- Explicit formula for `b₃` when `b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_three [CharZero 𝕜] (α β γ δ : 𝕜) :
    dchCoeff α β γ δ 1 0 3 = ((2 + δ) * α + γ) / 6 := by
  rw [dchCoeff_three_eq, dchCoeff_two]; norm_num; ring

/-- Explicit formula for `b₄` when `b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_four [CharZero 𝕜] (α β γ δ : 𝕜) :
    dchCoeff α β γ δ 1 0 4 = ((2 + δ) * α ^ 2 + α * γ + δ ^ 2 + 10 * δ + 2 * β) / 24 := by
  rw [dchCoeff_four_eq, dchCoeff_two, dchCoeff_three]; norm_num; ring

/-- Explicit formula for `b₅` when `b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_five [CharZero 𝕜] (α β γ δ : 𝕜) :
    dchCoeff α β γ δ 1 0 5 =
      ((2 + δ) * α ^ 3 + α ^ 2 * γ + 2 * α * (δ ^ 2 + 21 * δ + β + 24) +
        4 * γ * (δ + 6)) / 120 := by
  rw [dchCoeff_five_eq, dchCoeff_two, dchCoeff_three, dchCoeff_four]; norm_num; ring

/-- **Source-erratum counterexample (Section 3 initial-value typo)**: choosing the printed swapped
initial conditions `(b₀, b₁) = (0, 1)` at `(α, β, γ, δ) = (0, 0, 0, 2)` yields `b₂ = 0 ≠ 2 / 2`,
whereas `(b₀, b₁) = (1, 0)` gives `b₂ = 2 / 2`. -/
theorem dch_init_zero_one_discrepancy [CharZero 𝕜] :
    dchCoeff (0 : 𝕜) 0 0 2 0 1 2 = 0 ∧
      dchCoeff (0 : 𝕜) 0 0 2 0 1 2 ≠ (2 : 𝕜) / 2 ∧
      dchCoeff (0 : 𝕜) 0 0 2 1 0 2 = (2 : 𝕜) / 2 := by
  have h01 : dchCoeff (0 : 𝕜) 0 0 2 0 1 2 = 0 := by rw [dchCoeff_two_eq]; ring
  have h10 : dchCoeff (0 : 𝕜) 0 0 2 1 0 2 = (2 : 𝕜) / 2 := dchCoeff_two 0 0 0 2
  refine ⟨h01, ?_, h10⟩
  rw [h01]
  norm_num

/-- Mapping coefficients along a field homomorphism `φ : 𝕜 →+* 𝕃` commutes with `dchCoeff`. -/
theorem dchCoeff_map {𝕃 : Type*} [Field 𝕃] (φ : 𝕜 →+* 𝕃)
    (α β γ δ b₀ b₁ : 𝕜) (n : ℕ) :
    φ (dchCoeff α β γ δ b₀ b₁ n) =
      dchCoeff (φ α) (φ β) (φ γ) (φ δ) (φ b₀) (φ b₁) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp [dchCoeff_two_eq, map_ofNat]
    | 3 =>
      rw [dchCoeff_three_eq, dchCoeff_three_eq, ← ih 2 (by omega)]
      simp [map_ofNat]
    | 4 =>
      rw [dchCoeff_four_eq, dchCoeff_four_eq, ← ih 2 (by omega), ← ih 3 (by omega)]
      simp [map_ofNat]
    | 5 =>
      rw [dchCoeff_five_eq, dchCoeff_five_eq, ← ih 2 (by omega), ← ih 3 (by omega),
        ← ih 4 (by omega)]
      simp [map_ofNat]
    | m + 6 =>
      rw [dchCoeff_add_six, dchCoeff_add_six, ← ih m (by omega), ← ih (m + 1) (by omega),
        ← ih (m + 2) (by omega), ← ih (m + 3) (by omega), ← ih (m + 4) (by omega),
        ← ih (m + 5) (by omega)]
      simp [map_ofNat]

/-- Mapping `dchSeries` along a field homomorphism `φ : 𝕜 →+* 𝕃` transforms the parameters
componentwise. -/
theorem dchSeries_map {𝕃 : Type*} [Field 𝕃] (φ : 𝕜 →+* 𝕃)
    (α β γ δ b₀ b₁ : 𝕜) :
    (dchSeries α β γ δ b₀ b₁).map φ =
      dchSeries (φ α) (φ β) (φ γ) (φ δ) (φ b₀) (φ b₁) := by
  ext n
  simp [dchCoeff_map]

end FormalSeriesSolution

/-! ### 4. Matrix Equation and Appendix A Coefficients (`α = 0`) -/

section MatrixAndAppendixA

variable {𝕜 : Type*} [Field 𝕜]

/-- The `13 × 13` lower-triangular matrix `M_DCH` (`coeffmatrixdch`) for the first 15 series
coefficients (`b₂..b₁₄`) of the DCH equation with `α = 0`. -/
def dchMatrix13 (β γ δ : 𝕜) : Matrix (Fin 13) (Fin 13) 𝕜 :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
    else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
    else if j.1 + 3 = i.1 then γ
    else if j.1 + 4 = i.1 then β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
    else if j.1 + 6 = i.1 then ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
    else 0

/-- Definitional unfolding of `dchMatrix13`. -/
theorem dchMatrix13_def (β γ δ : 𝕜) :
    dchMatrix13 β γ δ =
      Matrix.of fun i j ↦
        if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
        else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
        else if j.1 + 3 = i.1 then γ
        else if j.1 + 4 = i.1 then β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
        else if j.1 + 6 = i.1 then ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
        else 0 := by
  rfl

/-- Entrywise characterization of `dchMatrix13`. -/
@[simp]
theorem dchMatrix13_apply (β γ δ : 𝕜) (i j : Fin 13) :
    dchMatrix13 β γ δ i j =
      if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
      else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
      else if j.1 + 3 = i.1 then γ
      else if j.1 + 4 = i.1 then β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
      else if j.1 + 6 = i.1 then ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
      else 0 := by
  rfl

/-- Diagonal entries of `dchMatrix13`: `-(i + 1)(i + 2)` (`-2, -6, ..., -182`). -/
theorem dchMatrix13_diag (β γ δ : 𝕜) (i : Fin 13) :
    dchMatrix13 β γ δ i i = -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜)) := by
  simp [dchMatrix13_apply]

/-- The right-hand side vector `v_DCH` (`coeffvectors`) for the `13 × 13` DCH system. -/
def dchRhs13 (β γ δ : 𝕜) : Fin 13 → 𝕜 :=
  ![-δ, -γ, -β, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `dchRhs13`. -/
theorem dchRhs13_def (β γ δ : 𝕜) :
    dchRhs13 β γ δ = ![-δ, -γ, -β, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rfl

/-- Entries of `dchRhs13` for `i ≥ 3` vanish. -/
@[simp]
theorem dchRhs13_of_three_le (β γ δ : 𝕜) {i : Fin 13} (hi : 3 ≤ i.1) :
    dchRhs13 β γ δ i = 0 := by
  fin_cases i <;> simp_all [dchRhs13_def]

/-- `dchMatrix13` is lower triangular (`M i j = 0` for `i < j`). -/
theorem dchMatrix13_isLowerTriangular (β γ δ : 𝕜) :
    (dchMatrix13 β γ δ).IsLowerTriangular := by
  intro i j hij
  have hlt : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mpr hij
  rw [dchMatrix13_apply]
  split_ifs <;> first | rfl | omega

/-- Determinant of `dchMatrix13`: the product `∏ i : Fin 13, -(i + 1)(i + 2)` of diagonal
entries `-2, -6, ..., -182`. -/
theorem dchMatrix13_det (β γ δ : 𝕜) :
    (dchMatrix13 β γ δ).det =
      ∏ i : Fin 13, -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜)) := by
  rw [Matrix.det_of_isLowerTriangular _ (dchMatrix13_isLowerTriangular β γ δ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact dchMatrix13_diag β γ δ i

/-- In characteristic zero, `dchMatrix13` has nonzero determinant. -/
theorem dchMatrix13_det_ne_zero [CharZero 𝕜] (β γ δ : 𝕜) :
    (dchMatrix13 β γ δ).det ≠ 0 := by
  rw [dchMatrix13_det, Finset.prod_ne_zero_iff]
  intro i _
  exact neg_ne_zero.mpr (mul_ne_zero
    (by exact_mod_cast (show i.1 + 1 ≠ 0 by omega))
    (by exact_mod_cast (show i.1 + 2 ≠ 0 by omega)))

private lemma sum_fin13 (f : Fin 13 → 𝕜) :
    ∑ j : Fin 13, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have hu : (Finset.univ : Finset (Fin 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-- The coefficients `(b₂, ..., b₁₄)` of `dchSeries 0 β γ δ 1 0` satisfy the `13 × 13` matrix
equation `M_DCH * v = v_DCH`. -/
theorem dchMatrix13_mulVec_eq_rhs [CharZero 𝕜] (β γ δ : 𝕜) :
    dchMatrix13 β γ δ *ᵥ (fun i : Fin 13 ↦ dchCoeff 0 β γ δ 1 0 (i.1 + 2)) =
      dchRhs13 β γ δ := by
  obtain ⟨e0, e1, e2, e3, erec⟩ :=
    (dchDiffOp_eq_zero_iff_recurrence (0 : 𝕜) β γ δ (dchSeries 0 β γ δ 1 0)).mp
      (dchDiffOp_dchSeries_eq_zero 0 β γ δ 1 0)
  simp only [coeff_dchSeries, dchCoeff_zero, dchCoeff_one] at e0 e1 e2 e3 erec
  have hrec1 := erec 1
  rw [dchCoeff_one] at hrec1
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin13]
  fin_cases i
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.val_zero, Fin.isValue]; norm_num
    linear_combination -e0
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.val_one, Fin.isValue]; norm_num
    linear_combination -e1
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.val_two, Fin.isValue]; norm_num
    linear_combination e2
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination e3
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 0
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination hrec1
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 2
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 3
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 4
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 5
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 6
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 7
  · simp only [dchMatrix13_apply, dchRhs13_def, Fin.isValue]; norm_num
    linear_combination erec 8

/-- Unique solvability of the `13 × 13` matrix system `M_DCH * x = v_DCH` in characteristic
zero. -/
theorem eq_dchCoeff_of_dchMatrix13_mulVec [CharZero 𝕜] (β γ δ : 𝕜) {x : Fin 13 → 𝕜}
    (hx : dchMatrix13 β γ δ *ᵥ x = dchRhs13 β γ δ) (i : Fin 13) :
    x i = dchCoeff 0 β γ δ 1 0 (i.1 + 2) := by
  have hunit : IsUnit (dchMatrix13 β γ δ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (dchMatrix13_det_ne_zero β γ δ))
  have hinj := Matrix.mulVec_injective_of_isUnit hunit
  have heq : x = fun j : Fin 13 ↦ dchCoeff 0 β γ δ 1 0 (j.1 + 2) :=
    hinj (hx.trans (dchMatrix13_mulVec_eq_rhs β γ δ).symm)
  exact congrFun heq i

section AppendixACoefficients

private lemma dchCoeff_zero_two (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 2 = δ / 2 :=
  dchCoeff_two 0 β γ δ

variable [CharZero 𝕜]

private lemma dchCoeff_zero_three (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 3 = γ / 6 := by
  rw [dchCoeff_three]; ring

private lemma dchCoeff_zero_four (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 4 =
      1 / 24 * δ ^ 2 + 1 / 12 * β + 5 / 12 * δ := by
  rw [dchCoeff_four]; ring

private lemma dchCoeff_zero_five (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 5 = 1 / 30 * (δ + 6) * γ := by
  rw [dchCoeff_five]; ring

/-- Explicit Appendix A formula (`DCHcoeffsini`) for `b₆` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_six (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 6 =
      1 / 720 * δ ^ 3 + 1 / 360 * (7 * β + 136) * δ + 3 / 40 * δ ^ 2 +
        1 / 180 * γ ^ 2 + 11 / 90 * β := by
  rw [dchCoeff_add_six (n := 0), dchCoeff_zero, dchCoeff_zero_two, dchCoeff_zero_three,
    dchCoeff_zero_four]
  norm_num; ring

/-- Explicit Appendix A formula for `b₇` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_seven (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 7 =
      1 / 1680 * (3 * δ ^ 2 + 10 * β + 118 * δ + 360) * γ := by
  rw [dchCoeff_add_six (n := 1), dchCoeff_one, dchCoeff_zero_three, dchCoeff_zero_four,
    dchCoeff_zero_five]
  norm_num; ring

/-- Explicit Appendix A formula for `b₈` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_eight (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 8 =
      1 / 40320 * δ ^ 4 + 1 / 10080 * (11 * β + 1055) * δ ^ 2 + 13 / 3360 * δ ^ 3 +
        1 / 10080 * (7 * δ + 138) * γ ^ 2 + 1 / 672 * β ^ 2 +
        1 / 5040 * (227 * β + 1788) * δ + 61 / 420 * β := by
  rw [dchCoeff_add_six (n := 2), dchCoeff_zero_two, dchCoeff_zero_four, dchCoeff_zero_five,
    dchCoeff_zero_six]
  norm_num; ring

/-- Explicit Appendix A formula for `b₉` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_nine (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 9 =
      1 / 12960 * γ ^ 3 +
        1 / 45360 * (2 * δ ^ 3 + (37 * β + 4888) * δ + 249 * δ ^ 2 + 728 * β + 10080) * γ := by
  rw [dchCoeff_add_six (n := 3), dchCoeff_zero_three, dchCoeff_zero_five, dchCoeff_zero_six,
    dchCoeff_zero_seven]
  norm_num; ring

/-- Explicit Appendix A formula for `b₁₀` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_ten (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 10 =
      1 / 3628800 * δ ^ 5 + 1 / 181440 * (5 * β + 1327) * δ ^ 3 + 17 / 181440 * δ ^ 4 +
        1 / 453600 * (1617 * β + 59956) * δ ^ 2 +
        1 / 907200 * (25 * δ ^ 2 + 116 * β + 2134 * δ + 21168) * γ ^ 2 +
        499 / 113400 * β ^ 2 +
        1 / 907200 * (211 * β ^ 2 + 66464 * β + 307872) * δ + 253 / 1575 * β := by
  rw [dchCoeff_add_six (n := 4), dchCoeff_zero_four, dchCoeff_zero_six, dchCoeff_zero_seven,
    dchCoeff_zero_eight]
  norm_num; ring

/-- Explicit Appendix A formula for `b₁₁` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_eleven (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 11 =
      1 / 997920 * (7 * δ + 288) * γ ^ 3 +
        1 / 7983360 * (5 * δ ^ 4 + 4 * (67 * β + 22171) * δ ^ 2 + 1428 * δ ^ 3 +
          540 * β ^ 2 + 8 * (2923 * β + 144936) * δ + 232128 * β + 1814400) * γ := by
  rw [dchCoeff_add_six (n := 5), dchCoeff_zero_five, dchCoeff_zero_seven, dchCoeff_zero_eight,
    dchCoeff_zero_nine]
  norm_num; ring

/-- Explicit Appendix A formula for `b₁₂` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_twelve (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 12 =
      1 / 479001600 * δ ^ 6 + 1 / 47900160 * (19 * β + 10714) * δ ^ 4 + 1 / 760320 * δ ^ 5 +
        1 / 59875200 * (6997 * β + 697491) * δ ^ 3 + 1 / 1710720 * γ ^ 4 + 1 / 88704 * β ^ 3 +
        1 / 119750400 * (1201 * β ^ 2 + 901274 * β + 18950032) * δ ^ 2 +
        1 / 119750400 * (65 * δ ^ 3 + 2 * (743 * β + 305894) * δ + 14364 * δ ^ 2 +
          60620 * β + 4068000) * γ ^ 2 + 12743 / 1496880 * β ^ 2 +
        1 / 59875200 * (53021 * β ^ 2 + 6155504 * β + 19654560) * δ + 7141 / 41580 * β := by
  rw [dchCoeff_add_six (n := 6), dchCoeff_zero_six, dchCoeff_zero_eight, dchCoeff_zero_nine,
    dchCoeff_zero_ten]
  norm_num; ring

/-- Explicit Appendix A formula for `b₁₃` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_thirteen (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 13 =
      1 / 172972800 * δ ^ 5 * γ + 1 / 1482624 * β * δ ^ 3 * γ + 41 / 12972960 * δ ^ 4 * γ +
        23 / 103783680 * δ ^ 2 * γ ^ 3 + 29 / 4054050 * β ^ 2 * δ * γ +
        1237 / 8108100 * β * δ ^ 2 * γ + 487 / 1081080 * δ ^ 3 * γ +
        31 / 23587200 * β * γ ^ 3 + 2833 / 86486400 * δ * γ ^ 3 +
        239 / 842400 * β ^ 2 * γ + 1329 / 200200 * β * δ * γ +
        109783 / 5896800 * δ ^ 2 * γ + 443 / 655200 * γ ^ 3 + 259 / 5850 * β * γ +
        41101 / 225225 * δ * γ + 3 / 13 * γ := by
  rw [dchCoeff_add_six (n := 7), dchCoeff_zero_seven, dchCoeff_zero_nine, dchCoeff_zero_ten,
    dchCoeff_zero_eleven]
  norm_num; ring

/-- Explicit Appendix A formula (`DCHcoeffsfin`) for `b₁₄` with `α = 0, b₀ = 1, b₁ = 0`. -/
theorem dchCoeff_zero_fourteen (β γ δ : 𝕜) :
    dchCoeff (0 : 𝕜) β γ δ 1 0 14 =
      1 / 87178291200 * δ ^ 7 + 23 / 6227020800 * β * δ ^ 5 + 1 / 83026944 * δ ^ 6 +
        1 / 155675520 * δ ^ 4 * γ ^ 2 + 643 / 3113510400 * β ^ 2 * δ ^ 3 +
        1613 / 778377600 * β * δ ^ 4 + 2363 / 622702080 * δ ^ 5 +
        629 / 1556755200 * β * δ ^ 2 * γ ^ 2 + 751 / 259459200 * δ ^ 3 * γ ^ 2 +
        1 / 23950080 * δ * γ ^ 4 + 4867 / 3632428800 * β ^ 3 * δ +
        20747 / 435891456 * β ^ 2 * δ ^ 2 + 3315787 / 10897286400 * β * δ ^ 3 +
        74447 / 172972800 * δ ^ 4 + 1951 / 1816214400 * β ^ 2 * γ ^ 2 +
        329297 / 5448643200 * β * δ * γ ^ 2 + 868991 / 2724321600 * δ ^ 2 * γ ^ 2 +
        41 / 13970880 * γ ^ 4 + 45581 / 908107200 * β ^ 3 +
        2856013 / 1362160800 * β ^ 2 * δ + 35468519 / 2724321600 * β * δ ^ 2 +
        11459291 / 681080400 * δ ^ 3 + 17039 / 13759200 * β * γ ^ 2 +
        68429 / 7567560 * δ * γ ^ 2 + 1546243 / 113513400 * β ^ 2 +
        15106537 / 113513400 * β * δ + 2080171 / 11351340 * δ ^ 2 +
        28577 / 630630 * γ ^ 2 + 113623 / 630630 * β + 100846 / 315315 * δ := by
  rw [dchCoeff_add_six (n := 8), dchCoeff_zero_eight, dchCoeff_zero_ten, dchCoeff_zero_eleven,
    dchCoeff_zero_twelve]
  norm_num; ring

end AppendixACoefficients

end MatrixAndAppendixA

/-! ### 5. Analytic Convergence on `|u| < 1`, Root Test, and Cauchy Criterion -/

section AnalyticConvergence

private lemma mem_ball_zero_one_ne_pm_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ≠ 1 ∧ z ≠ -1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩

private lemma evalSeries_dchPolyP2 (z : ℂ) :
    (dchPolyP2 ℂ).evalSeries z = (z - 1) ^ 3 * (z + 1) ^ 3 := by
  rw [dchPolyP2_def]
  have h1 : ((X - C 1 : ℂ⟦X⟧) ^ 3).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3
  have h2 : ((X + C 1 : ℂ⟦X⟧) ^ 3).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_X.add (onOpenDisc_C 1)).pow 3
  have hz : ‖z‖ < ‖z‖ + 1 := lt_add_one _
  rw [h1.evalSeries_mul h2 hz, (onOpenDisc_X.sub (onOpenDisc_C 1)).evalSeries_pow 3 hz,
    (onOpenDisc_X.add (onOpenDisc_C 1)).evalSeries_pow 3 hz,
    onOpenDisc_X.evalSeries_sub (onOpenDisc_C 1) hz,
    onOpenDisc_X.evalSeries_add (onOpenDisc_C 1) hz]
  simp only [evalSeries_X, evalSeries_C]

private lemma evalSeries_dchPolyP1 (α z : ℂ) :
    (dchPolyP1 α).evalSeries z = 2 * z ^ 5 - α * z ^ 4 - 4 * z ^ 3 + 2 * z + α := by
  rw [dchPolyP1_def]
  have hz : ‖z‖ < ‖z‖ + 1 := lt_add_one _
  have h5 : (C 2 * X ^ 5 : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)
  have h4 : (C α * X ^ 4 : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_C α).mul (onOpenDisc_X.pow 4)
  have h3 : (C 4 * X ^ 3 : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_C 4).mul (onOpenDisc_X.pow 3)
  have h1 : (C 2 * X : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) := (onOpenDisc_C 2).mul onOpenDisc_X
  have h0 : (C α : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) := onOpenDisc_C α
  rw [(((h5.sub h4).sub h3).add h1).evalSeries_add h0 hz,
    ((h5.sub h4).sub h3).evalSeries_add h1 hz, (h5.sub h4).evalSeries_sub h3 hz,
    h5.evalSeries_sub h4 hz, (onOpenDisc_C 2).evalSeries_mul (onOpenDisc_X.pow 5) hz,
    (onOpenDisc_C α).evalSeries_mul (onOpenDisc_X.pow 4) hz,
    (onOpenDisc_C 4).evalSeries_mul (onOpenDisc_X.pow 3) hz,
    (onOpenDisc_C 2).evalSeries_mul onOpenDisc_X hz,
    onOpenDisc_X.evalSeries_pow 5 hz, onOpenDisc_X.evalSeries_pow 4 hz,
    onOpenDisc_X.evalSeries_pow 3 hz]
  simp only [evalSeries_X, evalSeries_C]

private lemma evalSeries_dchPolyP0 (α β γ δ z : ℂ) :
    (dchPolyP0 α β γ δ).evalSeries z = β * z ^ 2 + (γ + 2 * α) * z + δ := by
  rw [dchPolyP0_def]
  have hz : ‖z‖ < ‖z‖ + 1 := lt_add_one _
  have h2 : (C β * X ^ 2 : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_C β).mul (onOpenDisc_X.pow 2)
  have h1 : (C (γ + 2 * α) * X : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) :=
    (onOpenDisc_C (γ + 2 * α)).mul onOpenDisc_X
  have h0 : (C δ : ℂ⟦X⟧).OnOpenDisc (‖z‖ + 1) := onOpenDisc_C δ
  rw [(h2.add h1).evalSeries_add h0 hz, h2.evalSeries_add h1 hz,
    (onOpenDisc_C β).evalSeries_mul (onOpenDisc_X.pow 2) hz,
    (onOpenDisc_C (γ + 2 * α)).evalSeries_mul onOpenDisc_X hz,
    onOpenDisc_X.evalSeries_pow 2 hz]
  simp only [evalSeries_X, evalSeries_C]

private lemma onOpenDisc_dchPolyP2 (R₀ : ℝ) : (dchPolyP2 ℂ).OnOpenDisc R₀ := by
  rw [dchPolyP2_def]
  exact ((onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3).mul ((onOpenDisc_X.add (onOpenDisc_C 1)).pow 3)

private lemma onOpenDisc_dchPolyP1 (α : ℂ) (R₀ : ℝ) : (dchPolyP1 α).OnOpenDisc R₀ := by
  rw [dchPolyP1_def]
  exact ((((onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)).sub
    ((onOpenDisc_C α).mul (onOpenDisc_X.pow 4))).sub
    ((onOpenDisc_C 4).mul (onOpenDisc_X.pow 3))).add
    ((onOpenDisc_C 2).mul onOpenDisc_X) |>.add (onOpenDisc_C α)

private lemma onOpenDisc_dchPolyP0 (α β γ δ : ℂ) (R₀ : ℝ) :
    (dchPolyP0 α β γ δ).OnOpenDisc R₀ := by
  rw [dchPolyP0_def]
  exact (((onOpenDisc_C β).mul (onOpenDisc_X.pow 2)).add
    ((onOpenDisc_C (γ + 2 * α)).mul onOpenDisc_X)).add (onOpenDisc_C δ)

/-- **Analytic convergence on the open unit disc**: for all complex parameters `α, β, γ, δ` and
initial coefficients `b₀, b₁`, the formal DCH power series `dchSeries α β γ δ b₀ b₁` converges on
the open unit disc `|u| < 1`. -/
theorem dchSeries_onOpenDisc_one (α β γ δ b₀ b₁ : ℂ) :
    (dchSeries α β γ δ b₀ b₁).OnOpenDisc 1 := by
  let a : Fin 2 → ℂ → ℂ := ![
    fun u ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3),
    fun u ↦ (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) / ((u - 1) ^ 3 * (u + 1) ^ 3)]
  have ha : ∀ j : Fin 2, AnalyticOnNhd ℂ (a j) (Metric.ball 0 1) := by
    intro j z hz
    have hne := mem_ball_zero_one_ne_pm_one hz
    have hden_nz : (z - 1) ^ 3 * (z + 1) ^ 3 ≠ 0 := dch_denom_ne_zero hne.1 hne.2
    have hden_ana : AnalyticAt ℂ (fun u : ℂ ↦ (u - 1) ^ 3 * (u + 1) ^ 3) z :=
      ((analyticAt_id.sub analyticAt_const).pow 3).mul
        ((analyticAt_id.add analyticAt_const).pow 3)
    fin_cases j
    · refine AnalyticAt.div ?_ hden_ana hden_nz
      exact ((analyticAt_const.mul (analyticAt_id.pow 2)).add
        (analyticAt_const.mul analyticAt_id)).add analyticAt_const
    · refine AnalyticAt.div ?_ hden_ana hden_nz
      exact ((((analyticAt_const.mul (analyticAt_id.pow 5)).sub
        (analyticAt_const.mul (analyticAt_id.pow 4))).sub
        (analyticAt_const.mul (analyticAt_id.pow 3))).add
        (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  obtain ⟨ψ, hψ_ana, hψ_init, hψ_ode⟩ :=
    PaperLib.ODE.exists_analyticOnNhd_ball_scalar_linear_ode_of_ball (by decide : 1 ≤ 2)
      zero_lt_one ha ![b₀, b₁]
  have hψ_sol : IsDCHODESolOn α β γ δ ψ (Metric.ball 0 1) := by
    rw [isDCHODESolOn_iff]
    intro z hz
    have hana_z := hψ_ana z hz
    have hd1 : DifferentiableAt ℂ ψ z := hana_z.differentiableAt
    have hd2 : DifferentiableAt ℂ (deriv ψ) z := hana_z.deriv.differentiableAt
    refine ⟨hd1, hd2, ?_⟩
    have hode := hψ_ode z hz
    rw [Fin.sum_univ_two, iteratedDeriv_succ, iteratedDeriv_one] at hode
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, iteratedDeriv_one] at hode
    linear_combination hode
  have hψ_clr : IsClearedDCHODESolOn α β γ δ ψ (Metric.ball 0 1) :=
    (isDCHODESolOn_iff_isClearedDCHODESolOn fun _ hz ↦ mem_ball_zero_one_ne_pm_one hz).mp hψ_sol
  have hψ_ode_eval :
      ODE.IsSecondOrderLinearODESolOn (dchPolyP2 ℂ).evalSeries (dchPolyP1 α).evalSeries
        (dchPolyP0 α β γ δ).evalSeries ψ (Metric.ball 0 1) := by
    rw [ODE.isSecondOrderLinearODESolOn_iff]
    intro z hz
    obtain ⟨hd1, hd2, heq⟩ := (isClearedDCHODESolOn_iff α β γ δ ψ _).mp hψ_clr z hz
    rw [evalSeries_dchPolyP2, evalSeries_dchPolyP1, evalSeries_dchPolyP0]
    exact ⟨hd1, hd2, heq⟩
  have hode_tay := (PowerSeries.isSecondOrderLinearODESolOn_taylorAtZero_iff zero_lt_one
    (onOpenDisc_dchPolyP2 1) (onOpenDisc_dchPolyP1 α 1) (onOpenDisc_dchPolyP0 α β γ δ 1)
    hψ_ana).mp hψ_ode_eval
  have hdch_tay : dchDiffOp α β γ δ (PowerSeries.taylorAtZero ψ) = 0 := by
    rw [dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def]
    exact hode_tay
  have hb0 : coeff 0 (PowerSeries.taylorAtZero ψ) = b₀ := by
    simpa [coeff_taylorAtZero] using hψ_init 0
  have hb1 : coeff 1 (PowerSeries.taylorAtZero ψ) = b₁ := by
    simpa [coeff_taylorAtZero, iteratedDeriv_one] using hψ_init 1
  have htay_eq : PowerSeries.taylorAtZero ψ = dchSeries α β γ δ b₀ b₁ :=
    eq_dchSeries_of_dchDiffOp_eq_zero hdch_tay hb0 hb1
  rw [← htay_eq]
  exact PowerSeries.onOpenDisc_taylorAtZero_of_analyticOnNhd zero_lt_one hψ_ana

/-- Lower bound on the convergence radius of `dchSeries` over `ℂ`: `1 ≤ radius`. -/
theorem dchSeries_one_le_radius (α β γ δ b₀ b₁ : ℂ) :
    (1 : ℝ≥0∞) ≤ (dchSeries α β γ δ b₀ b₁).radius := by
  simpa using PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mpr
    (dchSeries_onOpenDisc_one α β γ δ b₀ b₁)

/-- Over `ℝ`, `dchSeries` has convergence radius at least `1`. -/
theorem dchSeries_one_le_radius_real (α β γ δ b₀ b₁ : ℝ) :
    (1 : ℝ≥0∞) ≤ (dchSeries α β γ δ b₀ b₁).radius := by
  have hmap : ((dchSeries α β γ δ b₀ b₁).map Complex.ofRealHom).radius =
      (dchSeries α β γ δ b₀ b₁).radius :=
    PowerSeries.radius_map Complex.ofRealHom fun x ↦ Complex.norm_real x
  rw [← hmap, dchSeries_map]
  exact dchSeries_one_le_radius _ _ _ _ _ _

/-- Over `ℝ`, `dchSeries` lies on the open unit disc `1`. -/
theorem dchSeries_onOpenDisc_one_real (α β γ δ b₀ b₁ : ℝ) :
    (dchSeries α β γ δ b₀ b₁).OnOpenDisc 1 :=
  PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mp
    (by simpa using dchSeries_one_le_radius_real α β γ δ b₀ b₁)

/-- Complex power series evaluation `(dchSeries α β γ δ b₀ b₁).evalSeries` solves the DCH ODE on
`Metric.ball (0 : ℂ) 1`. -/
theorem dchSeries_evalSeries_isDCHODESolOn (α β γ δ b₀ b₁ : ℂ) :
    IsDCHODESolOn α β γ δ (dchSeries α β γ δ b₀ b₁).evalSeries (Metric.ball 0 1) := by
  have hclr_eval := (onOpenDisc_dchPolyP2 1).isSecondOrderLinearODESolOn_evalSeries
    (onOpenDisc_dchPolyP1 α 1) (onOpenDisc_dchPolyP0 α β γ δ 1)
    (dchSeries_onOpenDisc_one α β γ δ b₀ b₁) (by
      have hode := dchDiffOp_dchSeries_eq_zero α β γ δ b₀ b₁
      rw [dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def] at hode
      exact hode)
  have hclr : IsClearedDCHODESolOn α β γ δ (dchSeries α β γ δ b₀ b₁).evalSeries
      (Metric.ball 0 1) := by
    rw [isClearedDCHODESolOn_iff]
    intro z hz
    obtain ⟨hd1, hd2, heq⟩ := (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hclr_eval z hz
    rw [evalSeries_dchPolyP2, evalSeries_dchPolyP1, evalSeries_dchPolyP0] at heq
    exact ⟨hd1, hd2, heq⟩
  exact (isDCHODESolOn_iff_isClearedDCHODESolOn
    fun _ hz ↦ mem_ball_zero_one_ne_pm_one hz).mpr hclr

private lemma evalAt_dchPolyP2_real (x : ℝ) :
    (dchPolyP2 ℝ).evalAt x = (x - 1) ^ 3 * (x + 1) ^ 3 := by
  rw [dchPolyP2_def]
  have hx : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  have h1 : ((X - C 1 : ℝ⟦X⟧) ^ 3).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3
  have h2 : ((X + C 1 : ℝ⟦X⟧) ^ 3).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_X.add (onOpenDisc_C 1)).pow 3
  rw [h1.evalAt_mul h2 hx, (onOpenDisc_X.sub (onOpenDisc_C 1)).evalAt_pow 3 hx,
    (onOpenDisc_X.add (onOpenDisc_C 1)).evalAt_pow 3 hx,
    onOpenDisc_X.evalAt_sub (onOpenDisc_C 1) hx,
    onOpenDisc_X.evalAt_add (onOpenDisc_C 1) hx]
  simp only [evalAt_X, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]

private lemma evalAt_dchPolyP1_real (α x : ℝ) :
    (dchPolyP1 α).evalAt x = 2 * x ^ 5 - α * x ^ 4 - 4 * x ^ 3 + 2 * x + α := by
  rw [dchPolyP1_def]
  have hx : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  have h5 : (C 2 * X ^ 5 : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)
  have h4 : (C α * X ^ 4 : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C α).mul (onOpenDisc_X.pow 4)
  have h3 : (C 4 * X ^ 3 : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C 4).mul (onOpenDisc_X.pow 3)
  have h1 : (C 2 * X : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) := (onOpenDisc_C 2).mul onOpenDisc_X
  have h0 : (C α : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) := onOpenDisc_C α
  rw [(((h5.sub h4).sub h3).add h1).evalAt_add h0 hx,
    ((h5.sub h4).sub h3).evalAt_add h1 hx, (h5.sub h4).evalAt_sub h3 hx,
    h5.evalAt_sub h4 hx, (onOpenDisc_C 2).evalAt_mul (onOpenDisc_X.pow 5) hx,
    (onOpenDisc_C α).evalAt_mul (onOpenDisc_X.pow 4) hx,
    (onOpenDisc_C 4).evalAt_mul (onOpenDisc_X.pow 3) hx,
    (onOpenDisc_C 2).evalAt_mul onOpenDisc_X hx,
    onOpenDisc_X.evalAt_pow 5 hx, onOpenDisc_X.evalAt_pow 4 hx,
    onOpenDisc_X.evalAt_pow 3 hx]
  simp only [evalAt_X, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]

private lemma evalAt_dchPolyP0_real (α β γ δ x : ℝ) :
    (dchPolyP0 α β γ δ).evalAt x = β * x ^ 2 + (γ + 2 * α) * x + δ := by
  rw [dchPolyP0_def]
  have hx : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  have h2 : (C β * X ^ 2 : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C β).mul (onOpenDisc_X.pow 2)
  have h1 : (C (γ + 2 * α) * X : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C (γ + 2 * α)).mul onOpenDisc_X
  have h0 : (C δ : ℝ⟦X⟧).OnOpenDisc (‖x‖ + 1) := onOpenDisc_C δ
  rw [(h2.add h1).evalAt_add h0 hx, h2.evalAt_add h1 hx,
    (onOpenDisc_C β).evalAt_mul (onOpenDisc_X.pow 2) hx,
    (onOpenDisc_C (γ + 2 * α)).evalAt_mul onOpenDisc_X hx,
    onOpenDisc_X.evalAt_pow 2 hx]
  simp only [evalAt_X, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]

private lemma onOpenDisc_dchPolyP2_real (R₀ : ℝ) : (dchPolyP2 ℝ).OnOpenDisc R₀ := by
  rw [dchPolyP2_def]
  exact ((onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3).mul ((onOpenDisc_X.add (onOpenDisc_C 1)).pow 3)

private lemma onOpenDisc_dchPolyP1_real (α : ℝ) (R₀ : ℝ) : (dchPolyP1 α).OnOpenDisc R₀ := by
  rw [dchPolyP1_def]
  exact ((((onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)).sub
    ((onOpenDisc_C α).mul (onOpenDisc_X.pow 4))).sub
    ((onOpenDisc_C 4).mul (onOpenDisc_X.pow 3))).add
    ((onOpenDisc_C 2).mul onOpenDisc_X) |>.add (onOpenDisc_C α)

private lemma onOpenDisc_dchPolyP0_real (α β γ δ : ℝ) (R₀ : ℝ) :
    (dchPolyP0 α β γ δ).OnOpenDisc R₀ := by
  rw [dchPolyP0_def]
  exact (((onOpenDisc_C β).mul (onOpenDisc_X.pow 2)).add
    ((onOpenDisc_C (γ + 2 * α)).mul onOpenDisc_X)).add (onOpenDisc_C δ)

/-- Real power series evaluation `(dchSeries α β γ δ b₀ b₁).evalAt` solves the real DCH ODE on
`Set.Ioo (-1 : ℝ) 1`, and agrees with the complexification via `Complex.ofRealHom`. -/
theorem dchSeries_evalAt_isDCHODESolOn (α β γ δ b₀ b₁ : ℝ) :
    IsDCHODESolOn α β γ δ (dchSeries α β γ δ b₀ b₁).evalAt (Set.Ioo (-1 : ℝ) 1) ∧
      ∀ x : ℝ, (dchSeries (α : ℂ) β γ δ b₀ b₁).evalSeries (x : ℂ) =
        (((dchSeries α β γ δ b₀ b₁).evalAt x : ℝ) : ℂ) := by
  have hreal_disc := dchSeries_onOpenDisc_one_real α β γ δ b₀ b₁
  have hclr_eval := (onOpenDisc_dchPolyP2_real 1).isSecondOrderLinearODESolOn_evalAt
    (onOpenDisc_dchPolyP1_real α 1) (onOpenDisc_dchPolyP0_real α β γ δ 1) hreal_disc (by
      have hode := dchDiffOp_dchSeries_eq_zero α β γ δ b₀ b₁
      rw [dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def] at hode
      exact hode)
  have hclr : IsClearedDCHODESolOn α β γ δ (dchSeries α β γ δ b₀ b₁).evalAt
      (Set.Ioo (-1 : ℝ) 1) := by
    rw [isClearedDCHODESolOn_iff]
    intro x hx
    obtain ⟨hd1, hd2, heq⟩ := (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hclr_eval x hx
    rw [evalAt_dchPolyP2_real, evalAt_dchPolyP1_real, evalAt_dchPolyP0_real] at heq
    exact ⟨hd1, hd2, heq⟩
  have hIoo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≠ 1 ∧ x ≠ -1 := fun x hx ↦
    ⟨hx.2.ne, hx.1.ne'⟩
  refine ⟨(isDCHODESolOn_iff_isClearedDCHODESolOn hIoo).mpr hclr, fun x ↦ ?_⟩
  rw [show dchSeries (α : ℂ) β γ δ b₀ b₁ = (dchSeries α β γ δ b₀ b₁).map Complex.ofRealHom by
      simp [dchSeries_map, Complex.ofRealHom_eq_coe],
    PowerSeries.evalSeries_map_ofReal]

/-- **Partial sums, absolute convergence, and Cauchy criterion**:
1. For `‖z‖ < 1`, the DCH series terms `dchCoeff ... n * z ^ n` are absolutely summable, their
   partial sums `∑ n ∈ Finset.range N, dchCoeff ... n * z ^ n` form a `CauchySeq` and converge
   to `(dchSeries ...).evalSeries z`.
2. Conversely, a complex sequence of partial sums `S N = ∑ n ∈ Finset.range N, a n` converges to
   a finite limit if and only if it is a `CauchySeq` (and for `dchSeries` inside `‖z‖ < 1`,
   `Summable` holds as well). -/
theorem dchSeries_partialSum_tendsto_and_cauchySeq (α β γ δ b₀ b₁ : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (Summable fun n ↦ ‖dchCoeff α β γ δ b₀ b₁ n * z ^ n‖) ∧
      (Summable fun n ↦ dchCoeff α β γ δ b₀ b₁ n * z ^ n) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dchCoeff α β γ δ b₀ b₁ n * z ^ n) atTop
        (𝓝 ((dchSeries α β γ δ b₀ b₁).evalSeries z)) ∧
      CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dchCoeff α β γ δ b₀ b₁ n * z ^ n) ∧
      (∀ a : ℕ → ℂ,
        (∃ S : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 S)) ↔
          CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n)) := by
  have hdisc := dchSeries_onOpenDisc_one α β γ δ b₀ b₁
  have hnorm : Summable fun n ↦ ‖dchCoeff α β γ δ b₀ b₁ n * z ^ n‖ := by
    simpa only [coeff_dchSeries] using hdisc.summable_norm_coeff_mul_pow' hz
  have hsum : HasSum (fun n ↦ dchCoeff α β γ δ b₀ b₁ n * z ^ n)
      ((dchSeries α β γ δ b₀ b₁).evalSeries z) := by
    simpa only [coeff_dchSeries, evalSeries_eq_evalAt, smul_eq_mul] using hdisc.hasSum_evalAt hz
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dchCoeff α β γ δ b₀ b₁ n * z ^ n)
      atTop (𝓝 ((dchSeries α β γ δ b₀ b₁).evalSeries z)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mp hsum
  refine ⟨hnorm, hsum.summable, htend, htend.cauchySeq, fun a ↦ ?_⟩
  exact ⟨fun ⟨S, hS⟩ ↦ hS.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- **Root-test formula**: if `‖bₙ‖₊ ^ (1 / n)` converges in `ℝ≥0∞` to `L` (finite or `⊤`),
then `(dchSeries α β γ δ b₀ b₁).radius = L⁻¹` (equivalently `1 / L`), and moreover `L ≤ 1`. -/
theorem dchSeries_radius_eq_of_tendsto_root (α β γ δ b₀ b₁ : ℂ) {L : ℝ≥0∞}
    (hL : Tendsto (fun n : ℕ ↦ ((‖dchCoeff α β γ δ b₀ b₁ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 L)) :
    (dchSeries α β γ δ b₀ b₁).radius = L⁻¹ ∧ L ≤ 1 := by
  have hinv := PowerSeries.radius_inv_eq_limsup (f := dchSeries α β γ δ b₀ b₁)
  simp only [coeff_dchSeries] at hinv
  rw [hL.limsup_eq] at hinv
  have hrad : (dchSeries α β γ δ b₀ b₁).radius = L⁻¹ := by
    simpa only [inv_inv] using congrArg Inv.inv hinv
  refine ⟨hrad, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ L⁻¹ := by
    rw [← hrad]
    exact dchSeries_one_le_radius α β γ δ b₀ b₁
  simpa only [inv_inv, inv_one] using ENNReal.inv_le_inv.mpr h1

/-- Cauchy–Hadamard `liminf` formula specialized to `dchSeries`. -/
theorem dchSeries_radius_eq_liminf (α β γ δ b₀ b₁ : ℂ) :
    (dchSeries α β γ δ b₀ b₁).radius =
      liminf (fun n : ℕ ↦ (1 / (‖dchCoeff α β γ δ b₀ b₁ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
        atTop := by
  simpa only [coeff_dchSeries] using PowerSeries.radius_eq_liminf (f := dchSeries α β γ δ b₀ b₁)

end AnalyticConvergence

end Papers.arxiv_2405_16986
