module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15330.ODEStability
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric Equilibria and Multistability in Coupled Two-Population Contagion

Formalization in Lean under standard Lean axioms of Sections 4.1.4 and 4.2 of Kiss, Bick, and Simon,
*Decoding how higher-order network interactions shape complex contagion dynamics*
(`arXiv:2410.15330v1`), covering rational and Vieta elimination for nonsymmetric equilibria under
symmetric coupling, general quartic steady-state elimination under asymmetric coupling, a
box-certification criterion for locally asymptotically stable equilibria, and constructive
proofs of four coexisting locally asymptotically stable equilibria in both the symmetric and
nonsymmetric parameter regimes.

## Main declarations

- **Asymmetric two-population vector field and Jacobian**: `asymmTwoPopField`,
  `asymmTwoPopField_def`, `asymmTwoPopField_zero`, `asymmTwoPopField_one`,
  `asymmTwoPopField_origin`, `contDiff_asymmTwoPopField`, `asymmTwoPopJacobian`,
  `asymmTwoPopJacobian_def`, `asymmTwoPopJacobian_apply`, `hasFDerivAt_asymmTwoPopField`.
- **Symmetric-coupling rational and Vieta elimination (Section 4.1.4)**:
  `symmElimination_eq`, `symmElimination_of_steadyState`, `vietaElimination_iff`,
  `vietaRoots_mem_Ioo_iff`, `vietaRoots_explicit`.
- **General nonsymmetric quartic elimination (Section 4.2)**:
  `nonsymmElimination_eq`, `nonsymmSteadyState_iff`, `nonsymmElimination_of_steadyState`,
  `nonsymmElimination_exists_tau_iff`, `nonsymmElimination_quartic_eq`,
  `nonsymmSteadyState_quartic`.
- **Box certification and four-equilibrium multistability**:
  `asymmFirstElimY2`, `asymmFirstElimY2_def`, `asymmFirstElimY2_apply`,
  `asymmTwoPopField_zero_eq_zero_iff`, `asymmFirstElimY2Lower`, `asymmFirstElimY2Lower_def`,
  `asymmFirstElimY2Lower_apply`, `asymmFirstElimY2Upper`, `asymmFirstElimY2Upper_def`,
  `asymmFirstElimY2Upper_apply`, `reducedSecondCoord`, `reducedSecondCoord_def`,
  `reducedSecondCoord_apply`, `exists_locallyAsymptoticallyStable_asymmTwoPop_of_box`,
  `origin_isLocallyAsymptoticallyStable_asymmTwoPop`, `symm_figure7_four_stable_equilibria`,
  `nonsymm_figure8_four_stable_equilibria`.

## Source correspondence

- Section 4.1.4 (`\label{individual based _2groups_symm_ss}`, lines 1138–1189):
  `symmElimination_eq`, `symmElimination_of_steadyState`, `vietaElimination_iff`,
  `vietaRoots_mem_Ioo_iff`, `vietaRoots_explicit`.
- Figures 7–8:
  `symm_figure7_four_stable_equilibria`.
- Section 4.2 (`\label{individual based _2groups_ss}`, lines 1223–1245):
  `nonsymmElimination_eq`, `nonsymmSteadyState_iff`, `nonsymmElimination_of_steadyState`,
  `nonsymmElimination_exists_tau_iff`, `nonsymmElimination_quartic_eq`,
  `nonsymmSteadyState_quartic`.
- Figure 9:
  `nonsymm_figure8_four_stable_equilibria`.

## Formalization Notes

In Section 4.2 (`\label{fig:non_symmetric_bif_phaseplane}` caption and surrounding text,
`arXiv:2410.15330v1`), for the nonsymmetric parameter set $d_1 = 4$, $d_2 = 3$, $d_3 = 4$,
$d_4 = 5$, $h_1 = 1$, $h_2 = 1.01$, $\gamma = 1$, $\beta = 3.85$, the domain of $\tau$
supporting 8 nontrivial steady states (3 of which are locally asymptotically stable, giving 4
coexisting locally asymptotically stable equilibria together with the origin) lies below the
fold bifurcation near $\tau \approx 0.02929$ rather than at $\tau = 0.03$ (where only 6
nontrivial steady states, 2 of them stable, remain); `nonsymm_figure8_four_stable_equilibria`
therefore instantiates the 4-stable-equilibrium regime at $\tau = 7/250 = 0.028$ inside that
domain.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2410_15330

/-! ### 1. Planar Vector Field and Jacobian for General Two-Population Contagion -/

section VectorFieldAndJacobian

/-- Planar SIS vector field with pairwise and three-body interactions for two coupled
populations with general coupling degrees `d₁, d₂, d₃, d₄`, triangle counts `h₁, h₂`, recovery
rate `γ`, three-body rate `β`, and pairwise transmission rate `τ`. -/
@[expose] def asymmTwoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0,
    τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1]

/-- Definitional equation for `asymmTwoPopField`. -/
theorem asymmTwoPopField_def (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y : Fin 2 → ℝ ↦
      ![τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0,
        τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1] := rfl

/-- First coordinate of `asymmTwoPopField`. -/
@[simp, grind =]
theorem asymmTwoPopField_zero (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 0 =
      τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0 := rfl

/-- Second coordinate of `asymmTwoPopField`. -/
@[simp, grind =]
theorem asymmTwoPopField_one (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 1 =
      τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1 := rfl

/-- The disease-free state `0` is an equilibrium of `asymmTwoPopField`. -/
theorem asymmTwoPopField_origin (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Smoothness (`C^n`) of `asymmTwoPopField` for every order `n`. -/
theorem contDiff_asymmTwoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) := by
  refine contDiff_finTwo_of_coords ?_ ?_
  · simp only [asymmTwoPopField_zero]
    have h0 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_finTwo_coord_zero
    have h1 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_finTwo_coord_one
    fun_prop
  · simp only [asymmTwoPopField_one]
    have h0 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_finTwo_coord_zero
    have h1 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_finTwo_coord_one
    fun_prop

/-- Explicit `2 × 2` Jacobian matrix of `asymmTwoPopField` at `y`. -/
@[expose] def asymmTwoPopJacobian (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then
        τ * d₁ * (1 - y 0) - τ * (d₁ * y 0 + d₂ * y 1) +
          β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
      else
        τ * d₂ * (1 - y 0)
    else
      if j = 0 then
        τ * d₃ * (1 - y 1)
      else
        τ * d₄ * (1 - y 1) - τ * (d₃ * y 0 + d₄ * y 1) +
          β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ

/-- Definitional equation for `asymmTwoPopJacobian`. -/
theorem asymmTwoPopJacobian_def (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y : Fin 2 → ℝ ↦
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then
            τ * d₁ * (1 - y 0) - τ * (d₁ * y 0 + d₂ * y 1) +
              β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
          else
            τ * d₂ * (1 - y 0)
        else
          if j = 0 then
            τ * d₃ * (1 - y 1)
          else
            τ * d₄ * (1 - y 1) - τ * (d₃ * y 0 + d₄ * y 1) +
              β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ := rfl

/-- Entrywise evaluation of `asymmTwoPopJacobian`. -/
@[simp, grind =]
theorem asymmTwoPopJacobian_apply (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) (i j : Fin 2) :
    asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y i j =
      if i = 0 then
        if j = 0 then
          τ * d₁ * (1 - y 0) - τ * (d₁ * y 0 + d₂ * y 1) +
            β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
        else
          τ * d₂ * (1 - y 0)
      else
        if j = 0 then
          τ * d₃ * (1 - y 1)
        else
          τ * d₄ * (1 - y 1) - τ * (d₃ * y 0 + d₄ * y 1) +
            β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ := rfl

private lemma hasFDerivAt_asymmCoord {u v : (Fin 2 → ℝ) → ℝ} {u' v' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {y₀ : Fin 2 → ℝ} (hu : HasFDerivAt u u' y₀) (hv : HasFDerivAt v v' y₀)
    (a b h γ τ : ℝ) :
    HasFDerivAt
      (fun y ↦ τ * (1 - u y) * (a * u y + b * v y) + h * (1 - u y) * u y ^ 2 - γ * u y)
      ((τ * a * (1 - u y₀) - τ * (a * u y₀ + b * v y₀) +
        h * (2 * u y₀ - 3 * u y₀ ^ 2) - γ) • u' + (τ * b * (1 - u y₀)) • v') y₀ := by
  have h1u : HasFDerivAt (fun y ↦ 1 - u y) (-u') y₀ := by
    convert (hasFDerivAt_const (1 : ℝ) y₀).sub hu using 1
    simp
  have hlin : HasFDerivAt (fun y ↦ a * u y + b * v y) (a • u' + b • v') y₀ :=
    (hu.const_mul a).add (hv.const_mul b)
  have hpair : HasFDerivAt (fun y ↦ τ * (1 - u y) * (a * u y + b * v y))
      ((τ * (1 - u y₀)) • (a • u' + b • v') +
        (a * u y₀ + b * v y₀) • (τ • (-u'))) y₀ :=
    (h1u.const_mul τ).mul hlin
  have htri : HasFDerivAt (fun y ↦ h * (1 - u y) * u y ^ 2)
      ((h * (1 - u y₀)) • (((2 : ℕ) • u y₀ ^ (2 - 1)) • u') +
        (u y₀ ^ 2) • (h • (-u'))) y₀ :=
    (h1u.const_mul h).mul (hu.pow 2)
  convert (hpair.add htri).sub (hu.const_mul γ) using 1
  ext w
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of `asymmTwoPopField` at `y₀` given by `asymmTwoPopJacobian`. -/
theorem hasFDerivAt_asymmTwoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y₀ : Fin 2 → ℝ) :
    HasFDerivAt (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ)
      (asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₀).mulVecLin.toContinuousLinearMap y₀ := by
  refine hasFDerivAt_finTwo_matrix _ ?_ ?_
  · simpa [asymmTwoPopField_zero, asymmTwoPopJacobian_apply] using
      hasFDerivAt_asymmCoord (hasFDerivAt_finTwo_coord_zero y₀)
        (hasFDerivAt_finTwo_coord_one y₀) d₁ d₂ (β * h₁) γ τ
  · convert (hasFDerivAt_asymmCoord (hasFDerivAt_finTwo_coord_one y₀)
        (hasFDerivAt_finTwo_coord_zero y₀) d₄ d₃ (β * h₂) γ τ) using 1
    · ext y
      simp only [asymmTwoPopField_one]
      ring
    · ext w
      simp only [asymmTwoPopJacobian_apply, ↓reduceIte, one_ne_zero,
        add_apply, smul_apply, smul_eq_mul]
      ring

end VectorFieldAndJacobian

/-! ### 2. Symmetric-Coupling Rational and Vieta Elimination (Section 4.1.4) -/

section SymmetricVietaElimination

/-- Rational elimination identity for steady states of the symmetrically coupled two-population
system, factoring out the diagonal difference `y₂ - y₁`. -/
theorem symmElimination_eq (d₁ d₂ h₁ γ β y₁ y₂ : ℝ) (hy₁ : y₁ ≠ 1) (hy₂ : y₂ ≠ 1) :
    (d₁ * y₁ + d₂ * y₂) * (γ * y₂ / (1 - y₂) - β * h₁ * y₂ ^ 2) -
      (d₂ * y₁ + d₁ * y₂) * (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2) =
      (y₂ - y₁) *
        (γ * (d₂ * (y₁ + y₂) + (d₁ - d₂) * y₁ * y₂) / ((1 - y₁) * (1 - y₂)) -
          β * h₁ * ((d₁ - d₂) * y₁ * y₂ + d₂ * (y₁ + y₂) ^ 2)) := by
  have h1 : 1 - y₁ ≠ 0 := sub_ne_zero.mpr hy₁.symm
  have h2 : 1 - y₂ ≠ 0 := sub_ne_zero.mpr hy₂.symm
  field_simp
  ring

/-- Any nonsymmetric steady state `(y₁, y₂)` (`y₁ ≠ y₂`, `y₁ ≠ 1`, `y₂ ≠ 1`) of the symmetric
two-population equations satisfies the reduced rational relation after eliminating `τ`. -/
theorem symmElimination_of_steadyState (d₁ d₂ h₁ γ β τ y₁ y₂ : ℝ)
    (hy₁ : y₁ ≠ 1) (hy₂ : y₂ ≠ 1) (hne : y₁ ≠ y₂)
    (hss₁ : τ * (d₁ * y₁ + d₂ * y₂) = γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2)
    (hss₂ : τ * (d₂ * y₁ + d₁ * y₂) = γ * y₂ / (1 - y₂) - β * h₁ * y₂ ^ 2) :
    γ * (d₂ * (y₁ + y₂) + (d₁ - d₂) * y₁ * y₂) / ((1 - y₁) * (1 - y₂)) =
      β * h₁ * ((d₁ - d₂) * y₁ * y₂ + d₂ * (y₁ + y₂) ^ 2) := by
  have h0 :
      (d₁ * y₁ + d₂ * y₂) * (γ * y₂ / (1 - y₂) - β * h₁ * y₂ ^ 2) -
        (d₂ * y₁ + d₁ * y₂) * (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2) = 0 := by
    rw [← hss₁, ← hss₂]
    ring
  rw [symmElimination_eq d₁ d₂ h₁ γ β y₁ y₂ hy₁ hy₂, mul_eq_zero] at h0
  rcases h0 with hdiff | hfac
  · exact False.elim (hne (sub_eq_zero.mp hdiff).symm)
  · exact sub_eq_zero.mp hfac

/-- Vieta-coordinate equivalence (`d = d₁ / d₂`, `B = β * h₁ / γ`, `x = (y₁ + y₂) / 2`,
`z = y₁ * y₂`) for the reduced rational steady-state equation. -/
theorem vietaElimination_iff (d₁ d₂ h₁ γ β y₁ y₂ : ℝ)
    (hd₂ : d₂ ≠ 0) (hγ : γ ≠ 0) (hy₁ : y₁ ≠ 1) (hy₂ : y₂ ≠ 1) :
    (γ * (d₂ * (y₁ + y₂) + (d₁ - d₂) * y₁ * y₂) / ((1 - y₁) * (1 - y₂)) =
      β * h₁ * ((d₁ - d₂) * y₁ * y₂ + d₂ * (y₁ + y₂) ^ 2)) ↔
    (2 * ((y₁ + y₂) / 2) + (d₁ / d₂ - 1) * (y₁ * y₂)) /
        (1 - 2 * ((y₁ + y₂) / 2) + y₁ * y₂) =
      (β * h₁ / γ) * ((d₁ / d₂ - 1) * (y₁ * y₂) + 4 * ((y₁ + y₂) / 2) ^ 2) := by
  have h1 : 1 - y₁ ≠ 0 := sub_ne_zero.mpr hy₁.symm
  have h2 : 1 - y₂ ≠ 0 := sub_ne_zero.mpr hy₂.symm
  have hid :
      (2 * ((y₁ + y₂) / 2) + (d₁ / d₂ - 1) * (y₁ * y₂)) /
          (1 - 2 * ((y₁ + y₂) / 2) + y₁ * y₂) -
        (β * h₁ / γ) * ((d₁ / d₂ - 1) * (y₁ * y₂) + 4 * ((y₁ + y₂) / 2) ^ 2) =
      (γ * (d₂ * (y₁ + y₂) + (d₁ - d₂) * y₁ * y₂) / ((1 - y₁) * (1 - y₂)) -
        β * h₁ * ((d₁ - d₂) * y₁ * y₂ + d₂ * (y₁ + y₂) ^ 2)) / (γ * d₂) := by
    have heq : 1 - 2 * ((y₁ + y₂) / 2) + y₁ * y₂ = (1 - y₁) * (1 - y₂) := by ring
    rw [heq]
    field_simp
    ring
  rw [← sub_eq_zero]
  nth_rw 2 [← sub_eq_zero]
  rw [hid, div_eq_zero_iff]
  simp [mul_ne_zero hγ hd₂]

/-- Explicit quadratic-formula roots `x ± √(x² - z)` in `(0, 1)` for Vieta coordinates `(x, z)`
satisfying `0 < x`, `0 < z`, `2 * x - 1 < z`, `z < x ^ 2`, and `x ^ 2 < 1`. -/
theorem vietaRoots_explicit (x z : ℝ)
    (hx : 0 < x) (hz : 0 < z) (hlow : 2 * x - 1 < z) (hhigh : z < x ^ 2) (hx1 : x ^ 2 < 1) :
    x - Real.sqrt (x ^ 2 - z) ∈ Set.Ioo 0 1 ∧
      x + Real.sqrt (x ^ 2 - z) ∈ Set.Ioo 0 1 ∧
      x - Real.sqrt (x ^ 2 - z) < x + Real.sqrt (x ^ 2 - z) ∧
      (x - Real.sqrt (x ^ 2 - z)) + (x + Real.sqrt (x ^ 2 - z)) = 2 * x ∧
      (x - Real.sqrt (x ^ 2 - z)) * (x + Real.sqrt (x ^ 2 - z)) = z := by
  set s : ℝ := Real.sqrt (x ^ 2 - z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hhigh)
  have hs_sq : s ^ 2 = x ^ 2 - z := Real.sq_sqrt (sub_nonneg.mpr hhigh.le)
  have hx_lt_one : x < 1 := by nlinarith
  have hs_lt_x : s < x := by nlinarith
  have hxs_lt_one : x + s < 1 := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hxs_lt_one⟩, by linarith, by ring, ?_⟩
  linear_combination -hs_sq

/-- Existence of distinct real roots `y₁ ≠ y₂` in `(0, 1)` with `y₁ + y₂ = 2 * x` and
`y₁ * y₂ = z` if and only if `0 < x ∧ 0 < z ∧ 2 * x - 1 < z ∧ z < x ^ 2 ∧ x ^ 2 < 1`. -/
theorem vietaRoots_mem_Ioo_iff (x z : ℝ) :
    (∃ y₁ y₂ : ℝ, y₁ ∈ Set.Ioo 0 1 ∧ y₂ ∈ Set.Ioo 0 1 ∧ y₁ ≠ y₂ ∧
      y₁ + y₂ = 2 * x ∧ y₁ * y₂ = z) ↔
    0 < x ∧ 0 < z ∧ 2 * x - 1 < z ∧ z < x ^ 2 ∧ x ^ 2 < 1 := by
  constructor
  · rintro ⟨y₁, y₂, hy₁, hy₂, hne, hsum, hprod⟩
    have hx : 0 < x := by linarith [hy₁.1, hy₂.1]
    have hz : 0 < z := by rw [← hprod]; exact mul_pos hy₁.1 hy₂.1
    have h12 : 0 < (1 - y₁) * (1 - y₂) := mul_pos (sub_pos.mpr hy₁.2) (sub_pos.mpr hy₂.2)
    have hlow : 2 * x - 1 < z := by nlinarith
    have hsq : 0 < (y₁ - y₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hhigh : z < x ^ 2 := by nlinarith
    have hx1 : x ^ 2 < 1 := by nlinarith [hy₁.2, hy₂.2]
    exact ⟨hx, hz, hlow, hhigh, hx1⟩
  · rintro ⟨hx, hz, hlow, hhigh, hx1⟩
    obtain ⟨hy₁, hy₂, hlt, hsum, hprod⟩ := vietaRoots_explicit x z hx hz hlow hhigh hx1
    exact ⟨_, _, hy₁, hy₂, hlt.ne, hsum, hprod⟩

end SymmetricVietaElimination

/-! ### 3. General Nonsymmetric Quartic Elimination (Section 4.2) -/

section NonsymmetricQuarticElimination

/-- Rational identity eliminating `τ` between the two steady-state equations of
`asymmTwoPopField` for `y₁ ≠ 1` and `y₂ ≠ 1`. -/
theorem nonsymmElimination_eq (d₁ d₂ d₃ d₄ h₁ h₂ γ β y₁ y₂ : ℝ)
    (hy₁ : y₁ ≠ 1) (hy₂ : y₂ ≠ 1) :
    (d₁ * y₁ + d₂ * y₂) * (γ * y₂ / (1 - y₂) - β * h₂ * y₂ ^ 2) -
      (d₃ * y₁ + d₄ * y₂) * (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2) =
      (γ * ((d₁ - d₄) * y₁ * y₂ + d₂ * y₂ ^ 2 - d₃ * y₁ ^ 2 +
        (d₃ - d₁) * y₁ ^ 2 * y₂ + (d₄ - d₂) * y₁ * y₂ ^ 2) -
       β * (h₂ * d₂ * y₂ ^ 3 - h₁ * d₃ * y₁ ^ 3 +
        h₂ * d₁ * y₁ * y₂ ^ 2 - h₁ * d₄ * y₁ ^ 2 * y₂) * (1 - y₁) * (1 - y₂)) /
      ((1 - y₁) * (1 - y₂)) := by
  have h1 : 1 - y₁ ≠ 0 := sub_ne_zero.mpr hy₁.symm
  have h2 : 1 - y₂ ≠ 0 := sub_ne_zero.mpr hy₂.symm
  field_simp
  ring

/-- Characterization of steady states `asymmTwoPopField ... y = 0` for `y 0 ≠ 1` and `y 1 ≠ 1` in
terms of the separated rational equations. -/
theorem nonsymmSteadyState_iff (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ)
    (hy₀ : y 0 ≠ 1) (hy₁ : y 1 ≠ 1) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y = 0 ↔
      τ * (d₁ * y 0 + d₂ * y 1) = γ * y 0 / (1 - y 0) - β * h₁ * y 0 ^ 2 ∧
      τ * (d₃ * y 0 + d₄ * y 1) = γ * y 1 / (1 - y 1) - β * h₂ * y 1 ^ 2 := by
  have h0 : 1 - y 0 ≠ 0 := sub_ne_zero.mpr hy₀.symm
  have h1 : 1 - y 1 ≠ 0 := sub_ne_zero.mpr hy₁.symm
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, asymmTwoPopField_zero, asymmTwoPopField_one]
  constructor
  · rintro ⟨e0, e1⟩
    refine ⟨?_, ?_⟩
    · field_simp
      linear_combination e0
    · field_simp
      linear_combination e1
  · rintro ⟨e0, e1⟩
    refine ⟨?_, ?_⟩
    · have e0' : τ * (d₁ * y 0 + d₂ * y 1) * (1 - y 0) =
          γ * y 0 - β * h₁ * y 0 ^ 2 * (1 - y 0) := by
        field_simp at e0
        linear_combination e0
      linear_combination e0'
    · have e1' : τ * (d₃ * y 0 + d₄ * y 1) * (1 - y 1) =
          γ * y 1 - β * h₂ * y 1 ^ 2 * (1 - y 1) := by
        field_simp at e1
        linear_combination e1
      linear_combination e1'

/-- Any steady state `y` of `asymmTwoPopField` with `y 0 ≠ 1` and `y 1 ≠ 1` satisfies the
eliminated polynomial relation between `y 0` and `y 1`. -/
theorem nonsymmElimination_of_steadyState (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ)
    (hy₀ : y 0 ≠ 1) (hy₁ : y 1 ≠ 1)
    (hss : asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y = 0) :
    γ * ((d₁ - d₄) * y 0 * y 1 + d₂ * y 1 ^ 2 - d₃ * y 0 ^ 2 +
      (d₃ - d₁) * y 0 ^ 2 * y 1 + (d₄ - d₂) * y 0 * y 1 ^ 2) =
    β * (h₂ * d₂ * y 1 ^ 3 - h₁ * d₃ * y 0 ^ 3 +
      h₂ * d₁ * y 0 * y 1 ^ 2 - h₁ * d₄ * y 0 ^ 2 * y 1) * (1 - y 0) * (1 - y 1) := by
  obtain ⟨hss₁, hss₂⟩ := (nonsymmSteadyState_iff d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y hy₀ hy₁).mp hss
  have h0 :
      (d₁ * y 0 + d₂ * y 1) * (γ * y 1 / (1 - y 1) - β * h₂ * y 1 ^ 2) -
        (d₃ * y 0 + d₄ * y 1) * (γ * y 0 / (1 - y 0) - β * h₁ * y 0 ^ 2) = 0 := by
    rw [← hss₁, ← hss₂]
    ring
  rw [nonsymmElimination_eq d₁ d₂ d₃ d₄ h₁ h₂ γ β (y 0) (y 1) hy₀ hy₁, div_eq_zero_iff] at h0
  rcases h0 with hnum | hden
  · exact sub_eq_zero.mp hnum
  · exact False.elim (mul_ne_zero (sub_ne_zero.mpr hy₀.symm) (sub_ne_zero.mpr hy₁.symm) hden)

/-- When `d₁ * y₁ + d₂ * y₂ ≠ 0`, `y₁ ≠ 1`, and `y₂ ≠ 1`, there exists `τ : ℝ` making
`![y₁, y₂]` a steady state of `asymmTwoPopField` if and only if the eliminated polynomial relation
holds. -/
theorem nonsymmElimination_exists_tau_iff (d₁ d₂ d₃ d₄ h₁ h₂ γ β y₁ y₂ : ℝ)
    (hd₁₂ : d₁ * y₁ + d₂ * y₂ ≠ 0) (hy₁ : y₁ ≠ 1) (hy₂ : y₂ ≠ 1) :
    (∃ τ : ℝ, asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ ![y₁, y₂] = 0) ↔
      γ * ((d₁ - d₄) * y₁ * y₂ + d₂ * y₂ ^ 2 - d₃ * y₁ ^ 2 +
        (d₃ - d₁) * y₁ ^ 2 * y₂ + (d₄ - d₂) * y₁ * y₂ ^ 2) =
      β * (h₂ * d₂ * y₂ ^ 3 - h₁ * d₃ * y₁ ^ 3 +
        h₂ * d₁ * y₁ * y₂ ^ 2 - h₁ * d₄ * y₁ ^ 2 * y₂) * (1 - y₁) * (1 - y₂) := by
  constructor
  · rintro ⟨τ, hss⟩
    exact nonsymmElimination_of_steadyState d₁ d₂ d₃ d₄ h₁ h₂ γ β τ ![y₁, y₂] hy₁ hy₂ hss
  · intro heq
    refine ⟨(γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2) / (d₁ * y₁ + d₂ * y₂), ?_⟩
    rw [nonsymmSteadyState_iff d₁ d₂ d₃ d₄ h₁ h₂ γ β _ ![y₁, y₂] hy₁ hy₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨div_mul_cancel₀ _ hd₁₂, ?_⟩
    have hdiff :
        (d₁ * y₁ + d₂ * y₂) * (γ * y₂ / (1 - y₂) - β * h₂ * y₂ ^ 2) -
          (d₃ * y₁ + d₄ * y₂) * (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2) = 0 := by
      rw [nonsymmElimination_eq d₁ d₂ d₃ d₄ h₁ h₂ γ β y₁ y₂ hy₁ hy₂, sub_eq_zero.mpr heq, zero_div]
    field_simp at hdiff ⊢
    linear_combination -hdiff

/-- Explicit degree-4 polynomial expansion in `y₁` of the eliminated steady-state relation, with
leading `y₁ ^ 4` coefficient `β * h₁ * d₃ * (1 - y₂)`. -/
theorem nonsymmElimination_quartic_eq (d₁ d₂ d₃ d₄ h₁ h₂ γ β y₁ y₂ : ℝ) :
    β * (h₂ * d₂ * y₂ ^ 3 - h₁ * d₃ * y₁ ^ 3 +
      h₂ * d₁ * y₁ * y₂ ^ 2 - h₁ * d₄ * y₁ ^ 2 * y₂) * (1 - y₁) * (1 - y₂) -
    γ * ((d₁ - d₄) * y₁ * y₂ + d₂ * y₂ ^ 2 - d₃ * y₁ ^ 2 +
      (d₃ - d₁) * y₁ ^ 2 * y₂ + (d₄ - d₂) * y₁ * y₂ ^ 2) =
    (β * h₁ * d₃ * (1 - y₂)) * y₁ ^ 4 +
    (β * h₁ * (1 - y₂) * (d₄ * y₂ - d₃)) * y₁ ^ 3 +
    (γ * (d₃ + (d₁ - d₃) * y₂) - β * (1 - y₂) * y₂ * (h₁ * d₄ + h₂ * d₁ * y₂)) * y₁ ^ 2 +
    (β * h₂ * (1 - y₂) * y₂ ^ 2 * (d₁ - d₂ * y₂) -
      γ * y₂ * (d₁ - d₄ + (d₄ - d₂) * y₂)) * y₁ +
    d₂ * y₂ ^ 2 * (β * h₂ * y₂ * (1 - y₂) - γ) := by
  ring

/-- Any steady state `y` of `asymmTwoPopField` with `y 0 ≠ 1` and `y 1 ≠ 1` makes `y 0` a root
of the explicit degree-4 polynomial with leading coefficient `β * h₁ * d₃ * (1 - y 1)`. -/
theorem nonsymmSteadyState_quartic (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ)
    (hy₀ : y 0 ≠ 1) (hy₁ : y 1 ≠ 1)
    (hss : asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y = 0) :
    (β * h₁ * d₃ * (1 - y 1)) * y 0 ^ 4 +
    (β * h₁ * (1 - y 1) * (d₄ * y 1 - d₃)) * y 0 ^ 3 +
    (γ * (d₃ + (d₁ - d₃) * y 1) - β * (1 - y 1) * y 1 * (h₁ * d₄ + h₂ * d₁ * y 1)) * y 0 ^ 2 +
    (β * h₂ * (1 - y 1) * y 1 ^ 2 * (d₁ - d₂ * y 1) -
      γ * y 1 * (d₁ - d₄ + (d₄ - d₂) * y 1)) * y 0 +
    d₂ * y 1 ^ 2 * (β * h₂ * y 1 * (1 - y 1) - γ) = 0 := by
  rw [← nonsymmElimination_quartic_eq]
  exact sub_eq_zero.mpr
    (nonsymmElimination_of_steadyState d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y hy₀ hy₁ hss).symm

end NonsymmetricQuarticElimination

/-! ### 4. Box-Certification Criterion for Locally Asymptotically Stable Equilibria -/

section BoxCertification

/-- Exact rational expression for `y₂` solved from the first steady-state equation
`asymmTwoPopField ... y 0 = 0` as a function of `y₁`. -/
@[expose] noncomputable def asymmFirstElimY2 (d₁ d₂ h₁ γ β τ y₁ : ℝ) : ℝ :=
  (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2 - τ * d₁ * y₁) / (τ * d₂)

/-- Definitional equation for `asymmFirstElimY2`. -/
theorem asymmFirstElimY2_def (d₁ d₂ h₁ γ β τ : ℝ) :
    asymmFirstElimY2 d₁ d₂ h₁ γ β τ = fun y₁ ↦
      (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2 - τ * d₁ * y₁) / (τ * d₂) := rfl

/-- Evaluation of `asymmFirstElimY2`. -/
@[simp, grind =]
theorem asymmFirstElimY2_apply (d₁ d₂ h₁ γ β τ y₁ : ℝ) :
    asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ =
      (γ * y₁ / (1 - y₁) - β * h₁ * y₁ ^ 2 - τ * d₁ * y₁) / (τ * d₂) := rfl

/-- For `τ ≠ 0`, `d₂ ≠ 0`, and `y 0 ≠ 1`, the first coordinate of `asymmTwoPopField` vanishes at
`y` if and only if `y 1 = asymmFirstElimY2 d₁ d₂ h₁ γ β τ (y 0)`. -/
theorem asymmTwoPopField_zero_eq_zero_iff (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ)
    (hτ : τ ≠ 0) (hd₂ : d₂ ≠ 0) (hy₀ : y 0 ≠ 1) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 0 = 0 ↔
      y 1 = asymmFirstElimY2 d₁ d₂ h₁ γ β τ (y 0) := by
  have h1y : 1 - y 0 ≠ 0 := sub_ne_zero.mpr hy₀.symm
  have htd : τ * d₂ ≠ 0 := mul_ne_zero hτ hd₂
  rw [asymmTwoPopField_zero, asymmFirstElimY2_apply]
  constructor <;> intro h
  · field_simp
    linear_combination h
  · rw [h]
    field_simp
    ring

/-- Monotone lower bound on `asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁` for `y₁ ∈ [a₁, b₁] ⊂ [0, 1)`.
-/
@[expose] noncomputable def asymmFirstElimY2Lower (d₁ d₂ h₁ γ β τ a₁ b₁ : ℝ) : ℝ :=
  (γ * a₁ / (1 - a₁) - β * h₁ * b₁ ^ 2 - τ * d₁ * b₁) / (τ * d₂)

/-- Definitional equation for `asymmFirstElimY2Lower`. -/
theorem asymmFirstElimY2Lower_def (d₁ d₂ h₁ γ β τ : ℝ) :
    asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ = fun a₁ b₁ ↦
      (γ * a₁ / (1 - a₁) - β * h₁ * b₁ ^ 2 - τ * d₁ * b₁) / (τ * d₂) := rfl

/-- Evaluation of `asymmFirstElimY2Lower`. -/
@[simp, grind =]
theorem asymmFirstElimY2Lower_apply (d₁ d₂ h₁ γ β τ a₁ b₁ : ℝ) :
    asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ =
      (γ * a₁ / (1 - a₁) - β * h₁ * b₁ ^ 2 - τ * d₁ * b₁) / (τ * d₂) := rfl

/-- Monotone upper bound on `asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁` for `y₁ ∈ [a₁, b₁] ⊂ [0, 1)`.
-/
@[expose] noncomputable def asymmFirstElimY2Upper (d₁ d₂ h₁ γ β τ a₁ b₁ : ℝ) : ℝ :=
  (γ * b₁ / (1 - b₁) - β * h₁ * a₁ ^ 2 - τ * d₁ * a₁) / (τ * d₂)

/-- Definitional equation for `asymmFirstElimY2Upper`. -/
theorem asymmFirstElimY2Upper_def (d₁ d₂ h₁ γ β τ : ℝ) :
    asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ = fun a₁ b₁ ↦
      (γ * b₁ / (1 - b₁) - β * h₁ * a₁ ^ 2 - τ * d₁ * a₁) / (τ * d₂) := rfl

/-- Evaluation of `asymmFirstElimY2Upper`. -/
@[simp, grind =]
theorem asymmFirstElimY2Upper_apply (d₁ d₂ h₁ γ β τ a₁ b₁ : ℝ) :
    asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ =
      (γ * b₁ / (1 - b₁) - β * h₁ * a₁ ^ 2 - τ * d₁ * a₁) / (τ * d₂) := rfl

/-- Reduced scalar residual obtained by substituting `y₂ = asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁`
into the second coordinate of `asymmTwoPopField`. -/
@[expose] noncomputable def reducedSecondCoord (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ : ℝ) : ℝ :=
  asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ
    (fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) 1

/-- Definitional equation for `reducedSecondCoord`. -/
theorem reducedSecondCoord_def (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y₁ ↦
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ
        (fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) 1 := rfl

/-- Evaluation of `reducedSecondCoord`. -/
@[simp, grind =]
theorem reducedSecondCoord_apply (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ : ℝ) :
    reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ =
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ
        (fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) 1 := rfl

private lemma lower_le_asymmFirstElimY2 {d₁ d₂ h₁ γ β τ a₁ b₁ y₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hh₁ : 0 ≤ h₁) (hγ : 0 < γ) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (ha₁ : 0 < a₁) (hb₁ : b₁ < 1) (hy₁ : y₁ ∈ Set.Icc a₁ b₁) :
    asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ ≤ asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ := by
  have ha₁' : 1 - a₁ ≠ 0 := by linarith [hy₁.1, hy₁.2]
  have hy₁' : 1 - y₁ ≠ 0 := by linarith [hy₁.2]
  have h1a : 0 < 1 - a₁ := by linarith [hy₁.1, hy₁.2]
  have h1y : 0 < 1 - y₁ := by linarith [hy₁.2]
  have hya : 0 ≤ y₁ - a₁ := sub_nonneg.mpr hy₁.1
  have hby : 0 ≤ b₁ - y₁ := sub_nonneg.mpr hy₁.2
  have hby_sum : 0 ≤ b₁ + y₁ := by linarith [ha₁, hy₁.1, hy₁.2]
  have hfrac : γ * a₁ / (1 - a₁) ≤ γ * y₁ / (1 - y₁) := by
    rw [← sub_nonneg]
    have hdiff : γ * y₁ / (1 - y₁) - γ * a₁ / (1 - a₁) =
        γ * (y₁ - a₁) / ((1 - a₁) * (1 - y₁)) := by
      field_simp
      ring
    rw [hdiff]
    positivity
  have hquad : β * h₁ * y₁ ^ 2 ≤ β * h₁ * b₁ ^ 2 := by
    rw [← sub_nonneg]
    have hdiff : β * h₁ * b₁ ^ 2 - β * h₁ * y₁ ^ 2 =
        β * h₁ * (b₁ - y₁) * (b₁ + y₁) := by ring
    rw [hdiff]
    positivity
  have hlin : τ * d₁ * y₁ ≤ τ * d₁ * b₁ :=
    mul_le_mul_of_nonneg_left hy₁.2 (mul_pos hτ hd₁).le
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hτ hd₂).le

private lemma asymmFirstElimY2_le_upper {d₁ d₂ h₁ γ β τ a₁ b₁ y₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hh₁ : 0 ≤ h₁) (hγ : 0 < γ) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (ha₁ : 0 < a₁) (hb₁ : b₁ < 1) (hy₁ : y₁ ∈ Set.Icc a₁ b₁) :
    asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ ≤ asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ := by
  have hb₁' : 1 - b₁ ≠ 0 := by linarith
  have hy₁' : 1 - y₁ ≠ 0 := by linarith [hy₁.2]
  have h1b : 0 < 1 - b₁ := by linarith
  have h1y : 0 < 1 - y₁ := by linarith [hy₁.2]
  have hby : 0 ≤ b₁ - y₁ := sub_nonneg.mpr hy₁.2
  have hya : 0 ≤ y₁ - a₁ := sub_nonneg.mpr hy₁.1
  have hya_sum : 0 ≤ y₁ + a₁ := by linarith [ha₁, hy₁.1]
  have hfrac : γ * y₁ / (1 - y₁) ≤ γ * b₁ / (1 - b₁) := by
    rw [← sub_nonneg]
    have hdiff : γ * b₁ / (1 - b₁) - γ * y₁ / (1 - y₁) =
        γ * (b₁ - y₁) / ((1 - y₁) * (1 - b₁)) := by
      field_simp
      ring
    rw [hdiff]
    positivity
  have hquad : β * h₁ * a₁ ^ 2 ≤ β * h₁ * y₁ ^ 2 := by
    rw [← sub_nonneg]
    have hdiff : β * h₁ * y₁ ^ 2 - β * h₁ * a₁ ^ 2 =
        β * h₁ * (y₁ - a₁) * (y₁ + a₁) := by ring
    rw [hdiff]
    positivity
  have hlin : τ * d₁ * a₁ ≤ τ * d₁ * y₁ :=
    mul_le_mul_of_nonneg_left hy₁.1 (mul_pos hτ hd₁).le
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hτ hd₂).le

private lemma continuousOn_reducedSecondCoord (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ : ℝ)
    (hb₁ : b₁ < 1) :
    ContinuousOn (reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) (Set.Icc a₁ b₁) := by
  have hy₂ : ContinuousOn (asymmFirstElimY2 d₁ d₂ h₁ γ β τ) (Set.Icc a₁ b₁) := by
    simp only [asymmFirstElimY2_def]
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
        (continuousOn_const.sub continuousOn_id) fun y hy ↦ ?_
      linarith [hy.2]
    · exact continuousOn_const.mul (continuousOn_id.pow 2)
    · exact continuousOn_const.mul continuousOn_id
  have hred : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y₁ ↦
      τ * (1 - asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) *
        (d₃ * y₁ + d₄ * asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) +
      β * h₂ * (1 - asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) *
        (asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) ^ 2 -
      γ * asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ := by
    ext y₁
    simp only [reducedSecondCoord_apply, asymmTwoPopField_one]
    rfl
  rw [hred]
  exact ((continuousOn_const.mul (continuousOn_const.sub hy₂)).mul
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hy₂))).add
    ((continuousOn_const.mul (continuousOn_const.sub hy₂)).mul (hy₂.pow 2)) |>.sub
    (continuousOn_const.mul hy₂)

private lemma diag_entry_bound {dA dB h τ aA bA aB yA yB : ℝ} (γ : ℝ)
    (hdA : 0 < dA) (hdB : 0 < dB) (hh : 0 ≤ h) (hτ : 0 < τ)
    (haA : 0 < aA) (hyA_low : aA ≤ yA) (hyA_high : yA ≤ bA) (hyB_low : aB ≤ yB) :
    τ * dA * (1 - yA) - τ * (dA * yA + dB * yB) + h * (2 * yA - 3 * yA ^ 2) - γ ≤
      τ * dA * (1 - aA) - τ * (dA * aA + dB * aB) + h * (2 * bA - 3 * aA ^ 2) - γ := by
  have h1 : τ * dA * (1 - yA) ≤ τ * dA * (1 - aA) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_pos hτ hdA).le
  have h2 : τ * (dA * aA + dB * aB) ≤ τ * (dA * yA + dB * yB) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hyA_low hdA.le)
        (mul_le_mul_of_nonneg_left hyB_low hdB.le))
      hτ.le
  have h3 : h * (2 * yA - 3 * yA ^ 2) ≤ h * (2 * bA - 3 * aA ^ 2) := by
    rw [← sub_nonneg]
    have hdiff : h * (2 * bA - 3 * aA ^ 2) - h * (2 * yA - 3 * yA ^ 2) =
        h * (2 * (bA - yA) + 3 * (yA - aA) * (yA + aA)) := by ring
    rw [hdiff]
    have hba : 0 ≤ bA - yA := sub_nonneg.mpr hyA_high
    have hya : 0 ≤ yA - aA := sub_nonneg.mpr hyA_low
    have hsum : 0 ≤ yA + aA := by linarith
    positivity
  linarith

/-- Constructive box-certification theorem for `asymmTwoPopField`: if a compact rectangle
`[a₁, b₁] × [a₂, b₂] ⊂ (0, 1)²` encloses the `y₂`-nullcline graph over `[a₁, b₁]`, has
opposite-sign reduced second coordinate at `a₁` and `b₁`, and satisfies worst-case trace and
determinant bounds on `[a₁, b₁] × [a₂, b₂]`, then it contains a locally asymptotically stable
equilibrium of `asymmTwoPopField`. -/
theorem exists_locallyAsymptoticallyStable_asymmTwoPop_of_box
    (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ a₂ b₂ : ℝ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hγ : 0 < γ) (hβ : 0 < β) (hτ : 0 < τ)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hb₂ : b₂ < 1)
    (hlow : a₂ ≤ asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁)
    (hhigh : asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ ≤ b₂)
    (hsign : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ *
      reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ b₁ ≤ 0)
    (hj11 : τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
      β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ < 0)
    (hj22 : τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
      β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ < 0)
    (hdet : τ * d₂ * (1 - a₁) * (τ * d₃ * (1 - a₂)) <
      (τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
        β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ) *
      (τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
        β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ)) :
    ∃ yStar : Fin 2 → ℝ,
      yStar 0 ∈ Set.Icc a₁ b₁ ∧
      yStar 1 ∈ Set.Icc a₂ b₂ ∧
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 ∧
      ODE.IsLocallyAsymptoticallyStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar := by
  have hcont := continuousOn_reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ hb₁
  have hex : ∃ y₁ ∈ Set.Icc a₁ b₁, reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ = 0 := by
    rcases mul_nonpos_iff.mp hsign with ⟨ha_nn, hb_np⟩ | ⟨ha_np, hb_nn⟩
    · exact intermediate_value_Icc' hab₁.le hcont ⟨hb_np, ha_nn⟩
    · exact intermediate_value_Icc hab₁.le hcont ⟨ha_np, hb_nn⟩
  obtain ⟨y₁, hy₁_mem, hr_zero⟩ := hex
  let yStar : Fin 2 → ℝ := fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁
  have hyStar0 : yStar 0 ∈ Set.Icc a₁ b₁ := hy₁_mem
  have hyStar1 : yStar 1 ∈ Set.Icc a₂ b₂ :=
    ⟨hlow.trans (lower_le_asymmFirstElimY2 hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem),
     (asymmFirstElimY2_le_upper hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem).trans hhigh⟩
  have hss : asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 := by
    ext i
    fin_cases i
    · change asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar 0 = 0
      have hy0_ne : yStar 0 ≠ 1 := by linarith [hyStar0.2]
      rw [asymmTwoPopField_zero_eq_zero_iff d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar hτ.ne' hd₂.ne' hy0_ne]
      rfl
    · exact hr_zero
  set M := asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar
  have hm00 : M 0 0 ≤ τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
      β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ := by
    simpa [M, asymmTwoPopJacobian_apply] using
      diag_entry_bound γ hd₁ hd₂ (mul_nonneg hβ.le hh₁) hτ ha₁ hyStar0.1 hyStar0.2 hyStar1.1
  have hm11 : M 1 1 ≤ τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
      β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ := by
    rw [add_comm (d₃ * a₁)]
    simpa [M, asymmTwoPopJacobian_apply, add_comm (d₃ * yStar 0)] using
      diag_entry_bound γ hd₄ hd₃ (mul_nonneg hβ.le hh₂) hτ ha₂ hyStar1.1 hyStar1.2 hyStar0.1
  have htr : M.trace < 0 := by
    rw [Matrix.trace_fin_two]
    linarith
  have hdet_pos : 0 < M.det := by
    rw [Matrix.det_fin_two]
    have hdiag :
        (τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
          β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ) *
        (τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
          β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ) ≤ M 0 0 * M 1 1 := by
      nlinarith
    have hm01_eq : M 0 1 = τ * d₂ * (1 - yStar 0) := by
      simp [M]
    have hm10_eq : M 1 0 = τ * d₃ * (1 - yStar 1) := by
      simp [M]
    have hm01 : M 0 1 ≤ τ * d₂ * (1 - a₁) := by
      rw [hm01_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [hyStar0.1]) (mul_pos hτ hd₂).le
    have hm10 : M 1 0 ≤ τ * d₃ * (1 - a₂) := by
      rw [hm10_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [hyStar1.1]) (mul_pos hτ hd₃).le
    have hm01_nn : 0 ≤ M 0 1 := by
      rw [hm01_eq]
      have h1y0 : 0 ≤ 1 - yStar 0 := by linarith [hyStar0.2]
      positivity
    have hm10_nn : 0 ≤ M 1 0 := by
      rw [hm10_eq]
      have h1y1 : 0 ≤ 1 - yStar 1 := by linarith [hyStar1.2]
      positivity
    have hoff : M 0 1 * M 1 0 ≤ τ * d₂ * (1 - a₁) * (τ * d₃ * (1 - a₂)) := by
      have h1a1 : 0 ≤ 1 - a₁ := by linarith [hyStar0.1, hyStar0.2]
      have h1a2 : 0 ≤ 1 - a₂ := by linarith [hyStar1.1, hyStar1.2]
      exact mul_le_mul hm01 hm10 hm10_nn (by positivity)
    linarith
  exact ⟨yStar, hyStar0, hyStar1, hss,
    planar_isLocallyAsymptoticallyStable_of_trace_neg_det_pos hss
      (hasFDerivAt_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar) htr hdet_pos⟩

/-- Linearized asymptotic stability of the disease-free equilibrium `0` of `asymmTwoPopField`
when `τ * d₁ < γ`, `τ * d₄ < γ`, and `τ ^ 2 * d₂ * d₃ < (γ - τ * d₁) * (γ - τ * d₄)`. -/
theorem origin_isLocallyAsymptoticallyStable_asymmTwoPop
    (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ)
    (h1 : τ * d₁ < γ) (h4 : τ * d₄ < γ)
    (hdet : τ ^ 2 * d₂ * d₃ < (γ - τ * d₁) * (γ - τ * d₄)) :
    ODE.IsLocallyAsymptoticallyStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) 0 := by
  set M := asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 0
  have htr : M.trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp [M]
    linarith
  have hdet_pos : 0 < M.det := by
    rw [Matrix.det_fin_two]
    simp [M]
    linarith
  exact planar_isLocallyAsymptoticallyStable_of_trace_neg_det_pos
    (asymmTwoPopField_origin d₁ d₂ d₃ d₄ h₁ h₂ γ β τ)
    (hasFDerivAt_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 0) htr hdet_pos

end BoxCertification

/-! ### 5. Four Coexisting Locally Asymptotically Stable Equilibria (Figures 7–9) -/

section FourStableEquilibria

private lemma exists_in_Ico_of_box
    (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ a₂ b₂ : ℝ)
    (hd₁ : 0 < d₁ := by norm_num) (hd₂ : 0 < d₂ := by norm_num)
    (hd₃ : 0 < d₃ := by norm_num) (hd₄ : 0 < d₄ := by norm_num)
    (hh₁ : 0 ≤ h₁ := by norm_num) (hh₂ : 0 ≤ h₂ := by norm_num)
    (hγ : 0 < γ := by norm_num) (hβ : 0 < β := by norm_num) (hτ : 0 < τ := by norm_num)
    (ha₁ : 0 < a₁ := by norm_num) (hab₁ : a₁ < b₁ := by norm_num) (hb₁ : b₁ < 1 := by norm_num)
    (ha₂ : 0 < a₂ := by norm_num) (hb₂ : b₂ < 1 := by norm_num)
    (hlow : a₂ ≤ asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ := by
      norm_num [asymmFirstElimY2Lower_apply])
    (hhigh : asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ ≤ b₂ := by
      norm_num [asymmFirstElimY2Upper_apply])
    (hra₁ : 0 ≤ reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ := by
      norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
    (hrb₁ : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ b₁ ≤ 0 := by
      norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
    (hj11 : τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
      β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ < 0 := by norm_num)
    (hj22 : τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
      β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ < 0 := by norm_num)
    (hdet : τ * d₂ * (1 - a₁) * (τ * d₃ * (1 - a₂)) <
      (τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
        β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ) *
      (τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
        β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ) := by norm_num) :
    ∃ yStar : Fin 2 → ℝ,
      (∀ i, yStar i ∈ Set.Ico 0 1) ∧
      yStar 0 ∈ Set.Icc a₁ b₁ ∧
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 ∧
      ODE.IsLocallyAsymptoticallyStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar := by
  obtain ⟨yStar, hy0, hy1, hss, hstab⟩ :=
    exists_locallyAsymptoticallyStable_asymmTwoPop_of_box
      d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ a₂ b₂
      hd₁ hd₂ hd₃ hd₄ hh₁ hh₂ hγ hβ hτ ha₁ hab₁ hb₁ ha₂ hb₂
      hlow hhigh (mul_nonpos_of_nonneg_of_nonpos hra₁ hrb₁) hj11 hj22 hdet
  refine ⟨yStar, fun i ↦ ?_, hy0, hss, hstab⟩
  fin_cases i <;> dsimp
  · exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  · exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩

private lemma ne_of_first_coord_Icc {y z : Fin 2 → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hy : y 0 ∈ Set.Icc a₁ b₁) (hz : z 0 ∈ Set.Icc a₂ b₂) (hlt : b₁ < a₂) : y ≠ z := by
  intro h
  have h0 : y 0 = z 0 := congrFun h 0
  linarith [hy.2, hz.1]

/-- Symmetric multistable regime: for `d₁ = 4`, `d₂ = 3`, `d₃ = 3`, `d₄ = 4`, `h₁ = 1`, `h₂ = 1`,
`γ = 1`, `β = 77 / 20`, and `τ = 3 / 100`, there exist four pairwise distinct equilibria
`yA, yB, yC, yD` in `[0, 1)²` (the origin `yA = 0` together with three nontrivial equilibria
`yB`, `yD`, `yC`), each locally asymptotically stable. -/
theorem symm_figure7_four_stable_equilibria :
    ∃ yA yB yC yD : Fin 2 → ℝ,
      yA = 0 ∧
      (∀ i, yA i ∈ Set.Ico 0 1) ∧
      (∀ i, yB i ∈ Set.Ico 0 1) ∧
      (∀ i, yC i ∈ Set.Ico 0 1) ∧
      (∀ i, yD i ∈ Set.Ico 0 1) ∧
      yB 0 ∈ Set.Icc (77 / 1000) (771 / 10000) ∧
      yD 0 ∈ Set.Icc (2853 / 5000) (1427 / 2500) ∧
      yC 0 ∈ Set.Icc (6079 / 10000) (76 / 125) ∧
      yA ≠ yB ∧ yA ≠ yC ∧ yA ≠ yD ∧ yB ≠ yC ∧ yB ≠ yD ∧ yC ≠ yD ∧
      asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100) yA = 0 ∧
      asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100) yB = 0 ∧
      asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100) yC = 0 ∧
      asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100) yD = 0 ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)) yA ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)) yB ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)) yC ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)) yD := by
  have hyA_stab :
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)) 0 :=
    origin_isLocallyAsymptoticallyStable_asymmTwoPop 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨yB, hyB_ico, hyB_box, hyB_ss, hyB_stab⟩ :=
    exists_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (77 / 1000) (771 / 10000) (2849 / 5000) (143 / 250)
  obtain ⟨yD, hyD_ico, hyD_box, hyD_ss, hyD_stab⟩ :=
    exists_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (2853 / 5000) (1427 / 2500) (661 / 10000) (883 / 10000)
  obtain ⟨yC, hyC_ico, hyC_box, hyC_ss, hyC_stab⟩ :=
    exists_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (6079 / 10000) (76 / 125) (3011 / 5000) (6149 / 10000)
  have hyA_box : (0 : Fin 2 → ℝ) 0 ∈ Set.Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  refine ⟨0, yB, yC, yD, rfl, fun i ↦ ⟨le_rfl, zero_lt_one⟩, hyB_ico, hyC_ico, hyD_ico,
    hyB_box, hyD_box, hyC_box,
    ne_of_first_coord_Icc hyA_box hyB_box (by norm_num),
    ne_of_first_coord_Icc hyA_box hyC_box (by norm_num),
    ne_of_first_coord_Icc hyA_box hyD_box (by norm_num),
    ne_of_first_coord_Icc hyB_box hyC_box (by norm_num),
    ne_of_first_coord_Icc hyB_box hyD_box (by norm_num),
    (ne_of_first_coord_Icc hyD_box hyC_box (by norm_num)).symm,
    asymmTwoPopField_origin 4 3 3 4 1 1 1 (77 / 20) (3 / 100),
    hyB_ss, hyC_ss, hyD_ss, hyA_stab, hyB_stab, hyC_stab, hyD_stab⟩

/-- Nonsymmetric multistable regime: for `d₁ = 4`, `d₂ = 3`, `d₃ = 4`, `d₄ = 5`, `h₁ = 1`,
`h₂ = 101 / 100`, `γ = 1`, `β = 77 / 20`, and `τ = 7 / 250` (`0.028`), there exist four pairwise
distinct equilibria `yA, yB, yC, yD` in `[0, 1)²` (the origin `yA = 0` together with three
nontrivial equilibria `yB`, `yD`, `yC`), each locally asymptotically stable. -/
theorem nonsymm_figure8_four_stable_equilibria :
    ∃ yA yB yC yD : Fin 2 → ℝ,
      yA = 0 ∧
      (∀ i, yA i ∈ Set.Ico 0 1) ∧
      (∀ i, yB i ∈ Set.Ico 0 1) ∧
      (∀ i, yC i ∈ Set.Ico 0 1) ∧
      (∀ i, yD i ∈ Set.Ico 0 1) ∧
      yB 0 ∈ Set.Icc (727 / 10000) (91 / 1250) ∧
      yD 0 ∈ Set.Icc (5691 / 10000) (5693 / 10000) ∧
      yC 0 ∈ Set.Icc (3019 / 5000) (6039 / 10000) ∧
      yA ≠ yB ∧ yA ≠ yC ∧ yA ≠ yD ∧ yB ≠ yC ∧ yB ≠ yD ∧ yC ≠ yD ∧
      asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250) yA = 0 ∧
      asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250) yB = 0 ∧
      asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250) yC = 0 ∧
      asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250) yD = 0 ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)) yA ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)) yB ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)) yC ∧
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)) yD := by
  have hyA_stab :
      ODE.IsLocallyAsymptoticallyStable
        (asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)) 0 :=
    origin_isLocallyAsymptoticallyStable_asymmTwoPop 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨yB, hyB_ico, hyB_box, hyB_ss, hyB_stab⟩ :=
    exists_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (727 / 10000) (91 / 1250) (5933 / 10000) (1489 / 2500)
  obtain ⟨yD, hyD_ico, hyD_box, hyD_ss, hyD_stab⟩ :=
    exists_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (5691 / 10000) (5693 / 10000) (1091 / 10000) (1327 / 10000)
  obtain ⟨yC, hyC_ico, hyC_box, hyC_ss, hyC_stab⟩ :=
    exists_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (3019 / 5000) (6039 / 10000) (6221 / 10000) (1271 / 2000)
  have hyA_box : (0 : Fin 2 → ℝ) 0 ∈ Set.Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  refine ⟨0, yB, yC, yD, rfl, fun i ↦ ⟨le_rfl, zero_lt_one⟩, hyB_ico, hyC_ico, hyD_ico,
    hyB_box, hyD_box, hyC_box,
    ne_of_first_coord_Icc hyA_box hyB_box (by norm_num),
    ne_of_first_coord_Icc hyA_box hyC_box (by norm_num),
    ne_of_first_coord_Icc hyA_box hyD_box (by norm_num),
    ne_of_first_coord_Icc hyB_box hyC_box (by norm_num),
    ne_of_first_coord_Icc hyB_box hyD_box (by norm_num),
    (ne_of_first_coord_Icc hyD_box hyC_box (by norm_num)).symm,
    asymmTwoPopField_origin 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250),
    hyB_ss, hyC_ss, hyD_ss, hyA_stab, hyB_stab, hyC_stab, hyD_stab⟩

end FourStableEquilibria

end Papers.arxiv_2410_15330

end
