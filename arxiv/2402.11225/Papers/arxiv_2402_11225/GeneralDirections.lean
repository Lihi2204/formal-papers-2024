module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Variants
   of Bernstein's theorem for variational integrals with linear and nearly linear growth",
   arXiv:2402.11225v1, https://arxiv.org/abs/2402.11225. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.WeightedCaccioppoli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2402_11225.Assumptions
public import Papers.arxiv_2402_11225.LinearBernstein
public import Papers.arxiv_2402_11225.NearlyLinearBernstein

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient

/-!
# General-Direction Planar Bernstein Theorems

Coordinate-free planar Bernstein theorems for arbitrary pairs of linearly independent directions
`E₁, E₂ ∈ ℝ²`, proved via explicit linear coordinate transformation `T(e_α) = E_α` and Gram-matrix
pullback `f̃(p) = f(T((E_{αβ})⁻¹ p)) = f((T⁻¹)† p)` (`\ref{in theo 3}` and lines 564–565) for
Bildhauer and Fuchs, *"Variants of Bernstein's theorem for variational integrals with linear and
nearly linear growth"* (`arXiv:2402.11225v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_11225.HasSubpowerSlopeBoundDir`: sublinear directional slope condition
  `|∂_{E₁} u(x)| ≤ K (|∂_{E₂} u(x)|^m + 1)` with `0 ≤ m < 1`.
* `Papers.arxiv_2402_11225.HasLogLinearSlopeBoundDir`: log-squared directional slope condition
  `|∂_{E₁} u(x)| log²(1 + |∂_{E₁} u(x)|) ≤ K (|∂_{E₂} u(x)| + 1)`.
* `Papers.arxiv_2402_11225.dirLinearEquiv`, `Papers.arxiv_2402_11225.gramInvCLM`,
  `Papers.arxiv_2402_11225.symm_adjoint_eq_dirLinearEquiv_gramInvCLM`: explicit `GL₂(ℝ)`
  coordinate equivalence `T(e_α) = E_α` and identification of `(T⁻¹)†` with `T ∘ (E_{αβ})⁻¹`.
* `Papers.arxiv_2402_11225.bernstein_nearlyLinear_general_dir`,
  `Papers.arxiv_2402_11225.bernstein_linear_general_dir`,
  `Papers.arxiv_2402_11225.bernstein_general_dir`: general-direction Bernstein theorems under
  nearly linear Hessian growth and linear Hessian decay (Theorem 1.3, `\ref{in theo 3}`).
* `Papers.arxiv_2402_11225.bernstein_linear_weight_general_dir`: general-direction weighted
  Bernstein theorem (lines 564–565).

## Source correspondence

Corresponds to Section 1 Theorem 1.3 (`\ref{in theo 3}`, lines 315–342) and Section 3 (lines
564–565) of `bernsteinvariante.tex` (`arXiv:2402.11225v1`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2402_11225

/-! ### Part 1: General-direction slope conditions -/

/-- General-direction sublinear slope condition: there exist `0 ≤ m < 1` and `K > 0` such that
`|∂_{E₁} u(x)| ≤ K (|∂_{E₂} u(x)|^m + 1)` for all `x ∈ ℝ²`. -/
def HasSubpowerSlopeBoundDir (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ m K : ℝ, 0 ≤ m ∧ m < 1 ∧ 0 < K ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      |DirectionalCaccioppoli.directionalDerivative u E₁ x| ≤
        K * (|DirectionalCaccioppoli.directionalDerivative u E₂ x| ^ m + 1)

/-- Definitional unfolding equality for `HasSubpowerSlopeBoundDir`. -/
theorem hasSubpowerSlopeBoundDir_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) :
    HasSubpowerSlopeBoundDir u E₁ E₂ =
      (∃ m K : ℝ, 0 ≤ m ∧ m < 1 ∧ 0 < K ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          |DirectionalCaccioppoli.directionalDerivative u E₁ x| ≤
            K * (|DirectionalCaccioppoli.directionalDerivative u E₂ x| ^ m + 1)) := by
  rw [HasSubpowerSlopeBoundDir]

/-- Specialization of `HasSubpowerSlopeBoundDir` to standard basis vectors `eᵢ, eⱼ`. -/
theorem hasSubpowerSlopeBoundDir_single (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) :
    HasSubpowerSlopeBoundDir u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ↔
      HasSubpowerSlopeBound u i j := by
  rw [hasSubpowerSlopeBoundDir_def, hasSubpowerSlopeBound_def]
  simp only [DirectionalCaccioppoli.directionalDerivative_single, partialDeriv_eq_gradient]

/-- General-direction log-squared slope condition: there exists `K > 0` such that
`|∂_{E₁} u(x)| log²(1 + |∂_{E₁} u(x)|) ≤ K (|∂_{E₂} u(x)| + 1)` for all `x ∈ ℝ²`. -/
def HasLogLinearSlopeBoundDir (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      |DirectionalCaccioppoli.directionalDerivative u E₁ x| *
          (Real.log (1 + |DirectionalCaccioppoli.directionalDerivative u E₁ x|)) ^ 2 ≤
        K * (|DirectionalCaccioppoli.directionalDerivative u E₂ x| + 1)

/-- Definitional unfolding equality for `HasLogLinearSlopeBoundDir`. -/
theorem hasLogLinearSlopeBoundDir_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) :
    HasLogLinearSlopeBoundDir u E₁ E₂ =
      (∃ K : ℝ, 0 < K ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          |DirectionalCaccioppoli.directionalDerivative u E₁ x| *
              (Real.log (1 + |DirectionalCaccioppoli.directionalDerivative u E₁ x|)) ^ 2 ≤
            K * (|DirectionalCaccioppoli.directionalDerivative u E₂ x| + 1)) := by
  rw [HasLogLinearSlopeBoundDir]

/-- Specialization of `HasLogLinearSlopeBoundDir` to standard basis vectors `eᵢ, eⱼ`. -/
theorem hasLogLinearSlopeBoundDir_single (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) :
    HasLogLinearSlopeBoundDir u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ↔
      HasLogLinearSlopeBound u i j := by
  rw [hasLogLinearSlopeBoundDir_def, hasLogLinearSlopeBound_def]
  simp only [DirectionalCaccioppoli.directionalDerivative_single, partialDeriv_eq_gradient]

/-! ### Part 2: Linear basis equivalence `T(e_α) = E_α` and Gram-matrix adjoint identity -/

private noncomputable def det2 (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  E₁ 0 * E₂ 1 - E₁ 1 * E₂ 0

private lemma det2_ne_zero_of_linearIndependent {E₁ E₂ : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![E₁, E₂]) :
    det2 E₁ E₂ ≠ 0 := by
  intro hdet
  have hcomb : ∀ c₀ c₁ : ℝ, c₀ • E₁ + c₁ • E₂ = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hc ↦ by
    have hfin := Fintype.linearIndependent_iff.mp hli ![c₀, c₁]
    have hsum : (∑ i : Fin 2, (![c₀, c₁] i) • (![E₁, E₂] i)) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hz := hfin hsum
    exact ⟨by simpa using hz 0, by simpa using hz 1⟩
  have hrow0 : (-E₂ 0) • E₁ + (E₁ 0) • E₂ = 0 := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      dsimp [det2] at hdet
      linarith
  have hrow1 : (-E₂ 1) • E₁ + (E₁ 1) • E₂ = 0 := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      dsimp [det2] at hdet
      linarith
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      ring
  have hc0 := hcomb (-E₂ 0) (E₁ 0) hrow0
  have hc1 := hcomb (-E₂ 1) (E₁ 1) hrow1
  have hE₁0 : E₁ = 0 := by
    ext k
    fin_cases k
    · simp [hc0.2]
    · simp [hc1.2]
  exact hli.ne_zero 0 (by simpa using hE₁0)

private noncomputable def dirLinearCLM (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight E₁ +
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight E₂

private lemma dirLinearCLM_apply (E₁ E₂ x : EuclideanSpace ℝ (Fin 2)) :
    dirLinearCLM E₁ E₂ x = x 0 • E₁ + x 1 • E₂ := rfl

private noncomputable def dirLinearInvCLM (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let D := det2 E₁ E₂
  ((D⁻¹ * E₂ 1) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
    (D⁻¹ * E₂ 0) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
  ((-(D⁻¹ * E₁ 1)) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    (D⁻¹ * E₁ 0) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 1 1)

private lemma dirLinearInvCLM_coord {E₁ E₂ y : EuclideanSpace ℝ (Fin 2)} :
    dirLinearInvCLM E₁ E₂ y 0 = (det2 E₁ E₂)⁻¹ * (E₂ 1 * y 0 - E₂ 0 * y 1) ∧
      dirLinearInvCLM E₁ E₂ y 1 = (det2 E₁ E₂)⁻¹ * (-E₁ 1 * y 0 + E₁ 0 * y 1) := by
  dsimp [dirLinearInvCLM]
  simp
  constructor <;> ring

/-- Explicit continuous linear equivalence `T : ℝ² ≃L[ℝ] ℝ²` mapping the standard basis vectors
`e₀, e₁` to linearly independent vectors `E₁, E₂ ∈ ℝ²`. -/
noncomputable def dirLinearEquiv (E₁ E₂ : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![E₁, E₂]) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse (dirLinearCLM E₁ E₂) (dirLinearInvCLM E₁ E₂)
    (fun x ↦ by
      have hD := det2_ne_zero_of_linearIndependent hli
      ext i
      have hi := dirLinearInvCLM_coord (E₁ := E₁) (E₂ := E₂) (y := dirLinearCLM E₁ E₂ x)
      fin_cases i
      · dsimp
        rw [hi.1]
        simp only [dirLinearCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [det2] at hD ⊢
        field_simp [hD]
        ring
      · dsimp
        rw [hi.2]
        simp only [dirLinearCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [det2] at hD ⊢
        field_simp [hD]
        ring)
    (fun y ↦ by
      have hD := det2_ne_zero_of_linearIndependent hli
      ext i
      have hi := dirLinearInvCLM_coord (E₁ := E₁) (E₂ := E₂) (y := y)
      fin_cases i
      · dsimp
        simp only [dirLinearCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi.1, hi.2]
        dsimp [det2] at hD ⊢
        field_simp [hD]
        ring
      · dsimp
        simp only [dirLinearCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi.1, hi.2]
        dsimp [det2] at hD ⊢
        field_simp [hD]
        ring)

/-- Explicit pointwise evaluation formula for `dirLinearEquiv E₁ E₂ hli`. -/
theorem dirLinearEquiv_apply (E₁ E₂ : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![E₁, E₂]) (x : EuclideanSpace ℝ (Fin 2)) :
    dirLinearEquiv E₁ E₂ hli x = x 0 • E₁ + x 1 • E₂ := by
  change dirLinearCLM E₁ E₂ x = _
  simp [dirLinearCLM_apply]

/-- Explicit pointwise evaluation formula for `(dirLinearEquiv E₁ E₂ hli).symm`. -/
@[simp]
theorem dirLinearEquiv_symm_apply (E₁ E₂ : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![E₁, E₂]) (y : EuclideanSpace ℝ (Fin 2)) :
    (dirLinearEquiv E₁ E₂ hli).symm y =
      ((E₁ 0 * E₂ 1 - E₁ 1 * E₂ 0)⁻¹ * (E₂ 1 * y 0 - E₂ 0 * y 1)) • EuclideanSpace.single 0 1 +
      ((E₁ 0 * E₂ 1 - E₁ 1 * E₂ 0)⁻¹ * (-E₁ 1 * y 0 + E₁ 0 * y 1)) • EuclideanSpace.single 1 1 := by
  change dirLinearInvCLM E₁ E₂ y = _
  ext i
  fin_cases i
  · simp [dirLinearInvCLM_coord, det2]
  · simp [dirLinearInvCLM_coord, det2]

/-- `dirLinearEquiv E₁ E₂ hli` sends the first standard basis vector `e₀` to `E₁`. -/
@[simp]
theorem dirLinearEquiv_single_zero (E₁ E₂ : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![E₁, E₂]) :
    dirLinearEquiv E₁ E₂ hli (EuclideanSpace.single 0 1) = E₁ := by
  change dirLinearCLM E₁ E₂ (EuclideanSpace.single 0 1) = E₁
  simp [dirLinearCLM_apply]

/-- `dirLinearEquiv E₁ E₂ hli` sends the second standard basis vector `e₁` to `E₂`. -/
@[simp]
theorem dirLinearEquiv_single_one (E₁ E₂ : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![E₁, E₂]) :
    dirLinearEquiv E₁ E₂ hli (EuclideanSpace.single 1 1) = E₂ := by
  change dirLinearCLM E₁ E₂ (EuclideanSpace.single 1 1) = E₂
  simp [dirLinearCLM_apply]

/-- Inverse of the Gram matrix `E_{αβ} = ⟪E_α, E_β⟫_ℝ` as a continuous linear map on `ℝ²`. -/
noncomputable def gramInvCLM (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let G := (det2 E₁ E₂) ^ 2
  ((G⁻¹ * ⟪E₂, E₂⟫_ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
    (G⁻¹ * ⟪E₁, E₂⟫_ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
  ((-(G⁻¹ * ⟪E₁, E₂⟫_ℝ)) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    (G⁻¹ * ⟪E₁, E₁⟫_ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 1 1)

/-- Explicit pointwise evaluation formula for `gramInvCLM E₁ E₂ p`. -/
@[simp]
theorem gramInvCLM_apply (E₁ E₂ p : EuclideanSpace ℝ (Fin 2)) :
    gramInvCLM E₁ E₂ p =
      ((E₁ 0 * E₂ 1 - E₁ 1 * E₂ 0)⁻¹ ^ 2 * (⟪E₂, E₂⟫_ℝ * p 0 - ⟪E₁, E₂⟫_ℝ * p 1)) •
        EuclideanSpace.single 0 1 +
      ((E₁ 0 * E₂ 1 - E₁ 1 * E₂ 0)⁻¹ ^ 2 * (-⟪E₁, E₂⟫_ℝ * p 0 + ⟪E₁, E₁⟫_ℝ * p 1)) •
        EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i
  · dsimp [gramInvCLM, det2]; simp; ring
  · dsimp [gramInvCLM, det2]; simp; ring

private lemma gramInvCLM_coord (E₁ E₂ p : EuclideanSpace ℝ (Fin 2)) :
    gramInvCLM E₁ E₂ p 0 = (det2 E₁ E₂)⁻¹ ^ 2 * (⟪E₂, E₂⟫_ℝ * p 0 - ⟪E₁, E₂⟫_ℝ * p 1) ∧
      gramInvCLM E₁ E₂ p 1 =
        (det2 E₁ E₂)⁻¹ ^ 2 * (-⟪E₁, E₂⟫_ℝ * p 0 + ⟪E₁, E₁⟫_ℝ * p 1) := by
  simp only [gramInvCLM, add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  change ((det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₂, E₂⟫_ℝ * p 0 - (det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₂⟫_ℝ * p 1) *
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 +
      (-((det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₂⟫_ℝ) * p 0 + (det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₁⟫_ℝ * p 1) *
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = _ ∧
    ((det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₂, E₂⟫_ℝ * p 0 - (det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₂⟫_ℝ * p 1) *
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 +
      (-((det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₂⟫_ℝ) * p 0 + (det2 E₁ E₂ ^ 2)⁻¹ * ⟪E₁, E₁⟫_ℝ * p 1) *
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = _
  constructor <;> norm_num <;> ring

/-- Exact Gram-matrix identity `(T⁻¹)† p = T((E_{αβ})⁻¹ p)` connecting the adjoint pullback
in `DirectionalCaccioppoli.variationalDivOp_comp_linearEquiv` to `f̃(p) = f(T((E_{αβ})⁻¹ p))`. -/
theorem symm_adjoint_eq_dirLinearEquiv_gramInvCLM
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2)) (hli : LinearIndependent ℝ ![E₁, E₂])
    (p : EuclideanSpace ℝ (Fin 2)) :
    (dirLinearEquiv E₁ E₂ hli).symm.toContinuousLinearMap.adjoint p =
      dirLinearEquiv E₁ E₂ hli (gramInvCLM E₁ E₂ p) := by
  let T := dirLinearEquiv E₁ E₂ hli
  let v := T (gramInvCLM E₁ E₂ p)
  let w := T.symm.toContinuousLinearMap.adjoint p
  have hD := det2_ne_zero_of_linearIndependent hli
  have hgram : ⟪E₁, E₁⟫_ℝ * ⟪E₂, E₂⟫_ℝ - ⟪E₁, E₂⟫_ℝ ^ 2 = det2 E₁ E₂ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, det2]
    ring
  have hv_eq : v = gramInvCLM E₁ E₂ p 0 • E₁ + gramInvCLM E₁ E₂ p 1 • E₂ := rfl
  have hc := gramInvCLM_coord E₁ E₂ p
  have hv1 : ⟪E₁, v⟫_ℝ = p 0 := by
    rw [hv_eq, inner_add_right, inner_smul_right, inner_smul_right, hc.1, hc.2]
    have hmul :
        (det2 E₁ E₂)⁻¹ ^ 2 * (⟪E₂, E₂⟫_ℝ * p 0 - ⟪E₁, E₂⟫_ℝ * p 1) * ⟪E₁, E₁⟫_ℝ +
          (det2 E₁ E₂)⁻¹ ^ 2 * (-⟪E₁, E₂⟫_ℝ * p 0 + ⟪E₁, E₁⟫_ℝ * p 1) * ⟪E₁, E₂⟫_ℝ =
        (det2 E₁ E₂)⁻¹ ^ 2 * (⟪E₁, E₁⟫_ℝ * ⟪E₂, E₂⟫_ℝ - ⟪E₁, E₂⟫_ℝ ^ 2) * p 0 := by ring
    rw [hmul, hgram]
    field_simp [hD]
  have hv2 : ⟪E₂, v⟫_ℝ = p 1 := by
    rw [hv_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm E₁ E₂,
      hc.1, hc.2]
    have hmul :
        (det2 E₁ E₂)⁻¹ ^ 2 * (⟪E₂, E₂⟫_ℝ * p 0 - ⟪E₁, E₂⟫_ℝ * p 1) * ⟪E₁, E₂⟫_ℝ +
          (det2 E₁ E₂)⁻¹ ^ 2 * (-⟪E₁, E₂⟫_ℝ * p 0 + ⟪E₁, E₁⟫_ℝ * p 1) * ⟪E₂, E₂⟫_ℝ =
        (det2 E₁ E₂)⁻¹ ^ 2 * (⟪E₁, E₁⟫_ℝ * ⟪E₂, E₂⟫_ℝ - ⟪E₁, E₂⟫_ℝ ^ 2) * p 1 := by ring
    dsimp only at hmul ⊢
    rw [hmul, hgram]
    field_simp [hD]
  have hw1 : ⟪E₁, w⟫_ℝ = p 0 := by
    calc ⟪E₁, w⟫_ℝ
        = ⟪T (EuclideanSpace.single 0 1), T.symm.toContinuousLinearMap.adjoint p⟫_ℝ := by
          rw [dirLinearEquiv_single_zero]
      _ = ⟪T.symm (T (EuclideanSpace.single 0 1)), p⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪EuclideanSpace.single (0 : Fin 2) 1, p⟫_ℝ := by rw [T.symm_apply_apply]
      _ = p 0 := by simp [EuclideanSpace.inner_single_left]
  have hw2 : ⟪E₂, w⟫_ℝ = p 1 := by
    calc ⟪E₂, w⟫_ℝ
        = ⟪T (EuclideanSpace.single 1 1), T.symm.toContinuousLinearMap.adjoint p⟫_ℝ := by
          rw [dirLinearEquiv_single_one]
      _ = ⟪T.symm (T (EuclideanSpace.single 1 1)), p⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪EuclideanSpace.single (1 : Fin 2) 1, p⟫_ℝ := by rw [T.symm_apply_apply]
      _ = p 1 := by simp [EuclideanSpace.inner_single_left]
  let z := T.symm (v - w)
  have hTz : v - w = z 0 • E₁ + z 1 • E₂ := by
    calc v - w = T z := (T.apply_symm_apply (v - w)).symm
      _ = z 0 • E₁ + z 1 • E₂ := rfl
  have hnorm_sq : ⟪v - w, v - w⟫_ℝ = 0 := by
    calc ⟪v - w, v - w⟫_ℝ
        = ⟪v - w, z 0 • E₁ + z 1 • E₂⟫_ℝ := by rw [hTz]
      _ = z 0 * ⟪E₁, v - w⟫_ℝ + z 1 * ⟪E₂, v - w⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm _ E₁,
            real_inner_comm _ E₂]
      _ = 0 := by
          rw [inner_sub_right, inner_sub_right, hv1, hw1, hv2, hw2]
          ring
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hnorm_sq)).symm

/-! ### Part 3: Transport of structural assumptions and affine rigidity under `T` -/

private noncomputable def adjointEquiv
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := T.symm.toContinuousLinearMap.adjoint
      invFun := T.toContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ by
        apply ext_inner_left ℝ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        have hy : (T.symm.toContinuousLinearMap (T.toContinuousLinearMap y)) = y :=
          T.symm_apply_apply y
        exact congrArg (⟪·, x⟫_ℝ) hy
      right_inv := fun x ↦ by
        apply ext_inner_left ℝ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        have hy : (T.toContinuousLinearMap (T.symm.toContinuousLinearMap y)) = y :=
          T.apply_symm_apply y
        exact congrArg (⟪·, x⟫_ℝ) hy }
  continuous_toFun := T.symm.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := T.toContinuousLinearMap.adjoint.continuous

private lemma strictlyConvexHessian_comp_adjoint
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hpos : IsStrictlyConvexHessian f) :
    IsStrictlyConvexHessian (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)) := by
  rw [isStrictlyConvexHessian_def] at hpos ⊢
  intro p q hq
  rw [DirectionalCaccioppoli.fderiv_fderiv_comp_linearEquiv_adjoint T f p q q]
  let A := adjointEquiv T
  have hAq : A q ≠ 0 := fun h0 ↦ hq (A.injective (by simpa [A] using h0))
  exact hpos (A p) (A q) hAq

private lemma norm_le_and_le_norm_of_equiv
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ x, ‖A x‖ ≤ M * ‖x‖) ∧ (∀ x, ‖x‖ ≤ M * ‖A x‖) := by
  let A_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let A_symm_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := A.symm
  let M : ℝ := max 1 (max ‖A_clm‖ ‖A_symm_clm‖)
  refine ⟨M, le_max_left 1 _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (A_clm.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (norm_nonneg x))
  · have h1 : ‖x‖ ≤ ‖A_symm_clm‖ * ‖A x‖ := by
      simpa [A_symm_clm] using A_symm_clm.le_opNorm (A x)
    exact h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) (norm_nonneg _))

private lemma nearlyLinearHessianGrowth_comp_adjoint
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hnl : HasNearlyLinearHessianGrowth f) :
    HasNearlyLinearHessianGrowth (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)) := by
  rw [hasNearlyLinearHessianGrowth_def]
  obtain ⟨lam, hlam, hupp⟩ := (hasNearlyLinearHessianGrowth_def f).mp hnl
  let A := adjointEquiv T
  obtain ⟨M, hM1, hA_ub, hA_lb⟩ := norm_le_and_le_norm_of_equiv A
  let C_log : ℝ := Real.log M / Real.log 2 + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hC_log_pos : 0 < C_log := by positivity
  refine ⟨lam * M ^ 3 * C_log, by positivity, fun p q ↦ ?_⟩
  rw [DirectionalCaccioppoli.fderiv_fderiv_comp_linearEquiv_adjoint T f p q q]
  have hupp_A :
      fderiv ℝ (fderiv ℝ f) (A p) (A q) (A q) ≤
        lam * (Real.log (2 + ‖A p‖) / (1 + ‖A p‖)) * ‖A q‖ ^ 2 := hupp (A p) (A q)
  have h2Ap : 2 + ‖A p‖ ≤ M * (2 + ‖p‖) := by
    have h1 := hA_ub p
    nlinarith [norm_nonneg p]
  have hlog_num : Real.log (2 + ‖A p‖) ≤ C_log * Real.log (2 + ‖p‖) := by
    have h1 : Real.log (2 + ‖A p‖) ≤ Real.log (M * (2 + ‖p‖)) :=
      Real.log_le_log (by positivity) h2Ap
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlog2p : Real.log 2 ≤ Real.log (2 + ‖p‖) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg p])
    have hmul : Real.log M ≤ (Real.log M / Real.log 2) * Real.log (2 + ‖p‖) := by
      have hdiv : Real.log M = (Real.log M / Real.log 2) * Real.log 2 := by
        field_simp [hlog2_pos.ne']
      calc Real.log M
          = (Real.log M / Real.log 2) * Real.log 2 := hdiv
        _ ≤ (Real.log M / Real.log 2) * Real.log (2 + ‖p‖) :=
            mul_le_mul_of_nonneg_left hlog2p (div_nonneg hlogM_nn hlog2_pos.le)
    calc Real.log (2 + ‖A p‖)
        ≤ Real.log M + Real.log (2 + ‖p‖) := h1
      _ ≤ (Real.log M / Real.log 2) * Real.log (2 + ‖p‖) + Real.log (2 + ‖p‖) := by linarith
      _ = C_log * Real.log (2 + ‖p‖) := by dsimp [C_log]; ring
  have h1p_le : 1 + ‖p‖ ≤ M * (1 + ‖A p‖) := by
    have h1 := hA_lb p
    nlinarith [norm_nonneg (A p)]
  have hinv_den : (1 + ‖A p‖)⁻¹ ≤ M * (1 + ‖p‖)⁻¹ := by
    have hdiv : (1 + ‖p‖) / (1 + ‖A p‖) ≤ M := (div_le_iff₀ (by positivity)).mpr h1p_le
    calc (1 + ‖A p‖)⁻¹
        = ((1 + ‖p‖) / (1 + ‖A p‖)) * (1 + ‖p‖)⁻¹ := by
          field_simp [(by positivity : 1 + ‖p‖ ≠ 0), (by positivity : 1 + ‖A p‖ ≠ 0)]
      _ ≤ M * (1 + ‖p‖)⁻¹ := mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hlog_div : Real.log (2 + ‖A p‖) / (1 + ‖A p‖) ≤
      (M * C_log) * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) := by
    have hlog_nn : 0 ≤ Real.log (2 + ‖p‖) := Real.log_nonneg (by linarith [norm_nonneg p])
    calc Real.log (2 + ‖A p‖) / (1 + ‖A p‖)
        = Real.log (2 + ‖A p‖) * (1 + ‖A p‖)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (C_log * Real.log (2 + ‖p‖)) * (M * (1 + ‖p‖)⁻¹) :=
          mul_le_mul hlog_num hinv_den (by positivity) (by positivity)
      _ = (M * C_log) * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) := by
          rw [div_eq_mul_inv]; ring
  have hAq_sq : ‖A q‖ ^ 2 ≤ M ^ 2 * ‖q‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg (A q)) (hA_ub q) 2
    rwa [mul_pow] at h1
  have hL_nn : 0 ≤ Real.log (2 + ‖p‖) / (1 + ‖p‖) :=
    div_nonneg (Real.log_nonneg (by linarith [norm_nonneg p])) (by positivity)
  calc fderiv ℝ (fderiv ℝ f) (A p) (A q) (A q)
      ≤ lam * (Real.log (2 + ‖A p‖) / (1 + ‖A p‖)) * ‖A q‖ ^ 2 := hupp_A
    _ ≤ lam * ((M * C_log) * (Real.log (2 + ‖p‖) / (1 + ‖p‖))) * (M ^ 2 * ‖q‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog_div hlam.le) hAq_sq (sq_nonneg _)
          (by positivity)
    _ = (lam * M ^ 3 * C_log) * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖ ^ 2 := by ring

private lemma linearHessianDecay_comp_adjoint
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hdec : HasLinearHessianDecay f) :
    HasLinearHessianDecay (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)) := by
  rw [hasLinearHessianDecay_def]
  obtain ⟨Λ, hΛ, hbound⟩ := (hasLinearHessianDecay_def f).mp hdec
  let A := adjointEquiv T
  obtain ⟨M, hM1, hA_ub, hA_lb⟩ := norm_le_and_le_norm_of_equiv A
  refine ⟨Λ * M ^ 3, by positivity, fun p ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [DirectionalCaccioppoli.fderiv_fderiv_comp_linearEquiv_adjoint T f p v w]
  have h1 : ‖fderiv ℝ (fderiv ℝ f) (A p) (A v) (A w)‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (A p)‖ * ‖A v‖ * ‖A w‖ := by
    calc ‖fderiv ℝ (fderiv ℝ f) (A p) (A v) (A w)‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) (A p) (A v)‖ * ‖A w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (A p)‖ * ‖A v‖) * ‖A w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have h2 : ‖fderiv ℝ (fderiv ℝ f) (A p)‖ ≤ Λ * M / (1 + ‖p‖) := by
    have hb := hbound (A p)
    have h1p_le : 1 + ‖p‖ ≤ M * (1 + ‖A p‖) := by
      have hlb := hA_lb p
      nlinarith [norm_nonneg (A p)]
    have hdiv : Λ / (1 + ‖A p‖) ≤ Λ * M / (1 + ‖p‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hb.trans hdiv
  calc ‖fderiv ℝ (fderiv ℝ f) (A p) (A v) (A w)‖
      ≤ ‖fderiv ℝ (fderiv ℝ f) (A p)‖ * ‖A v‖ * ‖A w‖ := h1
    _ ≤ (Λ * M / (1 + ‖p‖)) * (M * ‖v‖) * (M * ‖w‖) :=
        mul_le_mul (mul_le_mul h2 (hA_ub v) (norm_nonneg _) (by positivity))
          (hA_ub w) (norm_nonneg _) (by positivity)
    _ = (Λ * M ^ 3) / (1 + ‖p‖) * ‖v‖ * ‖w‖ := by ring

private lemma isAffinePlanarFun_of_comp_linearEquiv
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (haff : DirectionalCaccioppoli.IsAffinePlanarFun (fun y ↦ u (T y))) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  rw [DirectionalCaccioppoli.isAffinePlanarFun_iff_exists_add_inner] at haff ⊢
  obtain ⟨c, v₀, h⟩ := haff
  refine ⟨c, T.symm.toContinuousLinearMap.adjoint v₀, fun x ↦ ?_⟩
  have hx := h (T.symm x)
  rw [T.apply_symm_apply] at hx
  rw [hx, ContinuousLinearMap.adjoint_inner_left]
  rfl

private noncomputable def pullDensity
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)

private lemma contDiff_pullDensity
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (pullDensity T f) :=
  hf.comp T.symm.toContinuousLinearMap.adjoint.contDiff

private lemma variationalDivOp_pull
    (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0) :
    ∀ y, DirectionalCaccioppoli.variationalDivOp (pullDensity T f) (fun z ↦ u (T z)) y = 0 :=
  fun y ↦ by
    change DirectionalCaccioppoli.variationalDivOp
      (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)) (fun z ↦ u (T z)) y = 0
    rw [DirectionalCaccioppoli.variationalDivOp_comp_linearEquiv T hf hu y, hsol (T y)]

/-! ### Part 4: Main general-direction Bernstein theorems (`\ref{in theo 3}` and lines 564–565) -/

/-- General-direction Bernstein theorem under nearly linear Hessian growth (Case 1 of Theorem 1.3,
`\ref{in theo 3}`): if `f, u ∈ C²(ℝ²)`, `f` satisfies positive-definite Hessian and nearly linear
Hessian growth, `u` is an entire solution of `DirectionalCaccioppoli.variationalDivOp f u = 0`, and
`HasSubpowerSlopeBoundDir u E₁ E₂` holds for linearly independent vectors `E₁, E₂ ∈ ℝ²`, then `u` is
an affine planar function. -/
theorem bernstein_nearlyLinear_general_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![E₁, E₂])
    (hbound : HasSubpowerSlopeBoundDir u E₁ E₂) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  let T := dirLinearEquiv E₁ E₂ hli
  let uT : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u (T y)
  have hboundT : HasSubpowerSlopeBound uT 0 1 := by
    obtain ⟨m, K, hm0, hm1, hK, hb⟩ := (hasSubpowerSlopeBoundDir_def u E₁ E₂).mp hbound
    refine (hasSubpowerSlopeBound_def uT 0 1).mpr ⟨m, K, hm0, hm1, hK, fun y ↦ ?_⟩
    rw [partialDeriv_eq_directionalDerivative uT 0 y,
      partialDeriv_eq_directionalDerivative uT 1 y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 0 1) y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 1 1) y,
      dirLinearEquiv_single_zero, dirLinearEquiv_single_one]
    exact hb (T y)
  exact isAffinePlanarFun_of_comp_linearEquiv T
    (bernstein_nearlyLinear (contDiff_pullDensity T hf) (hu.comp T.contDiff)
      (strictlyConvexHessian_comp_adjoint T hpos) (nearlyLinearHessianGrowth_comp_adjoint T hnl)
      (variationalDivOp_pull T hf hu hsol) (Or.inl hboundT))

/-- General-direction Bernstein theorem under linear Hessian decay (Case 2 of Theorem 1.3,
`\ref{in theo 3}`): if `f, u ∈ C²(ℝ²)`, `f` satisfies positive-definite Hessian and linear Hessian
decay, `u` is an entire solution of `DirectionalCaccioppoli.variationalDivOp f u = 0`, and
`HasLogLinearSlopeBoundDir u E₁ E₂` holds for linearly independent vectors `E₁, E₂ ∈ ℝ²`, then `u`
is an affine planar function. -/
theorem bernstein_linear_general_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![E₁, E₂])
    (hslope : HasLogLinearSlopeBoundDir u E₁ E₂) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  let T := dirLinearEquiv E₁ E₂ hli
  let uT : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u (T y)
  have hslopeT : HasLogLinearSlopeBound uT 0 1 := by
    obtain ⟨K, hK, hb⟩ := (hasLogLinearSlopeBoundDir_def u E₁ E₂).mp hslope
    refine (hasLogLinearSlopeBound_def uT 0 1).mpr ⟨K, hK, fun y ↦ ?_⟩
    rw [partialDeriv_eq_directionalDerivative uT 0 y,
      partialDeriv_eq_directionalDerivative uT 1 y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 0 1) y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 1 1) y,
      dirLinearEquiv_single_zero, dirLinearEquiv_single_one]
    exact hb (T y)
  exact isAffinePlanarFun_of_comp_linearEquiv T
    (bernstein_linear (contDiff_pullDensity T hf) (strictlyConvexHessian_comp_adjoint T hpos)
      (linearHessianDecay_comp_adjoint T hdec) (hu.comp T.contDiff)
      (variationalDivOp_pull T hf hu hsol) (Or.inl hslopeT))

/-- Unified general-direction planar Bernstein theorem (Theorem 1.3, `\ref{in theo 3}`): for any
linearly independent vectors `E₁, E₂ ∈ ℝ²`, an entire `C²` solution `u` of
`DirectionalCaccioppoli.variationalDivOp f u = 0` is affine in Case 1
(`HasNearlyLinearHessianGrowth f` with `HasSubpowerSlopeBoundDir u E₁ E₂`) and in Case 2
(`HasLinearHessianDecay f` with `HasLogLinearSlopeBoundDir u E₁ E₂`). -/
theorem bernstein_general_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![E₁, E₂])
    (hcase :
      (HasNearlyLinearHessianGrowth f ∧ HasSubpowerSlopeBoundDir u E₁ E₂) ∨
      (HasLinearHessianDecay f ∧ HasLogLinearSlopeBoundDir u E₁ E₂)) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  rcases hcase with ⟨hnl, hsub⟩ | ⟨hdec, hlog⟩
  · exact bernstein_nearlyLinear_general_dir hf hu hpos hnl hsol hli hsub
  · exact bernstein_linear_general_dir hf hu hpos hdec hsol hli hlog

/-- General-direction weighted Bernstein theorem for divergence-form variational equations under
linear Hessian decay (lines 564–565 of Section 3): for any linearly independent `E₁, E₂ ∈ ℝ²` and
any admissible `C¹` weight `ρ : [1, ∞) → (0, ∞)` satisfying `ρ'(t) > 0` and `(t⁻¹/² ρ(t))' ≤ 0`,
either the pointwise directional weight bound or the quadratic ball average bound implies that `u`
is affine. -/
theorem bernstein_linear_weight_general_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρ_pos : ∀ t ≥ 1, 0 < ρ t)
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![E₁, E₂])
    (hcond :
      (∃ c : ℝ, 0 < c ∧ ∀ x,
        DirectionalCaccioppoli.directionalWeightVec u E₁ x ^ (-(1 / 2 : ℝ)) *
          (ρ (DirectionalCaccioppoli.directionalWeightVec u E₁ x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeightVec u E₁ x)) ≤
          c * DirectionalCaccioppoli.directionalWeightVec u E₂ x ^ (1 / 2 : ℝ)) ∨
      (∃ M : ℝ, ∀ R > 0,
        R ^ (-2 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          DirectionalCaccioppoli.directionalWeightVec u E₁ x ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeightVec u E₁ x) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeightVec u E₁ x)) ≤ M)) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  let T := dirLinearEquiv E₁ E₂ hli
  let uT : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u (T y)
  have hfT := contDiff_pullDensity T hf
  have huT := hu.comp T.contDiff
  have hposT := strictlyConvexHessian_comp_adjoint T hpos
  have hdecT := linearHessianDecay_comp_adjoint T hdec
  have hsolT := variationalDivOp_pull T hf hu hsol
  have hw0 : ∀ y, DirectionalCaccioppoli.directionalWeight uT 0 y =
      DirectionalCaccioppoli.directionalWeightVec u E₁ (T y) := fun y ↦ by
    rw [DirectionalCaccioppoli.directionalWeight_apply,
      ← DirectionalCaccioppoli.directionalDerivative_single uT 0 y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 0 1) y,
      dirLinearEquiv_single_zero, DirectionalCaccioppoli.directionalWeightVec_apply]
  have hw1 : ∀ y, DirectionalCaccioppoli.directionalWeight uT 1 y =
      DirectionalCaccioppoli.directionalWeightVec u E₂ (T y) := fun y ↦ by
    rw [DirectionalCaccioppoli.directionalWeight_apply,
      ← DirectionalCaccioppoli.directionalDerivative_single uT 1 y,
      DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv T u
        (EuclideanSpace.single 1 1) y,
      dirLinearEquiv_single_one, DirectionalCaccioppoli.directionalWeightVec_apply]
  have hcondT :
      (∃ c : ℝ, 0 < c ∧ ∀ y,
        DirectionalCaccioppoli.directionalWeight uT 0 y ^ (-(1 / 2 : ℝ)) *
          (ρ (DirectionalCaccioppoli.directionalWeight uT 0 y) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeight uT 0 y)) ≤
          c * DirectionalCaccioppoli.directionalWeight uT 1 y ^ (1 / 2 : ℝ)) ∨
      (∃ M : ℝ, ∀ R > 0,
        R ^ (-2 : ℝ) * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          DirectionalCaccioppoli.directionalWeight uT 0 y ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeight uT 0 y) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight uT 0 y)) ≤ M) := by
    rcases hcond with ⟨c, hc, hA⟩ | ⟨M, hB⟩
    · refine Or.inl ⟨c, hc, fun y ↦ ?_⟩
      rw [hw0 y, hw1 y]
      exact hA (T y)
    · let T_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := T
      let T_symm_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := T.symm
      let K_T : ℝ := ‖T_clm‖ + 1
      have hK_T_pos : 0 < K_T := by positivity
      obtain ⟨c_map, _, hc_map_eq⟩ :=
        LinearMap.exists_map_addHaar_eq_smul_addHaar (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)) volume volume T.surjective
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
        DirectionalCaccioppoli.directionalWeightVec u E₁ x ^ (-1 : ℝ) *
          (ρ (DirectionalCaccioppoli.directionalWeightVec u E₁ x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeightVec u E₁ x))
      have hg_cont : Continuous g := by
        have hw_cont : Continuous (DirectionalCaccioppoli.directionalWeightVec u E₁) := by
          rw [DirectionalCaccioppoli.directionalWeightVec_def]
          have hd_eq : DirectionalCaccioppoli.directionalDerivative u E₁ =
              fun x ↦ ⟪gradient u x, E₁⟫_ℝ :=
            funext (DirectionalCaccioppoli.directionalDerivative_apply u E₁)
          rw [hd_eq]
          exact continuous_const.add
            ((Continuous.inner (hu.continuous_gradient two_ne_zero) continuous_const).pow 2)
        have hρ_cont : ContinuousOn ρ (Set.Ici 1) := fun t ht ↦ (hρ t ht).continuousWithinAt
        have hp : Continuous (fun x ↦
            DirectionalCaccioppoli.directionalWeightVec u E₁ x ^ (-1 : ℝ)) :=
          hw_cont.rpow_const fun x ↦
            Or.inl (DirectionalCaccioppoli.directionalWeightVec_pos u E₁ x).ne'
        have hnum : Continuous (fun x ↦
            ρ (DirectionalCaccioppoli.directionalWeightVec u E₁ x) ^ 2) :=
          (hρ_cont.comp_continuous hw_cont
            (DirectionalCaccioppoli.one_le_directionalWeightVec u E₁)).pow 2
        have hden : Continuous (fun x ↦
            ρ' (DirectionalCaccioppoli.directionalWeightVec u E₁ x)) :=
          hρDeriv_cont.comp_continuous hw_cont
            (DirectionalCaccioppoli.one_le_directionalWeightVec u E₁)
        exact hp.mul (hnum.div hden fun x ↦
          (hρDeriv_pos _ (DirectionalCaccioppoli.one_le_directionalWeightVec u E₁ x)).ne')
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
        have ht_pos := DirectionalCaccioppoli.directionalWeightVec_pos u E₁ x
        have hρ' := hρDeriv_pos _ (DirectionalCaccioppoli.one_le_directionalWeightVec u E₁ x)
        have hrp : 0 ≤ DirectionalCaccioppoli.directionalWeightVec u E₁ x ^ (-1 : ℝ) :=
          Real.rpow_nonneg ht_pos.le _
        dsimp [g]
        positivity
      refine Or.inr ⟨c_map.toReal * K_T ^ 2 * M, fun R hR ↦ ?_⟩
      have h_int_eq : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          DirectionalCaccioppoli.directionalWeight uT 0 y ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeight uT 0 y) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight uT 0 y))) =
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g (T y) := by
        refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [hw0 y]
      have h_ind : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g (T y)) ≤
          c_map.toReal * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R), g x := by
        let s : Set (EuclideanSpace ℝ (Fin 2)) :=
          T.symm ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
        have hs_meas : MeasurableSet s :=
          measurableSet_ball.preimage T.symm.continuous.measurable
        have hs_sub : s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R) := by
          intro x hx
          rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : ‖x‖ ≤ ‖T_clm‖ * ‖T.symm x‖ := by
            simpa [T_clm] using T_clm.le_opNorm (T.symm x)
          dsimp [K_T]
          nlinarith [norm_nonneg T_clm]
        have h_set_eq : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g (T y)) =
            ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun z ↦ g (T z)) y :=
          (integral_indicator measurableSet_ball).symm
        have h_aemeas : AEStronglyMeasurable (s.indicator g) (volume.map T) :=
          hg_cont.aestronglyMeasurable.indicator hs_meas
        have h_comp : (∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (fun z ↦ g (T z)) y) = ∫ x, s.indicator g x ∂(volume.map T) := by
          rw [integral_map T.continuous.measurable.aemeasurable h_aemeas]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
          · have hTy : T y ∈ s := by
              change T.symm (T y) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
              simpa using hy
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hTy]
          · have hTy : T y ∉ s := by
              change T.symm (T y) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
              simpa using hy
            rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hTy]
        have h_smul : (∫ x, s.indicator g x ∂(volume.map T)) =
            c_map.toReal * ∫ x in s, g x := by
          have hmap : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map T = c_map • volume :=
            hc_map_eq
          rw [hmap, integral_smul_measure, integral_indicator hs_meas, smul_eq_mul]
        have hg_intOn : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R)) :=
          (hg_cont.continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (K_T * R))).mono_set Metric.ball_subset_closedBall
        have h_mono : (∫ x in s, g x) ≤
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R), g x :=
          setIntegral_mono_set hg_intOn (ae_of_all _ hg_nn) hs_sub.eventuallySubset
        rw [h_set_eq, h_comp, h_smul]
        exact mul_le_mul_of_nonneg_left h_mono ENNReal.toReal_nonneg
      have hKTR_pos : 0 < K_T * R := mul_pos hK_T_pos hR
      have hB_KTR := hB (K_T * R) hKTR_pos
      have hR_pow : R ^ (-2 : ℝ) = K_T ^ 2 * (K_T * R) ^ (-2 : ℝ) := by
        have hr1 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
        have hr2 : (K_T * R) ^ (-2 : ℝ) = ((K_T * R) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hKTR_pos.le,
            Real.rpow_natCast]
        rw [hr1, hr2]
        field_simp [hR.ne', hK_T_pos.ne']
      rw [h_int_eq, hR_pow]
      calc K_T ^ 2 * (K_T * R) ^ (-2 : ℝ) *
            ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g (T y)
          ≤ K_T ^ 2 * (K_T * R) ^ (-2 : ℝ) *
              (c_map.toReal * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R), g x) :=
            mul_le_mul_of_nonneg_left h_ind (by positivity)
        _ = c_map.toReal * K_T ^ 2 *
              ((K_T * R) ^ (-2 : ℝ) *
                ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (K_T * R), g x) := by ring
        _ ≤ c_map.toReal * K_T ^ 2 * M :=
            mul_le_mul_of_nonneg_left hB_KTR (by positivity)
  exact isAffinePlanarFun_of_comp_linearEquiv T
    (bernstein_linear_weight hfT hposT hdecT huT hsolT hρ hρDeriv_cont hρ_pos hρDeriv_pos
      hPhi_nonpos hcondT)

end Papers.arxiv_2402_11225
