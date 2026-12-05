module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres,
   "Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem",
   arXiv:2402.18081, https://arxiv.org/abs/2402.18081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, symmetries, normal-form equations, and theorems formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.ExtendedPhaseSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Papers.arxiv_2402_18081

/-!
# Center Manifold Reduction in the Hill Restricted 4-Body Problem

Lean 4 formalization of the center manifold reduction method in Section 3.1
(`\label{sec:CMReduction}`, lines 286–351) of Peterson, Brown, Jorba, and Scheeres,
*Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem*
(`arXiv:2402.18081`, `main.tex`).

## Main declarations

- **Autonomization**:
  `Papers.arxiv_2402_18081.autonomizedHamiltonian`,
  `Papers.arxiv_2402_18081.autonomizedHamiltonian_eq_mul_extendedHamiltonian`,
  `Papers.arxiv_2402_18081.hamiltonianVectorField_autonomizedHamiltonian`,
  `Papers.arxiv_2402_18081.hasDerivAt_autonomizedHamiltonian_lift`,
  `Papers.arxiv_2402_18081.autonomizedHamiltonian_eq_of_hasDerivWithinAt`,
  `Papers.arxiv_2402_18081.hasDerivAt_extendedHamiltonian_scaled_lift`.
- **Complexification and realification**:
  `Papers.arxiv_2402_18081.complexifyPair`, `Papers.arxiv_2402_18081.complexifyPair_symm_apply`,
  `Papers.arxiv_2402_18081.complexifyPairMatrix`,
  `Papers.arxiv_2402_18081.complexifyPair_matrix_mem_symplecticGroup`,
  `Papers.arxiv_2402_18081.complexifyPair_harmonic_eq`,
  `Papers.arxiv_2402_18081.complexifyThree`, `Papers.arxiv_2402_18081.complexifyThreeMatrix`,
  `Papers.arxiv_2402_18081.complexifyThree_matrix_mem_symplecticGroup`,
  `Papers.arxiv_2402_18081.complexifyThree_quadratic_eq`.
- **Formal Poisson algebra and homological operator**:
  `Papers.arxiv_2402_18081.cmPoissonBracket`,
  `Papers.arxiv_2402_18081.cmPoissonBracket_antisymm`,
  `Papers.arxiv_2402_18081.cmPoissonBracket_leibniz`,
  `Papers.arxiv_2402_18081.cmPoissonBracket_jacobi`,
  `Papers.arxiv_2402_18081.cmQuadraticNormalForm`, `Papers.arxiv_2402_18081.cmMonomial`,
  `Papers.arxiv_2402_18081.cmPoissonBracket_quadraticNormalForm_monomial`,
  `Papers.arxiv_2402_18081.cmResonanceModule`,
  `Papers.arxiv_2402_18081.cmResonanceModule_eq_empty_of_ne_zero_mode`,
  `Papers.arxiv_2402_18081.cmResonanceModule_eq_of_nonresonant`,
  `Papers.arxiv_2402_18081.cmHomologicalFourierCoeff`, `Papers.arxiv_2402_18081.cmTrigPoly`,
  `Papers.arxiv_2402_18081.cmHomologicalFourier_hasDerivAt`,
  `Papers.arxiv_2402_18081.cmHomologicalFourier_nonresonant_time_elim`,
  `Papers.arxiv_2402_18081.cmHomologicalFourier_nonneg_mode_counterexample`,
  `Papers.arxiv_2402_18081.cmResonanceModule_nonzero_mode_counterexample`.
- **Saddle integral, Lie series, and center manifold invariance**:
  `Papers.arxiv_2402_18081.IsSaddleIntegralNormalForm`,
  `Papers.arxiv_2402_18081.cmPoissonBracket_saddleAction_eq_zero`,
  `Papers.arxiv_2402_18081.isSaddleIntegralNormalForm_iff_cmPoissonBracket_eq_zero`,
  `Papers.arxiv_2402_18081.cmLieDeriv`, `Papers.arxiv_2402_18081.lieDeriv_poissonBracket`,
  `Papers.arxiv_2402_18081.cmCenterProj`, `Papers.arxiv_2402_18081.cmCenterEmbed`,
  `Papers.arxiv_2402_18081.hamiltonianVectorField_saddleNormalForm_zero_mode`,
  `Papers.arxiv_2402_18081.hamiltonianVectorField_saddleNormalForm_center_proj`,
  `Papers.arxiv_2402_18081.saddleAction_eq_of_hasDerivAt`,
  `Papers.arxiv_2402_18081.centerManifold_invariant`.

## Source correspondence

- Lines 289–293: autonomized Hamiltonian
  $H(q, p, \tau, I_S) = \omega_S I_S + \mathcal{H}^{\mathrm{EM}}(\tau, q, p)$ on the extended
  phase space `(EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)` via
  `TauCeti.extendedHamiltonian` and `TauCeti.SymplecticForm.extended`.
- Lines 296–302, 344: symplectic
  complexification and realification `complexifyPair`, `complexifyThree`, symplectic group
  membership, and quadratic normal-form identity.
- Lines 308–332: formal Poisson algebra on
  `MvPolynomial (Fin 3 ⊕ Fin 3) ℂ`, eigenmonomial identity for `cmQuadraticNormalForm`,
  nonresonance module characterization, and Fourier ODE solver over `j : ℤ`.
- Lines 332–351: saddle integral invariance (`I₁ = q₀ p₀`), Lie derivative algebra
  `cmLieDeriv` / `lieDeriv_poissonBracket`, and center manifold invariance and energy conservation
  `centerManifold_invariant`.

## Formalization Notes

- In Eq. `\label{eqn:SolveDE}` (line 326) and line 332, the paper writes the Fourier index range
  as `j \ge 0` (and `j > 0` when eliminating time dependence). For trigonometric series
  `a_n^k(\tau) = \sum_{j \in \mathbb{Z}} a_{n,j}^k e^{j \mathrm{i}\tau}` with negative modes
  (e.g., real cosine or sine harmonics), the homological ODE sum and the condition `h_{n,j}^k = 0`
  range over `j \in \mathbb{Z}` and `j \ne 0` (`cmHomologicalFourier_nonneg_mode_counterexample`).
- Line 328 states that `J_k` contains only zero for each `k`; when `k^1 \ne k^2` (for example
  `k_1^1 \ne k_1^2` with `\omega_1 \ne 0`), `0 \notin J_k` and `J_k = \emptyset`
  (`cmResonanceModule_nonzero_mode_counterexample`).
-/

@[expose] public section

open Complex Matrix MvPolynomial
open scoped InnerProductSpace Real

private abbrev Phase3 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
private abbrev Phase2 := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
private abbrev Poly3 := MvPolynomial (Fin 3 ⊕ Fin 3) ℂ

/-! ### 1. Autonomization on extended phase space -/

section Autonomization

/-- The autonomized Hamiltonian `H_auto(x, τ, I_S) = ω_S * I_S + H_EM(τ, x)` on the extended
phase space `(EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)`. -/
def autonomizedHamiltonian (ω_S : ℝ)
    (H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ)
    (y : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)) : ℝ :=
  ω_S * y.2.2 + H_EM y.2.1 y.1

theorem autonomizedHamiltonian_def (ω_S : ℝ)
    (H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ)
    (y : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)) :
    autonomizedHamiltonian ω_S H_EM y = ω_S * y.2.2 + H_EM y.2.1 y.1 := rfl

@[simp]
theorem autonomizedHamiltonian_apply (ω_S : ℝ)
    (H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (τ I_S : ℝ) :
    autonomizedHamiltonian ω_S H_EM (x, (τ, I_S)) = ω_S * I_S + H_EM τ x := rfl

/-- For `ω_S ≠ 0`, `autonomizedHamiltonian ω_S H_EM` is `ω_S` times `TauCeti.extendedHamiltonian`
applied to the rescaled time-dependent Hamiltonian `ω_S⁻¹ * H_EM`. -/
theorem autonomizedHamiltonian_eq_mul_extendedHamiltonian {ω_S : ℝ} (hω : ω_S ≠ 0)
    (H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ)
    (y : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)) :
    autonomizedHamiltonian ω_S H_EM y =
      ω_S * TauCeti.extendedHamiltonian (fun τ z ↦ ω_S⁻¹ * H_EM τ z) y := by
  rw [autonomizedHamiltonian_def, TauCeti.extendedHamiltonian_apply, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hω, one_mul]

/-- Under scaled time `τ = ω_S * t` (`ω_S ≠ 0`), `autonomizedHamiltonian` matches `ω_S` times
`TauCeti.extendedHamiltonian` for `fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z`. -/
theorem autonomizedHamiltonian_scaledClock_eq {ω_S : ℝ} (hω : ω_S ≠ 0)
    (H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (t e : ℝ) :
    autonomizedHamiltonian ω_S H_EM (x, (ω_S * t, e)) =
      ω_S * TauCeti.extendedHamiltonian (fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z) (x, (t, e)) := by
  rw [autonomizedHamiltonian_apply, TauCeti.extendedHamiltonian_apply, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hω, one_mul]

private lemma hasFDerivAt_autonomizedHamiltonian (ω_S : ℝ) {H_EM : ℝ → Phase3 → ℝ}
    {τ : ℝ} {x : Phase3} (hH : DifferentiableAt ℝ (Function.uncurry H_EM) (τ, x)) (I_S : ℝ) :
    HasFDerivAt (autonomizedHamiltonian ω_S H_EM)
      (ω_S • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Phase3 (ℝ × ℝ))) +
        (_root_.timeFDeriv (Function.uncurry H_EM) τ x •
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Phase3 (ℝ × ℝ))) +
          (fderiv ℝ (H_EM τ) x).comp (ContinuousLinearMap.fst ℝ Phase3 (ℝ × ℝ))))
      (x, (τ, I_S)) := by
  have hlin : HasFDerivAt (fun y : Phase3 × (ℝ × ℝ) ↦ ω_S * y.2.2)
      (ω_S • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Phase3 (ℝ × ℝ))))
      (x, (τ, I_S)) := by
    simpa [smul_eq_mul] using (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ Phase3 (ℝ × ℝ))).hasFDerivAt.const_mul ω_S)
  exact hlin.add (TauCeti.hasFDerivAt_apply_snd_fst hH I_S)

/-- Where `H_EM` is jointly differentiable, the Hamiltonian vector field of
`autonomizedHamiltonian ω_S H_EM` for `stdSymplecticForm.extended` has spatial component
`X_{H_EM(τ)}`, clock speed `ω_S`, and momentum rate `-∂_τ H_EM(τ, x)`. -/
theorem hamiltonianVectorField_autonomizedHamiltonian (ω_S : ℝ)
    {H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hH : DifferentiableAt ℝ (Function.uncurry H_EM) (τ, x)) (I_S : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).extended.hamiltonianVectorField
        (autonomizedHamiltonian ω_S H_EM) (x, (τ, I_S)) =
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
        (H_EM τ) x, (ω_S, -_root_.timeFDeriv (Function.uncurry H_EM) τ x)) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_autonomizedHamiltonian ω_S hH I_S).fderiv]
  intro w
  rw [TauCeti.SymplecticForm.extended_apply, TauCeti.SymplecticForm.apply_hamiltonianVectorField]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Lifting a solution of `x'(t) = X_{H_EM(ω_S * t + τ₀)}(x(t))` (`ω_S ≠ 0`) to the extended
phase space produces an integral curve of `autonomizedHamiltonian ω_S H_EM` on which the
autonomized energy equals the constant `ω_S * c`. -/
theorem hasDerivAt_autonomizedHamiltonian_lift {ω_S : ℝ} (hω : ω_S ≠ 0)
    {H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ (Function.uncurry H_EM) (ω_S * t + τ₀, x t))
    (hx : HasDerivAt x
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
        (H_EM (ω_S * t + τ₀)) (x t)) t)
    (c : ℝ) :
    HasDerivAt
        (fun u ↦ (x u, (ω_S * u + τ₀, c - ω_S⁻¹ * H_EM (ω_S * u + τ₀) (x u))))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).extended.hamiltonianVectorField
          (autonomizedHamiltonian ω_S H_EM)
          (x t, (ω_S * t + τ₀, c - ω_S⁻¹ * H_EM (ω_S * t + τ₀) (x t)))) t ∧
      autonomizedHamiltonian ω_S H_EM
        (x t, (ω_S * t + τ₀, c - ω_S⁻¹ * H_EM (ω_S * t + τ₀) (x t))) = ω_S * c := by
  rw [hamiltonianVectorField_autonomizedHamiltonian ω_S hH]
  have hτ : HasDerivAt (fun u : ℝ ↦ ω_S * u + τ₀) ω_S t := by
    simpa using (((hasDerivAt_id t).const_mul ω_S).add_const τ₀)
  have hH_comp : HasDerivAt (fun u ↦ H_EM (ω_S * u + τ₀) (x u))
      (ω_S * _root_.timeFDeriv (Function.uncurry H_EM) (ω_S * t + τ₀) (x t)) t := by
    have hcomp := hH.hasFDerivAt.comp_hasDerivAt t (hτ.prodMk hx)
    let X₀ := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      (H_EM (ω_S * t + τ₀)) (x t)
    have hsplit : (ω_S, X₀) = ω_S • (1, (0 : Phase3)) + (0, X₀) := by ext <;> simp
    have hval : (fderiv ℝ (Function.uncurry H_EM) (ω_S * t + τ₀, x t)) (ω_S, X₀) =
        ω_S * _root_.timeFDeriv (Function.uncurry H_EM) (ω_S * t + τ₀) (x t) := by
      rw [hsplit, map_add, map_smul, smul_eq_mul]
      have ht_eq : (fderiv ℝ (Function.uncurry H_EM) (ω_S * t + τ₀, x t)) (1, (0 : Phase3)) =
          _root_.timeFDeriv (Function.uncurry H_EM) (ω_S * t + τ₀) (x t) := by
        rw [timeFDeriv_apply]
      have hs_eq : (fderiv ℝ (Function.uncurry H_EM) (ω_S * t + τ₀, x t)) (0, X₀) =
          fderiv ℝ (H_EM (ω_S * t + τ₀)) (x t) X₀ := by
        have hsp : _root_.spatialFDeriv (Function.uncurry H_EM) (x t) (ω_S * t + τ₀) =
            fderiv ℝ (H_EM (ω_S * t + τ₀)) (x t) :=
          (_root_.fderiv_timeSlice (𝕜 := ℝ) hH).symm
        rw [← hsp, _root_.spatialFDeriv_apply]
      rw [ht_eq, hs_eq, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, add_zero]
    rw [← hval]
    exact hcomp
  have hI : HasDerivAt (fun u ↦ c - ω_S⁻¹ * H_EM (ω_S * u + τ₀) (x u))
      (-_root_.timeFDeriv (Function.uncurry H_EM) (ω_S * t + τ₀) (x t)) t := by
    refine ((hH_comp.const_mul ω_S⁻¹).const_sub c).congr_deriv ?_
    field_simp [hω]
  refine ⟨hx.prodMk (hτ.prodMk hI), ?_⟩
  rw [autonomizedHamiltonian_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
  ring

/-- Conservation of autonomized energy along any integral curve of `autonomizedHamiltonian` on a
preconnected time set where `H_EM` is jointly differentiable along the curve. -/
theorem autonomizedHamiltonian_eq_of_hasDerivWithinAt (ω_S : ℝ)
    {H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ}
    {y : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hy : ∀ t ∈ s, HasDerivWithinAt y
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).extended.hamiltonianVectorField
        (autonomizedHamiltonian ω_S H_EM) (y t)) s t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry H_EM) ((y t).2.1, (y t).1))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    autonomizedHamiltonian ω_S H_EM (y t) = autonomizedHamiltonian ω_S H_EM (y t₀) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).extended
    |>.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hy
      (fun r hr ↦ (hasFDerivAt_autonomizedHamiltonian ω_S (hH r hr) (y r).2.2).differentiableAt)
      ht₀ ht

/-- Lifting a solution of the time-rescaled nonautonomous Hamiltonian
`fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z` (`ω_S ≠ 0`) via `TauCeti.extendedHamiltonian` produces an
integral curve of `stdSymplecticForm.extended` on which `TauCeti.extendedHamiltonian` equals `c`.
-/
theorem hasDerivAt_extendedHamiltonian_scaled_lift {ω_S : ℝ} (hω : ω_S ≠ 0)
    {H_EM : ℝ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hH : DifferentiableAt ℝ (Function.uncurry H_EM) (ω_S * t, x t))
    (hx : HasDerivAt x
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
        (fun z ↦ ω_S⁻¹ * H_EM (ω_S * t) z) (x t)) t)
    (c : ℝ) :
    HasDerivAt
        (fun u ↦ (x u, (u, c - ω_S⁻¹ * H_EM (ω_S * u) (x u))))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).extended.hamiltonianVectorField
          (TauCeti.extendedHamiltonian (fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z))
          (x t, (t, c - ω_S⁻¹ * H_EM (ω_S * t) (x t)))) t ∧
      TauCeti.extendedHamiltonian (fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z)
        (x t, (t, c - ω_S⁻¹ * H_EM (ω_S * t) (x t))) = c ∧
      autonomizedHamiltonian ω_S H_EM
        (x t, (ω_S * t, c - ω_S⁻¹ * H_EM (ω_S * t) (x t))) = ω_S * c := by
  have hlin : HasFDerivAt (fun p : ℝ × Phase3 ↦ (ω_S * p.1, p.2))
      ((ω_S • ContinuousLinearMap.fst ℝ ℝ Phase3).prod (ContinuousLinearMap.snd ℝ ℝ Phase3))
      (t, x t) :=
    (hasFDerivAt_fst.const_mul ω_S).prodMk hasFDerivAt_snd
  have hmap : DifferentiableAt ℝ
      (Function.uncurry fun s z ↦ ω_S⁻¹ * H_EM (ω_S * s) z) (t, x t) := by
    have h1 : DifferentiableAt ℝ (Function.uncurry H_EM)
        ((fun p : ℝ × Phase3 ↦ (ω_S * p.1, p.2)) (t, x t)) := hH
    exact (DifferentiableAt.comp (t, x t) h1 hlin.differentiableAt).const_mul ω_S⁻¹
  refine ⟨TauCeti.SymplecticForm.hasDerivAt_extended_hamiltonianVectorField_of_hasDerivAt
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))) hmap hx c, ?_, ?_⟩
  · simp [TauCeti.extendedHamiltonian_apply]
  · rw [autonomizedHamiltonian_scaledClock_eq hω]; simp [TauCeti.extendedHamiltonian_apply]

end Autonomization

/-! ### 2. Complexification and realification canonical transformations -/

section Complexification

private lemma sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Symplectic complexification transformation `(q̃, p̃) ↦ ((q̃ + i p̃)/√2, (i q̃ + p̃)/√2)` for a
single elliptic degree of freedom, with explicit realification inverse
`(q, p) ↦ ((q - i p)/√2, (-i q + p)/√2)`. -/
noncomputable def complexifyPair : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun z := ((z.1 + I * z.2) / (Real.sqrt 2 : ℂ), (I * z.1 + z.2) / (Real.sqrt 2 : ℂ))
  invFun w := ((w.1 - I * w.2) / (Real.sqrt 2 : ℂ), (-I * w.1 + w.2) / (Real.sqrt 2 : ℂ))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring
  left_inv z := by
    ext <;> dsimp only <;> field_simp [sqrt_two_ne_zero] <;>
      ring_nf <;> simp only [I_sq, sqrt_two_sq] <;> ring
  right_inv w := by
    ext <;> dsimp only <;> field_simp [sqrt_two_ne_zero] <;>
      ring_nf <;> simp only [I_sq, sqrt_two_sq] <;> ring

theorem complexifyPair_def (z : ℂ × ℂ) :
    complexifyPair z =
      ((z.1 + I * z.2) / (Real.sqrt 2 : ℂ), (I * z.1 + z.2) / (Real.sqrt 2 : ℂ)) := rfl

@[simp]
theorem complexifyPair_apply (qtilde ptilde : ℂ) :
    complexifyPair (qtilde, ptilde) =
      ((qtilde + I * ptilde) / (Real.sqrt 2 : ℂ), (I * qtilde + ptilde) / (Real.sqrt 2 : ℂ)) := rfl

/-- Explicit inverse (realification) of `complexifyPair`:
`(q, p) ↦ ((q - i p)/√2, (-i q + p)/√2)`. -/
@[simp]
theorem complexifyPair_symm_apply (q p : ℂ) :
    complexifyPair.symm (q, p) =
      ((q - I * p) / (Real.sqrt 2 : ℂ), (-I * q + p) / (Real.sqrt 2 : ℂ)) := rfl

/-- Complexification maps the elliptic quadratic term `(ω / 2)(q² + p²)` into `i ω q̃ p̃`. -/
theorem complexifyPair_harmonic_eq (ω qtilde ptilde : ℂ) :
    (ω / 2) * ((complexifyPair (qtilde, ptilde)).1 ^ 2 +
        (complexifyPair (qtilde, ptilde)).2 ^ 2) = I * ω * qtilde * ptilde := by
  rw [complexifyPair_apply]; dsimp only
  field_simp [sqrt_two_ne_zero]; ring_nf; simp only [I_sq, sqrt_two_sq]; ring

/-- The `2 × 2` complex matrix representing `complexifyPair` on `Fin 1 ⊕ Fin 1`. -/
noncomputable def complexifyPairMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  fromBlocks
    (diagonal fun _ ↦ (1 : ℂ) / (Real.sqrt 2 : ℂ)) (diagonal fun _ ↦ I / (Real.sqrt 2 : ℂ))
    (diagonal fun _ ↦ I / (Real.sqrt 2 : ℂ)) (diagonal fun _ ↦ (1 : ℂ) / (Real.sqrt 2 : ℂ))

theorem complexifyPairMatrix_def :
    complexifyPairMatrix = fromBlocks
      (diagonal fun _ ↦ (1 : ℂ) / (Real.sqrt 2 : ℂ)) (diagonal fun _ ↦ I / (Real.sqrt 2 : ℂ))
      (diagonal fun _ ↦ I / (Real.sqrt 2 : ℂ)) (diagonal fun _ ↦ (1 : ℂ) / (Real.sqrt 2 : ℂ)) := rfl

/-- Applying `complexifyPairMatrix` to `(q̃, p̃)` recovers `complexifyPair (q̃, p̃)`. -/
theorem complexifyPairMatrix_mulVec (qtilde ptilde : ℂ) :
    complexifyPairMatrix *ᵥ Sum.elim (fun _ : Fin 1 ↦ qtilde) (fun _ : Fin 1 ↦ ptilde) =
      Sum.elim (fun _ : Fin 1 ↦ (complexifyPair (qtilde, ptilde)).1)
        (fun _ : Fin 1 ↦ (complexifyPair (qtilde, ptilde)).2) := by
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [complexifyPairMatrix, fromBlocks_mulVec] <;> ring

/-- The `2 × 2` complexification matrix lies in `Matrix.symplecticGroup (Fin 1) ℂ`. -/
theorem complexifyPair_matrix_mem_symplecticGroup :
    complexifyPairMatrix ∈ symplecticGroup (Fin 1) ℂ := by
  rw [complexifyPairMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp [diagonal_transpose, diagonal_mul_diagonal, mul_comm],
    by simp [diagonal_transpose, diagonal_mul_diagonal, mul_comm], ?_⟩
  ext i j; fin_cases i; fin_cases j
  simp only [diagonal_transpose, diagonal_mul_diagonal, one_apply_eq]
  change (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) -
      (I / (Real.sqrt 2 : ℂ)) * (I / (Real.sqrt 2 : ℂ)) = 1
  field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq, I_sq]; norm_num

/-- Six-dimensional canonical complexification fixing mode `0` (saddle) and complexifying modes
`1` and `2` (elliptic centers). -/
noncomputable def complexifyThree :
    ((Fin 3 → ℂ) × (Fin 3 → ℂ)) ≃ₗ[ℂ] ((Fin 3 → ℂ) × (Fin 3 → ℂ)) where
  toFun z :=
    (fun l ↦ if l = 0 then z.1 l else (complexifyPair (z.1 l, z.2 l)).1,
     fun l ↦ if l = 0 then z.2 l else (complexifyPair (z.1 l, z.2 l)).2)
  invFun w :=
    (fun l ↦ if l = 0 then w.1 l else (complexifyPair.symm (w.1 l, w.2 l)).1,
     fun l ↦ if l = 0 then w.2 l else (complexifyPair.symm (w.1 l, w.2 l)).2)
  map_add' x y := by ext l <;> by_cases hl : l = 0 <;> simp [hl, mul_add] <;> ring
  map_smul' c x := by ext l <;> by_cases hl : l = 0 <;> simp [hl] <;> ring
  left_inv z := by
    ext l <;> by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
    · exact congrArg Prod.fst (complexifyPair.symm_apply_apply (z.1 l, z.2 l))
    · exact congrArg Prod.snd (complexifyPair.symm_apply_apply (z.1 l, z.2 l))
  right_inv w := by
    ext l <;> by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
    · exact congrArg Prod.fst (complexifyPair.apply_symm_apply (w.1 l, w.2 l))
    · exact congrArg Prod.snd (complexifyPair.apply_symm_apply (w.1 l, w.2 l))

theorem complexifyThree_def (z : (Fin 3 → ℂ) × (Fin 3 → ℂ)) :
    complexifyThree z =
      (fun l ↦ if l = 0 then z.1 l else (complexifyPair (z.1 l, z.2 l)).1,
       fun l ↦ if l = 0 then z.2 l else (complexifyPair (z.1 l, z.2 l)).2) := rfl

@[simp]
theorem complexifyThree_apply_zero (qtilde ptilde : Fin 3 → ℂ) :
    (complexifyThree (qtilde, ptilde)).1 0 = qtilde 0 ∧
      (complexifyThree (qtilde, ptilde)).2 0 = ptilde 0 := by simp [complexifyThree_def]

@[simp]
theorem complexifyThree_apply_ne_zero (qtilde ptilde : Fin 3 → ℂ) {l : Fin 3} (hl : l ≠ 0) :
    ((complexifyThree (qtilde, ptilde)).1 l, (complexifyThree (qtilde, ptilde)).2 l) =
      complexifyPair (qtilde l, ptilde l) := by ext <;> simp [complexifyThree_def, hl]

@[simp]
theorem complexifyThree_symm_apply_zero (q p : Fin 3 → ℂ) :
    (complexifyThree.symm (q, p)).1 0 = q 0 ∧
      (complexifyThree.symm (q, p)).2 0 = p 0 := by simp [complexifyThree]

@[simp]
theorem complexifyThree_symm_apply_ne_zero (q p : Fin 3 → ℂ) {l : Fin 3} (hl : l ≠ 0) :
    ((complexifyThree.symm (q, p)).1 l, (complexifyThree.symm (q, p)).2 l) =
      complexifyPair.symm (q l, p l) := by ext <;> simp [complexifyThree, hl]

/-- Under `complexifyThree`, the saddle × center × center quadratic Hamiltonian transforms to
`ω₁ q̃₀ p̃₀ + i ω₂ q̃₁ p̃₁ + i ω₃ q̃₂ p̃₂`. -/
theorem complexifyThree_quadratic_eq (ω₁ ω₂ ω₃ : ℂ) (qtilde ptilde : Fin 3 → ℂ) :
    ω₁ * (complexifyThree (qtilde, ptilde)).1 0 * (complexifyThree (qtilde, ptilde)).2 0 +
        (ω₂ / 2) * ((complexifyThree (qtilde, ptilde)).1 1 ^ 2 +
          (complexifyThree (qtilde, ptilde)).2 1 ^ 2) +
        (ω₃ / 2) * ((complexifyThree (qtilde, ptilde)).1 2 ^ 2 +
          (complexifyThree (qtilde, ptilde)).2 2 ^ 2) =
      ω₁ * qtilde 0 * ptilde 0 + I * ω₂ * qtilde 1 * ptilde 1 + I * ω₃ * qtilde 2 * ptilde 2 := by
  have h0 := complexifyThree_apply_zero qtilde ptilde
  have hm1 := complexifyThree_apply_ne_zero qtilde ptilde (by decide : (1 : Fin 3) ≠ 0)
  have hm2 := complexifyThree_apply_ne_zero qtilde ptilde (by decide : (2 : Fin 3) ≠ 0)
  rw [h0.1, h0.2,
    show (complexifyThree (qtilde, ptilde)).1 1 = (complexifyPair (qtilde 1, ptilde 1)).1 from
      congrArg Prod.fst hm1,
    show (complexifyThree (qtilde, ptilde)).2 1 = (complexifyPair (qtilde 1, ptilde 1)).2 from
      congrArg Prod.snd hm1,
    show (complexifyThree (qtilde, ptilde)).1 2 = (complexifyPair (qtilde 2, ptilde 2)).1 from
      congrArg Prod.fst hm2,
    show (complexifyThree (qtilde, ptilde)).2 2 = (complexifyPair (qtilde 2, ptilde 2)).2 from
      congrArg Prod.snd hm2,
    complexifyPair_harmonic_eq ω₂ (qtilde 1) (ptilde 1),
    complexifyPair_harmonic_eq ω₃ (qtilde 2) (ptilde 2)]

/-- The `6 × 6` complex matrix representing `complexifyThree` on `Fin 3 ⊕ Fin 3`. -/
noncomputable def complexifyThreeMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fromBlocks
    (diagonal fun l : Fin 3 ↦ if l = 0 then (1 : ℂ) else (1 : ℂ) / (Real.sqrt 2 : ℂ))
    (diagonal fun l : Fin 3 ↦ if l = 0 then (0 : ℂ) else I / (Real.sqrt 2 : ℂ))
    (diagonal fun l : Fin 3 ↦ if l = 0 then (0 : ℂ) else I / (Real.sqrt 2 : ℂ))
    (diagonal fun l : Fin 3 ↦ if l = 0 then (1 : ℂ) else (1 : ℂ) / (Real.sqrt 2 : ℂ))

theorem complexifyThreeMatrix_def :
    complexifyThreeMatrix = fromBlocks
      (diagonal fun l : Fin 3 ↦ if l = 0 then (1 : ℂ) else (1 : ℂ) / (Real.sqrt 2 : ℂ))
      (diagonal fun l : Fin 3 ↦ if l = 0 then (0 : ℂ) else I / (Real.sqrt 2 : ℂ))
      (diagonal fun l : Fin 3 ↦ if l = 0 then (0 : ℂ) else I / (Real.sqrt 2 : ℂ))
      (diagonal fun l : Fin 3 ↦ if l = 0 then (1 : ℂ) else (1 : ℂ) / (Real.sqrt 2 : ℂ)) := rfl

/-- Applying `complexifyThreeMatrix` to `(q̃, p̃)` matches `complexifyThree (q̃, p̃)`. -/
theorem complexifyThreeMatrix_mulVec (qtilde ptilde : Fin 3 → ℂ) :
    complexifyThreeMatrix *ᵥ Sum.elim qtilde ptilde =
      Sum.elim (complexifyThree (qtilde, ptilde)).1 (complexifyThree (qtilde, ptilde)).2 := by
  ext x
  rcases x with l | l <;> fin_cases l <;>
    simp [complexifyThreeMatrix, complexifyThree_def, fromBlocks_mulVec, mulVec_diagonal] <;> ring

/-- The `6 × 6` complexification matrix lies in `Matrix.symplecticGroup (Fin 3) ℂ`. -/
theorem complexifyThree_matrix_mem_symplecticGroup :
    complexifyThreeMatrix ∈ symplecticGroup (Fin 3) ℂ := by
  rw [complexifyThreeMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp [diagonal_transpose, diagonal_mul_diagonal, mul_comm],
    by simp [diagonal_transpose, diagonal_mul_diagonal, mul_comm], ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · simp [hi]
    · simp only [diagonal_transpose, diagonal_mul_diagonal, one_apply_eq]
      rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      simp only [hi, ↓reduceIte]
      field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq, I_sq]; norm_num
  · simp [diagonal_transpose, diagonal_mul_diagonal, hij]

end Complexification

/-! ### 3. Formal Poisson algebra and degree-n homological operator -/

section PoissonAndHomological

/-- Formal canonical Poisson bracket on `MvPolynomial (Fin 3 ⊕ Fin 3) ℂ`, where `Sum.inl l`
denotes `q_l` and `Sum.inr l` denotes `p_l`. -/
noncomputable def cmPoissonBracket (f g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
  ∑ l : Fin 3, (pderiv (Sum.inl l) f * pderiv (Sum.inr l) g -
    pderiv (Sum.inr l) f * pderiv (Sum.inl l) g)

theorem cmPoissonBracket_def (f g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f g = ∑ l : Fin 3, (pderiv (Sum.inl l) f * pderiv (Sum.inr l) g -
      pderiv (Sum.inr l) f * pderiv (Sum.inl l) g) := rfl

/-- Antisymmetry of `cmPoissonBracket`. -/
theorem cmPoissonBracket_antisymm (f g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f g = -cmPoissonBracket g f := by
  simp only [cmPoissonBracket_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

@[simp]
theorem cmPoissonBracket_self (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f f = 0 := by simp [cmPoissonBracket_def, mul_comm]

@[simp]
theorem cmPoissonBracket_C_left (c : ℂ) (g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket (C c) g = 0 := by simp [cmPoissonBracket_def]

@[simp]
theorem cmPoissonBracket_C_right (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) (c : ℂ) :
    cmPoissonBracket f (C c) = 0 := by simp [cmPoissonBracket_def]

/-- Additivity of `cmPoissonBracket` in its first argument. -/
theorem cmPoissonBracket_add_left (f₁ f₂ g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket (f₁ + f₂) g = cmPoissonBracket f₁ g + cmPoissonBracket f₂ g := by
  simp only [cmPoissonBracket_def, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Additivity of `cmPoissonBracket` in its second argument. -/
theorem cmPoissonBracket_add_right (f g₁ g₂ : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f (g₁ + g₂) = cmPoissonBracket f g₁ + cmPoissonBracket f g₂ := by
  simp only [cmPoissonBracket_def, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Scalar linearity of `cmPoissonBracket` in its first argument. -/
theorem cmPoissonBracket_smul_left (c : ℂ) (f g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket (c • f) g = c • cmPoissonBracket f g := by
  simp only [cmPoissonBracket_def, smul_eq_C_mul, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Scalar linearity of `cmPoissonBracket` in its second argument. -/
theorem cmPoissonBracket_smul_right (c : ℂ) (f g : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f (c • g) = c • cmPoissonBracket f g := by
  simp only [cmPoissonBracket_def, smul_eq_C_mul, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Leibniz derivation rule for `cmPoissonBracket f` in its second argument. -/
theorem cmPoissonBracket_leibniz (f g h : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f (g * h) = cmPoissonBracket f g * h + g * cmPoissonBracket f h := by
  simp only [cmPoissonBracket_def, pderiv_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Leibniz derivation rule for `cmPoissonBracket` in its first argument. -/
theorem cmPoissonBracket_leibniz_left (f g h : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket (f * g) h = cmPoissonBracket f h * g + f * cmPoissonBracket g h := by
  rw [cmPoissonBracket_antisymm (f * g) h, cmPoissonBracket_leibniz,
    cmPoissonBracket_antisymm h f, cmPoissonBracket_antisymm h g]
  ring

private noncomputable def jacobiLeft (f g h : Poly3) : Poly3 :=
  ∑ l : Fin 3, ∑ k : Fin 3,
    (pderiv (Sum.inl l) f * (pderiv (Sum.inr l) (pderiv (Sum.inl k) g) * pderiv (Sum.inr k) h -
        pderiv (Sum.inr l) (pderiv (Sum.inr k) g) * pderiv (Sum.inl k) h) -
     pderiv (Sum.inr l) f * (pderiv (Sum.inl l) (pderiv (Sum.inl k) g) * pderiv (Sum.inr k) h -
        pderiv (Sum.inl l) (pderiv (Sum.inr k) g) * pderiv (Sum.inl k) h))

private noncomputable def jacobiRight (f g h : Poly3) : Poly3 :=
  ∑ l : Fin 3, ∑ k : Fin 3,
    (pderiv (Sum.inl l) f * (pderiv (Sum.inl k) g * pderiv (Sum.inr l) (pderiv (Sum.inr k) h) -
        pderiv (Sum.inr k) g * pderiv (Sum.inr l) (pderiv (Sum.inl k) h)) -
     pderiv (Sum.inr l) f * (pderiv (Sum.inl k) g * pderiv (Sum.inl l) (pderiv (Sum.inr k) h) -
        pderiv (Sum.inr k) g * pderiv (Sum.inl l) (pderiv (Sum.inl k) h)))

private lemma cmPoissonBracket_eq_jacobiLeft_add_jacobiRight (f g h : Poly3) :
    cmPoissonBracket f (cmPoissonBracket g h) = jacobiLeft f g h + jacobiRight f g h := by
  simp only [cmPoissonBracket_def, jacobiLeft, jacobiRight, map_sum, map_sub, pderiv_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, mul_add, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma jacobiLeft_add_jacobiRight_eq_zero (f g h : Poly3) :
    jacobiLeft f g h + jacobiRight h f g = 0 := by
  unfold jacobiLeft jacobiRight
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [pderiv_comm (Sum.inl k) (Sum.inr l) g, pderiv_comm (Sum.inr k) (Sum.inr l) g,
    pderiv_comm (Sum.inl k) (Sum.inl l) g, pderiv_comm (Sum.inr k) (Sum.inl l) g]
  ring

/-- Jacobi identity for `cmPoissonBracket`. -/
theorem cmPoissonBracket_jacobi (f g h : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket f (cmPoissonBracket g h) + cmPoissonBracket g (cmPoissonBracket h f) +
        cmPoissonBracket h (cmPoissonBracket f g) = 0 := by
  rw [cmPoissonBracket_eq_jacobiLeft_add_jacobiRight f g h,
    cmPoissonBracket_eq_jacobiLeft_add_jacobiRight g h f,
    cmPoissonBracket_eq_jacobiLeft_add_jacobiRight h f g]
  calc
    (jacobiLeft f g h + jacobiRight f g h) + (jacobiLeft g h f + jacobiRight g h f) +
        (jacobiLeft h f g + jacobiRight h f g)
        = (jacobiLeft f g h + jacobiRight h f g) + (jacobiLeft g h f + jacobiRight f g h) +
            (jacobiLeft h f g + jacobiRight g h f) := by ring
    _ = 0 := by
        rw [jacobiLeft_add_jacobiRight_eq_zero f g h,
          jacobiLeft_add_jacobiRight_eq_zero g h f,
          jacobiLeft_add_jacobiRight_eq_zero h f g]
        ring

/-- Quadratic diagonal normal-form Hamiltonian `H₂ = ∑ l, ωbar l * q_l * p_l`. -/
noncomputable def cmQuadraticNormalForm (ωbar : Fin 3 → ℂ) : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
  ∑ l : Fin 3, C (ωbar l) * X (Sum.inl l) * X (Sum.inr l)

theorem cmQuadraticNormalForm_def (ωbar : Fin 3 → ℂ) :
    cmQuadraticNormalForm ωbar = ∑ l : Fin 3, C (ωbar l) * X (Sum.inl l) * X (Sum.inr l) := rfl

/-- Canonical monomial `q^{k₁} p^{k₂}` on `Fin 3 ⊕ Fin 3`. -/
noncomputable def cmMonomial (k₁ k₂ : Fin 3 → ℕ) : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
  (∏ l : Fin 3, X (Sum.inl l) ^ k₁ l) * (∏ l : Fin 3, X (Sum.inr l) ^ k₂ l)

theorem cmMonomial_def (k₁ k₂ : Fin 3 → ℕ) :
    cmMonomial k₁ k₂ =
      (∏ l : Fin 3, X (Sum.inl l) ^ k₁ l) * (∏ l : Fin 3, X (Sum.inr l) ^ k₂ l) := rfl

private lemma cmMonomial_eq_monomial (k₁ k₂ : Fin 3 → ℕ) :
    cmMonomial k₁ k₂ = monomial (Finsupp.equivFunOnFinite.symm (Sum.elim k₁ k₂)) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, cmMonomial_def]
  simp

/-- Homological eigenmonomial theorem: `{H₂, q^{k₁} p^{k₂}} = ⟨ω̄, k₂ - k₁⟩ q^{k₁} p^{k₂}`. -/
theorem cmPoissonBracket_quadraticNormalForm_monomial (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ) :
    cmPoissonBracket (cmQuadraticNormalForm ωbar) (cmMonomial k₁ k₂) =
      C (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) * cmMonomial k₁ k₂ := by
  let m : Fin 3 ⊕ Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim k₁ k₂)
  have hp_inl : ∀ l : Fin 3, pderiv (Sum.inl l) (cmQuadraticNormalForm ωbar) =
      C (ωbar l) * X (Sum.inr l) := fun l ↦ by
    rw [cmQuadraticNormalForm_def, map_sum]
    refine (Finset.sum_eq_single l (fun n _ hn ↦ ?_)
      (fun hl ↦ absurd (Finset.mem_univ l) hl)).trans ?_
    · simp [pderiv_X_of_ne (fun h ↦ hn (Sum.inl.inj h))]
    · simp [mul_comm]
  have hp_inr : ∀ l : Fin 3, pderiv (Sum.inr l) (cmQuadraticNormalForm ωbar) =
      C (ωbar l) * X (Sum.inl l) := fun l ↦ by
    rw [cmQuadraticNormalForm_def, map_sum]
    refine (Finset.sum_eq_single l (fun n _ hn ↦ ?_)
      (fun hl ↦ absurd (Finset.mem_univ l) hl)).trans ?_
    · simp [pderiv_X_of_ne (fun h ↦ hn (Sum.inr.inj h))]
    · simp
  rw [cmPoissonBracket_def, cmMonomial_eq_monomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : X (Sum.inl l) * pderiv (Sum.inl l) (monomial m (1 : ℂ)) =
      C (k₁ l : ℂ) * monomial m 1 := by
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, C_eq_natCast]; simp [m]
  have h2 : X (Sum.inr l) * pderiv (Sum.inr l) (monomial m (1 : ℂ)) =
      C (k₂ l : ℂ) * monomial m 1 := by
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, C_eq_natCast]; simp [m]
  rw [hp_inl l, hp_inr l, map_mul, map_sub]
  calc
    C (ωbar l) * X (Sum.inr l) * pderiv (Sum.inr l) (monomial m 1) -
        C (ωbar l) * X (Sum.inl l) * pderiv (Sum.inl l) (monomial m 1)
        = C (ωbar l) * (X (Sum.inr l) * pderiv (Sum.inr l) (monomial m 1)) -
          C (ωbar l) * (X (Sum.inl l) * pderiv (Sum.inl l) (monomial m 1)) := by ring
    _ = C (ωbar l) * (C (k₂ l : ℂ) - C (k₁ l : ℂ)) * monomial m 1 := by rw [h2, h1]; ring

/-- Resonance module `J_k = { j ∈ ℤ | j i ω_S - ⟨ω̄, k₂ - k₁⟩ = 0 }` for multi-index `(k₁, k₂)`.
-/
def cmResonanceModule (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ) : Set ℤ :=
  {j : ℤ | (j : ℂ) * I * (ω_S : ℂ) - ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)) = 0}

theorem cmResonanceModule_def (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ) :
    cmResonanceModule ω_S ωbar k₁ k₂ = {j : ℤ | (j : ℂ) * I * (ω_S : ℂ) -
      ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)) = 0} := rfl

@[simp]
theorem mem_cmResonanceModule_iff (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ) (j : ℤ) :
    j ∈ cmResonanceModule ω_S ωbar k₁ k₂ ↔
      (j : ℂ) * I * (ω_S : ℂ) - ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)) = 0 := Iff.rfl

private lemma resonance_re_im_eq {ω_S ω₁ ω₂ ω₃ : ℝ} (k₁ k₂ : Fin 3 → ℕ) (j : ℤ) :
    let expr : ℂ := (j : ℂ) * I * (ω_S : ℂ) -
      ∑ l : Fin 3, ![(ω₁ : ℂ), I * (ω₂ : ℂ), I * (ω₃ : ℂ)] l * ((k₂ l : ℂ) - (k₁ l : ℂ))
    expr.re = -ω₁ * ((k₂ 0 : ℝ) - (k₁ 0 : ℝ)) ∧
      expr.im = (j : ℝ) * ω_S - (((k₂ 1 : ℤ) - (k₁ 1 : ℤ) : ℤ) : ℝ) * ω₂ -
        (((k₂ 2 : ℤ) - (k₁ 2 : ℤ) : ℤ) : ℝ) * ω₃ := by
  intro expr
  have hexpr : expr = ((-ω₁ * ((k₂ 0 : ℝ) - (k₁ 0 : ℝ)) : ℝ) : ℂ) +
      (((j : ℝ) * ω_S - (((k₂ 1 : ℤ) - (k₁ 1 : ℤ) : ℤ) : ℝ) * ω₂ -
        (((k₂ 2 : ℤ) - (k₁ 2 : ℤ) : ℤ) : ℝ) * ω₃ : ℝ) : ℂ) * I := by
    simp [expr, Fin.sum_univ_three]; ring
  rw [hexpr]
  exact ⟨by simp [add_re, ofReal_re, mul_re, I_re, I_im],
    by simp [add_im, ofReal_im, mul_im, I_re, I_im]⟩

/-- Whenever the saddle frequency `ω₁` is nonzero and `k₁ 0 ≠ k₂ 0`, the resonance module is
empty regardless of center-frequency resonances, allowing all terms with `k₁ 0 ≠ k₂ 0` to be
eliminated in constructing the saddle integral. -/
theorem cmResonanceModule_eq_empty_of_ne_zero_mode {ω_S ω₁ ω₂ ω₃ : ℝ} (hω₁ : ω₁ ≠ 0)
    {k₁ k₂ : Fin 3 → ℕ} (hk0 : k₁ 0 ≠ k₂ 0) :
    cmResonanceModule ω_S ![(ω₁ : ℂ), I * (ω₂ : ℂ), I * (ω₃ : ℂ)] k₁ k₂ = ∅ := by
  ext j
  simp only [mem_cmResonanceModule_iff, Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hre := (resonance_re_im_eq (ω_S := ω_S) (ω₁ := ω₁) (ω₂ := ω₂) (ω₃ := ω₃) k₁ k₂ j).1
  rw [hmem, zero_re] at hre
  have hdiff : (k₂ 0 : ℝ) - (k₁ 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp hre.symm with h | h
    · exact absurd (neg_eq_zero.mp h) hω₁
    · exact h
  exact hk0 (by exact_mod_cast (sub_eq_zero.mp hdiff).symm)

/-- For `ω̄ = (ω₁, i ω₂, i ω₃)` with `ω₁ ≠ 0` and `(ω_S, ω₂, ω₃)` linearly independent over `ℤ`,
`j ∈ cmResonanceModule ω_S ωbar k₁ k₂ ↔ j = 0 ∧ k₁ = k₂`. -/
theorem cmResonanceModule_eq_of_nonresonant {ω_S ω₁ ω₂ ω₃ : ℝ} (hω₁ : ω₁ ≠ 0)
    (hnonres : ∀ j a b : ℤ,
      (j : ℝ) * ω_S = (a : ℝ) * ω₂ + (b : ℝ) * ω₃ → j = 0 ∧ a = 0 ∧ b = 0)
    (k₁ k₂ : Fin 3 → ℕ) (j : ℤ) :
    j ∈ cmResonanceModule ω_S ![(ω₁ : ℂ), I * (ω₂ : ℂ), I * (ω₃ : ℂ)] k₁ k₂ ↔
      j = 0 ∧ k₁ = k₂ := by
  constructor
  · intro hmem
    have hri := resonance_re_im_eq (ω_S := ω_S) (ω₁ := ω₁) (ω₂ := ω₂) (ω₃ := ω₃) k₁ k₂ j
    rw [mem_cmResonanceModule_iff] at hmem
    have hre : -ω₁ * ((k₂ 0 : ℝ) - (k₁ 0 : ℝ)) = 0 := by rw [← hri.1, hmem, zero_re]
    have him : (j : ℝ) * ω_S = (((k₂ 1 : ℤ) - (k₁ 1 : ℤ) : ℤ) : ℝ) * ω₂ +
        (((k₂ 2 : ℤ) - (k₁ 2 : ℤ) : ℤ) : ℝ) * ω₃ := by
      have him0 : (j : ℝ) * ω_S - (((k₂ 1 : ℤ) - (k₁ 1 : ℤ) : ℤ) : ℝ) * ω₂ -
          (((k₂ 2 : ℤ) - (k₁ 2 : ℤ) : ℤ) : ℝ) * ω₃ = 0 := by rw [← hri.2, hmem, zero_im]
      linarith
    have hk0 : k₁ 0 = k₂ 0 := by
      rcases mul_eq_zero.mp hre with h | h
      · exact absurd (neg_eq_zero.mp h) hω₁
      · exact_mod_cast (sub_eq_zero.mp h).symm
    obtain ⟨hj, hk1, hk2⟩ := hnonres j ((k₂ 1 : ℤ) - (k₁ 1 : ℤ)) ((k₂ 2 : ℤ) - (k₁ 2 : ℤ)) him
    refine ⟨hj, ?_⟩
    ext l; fin_cases l
    · exact hk0
    · exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hk1).symm
    · exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hk2).symm
  · rintro ⟨rfl, rfl⟩; simp

/-- Fourier coefficient `g_k(j)` of the generating function solving the homological differential
equation, set to `0` on resonant modes `j ∈ cmResonanceModule ω_S ωbar k₁ k₂`. -/
noncomputable def cmHomologicalFourierCoeff (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ)
    (a_k h_k : ℤ → ℂ) (j : ℤ) : ℂ := by
  classical
  exact if j ∈ cmResonanceModule ω_S ωbar k₁ k₂ then 0 else (a_k j - h_k j) /
    ((j : ℂ) * I * (ω_S : ℂ) - ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)))

theorem cmHomologicalFourierCoeff_def (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ)
    (a_k h_k : ℤ → ℂ) (j : ℤ) :
    cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k j =
      @ite ℂ (j ∈ cmResonanceModule ω_S ωbar k₁ k₂) (Classical.propDecidable _) 0
        ((a_k j - h_k j) / ((j : ℂ) * I * (ω_S : ℂ) -
          ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)))) := rfl

@[simp]
theorem cmHomologicalFourierCoeff_of_mem {ω_S : ℝ} {ωbar : Fin 3 → ℂ} {k₁ k₂ : Fin 3 → ℕ}
    {a_k h_k : ℤ → ℂ} {j : ℤ} (hj : j ∈ cmResonanceModule ω_S ωbar k₁ k₂) :
    cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k j = 0 := by
  classical
  rw [cmHomologicalFourierCoeff]
  exact ite_eq_left_iff.2 fun h ↦ absurd hj h

@[simp]
theorem cmHomologicalFourierCoeff_of_notMem {ω_S : ℝ} {ωbar : Fin 3 → ℂ} {k₁ k₂ : Fin 3 → ℕ}
    {a_k h_k : ℤ → ℂ} {j : ℤ} (hj : j ∉ cmResonanceModule ω_S ωbar k₁ k₂) :
    cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k j = (a_k j - h_k j) /
      ((j : ℂ) * I * (ω_S : ℂ) - ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) := by
  classical
  rw [cmHomologicalFourierCoeff]
  exact ite_eq_right_iff.2 fun h ↦ absurd h hj

/-- Complex trigonometric polynomial `τ ↦ ∑ j ∈ S, c j * exp (j i τ)` over active modes
`S : Finset ℤ`. -/
noncomputable def cmTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) (τ : ℝ) : ℂ :=
  ∑ j ∈ S, c j * Complex.exp ((j : ℂ) * I * (τ : ℂ))

theorem cmTrigPoly_def (S : Finset ℤ) (c : ℤ → ℂ) (τ : ℝ) :
    cmTrigPoly S c τ = ∑ j ∈ S, c j * Complex.exp ((j : ℂ) * I * (τ : ℂ)) := rfl

/-- Termwise derivative of a trigonometric polynomial `cmTrigPoly S c`. -/
theorem hasDerivAt_cmTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) (τ : ℝ) :
    HasDerivAt (cmTrigPoly S c)
      (∑ j ∈ S, c j * ((j : ℂ) * I) * Complex.exp ((j : ℂ) * I * (τ : ℂ))) τ := by
  have hterm : ∀ j : ℤ, HasDerivAt
      (fun u : ℝ ↦ c j * Complex.exp ((j : ℂ) * I * (u : ℂ)))
      (c j * ((j : ℂ) * I) * Complex.exp ((j : ℂ) * I * (τ : ℂ))) τ := fun j ↦ by
    have hlin : HasDerivAt (fun z : ℂ ↦ (j : ℂ) * I * z) ((j : ℂ) * I) (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul ((j : ℂ) * I)
    have hreal : HasDerivAt (fun u : ℝ ↦ Complex.exp ((j : ℂ) * I * (u : ℂ)))
        (Complex.exp ((j : ℂ) * I * (τ : ℂ)) * ((j : ℂ) * I)) τ :=
      ((Complex.hasDerivAt_exp _).comp (τ : ℂ) hlin).comp_ofReal
    simpa [mul_assoc, mul_comm, mul_left_comm] using hreal.const_mul (c j)
  rw [show cmTrigPoly S c = fun u : ℝ ↦ ∑ j ∈ S, c j * Complex.exp ((j : ℂ) * I * (u : ℂ))
    from rfl]
  classical
  induction S using Finset.induction with
  | empty => simpa using hasDerivAt_const τ (0 : ℂ)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hterm j).add ih

/-- Homological ODE Fourier solver: when `h_k` matches `a_k` on resonant modes in `S`, the
trigonometric polynomial `g = cmTrigPoly S (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k)`
solves `ω_S g'(τ) - ⟨ω̄, k₂ - k₁⟩ g(τ) = a(τ) - h(τ)` for all `τ : ℝ`. -/
theorem cmHomologicalFourier_hasDerivAt (ω_S : ℝ) (ωbar : Fin 3 → ℂ) (k₁ k₂ : Fin 3 → ℕ)
    (S : Finset ℤ) (a_k h_k : ℤ → ℂ)
    (hmatch : ∀ j ∈ S, j ∈ cmResonanceModule ω_S ωbar k₁ k₂ → h_k j = a_k j) (τ : ℝ) :
    let g := cmTrigPoly S (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k)
    HasDerivAt g (∑ j ∈ S, cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k j *
      ((j : ℂ) * I) * Complex.exp ((j : ℂ) * I * (τ : ℂ))) τ ∧
      (ω_S : ℂ) * deriv g τ -
          (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) * g τ =
        cmTrigPoly S a_k τ - cmTrigPoly S h_k τ := by
  intro g
  have hgd := hasDerivAt_cmTrigPoly S (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k) τ
  refine ⟨hgd, ?_⟩
  rw [hgd.deriv]
  simp only [g, cmTrigPoly_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hres : j ∈ cmResonanceModule ω_S ωbar k₁ k₂
  · rw [cmHomologicalFourierCoeff_of_mem hres, hmatch j hj hres]; ring
  · have hden : (j : ℂ) * I * (ω_S : ℂ) -
        ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ)) ≠ 0 := by
      simpa [mem_cmResonanceModule_iff] using hres
    rw [cmHomologicalFourierCoeff_of_notMem hres]
    set D : ℂ := (j : ℂ) * I * (ω_S : ℂ) - ∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))
    calc
      (ω_S : ℂ) * ((a_k j - h_k j) / D * ((j : ℂ) * I) * Complex.exp ((j : ℂ) * I * (τ : ℂ))) -
        (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) *
          ((a_k j - h_k j) / D * Complex.exp ((j : ℂ) * I * (τ : ℂ)))
          = (D * ((a_k j - h_k j) / D)) * Complex.exp ((j : ℂ) * I * (τ : ℂ)) := by
              simp only [D]; ring
      _ = (a_k j - h_k j) * Complex.exp ((j : ℂ) * I * (τ : ℂ)) := by
          rw [mul_div_cancel₀ _ hden]
      _ = a_k j * Complex.exp ((j : ℂ) * I * (τ : ℂ)) -
            h_k j * Complex.exp ((j : ℂ) * I * (τ : ℂ)) := by ring

/-- When `h_k` vanishes on all nonzero modes `j ≠ 0` in `S`, the trigonometric polynomial
`cmTrigPoly S h_k` is constant in `τ`. -/
theorem cmTrigPoly_eq_const_of_vanish_ne_zero {S : Finset ℤ} {h_k : ℤ → ℂ}
    (hvan : ∀ j ∈ S, j ≠ 0 → h_k j = 0) (τ : ℝ) :
    cmTrigPoly S h_k τ = if 0 ∈ S then h_k 0 else 0 := by
  rw [cmTrigPoly_def]
  by_cases h0 : (0 : ℤ) ∈ S
  · simp only [h0, ↓reduceIte]
    refine (Finset.sum_eq_single 0 (fun j hj hne ↦ by simp [hvan j hj hne])
      (fun h0' ↦ absurd h0 h0')).trans (by simp)
  · simp only [h0, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [hvan j hj (fun h ↦ h0 (h ▸ hj))]

/-- Under the nonresonance hypothesis on `(ω_S, ω₂, ω₃)` and `ω₁ ≠ 0`, setting
`h_k j = if j = 0 ∧ k₁ = k₂ then a_k 0 else 0` solves the homological ODE and eliminates all
time dependence (and all monomials with `k₁ ≠ k₂`). -/
theorem cmHomologicalFourier_nonresonant_time_elim {ω_S ω₁ ω₂ ω₃ : ℝ} (hω₁ : ω₁ ≠ 0)
    (hnonres : ∀ j a b : ℤ,
      (j : ℝ) * ω_S = (a : ℝ) * ω₂ + (b : ℝ) * ω₃ → j = 0 ∧ a = 0 ∧ b = 0)
    (k₁ k₂ : Fin 3 → ℕ) (S : Finset ℤ) (a_k : ℤ → ℂ) (τ : ℝ) :
    let ωbar : Fin 3 → ℂ := ![(ω₁ : ℂ), I * (ω₂ : ℂ), I * (ω₃ : ℂ)]
    let h_k : ℤ → ℂ := fun j ↦ if j = 0 ∧ k₁ = k₂ then a_k 0 else 0
    let g := cmTrigPoly S (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k)
    cmTrigPoly S h_k τ = (if 0 ∈ S ∧ k₁ = k₂ then a_k 0 else 0) ∧
      (ω_S : ℂ) * deriv g τ - (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) * g τ =
        cmTrigPoly S a_k τ - (if 0 ∈ S ∧ k₁ = k₂ then a_k 0 else 0) := by
  intro ωbar h_k g
  have hconst : cmTrigPoly S h_k τ = if 0 ∈ S ∧ k₁ = k₂ then a_k 0 else 0 := by
    rw [cmTrigPoly_eq_const_of_vanish_ne_zero (fun j _ hj ↦ by simp [h_k, hj])]
    by_cases h0 : (0 : ℤ) ∈ S <;> by_cases hk : k₁ = k₂ <;> simp [h_k, h0, hk]
  have hmatch : ∀ j ∈ S, j ∈ cmResonanceModule ω_S ωbar k₁ k₂ → h_k j = a_k j := by
    intro j _ hj
    rw [cmResonanceModule_eq_of_nonresonant hω₁ hnonres] at hj
    simp [h_k, hj.1, hj.2]
  have hode := (cmHomologicalFourier_hasDerivAt ω_S ωbar k₁ k₂ S a_k h_k hmatch τ).2
  rw [hconst] at hode
  exact ⟨hconst, hode⟩

end PoissonAndHomological

/-! ### 4. Saddle integral, Lie series, and center manifold invariance -/

section SaddleIntegralAndCenterManifold

/-- Normal-form condition for the saddle integral: every monomial in `P.support` has equal
exponents in `q₀` (`Sum.inl 0`) and `p₀` (`Sum.inr 0`), so `P` depends on `(q₀, p₀)` only
through the product `q₀ p₀`. -/
def IsSaddleIntegralNormalForm (P : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) : Prop :=
  ∀ m ∈ P.support, m (Sum.inl 0) = m (Sum.inr 0)

theorem isSaddleIntegralNormalForm_def (P : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    IsSaddleIntegralNormalForm P ↔ ∀ m ∈ P.support, m (Sum.inl 0) = m (Sum.inr 0) := Iff.rfl

private lemma cmPoissonBracket_with_saddleAction_eq (P : Poly3) :
    cmPoissonBracket P (X (Sum.inl 0) * X (Sum.inr 0)) =
      pderiv (Sum.inl 0) P * X (Sum.inl 0) - pderiv (Sum.inr 0) P * X (Sum.inr 0) := by
  rw [cmPoissonBracket_def]
  refine (Finset.sum_eq_single 0 (fun l _ hl ↦ ?_)
    (fun h0 ↦ absurd (Finset.mem_univ 0) h0)).trans ?_
  · rw [pderiv_mul, pderiv_mul, pderiv_X_of_ne (by simp),
      pderiv_X_of_ne (fun h ↦ hl (Sum.inr.inj h).symm),
      pderiv_X_of_ne (fun h ↦ hl (Sum.inl.inj h).symm), pderiv_X_of_ne (by simp)]
    simp
  · simp

private lemma X_mul_pderiv_eq_sum_support (i : Fin 3 ⊕ Fin 3) (P : Poly3) :
    pderiv i P * X i = ∑ m ∈ P.support, monomial m (P.coeff m * (m i : ℂ)) := by
  calc
    pderiv i P * X i = X i * pderiv i (∑ m ∈ P.support, monomial m (P.coeff m)) := by
      rw [← P.as_sum, mul_comm]
    _ = ∑ m ∈ P.support, X i * pderiv i (monomial m (P.coeff m)) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m * (m i : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast, C_mul_monomial, mul_comm]

/-- A polynomial in `IsSaddleIntegralNormalForm` Poisson-commutes with the saddle action
`I₁ = q₀ p₀`. -/
theorem cmPoissonBracket_saddleAction_eq_zero {P : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ}
    (hP : IsSaddleIntegralNormalForm P) :
    cmPoissonBracket P (X (Sum.inl 0) * X (Sum.inr 0)) = 0 := by
  rw [cmPoissonBracket_with_saddleAction_eq, X_mul_pderiv_eq_sum_support,
    X_mul_pderiv_eq_sum_support, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun m hm ↦ by rw [hP m hm, sub_self]

/-- Characterization of `IsSaddleIntegralNormalForm` as Poisson-commutation with `I₁ = q₀ p₀`. -/
@[simp]
theorem isSaddleIntegralNormalForm_iff_cmPoissonBracket_eq_zero
    (P : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    IsSaddleIntegralNormalForm P ↔ cmPoissonBracket P (X (Sum.inl 0) * X (Sum.inr 0)) = 0 := by
  refine ⟨cmPoissonBracket_saddleAction_eq_zero, fun h m hm ↦ ?_⟩
  rw [cmPoissonBracket_with_saddleAction_eq, X_mul_pderiv_eq_sum_support,
    X_mul_pderiv_eq_sum_support, ← Finset.sum_sub_distrib] at h
  have hcoeff : (∑ n ∈ P.support, (monomial n (P.coeff n * (n (Sum.inl 0) : ℂ)) -
      monomial n (P.coeff n * (n (Sum.inr 0) : ℂ)))).coeff m = 0 := by rw [h]; simp
  rw [coeff_sum] at hcoeff
  have hterm : P.coeff m * (m (Sum.inl 0) : ℂ) - P.coeff m * (m (Sum.inr 0) : ℂ) = 0 := by
    rw [← hcoeff]
    symm
    refine (Finset.sum_eq_single m (fun n _ hnm ↦ by
      rw [coeff_sub, coeff_monomial, coeff_monomial]; simp [hnm])
      (fun hm' ↦ absurd hm hm')).trans (by simp)
  have hsub : P.coeff m * ((m (Sum.inl 0) : ℂ) - (m (Sum.inr 0) : ℂ)) = 0 := by
    linear_combination hterm
  rcases mul_eq_zero.mp hsub with h0 | hd
  · exact absurd h0 (mem_support_iff.1 hm)
  · exact Nat.cast_injective (sub_eq_zero.mp hd)

/-- `IsSaddleIntegralNormalForm` is closed under `cmPoissonBracket`. -/
theorem isSaddleIntegralNormalForm_cmPoissonBracket {P Q : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ}
    (hP : IsSaddleIntegralNormalForm P) (hQ : IsSaddleIntegralNormalForm Q) :
    IsSaddleIntegralNormalForm (cmPoissonBracket P Q) := by
  rw [isSaddleIntegralNormalForm_iff_cmPoissonBracket_eq_zero]
  set I₁ : Poly3 := X (Sum.inl 0) * X (Sum.inr 0)
  have hjac := cmPoissonBracket_jacobi P Q I₁
  have hPI : cmPoissonBracket P I₁ = 0 := cmPoissonBracket_saddleAction_eq_zero hP
  have hQI : cmPoissonBracket Q I₁ = 0 := cmPoissonBracket_saddleAction_eq_zero hQ
  have hIP : cmPoissonBracket I₁ P = 0 := by rw [cmPoissonBracket_antisymm, hPI, neg_zero]
  have hzP : cmPoissonBracket P 0 = 0 := by simpa [C_0] using cmPoissonBracket_C_right P 0
  have hzQ : cmPoissonBracket Q 0 = 0 := by simpa [C_0] using cmPoissonBracket_C_right Q 0
  rw [hQI, hIP, hzP, hzQ, zero_add, zero_add, cmPoissonBracket_antisymm, neg_eq_zero] at hjac
  exact hjac

/-- Iterated formal Lie derivative `L_G^n(f)` defined recursively by `L_G^0(f) = f` and
`L_G^{n+1}(f) = {L_G^n(f), G}`. -/
noncomputable def cmLieDeriv (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    ℕ → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ
  | 0, f => f
  | n + 1, f => cmPoissonBracket (cmLieDeriv G n f) G

@[simp]
theorem cmLieDeriv_zero (G f : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) : cmLieDeriv G 0 f = f := rfl

@[simp]
theorem cmLieDeriv_succ (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) (n : ℕ)
    (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmLieDeriv G (n + 1) f = cmPoissonBracket (cmLieDeriv G n f) G := rfl

/-- `fun f ↦ cmPoissonBracket f G` is a derivation with respect to `cmPoissonBracket`. -/
theorem lieDeriv_poissonBracket (f g G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmPoissonBracket (cmPoissonBracket f g) G =
      cmPoissonBracket (cmPoissonBracket f G) g + cmPoissonBracket f (cmPoissonBracket g G) := by
  have hjac := cmPoissonBracket_jacobi f g G
  have h1 : cmPoissonBracket g (cmPoissonBracket G f) =
      cmPoissonBracket (cmPoissonBracket f G) g := by
    rw [cmPoissonBracket_antisymm G f]
    have hneg : cmPoissonBracket g (-cmPoissonBracket f G) =
        -cmPoissonBracket g (cmPoissonBracket f G) := by
      simpa only [neg_one_smul] using cmPoissonBracket_smul_right (-1) g (cmPoissonBracket f G)
    rw [hneg, cmPoissonBracket_antisymm g (cmPoissonBracket f G), neg_neg]
  rw [h1, cmPoissonBracket_antisymm G (cmPoissonBracket f g)] at hjac
  linear_combination -hjac

/-- First-order Lie derivative `cmLieDeriv G 1` satisfies the Leibniz rule for polynomial
multiplication. -/
theorem cmLieDeriv_one_mul (f g G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    cmLieDeriv G 1 (f * g) = cmLieDeriv G 1 f * g + f * cmLieDeriv G 1 g :=
  cmPoissonBracket_leibniz_left f g G

/-- Projection from 3-mode configuration/momentum space `EuclideanSpace ℝ (Fin 3)` onto the
2-mode center subspace `EuclideanSpace ℝ (Fin 2)` by dropping coordinate `0`. -/
noncomputable def cmCenterProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun q j ↦ q j.succ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous }
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp L

@[simp]
theorem cmCenterProj_apply (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) :
    cmCenterProj q j = q j.succ := rfl

/-- Inclusion from the 2-mode center space `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)` with saddle coordinate `0` equal to zero. -/
noncomputable def cmCenterEmbed : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q' ↦ Fin.cons 0 q'.ofLp
      map_add' := fun x y ↦ by ext i; cases i using Fin.cases <;> simp
      map_smul' := fun c x ↦ by ext i; cases i using Fin.cases <;> simp
      cont := continuous_pi fun i ↦ by
        cases i using Fin.cases
        · exact continuous_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous }
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp L

@[simp]
theorem cmCenterEmbed_apply_zero (q' : EuclideanSpace ℝ (Fin 2)) :
    cmCenterEmbed q' 0 = 0 := by simp [cmCenterEmbed]

@[simp]
theorem cmCenterEmbed_apply_succ (q' : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    cmCenterEmbed q' j.succ = q' j := by simp [cmCenterEmbed]

@[simp]
theorem cmCenterProj_comp_cmCenterEmbed (q' : EuclideanSpace ℝ (Fin 2)) :
    cmCenterProj (cmCenterEmbed q') = q' := by ext j; simp

private lemma inner_cmCenterEmbed_eq (u : EuclideanSpace ℝ (Fin 3))
    (v' : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, cmCenterEmbed v'⟫_ℝ = ⟪cmCenterProj u, v'⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

private lemma cmCenterProj_single_zero (c : ℝ) :
    cmCenterProj (EuclideanSpace.single (0 : Fin 3) c) = 0 := by
  ext j; simp [Fin.succ_ne_zero]

private lemma inner_single_zero (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ = u 0 := by
  simpa using EuclideanSpace.inner_single_right (0 : Fin 3) (1 : ℝ) u

private lemma hasFDerivAt_saddleNormalForm {F : ℝ → Phase2 → ℝ} {qp : Phase3}
    (hF : DifferentiableAt ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2)
      (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2))) :
    let H_N : Phase3 → ℝ := fun z ↦ F (z.1 0 * z.2 0) (cmCenterProj z.1, cmCenterProj z.2)
    let q0L : Phase3 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)
    let p0L : Phase3 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)
    HasFDerivAt H_N
      ((fderiv ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2)
          (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2))).comp
        ((qp.1 0 • p0L + qp.2 0 • q0L).prod
          ((cmCenterProj.comp (ContinuousLinearMap.fst ℝ _ _)).prod
            (cmCenterProj.comp (ContinuousLinearMap.snd ℝ _ _))))) qp := by
  intro H_N q0L p0L
  have hprod : HasFDerivAt (fun z : Phase3 ↦ z.1 0 * z.2 0) (qp.1 0 • p0L + qp.2 0 • q0L) qp :=
    q0L.hasFDerivAt.mul p0L.hasFDerivAt
  have h1 := cmCenterProj.hasFDerivAt.comp qp hasFDerivAt_fst
  have h2 := cmCenterProj.hasFDerivAt.comp qp hasFDerivAt_snd
  exact hF.hasFDerivAt.comp qp (hprod.prodMk (h1.prodMk h2))

/-- Explicit saddle-mode components of the Hamiltonian vector field for a normal-form
Hamiltonian `H_N(q, p) = F(q₀ p₀, q', p')`: `q₀' = a(q, p) q₀` and `p₀' = -a(q, p) p₀`. -/
theorem hamiltonianVectorField_saddleNormalForm_zero_mode
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F z.1 z.2.1 z.2.2)
      (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2))) :
    let H_N : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun z ↦ F (z.1 0 * z.2 0) (cmCenterProj z.1) (cmCenterProj z.2)
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      H_N qp
    let a : ℝ := fderiv ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F z.1 z.2.1 z.2.2)
      (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2)) (1, (0, 0))
    X.1 0 = a * qp.1 0 ∧ X.2 0 = -a * qp.2 0 := by
  intro H_N X a
  have hHN := hasFDerivAt_saddleNormalForm (F := fun s w ↦ F s w.1 w.2) hF
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hsym := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))) H_N qp (0, e₀)
  have hX1 : X.1 0 = fderiv ℝ H_N qp (0, e₀) := by
    rw [TauCeti.stdSymplecticForm_apply, inner_zero_right, sub_zero, inner_single_zero] at hsym
    simpa [X] using hsym
  have hsym2 := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))) H_N qp (e₀, 0)
  have hX2 : X.2 0 = -fderiv ℝ H_N qp (e₀, 0) := by
    rw [TauCeti.stdSymplecticForm_apply, inner_zero_right, zero_sub, inner_single_zero] at hsym2
    exact neg_eq_iff_eq_neg.mp hsym2
  let q0L : Phase3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)
  let p0L : Phase3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)
  let L : Phase3 →L[ℝ] ℝ × Phase2 := (qp.1 0 • p0L + qp.2 0 • q0L).prod
    ((cmCenterProj.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (cmCenterProj.comp (ContinuousLinearMap.snd ℝ _ _)))
  have harg1 : L (0, e₀) = qp.1 0 • ((1 : ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), 0)) := by
    ext <;> simp [L, q0L, p0L, e₀, cmCenterProj_single_zero]
  have harg2 : L (e₀, 0) = qp.2 0 • ((1 : ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), 0)) := by
    ext <;> simp [L, q0L, p0L, e₀, cmCenterProj_single_zero]
  rw [hX1, hX2, hHN.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    harg1, harg2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨mul_comm _ _, by ring⟩

/-- On `{q₀ = 0, p₀ = 0}`, the `(q', p')` projection of the Hamiltonian vector field of
`H_N(q, p) = F(q₀ p₀, q', p')` equals the 4-dimensional Hamiltonian vector field of `F 0` under
`TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))`. -/
theorem hamiltonianVectorField_saddleNormalForm_center_proj
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq0 : qp.1 0 = 0) (hp0 : qp.2 0 = 0)
    (hF : DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F z.1 z.2.1 z.2.2)
      (0, (cmCenterProj qp.1, cmCenterProj qp.2))) :
    let H_N : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun z ↦ F (z.1 0 * z.2 0) (cmCenterProj z.1) (cmCenterProj z.2)
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      H_N qp
    (cmCenterProj X.1, cmCenterProj X.2) =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (fun w ↦ F 0 w.1 w.2) (cmCenterProj qp.1, cmCenterProj qp.2) := by
  intro H_N X
  have hF' : DifferentiableAt ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2)
      (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2)) := by simpa [hq0, hp0] using hF
  have hHN := hasFDerivAt_saddleNormalForm (F := fun s w ↦ F s w.1 w.2) hF'
  have hin : HasFDerivAt (fun w : Phase2 ↦ ((0 : ℝ), w))
      (ContinuousLinearMap.inr ℝ ℝ Phase2) (cmCenterProj qp.1, cmCenterProj qp.2) :=
    ((hasFDerivAt_const (0 : ℝ) (cmCenterProj qp.1, cmCenterProj qp.2)).prodMk
      (hasFDerivAt_id (cmCenterProj qp.1, cmCenterProj qp.2))).congr_fderiv
      (by ext <;> simp)
  have hred := hF.hasFDerivAt.comp (cmCenterProj qp.1, cmCenterProj qp.2) hin
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v'
  have hsym := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))) H_N qp
    (cmCenterEmbed v'.1, cmCenterEmbed v'.2)
  rw [TauCeti.stdSymplecticForm_apply, inner_cmCenterEmbed_eq, inner_cmCenterEmbed_eq] at hsym
  rw [TauCeti.stdSymplecticForm_apply, hsym, hHN.fderiv]
  change (fderiv ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2)
      (qp.1 0 * qp.2 0, (cmCenterProj qp.1, cmCenterProj qp.2)))
      (qp.1 0 * (cmCenterEmbed v'.2) 0 + qp.2 0 * (cmCenterEmbed v'.1) 0,
        (cmCenterProj (cmCenterEmbed v'.1), cmCenterProj (cmCenterEmbed v'.2))) =
    fderiv ℝ ((fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2) ∘ fun w : Phase2 ↦ ((0 : ℝ), w))
      (cmCenterProj qp.1, cmCenterProj qp.2) v'
  rw [hred.fderiv, hq0, hp0]
  simp only [zero_mul, zero_add, cmCenterProj_comp_cmCenterEmbed,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- Conservation of the saddle integral `I₁ = q₀ p₀` along any integral curve of `H_N`. -/
theorem saddleAction_eq_of_hasDerivAt
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : Differentiable ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F z.1 z.2.1 z.2.2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
        (fun z ↦ F (z.1 0 * z.2 0) (cmCenterProj z.1) (cmCenterProj z.2)) (γ t)) t)
    (t₀ t : ℝ) :
    (γ t).1 0 * (γ t).2 0 = (γ t₀).1 0 * (γ t₀).2 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ (γ u).1 0 * (γ u).2 0) 0 s := fun s ↦ by
    have hX := hamiltonianVectorField_saddleNormalForm_zero_mode (qp := γ s) (hF _)
    have h1 : HasDerivAt (fun u ↦ (γ u).1 0) ((γ s).1 0 * fderiv ℝ
        (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2)
        ((γ s).1 0 * (γ s).2 0, (cmCenterProj (γ s).1, cmCenterProj (γ s).2)) (1, (0, 0))) s := by
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      simpa [Function.comp_def, hX.1, mul_comm] using hcoord
    have h2 : HasDerivAt (fun u ↦ (γ u).2 0) (-(γ s).2 0 * fderiv ℝ
        (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2)
        ((γ s).1 0 * (γ s).2 0, (cmCenterProj (γ s).1, cmCenterProj (γ s).2)) (1, (0, 0))) s := by
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      simpa [Function.comp_def, hX.2, neg_mul, mul_comm] using hcoord
    convert h1.mul h2 using 1; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

private lemma sq_sum_eq_zero_forward {q p a : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hq0 : q A = 0) (hp0 : p A = 0)
    (hq : ∀ t, HasDerivAt q (a t * q t) t) (hp : ∀ t, HasDerivAt p (-a t * p t) t)
    (ha : Continuous a) : q B = 0 ∧ p B = 0 := by
  let u : ℝ → ℝ := fun t ↦ q t ^ 2 + p t ^ 2
  have hu_nonneg : ∀ t, 0 ≤ u t := fun t ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu_deriv : ∀ t, HasDerivAt u (2 * a t * (q t ^ 2 - p t ^ 2)) t := fun t ↦ by
    convert ((hq t).pow 2).add ((hp t).pow 2) using 1; ring
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := A) (b := B)).image_of_continuousOn
    ha.continuousOn.abs |>.bddAbove
  let M : ℝ := max M₀ 0
  let w : ℝ → ℝ := fun t ↦ Real.exp (-2 * M * (t - A)) * u t
  have hw_hasDeriv : ∀ t, HasDerivAt w
      (Real.exp (-2 * M * (t - A)) * (2 * a t * (q t ^ 2 - p t ^ 2) - 2 * M * u t)) t := by
    intro t
    have he : HasDerivAt (fun s ↦ Real.exp (-2 * M * (s - A)))
        (-2 * M * Real.exp (-2 * M * (t - A))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const A).const_mul (-2 * M)).exp
    convert he.mul (hu_deriv t) using 1; ring
  have hw_mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc A B)
    (continuous_iff_continuousAt.2 fun t ↦ (hw_hasDeriv t).continuousAt).continuousOn
    (fun t _ ↦ (hw_hasDeriv t).hasDerivWithinAt) fun t ht ↦ by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have h1 : a t * (q t ^ 2 - p t ^ 2) ≤ |a t| * u t := by
        calc
          a t * (q t ^ 2 - p t ^ 2) ≤ |a t * (q t ^ 2 - p t ^ 2)| := le_abs_self _
          _ = |a t| * |q t ^ 2 - p t ^ 2| := abs_mul _ _
          _ ≤ |a t| * u t := mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans_eq (by
                simp [u, abs_of_nonneg (sq_nonneg (q t)), abs_of_nonneg (sq_nonneg (p t))]))
              (abs_nonneg _)
      have h2 : |a t| * u t ≤ M * u t := mul_le_mul_of_nonneg_right
        ((hM₀ (Set.mem_image_of_mem _ (interior_subset ht))).trans (le_max_left _ _)) (hu_nonneg t)
      linarith
  have hwB_le : Real.exp (-2 * M * (B - A)) * u B ≤ 0 :=
    (hw_mono (Set.left_mem_Icc.2 hAB) (Set.right_mem_Icc.2 hAB) hAB).trans_eq
      (by simp [w, u, hq0, hp0])
  have huB : u B = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hwB_le (Real.exp_pos _)) (hu_nonneg B)
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (q B), sq_nonneg (p B), huB])
      (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (q B), sq_nonneg (p B), huB])
      (sq_nonneg _))⟩

private lemma saddle_sq_sum_eq_zero_of_deriv_bound {q p a : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hq0 : q t₀ = 0) (hp0 : p t₀ = 0)
    (hq : ∀ t, HasDerivAt q (a t * q t) t) (hp : ∀ t, HasDerivAt p (-a t * p t) t)
    (ha : Continuous a) : q t₁ = 0 ∧ p t₁ = 0 := by
  rcases le_total t₀ t₁ with h01 | h10
  · exact sq_sum_eq_zero_forward h01 hq0 hp0 hq hp ha
  · have hq_rev : ∀ t, HasDerivAt (fun s ↦ q (-s)) ((-a (-t)) * q (-t)) t := fun t ↦ by
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
        (hq (-t)).comp t (hasDerivAt_neg t)
    have hp_rev : ∀ t, HasDerivAt (fun s ↦ p (-s)) (-(-a (-t)) * p (-t)) t := fun t ↦ by
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
        (hp (-t)).comp t (hasDerivAt_neg t)
    simpa using sq_sum_eq_zero_forward (neg_le_neg h10) (by simpa using hq0) (by simpa using hp0)
      hq_rev hp_rev (ha.neg.comp continuous_neg)

/-- **Center manifold invariance and energy conservation**: for any `C¹` real Hamiltonian
`H_N(q, p) = F(q₀ p₀, q', p')` on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`,
(1) `stdSymplecticForm.hamiltonianVectorField H_N` has vanishing `(q₀, p₀)`-components on
`{q₀ = p₀ = 0}`, (2) `{q₀ = p₀ = 0}` is invariant along every integral curve `γ` of `H_N`, and
(3) energy `H_N` is conserved along every integral curve `γ`. -/
theorem centerManifold_invariant
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ 1
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F z.1 z.2.1 z.2.2)) :
    let H_N : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun z ↦ F (z.1 0 * z.2 0) (cmCenterProj z.1) (cmCenterProj z.2)
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField H_N
    (∀ qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        qp.1 0 = 0 → qp.2 0 = 0 → (X qp).1 0 = 0 ∧ (X qp).2 0 = 0) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        (∀ t, HasDerivAt γ (X (γ t)) t) →
        ∀ t₀ t : ℝ,
          ((γ t₀).1 0 = 0 ∧ (γ t₀).2 0 = 0 → (γ t).1 0 = 0 ∧ (γ t).2 0 = 0) ∧
          H_N (γ t) = H_N (γ t₀)) := by
  intro H_N X
  have hFd : Differentiable ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2) :=
    hF.differentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · intro qp hq0 hp0
    have hz := hamiltonianVectorField_saddleNormalForm_zero_mode (qp := qp) (hFd _)
    simp only [hq0, hp0, mul_zero] at hz
    exact hz
  · intro γ hγ t₀ t
    have hHN_diff : ∀ s : ℝ, DifferentiableAt ℝ H_N (γ s) := fun s ↦
      (hasFDerivAt_saddleNormalForm (F := fun r w ↦ F r w.1 w.2) (hFd _)).differentiableAt
    have henergy : H_N (γ t) = H_N (γ t₀) :=
      TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))) isPreconnected_univ
        (fun s _ ↦ (hγ s).hasDerivWithinAt) (fun s _ ↦ hHN_diff s)
        (Set.mem_univ t₀) (Set.mem_univ t)
    refine ⟨?_, henergy⟩
    rintro ⟨hq0, hp0⟩
    let a : ℝ → ℝ := fun s ↦ fderiv ℝ (fun z : ℝ × Phase2 ↦ F z.1 z.2.1 z.2.2)
      ((γ s).1 0 * (γ s).2 0, (cmCenterProj (γ s).1, cmCenterProj (γ s).2)) (1, (0, 0))
    have ha_cont : Continuous a := by
      have hγ_cont := continuous_iff_continuousAt.2 fun s ↦ (hγ s).differentiableAt.continuousAt
      have hq := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ _)).continuous.comp hγ_cont
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ _ _)).continuous.comp hγ_cont
      exact ((hF.continuous_fderiv one_ne_zero).comp ((hq.mul hp).prodMk
        ((cmCenterProj.continuous.comp (continuous_fst.comp hγ_cont)).prodMk
          (cmCenterProj.continuous.comp (continuous_snd.comp hγ_cont))))).clm_apply
        continuous_const
    have hq_deriv : ∀ s, HasDerivAt (fun u ↦ (γ u).1 0) (a s * (γ s).1 0) s := fun s ↦ by
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have hz := (hamiltonianVectorField_saddleNormalForm_zero_mode (qp := γ s) (hFd _)).1
      simpa [Function.comp_def, H_N, X, a, hz] using hcoord
    have hp_deriv : ∀ s, HasDerivAt (fun u ↦ (γ u).2 0) (-a s * (γ s).2 0) s := fun s ↦ by
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have hz := (hamiltonianVectorField_saddleNormalForm_zero_mode (qp := γ s) (hFd _)).2
      simpa [Function.comp_def, H_N, X, a, hz] using hcoord
    exact saddle_sq_sum_eq_zero_of_deriv_bound hq0 hp0 hq_deriv hp_deriv ha_cont

end SaddleIntegralAndCenterManifold

/-! ### 5. Source-Errata Counterexamples for the Homological Solver -/

section HomologicalErrataCounterexamples

/-- Counterexample to restricting the Fourier index sum in `\label{eqn:SolveDE}` (line 326) to
`j ≥ 0`: for `ω_S = 2`, `k₁ = k₂ = 0`, `h_k = 0`, and `a(τ) = exp (-2 i τ)` (supported on
`S = {-2}`), summing only over `j ≥ 0` produces `g = 0` which fails to satisfy
`ω_S g'(τ) - ⟨ω̄, k₂ - k₁⟩ g(τ) = a(τ) - h(τ)` at `τ = 0`, whereas summing over `j : ℤ` yields
`g(τ) = (i / 4) exp (-2 i τ)` solving the ODE for all `τ`. -/
theorem cmHomologicalFourier_nonneg_mode_counterexample :
    let ω_S : ℝ := 2
    let ωbar : Fin 3 → ℂ := ![(1 : ℂ), I, I]
    let k₁ : Fin 3 → ℕ := 0
    let k₂ : Fin 3 → ℕ := 0
    let S : Finset ℤ := {-2}
    let a_k : ℤ → ℂ := fun j ↦ if j = -2 then 1 else 0
    let h_k : ℤ → ℂ := fun _ ↦ 0
    let g_nonneg :=
      cmTrigPoly (S.filter fun j ↦ 0 ≤ j) (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k)
    let g_full := cmTrigPoly S (cmHomologicalFourierCoeff ω_S ωbar k₁ k₂ a_k h_k)
    ((ω_S : ℂ) * deriv g_nonneg 0 -
        (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) * g_nonneg 0 ≠
      cmTrigPoly S a_k 0 - cmTrigPoly S h_k 0) ∧
    (∀ τ : ℝ, (ω_S : ℂ) * deriv g_full τ -
        (∑ l : Fin 3, ωbar l * ((k₂ l : ℂ) - (k₁ l : ℂ))) * g_full τ =
      cmTrigPoly S a_k τ - cmTrigPoly S h_k τ) := by
  intro ω_S ωbar k₁ k₂ S a_k h_k g_nonneg g_full
  have hfilt : S.filter (fun j : ℤ ↦ 0 ≤ j) = ∅ := by decide
  have hg0 : g_nonneg = 0 := by
    ext τ
    simp [g_nonneg, hfilt, cmTrigPoly_def]
  have ha0 : cmTrigPoly S a_k 0 = 1 := by simp [S, a_k, cmTrigPoly_def]
  have hh0 : cmTrigPoly S h_k 0 = 0 := by simp [S, h_k, cmTrigPoly_def]
  refine ⟨?_, fun τ ↦ ?_⟩
  · simp [hg0, ha0, hh0]
  · have hmatch : ∀ j ∈ S, j ∈ cmResonanceModule ω_S ωbar k₁ k₂ → h_k j = a_k j := by
      intro j hj hres
      have hj2 : j = -2 := Finset.mem_singleton.mp hj
      subst hj2
      simp [cmResonanceModule, ω_S, ωbar, k₁, k₂] at hres
    exact (cmHomologicalFourier_hasDerivAt ω_S ωbar k₁ k₂ S a_k h_k hmatch τ).2

/-- Counterexample to line 328 stating that `J_k` contains only `0` for every `k`: for `ω_S = 2`,
`ωbar = (1, i, i)`, `k₁ = (1, 0, 0)`, and `k₂ = (0, 0, 0)`, `0 ∉ J_k` and `J_k = ∅`. -/
theorem cmResonanceModule_nonzero_mode_counterexample :
    let ω_S : ℝ := 2
    let ωbar : Fin 3 → ℂ := ![(1 : ℂ), I, I]
    let k₁ : Fin 3 → ℕ := ![1, 0, 0]
    let k₂ : Fin 3 → ℕ := 0
    (0 : ℤ) ∉ cmResonanceModule ω_S ωbar k₁ k₂ ∧
      cmResonanceModule ω_S ωbar k₁ k₂ = ∅ := by
  intro ω_S ωbar k₁ k₂
  have hempty : cmResonanceModule ω_S ωbar k₁ k₂ = ∅ := by
    simpa [ω_S, ωbar] using
      cmResonanceModule_eq_empty_of_ne_zero_mode (ω_S := 2) (ω₁ := 1) (ω₂ := 1) (ω₃ := 1)
        one_ne_zero (by decide : k₁ 0 ≠ k₂ 0)
  exact ⟨by simp [hempty], hempty⟩

end HomologicalErrataCounterexamples

end

end Papers.arxiv_2402_18081
