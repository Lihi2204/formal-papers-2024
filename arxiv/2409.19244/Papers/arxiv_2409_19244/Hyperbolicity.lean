module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Papers.arxiv_2409_19244.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Hyperbolic and Non-Hyperbolic Fixed Points for Delay Maps

This module defines hyperbolic and non-hyperbolic fixed points of differentiable discrete-time maps
on finite-dimensional real coordinate spaces $\mathbb{R}^\iota$ via the complex spectrum of the
complexified Jacobian matrix, establishes their characteristic-polynomial characterizations, and
proves characteristic-root hyperbolicity and non-hyperbolicity criteria for `Dynamics.delayStep`
supporting Section 4 (Theorems 5 and 6) of `arXiv:2409.19244v1`.

## Main declarations

- `Papers.arxiv_2409_19244.IsHyperbolicFixedPt`,
  `Papers.arxiv_2409_19244.IsNonHyperbolicFixedPt`: hyperbolic and non-hyperbolic fixed-point
  predicates on `(ι → ℝ) → (ι → ℝ)`.
- `Papers.arxiv_2409_19244.IsNonHyperbolicFixedPt.not_isHyperbolicFixedPt`,
  `Papers.arxiv_2409_19244.IsHyperbolicFixedPt.not_isNonHyperbolicFixedPt`,
  `Papers.arxiv_2409_19244.isHyperbolicFixedPt_or_isNonHyperbolicFixedPt`: mutual exclusion and
  dichotomy at differentiable fixed points.
- `Papers.arxiv_2409_19244.isHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt`,
  `Papers.arxiv_2409_19244.isNonHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt`:
  characteristic-polynomial characterizations given an explicit Fréchet derivative.
- `Papers.arxiv_2409_19244.isHyperbolicFixedPt_delayStep_of_charpoly_roots_ne_one`,
  `Papers.arxiv_2409_19244.isHyperbolicFixedPt_delayStep_of_charpoly_roots_lt_one`,
  `Papers.arxiv_2409_19244.isNonHyperbolicFixedPt_delayStep_of_charpoly_root_norm_eq_one`:
  characteristic-root criteria for `Dynamics.delayStep F` at diagonal equilibria.

## Source correspondence

Supports Section 4 (`\label{eq1cstA1sta}`, lines 521–544) of
`Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2409_19244

open scoped Matrix

private lemma mem_spectrum_map_ofRealHom_iff_aeval_charpoly {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ Polynomial.aeval μ M.charpoly = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot.def]
  have halg : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
  rw [halg, Polynomial.eval_map_algebraMap]

/-! ### 1. Hyperbolic and non-hyperbolic fixed points on `(ι → ℝ) → (ι → ℝ)` -/

section HyperbolicFixedPt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A point `xstar : ι → ℝ` is a **hyperbolic fixed point** of `f : (ι → ℝ) → (ι → ℝ)` if
`f xstar = xstar`, `f` is Fréchet differentiable at `xstar`, and every complex eigenvalue of the
complexified Jacobian matrix `(LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map
Complex.ofRealHom` has modulus different from `1`. -/
def IsHyperbolicFixedPt (f : (ι → ℝ) → (ι → ℝ)) (xstar : ι → ℝ) : Prop :=
  Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
    ∀ μ ∈ spectrum ℂ
      ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom), ‖μ‖ ≠ 1

/-- Definitional unfolding of `IsHyperbolicFixedPt`. -/
theorem isHyperbolicFixedPt_def (f : (ι → ℝ) → (ι → ℝ)) (xstar : ι → ℝ) :
    IsHyperbolicFixedPt f xstar =
      (Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
        ∀ μ ∈ spectrum ℂ
          ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom),
          ‖μ‖ ≠ 1) := rfl

@[simp, grind =] theorem isHyperbolicFixedPt_iff {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} :
    IsHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
        ∀ μ ∈ spectrum ℂ
          ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom),
          ‖μ‖ ≠ 1 := Iff.rfl

/-- Extract the fixed-point property from `IsHyperbolicFixedPt`. -/
theorem IsHyperbolicFixedPt.isFixedPt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsHyperbolicFixedPt f xstar) : Function.IsFixedPt f xstar := by
  rw [isHyperbolicFixedPt_iff] at h; exact h.1

/-- Extract Fréchet differentiability at `xstar` from `IsHyperbolicFixedPt`. -/
theorem IsHyperbolicFixedPt.differentiableAt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsHyperbolicFixedPt f xstar) : DifferentiableAt ℝ f xstar := by
  rw [isHyperbolicFixedPt_iff] at h; exact h.2.1

/-- Every complex eigenvalue of the Jacobian at a hyperbolic fixed point has norm `≠ 1`. -/
theorem IsHyperbolicFixedPt.norm_ne_one {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsHyperbolicFixedPt f xstar) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom)) :
    ‖μ‖ ≠ 1 := by
  rw [isHyperbolicFixedPt_iff] at h; exact h.2.2 μ hμ

/-- A point `xstar : ι → ℝ` is a **non-hyperbolic fixed point** of `f : (ι → ℝ) → (ι → ℝ)` if
`f xstar = xstar`, `f` is Fréchet differentiable at `xstar`, and the complexified Jacobian matrix
at `xstar` admits at least one complex eigenvalue of modulus `1`. -/
def IsNonHyperbolicFixedPt (f : (ι → ℝ) → (ι → ℝ)) (xstar : ι → ℝ) : Prop :=
  Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
    ∃ μ ∈ spectrum ℂ
      ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom), ‖μ‖ = 1

/-- Definitional unfolding of `IsNonHyperbolicFixedPt`. -/
theorem isNonHyperbolicFixedPt_def (f : (ι → ℝ) → (ι → ℝ)) (xstar : ι → ℝ) :
    IsNonHyperbolicFixedPt f xstar =
      (Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
        ∃ μ ∈ spectrum ℂ
          ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom),
          ‖μ‖ = 1) := rfl

@[simp, grind =] theorem isNonHyperbolicFixedPt_iff {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} :
    IsNonHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧ DifferentiableAt ℝ f xstar ∧
        ∃ μ ∈ spectrum ℂ
          ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom),
          ‖μ‖ = 1 := Iff.rfl

/-- Extract the fixed-point property from `IsNonHyperbolicFixedPt`. -/
theorem IsNonHyperbolicFixedPt.isFixedPt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsNonHyperbolicFixedPt f xstar) : Function.IsFixedPt f xstar := by
  rw [isNonHyperbolicFixedPt_iff] at h; exact h.1

/-- Extract Fréchet differentiability at `xstar` from `IsNonHyperbolicFixedPt`. -/
theorem IsNonHyperbolicFixedPt.differentiableAt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsNonHyperbolicFixedPt f xstar) : DifferentiableAt ℝ f xstar := by
  rw [isNonHyperbolicFixedPt_iff] at h; exact h.2.1

/-- Extract a unit-circle complex eigenvalue of the Jacobian from `IsNonHyperbolicFixedPt`. -/
theorem IsNonHyperbolicFixedPt.exists_mem_spectrum_norm_eq_one
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} (h : IsNonHyperbolicFixedPt f xstar) :
    ∃ μ ∈ spectrum ℂ
      ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom), ‖μ‖ = 1 := by
  rw [isNonHyperbolicFixedPt_iff] at h; exact h.2.2

/-- A non-hyperbolic fixed point is not a hyperbolic fixed point. -/
theorem IsNonHyperbolicFixedPt.not_isHyperbolicFixedPt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsNonHyperbolicFixedPt f xstar) : ¬ IsHyperbolicFixedPt f xstar := fun hhyp ↦
  let ⟨_, hμ, hnorm⟩ := h.exists_mem_spectrum_norm_eq_one
  hhyp.norm_ne_one hμ hnorm

/-- A hyperbolic fixed point is not a non-hyperbolic fixed point. -/
theorem IsHyperbolicFixedPt.not_isNonHyperbolicFixedPt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (h : IsHyperbolicFixedPt f xstar) : ¬ IsNonHyperbolicFixedPt f xstar :=
  fun hnon ↦ hnon.not_isHyperbolicFixedPt h

/-- Every fixed point at which `f` is Fréchet differentiable is either hyperbolic or
non-hyperbolic. -/
theorem isHyperbolicFixedPt_or_isNonHyperbolicFixedPt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    (hfix : Function.IsFixedPt f xstar) (hdiff : DifferentiableAt ℝ f xstar) :
    IsHyperbolicFixedPt f xstar ∨ IsNonHyperbolicFixedPt f xstar := by
  by_cases hall : ∀ μ ∈ spectrum ℂ
      ((LinearMap.toMatrix' (fderiv ℝ f xstar).toLinearMap).map Complex.ofRealHom), ‖μ‖ ≠ 1
  · exact Or.inl ⟨hfix, hdiff, hall⟩
  · push Not at hall; exact Or.inr ⟨hfix, hdiff, hall⟩

/-- Characterization of `IsHyperbolicFixedPt` given an explicit Fréchet derivative
`hf : HasFDerivAt f L xstar`. -/
theorem isHyperbolicFixedPt_iff_of_hasFDerivAt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hf : HasFDerivAt f L xstar) :
    IsHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧
        ∀ μ ∈ spectrum ℂ ((LinearMap.toMatrix' L.toLinearMap).map Complex.ofRealHom), ‖μ‖ ≠ 1 := by
  rw [isHyperbolicFixedPt_iff, hf.fderiv]
  exact ⟨fun ⟨hfix, _, hall⟩ ↦ ⟨hfix, hall⟩, fun ⟨hfix, hall⟩ ↦ ⟨hfix, hf.differentiableAt, hall⟩⟩

/-- Characteristic-polynomial characterization of `IsHyperbolicFixedPt` given
`hf : HasFDerivAt f L xstar`. -/
theorem isHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt {f : (ι → ℝ) → (ι → ℝ)}
    {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hf : HasFDerivAt f L xstar) :
    IsHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧
        ∀ μ : ℂ, Polynomial.aeval μ (LinearMap.toMatrix' L.toLinearMap).charpoly = 0 →
          ‖μ‖ ≠ 1 := by
  rw [isHyperbolicFixedPt_iff_of_hasFDerivAt hf]
  simp_rw [mem_spectrum_map_ofRealHom_iff_aeval_charpoly]

/-- Characterization of `IsNonHyperbolicFixedPt` given an explicit Fréchet derivative
`hf : HasFDerivAt f L xstar`. -/
theorem isNonHyperbolicFixedPt_iff_of_hasFDerivAt {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hf : HasFDerivAt f L xstar) :
    IsNonHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧
        ∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' L.toLinearMap).map Complex.ofRealHom), ‖μ‖ = 1 := by
  rw [isNonHyperbolicFixedPt_iff, hf.fderiv]
  exact ⟨fun ⟨hfix, _, hex⟩ ↦ ⟨hfix, hex⟩, fun ⟨hfix, hex⟩ ↦ ⟨hfix, hf.differentiableAt, hex⟩⟩

/-- Characteristic-polynomial characterization of `IsNonHyperbolicFixedPt` given
`hf : HasFDerivAt f L xstar`. -/
theorem isNonHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt {f : (ι → ℝ) → (ι → ℝ)}
    {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hf : HasFDerivAt f L xstar) :
    IsNonHyperbolicFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧
        ∃ μ : ℂ, ‖μ‖ = 1 ∧
          Polynomial.aeval μ (LinearMap.toMatrix' L.toLinearMap).charpoly = 0 := by
  rw [isNonHyperbolicFixedPt_iff_of_hasFDerivAt hf]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, hnorm⟩
    exact ⟨μ, hnorm, mem_spectrum_map_ofRealHom_iff_aeval_charpoly.mp hμ⟩
  · rintro ⟨μ, hnorm, hroot⟩
    exact ⟨μ, mem_spectrum_map_ofRealHom_iff_aeval_charpoly.mpr hroot, hnorm⟩

end HyperbolicFixedPt

/-! ### 2. Characteristic-root hyperbolicity criteria for `Dynamics.delayStep` -/

section DelayHyperbolicityCriteria

variable {m : ℕ} {F : (Fin (m + 1) → ℝ) → ℝ} {xstar : ℝ} {L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ}

/-- If `xstar` is a diagonal equilibrium of `F` (`F (fun _ ↦ xstar) = xstar`), `F` has Fréchet
derivative `L` at `fun _ ↦ xstar`, and no complex root of the delay characteristic polynomial
`X ^ (m + 1) - ∑ j, C (L (Pi.single j 1)) * X ^ (j : ℕ)` lies on the unit circle, then
`fun _ ↦ xstar` is a hyperbolic fixed point of `Dynamics.delayStep F`. -/
theorem isHyperbolicFixedPt_delayStep_of_charpoly_roots_ne_one
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hroots : ∀ μ : ℂ,
      Polynomial.aeval μ
        (Polynomial.X ^ (m + 1) -
          ∑ j : Fin (m + 1), Polynomial.C (L (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) = 0 →
      ‖μ‖ ≠ 1) :
    IsHyperbolicFixedPt (Dynamics.delayStep F) (fun _ ↦ xstar) := by
  rw [isHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt hF.delayStep,
    Dynamics.charpoly_toMatrix'_delayStepLinear, Dynamics.isFixedPt_delayStep_const_iff]
  exact ⟨hfix, hroots⟩

/-- If `xstar` is a diagonal equilibrium of `F`, `F` has Fréchet derivative `L` at
`fun _ ↦ xstar`, and every complex root of the delay characteristic polynomial
`X ^ (m + 1) - ∑ j, C (L (Pi.single j 1)) * X ^ (j : ℕ)` satisfies `‖μ‖ < 1`, then
`fun _ ↦ xstar` is a hyperbolic fixed point of `Dynamics.delayStep F`. -/
theorem isHyperbolicFixedPt_delayStep_of_charpoly_roots_lt_one
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hroots : ∀ μ : ℂ,
      Polynomial.aeval μ
        (Polynomial.X ^ (m + 1) -
          ∑ j : Fin (m + 1), Polynomial.C (L (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) = 0 →
      ‖μ‖ < 1) :
    IsHyperbolicFixedPt (Dynamics.delayStep F) (fun _ ↦ xstar) :=
  isHyperbolicFixedPt_delayStep_of_charpoly_roots_ne_one hfix hF fun μ hμ ↦ (hroots μ hμ).ne

/-- If `F (fun _ ↦ xstar) = xstar`, `HasFDerivAt F L (fun _ ↦ xstar)`, and
`X ^ (m + 1) - ∑ j, C (L (Pi.single j 1)) * X ^ (j : ℕ)` admits a complex root `μ : ℂ` of
modulus `‖μ‖ = 1`, then `fun _ ↦ xstar` is a non-hyperbolic fixed point of
`Dynamics.delayStep F`. -/
theorem isNonHyperbolicFixedPt_delayStep_of_charpoly_root_norm_eq_one
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hroot : ∃ μ : ℂ, ‖μ‖ = 1 ∧
      Polynomial.aeval μ
        (Polynomial.X ^ (m + 1) -
          ∑ j : Fin (m + 1), Polynomial.C (L (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) = 0) :
    IsNonHyperbolicFixedPt (Dynamics.delayStep F) (fun _ ↦ xstar) := by
  rw [isNonHyperbolicFixedPt_iff_aeval_charpoly_of_hasFDerivAt hF.delayStep,
    Dynamics.charpoly_toMatrix'_delayStepLinear, Dynamics.isFixedPt_delayStep_const_iff]
  exact ⟨hfix, hroot⟩

end DelayHyperbolicityCriteria

end Papers.arxiv_2409_19244
