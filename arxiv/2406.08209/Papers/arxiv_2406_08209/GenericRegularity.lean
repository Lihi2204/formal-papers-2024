module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yewei Xu, Qin Li, "Forward-Euler
   time-discretization for Wasserstein gradient flows can be wrong", arXiv:2406.08209 (v1),
   https://arxiv.org/abs/2406.08209v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08209.ForwardEuler

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generic Two-Derivative Regularity Loss for Forward-Euler KL Steps

This module formalizes Section 3.3 (`\label{sec:regularity}`, Proposition 3) of Xu and Li
(`arXiv:2406.08209v1`), together with a sharp 1D `C^2` example showing that the two-derivative
loss cannot be improved in general:

1. **Strong monotonicity and global `C^{m+1}` diffeomorphism**: for `U ∈ C^∞(E)` with
   `⟪D(∇U)(x)v, v⟫ ≤ M ‖v‖^2` (`M > 0`), `V₀ ∈ C^{m+2}(E)` with `-M₀ ‖v‖^2 ≤ ⟪D(∇V₀)(x)v, v⟫`
   (`M₀ > 0`), and `h₀ ∈ (0, (M + M₀)⁻¹)`, the Forward-Euler step map
   `T₀(x) = x - h₀ (∇U(x) - ∇V₀(x))` is `C^{m+1}`, strongly monotone with modulus
   `c = 1 - h₀ (M + M₀) > 0`, coercive, and a global homeomorphism `E ≃ₜ E` whose inverse
   `T₀⁻¹` is `C^{m+1}`.
2. **Pushforward potential and two-derivative loss (Proposition 3)**: the pushforward measure
   `(T₀)_♯ (e^{-V₀} dx)` has density `e^{-V₁} dx` with
   `V₁(x) = V₀(T₀⁻¹(x)) - log |det J_{T₀⁻¹}(x)|`, and `V₁ ∈ C^m(E)` loses two orders of
   regularity relative to `V₀ ∈ C^{m+2}(E)`.
3. **Sharpness on `ℝ` (`m = 0`)**: for `U(x) = x^2 / 2`, `M = M₀ = 1`, `h₀ = 1 / 4`, and
   `V₀(x) = x^2 / 2 + |x|^3 / 6 ∈ C^2(ℝ)`, the pushforward potential `V₁` is `C^0` yet fails
   to be differentiable at `0`.

## Main declarations

* `Papers.arxiv_2406_08209.forwardEulerPushforwardPotential`: pushforward potential
  `V₁(x) = V₀(T₀⁻¹(x)) - log |det J_{T₀⁻¹}(x)|`.
* `Papers.arxiv_2406_08209.forwardEulerStepMap_contDiff`,
  `Papers.arxiv_2406_08209.fderiv_forwardEulerStepMap_inner_ge`,
  `Papers.arxiv_2406_08209.forwardEulerStepMap_stronglyMonotone`,
  `Papers.arxiv_2406_08209.forwardEulerStepMap_bijective`: Jacobian positivity, strong
  monotonicity, coercivity, and global bijectivity of `T₀`.
* `Papers.arxiv_2406_08209.forwardEulerHomeomorph`,
  `Papers.arxiv_2406_08209.forwardEulerHomeomorph_symm_contDiff`: global `C^{m+1}`
  diffeomorphism structure of `T₀`.
* `Papers.arxiv_2406_08209.forwardEulerPushforward_gibbs`,
  `Papers.arxiv_2406_08209.forwardEulerPushforwardPotential_contDiff`: Proposition 3 density
  pushforward identity and `V₁ ∈ C^m` regularity theorem.
* `Papers.arxiv_2406_08209.sharpPotential₀`,
  `Papers.arxiv_2406_08209.sharpPotential₀_def`,
  `Papers.arxiv_2406_08209.sharpPotential₀_pushforwardPotential_not_differentiableAt`:
  sharpness witness on `ℝ` for `m = 0`.

## Source correspondence

* `main.tex` (`arXiv:2406.08209v1`):
  * Section 3.3, Proposition 3 (`lines 389–425`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Papers.arxiv_2406_08209

/-! ### Pushforward Potential Definition -/

section PushforwardPotentialDef

/-- Pushforward potential `V₁(x) = V₀(invT(x)) - log |det D(invT)(x)|` induced by an inverse
transport map `invT : E → E` (`\label{eqn:density_push}`, Proposition 3). -/
def forwardEulerPushforwardPotential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : E → ℝ) (invT : E → E) (x : E) : ℝ :=
  V₀ (invT x) - Real.log |(fderiv ℝ invT x).det|

/-- Definitional unfolding of `forwardEulerPushforwardPotential`. -/
theorem forwardEulerPushforwardPotential_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : E → ℝ) (invT : E → E) (x : E) :
    forwardEulerPushforwardPotential V₀ invT x =
      V₀ (invT x) - Real.log |(fderiv ℝ invT x).det| := rfl

end PushforwardPotentialDef

/-! ### Smoothness, Strong Monotonicity, and Global Diffeomorphism -/

section RegularityAndMonotonicity

private lemma gradient_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (m + 2) f) :
    ContDiff ℝ (m + 1) (gradient f) := by
  have hfd : ContDiff ℝ (m + 1) (fderiv ℝ f) := by
    refine hf.fderiv_right ?_
    exact_mod_cast le_rfl
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp hfd

/-- If `U, V₀ ∈ C^{m+2}(E)`, then `forwardEulerStepMap h₀ U V₀` belongs to `C^{m+1}(E)`. -/
theorem forwardEulerStepMap_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (h₀ : ℝ) {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hV₀ : ContDiff ℝ (m + 2) V₀) :
    ContDiff ℝ (m + 1) (forwardEulerStepMap h₀ U V₀) := by
  have hT : forwardEulerStepMap h₀ U V₀ = fun x ↦ x - h₀ • (gradient U x - gradient V₀ x) := rfl
  rw [hT]
  exact contDiff_id.sub
    (contDiff_const.smul ((gradient_contDiff hU).sub (gradient_contDiff hV₀)))

private lemma fderiv_forwardEulerStepMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} (h₀ : ℝ) {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hV₀ : ContDiff ℝ (m + 2) V₀) (x v : E) :
    fderiv ℝ (forwardEulerStepMap h₀ U V₀) x v =
      v - h₀ • (fderiv ℝ (gradient U) x v - fderiv ℝ (gradient V₀) x v) := by
  have hgU : DifferentiableAt ℝ (gradient U) x :=
    (gradient_contDiff hU).differentiable (by simp) x
  have hgV₀ : DifferentiableAt ℝ (gradient V₀) x :=
    (gradient_contDiff hV₀).differentiable (by simp) x
  have h1 : HasFDerivAt (fun z ↦ gradient U z - gradient V₀ z)
      (fderiv ℝ (gradient U) x - fderiv ℝ (gradient V₀) x) x :=
    hgU.hasFDerivAt.sub hgV₀.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ h₀ • (gradient U z - gradient V₀ z))
      (h₀ • (fderiv ℝ (gradient U) x - fderiv ℝ (gradient V₀) x)) x :=
    h1.const_smul h₀
  have h3 : HasFDerivAt (forwardEulerStepMap h₀ U V₀)
      (ContinuousLinearMap.id ℝ E -
        h₀ • (fderiv ℝ (gradient U) x - fderiv ℝ (gradient V₀) x)) x :=
    (hasFDerivAt_id x).sub h2
  rw [h3.fderiv]
  simp

/-- Positive definiteness of the Jacobian `J_{T₀}(x)` (`main.tex` eq. (408)):
`⟪D T₀(x) v, v⟫ ≥ (1 - h₀ (M + M₀)) ‖v‖^2`. -/
theorem fderiv_forwardEulerStepMap_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hV₀ : ContDiff ℝ (m + 2) V₀) (hh₀ : 0 ≤ h₀)
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) (x v : E) :
    (1 - h₀ * (M + M₀)) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (forwardEulerStepMap h₀ U V₀) x v, v⟫ := by
  rw [fderiv_forwardEulerStepMap_apply h₀ hU hV₀ x v, inner_sub_left, inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  have h1 : h₀ * ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ h₀ * (M * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hU_hess x v) hh₀
  have h2 : h₀ * (-M₀ * ‖v‖ ^ 2) ≤ h₀ * ⟪fderiv ℝ (gradient V₀) x v, v⟫ :=
    mul_le_mul_of_nonneg_left (hV₀_hess x v) hh₀
  nlinarith

/-- Strong monotonicity of `T₀`: `⟪T₀(x) - T₀(y), x - y⟫ ≥ (1 - h₀ (M + M₀)) ‖x - y‖^2`. -/
theorem forwardEulerStepMap_stronglyMonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hV₀ : ContDiff ℝ (m + 2) V₀) (hh₀ : 0 ≤ h₀)
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) (x y : E) :
    (1 - h₀ * (M + M₀)) * ‖x - y‖ ^ 2 ≤
      ⟪forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y, x - y⟫ := by
  set T₀ := forwardEulerStepMap h₀ U V₀
  set v := x - y
  have hT₀_diff : Differentiable ℝ T₀ :=
    (forwardEulerStepMap_contDiff h₀ hU hV₀).differentiable (by simp)
  let φ : ℝ → ℝ := fun t ↦ ⟪T₀ (y + t • v), v⟫
  let φ' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ T₀ (y + t • v) v, v⟫
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hcomp : HasDerivAt (T₀ ∘ fun s : ℝ ↦ y + s • v) (fderiv ℝ T₀ (y + t • v) v) t :=
      (hT₀_diff (y + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt (fun s : ℝ ↦ T₀ (y + s • v)) (fderiv ℝ T₀ (y + t • v) v) t at hcomp
    have hres := hcomp.inner ℝ (hasDerivAt_const t v)
    simpa [φ, φ'] using hres
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hφ_deriv t).continuousAt).continuousOn
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont (fun t _ ↦ hφ_deriv t)
  have h0 : φ 0 = ⟪T₀ y, v⟫ := by simp [φ]
  have h1 : φ 1 = ⟪T₀ x, v⟫ := by
    have hx1 : y + (1 : ℝ) • v = x := by simp [v]
    dsimp [φ]
    rw [hx1]
  have hslope : φ' t = ⟪T₀ x - T₀ y, v⟫ := by
    rw [ht, h1, h0, sub_zero, div_one, inner_sub_left]
  calc
    (1 - h₀ * (M + M₀)) * ‖x - y‖ ^ 2
        ≤ φ' t := fderiv_forwardEulerStepMap_inner_ge hU hV₀ hh₀ hU_hess hV₀_hess (y + t • v) v
    _ = ⟪T₀ x - T₀ y, x - y⟫ := hslope

/-- Coercivity of `T₀`: `(1 - h₀ (M + M₀)) ‖x - y‖ ≤ ‖T₀(x) - T₀(y)‖`. -/
theorem forwardEulerStepMap_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hV₀ : ContDiff ℝ (m + 2) V₀) (hh₀ : 0 ≤ h₀)
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) (x y : E) :
    (1 - h₀ * (M + M₀)) * ‖x - y‖ ≤
      ‖forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hsm := forwardEulerStepMap_stronglyMonotone hU hV₀ hh₀ hU_hess hV₀_hess x y
    have hcs := real_inner_le_norm
      (forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y) (x - y)
    have hsq : (1 - h₀ * (M + M₀)) * ‖x - y‖ * ‖x - y‖ ≤
        ‖forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y‖ * ‖x - y‖ := by
      calc
        (1 - h₀ * (M + M₀)) * ‖x - y‖ * ‖x - y‖
            = (1 - h₀ * (M + M₀)) * ‖x - y‖ ^ 2 := by ring
        _ ≤ ⟪forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y, x - y⟫ := hsm
        _ ≤ ‖forwardEulerStepMap h₀ U V₀ x - forwardEulerStepMap h₀ U V₀ y‖ * ‖x - y‖ := hcs
    exact le_of_mul_le_mul_right hsq hpos

private lemma modulus_pos_of_mem_Ioo {M M₀ h₀ : ℝ} (hM : 0 < M) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀))) : 0 < 1 - h₀ * (M + M₀) := by
  have hsum : 0 < M + M₀ := add_pos hM hM₀
  have hlt : h₀ * (M + M₀) < 1 := (lt_div_iff₀ hsum).mp hh₀.2
  linarith

private lemma fderiv_forwardEulerStepMap_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) (x : E) :
    ∃ eA : E ≃L[ℝ] E, (eA : E →L[ℝ] E) = fderiv ℝ (forwardEulerStepMap h₀ U V₀) x := by
  set c := 1 - h₀ * (M + M₀)
  have hc : 0 < c := modulus_pos_of_mem_Ioo hM hM₀ hh₀
  set A := fderiv ℝ (forwardEulerStepMap h₀ U V₀) x
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 := fderiv_forwardEulerStepMap_inner_ge hU hV₀ hh₀.1.le hU_hess hV₀_hess x v
    change A v = 0 at hv
    rw [hv, inner_zero_left] at h1
    have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvpos
    nlinarith
  have hsurj : Function.Surjective (A : E →ₗ[ℝ] E) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective (A : E →ₗ[ℝ] E) ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Global bijectivity of `forwardEulerStepMap h₀ U V₀` via coercivity (closed range) and the
Inverse Function Theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph` / open range) on the
connected space `E`. -/
theorem forwardEulerStepMap_bijective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) :
    Function.Bijective (forwardEulerStepMap h₀ U V₀) := by
  set T₀ := forwardEulerStepMap h₀ U V₀
  set c := 1 - h₀ * (M + M₀)
  have hc : 0 < c := modulus_pos_of_mem_Ioo hM hM₀ hh₀
  have hcoerc : ∀ x y : E, c * ‖x - y‖ ≤ ‖T₀ x - T₀ y‖ :=
    forwardEulerStepMap_coercive hU hV₀ hh₀.1.le hU_hess hV₀_hess
  have hinj : Function.Injective T₀ := by
    intro x y hxy
    have h1 := hcoerc x y
    rw [hxy, sub_self, norm_zero] at h1
    have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  have hT₀_smooth : ContDiff ℝ (m + 1) T₀ := forwardEulerStepMap_contDiff h₀ hU hV₀
  have hopen_map : IsOpenMap T₀ := by
    refine isOpenMap_of_hasStrictFDerivAt_equiv (f' := fun x ↦
      Classical.choose (fderiv_forwardEulerStepMap_equiv hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess x))
      fun x ↦ ?_
    have heA :=
      Classical.choose_spec (fderiv_forwardEulerStepMap_equiv hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess x)
    rw [heA]
    exact (hT₀_smooth.contDiffAt (x := x)).hasStrictFDerivAt
      (hT₀_smooth.differentiable (by simp) x).hasFDerivAt (by simp)
  have hclosed : IsClosed (range T₀) := by
    refine IsSeqClosed.isClosed fun u z hu hz ↦ ?_
    choose a ha using hu
    have hcauchy_T : CauchySeq (T₀ ∘ a) := by
      have : (T₀ ∘ a) = u := funext ha
      rw [this]
      exact hz.cauchySeq
    have hcauchy_a : CauchySeq a := by
      rw [Metric.cauchySeq_iff] at hcauchy_T ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_T (c * ε) (mul_pos hc hε)
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      have hdist := hN k hk l hl
      simp only [Function.comp_apply, dist_eq_norm] at hdist ⊢
      have h1 : c * ‖a k - a l‖ < c * ε := lt_of_le_of_lt (hcoerc (a k) (a l)) hdist
      exact lt_of_mul_lt_mul_left h1 hc.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_a
    have hTx : Tendsto (T₀ ∘ a) atTop (𝓝 (T₀ x)) :=
      (hT₀_smooth.continuous.tendsto x).comp hx
    have heq : (T₀ ∘ a) = u := funext ha
    rw [heq] at hTx
    exact ⟨x, tendsto_nhds_unique hTx hz⟩
  have hclopen : IsClopen (range T₀) := ⟨hclosed, hopen_map.isOpen_range⟩
  have hrange : range T₀ = univ := hclopen.eq_univ (range_nonempty T₀)
  exact ⟨hinj, range_eq_univ.mp hrange⟩

/-- Package the Forward-Euler step map `T₀` as a global homeomorphism `E ≃ₜ E` under the
hypotheses of Proposition 3. -/
def forwardEulerHomeomorph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) : E ≃ₜ E where
  toEquiv := Equiv.ofBijective (forwardEulerStepMap h₀ U V₀)
    (forwardEulerStepMap_bijective hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess)
  continuous_toFun := (forwardEulerStepMap_contDiff h₀ hU hV₀).continuous
  continuous_invFun := by
    set c := 1 - h₀ * (M + M₀)
    have hc : 0 < c := modulus_pos_of_mem_Ioo hM hM₀ hh₀
    have hcoerc := forwardEulerStepMap_coercive hU hV₀ hh₀.1.le hU_hess hV₀_hess
    rw [continuous_iff_continuousAt]
    intro y
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨c * ε, mul_pos hc hε, fun y' hy' ↦ ?_⟩
    set e := Equiv.ofBijective (forwardEulerStepMap h₀ U V₀)
      (forwardEulerStepMap_bijective hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess)
    have h1 := hcoerc (e.symm y') (e.symm y)
    have he1 : forwardEulerStepMap h₀ U V₀ (e.symm y') = y' := e.apply_symm_apply y'
    have he2 : forwardEulerStepMap h₀ U V₀ (e.symm y) = y := e.apply_symm_apply y
    rw [he1, he2] at h1
    rw [dist_eq_norm] at hy' ⊢
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hy') hc.le

/-- Pointwise evaluation of `forwardEulerHomeomorph`. -/
@[simp]
theorem forwardEulerHomeomorph_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) (x : E) :
    forwardEulerHomeomorph hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess x =
      forwardEulerStepMap h₀ U V₀ x := rfl

/-- The global inverse `T₀⁻¹` is `C^{m+1}` (`main.tex` line 410). -/
theorem forwardEulerHomeomorph_symm_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ (m + 2) U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) :
    ContDiff ℝ (m + 1) (forwardEulerHomeomorph hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess).symm := by
  set e := forwardEulerHomeomorph hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess
  set T₀ := forwardEulerStepMap h₀ U V₀
  have hT₀_smooth : ContDiff ℝ (m + 1) T₀ := forwardEulerStepMap_contDiff h₀ hU hV₀
  rw [contDiff_iff_contDiffAt]
  intro y
  set x := e.symm y
  obtain ⟨eA, heA⟩ := fderiv_forwardEulerStepMap_equiv hU hM hV₀ hM₀ hh₀ hU_hess hV₀_hess x
  have hf : ContDiffAt ℝ (m + 1) T₀ x := hT₀_smooth.contDiffAt
  have hf' : HasFDerivAt T₀ (eA : E →L[ℝ] E) x := by
    rw [heA]
    exact (hT₀_smooth.differentiable (by simp) x).hasFDerivAt
  have hs : HasStrictFDerivAt T₀ (eA : E →L[ℝ] E) x := hf.hasStrictFDerivAt hf' (by simp)
  have hn : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hloc : ContDiffAt ℝ (m + 1) (hf.localInverse hf' hn) (T₀ x) :=
    hf.to_localInverse hf' hn
  have hTy : T₀ x = y := e.apply_symm_apply y
  rw [hTy] at hloc
  have hev : ∀ᶠ z in 𝓝 x, hf.localInverse hf' hn (T₀ z) = z :=
    hs.eventually_left_inverse
  have hev_y : ∀ᶠ w in 𝓝 y, hf.localInverse hf' hn w = e.symm w := by
    have htend : Tendsto e.symm (𝓝 y) (𝓝 x) := e.symm.continuous.tendsto y
    filter_upwards [htend hev] with w hw
    have hTw : T₀ (e.symm w) = w := e.apply_symm_apply w
    change hf.localInverse hf' hn (T₀ (e.symm w)) = e.symm w at hw
    rwa [hTw] at hw
  exact hloc.congr_of_eventuallyEq (hev_y.mono fun _ h ↦ h.symm)

end RegularityAndMonotonicity

/-! ### Pushforward Density & Two-Derivative Loss (Proposition 3) -/

section GenericRegularityLoss

private lemma det_fderiv_symm_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₜ E) (hf : Differentiable ℝ (e : E → E))
    (hinv : Differentiable ℝ (e.symm : E → E)) (y : E) :
    (fderiv ℝ e.symm y).det ≠ 0 := by
  have hcomp : ((e : E → E) ∘ e.symm) = id := funext fun w ↦ e.apply_symm_apply w
  have hfd : fderiv ℝ ((e : E → E) ∘ e.symm) y =
      (fderiv ℝ (e : E → E) (e.symm y)).comp (fderiv ℝ e.symm y) :=
    fderiv_comp y (hf (e.symm y)) (hinv y)
  rw [hcomp, fderiv_id] at hfd
  have hdet := congrArg ContinuousLinearMap.det hfd
  change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) =
    LinearMap.det (((fderiv ℝ (e : E → E) (e.symm y) : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((fderiv ℝ e.symm y : E →L[ℝ] E) : E →ₗ[ℝ] E)) at hdet
  rw [LinearMap.det_id, LinearMap.det_comp] at hdet
  exact right_ne_zero_of_mul_eq_one hdet.symm

/-- Change-of-variables pushforward identity (`main.tex` eqs. (411)–(420)): pushing forward
`exp(-V₀) dx` along `T₀` yields `exp(-V₁) dx` where `V₁ = forwardEulerPushforwardPotential`. -/
theorem forwardEulerPushforward_gibbs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ ⊤ U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) :
    let hU' : ContDiff ℝ (m + 2) U := hU.of_le le_top
    let e := forwardEulerHomeomorph hU' hM hV₀ hM₀ hh₀ hU_hess hV₀_hess
    forwardEulerPushforward h₀ U V₀
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V₀ x))) =
    volume.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (-forwardEulerPushforwardPotential V₀ e.symm x)) := by
  intro hU' e
  have hT₀_diff : Differentiable ℝ (e : E → E) :=
    (forwardEulerStepMap_contDiff h₀ hU' hV₀).differentiable (by simp)
  have hinv_diff : Differentiable ℝ (e.symm : E → E) :=
    (forwardEulerHomeomorph_symm_contDiff hU' hM hV₀ hM₀ hh₀ hU_hess hV₀_hess).differentiable
      (by simp)
  rw [forwardEulerPushforward_def]
  have hmeas_eq : (e.toMeasurableEquiv : E → E) = forwardEulerStepMap h₀ U V₀ := rfl
  rw [← hmeas_eq, map_withDensity_of_measurableEquiv e.toMeasurableEquiv
    (fun y ↦ (hinv_diff y).hasFDerivAt) (fun x ↦ Real.exp (-V₀ x))]
  congr 1
  ext y
  congr 1
  have hdet_pos : 0 < |(fderiv ℝ e.symm y).det| :=
    abs_pos.mpr (det_fderiv_symm_ne_zero e hT₀_diff hinv_diff y)
  have hsymm_eq : e.toMeasurableEquiv.symm y = e.symm y := rfl
  rw [hsymm_eq, forwardEulerPushforwardPotential_def, neg_sub, sub_eq_add_neg, Real.exp_add,
    Real.exp_log hdet_pos, mul_comm]

private lemma contDiff_clm_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : WithTop ℕ∞) :
    ContDiff ℝ n (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) := by
  let b := Module.Free.chooseBasis ℝ E
  have hdet_eq : (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) = fun A ↦
      ∑ σ : Equiv.Perm (Module.Free.ChooseBasisIndex ℝ E),
        (Equiv.Perm.sign σ : ℤ) • ∏ i, b.repr (A (b i)) (σ i) := by
    ext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [LinearMap.toMatrix_apply]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
  let eval (a : Module.Free.ChooseBasisIndex ℝ E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ b.repr (A (b a)) (σ a)
        map_add' := fun A B ↦ by simp
        map_smul' := fun c A ↦ by simp }
  have hprod : ∀ s : Finset (Module.Free.ChooseBasisIndex ℝ E),
      ContDiff ℝ n fun A : E →L[ℝ] E ↦ ∏ i ∈ s, eval i A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (eval a).contDiff.mul ih
  exact hprod Finset.univ

private lemma contDiffAt_log_abs {t : ℝ} (ht : t ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ ↦ Real.log |s|) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hlog : ContDiffAt ℝ n (fun s : ℝ ↦ Real.log (-s)) t :=
      (Real.contDiffAt_log.2 (neg_ne_zero.mpr ht)).comp t contDiff_neg.contDiffAt
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with s hs
    simp [abs_of_neg hs]
  · exact absurd rfl ht
  · have hlog : ContDiffAt ℝ n Real.log t := Real.contDiffAt_log.2 ht
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with s hs
    simp [abs_of_pos hs]

/-- **Proposition 3** (`main.tex`, Section 3.3, lines 393–422):
if `U ∈ C^∞(E)` with `D(∇U) ⪯ M I` (`M > 0`), `V₀ ∈ C^{m+2}(E)` with `-M₀ I ⪯ D(∇V₀)` (`M₀ > 0`),
and `h₀ ∈ (0, 1 / (M + M₀))`, then the one-step pushforward potential `V₁` satisfies
`V₁ ∈ C^m(E)` (losing two orders of differentiability relative to `V₀`). -/
theorem forwardEulerPushforwardPotential_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {M M₀ h₀ : ℝ} {U V₀ : E → ℝ}
    (hU : ContDiff ℝ ⊤ U) (hM : 0 < M) (hV₀ : ContDiff ℝ (m + 2) V₀) (hM₀ : 0 < M₀)
    (hh₀ : h₀ ∈ Ioo 0 (1 / (M + M₀)))
    (hU_hess : ∀ x v, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ M * ‖v‖ ^ 2)
    (hV₀_hess : ∀ x v, -M₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V₀) x v, v⟫) :
    let hU' : ContDiff ℝ (m + 2) U := hU.of_le le_top
    let e := forwardEulerHomeomorph hU' hM hV₀ hM₀ hh₀ hU_hess hV₀_hess
    ContDiff ℝ m (forwardEulerPushforwardPotential V₀ e.symm) := by
  intro hU' e
  have hinv_smooth : ContDiff ℝ (m + 1) (e.symm : E → E) :=
    forwardEulerHomeomorph_symm_contDiff hU' hM hV₀ hM₀ hh₀ hU_hess hV₀_hess
  have hT₀_diff : Differentiable ℝ (e : E → E) :=
    (forwardEulerStepMap_contDiff h₀ hU' hV₀).differentiable (by simp)
  have hinv_diff : Differentiable ℝ (e.symm : E → E) :=
    hinv_smooth.differentiable (by simp)
  have hterm1 : ContDiff ℝ m (fun x ↦ V₀ (e.symm x)) := by
    have hcomp : ContDiff ℝ (m + 1) (V₀ ∘ e.symm) :=
      (hV₀.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp hinv_smooth
    exact hcomp.of_le (by exact_mod_cast Nat.le_succ m)
  have hfderiv_smooth : ContDiff ℝ m (fderiv ℝ (e.symm : E → E)) := by
    refine hinv_smooth.fderiv_right ?_
    exact_mod_cast le_rfl
  have hdet_smooth : ContDiff ℝ m (fun x ↦ (fderiv ℝ (e.symm : E → E) x).det) :=
    (contDiff_clm_det m).comp hfderiv_smooth
  have hterm2 : ContDiff ℝ m (fun x ↦ Real.log |(fderiv ℝ (e.symm : E → E) x).det|) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hne : (fderiv ℝ (e.symm : E → E) x).det ≠ 0 :=
      det_fderiv_symm_ne_zero e hT₀_diff hinv_diff x
    exact (contDiffAt_log_abs hne m).comp x hdet_smooth.contDiffAt
  exact hterm1.sub hterm2

end GenericRegularityLoss

/-! ### Sharpness of the Two-Derivative Loss (`m = 0` on `ℝ`) -/

section Sharpness

/-- Explicit `C^2(ℝ)` potential `V₀(x) = x^2 / 2 + |x|^3 / 6` demonstrating sharpness of
Proposition 3 at `m = 0`. -/
def sharpPotential₀ (x : ℝ) : ℝ :=
  x ^ 2 / 2 + |x| ^ 3 / 6

/-- Definitional unfolding of `sharpPotential₀`. -/
theorem sharpPotential₀_def (x : ℝ) :
    sharpPotential₀ x = x ^ 2 / 2 + |x| ^ 3 / 6 := rfl

private def sharpPotential₀Deriv (x : ℝ) : ℝ :=
  x + x * |x| / 2

private def sharpPotential₀SecondDeriv (x : ℝ) : ℝ :=
  1 + |x|

private lemma hasDerivAt_sharpPotential₀Deriv (x : ℝ) :
    HasDerivAt sharpPotential₀Deriv (sharpPotential₀SecondDeriv x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : sharpPotential₀Deriv =ᶠ[𝓝 x] fun y : ℝ ↦ y - y ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      simp [sharpPotential₀Deriv, abs_of_neg hy, sq]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - x) x := by
      refine ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
      simp [sub_eq_add_neg]
    rw [show sharpPotential₀SecondDeriv x = 1 - x by
      simp [sharpPotential₀SecondDeriv, abs_of_neg hneg]
      ring]
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    have hcongr : slope sharpPotential₀Deriv 0 =ᶠ[𝓝[≠] 0] fun t : ℝ ↦ 1 + |t| / 2 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [slope_def_field, sub_zero, sharpPotential₀Deriv, abs_zero, mul_zero, zero_div,
        add_zero]
      field_simp [ht]
    have hlim : Tendsto (fun t : ℝ ↦ 1 + |t| / 2) (𝓝[≠] 0) (𝓝 (1 + |0| / 2)) :=
      ((continuous_const.add (continuous_abs.div_const 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [sharpPotential₀SecondDeriv] using hlim.congr' hcongr.symm
  · have hev : sharpPotential₀Deriv =ᶠ[𝓝 x] fun y : ℝ ↦ y + y ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      simp [sharpPotential₀Deriv, abs_of_pos hy, sq]
    have hd : HasDerivAt (fun y : ℝ ↦ y + y ^ 2 / 2) (1 + x) x := by
      refine ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
      simp
    rw [show sharpPotential₀SecondDeriv x = 1 + x by
      simp [sharpPotential₀SecondDeriv, abs_of_pos hpos]]
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_sharpPotential₀ (x : ℝ) :
    HasDerivAt sharpPotential₀ (sharpPotential₀Deriv x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : sharpPotential₀ =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 6 := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      simp [sharpPotential₀, abs_of_neg hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 6) (x - x ^ 2 / 2) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (3 * x ^ 2 / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hval : sharpPotential₀Deriv x = x - x ^ 2 / 2 := by
      simp [sharpPotential₀Deriv, abs_of_neg hneg, sq]
      ring
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    have hcongr : slope sharpPotential₀ 0 =ᶠ[𝓝[≠] 0] fun t : ℝ ↦ t / 2 + t * |t| / 6 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have habs3 : |t| ^ 3 = t ^ 2 * |t| := by
        calc
          |t| ^ 3 = |t| ^ 2 * |t| := by ring
          _ = t ^ 2 * |t| := by rw [sq_abs]
      simp only [slope_def_field, sub_zero, sharpPotential₀, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, habs3]
      field_simp [ht]
    have hcont : Continuous (fun t : ℝ ↦ t / 2 + t * |t| / 6) :=
      (continuous_id.div_const 2).add ((continuous_id.mul continuous_abs).div_const 6)
    simpa [sharpPotential₀Deriv] using
      ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hcongr.symm
  · have hev : sharpPotential₀ =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 / 2 + y ^ 3 / 6 := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      simp [sharpPotential₀, abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + y ^ 3 / 6) (x + x ^ 2 / 2) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (3 * x ^ 2 / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      refine (h1.add h2).congr_deriv ?_
      ring
    have hval : sharpPotential₀Deriv x = x + x ^ 2 / 2 := by
      simp [sharpPotential₀Deriv, abs_of_pos hpos, sq]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

/-- `sharpPotential₀` is `C^2` on `ℝ`. -/
theorem sharpPotential₀_contDiff : ContDiff ℝ 2 sharpPotential₀ := by
  have h1 : ContDiff ℝ 1 sharpPotential₀Deriv := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_sharpPotential₀Deriv x).differentiableAt, ?_⟩
    have heq : deriv sharpPotential₀Deriv = sharpPotential₀SecondDeriv :=
      funext fun x ↦ (hasDerivAt_sharpPotential₀Deriv x).deriv
    rw [heq]
    exact continuous_const.add continuous_abs
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sharpPotential₀ x).differentiableAt, by simp, ?_⟩
  have heq : deriv sharpPotential₀ = sharpPotential₀Deriv :=
    funext fun x ↦ (hasDerivAt_sharpPotential₀ x).deriv
  rwa [heq]

/-- `sharpPotential₀` satisfies the lower Hessian bound `-1 * ‖v‖^2 ≤ ⟪D(∇V₀)(x)v, v⟫`. -/
theorem sharpPotential₀_hess_lower (x v : ℝ) :
    -1 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient sharpPotential₀) x v, v⟫ := by
  have hgrad : gradient sharpPotential₀ = sharpPotential₀Deriv := by
    ext z
    simp [gradient_eq_deriv, (hasDerivAt_sharpPotential₀ z).deriv]
  have hfd : fderiv ℝ sharpPotential₀Deriv x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (sharpPotential₀SecondDeriv x) :=
    (hasDerivAt_sharpPotential₀Deriv x).hasFDerivAt.fderiv
  rw [hgrad, hfd]
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sharpPotential₀SecondDeriv]
  have habs : 0 ≤ |x| := abs_nonneg x
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  nlinarith

/-- Sharpness of Proposition 3 at `m = 0`: for `U(x) = x^2 / 2`, `M = M₀ = 1`, `h₀ = 1 / 4`,
and `V₀ = sharpPotential₀ ∈ C^2(ℝ)`, the pushforward potential `V₁` is continuous (`C^0`) yet not
differentiable at `0`. -/
theorem sharpPotential₀_pushforwardPotential_not_differentiableAt :
    let U : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    have hU : ContDiff ℝ ⊤ U :=
      (contDiff_id.pow 2).div_const 2
    have hU_hess : ∀ x v : ℝ, ⟪fderiv ℝ (gradient U) x v, v⟫ ≤ 1 * ‖v‖ ^ 2 := by
      intro x v
      have hgrad : gradient U = id := by
        ext z
        rw [gradient_eq_deriv]
        have hd : HasDerivAt U z z := by
          simpa using (hasDerivAt_pow 2 z).div_const 2
        exact hd.deriv
      rw [hgrad, fderiv_id]
      simp
    have hh₀ : (1 / 4 : ℝ) ∈ Ioo 0 (1 / (1 + 1)) := by norm_num
    let e := forwardEulerHomeomorph (m := 0) (hU.of_le le_top) zero_lt_one
      sharpPotential₀_contDiff zero_lt_one hh₀ hU_hess sharpPotential₀_hess_lower
    ContDiff ℝ 0 (forwardEulerPushforwardPotential sharpPotential₀ e.symm) ∧
      ¬ DifferentiableAt ℝ (forwardEulerPushforwardPotential sharpPotential₀ e.symm) 0 := by
  intro U hU hU_hess hh₀ e
  refine ⟨forwardEulerPushforwardPotential_contDiff hU zero_lt_one sharpPotential₀_contDiff
    zero_lt_one hh₀ hU_hess sharpPotential₀_hess_lower, ?_⟩
  set T₀ := forwardEulerStepMap (1 / 4 : ℝ) U sharpPotential₀
  have hT₀_formula : ∀ x : ℝ, T₀ x = x + x * |x| / 8 := by
    intro x
    have hU' : deriv U x = x := by
      have hd : HasDerivAt U x x := by simpa using (hasDerivAt_pow 2 x).div_const 2
      exact hd.deriv
    have hV' : deriv sharpPotential₀ x = sharpPotential₀Deriv x :=
      (hasDerivAt_sharpPotential₀ x).deriv
    simp only [T₀, forwardEulerStepMap_real, hU', hV', sharpPotential₀Deriv]
    ring
  have hT₀_deriv : ∀ x : ℝ, HasDerivAt T₀ (1 + |x| / 4) x := by
    intro x
    have heq : T₀ = fun z : ℝ ↦ (3 * z + sharpPotential₀Deriv z) / 4 := by
      ext z
      rw [hT₀_formula]
      simp [sharpPotential₀Deriv]
      ring
    rw [heq]
    refine (((hasDerivAt_id x).const_mul 3).add (hasDerivAt_sharpPotential₀Deriv x)).div_const 4
      |>.congr_deriv ?_
    simp [sharpPotential₀SecondDeriv]
    ring
  have hT₀_zero : T₀ 0 = 0 := by simp [hT₀_formula]
  have hsymm_zero : e.symm 0 = 0 := by
    apply e.injective
    simp only [e.apply_symm_apply]
    exact hT₀_zero.symm
  have hinv_smooth : ContDiff ℝ 1 (e.symm : ℝ → ℝ) :=
    forwardEulerHomeomorph_symm_contDiff (m := 0) (hU.of_le le_top) zero_lt_one
      sharpPotential₀_contDiff zero_lt_one hh₀ hU_hess sharpPotential₀_hess_lower
  have hinv_diff : Differentiable ℝ (e.symm : ℝ → ℝ) := hinv_smooth.differentiable (by simp)
  have hinv_deriv : ∀ y : ℝ, HasDerivAt (e.symm : ℝ → ℝ) ((1 + |e.symm y| / 4)⁻¹) y := by
    intro y
    have hd1 : HasDerivAt T₀ (1 + |e.symm y| / 4) (e.symm y) := hT₀_deriv (e.symm y)
    have hd2 : HasDerivAt (e.symm : ℝ → ℝ) (deriv (e.symm : ℝ → ℝ) y) y :=
      (hinv_diff y).hasDerivAt
    have hcomp := hd1.comp y hd2
    have hid : T₀ ∘ (e.symm : ℝ → ℝ) = id := funext fun w ↦ e.apply_symm_apply w
    rw [hid] at hcomp
    have hmul : (1 + |e.symm y| / 4) * deriv (e.symm : ℝ → ℝ) y = 1 :=
      ((hasDerivAt_id y).unique hcomp).symm
    have hpos : 0 < 1 + |e.symm y| / 4 := by linarith [abs_nonneg (e.symm y)]
    have hval : deriv (e.symm : ℝ → ℝ) y = (1 + |e.symm y| / 4)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rwa [hval] at hd2
  have hV₁_eq : ∀ y : ℝ, forwardEulerPushforwardPotential sharpPotential₀ e.symm y =
      sharpPotential₀ (e.symm y) + Real.log (1 + |e.symm y| / 4) := by
    intro y
    rw [forwardEulerPushforwardPotential_def]
    have hdet : (fderiv ℝ (e.symm : ℝ → ℝ) y).det = (1 + |e.symm y| / 4)⁻¹ := by
      let b := Module.Basis.singleton Unit ℝ
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_unique]
      have hfd : fderiv ℝ (e.symm : ℝ → ℝ) y =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 + |e.symm y| / 4)⁻¹) :=
        (hinv_deriv y).hasFDerivAt.fderiv
      simp [b, hfd, LinearMap.toMatrix_apply]
    have hpos : 0 < 1 + |e.symm y| / 4 := by linarith [abs_nonneg (e.symm y)]
    rw [hdet, abs_of_pos (inv_pos.mpr hpos), Real.log_inv, sub_neg_eq_add]
  intro hdiff_V₁
  have hdiff_term1 : DifferentiableAt ℝ (fun y : ℝ ↦ sharpPotential₀ (e.symm y)) 0 :=
    ((hasDerivAt_sharpPotential₀ (e.symm 0)).differentiableAt).comp 0 (hinv_diff 0)
  have hdiff_log : DifferentiableAt ℝ (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4)) 0 := by
    have heq : (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4)) =
        fun y : ℝ ↦ forwardEulerPushforwardPotential sharpPotential₀ e.symm y -
          sharpPotential₀ (e.symm y) := by
      ext y
      rw [hV₁_eq y]
      ring
    rw [heq]
    exact hdiff_V₁.sub hdiff_term1
  have hL : HasDerivAt (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4))
      (deriv (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4)) 0) 0 :=
    hdiff_log.hasDerivAt
  set L : ℝ := deriv (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4)) 0
  rw [hasDerivAt_iff_tendsto_slope] at hL
  have hinv_zero_deriv : HasDerivAt (e.symm : ℝ → ℝ) 1 0 := by
    simpa [hsymm_zero] using hinv_deriv 0
  have hratio : Tendsto (fun t : ℝ ↦ e.symm t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hinv_zero_deriv
    have h1' : slope (e.symm : ℝ → ℝ) 0 = fun t : ℝ ↦ e.symm t / t := by
      ext t
      simp [slope_def_field, hsymm_zero]
    rwa [h1'] at h1
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < e.symm t := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < e.symm t / t :=
      hratio (Ioi_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < e.symm t / t :=
      nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht) h1
    filter_upwards [h2, self_mem_nhdsWithin] with t ht hgt
    exact (div_pos_iff_of_pos_right hgt).mp ht
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[<] 0, e.symm t < 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < e.symm t / t :=
      hratio (Ioi_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 < e.symm t / t :=
      nhdsWithin_mono 0 (fun _ ht ↦ ne_of_lt ht) h1
    filter_upwards [h2, self_mem_nhdsWithin] with t ht hlt
    by_contra hnonneg
    push Not at hnonneg
    have hle : e.symm t / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnonneg hlt.le
    linarith
  have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / 4)) (1 / 4) 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + u / 4) (1 / 4) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 4).const_add 1
    refine ((Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ) / 4) ≠ 0)).comp 0 hd).congr_deriv ?_
    norm_num
  have hlog_slope : Tendsto (fun u : ℝ ↦ Real.log (1 + u / 4) / u) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hlog_deriv
    have h1' : slope (fun u : ℝ ↦ Real.log (1 + u / 4)) 0 =
        fun u : ℝ ↦ Real.log (1 + u / 4) / u := by
      ext u
      simp [slope_def_field]
    rwa [h1'] at h1
  have hL_eq : slope (fun y : ℝ ↦ Real.log (1 + |e.symm y| / 4)) 0 =
      fun t : ℝ ↦ (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t := by
    ext t
    simp [slope_def_field]
  rw [hL_eq] at hL
  have hlim_pos : Tendsto (fun t : ℝ ↦
      (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t) (𝓝[>] 0) (𝓝 L) :=
    hL.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hlim_pos_val : Tendsto (fun t : ℝ ↦
      (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t)
      (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have hcongr : (fun t : ℝ ↦
        (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (Real.log (1 + e.symm t / 4) / e.symm t) * (e.symm t / t) := by
      filter_upwards [hpos_ev, self_mem_nhdsWithin] with t ht (hgt : 0 < t)
      have htne : t ≠ 0 := ne_of_gt hgt
      have hene : e.symm t ≠ 0 := ne_of_gt ht
      simp only [hsymm_zero, abs_zero, zero_div, add_zero, Real.log_one, sub_zero,
        abs_of_pos ht]
      field_simp [htne, hene]
    refine Tendsto.congr' hcongr.symm ?_
    have htend_e : Tendsto e.symm (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(e.symm.continuous.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by rw [hsymm_zero]), ?_⟩
      filter_upwards [hpos_ev] with t ht using ne_of_gt ht
    simpa using (hlog_slope.comp htend_e).mul
      (hratio.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
  have hlim_neg : Tendsto (fun t : ℝ ↦
      (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t) (𝓝[<] 0) (𝓝 L) :=
    hL.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  have hlim_neg_val : Tendsto (fun t : ℝ ↦
      (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t)
      (𝓝[<] 0) (𝓝 (-(1 / 4))) := by
    have hcongr : (fun t : ℝ ↦
        (Real.log (1 + |e.symm t| / 4) - Real.log (1 + |e.symm 0| / 4)) / t) =ᶠ[𝓝[<] 0]
        fun t : ℝ ↦ -(Real.log (1 + (-e.symm t) / 4) / (-e.symm t)) * (e.symm t / t) := by
      filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht (hlt : t < 0)
      have htne : t ≠ 0 := ne_of_lt hlt
      have hene : e.symm t ≠ 0 := ne_of_lt ht
      simp only [hsymm_zero, abs_zero, zero_div, add_zero, Real.log_one, sub_zero,
        abs_of_neg ht]
      field_simp [htne, hene]
    refine Tendsto.congr' hcongr.symm ?_
    have htend_neg : Tendsto (fun t : ℝ ↦ -e.symm t) (𝓝[<] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((e.symm.continuous.tendsto 0).neg.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [hsymm_zero]), ?_⟩
      filter_upwards [hneg_ev] with t ht using neg_ne_zero.mpr (ne_of_lt ht)
    have hmul := (hlog_slope.comp htend_neg).neg.mul
      (hratio.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht))
    simpa using hmul
  have hL1 : L = 1 / 4 := tendsto_nhds_unique hlim_pos hlim_pos_val
  have hL2 : L = -(1 / 4) := tendsto_nhds_unique hlim_neg hlim_neg_val
  linarith

end Sharpness

end Papers.arxiv_2406_08209
