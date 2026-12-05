module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2406_14143.Basic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic Plane Wave Solution and Constant-Intensity TIE Reduction

Formalization of Section 3.1 of `arXiv:2406.14143`:

1. **Plane wave field and phase**: `planeWaveField`
   $A(\vx, z) = \exp(\mathrm{i}(\vx \cdot \vek{\xi} + \frac{1}{2} \|\vek{\xi}\|^2 z))$ and
   `planeWavePhase` $\phi(\vx, z) = \vx \cdot \vek{\xi} + \frac{1}{2} \|\vek{\xi}\|^2 z$,
   together with polar decomposition `planeWaveField_eq_polar` ($I \equiv 1$) and paraxial
   Helmholtz verification `planeWaveField_solvesParaxialHelmholtz` at wavenumber $k = 1$.
2. **Constant-intensity TIE reduction to the Laplace equation**:
   `solvesTIEAt_iff_harmonic_of_const_intensity` and
   `solvesTIEAt_iff_harmonic_of_const_intensity_ne_zero` show that for $I \equiv c \neq 0$, the TIE
   reduces to $\Delta_{\vx} \phi = 0$.
3. **Harmonicity, TIE, TPE, and boundary-data sensitivity**: `planeWavePhase_harmonic`,
   `planeWavePhase_solvesTIE`, `planeWavePhase_solvesTPE`, and boundary-mismatch theorems
   (`planeWavePhase_ne_zero_on_gammaSlice_zero`,
   `planeWavePhase_ne_floor_boundary_on_gammaSlice_zero`) showing why homogeneous Dirichlet
   data ($\phi|_{\Gamma_0} = 0$) and discontinuous boundary data ($\phi|_{\Gamma_0} = \lfloor 10 x
   \rfloor$) fail to match the ground-truth plane wave phase for $\vek{\xi} = (1, 1)^T$.

## Main declarations

* `Papers.arxiv_2406_14143.planeWaveField`, `Papers.arxiv_2406_14143.planeWavePhase`,
  `Papers.arxiv_2406_14143.planeWaveField_eq_polar`,
  `Papers.arxiv_2406_14143.planeWaveField_solvesParaxialHelmholtz`
* `Papers.arxiv_2406_14143.solvesTIEAt_iff_harmonic_of_const_intensity`,
  `Papers.arxiv_2406_14143.solvesTIEAt_iff_harmonic_of_const_intensity_ne_zero`
* `Papers.arxiv_2406_14143.planeWavePhase_harmonic`,
  `Papers.arxiv_2406_14143.planeWavePhase_solvesTIE`,
  `Papers.arxiv_2406_14143.planeWavePhase_solvesTPE`
* `Papers.arxiv_2406_14143.planeWavePhase_ne_zero_on_gammaSlice_zero`,
  `Papers.arxiv_2406_14143.planeWavePhase_ne_floor_boundary_on_gammaSlice_zero`

## Source correspondence

- `\label{subsec:ex1}`, `\label{eq:phase:ex}`: `planeWaveField`, `planeWavePhase`,
  `planeWaveField_eq_polar`, `planeWaveField_solvesParaxialHelmholtz`,
  `solvesTIEAt_iff_harmonic_of_const_intensity`, `planeWavePhase_harmonic`,
  `planeWavePhase_solvesTIE`, `planeWavePhase_solvesTPE`
- `\label{fig:phase:ex}` boundary conditions ($\phi|_{\Gamma_0} = 0$,
  $\phi|_{\Gamma_0} = \lfloor 10 x \rfloor$): `planeWavePhase_ne_zero_on_gammaSlice_zero`,
  `planeWavePhase_ne_floor_boundary_on_gammaSlice_zero`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open Complex InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

/-! ### 1. Linear-Function Calculus Helpers -/

section Helpers

private lemma hasDerivAt_ofReal (z : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 z := by
  simpa using (hasDerivAt_id z).ofReal_comp

private lemma hasGradientAt_inner_add (ξ x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    HasGradientAt (fun y ↦ ⟪y, ξ⟫_ℝ + c) ξ x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y ↦ ⟪y, ξ⟫_ℝ + c) = fun y ↦ (innerSL ℝ ξ) y + c := by
    ext y
    simp [real_inner_comm]
  rw [hfun]
  exact (innerSL ℝ ξ).hasFDerivAt.add_const c

private lemma gradient_inner_add (ξ x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ∇ (fun y ↦ ⟪y, ξ⟫_ℝ + c) x = ξ :=
  (hasGradientAt_inner_add ξ x c).gradient

private lemma laplacian_inner_add (ξ x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Δ (fun y ↦ ⟪y, ξ⟫_ℝ + c) x = 0 := by
  have hf : fderiv ℝ (fun y ↦ ⟪y, ξ⟫_ℝ + c) = fun _ ↦ innerSL ℝ ξ := by
    ext y v
    rw [(hasGradientAt_inner_add ξ y c).hasFDerivAt.fderiv]
    simp
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_two_apply, hf]

private lemma divXY_gradient_eq_laplacian_uncond (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    divXY (∇ f) x = Δ f x := by
  by_cases hfd : DifferentiableAt ℝ (fderiv ℝ f) x
  · have hgd : DifferentiableAt ℝ (∇ f) x :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
        |>.differentiableAt.comp x hfd)
    set b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [divXY_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : HasFDerivAt (fun y ↦ ⟪b i, ∇ f y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ f) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x hgd.hasFDerivAt
    have hfun : (fun y ↦ fderiv ℝ f y (b i)) = fun y ↦ ⟪b i, ∇ f y⟫_ℝ := by
      ext y
      rw [real_inner_comm, inner_gradient_left]
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, hfun, hinner.fderiv]
    simp
  · have hgd : ¬ DifferentiableAt ℝ (∇ f) x := by
      intro hg
      apply hfd
      have h : fderiv ℝ f =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap ∘ ∇ f := by
        ext y v
        simp
      rw [h]
      exact (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp x hg
    rw [divXY_def, fderiv_zero_of_not_differentiableAt hgd, ContinuousLinearMap.toLinearMap_zero,
      map_zero]
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, fderiv_zero_of_not_differentiableAt hfd]

end Helpers

/-! ### 2. Plane Wave Field, Phase, and PDE Verification (`subsec:ex1`) -/

section PlaneWave

/-- The analytic plane wave amplitude
$A(\vx, z) = \exp\bigl(\mathrm{i}(\vx \cdot \vek{\xi} + \frac{1}{2} \|\vek{\xi}\|^2 z)\bigr)$. -/
def planeWaveField (ξ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z : ℝ) : ℂ))

/-- Definitional unfolding of `planeWaveField`. -/
theorem planeWaveField_def (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeWaveField ξ x z =
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z : ℝ) : ℂ)) :=
  rfl

/-- The linear plane wave phase
$\phi(\vx, z) = \vx \cdot \vek{\xi} + \frac{1}{2} \|\vek{\xi}\|^2 z$. -/
def planeWavePhase (ξ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  ⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z

/-- Definitional unfolding of `planeWavePhase`. -/
theorem planeWavePhase_def (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeWavePhase ξ x z = ⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z := rfl

@[simp]
theorem planeWavePhase_at_zero (ξ x : EuclideanSpace ℝ (Fin 2)) :
    planeWavePhase ξ x 0 = ⟪x, ξ⟫_ℝ := by
  simp [planeWavePhase_def]

/-- Polar decomposition of `planeWaveField` with constant unit intensity $I \equiv 1$ and phase
`planeWavePhase ξ`. -/
theorem planeWaveField_eq_polar (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeWaveField ξ x z = polarWave (fun _ _ ↦ 1) (planeWavePhase ξ) x z := by
  simp [planeWaveField_def, polarWave_def, planeWavePhase_def]

/-- The plane wave `planeWaveField ξ` solves the paraxial Helmholtz equation with wavenumber
$k = 1$ everywhere on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem planeWaveField_solvesParaxialHelmholtz (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesParaxialHelmholtzAt 1 (planeWaveField ξ) x z := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.I • Complex.ofRealCLM.comp (innerSL ℝ ξ)
  have hL_apply : ∀ v, L v = Complex.I * ((⟪v, ξ⟫_ℝ : ℝ) : ℂ) := fun v ↦ by
    simp [L, smul_eq_mul, real_inner_comm]
  let c : ℝ := (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z
  have hf_fderiv : ∀ y, HasFDerivAt (fun w ↦ planeWaveField ξ w z)
      (planeWaveField ξ y z • L) y := fun y ↦ by
    have harg : HasFDerivAt (fun w ↦ Complex.I * ((⟪w, ξ⟫_ℝ + c : ℝ) : ℂ)) L y := by
      have hre : HasFDerivAt (fun w ↦ ⟪w, ξ⟫_ℝ + c) (innerSL ℝ ξ) y :=
        (hasGradientAt_inner_add ξ y c).hasFDerivAt
      have hce : HasFDerivAt (fun w ↦ ((⟪w, ξ⟫_ℝ + c : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (innerSL ℝ ξ)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y hre
      exact hce.const_smul Complex.I
    simpa [planeWaveField_def, c] using harg.cexp
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ fun w ↦ planeWaveField ξ w z) x := by
    have hfun : fderiv ℝ (fun w ↦ planeWaveField ξ w z) =
        fun y ↦ planeWaveField ξ y z • L :=
      funext fun y ↦ (hf_fderiv y).fderiv
    rw [hfun]
    exact (hf_fderiv x).differentiableAt.smul_const L
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlap : Δ (fun w ↦ planeWaveField ξ w z) x =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * planeWaveField ξ x z := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_diff]
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ planeWaveField ξ w z) y (b i)) x (b i) =
          -((ξ i ^ 2 : ℝ) : ℂ) * planeWaveField ξ x z := fun i ↦ by
      have hfun : (fun y ↦ fderiv ℝ (fun w ↦ planeWaveField ξ w z) y (b i)) =
          fun y ↦ L (b i) * planeWaveField ξ y z := by
        ext y
        rw [(hf_fderiv y).fderiv]
        simp [smul_eq_mul, mul_comm]
      have hdir : HasFDerivAt (fun y ↦ L (b i) * planeWaveField ξ y z)
          (L (b i) • (planeWaveField ξ x z • L)) x :=
        (hf_fderiv x).const_smul (L (b i))
      rw [hfun, hdir.fderiv]
      have hbi : ⟪b i, ξ⟫_ℝ = ξ i := by
        rw [EuclideanSpace.basisFun_inner]
      simp only [smul_apply, smul_eq_mul, hL_apply, hbi]
      calc Complex.I * (ξ i : ℂ) * (planeWaveField ξ x z * (Complex.I * (ξ i : ℂ)))
          = (Complex.I * Complex.I) * ((ξ i ^ 2 : ℝ) : ℂ) * planeWaveField ξ x z := by
            push_cast
            ring
        _ = -((ξ i ^ 2 : ℝ) : ℂ) * planeWaveField ξ x z := by
            rw [Complex.I_mul_I]
            ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, Fin.sum_univ_two]
    have hnorm : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    rw [← hnorm]
    push_cast
    ring
  have hdz : derivZ (planeWaveField ξ) x z =
      Complex.I * (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) * planeWaveField ξ x z := by
    rw [derivZ_apply]
    have harg : HasDerivAt
        (fun s : ℝ ↦ Complex.I * ((⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s : ℝ) : ℂ))
        (Complex.I * (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) z := by
      have hr : HasDerivAt (fun s : ℝ ↦ ⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s)
          ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) z := by
        simpa using ((hasDerivAt_id z).const_mul ((1 / 2 : ℝ) * ‖ξ‖ ^ 2)).const_add ⟪x, ξ⟫_ℝ
      have hcr : HasDerivAt (fun s : ℝ ↦ ((⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s : ℝ) : ℂ))
          (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) z :=
        hr.ofReal_comp
      exact hcr.const_mul Complex.I
    have hdz' := harg.cexp
    have hfun : planeWaveField ξ x =
        fun s ↦ Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s : ℝ) : ℂ)) :=
      rfl
    rw [hfun]
    simpa [mul_comm] using hdz'.deriv
  rw [solvesParaxialHelmholtzAt_iff, hlap, hdz]
  push_cast
  calc -((‖ξ‖ : ℂ) ^ 2) * planeWaveField ξ x z -
        2 * Complex.I * 1 * (Complex.I * (1 / 2 * (‖ξ‖ : ℂ) ^ 2) * planeWaveField ξ x z)
      = (-((‖ξ‖ : ℂ) ^ 2) - (Complex.I * Complex.I) * ((‖ξ‖ : ℂ) ^ 2)) *
          planeWaveField ξ x z := by ring
    _ = 0 := by
        rw [Complex.I_mul_I]
        ring

/-- For any constant intensity $I \equiv c$, the Transport of Intensity Equation reduces to
$c \, \Delta_{\vx} \phi(\vx, z) = 0$ without regularity assumptions on $\phi$. -/
theorem solvesTIEAt_iff_harmonic_of_const_intensity (k c : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (fun _ _ ↦ c) φ x z ↔ c * Δ (fun y ↦ φ y z) x = 0 := by
  rw [solvesTIEAt_iff, derivZ_apply, deriv_const, mul_zero]
  have hfun : (fun y ↦ c • ∇ (fun w ↦ φ w z) y) = c • ∇ (fun w ↦ φ w z) := rfl
  rw [divXY_def, hfun, fderiv_const_smul_field c, Pi.smul_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (c • (fderiv ℝ (∇ (fun w ↦ φ w z)) x : _ →ₗ[ℝ] _)) = 0 ↔ _
  rw [map_smul, smul_eq_mul, ← divXY_def, divXY_gradient_eq_laplacian_uncond]

/-- For any nonzero constant intensity $I \equiv c \neq 0$, the TIE holds at $(x, z)$ iff the phase
is transversely harmonic: $\Delta_{\vx} \phi(\vx, z) = 0$. -/
theorem solvesTIEAt_iff_harmonic_of_const_intensity_ne_zero {k c : ℝ} (hc : c ≠ 0)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (fun _ _ ↦ c) φ x z ↔ Δ (fun y ↦ φ y z) x = 0 := by
  rw [solvesTIEAt_iff_harmonic_of_const_intensity, mul_eq_zero, or_iff_right hc]

/-- The plane wave phase `planeWavePhase ξ` is transversely harmonic everywhere. -/
theorem planeWavePhase_harmonic (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    Δ (fun y ↦ planeWavePhase ξ y z) x = 0 := by
  simpa [planeWavePhase_def] using laplacian_inner_add ξ x ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z)

/-- The plane wave phase satisfies the TIE for every constant intensity $I \equiv c$ and every
wavenumber $k$. -/
theorem planeWavePhase_solvesTIE (k c : ℝ) (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (fun _ _ ↦ c) (planeWavePhase ξ) x z := by
  rw [solvesTIEAt_iff_harmonic_of_const_intensity, planeWavePhase_harmonic, mul_zero]

/-- The plane wave phase satisfies the TPE at wavenumber $k = 1$ for every constant intensity
$I \equiv c$. -/
theorem planeWavePhase_solvesTPE (c : ℝ) (ξ x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt 1 (fun _ _ ↦ c) (planeWavePhase ξ) x z := by
  have hdz : derivZ (planeWavePhase ξ) x z = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
    rw [derivZ_apply]
    have hfun : planeWavePhase ξ x = fun s ↦ ⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s := rfl
    have h : HasDerivAt (fun s : ℝ ↦ ⟪x, ξ⟫_ℝ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * s)
        ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) z := by
      simpa using ((hasDerivAt_id z).const_mul ((1 / 2 : ℝ) * ‖ξ‖ ^ 2)).const_add ⟪x, ξ⟫_ℝ
    rw [hfun]
    exact h.deriv
  have hgrad : ∇ (fun y ↦ planeWavePhase ξ y z) x = ξ := by
    simpa [planeWavePhase_def] using gradient_inner_add ξ x ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * z)
  have hI : intensityHat (fun _ _ ↦ c) x z = 0 := by
    rw [intensityHat_def, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_div]
  rw [solvesTPEAt_iff, hdz, hgrad, hI]
  ring

/-- For $\vek{\xi} = (1, 1)^T$, the ground-truth plane wave phase $\phi(\vx, 0) = x_0 + x_1$ does
not vanish on $\Gamma_0$ (e.g. at $(1, 0, 0) \in \Gamma_0$), so homogeneous Dirichlet boundary data
$\phi|_{\Gamma_0} = 0$ fails to recover the ground-truth phase. -/
theorem planeWavePhase_ne_zero_on_gammaSlice_zero :
    let ξ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    (x₁, (0 : ℝ)) ∈ gammaSlice 0 ∧ planeWavePhase ξ x₁ 0 = 1 := by
  intro ξ x₁
  have hx₁_sq : x₁ ∈ unitSquare := by
    rw [unitSquare_def]
    intro i; fin_cases i <;> simp [x₁]
  have hx₁_front : x₁ ∈ frontier unitSquare := by
    refine ⟨subset_closure hx₁_sq, ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₁ hint
    let y : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 + ε / 2, 0]
    have hy_dist : dist y x₁ < ε := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hy0' : y 0 = 1 + ε / 2 := rfl
      have hy1' : y 1 = 0 := rfl
      have hx0' : x₁ 0 = 1 := rfl
      have hx1' : x₁ 1 = 0 := rfl
      rw [hy0', hy1', hx0', hx1']
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [abs_of_pos (by positivity), Real.sqrt_sq (by positivity)]
      linarith
    have hy_mem := hball hy_dist
    have hy0 : y 0 ∈ Set.Icc (0 : ℝ) 1 := (interior_subset hy_mem) 0
    change 1 + ε / 2 ∈ Set.Icc (0 : ℝ) 1 at hy0
    rcases hy0 with ⟨_, hy0_le⟩
    linarith
  refine ⟨⟨hx₁_front, rfl⟩, ?_⟩
  rw [planeWavePhase_at_zero, PiLp.inner_apply, Fin.sum_univ_two]
  simp [x₁, ξ]

/-- For $\vek{\xi} = (1, 1)^T$, the floor boundary condition $\phi|_{\Gamma_0} =
\lfloor 10 x_0 \rfloor$ disagrees with the ground-truth plane wave phase at $(0, 1, 0) \in
\Gamma_0$ ($0 \neq 1$). -/
theorem planeWavePhase_ne_floor_boundary_on_gammaSlice_zero :
    let ξ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    (x₂, (0 : ℝ)) ∈ gammaSlice 0 ∧
      planeWavePhase ξ x₂ 0 ≠ (⌊10 * x₂ 0⌋ : ℝ) := by
  intro ξ x₂
  have hx₂_sq : x₂ ∈ unitSquare := by
    rw [unitSquare_def]
    intro i; fin_cases i <;> simp [x₂]
  have hx₂_front : x₂ ∈ frontier unitSquare := by
    refine ⟨subset_closure hx₂_sq, ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₂ hint
    let y : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-ε / 2, 1]
    have hy_dist : dist y x₂ < ε := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hy0' : y 0 = -ε / 2 := rfl
      have hy1' : y 1 = 1 := rfl
      have hx0' : x₂ 0 = 0 := rfl
      have hx1' : x₂ 1 = 1 := rfl
      rw [hy0', hy1', hx0', hx1']
      simp only [Real.dist_eq, sub_zero, sub_self, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [abs_of_neg (by linarith), Real.sqrt_sq (by linarith)]
      linarith
    have hy_mem := hball hy_dist
    have hy0 : y 0 ∈ Set.Icc (0 : ℝ) 1 := (interior_subset hy_mem) 0
    change -ε / 2 ∈ Set.Icc (0 : ℝ) 1 at hy0
    rcases hy0 with ⟨hy0_ge, _⟩
    linarith
  refine ⟨⟨hx₂_front, rfl⟩, ?_⟩
  rw [planeWavePhase_at_zero, PiLp.inner_apply, Fin.sum_univ_two]
  simp [x₂, ξ]

end PlaneWave

end Papers.arxiv_2406_14143
