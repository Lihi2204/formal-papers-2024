module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Harder, Feliks Nüske, Friedrich M.
   Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, "Group-Convolutional Extended
   Dynamic Mode Decomposition", arXiv:2411.00905v3, https://arxiv.org/abs/2411.00905, DOI:
   https://doi.org/10.1016/j.physd.2025.134725. Original paper copyright (c) 2024-2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00905.EquivariantEDMD
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient

/-!
# Euclidean-Group PDE Equivariance, Spiraling Waves, and Koopman Eigenfunction Residuals

Formalization of the Euclidean-equivariant partial differential equation examples and the
Koopman eigenfunction residual metric in Harder, Nüske, Philipp, Schaller, Worthmann, and Peitz,
*Group-Convolutional Extended Dynamic Mode Decomposition* (`arXiv:2411.00905v3`):

- the left action of the Euclidean rigid-motion group `E ≃ᵃⁱ[ℝ] E` (shifts, rotations, and
  reflections) on scalar and vector spatial fields `E → F`, together with its commutation laws
  with the Fréchet derivative, gradient, Laplacian, and biharmonic operator;
- the coordinate-free Kuramoto–Sivashinsky equation (`\label{eq:ks}` in `\label{sec:preliminaries}`
  and `\label{sec:experiments}`), its Euclidean-group equivariance, invariance of classical
  solutions under spatial shifts, rotations, and reflections, time-step propagation symmetry, and
  a concrete non-trivial classical drift solution;
- the two-component `λ`-`ω` spiraling wave reaction-diffusion system (`\label{sec:experiments}`),
  its Euclidean-group equivariance, solution symmetry, and explicit non-trivial periodic
  limit-cycle solution;
- the squared relative residual `SRR_eig(λ, f)` (`\label{eq:error-eigenfunctions}` in
  `\label{sec:experiments}`), its non-negativity, complex projectivity invariance, exact `L²(P)`
  Koopman-eigenpair characterization, connection to EDMD eigenfunction surrogates, and empirical
  finite-sample test-measure formula.

## Main declarations

1. **Euclidean rigid-motion group action on spatial fields**:
   `euclideanFieldAct`, `euclideanFieldMulAction`,
   `euclideanFieldAct_vaddConst_apply`,
   `euclideanFieldAct_toAffineIsometryEquiv_apply`,
   `ContDiff.euclideanFieldAct`, `contDiff_euclideanFieldAct_iff`,
   `fderiv_euclideanFieldAct`, `norm_fderiv_euclideanFieldAct`,
   `gradient_euclideanFieldAct`, `norm_gradient_euclideanFieldAct`,
   `laplacian_euclideanFieldAct`, and `biharmonic_euclideanFieldAct`.
2. **Coordinate-free Kuramoto–Sivashinsky PDE and Euclidean equivariance**:
   `kuramotoSivashinskyOp`, `kuramotoSivashinskyOp_eq_fderiv`,
   `kuramotoSivashinskyOp_euclideanFieldAct`,
   `kuramotoSivashinskyOp_isLeftEquivariant`,
   `IsKuramotoSivashinskySolution`,
   `isKuramotoSivashinskySolution_euclideanFieldAct_iff`,
   `IsKuramotoSivashinskySolution.timeShift`,
   `IsKuramotoSivashinskySolution.euclideanFieldAct_timeStep`,
   `kuramotoSivashinskyLinearDrift`,
   `isKuramotoSivashinskySolution_linearDrift`, and
   `kuramotoSivashinskyLinearDrift_zero_ne_one`.
3. **Two-component `λ`-`ω` spiraling wave PDE system and periodic limit cycle**:
   `spiralWaveOp`, `spiralWaveOp_euclideanFieldAct`,
   `spiralWaveOp_isLeftEquivariant`, `IsSpiralWaveSolution`,
   `isSpiralWaveSolution_euclideanFieldAct_iff`,
   `IsSpiralWaveSolution.timeShift`, `spiralWaveLimitCycle`,
   `spiralWaveLimitCycle_norm_sq`, `spiralWaveLimitCycle_periodic`,
   `isSpiralWaveSolution_spiralWaveLimitCycle`,
   `isSpiralWaveSolution_spiralWaveLimitCycle_fin2`, and
   `spiralWaveLimitCycle_zero_ne_pi_div_three`.
4. **Squared relative residual `SRR_eig` and empirical test-sample evaluation**:
   `eigRelResidualSq`, `srrEigPercent`, `eigRelResidualSq_nonneg`,
   `srrEigPercent_nonneg`, `eigRelResidualSq_smul`,
   `srrEigPercent_smul`, `eigRelResidualSq_eq_zero_iff`,
   `srrEigPercent_eq_zero_iff`, `eigRelResidualSq_of_vecMul_eq_smul`,
   `empiricalMeasure`, `isProbabilityMeasure_empiricalMeasure`,
   `integral_empiricalMeasure`, `eigRelResidualSq_empiricalMeasure`, and
   `srrEigPercent_empiricalMeasure`.

## Source correspondence

- `convolutional_edmd.tex` (`arXiv:2411.00905v3`):
  - `\label{eq:ks}` & Euclidean-group PDE symmetry in `\label{sec:preliminaries}`:
    `euclideanFieldAct`, `euclideanFieldMulAction`,
    `norm_gradient_euclideanFieldAct`, `laplacian_euclideanFieldAct`,
    `biharmonic_euclideanFieldAct`, `kuramotoSivashinskyOp`,
    `kuramotoSivashinskyOp_euclideanFieldAct`,
    `kuramotoSivashinskyOp_isLeftEquivariant`,
    `IsKuramotoSivashinskySolution`,
    `isKuramotoSivashinskySolution_euclideanFieldAct_iff`,
    `IsKuramotoSivashinskySolution.euclideanFieldAct_timeStep`,
    `kuramotoSivashinskyLinearDrift`,
    `isKuramotoSivashinskySolution_linearDrift`.
  - `\label{sec:experiments}` (`λ`-`ω` spiraling wave system & spatial shift equivariance):
    `euclideanFieldAct_vaddConst_apply`, `spiralWaveOp`,
    `spiralWaveOp_euclideanFieldAct`, `spiralWaveOp_isLeftEquivariant`,
    `IsSpiralWaveSolution`, `isSpiralWaveSolution_euclideanFieldAct_iff`,
    `spiralWaveLimitCycle`, `spiralWaveLimitCycle_norm_sq`,
    `spiralWaveLimitCycle_periodic`,
    `isSpiralWaveSolution_spiralWaveLimitCycle`.
  - `\label{eq:error-eigenfunctions}` (squared relative residual `SRR_eig`):
    `eigRelResidualSq`, `srrEigPercent`, `eigRelResidualSq_nonneg`,
    `srrEigPercent_nonneg`, `eigRelResidualSq_smul`,
    `srrEigPercent_smul`, `eigRelResidualSq_eq_zero_iff`,
    `srrEigPercent_eq_zero_iff`, `eigRelResidualSq_of_vecMul_eq_smul`,
    `empiricalMeasure`, `eigRelResidualSq_empiricalMeasure`,
    `srrEigPercent_empiricalMeasure`.

-/

@[expose] public section

open InnerProductSpace Laplacian
open scoped BigOperators ENNReal Gradient Matrix

namespace Papers.arxiv_2411_00905

/-! ### 1. Euclidean rigid-motion group action on spatial fields -/

section EuclideanFieldAction
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left action `(e · y)(x) := y(e⁻¹ x)` of the Euclidean rigid-motion group `E ≃ᵃⁱ[ℝ] E`
(spatial translations, rotations, and reflections) on fields `E → F`. -/
noncomputable def euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) : E → F :=
  fun x ↦ y (e.symm x)

theorem euclideanFieldAct_def (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    euclideanFieldAct e y = fun x ↦ y (e.symm x) := rfl

@[simp, grind =]
theorem euclideanFieldAct_apply (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) (x : E) :
    euclideanFieldAct e y x = y (e.symm x) := rfl

@[simp, grind =]
theorem euclideanFieldAct_one (y : E → F) :
    euclideanFieldAct (1 : E ≃ᵃⁱ[ℝ] E) y = y := by
  ext x
  rfl

@[simp, grind =]
theorem euclideanFieldAct_mul (e₁ e₂ : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    euclideanFieldAct (e₁ * e₂) y = euclideanFieldAct e₁ (euclideanFieldAct e₂ y) := by
  ext x
  rfl

@[simp]
theorem euclideanFieldAct_inv_self (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    euclideanFieldAct e⁻¹ (euclideanFieldAct e y) = y := by
  rw [← euclideanFieldAct_mul, inv_mul_cancel, euclideanFieldAct_one]

@[simp]
theorem euclideanFieldAct_self_inv (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    euclideanFieldAct e (euclideanFieldAct e⁻¹ y) = y := by
  rw [← euclideanFieldAct_mul, mul_inv_cancel, euclideanFieldAct_one]

/-- Bundled left `MulAction` of the Euclidean group `E ≃ᵃⁱ[ℝ] E` on fields `E → F`. -/
@[instance_reducible]
noncomputable def euclideanFieldMulAction : MulAction (E ≃ᵃⁱ[ℝ] E) (E → F) where
  smul := euclideanFieldAct
  one_smul := euclideanFieldAct_one
  mul_smul := euclideanFieldAct_mul

/-- Pure spatial translation `AffineIsometryEquiv.vaddConst ℝ a` acts on `y : E → F` by shifting
coordinates via `(a + y)(x) = y(x - a)`. -/
@[simp, grind =]
theorem euclideanFieldAct_vaddConst_apply (a : E) (y : E → F) (x : E) :
    euclideanFieldAct (AffineIsometryEquiv.vaddConst ℝ a) y x = y (x - a) := by
  simp [euclideanFieldAct_apply, vsub_eq_sub]

/-- Orthogonal linear isometries `l : E ≃ₗᵢ[ℝ] E` (rotations and reflections fixing the origin)
act on `y : E → F` via `(l · y)(x) = y(l⁻¹ x)`. -/
theorem euclideanFieldAct_toAffineIsometryEquiv_apply (l : E ≃ₗᵢ[ℝ] E) (y : E → F) (x : E) :
    euclideanFieldAct l.toAffineIsometryEquiv y x = y (l.symm x) := rfl

/-- Central spatial reflection `x ↦ -x` acts on `y : E → F` via `x ↦ y(-x)`. -/
theorem euclideanFieldAct_neg_apply (y : E → F) (x : E) :
    euclideanFieldAct (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv y x = y (-x) := rfl

attribute [local instance] euclideanFieldMulAction in
/-- If a flow `Φ : (E → F) → (E → F)` is equivariant with respect to `euclideanFieldMulAction`,
then its scalar Koopman operator `koopmanScalar Φ` commutes with `obsLeftAct` for every rigid
motion `e : E ≃ᵃⁱ[ℝ] E`. -/
theorem koopmanScalar_euclideanFieldAct {R : Type*} {Φ : (E → F) → (E → F)}
    (hΦ : ∀ (e : E ≃ᵃⁱ[ℝ] E) (y : E → F), Φ (euclideanFieldAct e y) = euclideanFieldAct e (Φ y))
    (e : E ≃ᵃⁱ[ℝ] E) (f : (E → F) → R) :
    koopmanScalar Φ (obsLeftAct e f) = obsLeftAct e (koopmanScalar Φ f) :=
  koopmanScalar_obsLeftAct hΦ e f
end EuclideanFieldAction

section EuclideanFieldCalculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Acting on a `C^n` spatial field `y : E → F` by a Euclidean rigid motion `e : E ≃ᵃⁱ[ℝ] E`
preserves `ContDiff ℝ n` regularity. -/
theorem ContDiff.euclideanFieldAct {n : WithTop ℕ∞} {y : E → F}
    (hy : ContDiff ℝ n y) (e : E ≃ᵃⁱ[ℝ] E) :
    ContDiff ℝ n (euclideanFieldAct e y) :=
  hy.comp e.symm.toAffineIsometry.toContinuousAffineMap.contDiff

/-- `ContDiff ℝ n` regularity of `y : E → F` is invariant under `euclideanFieldAct e`. -/
@[simp]
theorem contDiff_euclideanFieldAct_iff (e : E ≃ᵃⁱ[ℝ] E) {n : WithTop ℕ∞} {y : E → F} :
    ContDiff ℝ n (euclideanFieldAct e y) ↔ ContDiff ℝ n y :=
  ⟨fun h ↦ by simpa using ContDiff.euclideanFieldAct h e⁻¹, fun h ↦ ContDiff.euclideanFieldAct h e⟩

private lemma opNorm_comp_linearIsometryEquiv (L : E →L[ℝ] F) (U : E ≃ₗᵢ[ℝ] E) :
    ‖L.comp (U.toContinuousLinearEquiv : E →L[ℝ] E)‖ = ‖L‖ := by
  have hle : ∀ (M : E →L[ℝ] F) (V : E ≃ₗᵢ[ℝ] E),
      ‖M.comp (V.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤ ‖M‖ := fun M V ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ by
      simpa [V.norm_map] using M.le_opNorm (V v)
  refine le_antisymm (hle L U) ?_
  have hinv : L = (L.comp (U.toContinuousLinearEquiv : E →L[ℝ] E)).comp
      (U.symm.toContinuousLinearEquiv : E →L[ℝ] E) := by
    ext v
    simp
  calc
    ‖L‖ = ‖(L.comp (U.toContinuousLinearEquiv : E →L[ℝ] E)).comp
        (U.symm.toContinuousLinearEquiv : E →L[ℝ] E)‖ := congrArg norm hinv
    _ ≤ ‖L.comp (U.toContinuousLinearEquiv : E →L[ℝ] E)‖ := hle _ U.symm

/-- Chain-rule transformation of the Fréchet derivative under `euclideanFieldAct e`, holding
unconditionally with no differentiability hypothesis on `y`. -/
theorem fderiv_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) (x : E) :
    fderiv ℝ (euclideanFieldAct e y) x =
      (fderiv ℝ y (e.symm x)).comp
        (e.symm.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E) := by
  have hdecomp : euclideanFieldAct e y =
      (fun z ↦ y (z + e.symm 0)) ∘ e.symm.linearIsometryEquiv.toContinuousLinearEquiv := by
    ext z
    have hz : e.symm z = e.symm.linearIsometryEquiv z + e.symm 0 := by
      simpa using e.symm.map_vadd (0 : E) z
    simp [euclideanFieldAct_apply, hz]
  have hx : e.symm.linearIsometryEquiv x + e.symm 0 = e.symm x := by
    simpa using (e.symm.map_vadd (0 : E) x).symm
  rw [hdecomp, ContinuousLinearEquiv.comp_right_fderiv]
  simp [fderiv_comp_add_right, hx]

/-- The operator norm of `fderiv ℝ (euclideanFieldAct e y) x` equals `‖fderiv ℝ y (e.symm x)‖`
for every Euclidean transformation `e : E ≃ᵃⁱ[ℝ] E`, field `y : E → F`, and point `x : E`. -/
@[simp]
theorem norm_fderiv_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) (x : E) :
    ‖fderiv ℝ (euclideanFieldAct e y) x‖ = ‖fderiv ℝ y (e.symm x)‖ := by
  rw [fderiv_euclideanFieldAct, opNorm_comp_linearIsometryEquiv]
end EuclideanFieldCalculus

section EuclideanGradientAndLaplacian
/-- Under `euclideanFieldAct e`, the gradient of a scalar field `y : E → ℝ` rotates/reflects by
`e.linearIsometryEquiv` at the preimage point `e.symm x`. -/
theorem gradient_euclideanFieldAct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : E ≃ᵃⁱ[ℝ] E) (y : E → ℝ) (x : E) :
    gradient (euclideanFieldAct e y) x = e.linearIsometryEquiv (gradient y (e.symm x)) := by
  have hdecomp : euclideanFieldAct e y =
      (fun z ↦ y (z + e.symm 0)) ∘ e.symm.linearIsometryEquiv := by
    ext z
    have hz : e.symm z = e.symm.linearIsometryEquiv z + e.symm 0 := by
      simpa using e.symm.map_vadd (0 : E) z
    simp [euclideanFieldAct_apply, hz]
  have htrans : ∀ w : E, gradient (fun z ↦ y (z + e.symm 0)) w = gradient y (w + e.symm 0) := by
    intro w
    apply (InnerProductSpace.toDual ℝ E).injective
    simp [fderiv_comp_add_right]
  have hx : e.symm.linearIsometryEquiv x + e.symm 0 = e.symm x := by
    simpa using (e.symm.map_vadd (0 : E) x).symm
  have hlin : e.symm.linearIsometryEquiv.symm = e.linearIsometryEquiv := by
    ext v
    refine e.symm.linearIsometryEquiv.symm_apply_eq.mpr ?_
    have h1 : e (v +ᵥ (0 : E)) = e.linearIsometryEquiv v +ᵥ e 0 := e.map_vadd 0 v
    have h2 : e.symm (e.linearIsometryEquiv v +ᵥ e 0) =
        e.symm.linearIsometryEquiv (e.linearIsometryEquiv v) +ᵥ e.symm (e 0) :=
      e.symm.map_vadd (e 0) (e.linearIsometryEquiv v)
    rw [← h1, e.symm_apply_apply, e.symm_apply_apply] at h2
    simpa using h2
  rw [hdecomp, TauCeti.gradient_comp_linearIsometryEquiv_right, htrans, hx, hlin]

/-- The Euclidean norm of the gradient transforms covariantly under `euclideanFieldAct e`:
`‖∇(e · y)(x)‖ = ‖(∇ y)(e⁻¹ x)‖`. -/
@[simp]
theorem norm_gradient_euclideanFieldAct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (e : E ≃ᵃⁱ[ℝ] E) (y : E → ℝ) (x : E) :
    ‖gradient (euclideanFieldAct e y) x‖ = ‖gradient y (e.symm x)‖ := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv,
    norm_fderiv_euclideanFieldAct]

section LaplacianEquivariance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplace operator `laplacian` commutes with every Euclidean rigid motion `e : E ≃ᵃⁱ[ℝ] E`
acting via `euclideanFieldAct`. -/
theorem laplacian_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    laplacian (euclideanFieldAct e y) = euclideanFieldAct e (laplacian y) :=
  TauCeti.laplacian_comp_affineIsometryEquiv_right e.symm y

/-- The biharmonic operator `laplacian ∘ laplacian` (`Δ²`) commutes with every Euclidean rigid
motion `e : E ≃ᵃⁱ[ℝ] E` acting via `euclideanFieldAct`. -/
theorem biharmonic_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → F) :
    laplacian (laplacian (euclideanFieldAct e y)) =
      euclideanFieldAct e (laplacian (laplacian y)) := by
  rw [laplacian_euclideanFieldAct, laplacian_euclideanFieldAct]

attribute [local instance] euclideanFieldMulAction in
/-- Left `E ≃ᵃⁱ[ℝ] E`-equivariance of `laplacian` on `E → F`. -/
theorem laplacian_isLeftEquivariant :
    IsLeftEquivariant (E ≃ᵃⁱ[ℝ] E) (laplacian : (E → F) → (E → F)) :=
  isLeftEquivariant_iff.mpr laplacian_euclideanFieldAct
end LaplacianEquivariance
end EuclideanGradientAndLaplacian

/-! ### 2. Coordinate-free Kuramoto–Sivashinsky PDE and Euclidean equivariance -/

section KuramotoSivashinsky
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate-free spatial Kuramoto–Sivashinsky differential operator
`𝒩(y) = -Δ y - Δ² y - (1 / 2) ‖∇ y‖²` on scalar fields `y : E → ℝ` (`\label{eq:ks}`). -/
noncomputable def kuramotoSivashinskyOp (y : E → ℝ) : E → ℝ :=
  fun x ↦ -laplacian y x - laplacian (laplacian y) x - (1 / 2 : ℝ) * ‖gradient y x‖ ^ 2

theorem kuramotoSivashinskyOp_def (y : E → ℝ) :
    kuramotoSivashinskyOp y =
      fun x ↦ -laplacian y x - laplacian (laplacian y) x - (1 / 2 : ℝ) * ‖gradient y x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem kuramotoSivashinskyOp_apply (y : E → ℝ) (x : E) :
    kuramotoSivashinskyOp y x =
      -laplacian y x - laplacian (laplacian y) x - (1 / 2 : ℝ) * ‖gradient y x‖ ^ 2 := rfl

/-- Formulation of `kuramotoSivashinskyOp` using the Fréchet derivative norm `‖fderiv ℝ y x‖`. -/
theorem kuramotoSivashinskyOp_eq_fderiv (y : E → ℝ) (x : E) :
    kuramotoSivashinskyOp y x =
      -laplacian y x - laplacian (laplacian y) x - (1 / 2 : ℝ) * ‖fderiv ℝ y x‖ ^ 2 := by
  rw [kuramotoSivashinskyOp_apply, TauCeti.norm_gradient_eq_norm_fderiv]

private lemma laplacian_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    laplacian (fun _ : E ↦ c) = 0 := by
  ext x
  simp [TauCeti.laplacian_eq_traceL]

/-- Spatially constant scalar fields are equilibria of `kuramotoSivashinskyOp`. -/
@[simp]
theorem kuramotoSivashinskyOp_const (c : ℝ) :
    kuramotoSivashinskyOp (fun _ : E ↦ c) = 0 := by
  ext x
  have h0 : laplacian (fun _ : E ↦ c) = fun _ : E ↦ (0 : ℝ) := laplacian_const c
  have h00 : laplacian (fun _ : E ↦ (0 : ℝ)) = fun _ : E ↦ (0 : ℝ) := laplacian_const 0
  simp [kuramotoSivashinskyOp_apply, h0, h00]

/-- Euclidean-group equivariance of the Kuramoto–Sivashinsky operator: shifting, rotating, or
reflecting `y` and applying `kuramotoSivashinskyOp` yields the same field as shifting, rotating,
or reflecting `kuramotoSivashinskyOp y`. -/
theorem kuramotoSivashinskyOp_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → ℝ) :
    kuramotoSivashinskyOp (euclideanFieldAct e y) =
      euclideanFieldAct e (kuramotoSivashinskyOp y) := by
  ext x
  simp only [kuramotoSivashinskyOp_apply, euclideanFieldAct_apply, laplacian_euclideanFieldAct,
    norm_gradient_euclideanFieldAct]

attribute [local instance] euclideanFieldMulAction in
/-- Bundled `IsLeftEquivariant` statement for `kuramotoSivashinskyOp` under the Euclidean group
`E ≃ᵃⁱ[ℝ] E`. -/
theorem kuramotoSivashinskyOp_isLeftEquivariant :
    IsLeftEquivariant (E ≃ᵃⁱ[ℝ] E) (kuramotoSivashinskyOp (E := E)) :=
  isLeftEquivariant_iff.mpr kuramotoSivashinskyOp_euclideanFieldAct

/-- Classical `C⁴`-in-space, time-differentiable solution `y : ℝ → E → ℝ` of the coordinate-free
Kuramoto–Sivashinsky equation `∂_t y(t, x) = 𝒩(y(t))(x)` (`\label{eq:ks}`). -/
def IsKuramotoSivashinskySolution (y : ℝ → E → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 4 (y t)) ∧
    (∀ x : E, Differentiable ℝ fun t ↦ y t x) ∧
    ∀ (t : ℝ) (x : E), deriv (fun s ↦ y s x) t = kuramotoSivashinskyOp (y t) x

theorem isKuramotoSivashinskySolution_def (y : ℝ → E → ℝ) :
    IsKuramotoSivashinskySolution y ↔
      (∀ t : ℝ, ContDiff ℝ 4 (y t)) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ y t x) ∧
        ∀ (t : ℝ) (x : E), deriv (fun s ↦ y s x) t = kuramotoSivashinskyOp (y t) x := Iff.rfl

@[simp, grind =]
theorem isKuramotoSivashinskySolution_iff {y : ℝ → E → ℝ} :
    IsKuramotoSivashinskySolution y ↔
      (∀ t : ℝ, ContDiff ℝ 4 (y t)) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ y t x) ∧
        ∀ (t : ℝ) (x : E), deriv (fun s ↦ y s x) t = kuramotoSivashinskyOp (y t) x := Iff.rfl

/-- Applying any Euclidean rigid motion `e : E ≃ᵃⁱ[ℝ] E` (shift, rotation, or reflection) to a
classical Kuramoto–Sivashinsky solution produces a classical Kuramoto–Sivashinsky solution. -/
theorem IsKuramotoSivashinskySolution.euclideanFieldAct {y : ℝ → E → ℝ}
    (hy : IsKuramotoSivashinskySolution y) (e : E ≃ᵃⁱ[ℝ] E) :
    IsKuramotoSivashinskySolution
      (fun t ↦ Papers.arxiv_2411_00905.euclideanFieldAct e (y t)) := by
  refine ⟨fun t ↦ ContDiff.euclideanFieldAct (hy.1 t) e, fun x ↦ hy.2.1 (e.symm x), fun t x ↦ ?_⟩
  have hop := congrFun (kuramotoSivashinskyOp_euclideanFieldAct e (y t)) x
  rw [hop, euclideanFieldAct_apply]
  exact hy.2.2 t (e.symm x)

/-- Exact invariance of classical Kuramoto–Sivashinsky solutions under the Euclidean group
`E ≃ᵃⁱ[ℝ] E`. -/
theorem isKuramotoSivashinskySolution_euclideanFieldAct_iff
    (e : E ≃ᵃⁱ[ℝ] E) (y : ℝ → E → ℝ) :
    IsKuramotoSivashinskySolution (fun t ↦ euclideanFieldAct e (y t)) ↔
      IsKuramotoSivashinskySolution y :=
  ⟨fun h ↦ by simpa using h.euclideanFieldAct e⁻¹, fun h ↦ h.euclideanFieldAct e⟩

/-- Autonomous time-translation invariance of classical Kuramoto–Sivashinsky solutions. -/
theorem IsKuramotoSivashinskySolution.timeShift {y : ℝ → E → ℝ}
    (hy : IsKuramotoSivashinskySolution y) (δ : ℝ) :
    IsKuramotoSivashinskySolution (fun t ↦ y (t + δ)) := by
  refine ⟨fun t ↦ hy.1 (t + δ), fun x ↦ (hy.2.1 x).comp (differentiable_id.add_const δ),
    fun t x ↦ ?_⟩
  rw [deriv_comp_add_const (fun s ↦ y s x) δ, hy.2.2 (t + δ) x]

/-- Time-step propagation symmetry: for any classical Kuramoto–Sivashinsky solution `y`, rigid
motion `e : E ≃ᵃⁱ[ℝ] E`, and step `δ : ℝ`, advancing the `e`-transformed solution from time `t` by
`δ` produces a classical solution agreeing with `euclideanFieldAct e (y (t + δ))`. -/
theorem IsKuramotoSivashinskySolution.euclideanFieldAct_timeStep {y : ℝ → E → ℝ}
    (hy : IsKuramotoSivashinskySolution y) (e : E ≃ᵃⁱ[ℝ] E) (δ : ℝ) :
    IsKuramotoSivashinskySolution
      (fun t ↦ Papers.arxiv_2411_00905.euclideanFieldAct e (y (t + δ))) ∧
      ∀ t : ℝ, (fun s ↦ Papers.arxiv_2411_00905.euclideanFieldAct e (y s)) (t + δ) =
        Papers.arxiv_2411_00905.euclideanFieldAct e (y (t + δ)) :=
  ⟨(hy.timeShift δ).euclideanFieldAct e, fun _ ↦ rfl⟩
end KuramotoSivashinsky

section KuramotoSivashinskyLinearDrift
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatially linear drift profile `y(t, x) = ⟪v, x⟫ - (1 / 2) ‖v‖² t` solving the coordinate-free
Kuramoto–Sivashinsky equation on `E`. -/
noncomputable def kuramotoSivashinskyLinearDrift (v : E) (t : ℝ) (x : E) : ℝ :=
  inner ℝ v x - (1 / 2 : ℝ) * ‖v‖ ^ 2 * t

theorem kuramotoSivashinskyLinearDrift_def (v : E) (t : ℝ) (x : E) :
    kuramotoSivashinskyLinearDrift v t x = inner ℝ v x - (1 / 2 : ℝ) * ‖v‖ ^ 2 * t := rfl

@[simp, grind =]
theorem kuramotoSivashinskyLinearDrift_apply (v : E) (t : ℝ) (x : E) :
    kuramotoSivashinskyLinearDrift v t x = inner ℝ v x - (1 / 2 : ℝ) * ‖v‖ ^ 2 * t := rfl

/-- For any nonzero vector `v ≠ 0`, `kuramotoSivashinskyLinearDrift v` evolves non-trivially in
time (`y 0 ≠ y 1`) and varies non-trivially in space (`y 0 0 ≠ y 0 v`). -/
theorem kuramotoSivashinskyLinearDrift_zero_ne_one {v : E} (hv : v ≠ 0) :
    kuramotoSivashinskyLinearDrift v 0 ≠ kuramotoSivashinskyLinearDrift v 1 ∧
      kuramotoSivashinskyLinearDrift v 0 0 ≠ kuramotoSivashinskyLinearDrift v 0 v := by
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have h0 := congrFun hEq 0
    simp only [kuramotoSivashinskyLinearDrift_apply, inner_zero_right, mul_zero, sub_zero,
      mul_one, zero_sub] at h0
    linarith
  · simp only [kuramotoSivashinskyLinearDrift_apply, inner_zero_right, real_inner_self_eq_norm_sq,
      mul_zero, sub_zero] at hEq
    linarith

/-- For every wavevector `v : E`, `kuramotoSivashinskyLinearDrift v` is a classical `C⁴` solution
of the Kuramoto–Sivashinsky equation. -/
theorem isKuramotoSivashinskySolution_linearDrift [FiniteDimensional ℝ E] (v : E) :
    IsKuramotoSivashinskySolution (kuramotoSivashinskyLinearDrift v) := by
  let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E v
  have hfun : ∀ t : ℝ, kuramotoSivashinskyLinearDrift v t =
      fun x : E ↦ L x - (1 / 2 : ℝ) * ‖v‖ ^ 2 * t := by
    intro t
    ext x
    simp [L, kuramotoSivashinskyLinearDrift_apply]
  refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [hfun t]
    exact L.contDiff.sub contDiff_const
  · exact differentiable_const _ |>.sub (differentiable_id.const_mul _)
  · have hfd : fderiv ℝ (kuramotoSivashinskyLinearDrift v t) = fun _ : E ↦ L := by
      ext z w
      rw [hfun t, fderiv_sub_const, L.fderiv]
    have hlap : laplacian (kuramotoSivashinskyLinearDrift v t) = 0 := by
      ext z
      rw [TauCeti.laplacian_eq_traceL, hfd]
      simp
    have hbih : laplacian (laplacian (kuramotoSivashinskyLinearDrift v t)) = 0 := by
      rw [hlap]
      exact laplacian_const 0
    have hgrad : gradient (kuramotoSivashinskyLinearDrift v t) x = v := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, hfd]
    have hdt : HasDerivAt (fun s ↦ kuramotoSivashinskyLinearDrift v s x)
        (-(((1 / 2 : ℝ) * ‖v‖ ^ 2) * 1)) t :=
      HasDerivAt.const_sub (inner ℝ v x)
        ((hasDerivAt_id' t).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2))
    rw [hdt.deriv, kuramotoSivashinskyOp_apply, hbih, hlap, hgrad]
    simp

/-- Concrete non-trivial classical Kuramoto–Sivashinsky solution on the two-dimensional Euclidean
plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_kuramotoSivashinskySolution_fin2 :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsKuramotoSivashinskySolution y ∧ y 0 ≠ y 1 ∧ y 0 0 ≠ y 0 (EuclideanSpace.single 0 1) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [v] at h0
  exact ⟨kuramotoSivashinskyLinearDrift v, isKuramotoSivashinskySolution_linearDrift v,
    (kuramotoSivashinskyLinearDrift_zero_ne_one hv).1,
    (kuramotoSivashinskyLinearDrift_zero_ne_one hv).2⟩
end KuramotoSivashinskyLinearDrift

/-! ### 3. Two-component `λ`-`ω` spiraling wave PDE system and periodic limit cycle -/

section SpiralWave
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial reaction-diffusion operator of the two-component `λ`-`ω` spiraling wave system
`∂_t u = (1 / 5) Δ u + 3 u + (v - u)(u² + v²)`,
`∂_t v = Δ v + 3 v - (u + v)(u² + v²)` with `y = (u, v)` (`\label{sec:experiments}`). -/
noncomputable def spiralWaveOp (y : E → ℝ × ℝ) : E → ℝ × ℝ :=
  fun x ↦
    let u := (y x).1
    let v := (y x).2
    ((1 / 5 : ℝ) * laplacian (Prod.fst ∘ y) x + 3 * u + (v - u) * (u ^ 2 + v ^ 2),
      laplacian (Prod.snd ∘ y) x + 3 * v - (u + v) * (u ^ 2 + v ^ 2))

theorem spiralWaveOp_def (y : E → ℝ × ℝ) :
    spiralWaveOp y = fun x ↦
      let u := (y x).1
      let v := (y x).2
      ((1 / 5 : ℝ) * laplacian (Prod.fst ∘ y) x + 3 * u + (v - u) * (u ^ 2 + v ^ 2),
        laplacian (Prod.snd ∘ y) x + 3 * v - (u + v) * (u ^ 2 + v ^ 2)) := rfl

@[simp, grind =]
theorem spiralWaveOp_apply (y : E → ℝ × ℝ) (x : E) :
    spiralWaveOp y x =
      ((1 / 5 : ℝ) * laplacian (Prod.fst ∘ y) x + 3 * (y x).1 +
          ((y x).2 - (y x).1) * ((y x).1 ^ 2 + (y x).2 ^ 2),
        laplacian (Prod.snd ∘ y) x + 3 * (y x).2 -
          ((y x).1 + (y x).2) * ((y x).1 ^ 2 + (y x).2 ^ 2)) := rfl

@[simp]
theorem spiralWaveOp_zero : spiralWaveOp (0 : E → ℝ × ℝ) = 0 := by
  ext x <;>
  · have h0 : laplacian (fun _ : E ↦ (0 : ℝ)) = 0 := by
      ext z
      simp [TauCeti.laplacian_eq_traceL]
    change _ = (0 : ℝ)
    simp [spiralWaveOp_apply, Function.comp_def, h0]

/-- Euclidean-group equivariance of `spiralWaveOp` under all spatial shifts, rotations, and
reflections `e : E ≃ᵃⁱ[ℝ] E`. -/
theorem spiralWaveOp_euclideanFieldAct (e : E ≃ᵃⁱ[ℝ] E) (y : E → ℝ × ℝ) :
    spiralWaveOp (euclideanFieldAct e y) = euclideanFieldAct e (spiralWaveOp y) := by
  have hfst : Prod.fst ∘ euclideanFieldAct e y = euclideanFieldAct e (Prod.fst ∘ y) := rfl
  have hsnd : Prod.snd ∘ euclideanFieldAct e y = euclideanFieldAct e (Prod.snd ∘ y) := rfl
  ext x <;> simp [spiralWaveOp_apply, hfst, hsnd, laplacian_euclideanFieldAct]

attribute [local instance] euclideanFieldMulAction in
/-- Bundled `IsLeftEquivariant` statement for `spiralWaveOp` under `E ≃ᵃⁱ[ℝ] E`. -/
theorem spiralWaveOp_isLeftEquivariant :
    IsLeftEquivariant (E ≃ᵃⁱ[ℝ] E) (spiralWaveOp (E := E)) :=
  isLeftEquivariant_iff.mpr spiralWaveOp_euclideanFieldAct

/-- Classical `C²`-in-space, time-differentiable solution `y = (u, v) : ℝ → E → ℝ × ℝ` of the
two-component `λ`-`ω` spiraling wave system. -/
def IsSpiralWaveSolution (y : ℝ → E → ℝ × ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (y t)) ∧
    (∀ x : E, Differentiable ℝ fun t ↦ (y t x).1) ∧
    (∀ x : E, Differentiable ℝ fun t ↦ (y t x).2) ∧
    ∀ (t : ℝ) (x : E),
      (deriv (fun s ↦ (y s x).1) t, deriv (fun s ↦ (y s x).2) t) = spiralWaveOp (y t) x

theorem isSpiralWaveSolution_def (y : ℝ → E → ℝ × ℝ) :
    IsSpiralWaveSolution y ↔
      (∀ t : ℝ, ContDiff ℝ 2 (y t)) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ (y t x).1) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ (y t x).2) ∧
        ∀ (t : ℝ) (x : E),
          (deriv (fun s ↦ (y s x).1) t, deriv (fun s ↦ (y s x).2) t) = spiralWaveOp (y t) x :=
  Iff.rfl

@[simp, grind =]
theorem isSpiralWaveSolution_iff {y : ℝ → E → ℝ × ℝ} :
    IsSpiralWaveSolution y ↔
      (∀ t : ℝ, ContDiff ℝ 2 (y t)) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ (y t x).1) ∧
        (∀ x : E, Differentiable ℝ fun t ↦ (y t x).2) ∧
        ∀ (t : ℝ) (x : E),
          (deriv (fun s ↦ (y s x).1) t, deriv (fun s ↦ (y s x).2) t) = spiralWaveOp (y t) x :=
  Iff.rfl

/-- Applying any Euclidean rigid motion `e : E ≃ᵃⁱ[ℝ] E` preserves classical solutions of the
`λ`-`ω` spiraling wave system. -/
theorem IsSpiralWaveSolution.euclideanFieldAct {y : ℝ → E → ℝ × ℝ}
    (hy : IsSpiralWaveSolution y) (e : E ≃ᵃⁱ[ℝ] E) :
    IsSpiralWaveSolution (fun t ↦ Papers.arxiv_2411_00905.euclideanFieldAct e (y t)) := by
  refine ⟨fun t ↦ ContDiff.euclideanFieldAct (hy.1 t) e, fun x ↦ hy.2.1 (e.symm x),
    fun x ↦ hy.2.2.1 (e.symm x), fun t x ↦ ?_⟩
  have hop := congrFun (spiralWaveOp_euclideanFieldAct e (y t)) x
  rw [hop, euclideanFieldAct_apply]
  exact hy.2.2.2 t (e.symm x)

/-- Exact invariance of classical `λ`-`ω` spiraling wave solutions under `E ≃ᵃⁱ[ℝ] E`. -/
theorem isSpiralWaveSolution_euclideanFieldAct_iff
    (e : E ≃ᵃⁱ[ℝ] E) (y : ℝ → E → ℝ × ℝ) :
    IsSpiralWaveSolution (fun t ↦ euclideanFieldAct e (y t)) ↔ IsSpiralWaveSolution y :=
  ⟨fun h ↦ by simpa using h.euclideanFieldAct e⁻¹, fun h ↦ h.euclideanFieldAct e⟩

/-- Autonomous time-translation invariance of classical `λ`-`ω` spiraling wave solutions. -/
theorem IsSpiralWaveSolution.timeShift {y : ℝ → E → ℝ × ℝ}
    (hy : IsSpiralWaveSolution y) (δ : ℝ) :
    IsSpiralWaveSolution (fun t ↦ y (t + δ)) := by
  refine ⟨fun t ↦ hy.1 (t + δ), fun x ↦ (hy.2.1 x).comp (differentiable_id.add_const δ),
    fun x ↦ (hy.2.2.1 x).comp (differentiable_id.add_const δ), fun t x ↦ ?_⟩
  rw [deriv_comp_add_const (fun s ↦ (y s x).1) δ,
    deriv_comp_add_const (fun s ↦ (y s x).2) δ, hy.2.2.2 (t + δ) x]
end SpiralWave

section SpiralWaveLimitCycle
/-- Explicit periodic limit-cycle trajectory `(u(t, x), v(t, x)) = (√3 cos(3t), -√3 sin(3t))` of
the `λ`-`ω` spiraling wave PDE system. -/
noncomputable def spiralWaveLimitCycle {E : Type*} (t : ℝ) : E → ℝ × ℝ :=
  fun _ ↦ (Real.sqrt 3 * Real.cos (3 * t), -Real.sqrt 3 * Real.sin (3 * t))

theorem spiralWaveLimitCycle_def {E : Type*} (t : ℝ) :
    spiralWaveLimitCycle (E := E) t =
      fun _ ↦ (Real.sqrt 3 * Real.cos (3 * t), -Real.sqrt 3 * Real.sin (3 * t)) := rfl

@[simp, grind =]
theorem spiralWaveLimitCycle_apply {E : Type*} (t : ℝ) (x : E) :
    spiralWaveLimitCycle t x =
      (Real.sqrt 3 * Real.cos (3 * t), -Real.sqrt 3 * Real.sin (3 * t)) := rfl

/-- `spiralWaveLimitCycle` lies on the circle `u² + v² = 3` at every time `t` and point `x`. -/
theorem spiralWaveLimitCycle_norm_sq {E : Type*} (t : ℝ) (x : E) :
    (spiralWaveLimitCycle t x).1 ^ 2 + (spiralWaveLimitCycle t x).2 ^ 2 = 3 := by
  simp only [spiralWaveLimitCycle_apply]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (Real.sqrt 3 * Real.cos (3 * t)) ^ 2 + (-Real.sqrt 3 * Real.sin (3 * t)) ^ 2
        = Real.sqrt 3 ^ 2 * (Real.cos (3 * t) ^ 2 + Real.sin (3 * t) ^ 2) := by ring
    _ = 3 * 1 := by rw [hsq, Real.cos_sq_add_sin_sq]
    _ = 3 := mul_one 3

/-- Exact temporal periodicity of `spiralWaveLimitCycle` with period `2π / 3`. -/
@[simp]
theorem spiralWaveLimitCycle_periodic {E : Type*} (t : ℝ) :
    spiralWaveLimitCycle (E := E) (t + 2 * Real.pi / 3) = spiralWaveLimitCycle t := by
  have harg : 3 * (t + 2 * Real.pi / 3) = 3 * t + 2 * Real.pi := by ring
  ext x <;> simp [spiralWaveLimitCycle_apply, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `spiralWaveLimitCycle` is a classical solution of the `λ`-`ω` spiraling wave PDE system on
every finite-dimensional real inner product space `E`. -/
theorem isSpiralWaveSolution_spiralWaveLimitCycle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsSpiralWaveSolution (spiralWaveLimitCycle (E := E)) := by
  have hdu : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sqrt 3 * Real.cos (3 * s))
      (-3 * Real.sqrt 3 * Real.sin (3 * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) (3 * 1) t := (hasDerivAt_id' t).const_mul 3
    have hc : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-Real.sin (3 * t) * (3 * 1)) t :=
      (Real.hasDerivAt_cos (3 * t)).comp t hlin
    convert hc.const_mul (Real.sqrt 3) using 1
    ring
  have hdv : ∀ t : ℝ, HasDerivAt (fun s ↦ -Real.sqrt 3 * Real.sin (3 * s))
      (-3 * Real.sqrt 3 * Real.cos (3 * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) (3 * 1) t := (hasDerivAt_id' t).const_mul 3
    have hs : HasDerivAt (fun s ↦ Real.sin (3 * s)) (Real.cos (3 * t) * (3 * 1)) t :=
      (Real.hasDerivAt_sin (3 * t)).comp t hlin
    convert hs.const_mul (-Real.sqrt 3) using 1
    ring
  refine ⟨fun _ ↦ contDiff_const, fun _ t ↦ (hdu t).differentiableAt,
    fun _ t ↦ (hdv t).differentiableAt, fun t x ↦ ?_⟩
  have hlap₁ : laplacian (Prod.fst ∘ spiralWaveLimitCycle (E := E) t) x = 0 := by
    change laplacian (fun _ : E ↦ Real.sqrt 3 * Real.cos (3 * t)) x = 0
    simp [TauCeti.laplacian_eq_traceL]
  have hlap₂ : laplacian (Prod.snd ∘ spiralWaveLimitCycle (E := E) t) x = 0 := by
    change laplacian (fun _ : E ↦ -Real.sqrt 3 * Real.sin (3 * t)) x = 0
    simp [TauCeti.laplacian_eq_traceL]
  have hamp := spiralWaveLimitCycle_norm_sq t x
  rw [spiralWaveOp_apply, hlap₁, hlap₂, hamp]
  simp only [spiralWaveLimitCycle_apply]
  rw [(hdu t).deriv, (hdv t).deriv]
  ext <;> dsimp only <;> ring

/-- Specialization of `isSpiralWaveSolution_spiralWaveLimitCycle` to the two-dimensional spatial
domain `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSpiralWaveSolution_spiralWaveLimitCycle_fin2 :
    IsSpiralWaveSolution (spiralWaveLimitCycle (E := EuclideanSpace ℝ (Fin 2))) :=
  isSpiralWaveSolution_spiralWaveLimitCycle

/-- `spiralWaveLimitCycle` is non-constant in time (`y 0 ≠ y (π / 3)`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem spiralWaveLimitCycle_zero_ne_pi_div_three :
    spiralWaveLimitCycle (E := EuclideanSpace ℝ (Fin 2)) 0 ≠
      spiralWaveLimitCycle (Real.pi / 3) := by
  intro hEq
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ ↦ (f 0).1) hEq
  have harg : 3 * (Real.pi / 3) = Real.pi := by ring
  simp only [spiralWaveLimitCycle_apply, mul_zero, Real.cos_zero, mul_one, harg, Real.cos_pi,
    mul_neg] at h0
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith
end SpiralWaveLimitCycle

/-! ### 4. Squared relative residual `SRR_eig` and empirical test-sample evaluation -/

section EigenfunctionResidual
variable {Y : Type*} [MeasurableSpace Y]

/-- Dimensionless squared relative residual
`𝔼_P[|𝒦 f(y) - μ f(y)|²] / 𝔼_P[|f(y)|²]` measuring the quality of an approximate Koopman
eigenpair `(μ, f)` with respect to test distribution `P` and dynamics `Φ : Y → Y`. -/
noncomputable def eigRelResidualSq (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) : ℝ :=
  (∫ y, ‖koopmanScalar Φ f y - μ * f y‖ ^ 2 ∂P) / (∫ y, ‖f y‖ ^ 2 ∂P)

theorem eigRelResidualSq_def (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) :
    eigRelResidualSq P Φ μ f =
      (∫ y, ‖koopmanScalar Φ f y - μ * f y‖ ^ 2 ∂P) / (∫ y, ‖f y‖ ^ 2 ∂P) := rfl

/-- Percentage squared relative residual `SRR_eig(μ, f) = 100 · eigRelResidualSq P Φ μ f`
(`\label{eq:error-eigenfunctions}`). -/
noncomputable def srrEigPercent (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) : ℝ :=
  100 * eigRelResidualSq P Φ μ f

theorem srrEigPercent_def (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) :
    srrEigPercent P Φ μ f = 100 * eigRelResidualSq P Φ μ f := rfl

/-- Unfolded ratio expression for `srrEigPercent`. -/
theorem srrEigPercent_eq_mul_div (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) :
    srrEigPercent P Φ μ f =
      100 * ((∫ y, ‖koopmanScalar Φ f y - μ * f y‖ ^ 2 ∂P) / (∫ y, ‖f y‖ ^ 2 ∂P)) := rfl

/-- `eigRelResidualSq` is always non-negative. -/
theorem eigRelResidualSq_nonneg (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) :
    0 ≤ eigRelResidualSq P Φ μ f :=
  div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- `srrEigPercent` is always non-negative. -/
theorem srrEigPercent_nonneg (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) (f : Y → ℂ) :
    0 ≤ srrEigPercent P Φ μ f :=
  mul_nonneg (by norm_num) (eigRelResidualSq_nonneg P Φ μ f)

/-- `eigRelResidualSq` is invariant under scaling the candidate eigenfunction `f` by any nonzero
complex scalar `c ≠ 0`. -/
theorem eigRelResidualSq_smul (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) {c : ℂ} (hc : c ≠ 0) (f : Y → ℂ) :
    eigRelResidualSq P Φ μ (c • f) = eigRelResidualSq P Φ μ f := by
  have hnum : (fun y ↦ ‖koopmanScalar Φ (c • f) y - μ * (c • f) y‖ ^ 2) =
      fun y ↦ ‖c‖ ^ 2 * ‖koopmanScalar Φ f y - μ * f y‖ ^ 2 := by
    ext y
    rw [koopmanScalar_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show c * koopmanScalar Φ f y - μ * (c * f y) = c * (koopmanScalar Φ f y - μ * f y) by ring,
      norm_mul, mul_pow]
  have hden : (fun y ↦ ‖(c • f) y‖ ^ 2) = fun y ↦ ‖c‖ ^ 2 * ‖f y‖ ^ 2 := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hcnz : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [eigRelResidualSq_def, eigRelResidualSq_def, hnum, hden,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    mul_div_mul_left _ _ hcnz]

/-- `srrEigPercent` is invariant under scaling `f` by any nonzero complex scalar `c ≠ 0`. -/
theorem srrEigPercent_smul (P : MeasureTheory.Measure Y) (Φ : Y → Y)
    (μ : ℂ) {c : ℂ} (hc : c ≠ 0) (f : Y → ℂ) :
    srrEigPercent P Φ μ (c • f) = srrEigPercent P Φ μ f := by
  rw [srrEigPercent_def, srrEigPercent_def, eigRelResidualSq_smul P Φ μ hc f]

/-- Every exact pointwise Koopman eigenfunction (`∀ y, 𝒦 f(y) = μ f(y)`) has zero residual. -/
theorem eigRelResidualSq_eq_zero_of_forall {P : MeasureTheory.Measure Y} {Φ : Y → Y}
    {μ : ℂ} {f : Y → ℂ} (hf : ∀ y : Y, koopmanScalar Φ f y = μ * f y) :
    eigRelResidualSq P Φ μ f = 0 := by
  rw [eigRelResidualSq_def]
  simp only [hf, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    MeasureTheory.integral_zero, zero_div]

/-- Every exact pointwise Koopman eigenfunction has `srrEigPercent P Φ μ f = 0`. -/
theorem srrEigPercent_eq_zero_of_forall {P : MeasureTheory.Measure Y} {Φ : Y → Y}
    {μ : ℂ} {f : Y → ℂ} (hf : ∀ y : Y, koopmanScalar Φ f y = μ * f y) :
    srrEigPercent P Φ μ f = 0 := by
  rw [srrEigPercent_def, eigRelResidualSq_eq_zero_of_forall hf, mul_zero]

/-- For `f ∈ L²(P)`, the denominator `∫ y, ‖f y‖ ^ 2 ∂P` is strictly positive if and only if `f`
is not `P`-almost everywhere zero. -/
theorem integral_norm_sq_pos_iff_not_ae_eq_zero {P : MeasureTheory.Measure Y} {f : Y → ℂ}
    (hf : MeasureTheory.MemLp f 2 P) :
    (0 < ∫ y, ‖f y‖ ^ 2 ∂P) ↔ ¬(f =ᵐ[P] 0) := by
  have hint : MeasureTheory.Integrable (fun y ↦ ‖f y‖ ^ 2) P := by
    simpa using hf.integrable_norm_pow two_ne_zero
  have hnn : 0 ≤ ∫ y, ‖f y‖ ^ 2 ∂P := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hzero : (∫ y, ‖f y‖ ^ 2 ∂P) = 0 ↔ f =ᵐ[P] 0 := by
    rw [MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
    refine ⟨fun hae ↦ hae.mono fun y hy ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hy),
      fun hae ↦ hae.mono fun y hy ↦ ?_⟩
    simp [hy]
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_eq, eq_comm, hzero]

/-- Exact `L²(P)` zero-characterization of `eigRelResidualSq`: when `f, 𝒦 f ∈ L²(P)` and
`0 < ∫ y, ‖f y‖ ^ 2 ∂P`, the squared relative residual vanishes if and only if `𝒦 f =ᵐ[P] μ • f`. -/
theorem eigRelResidualSq_eq_zero_iff {P : MeasureTheory.Measure Y} {Φ : Y → Y}
    {μ : ℂ} {f : Y → ℂ} (hf : MeasureTheory.MemLp f 2 P)
    (hKf : MeasureTheory.MemLp (koopmanScalar Φ f) 2 P)
    (hpos : 0 < ∫ y, ‖f y‖ ^ 2 ∂P) :
    eigRelResidualSq P Φ μ f = 0 ↔ koopmanScalar Φ f =ᵐ[P] μ • f := by
  have hden : (∫ y, ‖f y‖ ^ 2 ∂P) ≠ 0 := ne_of_gt hpos
  have hg_mem : MeasureTheory.MemLp (fun y ↦ koopmanScalar Φ f y - μ * f y) 2 P :=
    hKf.sub (hf.const_mul μ)
  have hg_int : MeasureTheory.Integrable (fun y ↦ ‖koopmanScalar Φ f y - μ * f y‖ ^ 2) P := by
    simpa using hg_mem.integrable_norm_pow two_ne_zero
  rw [eigRelResidualSq_def, div_eq_zero_iff, or_iff_left hden,
    MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int]
  refine ⟨fun hae ↦ hae.mono fun y hy ↦ ?_, fun hae ↦ hae.mono fun y hy ↦ ?_⟩
  · have h0 : ‖koopmanScalar Φ f y - μ * f y‖ = 0 := sq_eq_zero_iff.mp hy
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · dsimp only
    rw [Pi.smul_apply, smul_eq_mul] at hy
    exact sq_eq_zero_iff.mpr (norm_eq_zero.mpr (sub_eq_zero.mpr hy))

/-- Exact `L²(P)` zero-characterization of `srrEigPercent`: when `f, 𝒦 f ∈ L²(P)` and
`0 < ∫ y, ‖f y‖ ^ 2 ∂P`, `srrEigPercent P Φ μ f = 0` holds if and only if `𝒦 f =ᵐ[P] μ • f`. -/
theorem srrEigPercent_eq_zero_iff {P : MeasureTheory.Measure Y} {Φ : Y → Y}
    {μ : ℂ} {f : Y → ℂ} (hf : MeasureTheory.MemLp f 2 P)
    (hKf : MeasureTheory.MemLp (koopmanScalar Φ f) 2 P)
    (hpos : 0 < ∫ y, ‖f y‖ ^ 2 ∂P) :
    srrEigPercent P Φ μ f = 0 ↔ koopmanScalar Φ f =ᵐ[P] μ • f := by
  rw [srrEigPercent_def, mul_eq_zero, or_iff_right (by norm_num : (100 : ℝ) ≠ 0),
    eigRelResidualSq_eq_zero_iff hf hKf hpos]

/-- For a left eigenpair `vᵀ K = μ • vᵀ` of an EDMD matrix `K`, the eigenfunction residual of
`f(y) = vᵀ ψ(y)` equals the normalized `L²(P)` discrepancy between `koopmanScalar Φ f` and
`edmdApprox ψ K v`. -/
theorem eigRelResidualSq_of_vecMul_eq_smul {O : Type*} [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ)
    {K : Matrix O O ℂ} {v : O → ℂ} {μ : ℂ} (hv : Matrix.vecMul v K = μ • v) :
    eigRelResidualSq P Φ μ (fun y ↦ v ⬝ᵥ ψ y) =
      (∫ y, ‖koopmanScalar Φ (fun z ↦ v ⬝ᵥ ψ z) y - edmdApprox ψ K v y‖ ^ 2 ∂P) /
        (∫ y, ‖v ⬝ᵥ ψ y‖ ^ 2 ∂P) := by
  have hedmd := edmdApprox_of_vecMul_eq_smul ψ hv
  rw [eigRelResidualSq_def, hedmd]
  rfl

/-- Empirical test distribution `N⁻¹ • ∑ i : Fin N, δ_{samples i}` supported on `N` test samples
`samples : Fin N → Y`. -/
noncomputable def empiricalMeasure {N : ℕ} (samples : Fin N → Y) : MeasureTheory.Measure Y :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, MeasureTheory.Measure.dirac (samples i)

theorem empiricalMeasure_def {N : ℕ} (samples : Fin N → Y) :
    empiricalMeasure samples =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, MeasureTheory.Measure.dirac (samples i) := rfl

/-- For a non-empty test sample (`[NeZero N]`), `empiricalMeasure samples` is a probability
measure on `Y`. -/
theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} [NeZero N] (samples : Fin N → Y) :
    MeasureTheory.IsProbabilityMeasure (empiricalMeasure samples) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_def, smul_apply, sum_apply]
  have hdirac : ∀ i : Fin N, (MeasureTheory.Measure.dirac (samples i)) Set.univ = 1 := fun i ↦ by
    simp [MeasureTheory.Measure.dirac_apply' (samples i) MeasurableSet.univ]
  simp only [hdirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

/-- Integrating any real-valued function against `empiricalMeasure samples` on a space with
measurable singletons computes the sample mean `N⁻¹ * ∑ i, g (samples i)`. -/
theorem integral_empiricalMeasure [MeasurableSingletonClass Y] {N : ℕ}
    (samples : Fin N → Y) (g : Y → ℝ) :
    (∫ y, g y ∂empiricalMeasure samples) = (N : ℝ)⁻¹ * ∑ i : Fin N, g (samples i) := by
  rw [empiricalMeasure_def, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure
      (fun i _ ↦ MeasureTheory.integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv]

/-- Integrating a strongly measurable real-valued function against `empiricalMeasure samples`
computes the sample mean `N⁻¹ * ∑ i, g (samples i)` without requiring measurable singletons. -/
theorem integral_empiricalMeasure_of_stronglyMeasurable {N : ℕ}
    (samples : Fin N → Y) {g : Y → ℝ} (hg : MeasureTheory.StronglyMeasurable g) :
    (∫ y, g y ∂empiricalMeasure samples) = (N : ℝ)⁻¹ * ∑ i : Fin N, g (samples i) := by
  rw [empiricalMeasure_def, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure
      (fun i _ ↦ MeasureTheory.integrable_dirac' hg (by simp))]
  have hdir : ∀ i : Fin N, (∫ y, g y ∂MeasureTheory.Measure.dirac (samples i)) = g (samples i) :=
    fun i ↦ MeasureTheory.integral_dirac' g (samples i) hg
  simp [hdir, ENNReal.toReal_inv]

/-- Empirical finite-sample evaluation of `eigRelResidualSq` over a non-empty test sample
`samples : Fin N → Y` (`[NeZero N]`): the `N⁻¹` factors cancel, yielding the ratio of sample sums
`(∑ i, ‖𝒦 f(samples i) - μ f(samples i)‖²) / (∑ i, ‖f(samples i)‖²)`. -/
theorem eigRelResidualSq_empiricalMeasure [MeasurableSingletonClass Y] {N : ℕ} [NeZero N]
    (samples : Fin N → Y) (Φ : Y → Y) (μ : ℂ) (f : Y → ℂ) :
    eigRelResidualSq (empiricalMeasure samples) Φ μ f =
      (∑ i : Fin N, ‖koopmanScalar Φ f (samples i) - μ * f (samples i)‖ ^ 2) /
        (∑ i : Fin N, ‖f (samples i)‖ ^ 2) := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [eigRelResidualSq_def, integral_empiricalMeasure, integral_empiricalMeasure,
    mul_div_mul_left _ _ hN]

/-- Empirical finite-sample evaluation of `srrEigPercent` (`\label{eq:error-eigenfunctions}`):
averaging over a non-empty test sample `samples : Fin N → Y` yields
`100 * ((∑ i, ‖𝒦 f(samples i) - μ f(samples i)‖²) / (∑ i, ‖f(samples i)‖²))`. -/
theorem srrEigPercent_empiricalMeasure [MeasurableSingletonClass Y] {N : ℕ} [NeZero N]
    (samples : Fin N → Y) (Φ : Y → Y) (μ : ℂ) (f : Y → ℂ) :
    srrEigPercent (empiricalMeasure samples) Φ μ f =
      100 * ((∑ i : Fin N, ‖koopmanScalar Φ f (samples i) - μ * f (samples i)‖ ^ 2) /
        (∑ i : Fin N, ‖f (samples i)‖ ^ 2)) := by
  rw [srrEigPercent_def, eigRelResidualSq_empiricalMeasure]
end EigenfunctionResidual

end Papers.arxiv_2411_00905

end
