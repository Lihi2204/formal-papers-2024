module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00027.EnsembleDerivatives

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Locally Weighted EKI, Locally Weighted EnSRF, and Benchmark Inverse Problems

Definition of the locally weighted ensemble Kalman inversion (lwEKI) ODE system, equivalent
formulation via the adjoint ensemble derivative $D_\kappa A(u^{(i)})^*$, counterexample proving
non-equivalence with $-C_{u,u}^\kappa(u^{(i)}) D_\kappa \Phi(u^{(i)})$, locally weighted
Ensemble Square Root Filter (lwEnSRF) dynamics and directional variance bound, and mathematical
analysis of the four benchmark problems (2D Himmelblau forward map, 1D quadratic bimodal
posterior, 10D spherical norm inversion with radial pushforward density, and 1D discontinuous
rounding misfit).

## Main declarations

* `Papers.arxiv_2402_00027.lwEKIVelocity`, `Papers.arxiv_2402_00027.IsLwEKISolution`:
  locally weighted EKI velocity field and coupled ODE solution predicate.
* `Papers.arxiv_2402_00027.lwEKIVelocity_eq_cov_adjoint_approxDeriv`,
  `Papers.arxiv_2402_00027.lwEKIVelocity_eq_sum`: equivalence of the lwEKI vector field with
  $-C_{u,u}^\kappa(u^{(i)}) (D_\kappa A(u^{(i)}))^*(A(u^{(i)}) - y)$ and its explicit sum form.
* `Papers.arxiv_2402_00027.exists_lwEKIVelocity_ne_neg_cov_approxDeriv_misfit`: counterexample
  showing lwEKI is not equivalent to $-C_{u,u}^\kappa(u^{(i)}) D_\kappa \Phi(u^{(i)})$.
* `Papers.arxiv_2402_00027.lwEnSRFVelocity`, `Papers.arxiv_2402_00027.IsLwEnSRFSolution`,
  `Papers.arxiv_2402_00027.inner_weightedCovOp_self_le_bound`: locally weighted EnSRF dynamics
  and directional covariance upper bound.
* `Papers.arxiv_2402_00027.himmelblauForward`, `Papers.arxiv_2402_00027.himmelblauMisfit`,
  `Papers.arxiv_2402_00027.himmelblauMisfit_eq_zero_iff`: 2D Himmelblau forward operator and
  global minima characterization.
* `Papers.arxiv_2402_00027.quadraticBimodalForward`,
  `Papers.arxiv_2402_00027.quadraticBimodalPosteriorDensity`,
  `Papers.arxiv_2402_00027.integrable_quadraticBimodalPosteriorDensity`: 1D quadratic bimodal
  EnSRF forward model and integrable posterior density.
* `Papers.arxiv_2402_00027.normSqForward`, `Papers.arxiv_2402_00027.radialShellPosteriorUnnorm`,
  `Papers.arxiv_2402_00027.radialShellPushforwardDensity`,
  `Papers.arxiv_2402_00027.integral_radial_test_radialShellPosterior`,
  `Papers.arxiv_2402_00027.empiricalCrossCovOp_normSq_antipodal_eq_zero`: $n$-dimensional
  (and $10$-dimensional) spherical norm inversion, radial pushforward density formula, and
  unweighted covariance collapse on antipodal ensembles.
* `Papers.arxiv_2402_00027.discontinuousRoundForward`,
  `Papers.arxiv_2402_00027.discontinuousRoundTarget`,
  `Papers.arxiv_2402_00027.discontinuousRoundMisfit`,
  `Papers.arxiv_2402_00027.discontinuousRoundMisfit_nonneg`,
  `Papers.arxiv_2402_00027.discontinuousRoundMisfit_eq_zero_of_mem_Ioo_neg`,
  `Papers.arxiv_2402_00027.discontinuousRoundMisfit_eq_zero_of_mem_Ioo_pos`,
  `Papers.arxiv_2402_00027.discontinuousRoundMisfit_pos_of_notMem_Icc`: 1D discontinuous
  rounding forward model, misfit functional, and characterization of its minimizing intervals
  $(-5/2, -3/2)$ and $(3/2, 5/2)$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`), Section 4
(lines 565–714):
* Section 4 (`sec:lwEK`, `lem:precond_gradflow_locweight`, `eq:evolution_LWEnSRF`, lines 565–618):
  `lwEKIVelocity`, `IsLwEKISolution`, `lwEKIVelocity_eq_cov_adjoint_approxDeriv`,
  `lwEKIVelocity_eq_sum`, `exists_lwEKIVelocity_ne_neg_cov_approxDeriv_misfit`, `lwEnSRFVelocity`,
  `IsLwEnSRFSolution`, `inner_weightedCovOp_self_le_bound`.
* Section 4.1 (`Numerical experiment: locally weighted EKI, 2d`, lines 619–650):
  `himmelblauForward`, `himmelblauTarget`, `himmelblauMisfit`, `himmelblauMisfit_nonneg`,
  `himmelblauMisfit_eq_zero_iff`, `himmelblauMisfit_three_two`.
* Section 4.2 (`sec:lwEnSRF`, lines 652–680): `quadraticBimodalForward`,
  `quadraticBimodalPosteriorDensity`, `quadraticBimodalPosteriorDensity_pos`,
  `integrable_quadraticBimodalPosteriorDensity`.
* Section 4.3 (`sec:experiment_ring`, lines 683–699): `normSqForward`,
  `radialShellPosteriorUnnorm`, `radialShellPushforwardDensity`,
  `integral_radial_test_radialShellPosterior`, `integral_radial_test_ringExperiment_ten`,
  `empiricalCrossCovOp_normSq_antipodal_eq_zero`.
* Section 4.4 (`sec:discontinuous`, lines 701–713): `discontinuousRoundForward`,
  `discontinuousRoundTarget`, `discontinuousRoundMisfit`, `discontinuousRoundMisfit_nonneg`,
  `discontinuousRoundMisfit_eq_zero_of_mem_Ioo_neg`,
  `discontinuousRoundMisfit_eq_zero_of_mem_Ioo_pos`,
  `discontinuousRoundMisfit_pos_of_notMem_Icc`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2402_00027

/-! ### Locally Weighted EKI and EnSRF Dynamics -/

section LwEKIDynamics

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

/-- Locally weighted EKI velocity field `-C_{u,A}^κ(u^{(i)}) (A(u^{(i)}) - y)` for particle `i`.
-/
def lwEKIVelocity (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ι → E) (i : ι) : E :=
  -(weightedCrossCovOp κ u A (u i) (A (u i) - y))

/-- Definitional equation for `lwEKIVelocity`. -/
theorem lwEKIVelocity_def (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ι → E) (i : ι) :
    lwEKIVelocity κ A y u i = -(weightedCrossCovOp κ u A (u i) (A (u i) - y)) := rfl

/-- A differentiable ensemble trajectory `u : ℝ → ι → E` solves the locally weighted EKI ODE
system if `d/dt u^{(i)}(t) = lwEKIVelocity κ A y (u t) i` for all `t` and `i`. -/
def IsLwEKISolution (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ℝ → ι → E) : Prop :=
  ∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ u s i) (lwEKIVelocity κ A y (u t) i) t

/-- Explicit sum expansion of the locally weighted EKI velocity field:
`lwEKIVelocity κ A y u i = -∑_j κ^{(j)}(u^{(i)}) ⟪A(u^{(j)}) - μ_A^κ(u^{(i)}), A(u^{(i)}) - y⟫
(u^{(j)} - μ^κ(u^{(i)}))`. -/
theorem lwEKIVelocity_eq_sum (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ι → E) (i : ι) :
    lwEKIVelocity κ A y u i =
      -∑ j, κ j (u i) • ⟪A (u j) - weightedFeatureMean κ A u (u i), A (u i) - y⟫_ℝ •
        (u j - weightedMean κ u (u i)) := by
  simp [lwEKIVelocity_def, weightedCrossCovOp_apply]

/-- Equivalent formulation of the locally weighted EKI vector field via the ensemble derivative:
`lwEKIVelocity κ A y u i = -C_{u,u}^κ(u^{(i)}) (D_κ A(u^{(i)}))*(A(u^{(i)}) - y)`. -/
theorem lwEKIVelocity_eq_cov_adjoint_approxDeriv [CompleteSpace E] [CompleteSpace F]
    {κ : ι → E → ℝ} {A : E → F} {u : ι → E} {i : ι}
    (hnonneg : ∀ j, 0 ≤ κ j (u i))
    (hframe : FiniteFrame.IsFrame ℝ (fun j ↦ weightedFrameVec κ u j (u i))) (y : F) :
    lwEKIVelocity κ A y u i =
      -(weightedCovOp κ u (u i) ((weightedApproxDeriv κ u A (u i)).adjoint (A (u i) - y))) := by
  rw [lwEKIVelocity_def]
  congr 1
  set S := weightedCovOp κ u (u i)
  set C := weightedCrossCovOp κ u A (u i)
  set CA := weightedFeatureParamCovOp κ u A (u i)
  have hsp := FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp hframe
  have hS : FiniteFrame.frameOp ℝ (fun j ↦ weightedFrameVec κ u j (u i)) = S := by
    rw [← weightedFrameOpField_def]
    exact weightedFrameOpField_eq_weightedCovOp hnonneg u
  have hinv : Ring.inverse S =
      (FiniteFrame.frameOp ℝ (fun j ↦ weightedFrameVec κ u j (u i))).invSqrt ∘L
        (FiniteFrame.frameOp ℝ (fun j ↦ weightedFrameVec κ u j (u i))).invSqrt := by
    rw [← hS]
    exact (ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp).symm
  have hadj_inv : (Ring.inverse S).adjoint = Ring.inverse S := by
    rw [hinv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  have hcomp_self : S ∘L Ring.inverse S = 1 := by
    rw [hinv, ← hS]
    exact ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hsp
  have hadj_CA : CA.adjoint = C :=
    adjoint_weightedFeatureParamCovOp_eq_weightedCrossCovOp κ u A (u i)
  have hlin : S ∘L ((CA.comp (Ring.inverse S)).adjoint) = C := by
    rw [ContinuousLinearMap.adjoint_comp, hadj_inv, hadj_CA,
      ← ContinuousLinearMap.comp_assoc, hcomp_self, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  exact (DFunLike.congr_fun hlin (A (u i) - y)).symm

/-- Non-equivalence with direct ensemble-derivative gradient flow on `Φ`: for `u = ![-1, 2]`,
`κ ≡ 1 / 2`, `A(t) = t^2`, and `y = 1`, the weights are positive and sum to `1`, the ensemble forms
a finite frame at `u 0 = -1`, yet
`lwEKIVelocity κ A y u 0 ≠ -C_{u,u}^κ(u^{(0)}) (D_κ Φ(u^{(0)}))*(1)`. -/
theorem exists_lwEKIVelocity_ne_neg_cov_approxDeriv_misfit :
    let u : Fin 2 → ℝ := ![-1, 2]
    let κ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let A : ℝ → ℝ := fun t ↦ t ^ 2
    let y : ℝ := 1
    (∑ i, κ i (u 0) = 1) ∧
    (∀ i, 0 < κ i (u 0)) ∧
    FiniteFrame.IsFrame ℝ (fun j ↦ weightedFrameVec κ u j (u 0)) ∧
    lwEKIVelocity κ A y u 0 ≠
      -(weightedCovOp κ u (u 0)
        ((weightedApproxDeriv κ u (misfitFunctional A y) (u 0)).adjoint 1)) := by
  dsimp only
  have hv0 : lwEKIVelocity (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
      (fun t : ℝ ↦ t ^ 2) 1 ![-1, 2] 0 = 0 := by
    simp [lwEKIVelocity_def, weightedCrossCovOp_apply]
  have hmean : weightedMean (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] (-1) = 1 / 2 := by
    simp [weightedMean_apply, Fin.sum_univ_two]
    norm_num
  have hcov : weightedCovOp (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] (-1) =
      (9 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [weightedCovOp_apply, Fin.sum_univ_two]
    ring
  have hinv : Ring.inverse (weightedCovOp (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] (-1)) =
      (4 / 9 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hcov]
    have hmul1 : ((9 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) *
        ((4 / 9 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = 1 := by
      ext; simp [mul_apply_eq_comp]
    have hmul2 : ((4 / 9 : ℝ) • ContinuousLinearMap.id ℝ ℝ) *
        ((9 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = 1 := by
      ext; simp [mul_apply_eq_comp]
    let u : (ℝ →L[ℝ] ℝ)ˣ := ⟨(9 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ,
      (4 / 9 : ℝ) • ContinuousLinearMap.id ℝ ℝ, hmul1, hmul2⟩
    change Ring.inverse (u : ℝ →L[ℝ] ℝ) = (4 / 9 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    rw [Ring.inverse_unit]
    rfl
  have hfmean : weightedFeatureMean (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
      (misfitFunctional (fun t : ℝ ↦ t ^ 2) 1) ![-1, 2] (-1) = 9 / 4 := by
    simp [weightedFeatureMean_apply, misfitFunctional_apply, Fin.sum_univ_two]
    norm_num
  have hd : weightedApproxDeriv (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
      ![-1, 2] (misfitFunctional (fun t : ℝ ↦ t ^ 2) 1) (-1) 1 = 3 / 2 := by
    simp only [weightedApproxDeriv_apply, hmean, hfmean, hinv, misfitFunctional_apply,
      Fin.sum_univ_two]
    simp
    norm_num
  have hadj : (weightedApproxDeriv (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
      ![-1, 2] (misfitFunctional (fun t : ℝ ↦ t ^ 2) 1) (-1)).adjoint 1 = 3 / 2 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hv : weightedApproxDeriv (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
        ![-1, 2] (misfitFunctional (fun t : ℝ ↦ t ^ 2) 1) (-1) v =
        weightedApproxDeriv (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
          ![-1, 2] (misfitFunctional (fun t : ℝ ↦ t ^ 2) 1) (-1) (v • (1 : ℝ)) := by
      simp
    rw [hv, map_smul, hd, smul_eq_mul]
    simp [mul_comm]
  have hframe : FiniteFrame.IsFrame ℝ
      (fun j ↦ weightedFrameVec (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] j (-1)) := by
    rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
    intro r _
    have h0 : weightedFrameVec (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] 0 (-1) =
        Real.sqrt (1 / 2) * (-3 / 2) := by
      simp [weightedFrameVec_apply]
      norm_num
    have hne0 :
        weightedFrameVec (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] 0 (-1) ≠ 0 := by
      rw [h0]
      exact mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
    have hr : r = (r * (weightedFrameVec (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ))
        ![-1, 2] 0 (-1))⁻¹) •
        weightedFrameVec (fun (_ : Fin 2) (_ : ℝ) ↦ (1 / 2 : ℝ)) ![-1, 2] 0 (-1) := by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    rw [hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro _
    norm_num
  · simp only [Matrix.cons_val_zero]
    exact hframe
  · rw [hv0]
    simp only [Matrix.cons_val_zero, hadj, hcov, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num

/-- Locally weighted Ensemble Square Root Filter (lwEnSRF) velocity field
`-C_{u,A}^κ(u^{(i)}) ((A(u^{(i)}) + μ_A^κ(u^{(i)})) / 2 - y)`. -/
def lwEnSRFVelocity (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ι → E) (i : ι) : E :=
  -(weightedCrossCovOp κ u A (u i)
    ((1 / 2 : ℝ) • (A (u i) + weightedFeatureMean κ A u (u i)) - y))

/-- Definitional equation for `lwEnSRFVelocity`. -/
theorem lwEnSRFVelocity_def (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ι → E) (i : ι) :
    lwEnSRFVelocity κ A y u i =
      -(weightedCrossCovOp κ u A (u i)
        ((1 / 2 : ℝ) • (A (u i) + weightedFeatureMean κ A u (u i)) - y)) := rfl

/-- Solution predicate for the locally weighted EnSRF ODE system. -/
def IsLwEnSRFSolution (κ : ι → E → ℝ) (A : E → F) (y : F) (u : ℝ → ι → E) : Prop :=
  ∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ u s i) (lwEnSRFVelocity κ A y (u t) i) t

/-- Directional variance upper bound for `weightedCovOp`: whenever weights are nonnegative and sum
to `1` at `x`, and `‖u^{(j)} - μ^κ(x)‖^2 ≤ R` for all `j`, we have
`⟪C_{u,u}^κ(x) v, v⟫ ≤ R * ‖v‖^2`. -/
theorem inner_weightedCovOp_self_le_bound {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ j, κ j x = 1) (hnonneg : ∀ j, 0 ≤ κ j x) (u : ι → E) {R : ℝ}
    (hR : ∀ j, ‖u j - weightedMean κ u x‖ ^ 2 ≤ R) (v : E) :
    ⟪weightedCovOp κ u x v, v⟫_ℝ ≤ R * ‖v‖ ^ 2 := by
  rw [inner_weightedCovOp_self_eq]
  calc ∑ j, κ j x * ⟪u j - weightedMean κ u x, v⟫_ℝ ^ 2
      ≤ ∑ j, κ j x * (R * ‖v‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hnonneg j)
          calc ⟪u j - weightedMean κ u x, v⟫_ℝ ^ 2
              ≤ (‖u j - weightedMean κ u x‖ * ‖v‖) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_mul, abs_norm, abs_norm]
                  exact abs_real_inner_le_norm _ _)
            _ = ‖u j - weightedMean κ u x‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
            _ ≤ R * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hR j) (sq_nonneg _)
    _ = R * ‖v‖ ^ 2 := by
          rw [← Finset.sum_mul, hsum, one_mul]

end LwEKIDynamics

/-! ### Benchmark Inverse and Filtering Models (Sections 4.1–4.4) -/

section BenchmarkExperiments

/-- 2D Himmelblau forward operator `A(x₁, x₂) = (x₁² + x₂, x₁ + x₂²)`. -/
def himmelblauForward (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 ^ 2 + x.2, x.1 + x.2 ^ 2)

/-- Target observation `y = (11, 7)` for the 2D Himmelblau inverse problem. -/
def himmelblauTarget : ℝ × ℝ :=
  (11, 7)

/-- 2D Himmelblau misfit functional `Φ(x₁, x₂) = (1 / 2) ((x₁² + x₂ - 11)² + (x₁ + x₂² - 7)²)`. -/
def himmelblauMisfit (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x.1 ^ 2 + x.2 - 11) ^ 2 + (x.1 + x.2 ^ 2 - 7) ^ 2)

/-- Nonnegativity of the Himmelblau misfit functional. -/
theorem himmelblauMisfit_nonneg (x : ℝ × ℝ) : 0 ≤ himmelblauMisfit x := by
  unfold himmelblauMisfit
  positivity

/-- Characterization of global minimizers of the Himmelblau misfit functional:
`Φ(x) = 0 ↔ A(x) = (11, 7)`. -/
theorem himmelblauMisfit_eq_zero_iff (x : ℝ × ℝ) :
    himmelblauMisfit x = 0 ↔ himmelblauForward x = himmelblauTarget := by
  unfold himmelblauMisfit himmelblauForward himmelblauTarget
  rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero, Prod.mk.injEq]

/-- Verification that `(3, 2)` is an exact global minimizer of the Himmelblau misfit functional. -/
theorem himmelblauMisfit_three_two : himmelblauMisfit (3, 2) = 0 := by
  unfold himmelblauMisfit
  norm_num

/-- 1D quadratic forward map `A(x) = x + (3 / 4) x²` for the bimodal lwEnSRF experiment. -/
def quadraticBimodalForward (x : ℝ) : ℝ :=
  x + (3 / 4 : ℝ) * x ^ 2

/-- Unnormalized Bayesian posterior density `exp(-x² / 2 - (1 - A(x))² / 2)` for the 1D quadratic
experiment with standard normal prior and observation `y = 1`. -/
def quadraticBimodalPosteriorDensity (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2 - (1 - quadraticBimodalForward x) ^ 2 / 2)

/-- Strict positivity of the 1D quadratic posterior density. -/
theorem quadraticBimodalPosteriorDensity_pos (x : ℝ) :
    0 < quadraticBimodalPosteriorDensity x :=
  Real.exp_pos _

/-- Lebesgue integrability of the 1D quadratic posterior density. -/
theorem integrable_quadraticBimodalPosteriorDensity :
    Integrable quadraticBimodalPosteriorDensity volume := by
  have hcont : Continuous quadraticBimodalPosteriorDensity := by
    unfold quadraticBimodalPosteriorDensity quadraticBimodalForward
    fun_prop
  refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (quadraticBimodalPosteriorDensity_pos x).le]
  unfold quadraticBimodalPosteriorDensity
  rw [Real.exp_le_exp]
  have hsq : 0 ≤ (1 - quadraticBimodalForward x) ^ 2 / 2 := by positivity
  linarith

/-- Radial squared-norm forward operator `A(u) = ‖u‖²` on `EuclideanSpace ℝ (Fin n)`. -/
def normSqForward {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u‖ ^ 2

/-- Unnormalized posterior density `exp(-‖u‖² / (2 σ²) - (y - ‖u‖²)² / 2)` on
`EuclideanSpace ℝ (Fin n)` for the radial shell inverse problem. -/
def radialShellPosteriorUnnorm {n : ℕ} (σ y : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2) - (y - ‖u‖ ^ 2) ^ 2 / 2)

/-- Radial pushforward density `z^{n - 1} exp(-z² / (2 σ²) - (y - z²)² / 2)` on `(0, ∞)`
under `T(u) = ‖u‖`. -/
def radialShellPushforwardDensity (n : ℕ) (σ y z : ℝ) : ℝ :=
  z ^ (n - 1) * Real.exp (-z ^ 2 / (2 * σ ^ 2) - (y - z ^ 2) ^ 2 / 2)

/-- Spherical-coordinate pushforward identity for the `n`-dimensional radial shell posterior:
integrating any radial observable `u ↦ g ‖u‖` against the unnormalized posterior density over
`EuclideanSpace ℝ (Fin n)` equals `n * vol(B₁(0))` times the 1D integral against
`z^{n - 1} exp(-z² / (2 σ²) - (y - z²)² / 2)` over `(0, ∞)`. -/
theorem integral_radial_test_radialShellPosterior (n : ℕ) [NeZero n] (σ y : ℝ) (g : ℝ → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n), g ‖u‖ * radialShellPosteriorUnnorm σ y u =
      ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        ∫ z in Set.Ioi (0 : ℝ), g z * radialShellPushforwardDensity n σ y z := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ g ‖u‖ * radialShellPosteriorUnnorm σ y u) =
      fun u ↦ (fun z : ℝ ↦ g z * Real.exp (-z ^ 2 / (2 * σ ^ 2) - (y - z ^ 2) ^ 2 / 2)) ‖u‖ := by
    ext u
    simp [radialShellPosteriorUnnorm]
  rw [hfun, integral_fun_norm_addHaar (μ := volume)
    (f := fun z : ℝ ↦ g z * Real.exp (-z ^ 2 / (2 * σ ^ 2) - (y - z ^ 2) ^ 2 / 2))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  simp only [radialShellPushforwardDensity]
  ring

/-- Specialization of the radial pushforward formula to the `10`-dimensional experiment with
target `y = 45`. -/
theorem integral_radial_test_ringExperiment_ten (σ : ℝ) (g : ℝ → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin 10), g ‖u‖ * radialShellPosteriorUnnorm σ 45 u =
      ((10 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1)) *
        ∫ z in Set.Ioi (0 : ℝ), g z * radialShellPushforwardDensity 10 σ 45 z := by
  simpa using integral_radial_test_radialShellPosterior 10 σ 45 g

/-- Immediate empirical cross-covariance collapse in `ℝ^n` for `A(u) = ‖u‖²`: for any antipodal
two-particle ensemble `![-v, v]`, `C_{u,A} = 0`, so standard unweighted EKI fails to move the
ensemble. -/
theorem empiricalCrossCovOp_normSq_antipodal_eq_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    empiricalCrossCovOp (![-v, v] : Fin 2 → EuclideanSpace ℝ (Fin n)) normSqForward = 0 := by
  ext w
  simp [empiricalCrossCovOp_apply, empiricalMean_def, empiricalFeatureMean_def, normSqForward,
    Fin.sum_univ_two]

/-- Discontinuous 1D rounding forward operator `A(x) = round(x)^2`. -/
def discontinuousRoundForward (x : ℝ) : ℝ :=
  (round x : ℝ) ^ 2

/-- Target observation `y = 4` for the 1D discontinuous rounding inverse problem. -/
def discontinuousRoundTarget : ℝ :=
  4

/-- Misfit functional `Φ(x) = (1 / 2) * ‖4 - round(x)^2‖^2` for the 1D discontinuous rounding
problem. -/
def discontinuousRoundMisfit (x : ℝ) : ℝ :=
  misfitFunctional discontinuousRoundForward discontinuousRoundTarget x

/-- Nonnegativity of the discontinuous rounding misfit functional. -/
theorem discontinuousRoundMisfit_nonneg (x : ℝ) : 0 ≤ discontinuousRoundMisfit x := by
  simp only [discontinuousRoundMisfit, misfitFunctional_apply]
  positivity

/-- Every point in `(-5/2, -3/2)` satisfies `round x = -2` and therefore minimizes
`discontinuousRoundMisfit` to `0`. -/
theorem discontinuousRoundMisfit_eq_zero_of_mem_Ioo_neg
    {x : ℝ} (hx : x ∈ Set.Ioo (-5 / 2 : ℝ) (-3 / 2)) :
    discontinuousRoundMisfit x = 0 := by
  have hr : round x = -2 := round_eq_iff.mpr (by
    simp only [Int.cast_neg, Int.cast_ofNat]
    constructor <;> linarith [hx.1, hx.2])
  simp only [discontinuousRoundMisfit, misfitFunctional_apply, discontinuousRoundForward,
    discontinuousRoundTarget, hr]
  norm_num

/-- Every point in `(3/2, 5/2)` satisfies `round x = 2` and therefore minimizes
`discontinuousRoundMisfit` to `0`. -/
theorem discontinuousRoundMisfit_eq_zero_of_mem_Ioo_pos
    {x : ℝ} (hx : x ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2)) :
    discontinuousRoundMisfit x = 0 := by
  have hr : round x = 2 := round_eq_iff.mpr (by
    simp only [Int.cast_ofNat]
    constructor <;> linarith [hx.1, hx.2])
  simp only [discontinuousRoundMisfit, misfitFunctional_apply, discontinuousRoundForward,
    discontinuousRoundTarget, hr]
  norm_num

/-- Outside both closed intervals `[-5/2, -3/2]` and `[3/2, 5/2]`, `round x ∉ {-2, 2}` since
`|x - round x| ≤ 1/2`, so `discontinuousRoundMisfit x` is strictly positive. -/
theorem discontinuousRoundMisfit_pos_of_notMem_Icc
    {x : ℝ} (hneg : x ∉ Set.Icc (-5 / 2 : ℝ) (-3 / 2))
    (hpos : x ∉ Set.Icc (3 / 2 : ℝ) (5 / 2)) :
    0 < discontinuousRoundMisfit x := by
  have hne : (round x : ℝ) ^ 2 ≠ 4 := by
    intro hsq
    have hsq' : (round x : ℝ) ^ 2 = (2 : ℝ) ^ 2 := by linarith
    have hcases : round x = 2 ∨ round x = -2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h2 | hm2
      · left; exact_mod_cast h2
      · right; exact_mod_cast hm2
    have habs := abs_sub_round x
    rcases hcases with hr | hr
    · rw [hr] at habs
      simp only [Int.cast_ofNat, abs_sub_le_iff] at habs
      exact hpos ⟨by linarith, by linarith⟩
    · rw [hr] at habs
      simp only [Int.cast_neg, Int.cast_ofNat, abs_sub_le_iff] at habs
      exact hneg ⟨by linarith, by linarith⟩
  simp only [discontinuousRoundMisfit, misfitFunctional_apply, discontinuousRoundForward,
    discontinuousRoundTarget]
  have hnorm : 0 < ‖(4 : ℝ) - (round x : ℝ) ^ 2‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  positivity

end BenchmarkExperiments

end Papers.arxiv_2402_00027
