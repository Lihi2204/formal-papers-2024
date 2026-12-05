module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v2, https://arxiv.org/abs/2404.00400v2, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00400.TransportMFPT

import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Parabolic Scaling for Anisotropic Transport and Mean First Passage Times

Formalizes Section 5 (`\label{s:para}`, §5.1 `\label{s:paraforward}`, §5.2 `\label{s:parabackward}`)
of Hillen–D'Orsogna–Mantooth–Lindsay (*Mean First Passage Times for Transport Equations*,
arXiv:2404.00400), connecting rank-one turning nullspaces and weighted pseudo-inverses to
parabolic rescaling of the forward and backward transport equations, order-by-order asymptotic
hierarchies, the macroscopic and microscopic anisotropic MFPT equations, and the Erratum #5
rescaling counterexamples.

## Main declarations

- **Diffusion tensor & spectral bridges**: `anisotropicDiffTensor`, `anisotropicDiffTensor_def`,
  `anisotropicDiffTensor_apply`, `isSymm_anisotropicDiffTensor`,
  `bimodalVonMisesDiffTensor_eq_vonMisesDiffTensor`,
  `anisotropicDiffTensor_bimodalVonMisesVelocityMeasure`,
  `anisotropicDiffTensor_sphereMeasure_bimodalVonMises`, `forwardTurnOp_eq_zero_iff_rankOne`,
  `backwardTurnOp_eq_zero_iff_rankOne`, `forwardTurnOp_pseudoInv_rankOne`,
  `backwardTurnOp_neg_inv_of_symm_rankOne`.
- **Parabolic rescaling & expansion**: `parabolicRescale`, `parabolicRescale_def`,
  `parabolicRescale_apply`, `parabolicMFPTRescale`, `parabolicMFPTRescale_def`,
  `parabolicMFPTRescale_apply`, `deriv_parabolicRescale`, `fderiv_parabolicRescale_apply`,
  `forwardTransportGen_parabolicRescale_iff`, `backwardTransportGen_parabolicRescale_iff`,
  `forwardScaledResidual_expansion`, `backwardScaledResidual_expansion`.
- **Forward asymptotic hierarchy (`§5.1`)**: `forwardOrderZero_iff`,
  `forwardOrderZero_eq_integral_mul`, `integral_fderiv_mul_kernel_eq_zero_of_symm`,
  `forwardOrderOne_solve`, `forwardOrderOne_unique_of_integral_eq_zero`,
  `forwardOrderTwo_eq_doubleDivTensor`.
- **Backward asymptotic hierarchy & MFPT (`§5.2`)**: `backwardOrderZero_iff`,
  `backwardOrderZero_eq_const`, `backwardOrderOne_solve`,
  `backwardOrderOne_unique_of_integral_mul_eq_zero`,
  `backwardOrderTwo_eq_doubleContractionHessian`, `anisotropicMFPT_macroScale_eq_neg_one`,
  `integral_mul_hessian_eq_anisotropicDiffTensor`, `anisotropicMFPT_of_velIndependent`.
- **Repaired rescaling, Erratum #5 & witnesses**:
  `doubleContractionHessian_parabolicMFPTRescale_eq_neg_one`, `anisotropicMFPT_microScale_repaired`,
  `doubleContractionHessian_erratumScale_eq`, `anisotropicMFPT_erratum_formula_ne_neg_one`,
  `parabolicForward_hierarchy_witness`, `parabolicBackward_hierarchy_witness`,
  `anisotropicMFPT_erratum_witness`.

## Source correspondence

- `main.tex`: Section 5 (`\label{s:para}`), `Lemma \ref{l:kernels}`,
  `Lemma \ref{l:kernels2}`, §5.1 (`\label{s:paraforward}`, `\eqref{scales}`–`\eqref{forwardlimit}`),
  and §5.2 (`\label{s:parabackward}`, `\eqref{qbackwardscaled}`–`\eqref{anisotropicMFPT3}`,
  L1089–1090).

## Formalization notes

- **Note #1** (`Lemma \ref{l:kernels2}`, L823–869): claims `ran L*` includes `⟨1⟩^⊥` with
  pseudo-inverse `-μ⁻¹` on `L²(V)`; as proved in
  `PaperLib/Analysis/PDE/RankOneTurn.lean`, `ran L* = ⟨q⟩^⊥`
  (`not_exists_rankOneTurnAdjoint_eq_of_mean_zero_witness`). The first-order backward corrector
  `\eqref{s1}` (`backwardOrderOne_solve`) holds even for non-uniform even `q` because
  `v ↦ -v · ∇_ξ S₀` is odd (`rankOneTurnAdjoint_neg_inv_of_symm`).
- **Note #5** (`main.tex`, L1081): writes `T(x) = ε² τ(ε x)` instead of `τ(ε x) = ε² T(x)`,
  i.e. `T(x) = ε⁻² τ(ε x)` (`parabolicMFPTRescale`). Under `T_err(x) = ε² τ(ε x)`,
  `𝔻(x) : ∇ ⊗ ∇ T_err(x) = -(ε⁴) ≠ -1` for `0 < ε, ε ≠ 1`
  (`doubleContractionHessian_erratumScale_eq`, `anisotropicMFPT_erratum_formula_ne_neg_one`,
  and `anisotropicMFPT_erratum_witness` giving `-(1/16) ≠ -1` at `ε = 1/2`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_00400

open KineticTransport

private lemma fderiv_const_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasFDerivAt.const_mul c).fderiv
  rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt fun h ↦ hf (by
    rw [show f = fun y ↦ c⁻¹ * (c * f y) from funext fun y ↦ by field_simp]
    exact h.const_mul c⁻¹), smul_zero]

private lemma fderiv_const_smul_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasFDerivAt.const_smul c).fderiv
  rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt fun h ↦ hf (by
    rw [show f = fun y ↦ c⁻¹ • (c • f y) from funext fun y ↦ by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]]
    exact h.const_smul c⁻¹), smul_zero]

private lemma fderiv_comp_smul_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (fun y ↦ f (c • y)) x = c • fderiv ℝ f (c • x) := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul]; exact congrFun (fderiv_const (𝕜 := ℝ) (f 0)) x
  have hsmul : ∀ x₀ : E, HasFDerivAt (fun y : E ↦ c • y) (c • ContinuousLinearMap.id ℝ E) x₀ :=
    fun x₀ ↦ (hasFDerivAt_id x₀).const_smul c
  by_cases hf : DifferentiableAt ℝ f (c • x)
  · rw [show (fun y ↦ f (c • y)) = f ∘ (fun y ↦ c • y) from rfl,
      (hf.hasFDerivAt.comp x (hsmul x)).fderiv]
    ext v; simp
  · rw [fderiv_zero_of_not_differentiableAt hf, smul_zero, fderiv_zero_of_not_differentiableAt]
    intro h
    have h1 : DifferentiableAt ℝ (fun y : E ↦ c⁻¹ • y) (c • x) :=
      ((hasFDerivAt_id (c • x)).const_smul c⁻¹).differentiableAt
    have h' : DifferentiableAt ℝ (fun y ↦ f (c • y)) (c⁻¹ • (c • x)) := by
      rwa [inv_smul_smul₀ hc]
    exact hf ((h'.comp (c • x) h1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [smul_smul, mul_inv_cancel₀ hc]))

private lemma deriv_comp_mul_const_left (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ f (c * s)) t = c * deriv f (c * t) := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hf : DifferentiableAt ℝ f (c * t)
  · rw [show (fun s ↦ f (c * s)) = f ∘ (fun s ↦ c * s) from rfl]
    exact ((hf.hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by
      simp [mul_comm])).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, mul_zero, deriv_zero_of_not_differentiableAt]
    intro h
    have h1 : DifferentiableAt ℝ (fun u ↦ c⁻¹ * u) (c * t) :=
      ((hasDerivAt_id (c * t)).const_mul c⁻¹).differentiableAt
    have hinv : DifferentiableAt ℝ (fun u ↦ f (c * (c⁻¹ * u))) (c * t) :=
      (by simpa [inv_mul_cancel_left₀ hc] using h :
        DifferentiableAt ℝ (fun s ↦ f (c * s)) (c⁻¹ * (c * t))).comp (c * t) h1
    exact hf (hinv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]))

private lemma deriv_mul_const_uncond (f : ℝ → ℝ) (c t : ℝ) :
    deriv (fun s ↦ f s * c) t = deriv f t * c := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.mul_const c).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, zero_mul, deriv_zero_of_not_differentiableAt]
    intro h; exact hf ((h.mul_const c⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]))

/-! ### 1. Anisotropic Diffusion Tensor and Rank-One Turning Spectral Bridges -/
section DiffTensorAndSpectral
/-- Anisotropic diffusion tensor `𝔻(ξ) = μ⁻¹ ∫_V (v ⊗ v) q(ξ, v) dν(v)`. -/
def anisotropicDiffTensor {X : Type*} {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (μ : ℝ) (q : X → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : X) : Matrix (Fin n) (Fin n) ℝ :=
  μ⁻¹ • Matrix.of fun i j ↦ ∫ v, v i * v j * q ξ v ∂ν

/-- Unfolding lemma for `anisotropicDiffTensor`. -/
theorem anisotropicDiffTensor_def {X : Type*} {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (μ : ℝ) (q : X → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : X) :
    anisotropicDiffTensor ν μ q ξ =
      μ⁻¹ • Matrix.of fun i j ↦ ∫ v, v i * v j * q ξ v ∂ν := rfl

/-- Entrywise evaluation of `anisotropicDiffTensor`. -/
@[simp, grind =]
theorem anisotropicDiffTensor_apply {X : Type*} {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (μ : ℝ) (q : X → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : X) (i j : Fin n) :
    anisotropicDiffTensor ν μ q ξ i j = μ⁻¹ * ∫ v, v i * v j * q ξ v ∂ν := rfl

/-- Equivalent `q(ξ, v) (v ⊗ v)` integrand form of `anisotropicDiffTensor`. -/
theorem anisotropicDiffTensor_eq_integral_mul {X : Type*} {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ℝ) (q : X → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : X) :
    anisotropicDiffTensor ν μ q ξ =
      μ⁻¹ • Matrix.of fun i j ↦ ∫ v, q ξ v * (v i * v j) ∂ν := by
  ext i j; simp only [anisotropicDiffTensor_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)

/-- Symmetry of the anisotropic diffusion tensor `𝔻(ξ)ᵀ = 𝔻(ξ)`. -/
theorem isSymm_anisotropicDiffTensor {X : Type*} {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (q : X → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : X) :
    (anisotropicDiffTensor ν μ q ξ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, anisotropicDiffTensor_apply]
  congr 1; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)

/-- Congruence of `anisotropicDiffTensor` when two turning distributions agree at `(ξ₁, ξ₂)`. -/
theorem anisotropicDiffTensor_eq_of_eq {X₁ X₂ : Type*} {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    {q₁ : X₁ → EuclideanSpace ℝ (Fin n) → ℝ} {q₂ : X₂ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ₁ : X₁} {ξ₂ : X₂} (hq : ∀ v, q₁ ξ₁ v = q₂ ξ₂ v) :
    anisotropicDiffTensor ν μ q₁ ξ₁ = anisotropicDiffTensor ν μ q₂ ξ₂ := by
  ext i j; simp only [anisotropicDiffTensor_apply]
  congr 1; exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [hq v])

/-- Identification in 2D between `bimodalVonMisesDiffTensor` and `vonMisesDiffTensor`. -/
theorem bimodalVonMisesDiffTensor_eq_vonMisesDiffTensor (σ μ : ℝ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) :
    bimodalVonMisesDiffTensor σ μ γ k =
      vonMisesDiffTensor σ μ (γ : EuclideanSpace ℝ (Fin 2)) (besselAnisotropy k) := by
  rw [bimodalVonMisesDiffTensor_eq σ μ γ hk, vonMisesDiffTensor_def, besselAnisotropy_def]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    vecOuterProd_apply, smul_eq_mul]; ring

/-- `anisotropicDiffTensor` with the 2D bimodal von Mises velocity measure equals
`bimodalVonMisesDiffTensor`. -/
theorem anisotropicDiffTensor_bimodalVonMisesVelocityMeasure {X : Type*} (σ μ : ℝ)
    (γ : X → UnitSphere 2) (k : X → ℝ) {ξ : X} (hk : 0 ≤ k ξ) :
    anisotropicDiffTensor (bimodalVonMisesVelocityMeasure σ (γ ξ) (k ξ)) μ (fun _ _ ↦ 1) ξ =
      bimodalVonMisesDiffTensor σ μ (γ ξ) (k ξ) := by
  ext i j
  rw [bimodalVonMisesDiffTensor_def, Matrix.smul_apply, smul_eq_mul,
    turnCovMatrix_apply, turnExpectation_bimodalVonMises σ (γ ξ) hk, anisotropicDiffTensor_apply]
  simp only [PiLp.zero_apply, sub_zero, mul_one]

/-- `anisotropicDiffTensor` over the 2D speed-`σ` sphere Hausdorff measure with
`bimodalVonMisesScaledDensity` equals `bimodalVonMisesDiffTensor`. -/
theorem anisotropicDiffTensor_sphereMeasure_bimodalVonMises {X : Type*} {σ : ℝ} (hσ : 0 < σ)
    (μ : ℝ) (γ : X → UnitSphere 2) (k : X → ℝ) {ξ : X} (hk : 0 ≤ k ξ) :
    anisotropicDiffTensor
        ((μHE[2 - 1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (velSphere 2 σ)) μ
        (fun η ↦ bimodalVonMisesScaledDensity σ (γ η) (k η)) ξ =
      bimodalVonMisesDiffTensor σ μ (γ ξ) (k ξ) := by
  have hmeas_q : Measurable (bimodalVonMisesScaledDensity σ (γ ξ) (k ξ)) := by
    simp_rw [show bimodalVonMisesScaledDensity σ (γ ξ) (k ξ) =
      scaledTurnDensity (by omega) σ (bimodalVonMisesTurnDensity (γ ξ) (k ξ)) from
        funext (bimodalVonMisesScaledDensity_def σ (γ ξ) (k ξ))]
    exact measurable_scaledTurnDensity (by omega) σ
      (continuous_bimodalVonMisesTurnDensity (γ ξ) (k ξ)).measurable
  have hnonneg : ∀ v, 0 ≤ bimodalVonMisesScaledDensity σ (γ ξ) (k ξ) v := fun v ↦ by
    rw [bimodalVonMisesScaledDensity_def, scaledTurnDensity_of_pos (by omega) hσ]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hσ.le _))
      (bimodalVonMisesTurnDensity_pos (γ ξ) (k ξ) _).le
  rw [← anisotropicDiffTensor_bimodalVonMisesVelocityMeasure σ μ γ k hk,
    bimodalVonMisesVelocityMeasure_eq_sphereVelocityMeasure hσ (γ ξ) hk,
    sphereVelocityMeasure_def]
  ext i j
  simp only [anisotropicDiffTensor_apply, mul_one]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_q.ennreal_ofReal
    (ae_of_all _ fun v ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hnonneg v), smul_eq_mul, mul_comm]

section RankOneTurnBridges
variable {E V : Type*} [MeasurableSpace V]

/-- **Nullspace of `forwardTurnOp`**: when `K x v v' = q x v`, `μ ≠ 0`, and `∫ q(x, ·) dν = 1`,
`forwardTurnOp ν μ K φ x = 0` iff `φ x = c • q x` for some scalar `c : ℝ`. -/
theorem forwardTurnOp_eq_zero_iff_rankOne {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {K : E → V → V → ℝ} {q : E → V → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    (φ : E → V → ℝ) {x : E} (hq : ∫ v, q x v ∂ν = 1) :
    forwardTurnOp ν μ K φ x = 0 ↔ ∃ c : ℝ, φ x = c • q x := by
  rw [show forwardTurnOp ν μ K φ x = rankOneTurnOp ν μ (q x) (φ x) from
      funext (forwardTurnOp_rankOne_eq ν μ hK φ x),
    rankOneTurnOp_eq_zero_iff hμ hq]

/-- **Nullspace of `backwardTurnOp`**: when `K x v v' = q x v`, `μ ≠ 0`, and `∫ q(x, ·) dν = 1`,
`backwardTurnOp ν μ K φ x = 0` iff `φ x` is constant in `v`. -/
theorem backwardTurnOp_eq_zero_iff_rankOne {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {K : E → V → V → ℝ} {q : E → V → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    (φ : E → V → ℝ) {x : E} (hq : ∫ v, q x v ∂ν = 1) :
    backwardTurnOp ν μ K φ x = 0 ↔ ∃ c : ℝ, φ x = fun _ ↦ c := by
  rw [show backwardTurnOp ν μ K φ x = rankOneTurnAdjoint ν μ (q x) (φ x) from
      funext (backwardTurnOp_rankOne_eq ν μ hK φ x),
    rankOneTurnAdjoint_eq_zero_iff hμ hq]

/-- **Forward pseudo-inverse bridge**: for `K x v v' = q x v`, `μ ≠ 0`, and mean-zero
`∫ v, φ x v ∂ν = 0`, `forwardTurnOp` maps `-(μ⁻¹) * φ` at `x` back to `φ x`. -/
theorem forwardTurnOp_pseudoInv_rankOne {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {K : E → V → V → ℝ} {q : E → V → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    {φ : E → V → ℝ} {x : E} (hφ : ∫ v, φ x v ∂ν = 0) :
    forwardTurnOp ν μ K (fun y v ↦ -(μ⁻¹) * φ y v) x = φ x := by
  rw [show forwardTurnOp ν μ K (fun y v ↦ -(μ⁻¹) * φ y v) x =
      rankOneTurnOp ν μ (q x) (-(μ⁻¹) • φ x) from
    funext fun v ↦ by rw [forwardTurnOp_rankOne_eq ν μ hK _ x v]; rfl]
  exact rankOneTurnOp_pseudoInv hμ (q x) hφ

/-- **Backward symmetric pseudo-inverse bridge**: for `K x v v' = q x v` with even
`q x (-v) = q x v` on negation-invariant `ν`, odd `f x (-v) = -f x v`, and
`Integrable (fun v ↦ q x v * f x v) ν`, `backwardTurnOp` maps `-(μ⁻¹) * f` at `x` to `f x`. -/
theorem backwardTurnOp_neg_inv_of_symm_rankOne [Neg V] [MeasurableNeg V] {ν : Measure V}
    (hν : Measure.map (fun v : V ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0)
    {K : E → V → V → ℝ} {q : E → V → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    {f : E → V → ℝ} {x : E} (hq_even : ∀ v, q x (-v) = q x v)
    (hf_odd : ∀ v, f x (-v) = -f x v) (hint : Integrable (fun v ↦ q x v * f x v) ν) :
    backwardTurnOp ν μ K (fun y v ↦ -(μ⁻¹) * f y v) x = f x := by
  rw [show backwardTurnOp ν μ K (fun y v ↦ -(μ⁻¹) * f y v) x =
      rankOneTurnAdjoint ν μ (q x) (-(μ⁻¹) • f x) from
    funext fun v ↦ by rw [backwardTurnOp_rankOne_eq ν μ hK _ x v]; rfl]
  exact rankOneTurnAdjoint_neg_inv_of_symm hν hμ hq_even hf_odd hint
end RankOneTurnBridges
end DiffTensorAndSpectral

/-! ### 2. Parabolic Rescaling and Perturbation Expansion -/
section ParabolicRescaling
/-- Parabolic coordinate rescaling `(x, v, t) ↦ P (ε • x) v (ε ^ 2 * t)`. -/
def parabolicRescale {E V F : Type*} [SMul ℝ E] (ε : ℝ) (P : E → V → ℝ → F)
    (x : E) (v : V) (t : ℝ) : F :=
  P (ε • x) v (ε ^ 2 * t)

/-- Function-level unfolding lemma for `parabolicRescale`. -/
theorem parabolicRescale_def {E V F : Type*} [SMul ℝ E] (ε : ℝ) (P : E → V → ℝ → F) :
    parabolicRescale ε P = fun x v t ↦ P (ε • x) v (ε ^ 2 * t) := rfl

/-- Pointwise evaluation lemma for `parabolicRescale`. -/
@[simp, grind =]
theorem parabolicRescale_apply {E V F : Type*} [SMul ℝ E] (ε : ℝ) (P : E → V → ℝ → F)
    (x : E) (v : V) (t : ℝ) :
    parabolicRescale ε P x v t = P (ε • x) v (ε ^ 2 * t) := rfl

/-- Parabolic rescaling with factor `1` is the identity. -/
@[simp]
theorem parabolicRescale_one {E V F : Type*} [MulAction ℝ E] (P : E → V → ℝ → F) :
    parabolicRescale 1 P = P := by ext x v t; simp

/-- Composition law for parabolic rescaling under multiplicative scaling factors. -/
theorem parabolicRescale_mul {E V F : Type*} [MulAction ℝ E] (ε₁ ε₂ : ℝ)
    (P : E → V → ℝ → F) :
    parabolicRescale ε₁ (parabolicRescale ε₂ P) = parabolicRescale (ε₂ * ε₁) P := by
  ext x v t; simp only [parabolicRescale_apply, smul_smul, mul_pow]; ring_nf

/-- Inverse-square parabolic MFPT rescaling `x ↦ ε ^ (-2 : ℤ) * τ (ε • x)`. -/
def parabolicMFPTRescale {E : Type*} [SMul ℝ E] (ε : ℝ) (τ : E → ℝ) (x : E) : ℝ :=
  ε ^ (-2 : ℤ) * τ (ε • x)

/-- Function-level unfolding lemma for `parabolicMFPTRescale`. -/
theorem parabolicMFPTRescale_def {E : Type*} [SMul ℝ E] (ε : ℝ) (τ : E → ℝ) :
    parabolicMFPTRescale ε τ = fun x ↦ ε ^ (-2 : ℤ) * τ (ε • x) := rfl

/-- Pointwise evaluation lemma for `parabolicMFPTRescale`. -/
@[simp, grind =]
theorem parabolicMFPTRescale_apply {E : Type*} [SMul ℝ E] (ε : ℝ) (τ : E → ℝ) (x : E) :
    parabolicMFPTRescale ε τ x = ε ^ (-2 : ℤ) * τ (ε • x) := rfl

/-- Division form `parabolicMFPTRescale ε τ x = τ (ε • x) / ε ^ 2`. -/
theorem parabolicMFPTRescale_eq_div {E : Type*} [SMul ℝ E] (ε : ℝ) (τ : E → ℝ) (x : E) :
    parabolicMFPTRescale ε τ x = τ (ε • x) / ε ^ 2 := by
  simp only [parabolicMFPTRescale_apply, zpow_neg, zpow_two, inv_mul_eq_div, sq]

/-- Inverse relation `ε ^ 2 * parabolicMFPTRescale ε τ x = τ (ε • x)` for `ε ≠ 0`. -/
theorem mul_parabolicMFPTRescale {E : Type*} [SMul ℝ E] {ε : ℝ} (hε : ε ≠ 0) (τ : E → ℝ)
    (x : E) : ε ^ 2 * parabolicMFPTRescale ε τ x = τ (ε • x) := by
  rw [parabolicMFPTRescale_eq_div, mul_div_cancel₀ _ (pow_ne_zero 2 hε)]

/-- Parabolic MFPT rescaling with factor `1` is the identity. -/
@[simp]
theorem parabolicMFPTRescale_one {E : Type*} [MulAction ℝ E] (τ : E → ℝ) :
    parabolicMFPTRescale 1 τ = τ := by ext x; simp

/-- Composition law for parabolic MFPT rescaling under multiplicative scaling factors. -/
theorem parabolicMFPTRescale_mul {E : Type*} [MulAction ℝ E] (ε₁ ε₂ : ℝ) (τ : E → ℝ) :
    parabolicMFPTRescale ε₁ (parabolicMFPTRescale ε₂ τ) = parabolicMFPTRescale (ε₂ * ε₁) τ := by
  ext x; simp only [parabolicMFPTRescale_apply, smul_smul, mul_zpow]; ring

section RescaledDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time derivative of `parabolicRescale ε P`: `∂_t p(x, v, t) = ε² ∂_τ P(ε x, v, ε² t)`. -/
theorem deriv_parabolicRescale {V : Type*} (ε : ℝ) (P : E → V → ℝ → ℝ) (x : E) (v : V)
    (t : ℝ) :
    deriv (parabolicRescale ε P x v) t = ε ^ 2 * deriv (P (ε • x) v) (ε ^ 2 * t) := by
  rw [show parabolicRescale ε P x v = fun s ↦ P (ε • x) v (ε ^ 2 * s) from rfl]
  exact deriv_comp_mul_const_left (ε ^ 2) (P (ε • x) v) t

/-- Spatial directional derivative of `parabolicRescale ε P`:
`w · ∇_x p(x, v, t) = ε (w · ∇_ξ P)(ε x, v, ε² t)`. -/
theorem fderiv_parabolicRescale_apply {V : Type*} (ε : ℝ) (P : E → V → ℝ → ℝ) (x w : E)
    (v : V) (t : ℝ) :
    fderiv ℝ (fun y ↦ parabolicRescale ε P y v t) x w =
      ε * fderiv ℝ (fun η ↦ P η v (ε ^ 2 * t)) (ε • x) w := by
  rw [show (fun y ↦ parabolicRescale ε P y v t) = fun y ↦ P (ε • y) v (ε ^ 2 * t) from rfl,
    fderiv_comp_smul_eq ε (fun η ↦ P η v (ε ^ 2 * t)) x, smul_apply, smul_eq_mul]

/-- Time-plus-advection operator applied to `parabolicRescale ε P`. -/
theorem parabolicRescale_forwardTransport_lhs (ε : ℝ) (P : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    deriv (parabolicRescale ε P x v) t + fderiv ℝ (fun y ↦ parabolicRescale ε P y v t) x v =
      ε ^ 2 * deriv (P (ε • x) v) (ε ^ 2 * t) +
        ε * fderiv ℝ (fun η ↦ P η v (ε ^ 2 * t)) (ε • x) v := by
  rw [deriv_parabolicRescale, fderiv_parabolicRescale_apply]

/-- Time-minus-advection operator applied to `parabolicRescale ε S`. -/
theorem parabolicRescale_backwardTransport_lhs (ε : ℝ) (S : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    deriv (parabolicRescale ε S x v) t - fderiv ℝ (fun y ↦ parabolicRescale ε S y v t) x v =
      ε ^ 2 * deriv (S (ε • x) v) (ε ^ 2 * t) -
        ε * fderiv ℝ (fun η ↦ S η v (ε ^ 2 * t)) (ε • x) v := by
  rw [deriv_parabolicRescale, fderiv_parabolicRescale_apply]

/-- **Rescaled forward transport equation**: under `K x v v' = qMacro (ε • x) v`,
`∂_t p = forwardTransportGen p` at `(x, v, t)` iff
`ε² ∂_τ P + ε (v · ∇_ξ P) = rankOneTurnOp qMacro P` at `(ε • x, v, ε² * t)`. -/
theorem forwardTransportGen_parabolicRescale_iff [MeasurableSpace E] {ν : Measure E} (μ ε : ℝ)
    {K : E → E → E → ℝ} {qMacro : E → E → ℝ} (hK : ∀ x v v', K x v v' = qMacro (ε • x) v)
    (P : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    deriv (parabolicRescale ε P x v) t =
        forwardTransportGen ν μ K (fun y w ↦ parabolicRescale ε P y w t) x v ↔
      ε ^ 2 * deriv (P (ε • x) v) (ε ^ 2 * t) +
          ε * fderiv ℝ (fun η ↦ P η v (ε ^ 2 * t)) (ε • x) v =
        rankOneTurnOp ν μ (qMacro (ε • x)) (fun w ↦ P (ε • x) w (ε ^ 2 * t)) v := by
  rw [forwardTransportGen_apply,
    forwardTurnOp_rankOne_eq ν μ (q := fun y ↦ qMacro (ε • y)) hK _ x v,
    eq_neg_add_iff_add_eq, add_comm, parabolicRescale_forwardTransport_lhs]
  simp only [parabolicRescale_apply]

/-- **Rescaled backward transport equation**: under `K x v v' = qMacro (ε • x) v`,
`∂_t s = backwardTransportGen s` at `(x, v, t)` iff
`ε² ∂_τ S - ε (v · ∇_ξ S) = rankOneTurnAdjoint qMacro S` at `(ε • x, v, ε² * t)`. -/
theorem backwardTransportGen_parabolicRescale_iff [MeasurableSpace E] {ν : Measure E} (μ ε : ℝ)
    {K : E → E → E → ℝ} {qMacro : E → E → ℝ} (hK : ∀ x v v', K x v v' = qMacro (ε • x) v)
    (S : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    deriv (parabolicRescale ε S x v) t =
        backwardTransportGen ν μ K (fun y w ↦ parabolicRescale ε S y w t) x v ↔
      ε ^ 2 * deriv (S (ε • x) v) (ε ^ 2 * t) -
          ε * fderiv ℝ (fun η ↦ S η v (ε ^ 2 * t)) (ε • x) v =
        rankOneTurnAdjoint ν μ (qMacro (ε • x)) (fun w ↦ S (ε • x) w (ε ^ 2 * t)) v := by
  rw [backwardTransportGen_apply,
    backwardTurnOp_rankOne_eq ν μ (q := fun y ↦ qMacro (ε • y)) hK _ x v,
    ← parabolicRescale_backwardTransport_lhs ε S x v t]
  simp only [parabolicRescale_apply]; constructor <;> intro h <;> linarith
end RescaledDerivatives

section PerturbationExpansion
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]

private lemma deriv_three_term_expansion (ε : ℝ) (f₀ f₁ f₂ : ℝ → ℝ) (τ : ℝ)
    (hf₀ : DifferentiableAt ℝ f₀ τ) (hf₁ : DifferentiableAt ℝ f₁ τ)
    (hf₂ : DifferentiableAt ℝ f₂ τ) :
    deriv (fun σ ↦ f₀ σ + ε * f₁ σ + ε ^ 2 * f₂ σ) τ =
      deriv f₀ τ + ε * deriv f₁ τ + ε ^ 2 * deriv f₂ τ := by
  convert ((hf₀.hasDerivAt.add (hf₁.hasDerivAt.const_mul ε)).add
    (hf₂.hasDerivAt.const_mul (ε ^ 2))).deriv using 1

private lemma fderiv_three_term_expansion_apply (ε : ℝ) (g₀ g₁ g₂ : E → ℝ) (ξ w : E)
    (hg₀ : DifferentiableAt ℝ g₀ ξ) (hg₁ : DifferentiableAt ℝ g₁ ξ)
    (hg₂ : DifferentiableAt ℝ g₂ ξ) :
    fderiv ℝ (fun η ↦ g₀ η + ε * g₁ η + ε ^ 2 * g₂ η) ξ w =
      fderiv ℝ g₀ ξ w + ε * fderiv ℝ g₁ ξ w + ε ^ 2 * fderiv ℝ g₂ ξ w := by
  have hd := ((hg₀.hasFDerivAt.add (hg₁.hasFDerivAt.const_mul ε)).add
    (hg₂.hasFDerivAt.const_mul (ε ^ 2))).fderiv
  rw [show (fun η ↦ g₀ η + ε * g₁ η + ε ^ 2 * g₂ η) =
    (g₀ + fun y ↦ ε * g₁ y) + fun y ↦ ε ^ 2 * g₂ y from rfl, hd]
  simp [add_apply, smul_apply, smul_eq_mul]

/-- **Power-of-`ε` expansion of the scaled forward residual**: for `P = p₀ + ε p₁ + ε² p₂`,
decomposes `ε² ∂_τ P + ε D_w P - rankOneTurnOp ν μ (q ξ) P` into `ε⁰` through `ε⁴` terms. -/
theorem forwardScaledResidual_expansion {ν : Measure V} (μ ε : ℝ) (q : E → V → ℝ)
    (p₀ p₁ p₂ : E → V → ℝ → ℝ) (ξ : E) (v : V) (τ : ℝ) (w : E)
    (ht₀ : DifferentiableAt ℝ (p₀ ξ v) τ) (ht₁ : DifferentiableAt ℝ (p₁ ξ v) τ)
    (ht₂ : DifferentiableAt ℝ (p₂ ξ v) τ)
    (hx₀ : DifferentiableAt ℝ (fun η ↦ p₀ η v τ) ξ)
    (hx₁ : DifferentiableAt ℝ (fun η ↦ p₁ η v τ) ξ)
    (hx₂ : DifferentiableAt ℝ (fun η ↦ p₂ η v τ) ξ)
    (hi₀ : Integrable (fun u ↦ p₀ ξ u τ) ν) (hi₁ : Integrable (fun u ↦ p₁ ξ u τ) ν)
    (hi₂ : Integrable (fun u ↦ p₂ ξ u τ) ν) :
    let P : E → V → ℝ → ℝ := fun η u σ ↦ p₀ η u σ + ε * p₁ η u σ + ε ^ 2 * p₂ η u σ
    ε ^ 2 * deriv (fun σ ↦ P ξ v σ) τ + ε * fderiv ℝ (fun η ↦ P η v τ) ξ w -
        rankOneTurnOp ν μ (q ξ) (fun u ↦ P ξ u τ) v =
      -(rankOneTurnOp ν μ (q ξ) (fun u ↦ p₀ ξ u τ) v) +
        ε * (fderiv ℝ (fun η ↦ p₀ η v τ) ξ w - rankOneTurnOp ν μ (q ξ) (fun u ↦ p₁ ξ u τ) v) +
        ε ^ 2 * (deriv (fun σ ↦ p₀ ξ v σ) τ + fderiv ℝ (fun η ↦ p₁ η v τ) ξ w -
          rankOneTurnOp ν μ (q ξ) (fun u ↦ p₂ ξ u τ) v) +
        ε ^ 3 * (deriv (fun σ ↦ p₁ ξ v σ) τ + fderiv ℝ (fun η ↦ p₂ η v τ) ξ w) +
        ε ^ 4 * deriv (fun σ ↦ p₂ ξ v σ) τ := by
  intro P
  have hL : rankOneTurnOp ν μ (q ξ) (fun u ↦ P ξ u τ) v =
      rankOneTurnOp ν μ (q ξ) (fun u ↦ p₀ ξ u τ) v +
        ε * rankOneTurnOp ν μ (q ξ) (fun u ↦ p₁ ξ u τ) v +
        ε ^ 2 * rankOneTurnOp ν μ (q ξ) (fun u ↦ p₂ ξ u τ) v := by
    have hfn : (fun u ↦ P ξ u τ) =
        (fun u ↦ p₀ ξ u τ) + (ε • (fun u ↦ p₁ ξ u τ) + ε ^ 2 • (fun u ↦ p₂ ξ u τ)) := by
      ext u; simp [P, smul_eq_mul, add_assoc]
    rw [hfn, rankOneTurnOp_add μ (q ξ) hi₀ ((hi₁.smul ε).add (hi₂.smul (ε ^ 2))),
      rankOneTurnOp_add μ (q ξ) (hi₁.smul ε) (hi₂.smul (ε ^ 2)), rankOneTurnOp_smul,
      rankOneTurnOp_smul]
    simp [smul_eq_mul, add_assoc]
  rw [show (fun σ ↦ P ξ v σ) = fun σ ↦ p₀ ξ v σ + ε * p₁ ξ v σ + ε ^ 2 * p₂ ξ v σ from rfl,
    show (fun η ↦ P η v τ) = fun η ↦ p₀ η v τ + ε * p₁ η v τ + ε ^ 2 * p₂ η v τ from rfl,
    deriv_three_term_expansion ε _ _ _ τ ht₀ ht₁ ht₂,
    fderiv_three_term_expansion_apply ε _ _ _ ξ w hx₀ hx₁ hx₂, hL]; ring

/-- **Power-of-`ε` expansion of the scaled backward residual**: for `S = s₀ + ε s₁ + ε² s₂`,
decomposes `ε² ∂_τ S - ε D_w S - rankOneTurnAdjoint ν μ (q ξ) S` into `ε⁰` through `ε⁴` terms. -/
theorem backwardScaledResidual_expansion {ν : Measure V} (μ ε : ℝ) (q : E → V → ℝ)
    (s₀ s₁ s₂ : E → V → ℝ → ℝ) (ξ : E) (v : V) (τ : ℝ) (w : E)
    (ht₀ : DifferentiableAt ℝ (s₀ ξ v) τ) (ht₁ : DifferentiableAt ℝ (s₁ ξ v) τ)
    (ht₂ : DifferentiableAt ℝ (s₂ ξ v) τ)
    (hx₀ : DifferentiableAt ℝ (fun η ↦ s₀ η v τ) ξ)
    (hx₁ : DifferentiableAt ℝ (fun η ↦ s₁ η v τ) ξ)
    (hx₂ : DifferentiableAt ℝ (fun η ↦ s₂ η v τ) ξ)
    (hi₀ : Integrable (fun u ↦ q ξ u * s₀ ξ u τ) ν)
    (hi₁ : Integrable (fun u ↦ q ξ u * s₁ ξ u τ) ν)
    (hi₂ : Integrable (fun u ↦ q ξ u * s₂ ξ u τ) ν) :
    let S : E → V → ℝ → ℝ := fun η u σ ↦ s₀ η u σ + ε * s₁ η u σ + ε ^ 2 * s₂ η u σ
    ε ^ 2 * deriv (fun σ ↦ S ξ v σ) τ - ε * fderiv ℝ (fun η ↦ S η v τ) ξ w -
        rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ S ξ u τ) v =
      -(rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₀ ξ u τ) v) +
        ε * (-fderiv ℝ (fun η ↦ s₀ η v τ) ξ w -
          rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₁ ξ u τ) v) +
        ε ^ 2 * (deriv (fun σ ↦ s₀ ξ v σ) τ - fderiv ℝ (fun η ↦ s₁ η v τ) ξ w -
          rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₂ ξ u τ) v) +
        ε ^ 3 * (deriv (fun σ ↦ s₁ ξ v σ) τ - fderiv ℝ (fun η ↦ s₂ η v τ) ξ w) +
        ε ^ 4 * deriv (fun σ ↦ s₂ ξ v σ) τ := by
  intro S
  have hL : rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ S ξ u τ) v =
      rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₀ ξ u τ) v +
        ε * rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₁ ξ u τ) v +
        ε ^ 2 * rankOneTurnAdjoint ν μ (q ξ) (fun u ↦ s₂ ξ u τ) v := by
    have hfn : (fun u ↦ S ξ u τ) =
        (fun u ↦ s₀ ξ u τ) + (ε • (fun u ↦ s₁ ξ u τ) + ε ^ 2 • (fun u ↦ s₂ ξ u τ)) := by
      ext u; simp [S, smul_eq_mul, add_assoc]
    have hi₁' : Integrable (fun u ↦ q ξ u * (ε • fun u' ↦ s₁ ξ u' τ) u) ν :=
      (hi₁.const_mul ε).congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul]; ring)
    have hi₂' : Integrable (fun u ↦ q ξ u * (ε ^ 2 • fun u' ↦ s₂ ξ u' τ) u) ν :=
      (hi₂.const_mul (ε ^ 2)).congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul]; ring)
    have h12 : Integrable (fun u ↦ q ξ u * (ε • (fun u' ↦ s₁ ξ u' τ) +
        ε ^ 2 • (fun u' ↦ s₂ ξ u' τ)) u) ν :=
      (hi₁'.add hi₂').congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul]; ring)
    rw [hfn, rankOneTurnAdjoint_add μ hi₀ h12, rankOneTurnAdjoint_add μ hi₁' hi₂',
      rankOneTurnAdjoint_smul, rankOneTurnAdjoint_smul]; simp [smul_eq_mul, add_assoc]
  rw [show (fun σ ↦ S ξ v σ) = fun σ ↦ s₀ ξ v σ + ε * s₁ ξ v σ + ε ^ 2 * s₂ ξ v σ from rfl,
    show (fun η ↦ S η v τ) = fun η ↦ s₀ η v τ + ε * s₁ η v τ + ε ^ 2 * s₂ η v τ from rfl,
    deriv_three_term_expansion ε _ _ _ τ ht₀ ht₁ ht₂,
    fderiv_three_term_expansion_apply ε _ _ _ ξ w hx₀ hx₁ hx₂, hL]; ring
end PerturbationExpansion
end ParabolicRescaling

/-! ### 3. Forward Asymptotic Hierarchy (`\eqref{p0}`, `\eqref{p1}`, `\eqref{forwardlimit}`) -/
section ForwardHierarchy
variable {E V : Type*} [MeasurableSpace V]

/-- **Leading-order (`ε⁰`) forward equation**: for `μ ≠ 0` and `∫ q(ξ, ·) dν = 1`,
`rankOneTurnOp ν μ (q ξ) (p₀ ξ · τ) = 0` iff `p₀ ξ v τ = c * q ξ v` for some `c : ℝ`. -/
theorem forwardOrderZero_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ)
    (p₀ : E → V → ℝ → ℝ) (ξ : E) (τ : ℝ) (hq_unit : ∫ v, q ξ v ∂ν = 1) :
    rankOneTurnOp ν μ (q ξ) (fun v ↦ p₀ ξ v τ) = 0 ↔
      ∃ c : ℝ, ∀ v, p₀ ξ v τ = c * q ξ v := by
  rw [rankOneTurnOp_eq_zero_iff hμ hq_unit]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun v ↦ by simpa [smul_eq_mul] using congrFun hc v⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun v ↦ by simpa [smul_eq_mul] using hc v⟩⟩

/-- Identification `p₀ ξ v τ = (∫ v', p₀ ξ v' τ ∂ν) * q ξ v` when `rankOneTurnOp` vanishes. -/
theorem forwardOrderZero_eq_integral_mul {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ)
    (p₀ : E → V → ℝ → ℝ) (ξ : E) (τ : ℝ)
    (h0 : rankOneTurnOp ν μ (q ξ) (fun v ↦ p₀ ξ v τ) = 0) :
    ∀ v, p₀ ξ v τ = (∫ v', p₀ ξ v' τ ∂ν) * q ξ v := fun v ↦ by
  simpa [smul_eq_mul] using congrFun (eq_integral_smul_of_rankOneTurnOp_eq_zero hμ h0) v

section OrderOneAndTwo
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- **Forward `ε¹` solvability**: if `ν` is negation-invariant and `q η (-v) = q η v` near `ξ`,
then `v ↦ fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v` is odd and integrates to `0` over `ν`. -/
theorem integral_fderiv_mul_kernel_eq_zero_of_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) (q : E → E → ℝ) (pHat₀ : E → ℝ → ℝ)
    (ξ : E) (τ : ℝ) (hq_even : ∀ᶠ η in 𝓝 ξ, ∀ v, q η (-v) = q η v)
    (hint : Integrable (fun v ↦ fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v) ν) :
    ∫ v, fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v ∂ν = 0 := by
  have hodd : ∀ v, fderiv ℝ (fun η ↦ pHat₀ η τ * q η (-v)) ξ (-v) =
      -fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v := fun v ↦ by
    have hev : (fun η ↦ pHat₀ η τ * q η (-v)) =ᶠ[𝓝 ξ] fun η ↦ pHat₀ η τ * q η v :=
      hq_even.mono fun η hη ↦ by simp only [hη v]
    rw [hev.fderiv_eq, map_neg]
  simpa using integral_mul_eq_zero_of_symm hν (q := fun _ ↦ (1 : ℝ))
    (f := fun v ↦ fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v) (fun _ ↦ rfl) hodd
    (by simpa using hint)

/-- **First-order (`ε¹`) forward corrector**: under negation-invariant `ν`, `μ ≠ 0`, and even
`q η (-v) = q η v` near `ξ`, `p₁ η v σ = -(μ⁻¹) * D_v (pHat₀ · σ * q · v) η` solves the `ε¹`
forward balance equation. -/
theorem forwardOrderOne_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0) (q : E → E → ℝ)
    (p₀ : E → E → ℝ → ℝ) (pHat₀ : E → ℝ → ℝ) (ξ : E) (τ : ℝ)
    (hq_even : ∀ᶠ η in 𝓝 ξ, ∀ v, q η (-v) = q η v)
    (hp0 : ∀ v, ∀ᶠ η in 𝓝 ξ, p₀ η v τ = pHat₀ η τ * q η v)
    (hint : Integrable (fun v ↦ fderiv ℝ (fun η ↦ pHat₀ η τ * q η v) ξ v) ν) :
    let p₁ : E → E → ℝ → ℝ := fun η v σ ↦ -(μ⁻¹) * fderiv ℝ (fun ζ ↦ pHat₀ ζ σ * q ζ v) η v
    ∀ v, fderiv ℝ (fun η ↦ p₀ η v τ) ξ v = rankOneTurnOp ν μ (q ξ) (fun w ↦ p₁ ξ w τ) v := by
  intro p₁ v
  have h0 := integral_fderiv_mul_kernel_eq_zero_of_symm hν q pHat₀ ξ τ hq_even hint
  have hv := congrFun (rankOneTurnOp_pseudoInv hμ (q ξ) h0) v
  rw [← EventuallyEq.fderiv_eq (hp0 v)] at hv; exact hv.symm

/-- Uniqueness of the mean-zero `ε¹` forward corrector (`∫ p₁ dν = 0`). -/
theorem forwardOrderOne_unique_of_integral_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ) (p₀ p₁ : E → V → ℝ → ℝ) (ξ : E)
    (τ : ℝ) (f : V → E) (hp1_zero : ∫ v, p₁ ξ v τ ∂ν = 0)
    (hf : rankOneTurnOp ν μ (q ξ) (fun w ↦ p₁ ξ w τ) =
      fun v ↦ fderiv ℝ (fun η ↦ p₀ η v τ) ξ (f v)) :
    ∀ v, p₁ ξ v τ = -(μ⁻¹) * fderiv ℝ (fun η ↦ p₀ η v τ) ξ (f v) := fun v ↦ by
  simpa [smul_eq_mul] using congrFun (rankOneTurnOp_eq_of_integral_eq_zero hμ hp1_zero hf) v

private lemma vectorDiv_const_smul_uncond (c : ℝ) (J : Euc → Euc) (x : Euc) :
    vectorDiv (fun y ↦ c • J y) x = c * vectorDiv J x := by
  rw [vectorDiv_apply, vectorDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_const_smul_eq, smul_apply, PiLp.smul_apply, smul_eq_mul]

private lemma tensorDiv_const_smul_uncond (c : ℝ) (M : Euc → Matrix (Fin n) (Fin n) ℝ)
    (x : Euc) : tensorDiv (fun y ↦ c • M y) x = c • tensorDiv M x := by
  ext i; simp only [tensorDiv_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_const_mul_eq, smul_apply, smul_eq_mul]

private lemma doubleDivTensor_const_smul_uncond (c : ℝ)
    (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) :
    doubleDivTensor (fun y ↦ c • M y) x = c * doubleDivTensor M x := by
  rw [doubleDivTensor_def, show tensorDiv (fun y ↦ c • M y) = fun y ↦ c • tensorDiv M y from
      funext (tensorDiv_const_smul_uncond c M),
    vectorDiv_const_smul_uncond, doubleDivTensor_def]

/-- Bridge expressing `∇_ξ ⊗ ∇_ξ : (pHat₀(ξ, τ) 𝔻(ξ))` as
`μ⁻¹ ∫_V (v ⊗ v : ∇_ξ ⊗ ∇_ξ)(pHat₀(ξ, τ) q(ξ, v)) dν`. -/
theorem doubleDivTensor_smul_anisotropicDiffTensor_eq {ν : Measure Euc} (μ : ℝ)
    (q : Euc → Euc → ℝ) (pHat₀ : Euc → ℝ → ℝ) {ξ : Euc} (τ : ℝ) {U : Set Euc}
    (hU_open : IsOpen U) (hξU : ξ ∈ U)
    (hΘ_ij_int : ∀ i j : Fin n, ∀ y ∈ U,
      Integrable (fun v : Euc ↦ v i * v j * (pHat₀ y τ * q y v)) ν)
    (hF'_ij_meas : ∀ i j : Fin n, ∀ y ∈ U, AEStronglyMeasurable
      (fun v : Euc ↦ fderiv ℝ (fun z ↦ (v i * v j) * (pHat₀ z τ * q z v)) y) ν)
    {b₁ : Fin n → Fin n → Euc → ℝ} (hb₁_int : ∀ i j : Fin n, Integrable (b₁ i j) ν)
    (hb₁ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U,
      ‖(v i * v j) • fderiv ℝ (fun z ↦ pHat₀ z τ * q z v) y‖ ≤ b₁ i j v)
    (hdiff₁ : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ pHat₀ z τ * q z v) y)
    (hF''_ij_meas : ∀ i j : Fin n, AEStronglyMeasurable (fun v : Euc ↦
      fderiv ℝ (fun y ↦ (v i * v j) *
        fderiv ℝ (fun z ↦ pHat₀ z τ * q z v) y (EuclideanSpace.single j 1)) ξ) ν)
    {b₂ : Fin n → Fin n → Euc → ℝ} (hb₂_int : ∀ i j : Fin n, Integrable (b₂ i j) ν)
    (hb₂ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ (v i * v j) *
      fderiv ℝ (fun w ↦ pHat₀ w τ * q w v) z (EuclideanSpace.single j 1)) y‖ ≤ b₂ i j v)
    (hdiff₂ : ∀ j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun w ↦ pHat₀ w τ * q w v) z (EuclideanSpace.single j 1)) y)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ pHat₀ y τ * q y v) ξ)
    (hvvΘ''_int : ∀ i j : Fin n, Integrable (fun v : Euc ↦ (v i * v j) *
      fderiv ℝ (fderiv ℝ (fun y ↦ pHat₀ y τ * q y v)) ξ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ν) :
    doubleDivTensor (fun η ↦ pHat₀ η τ • anisotropicDiffTensor ν μ q η) ξ =
      μ⁻¹ * ∫ v, fderiv ℝ (fderiv ℝ (fun η ↦ pHat₀ η τ * q η v)) ξ v v ∂ν := by
  have hmat : (fun η ↦ pHat₀ η τ • anisotropicDiffTensor ν μ q η) =
      fun η ↦ μ⁻¹ • Matrix.of fun i j ↦ ∫ v, v i * v j * (pHat₀ η τ * q η v) ∂ν := by
    ext η i j
    simp only [Matrix.smul_apply, anisotropicDiffTensor_apply, Matrix.of_apply, smul_eq_mul]
    rw [show (fun v : Euc ↦ v i * v j * (pHat₀ η τ * q η v)) =
        fun v ↦ pHat₀ η τ * (v i * v j * q η v) from funext fun _ ↦ by ring,
      integral_const_mul]
    ring
  rw [hmat, doubleDivTensor_const_smul_uncond,
    doubleDivTensor_outer_eq_integral_hessian hU_open hξU hΘ_ij_int hF'_ij_meas hb₁_int hb₁
      hdiff₁ hF''_ij_meas hb₂_int hb₂ hdiff₂ hΘ_c2 hvvΘ''_int]

/-- **Parabolic limit of the forward transport equation**: integrating `∂_τ p₀ + D_v p₁ = L p₂`
over `ν` eliminates `L p₂`, and substituting the `ε⁰` and `ε¹` forms yields the anisotropic
diffusion equation `∂_τ pHat₀(ξ, τ) = doubleDivTensor (fun η ↦ pHat₀ η τ • 𝔻 η) ξ`. -/
theorem forwardOrderTwo_eq_doubleDivTensor {ν : Measure Euc} (μ : ℝ) (q : Euc → Euc → ℝ)
    (p₀ p₁ p₂ : Euc → Euc → ℝ → ℝ) (pHat₀ : Euc → ℝ → ℝ) {ξ : Euc} (τ : ℝ)
    {U : Set Euc} (hU_open : IsOpen U) (hξU : ξ ∈ U)
    (hq_int : Integrable (q ξ) ν) (hq_unit : ∫ v, q ξ v ∂ν = 1)
    (hp₂_int : Integrable (fun v ↦ p₂ ξ v τ) ν)
    (hpde2 : ∀ v, deriv (fun σ ↦ p₀ ξ v σ) τ + fderiv ℝ (fun η ↦ p₁ η v τ) ξ v =
      rankOneTurnOp ν μ (q ξ) (fun w ↦ p₂ ξ w τ) v)
    (hp0_t : ∀ v, ∀ᶠ σ in 𝓝 τ, p₀ ξ v σ = pHat₀ ξ σ * q ξ v)
    (hp1_eq : ∀ v, ∀ᶠ η in 𝓝 ξ,
      p₁ η v τ = -(μ⁻¹) * fderiv ℝ (fun ζ ↦ pHat₀ ζ τ * q ζ v) η v)
    (hΘ_ij_int : ∀ i j : Fin n, ∀ y ∈ U,
      Integrable (fun v : Euc ↦ v i * v j * (pHat₀ y τ * q y v)) ν)
    (hF'_ij_meas : ∀ i j : Fin n, ∀ y ∈ U, AEStronglyMeasurable
      (fun v : Euc ↦ fderiv ℝ (fun z ↦ (v i * v j) * (pHat₀ z τ * q z v)) y) ν)
    {b₁ : Fin n → Fin n → Euc → ℝ} (hb₁_int : ∀ i j : Fin n, Integrable (b₁ i j) ν)
    (hb₁ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U,
      ‖(v i * v j) • fderiv ℝ (fun z ↦ pHat₀ z τ * q z v) y‖ ≤ b₁ i j v)
    (hdiff₁ : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ pHat₀ z τ * q z v) y)
    (hF''_ij_meas : ∀ i j : Fin n, AEStronglyMeasurable (fun v : Euc ↦
      fderiv ℝ (fun y ↦ (v i * v j) *
        fderiv ℝ (fun z ↦ pHat₀ z τ * q z v) y (EuclideanSpace.single j 1)) ξ) ν)
    {b₂ : Fin n → Fin n → Euc → ℝ} (hb₂_int : ∀ i j : Fin n, Integrable (b₂ i j) ν)
    (hb₂ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ (v i * v j) *
      fderiv ℝ (fun w ↦ pHat₀ w τ * q w v) z (EuclideanSpace.single j 1)) y‖ ≤ b₂ i j v)
    (hdiff₂ : ∀ j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun w ↦ pHat₀ w τ * q w v) z (EuclideanSpace.single j 1)) y)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ pHat₀ y τ * q y v) ξ)
    (hvvΘ''_int : ∀ i j : Fin n, Integrable (fun v : Euc ↦ (v i * v j) *
      fderiv ℝ (fderiv ℝ (fun y ↦ pHat₀ y τ * q y v)) ξ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ν)
    (hΘ_hess_int : Integrable (fun v ↦ fderiv ℝ (fderiv ℝ (fun η ↦ pHat₀ η τ * q η v)) ξ v v) ν) :
    deriv (fun σ ↦ pHat₀ ξ σ) τ =
      doubleDivTensor (fun η ↦ pHat₀ η τ • anisotropicDiffTensor ν μ q η) ξ := by
  have hdt : ∀ v, deriv (fun σ ↦ p₀ ξ v σ) τ = deriv (fun σ ↦ pHat₀ ξ σ) τ * q ξ v := fun v ↦ by
    rw [EventuallyEq.deriv_eq (hp0_t v), deriv_mul_const_uncond]
  have hdx : ∀ v, fderiv ℝ (fun η ↦ p₁ η v τ) ξ v =
      -(μ⁻¹) * fderiv ℝ (fderiv ℝ (fun η ↦ pHat₀ η τ * q η v)) ξ v v := fun v ↦ by
    rw [EventuallyEq.fderiv_eq (hp1_eq v), fderiv_const_mul_eq, smul_apply, smul_eq_mul,
      ((hΘ_c2 v).hasFDerivAt_fderiv_apply le_rfl v).fderiv]
    rfl
  have hint0 : Integrable (fun v ↦ deriv (fun σ ↦ p₀ ξ v σ) τ) ν :=
    (hq_int.const_mul (deriv (fun σ ↦ pHat₀ ξ σ) τ)).congr (ae_of_all _ fun v ↦ (hdt v).symm)
  have hint1 : Integrable (fun v ↦ fderiv ℝ (fun η ↦ p₁ η v τ) ξ v) ν :=
    (hΘ_hess_int.const_mul (-(μ⁻¹))).congr (ae_of_all _ fun v ↦ (hdx v).symm)
  have hint_eq : ∫ v, deriv (fun σ ↦ p₀ ξ v σ) τ + fderiv ℝ (fun η ↦ p₁ η v τ) ξ v ∂ν = 0 := by
    simp_rw [hpde2]; exact integral_rankOneTurnOp_eq_zero μ hq_int hq_unit hp₂_int
  rw [integral_add hint0 hint1] at hint_eq
  have hI0 : ∫ v, deriv (fun σ ↦ p₀ ξ v σ) τ ∂ν = deriv (fun σ ↦ pHat₀ ξ σ) τ := by
    simp_rw [hdt, integral_const_mul, hq_unit, mul_one]
  have hI1 : ∫ v, fderiv ℝ (fun η ↦ p₁ η v τ) ξ v ∂ν =
      -(μ⁻¹) * ∫ v, fderiv ℝ (fderiv ℝ (fun η ↦ pHat₀ η τ * q η v)) ξ v v ∂ν := by
    simp_rw [hdx, integral_const_mul]
  rw [hI0, hI1] at hint_eq
  rw [doubleDivTensor_smul_anisotropicDiffTensor_eq μ q pHat₀ τ hU_open hξU hΘ_ij_int
    hF'_ij_meas hb₁_int hb₁ hdiff₁ hF''_ij_meas hb₂_int hb₂ hdiff₂ hΘ_c2 hvvΘ''_int]
  linarith
end OrderOneAndTwo
end ForwardHierarchy

/-! ### 4. Backward Asymptotic Hierarchy (`\eqref{assumptions2}`–`\eqref{anisotropicMFPT3}`) -/
section BackwardHierarchy
variable {E V : Type*} [MeasurableSpace V]

/-- **Leading-order (`ε⁰`) backward equation**: for `μ ≠ 0` and `∫ q(ξ, ·) dν = 1`,
`rankOneTurnAdjoint ν μ (q ξ) (s₀ ξ · τ) = 0` iff `s₀ ξ · τ` is independent of `v`. -/
theorem backwardOrderZero_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ)
    (s₀ : E → V → ℝ → ℝ) (ξ : E) (τ : ℝ) (hq_unit : ∫ v, q ξ v ∂ν = 1) :
    rankOneTurnAdjoint ν μ (q ξ) (fun v ↦ s₀ ξ v τ) = 0 ↔
      ∃ c : ℝ, ∀ v, s₀ ξ v τ = c := by
  rw [rankOneTurnAdjoint_eq_zero_iff hμ hq_unit]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun v ↦ congrFun hc v⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩⟩

/-- Exact identification `s₀(ξ, v, τ) = ∫ q(ξ, v') s₀(ξ, v', τ) dν(v')` when `L* s₀ = 0`. -/
theorem backwardOrderZero_eq_const {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ)
    (s₀ : E → V → ℝ → ℝ) (ξ : E) (τ : ℝ)
    (h0 : rankOneTurnAdjoint ν μ (q ξ) (fun v ↦ s₀ ξ v τ) = 0) :
    ∀ v, s₀ ξ v τ = ∫ v', q ξ v' * s₀ ξ v' τ ∂ν := fun v ↦
  congrFun (eq_const_integral_of_rankOneTurnAdjoint_eq_zero hμ h0) v

section OrderOneAndTwo
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- **First-order (`ε¹`) backward corrector**: for negation-invariant `ν`, `μ ≠ 0`, and even
`q ξ (-v) = q ξ v`, `s₁ η v σ = μ⁻¹ * fderiv ℝ (fun ζ ↦ S₀ ζ σ) η v` solves the `ε¹`
backward balance `-D_v S₀ = rankOneTurnAdjoint ν μ (q ξ) s₁` even for non-uniform `q`. -/
theorem backwardOrderOne_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0) (q : E → E → ℝ)
    (S₀ : E → ℝ → ℝ) (ξ : E) (τ : ℝ) (hq_even : ∀ v, q ξ (-v) = q ξ v)
    (hint : Integrable (fun v ↦ q ξ v * fderiv ℝ (fun η ↦ S₀ η τ) ξ v) ν) :
    let s₁ : E → E → ℝ → ℝ := fun η v σ ↦ μ⁻¹ * fderiv ℝ (fun ζ ↦ S₀ ζ σ) η v
    ∀ v, -fderiv ℝ (fun η ↦ S₀ η τ) ξ v =
      rankOneTurnAdjoint ν μ (q ξ) (fun w ↦ s₁ ξ w τ) v := by
  intro s₁ v
  have hf_odd : ∀ w, (-fderiv ℝ (fun η ↦ S₀ η τ) ξ (-w)) =
      -(-fderiv ℝ (fun η ↦ S₀ η τ) ξ w) := fun w ↦ by rw [map_neg, neg_neg]
  have hint' : Integrable (fun w ↦ q ξ w * (-fderiv ℝ (fun η ↦ S₀ η τ) ξ w)) ν :=
    hint.neg.congr (ae_of_all _ fun w ↦ by simp [mul_neg])
  have hv := congrFun (rankOneTurnAdjoint_neg_inv_of_symm hν hμ hq_even hf_odd hint') v
  rw [show (-(μ⁻¹) • fun w ↦ -fderiv ℝ (fun η ↦ S₀ η τ) ξ w) = fun w ↦ s₁ ξ w τ from
    funext fun w ↦ by simp [s₁, smul_eq_mul]] at hv
  exact hv.symm

/-- Uniqueness of the `q`-mean-zero `ε¹` backward corrector (`∫ q s₁ dν = 0`). -/
theorem backwardOrderOne_unique_of_integral_mul_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : E → V → ℝ) (S₀ : E → ℝ → ℝ)
    (s₁ : E → V → ℝ → ℝ) (ξ : E) (τ : ℝ) (f : V → E)
    (hs1_zero : ∫ v, q ξ v * s₁ ξ v τ ∂ν = 0)
    (hf : rankOneTurnAdjoint ν μ (q ξ) (fun w ↦ s₁ ξ w τ) =
      fun v ↦ -fderiv ℝ (fun η ↦ S₀ η τ) ξ (f v)) :
    ∀ v, s₁ ξ v τ = μ⁻¹ * fderiv ℝ (fun η ↦ S₀ η τ) ξ (f v) := fun v ↦ by
  have h := congrFun (rankOneTurnAdjoint_eq_of_integral_mul_eq_zero hμ hs1_zero hf) v
  simpa [smul_eq_mul, mul_neg, neg_neg] using h

/-- **Parabolic limit of the backward equation**: multiplying `∂_τ s₀ - D_v s₁ = L* s₂` by
`q ξ v` and integrating over `ν` eliminates `L* s₂` and yields
`∂_τ S₀(ξ, τ) = doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) (S₀ · τ) ξ`. -/
theorem backwardOrderTwo_eq_doubleContractionHessian {ν : Measure Euc} (μ : ℝ)
    (q : Euc → Euc → ℝ) (s₀ s₁ s₂ : Euc → Euc → ℝ → ℝ) (S₀ : Euc → ℝ → ℝ) (ξ : Euc) (τ : ℝ)
    (hq_int : Integrable (q ξ) ν) (hq_unit : ∫ v, q ξ v ∂ν = 1)
    (hqs2_int : Integrable (fun v ↦ q ξ v * s₂ ξ v τ) ν)
    (hpde2 : ∀ v, deriv (fun σ ↦ s₀ ξ v σ) τ - fderiv ℝ (fun η ↦ s₁ η v τ) ξ v =
      rankOneTurnAdjoint ν μ (q ξ) (fun w ↦ s₂ ξ w τ) v)
    (hs0_t : ∀ v, ∀ᶠ σ in 𝓝 τ, s₀ ξ v σ = S₀ ξ σ)
    (hs1_eq : ∀ v, ∀ᶠ η in 𝓝 ξ, s₁ η v τ = μ⁻¹ * fderiv ℝ (fun ζ ↦ S₀ ζ τ) η v)
    (hS₀_c2 : ContDiffAt ℝ 2 (fun η ↦ S₀ η τ) ξ)
    (hvvq_int : ∀ i j : Fin n, Integrable (fun v : Euc ↦ v i * v j * q ξ v) ν) :
    deriv (fun σ ↦ S₀ ξ σ) τ =
      doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) (fun η ↦ S₀ η τ) ξ := by
  have hdt : ∀ v, deriv (fun σ ↦ s₀ ξ v σ) τ = deriv (fun σ ↦ S₀ ξ σ) τ := fun v ↦
    EventuallyEq.deriv_eq (hs0_t v)
  have hdx : ∀ v, fderiv ℝ (fun η ↦ s₁ η v τ) ξ v =
      μ⁻¹ * fderiv ℝ (fderiv ℝ (fun η ↦ S₀ η τ)) ξ v v := fun v ↦ by
    rw [EventuallyEq.fderiv_eq (hs1_eq v), fderiv_const_mul_eq, smul_apply, smul_eq_mul,
      (hS₀_c2.hasFDerivAt_fderiv_apply le_rfl v).fderiv]; rfl
  have hint0 : Integrable (fun v ↦ q ξ v * deriv (fun σ ↦ s₀ ξ v σ) τ) ν :=
    (hq_int.mul_const (deriv (fun σ ↦ S₀ ξ σ) τ)).congr
      (ae_of_all _ fun v ↦ by dsimp only; rw [hdt v])
  have hint_qvv : Integrable (fun v ↦ q ξ v * fderiv ℝ (fderiv ℝ (fun η ↦ S₀ η τ)) ξ v v) ν := by
    have hrew : (fun v : Euc ↦ q ξ v * fderiv ℝ (fderiv ℝ (fun η ↦ S₀ η τ)) ξ v v) =
        fun v ↦ ∑ i : Fin n, ∑ j : Fin n, (v i * v j * q ξ v) *
          fderiv ℝ (fderiv ℝ (fun η ↦ S₀ η τ)) ξ
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := funext fun v ↦ by
      rw [← doubleContractionHessian_vecOuter v (fun η ↦ S₀ η τ) ξ, doubleContractionHessian_def,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.of_apply]; ring
    rw [hrew]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hvvq_int i j).mul_const _
  have hint1 : Integrable (fun v ↦ q ξ v * fderiv ℝ (fun η ↦ s₁ η v τ) ξ v) ν :=
    (hint_qvv.const_mul μ⁻¹).congr (ae_of_all _ fun v ↦ by dsimp only; rw [hdx v]; ring)
  have hint_eq : ∫ v, q ξ v * deriv (fun σ ↦ s₀ ξ v σ) τ -
      q ξ v * fderiv ℝ (fun η ↦ s₁ η v τ) ξ v ∂ν = 0 := by
    rw [show (fun v ↦ q ξ v * deriv (fun σ ↦ s₀ ξ v σ) τ -
        q ξ v * fderiv ℝ (fun η ↦ s₁ η v τ) ξ v) =
        fun v ↦ q ξ v * rankOneTurnAdjoint ν μ (q ξ) (fun w ↦ s₂ ξ w τ) v from
      funext fun v ↦ by rw [← hpde2 v]; ring]
    exact integral_mul_rankOneTurnAdjoint_eq_zero μ hq_int hq_unit hqs2_int
  rw [integral_sub hint0 hint1] at hint_eq
  have hI0 : ∫ v, q ξ v * deriv (fun σ ↦ s₀ ξ v σ) τ ∂ν = deriv (fun σ ↦ S₀ ξ σ) τ := by
    simp_rw [hdt, integral_mul_const, hq_unit, one_mul]
  have hI1 : ∫ v, q ξ v * fderiv ℝ (fun η ↦ s₁ η v τ) ξ v ∂ν =
      doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) (fun η ↦ S₀ η τ) ξ := by
    rw [show (fun v ↦ q ξ v * fderiv ℝ (fun η ↦ s₁ η v τ) ξ v) =
        fun v ↦ μ⁻¹ * (q ξ v * fderiv ℝ (fderiv ℝ (fun η ↦ S₀ η τ)) ξ v v) from funext fun v ↦ by
      rw [hdx v]; ring, integral_const_mul,
      integral_mul_hessian_eq_doubleContraction (fun η ↦ S₀ η τ) ξ hvvq_int,
      ← doubleContractionHessian_smul, anisotropicDiffTensor_def]
  rw [hI0, hI1] at hint_eq; linarith

/-- Commutation of `doubleContractionHessian` with time integration over `(0, ∞)`. -/
theorem doubleContractionHessian_integral_eq (D : Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Euc → ℝ → ℝ) {ξ : Euc} {U : Set Euc} (hU_open : IsOpen U) (hξU : ξ ∈ U)
    (hS₀_int : ∀ η ∈ U, IntegrableOn (S₀ η) (Ioi (0 : ℝ)))
    (hF'_meas : ∀ η ∈ U, AEStronglyMeasurable (fun σ ↦ fderiv ℝ (fun ζ ↦ S₀ ζ σ) η)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₁ : ℝ → ℝ} (hb₁_int : IntegrableOn b₁ (Ioi (0 : ℝ)))
    (hb₁ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      ‖fderiv ℝ (fun ζ ↦ S₀ ζ σ) η‖ ≤ b₁ σ)
    (hdiff₁ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      DifferentiableAt ℝ (fun ζ ↦ S₀ ζ σ) η)
    (hF''_meas : AEStronglyMeasurable (fun σ ↦ fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₂ : ℝ → ℝ} (hb₂_int : IntegrableOn b₂ (Ioi (0 : ℝ)))
    (hb₂ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      ‖fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) η‖ ≤ b₂ σ)
    (hdiff₂ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ (fun w ↦ S₀ w σ) ζ) η) :
    doubleContractionHessian D (fun η ↦ ∫ σ in Ioi (0 : ℝ), S₀ η σ) ξ =
      ∫ σ in Ioi (0 : ℝ), doubleContractionHessian D (fun η ↦ S₀ η σ) ξ := by
  let μI := volume.restrict (Ioi (0 : ℝ))
  have h1 : ∀ η ∈ U, HasFDerivAt (fun ζ ↦ ∫ σ, S₀ ζ σ ∂μI)
      (∫ σ, fderiv ℝ (fun ζ ↦ S₀ ζ σ) η ∂μI) η := fun η hη ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hη)
      (eventually_of_mem (hU_open.mem_nhds hη) fun ζ hζ ↦ (hS₀_int ζ hζ).aestronglyMeasurable)
      (hS₀_int η hη) (hF'_meas η hη) hb₁ hb₁_int
      (hdiff₁.mono fun σ hσ ζ hζ ↦ (hσ ζ hζ).hasFDerivAt)
  have hev1 : fderiv ℝ (fun ζ ↦ ∫ σ, S₀ ζ σ ∂μI) =ᶠ[𝓝 ξ]
      fun η ↦ ∫ σ, fderiv ℝ (fun ζ ↦ S₀ ζ σ) η ∂μI :=
    eventually_of_mem (hU_open.mem_nhds hξU) fun η hη ↦ (h1 η hη).fderiv
  have hF'_int : ∀ η ∈ U, Integrable (fun σ ↦ fderiv ℝ (fun ζ ↦ S₀ ζ σ) η) μI := fun η hη ↦
    hb₁_int.mono' (hF'_meas η hη) (hb₁.mono fun _ hσ ↦ hσ η hη)
  have h2 : HasFDerivAt (fun η ↦ ∫ σ, fderiv ℝ (fun ζ ↦ S₀ ζ σ) η ∂μI)
      (∫ σ, fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ ∂μI) ξ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hξU)
      (eventually_of_mem (hU_open.mem_nhds hξU) fun η hη ↦ hF'_meas η hη)
      (hF'_int ξ hξU) hF''_meas hb₂ hb₂_int
      (hdiff₂.mono fun σ hσ η hη ↦ (hσ η hη).hasFDerivAt)
  have hF''_int : Integrable (fun σ ↦ fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ) μI :=
    hb₂_int.mono' hF''_meas (hb₂.mono fun _ hσ ↦ hσ ξ hξU)
  have h2_eq : fderiv ℝ (fderiv ℝ (fun ζ ↦ ∫ σ, S₀ ζ σ ∂μI)) ξ =
      ∫ σ, fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ ∂μI := by rw [hev1.fderiv_eq, h2.fderiv]
  have hint_ij : ∀ i j : Fin n, Integrable (fun σ ↦ D i j * fderiv ℝ (fderiv ℝ
      (fun ζ ↦ S₀ ζ σ)) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) μI :=
    fun i j ↦ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp
      ((ContinuousLinearMap.apply ℝ (Euc →L[ℝ] ℝ) (EuclideanSpace.single i 1)).integrable_comp
        hF''_int)).const_mul (D i j)
  have heval : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ (fun ζ ↦ ∫ σ, S₀ ζ σ ∂μI)) ξ
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = ∫ σ, fderiv ℝ (fderiv ℝ
        (fun ζ ↦ S₀ ζ σ)) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂μI :=
    fun i j ↦ by
      have happly : Integrable (fun σ ↦ fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ
          (EuclideanSpace.single i 1)) μI :=
        (ContinuousLinearMap.apply ℝ (Euc →L[ℝ] ℝ) (EuclideanSpace.single i 1)).integrable_comp
          hF''_int
      rw [h2_eq, ContinuousLinearMap.integral_apply hF''_int (EuclideanSpace.single i 1),
        ContinuousLinearMap.integral_apply happly (EuclideanSpace.single j 1)]
  rw [doubleContractionHessian_def]
  calc ∑ i : Fin n, ∑ j : Fin n, D i j * fderiv ℝ (fderiv ℝ (fun ζ ↦ ∫ σ, S₀ ζ σ ∂μI)) ξ
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i : Fin n, ∫ σ, ∑ j : Fin n, D i j * fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂μI :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp_rw [heval, ← integral_const_mul]
          exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
    _ = ∫ σ, ∑ i : Fin n, ∑ j : Fin n, D i j * fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂μI :=
        (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
    _ = ∫ σ, doubleContractionHessian D (fun η ↦ S₀ η σ) ξ ∂μI :=
        integral_congr_ae (ae_of_all _ fun σ ↦ by dsimp only; rw [doubleContractionHessian_def])

/-- **Macroscopic anisotropic MFPT equation**: integrating `∂_τ S₀ = 𝔻(ξ) : ∇² S₀` over
`τ ∈ (0, ∞)` with `S₀ ξ 0 = 1` and `S₀ ξ τ → 0` as `τ → +∞` gives
`doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) τ₀ ξ = -1` for
`τ₀ η = ∫ σ in Ioi 0, S₀ η σ`. -/
theorem anisotropicMFPT_macroScale_eq_neg_one {ν : Measure Euc} (μ : ℝ) (q : Euc → Euc → ℝ)
    (S₀ : Euc → ℝ → ℝ) (τ₀ : Euc → ℝ) {ξ : Euc} {U : Set Euc} (hU_open : IsOpen U) (hξU : ξ ∈ U)
    (hτ₀ : ∀ η ∈ U, τ₀ η = ∫ σ in Ioi (0 : ℝ), S₀ η σ)
    (hS₀_0 : S₀ ξ 0 = 1) (hS₀_cont : ContinuousWithinAt (S₀ ξ) (Ici 0) 0)
    (hS₀_deriv : ∀ σ ∈ Ioi (0 : ℝ), HasDerivAt (S₀ ξ) (deriv (S₀ ξ) σ) σ)
    (hS₀_top : Tendsto (S₀ ξ) atTop (𝓝 0)) (hdS₀_int : IntegrableOn (deriv (S₀ ξ)) (Ioi (0 : ℝ)))
    (hpde : ∀ σ ∈ Ioi (0 : ℝ),
      deriv (S₀ ξ) σ = doubleContractionHessian (anisotropicDiffTensor ν μ q ξ)
        (fun η ↦ S₀ η σ) ξ)
    (hS₀_int : ∀ η ∈ U, IntegrableOn (S₀ η) (Ioi (0 : ℝ)))
    (hF'_meas : ∀ η ∈ U, AEStronglyMeasurable (fun σ ↦ fderiv ℝ (fun ζ ↦ S₀ ζ σ) η)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₁ : ℝ → ℝ} (hb₁_int : IntegrableOn b₁ (Ioi (0 : ℝ)))
    (hb₁ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U, ‖fderiv ℝ (fun ζ ↦ S₀ ζ σ) η‖ ≤ b₁ σ)
    (hdiff₁ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U, DifferentiableAt ℝ (fun ζ ↦ S₀ ζ σ) η)
    (hF''_meas : AEStronglyMeasurable (fun σ ↦ fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) ξ)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₂ : ℝ → ℝ} (hb₂_int : IntegrableOn b₂ (Ioi (0 : ℝ)))
    (hb₂ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      ‖fderiv ℝ (fderiv ℝ (fun ζ ↦ S₀ ζ σ)) η‖ ≤ b₂ σ)
    (hdiff₂ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)), ∀ η ∈ U,
      DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ (fun w ↦ S₀ w σ) ζ) η) :
    doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) τ₀ ξ = -1 := by
  have hev_τ : τ₀ =ᶠ[𝓝 ξ] fun η ↦ ∫ σ in Ioi (0 : ℝ), S₀ η σ :=
    eventually_of_mem (hU_open.mem_nhds hξU) hτ₀
  have hswap : doubleContractionHessian (anisotropicDiffTensor ν μ q ξ) τ₀ ξ =
      ∫ σ in Ioi (0 : ℝ), doubleContractionHessian (anisotropicDiffTensor ν μ q ξ)
        (fun η ↦ S₀ η σ) ξ := by
    rw [doubleContractionHessian_def, hev_τ.fderiv.fderiv_eq, ← doubleContractionHessian_def,
      doubleContractionHessian_integral_eq (anisotropicDiffTensor ν μ q ξ) S₀ hU_open hξU
        hS₀_int hF'_meas hb₁_int hb₁ hdiff₁ hF''_meas hb₂_int hb₂ hdiff₂]
  have hcongr : ∫ σ in Ioi (0 : ℝ), doubleContractionHessian (anisotropicDiffTensor ν μ q ξ)
      (fun η ↦ S₀ η σ) ξ = ∫ σ in Ioi (0 : ℝ), deriv (S₀ ξ) σ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun σ hσ ↦ (hpde σ hσ).symm)
  rw [hswap, hcongr,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hS₀_cont hS₀_deriv hdS₀_int hS₀_top,
    hS₀_0]; ring

/-- **Direct velocity-independent reduction**: for a function `T` independent of `v`,
`μ⁻¹ ∫ v, q x v * D²T(x)(v, v) ∂ν` equals
`doubleContractionHessian (anisotropicDiffTensor ν μ q x) T x`. -/
theorem integral_mul_hessian_eq_anisotropicDiffTensor {ν : Measure Euc} (μ : ℝ)
    (q : Euc → Euc → ℝ) (T : Euc → ℝ) (x : Euc)
    (hint : ∀ i j : Fin n, Integrable (fun v : Euc ↦ v i * v j * q x v) ν) :
    μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ T) x v v ∂ν =
      doubleContractionHessian (anisotropicDiffTensor ν μ q x) T x := by
  rw [integral_mul_hessian_eq_doubleContraction T x hint, ← doubleContractionHessian_smul,
    anisotropicDiffTensor_def]

/-- For velocity-independent `T`, the averaged Hessian identity
`μ⁻¹ ∫ v, q x v * D²T(x)(v, v) ∂ν = -1` implies `𝔻(x) : ∇² T(x) = -1`. -/
theorem anisotropicMFPT_of_velIndependent {ν : Measure Euc} (μ : ℝ) (q : Euc → Euc → ℝ)
    (T : Euc → ℝ) (x : Euc)
    (hint : ∀ i j : Fin n, Integrable (fun v : Euc ↦ v i * v j * q x v) ν)
    (h : μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ T) x v v ∂ν = -1) :
    doubleContractionHessian (anisotropicDiffTensor ν μ q x) T x = -1 := by
  rwa [← integral_mul_hessian_eq_anisotropicDiffTensor μ q T x hint]
end OrderOneAndTwo

end BackwardHierarchy

/-! ### 5. Repaired Rescaling, Erratum #5 Counterexamples, and `[Nontrivial]` Witnesses -/

section RepairedRescalingAndErratum5

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

private lemma fderiv_fderiv_comp_smul_apply (c : ℝ) (τ : Euc → ℝ) (x v w : Euc) :
    fderiv ℝ (fderiv ℝ (fun y ↦ τ (c • y))) x v w =
      c ^ 2 * fderiv ℝ (fderiv ℝ τ) (c • x) v w := by
  rw [show fderiv ℝ (fun y ↦ τ (c • y)) = fun y ↦ c • fderiv ℝ τ (c • y) from
      funext (fderiv_comp_smul_eq c τ), fderiv_const_smul_eq, fderiv_comp_smul_eq]
  simp [smul_apply, smul_eq_mul]; ring

private lemma fderiv_fderiv_const_mul_apply (a : ℝ) (τ : Euc → ℝ) (x v w : Euc) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a * τ y)) x v w = a * fderiv ℝ (fderiv ℝ τ) x v w := by
  rw [show fderiv ℝ (fun y ↦ a * τ y) = fun y ↦ a • fderiv ℝ τ y from
      funext (fderiv_const_mul_eq a _), fderiv_const_smul_eq, smul_apply, smul_apply, smul_eq_mul]

private lemma fderiv_fderiv_const_mul_comp_smul_apply (a c : ℝ) (τ : Euc → ℝ) (x v w : Euc) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a * τ (c • y))) x v w =
      (a * c ^ 2) * fderiv ℝ (fderiv ℝ τ) (c • x) v w := by
  rw [fderiv_fderiv_const_mul_apply a (fun y ↦ τ (c • y)), fderiv_fderiv_comp_smul_apply]; ring

private lemma doubleContractionHessian_const_mul_comp_smul (D : Matrix (Fin n) (Fin n) ℝ)
    (a c : ℝ) (τ : Euc → ℝ) (x : Euc) :
    doubleContractionHessian D (fun y ↦ a * τ (c • y)) x =
      (a * c ^ 2) * doubleContractionHessian D τ (c • x) := by
  simp only [doubleContractionHessian_def, fderiv_fderiv_const_mul_comp_smul_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scaling law of `doubleContractionHessian` under `parabolicMFPTRescale`. -/
theorem doubleContractionHessian_parabolicMFPTRescale (D : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (τ : Euc → ℝ) (x : Euc) :
    doubleContractionHessian D (parabolicMFPTRescale ε τ) x =
      doubleContractionHessian D τ (ε • x) := by
  rw [parabolicMFPTRescale_def, doubleContractionHessian_const_mul_comp_smul, zpow_neg, zpow_two,
    ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hε), one_mul]

/-- **Microscopic MFPT scaling invariance**: under `parabolicMFPTRescale ε τ x = ε⁻² τ (ε • x)`
(`ε ≠ 0`) and `qMicro x v = qMacro (ε • x) v`, `𝔻_macro(ε • x) : ∇² τ(ε • x) = -1` implies
`𝔻_micro(x) : ∇² (parabolicMFPTRescale ε τ)(x) = -1`. -/
theorem doubleContractionHessian_parabolicMFPTRescale_eq_neg_one {ν : Measure Euc} (μ : ℝ)
    (qMacro qMicro : Euc → Euc → ℝ) {ε : ℝ} (hε : ε ≠ 0) (τ : Euc → ℝ) (x : Euc)
    (hq : ∀ v, qMicro x v = qMacro (ε • x) v)
    (hτ : doubleContractionHessian (anisotropicDiffTensor ν μ qMacro (ε • x)) τ (ε • x) = -1) :
    doubleContractionHessian (anisotropicDiffTensor ν μ qMicro x)
      (parabolicMFPTRescale ε τ) x = -1 := by
  rw [anisotropicDiffTensor_eq_of_eq ν μ hq,
    doubleContractionHessian_parabolicMFPTRescale _ hε τ x, hτ]

/-- **2D domain version of microscopic MFPT scaling invariance**: transfers
`IsAnisotropicMFPTSolOn` from macroscale `(ε • ·) '' Ω` to microscale `Ω` under
`parabolicMFPTRescale ε τ`. -/
theorem anisotropicMFPT_microScale_repaired {ν : Measure (EuclideanSpace ℝ (Fin 2))} (μ : ℝ)
    (qMacro qMicro : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hq : ∀ x ∈ Ω, ∀ v, qMicro x v = qMacro (ε • x) v)
    (hsol : IsAnisotropicMFPTSolOn (fun ξ ↦ anisotropicDiffTensor ν μ qMacro ξ)
      ((ε • ·) '' Ω) τ) :
    IsAnisotropicMFPTSolOn (fun x ↦ anisotropicDiffTensor ν μ qMicro x) Ω
      (parabolicMFPTRescale ε τ) := by
  rw [isAnisotropicMFPTSolOn_iff] at hsol ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcomp := (hsol.1 (ε • x) ⟨x, hx, rfl⟩).comp x
      ((contDiffAt_const (c := ε)).smul contDiffAt_id)
    rw [parabolicMFPTRescale_def]
    exact contDiffAt_const.mul hcomp
  · rw [← doubleContractionHessian_eq_anisotropicMFPTOp]
    refine doubleContractionHessian_parabolicMFPTRescale_eq_neg_one μ qMacro qMicro hε τ x
      (hq x hx) ?_
    rw [doubleContractionHessian_eq_anisotropicMFPTOp]
    exact hsol.2 (ε • x) ⟨x, hx, rfl⟩

/-- **Positive-exponent rescaling factor**: replacing `ε⁻² τ (ε • x)` with
`T_err(x) = ε² τ (ε • x)` scales `𝔻(x) : ∇² T_err(x)` to `-(ε ^ 4)` whenever
`𝔻_macro(ε • x) : ∇² τ(ε • x) = -1`. -/
theorem doubleContractionHessian_erratumScale_eq {ν : Measure Euc} (μ : ℝ)
    (qMacro qMicro : Euc → Euc → ℝ) (ε : ℝ) (τ : Euc → ℝ) (x : Euc)
    (hq : ∀ v, qMicro x v = qMacro (ε • x) v)
    (hτ : doubleContractionHessian (anisotropicDiffTensor ν μ qMacro (ε • x)) τ (ε • x) = -1) :
    doubleContractionHessian (anisotropicDiffTensor ν μ qMicro x)
      (fun y ↦ ε ^ 2 * τ (ε • y)) x = -(ε ^ 4) := by
  rw [anisotropicDiffTensor_eq_of_eq ν μ hq, doubleContractionHessian_const_mul_comp_smul, hτ]
  ring

/-- **Refutation of the positive-exponent MFPT rescaling**: for every `0 < ε` with `ε ≠ 1`,
`T_err(x) = ε² τ (ε • x)` violates `𝔻(x) : ∇² T_err(x) = -1` when
`𝔻_macro(ε • x) : ∇² τ(ε • x) = -1`. -/
theorem anisotropicMFPT_erratum_formula_ne_neg_one {ν : Measure Euc} (μ : ℝ)
    (qMacro qMicro : Euc → Euc → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1)
    (τ : Euc → ℝ) (x : Euc) (hq : ∀ v, qMicro x v = qMacro (ε • x) v)
    (hτ : doubleContractionHessian (anisotropicDiffTensor ν μ qMacro (ε • x)) τ (ε • x) = -1) :
    doubleContractionHessian (anisotropicDiffTensor ν μ qMicro x)
      (fun y ↦ ε ^ 2 * τ (ε • y)) x ≠ -1 := by
  rw [doubleContractionHessian_erratumScale_eq μ qMacro qMicro ε τ x hq hτ]
  intro heq
  have h4 : ε ^ 4 = (1 : ℝ) ^ 4 := by linarith
  exact hε1 ((pow_left_inj₀ hε0.le zero_le_one (by norm_num : 4 ≠ 0)).mp h4)

section Witnesses

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

private def witnessMeasure : Measure Euc2 :=
  let e0 : Euc2 := EuclideanSpace.single 0 1
  let e1 : Euc2 := EuclideanSpace.single 1 1
  Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1 + Measure.dirac (-e1)

private def witnessKernel (_ξ v : Euc2) : ℝ := (1 + (v 0 ^ 2 - v 1 ^ 2) / 3) / 4

private lemma integrable_witnessMeasure (f : Euc2 → ℝ) : Integrable f witnessMeasure := by
  rw [witnessMeasure]
  exact (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
    (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp))

private lemma integral_witnessMeasure (f : Euc2 → ℝ) :
    ∫ v, f v ∂witnessMeasure =
      f (EuclideanSpace.single 0 1) + f (-EuclideanSpace.single 0 1) +
        f (EuclideanSpace.single 1 1) + f (-EuclideanSpace.single 1 1) := by
  have hd : ∀ a : Euc2, Integrable f (Measure.dirac a) := fun _ ↦ integrable_dirac (by simp)
  rw [witnessMeasure,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _),
    integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private lemma witnessMeasure_neg_invariant :
    Measure.map (fun v : Euc2 ↦ -v) witnessMeasure = witnessMeasure := by
  rw [witnessMeasure]
  simp only [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg]; abel_nf

private lemma witnessKernel_even (ξ v : Euc2) : witnessKernel ξ (-v) = witnessKernel ξ v := by
  simp [witnessKernel]

private lemma integral_witnessKernel (ξ : Euc2) :
    ∫ v, witnessKernel ξ v ∂witnessMeasure = 1 := by
  rw [integral_witnessMeasure]; simp [witnessKernel]; norm_num

private lemma anisotropicDiffTensor_witnessKernel (ξ : Euc2) :
    anisotropicDiffTensor witnessMeasure 1 witnessKernel ξ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 2 / 3 else 1 / 3) else 0 := by
  ext i j
  rw [anisotropicDiffTensor_apply, inv_one, one_mul, integral_witnessMeasure, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessKernel] <;> norm_num

private lemma fderiv_norm_sq_apply (ξ v : Euc2) :
    fderiv ℝ (fun η : Euc2 ↦ ‖η‖ ^ 2) ξ v = 2 * ⟪ξ, v⟫_ℝ := by
  rw [(hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.fderiv]; simp [innerSL_apply_apply]

private lemma fderiv_fderiv_norm_sq_apply (ξ v w : Euc2) :
    fderiv ℝ (fderiv ℝ (fun η : Euc2 ↦ ‖η‖ ^ 2)) ξ v w = 2 * ⟪v, w⟫_ℝ := by
  have h1 : fderiv ℝ (fun η : Euc2 ↦ ‖η‖ ^ 2) = fun η ↦ (2 : ℝ) • innerSL ℝ η :=
    funext fun η ↦ by
      rw [(hasStrictFDerivAt_norm_sq η).hasFDerivAt.fderiv, ← Nat.cast_smul_eq_nsmul ℝ 2]
      norm_num
  have hid : HasFDerivAt (innerSL ℝ : Euc2 → Euc2 →L[ℝ] ℝ) (innerSL ℝ) ξ :=
    (innerSL ℝ : Euc2 →L[ℝ] Euc2 →L[ℝ] ℝ).hasFDerivAt
  rw [h1, fderiv_const_smul_eq, hid.fderiv, smul_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply]

private lemma hasFDerivAt_cos_coord (k : Fin 2) (ξ : Euc2) :
    HasFDerivAt (fun η : Euc2 ↦ Real.cos (η k))
      (-Real.sin (ξ k) • (EuclideanSpace.proj k : Euc2 →L[ℝ] ℝ)) ξ := by
  refine ((Real.hasDerivAt_cos (ξ k)).hasFDerivAt.comp ξ
    (EuclideanSpace.proj k : Euc2 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
  ext u; simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_sin_coord (k : Fin 2) (ξ : Euc2) :
    HasFDerivAt (fun η : Euc2 ↦ Real.sin (η k))
      (Real.cos (ξ k) • (EuclideanSpace.proj k : Euc2 →L[ℝ] ℝ)) ξ := by
  refine ((Real.hasDerivAt_sin (ξ k)).hasFDerivAt.comp ξ
    (EuclideanSpace.proj k : Euc2 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
  ext u; simp [smul_eq_mul, mul_comm]

private lemma fderiv_cos_prod_apply (ξ v : Euc2) :
    fderiv ℝ (fun η : Euc2 ↦ Real.cos (η 0) * Real.cos (η 1)) ξ v =
      -(Real.sin (ξ 0) * Real.cos (ξ 1) * v 0 + Real.cos (ξ 0) * Real.sin (ξ 1) * v 1) := by
  rw [show (fun η : Euc2 ↦ Real.cos (η 0) * Real.cos (η 1)) =
      (fun η ↦ Real.cos (η 0)) * (fun η ↦ Real.cos (η 1)) from rfl,
    ((hasFDerivAt_cos_coord 0 ξ).mul (hasFDerivAt_cos_coord 1 ξ)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring

private lemma fderiv_fderiv_cos_prod_apply (ξ v w : Euc2) :
    fderiv ℝ (fderiv ℝ (fun η : Euc2 ↦ Real.cos (η 0) * Real.cos (η 1))) ξ v w =
      -(Real.cos (ξ 0) * Real.cos (ξ 1) * (v 0 * w 0 + v 1 * w 1) -
        Real.sin (ξ 0) * Real.sin (ξ 1) * (v 0 * w 1 + v 1 * w 0)) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd : fderiv ℝ (fun η : Euc2 ↦ Real.cos (η 0) * Real.cos (η 1)) =
      (fun η ↦ (-(Real.sin (η 0) * Real.cos (η 1))) • p0) -
        fun η ↦ (Real.cos (η 0) * Real.sin (η 1)) • p1 := by
    ext η u; rw [fderiv_cos_prod_apply]; simp [p0, p1, PiLp.proj_apply]; ring
  have hA : HasFDerivAt (fun η : Euc2 ↦ -(Real.sin (η 0) * Real.cos (η 1)))
      (-(Real.cos (ξ 0) * Real.cos (ξ 1)) • p0 + (Real.sin (ξ 0) * Real.sin (ξ 1)) • p1) ξ := by
    convert ((hasFDerivAt_sin_coord 0 ξ).mul (hasFDerivAt_cos_coord 1 ξ)).neg using 1
    ext u; simp [p0, p1, PiLp.proj_apply]; ring
  have hB : HasFDerivAt (fun η : Euc2 ↦ Real.cos (η 0) * Real.sin (η 1))
      ((-Real.sin (ξ 0) * Real.sin (ξ 1)) • p0 + (Real.cos (ξ 0) * Real.cos (ξ 1)) • p1) ξ := by
    convert (hasFDerivAt_cos_coord 0 ξ).mul (hasFDerivAt_sin_coord 1 ξ) using 1
    ext u; simp [p0, p1, PiLp.proj_apply]; ring
  rw [hfd, ((hA.smul_const p0).sub (hB.smul_const p1)).fderiv]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
    p0, p1, PiLp.proj_apply]
  ring

private lemma contDiff_witness_cos_prod :
    ContDiff ℝ 2 (fun η : Euc2 ↦ Real.cos (η 0) * Real.cos (η 1)) :=
  (Real.contDiff_cos.comp (EuclideanSpace.proj 0 : Euc2 →L[ℝ] ℝ).contDiff).mul
    (Real.contDiff_cos.comp (EuclideanSpace.proj 1 : Euc2 →L[ℝ] ℝ).contDiff)

private lemma witness_S0_deriv (η : Euc2) (s : ℝ) :
    deriv (fun t ↦ Real.exp (-t) * Real.cos (η 0) * Real.cos (η 1)) s =
      -(Real.exp (-s) * Real.cos (η 0) * Real.cos (η 1)) := by
  have hd : HasDerivAt (fun t ↦ Real.exp (-t) * Real.cos (η 0) * Real.cos (η 1))
      (-(Real.exp (-s) * Real.cos (η 0) * Real.cos (η 1))) s := by
    convert (((hasDerivAt_neg s).exp.mul_const (Real.cos (η 0))).mul_const
      (Real.cos (η 1))) using 1
    ring
  exact hd.deriv

private lemma witness_S0_hess (η v : Euc2) (s : ℝ) :
    fderiv ℝ (fun ζ ↦ fderiv ℝ (fun u ↦ Real.exp (-s) * Real.cos (u 0) * Real.cos (u 1)) ζ v) η v =
      -(Real.exp (-s) * (Real.cos (η 0) * Real.cos (η 1) * (v 0 ^ 2 + v 1 ^ 2) -
        Real.sin (η 0) * Real.sin (η 1) * (2 * (v 0 * v 1)))) := by
  have hS_eq : (fun u : Euc2 ↦ Real.exp (-s) * Real.cos (u 0) * Real.cos (u 1)) =
      fun u ↦ Real.exp (-s) * (Real.cos (u 0) * Real.cos (u 1)) := funext fun _ ↦ mul_assoc _ _ _
  have hc : ContDiffAt ℝ 2 (fun u : Euc2 ↦ Real.exp (-s) * Real.cos (u 0) * Real.cos (u 1)) η := by
    rw [hS_eq]; exact (contDiff_const.mul contDiff_witness_cos_prod).contDiffAt
  rw [(hc.hasFDerivAt_fderiv_apply le_rfl v).fderiv]
  change fderiv ℝ (fderiv ℝ (fun u : Euc2 ↦ Real.exp (-s) * Real.cos (u 0) * Real.cos (u 1)))
    η v v = _
  rw [hS_eq, fderiv_fderiv_const_mul_apply, fderiv_fderiv_cos_prod_apply]; ring

private lemma witness_S0_order2_int (η : Euc2) (s : ℝ) :
    ∫ w, witnessKernel η w *
      (deriv (fun t ↦ Real.exp (-t) * Real.cos (η 0) * Real.cos (η 1)) s -
        fderiv ℝ (fun ζ ↦ (1 : ℝ)⁻¹ *
          fderiv ℝ (fun u ↦ Real.exp (-s) * Real.cos (u 0) * Real.cos (u 1)) ζ w) η w)
      ∂witnessMeasure = 0 := by
  simp_rw [witness_S0_deriv, inv_one, one_mul, witness_S0_hess, integral_witnessMeasure]
  simp [witnessKernel]; ring_nf

private lemma deriv_norm_sq_add_two_mul (ξ : Euc2) (σ : ℝ) :
    deriv (fun t ↦ ‖ξ‖ ^ 2 + 2 * t) σ = 2 := by
  rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- **Concrete `[Nontrivial]` forward hierarchy witness** on `EuclideanSpace ℝ (Fin 2)` with a
4-point symmetric discrete velocity measure `ν`, non-uniform even kernel `q`, `μ = 1`, and
`pHat₀(ξ, σ) = ‖ξ‖² + 2 σ`: verifies the `ε⁰`, `ε¹`, and `ε²` equations and the parabolic
diffusion limit. -/
theorem parabolicForward_hierarchy_witness (ξ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1 + Measure.dirac (-e1)
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ v ↦ (1 + (v 0 ^ 2 - v 1 ^ 2) / 3) / 4
    let pHat₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun η s ↦ ‖η‖ ^ 2 + 2 * s
    let p₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η v s ↦ pHat₀ η s * q η v
    let p₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η v s ↦ -(1 : ℝ)⁻¹ * fderiv ℝ (fun ζ ↦ pHat₀ ζ s * q ζ v) η v
    let p₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η v s ↦ -(deriv (fun t ↦ p₀ η v t) s + fderiv ℝ (fun ζ ↦ p₁ ζ v s) η v)
    q ξ e0 ≠ q ξ e1 ∧
      rankOneTurnOp ν 1 (q ξ) (fun v ↦ p₀ ξ v σ) = 0 ∧
      (∫ v, p₁ ξ v σ ∂ν = 0) ∧
      (∀ v, fderiv ℝ (fun η ↦ p₀ η v σ) ξ v = rankOneTurnOp ν 1 (q ξ) (fun w ↦ p₁ ξ w σ) v) ∧
      (∀ v, deriv (fun t ↦ p₀ ξ v t) σ + fderiv ℝ (fun η ↦ p₁ η v σ) ξ v =
        rankOneTurnOp ν 1 (q ξ) (fun w ↦ p₂ ξ w σ) v) ∧
      deriv (fun t ↦ pHat₀ ξ t) σ =
        doubleDivTensor (fun η ↦ pHat₀ η σ • anisotropicDiffTensor ν 1 q η) ξ := by
  intro e0 e1 ν q pHat₀ p₀ p₁ p₂
  have hν_eq : ν = witnessMeasure := rfl
  have hq_eq : q = witnessKernel := rfl
  rw [hν_eq, hq_eq]
  have hne : witnessKernel ξ e0 ≠ witnessKernel ξ e1 := by
    simp [witnessKernel, e0, e1]; norm_num
  have hp0_zero : rankOneTurnOp witnessMeasure 1 (witnessKernel ξ) (fun v ↦ p₀ ξ v σ) = 0 :=
    (forwardOrderZero_iff one_ne_zero witnessKernel p₀ ξ σ (integral_witnessKernel ξ)).mpr
      ⟨pHat₀ ξ σ, fun _ ↦ rfl⟩
  have hp1_mean : ∫ v, p₁ ξ v σ ∂witnessMeasure = 0 := by
    have h0 := integral_fderiv_mul_kernel_eq_zero_of_symm witnessMeasure_neg_invariant
      witnessKernel pHat₀ ξ σ (Eventually.of_forall witnessKernel_even)
      (integrable_witnessMeasure _)
    simp_rw [p₁, hq_eq, integral_const_mul, h0, mul_zero]
  have hp1_sol := forwardOrderOne_solve witnessMeasure_neg_invariant one_ne_zero witnessKernel
    p₀ pHat₀ ξ σ (Eventually.of_forall witnessKernel_even)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (integrable_witnessMeasure _)
  have hp2_int : ∫ v, deriv (fun t ↦ p₀ ξ v t) σ + fderiv ℝ (fun η ↦ p₁ η v σ) ξ v
      ∂witnessMeasure = 0 := by
    have hdt : ∀ v, deriv (fun t ↦ p₀ ξ v t) σ = 2 * witnessKernel ξ v := fun v ↦ by
      rw [show (fun t ↦ p₀ ξ v t) = fun t ↦ (‖ξ‖ ^ 2 + 2 * t) * witnessKernel ξ v from
          funext fun _ ↦ by simp [p₀, pHat₀, hq_eq],
        deriv_mul_const_uncond, deriv_norm_sq_add_two_mul]
    have hdx : ∀ v, fderiv ℝ (fun η ↦ p₁ η v σ) ξ v = -(2 * ‖v‖ ^ 2 * witnessKernel ξ v) :=
      fun v ↦ by
      have hconst : (fun η ↦ p₁ η v σ) = fun η ↦ -(witnessKernel ξ v) * (2 * ⟪η, v⟫_ℝ) :=
        funext fun η ↦ by
          have hk : (fun ζ ↦ pHat₀ ζ σ * witnessKernel ζ v) =
              fun ζ ↦ witnessKernel ξ v * (‖ζ‖ ^ 2 + 2 * σ) :=
            funext fun ζ ↦ by simp [pHat₀, witnessKernel, mul_comm]
          rw [show p₁ η v σ = -(1 : ℝ)⁻¹ * fderiv ℝ (fun ζ ↦ pHat₀ ζ σ * witnessKernel ζ v) η v
              from rfl, hk, fderiv_const_mul_eq, smul_apply, smul_eq_mul,
            fderiv_add_const (f := fun ζ : Euc2 ↦ ‖ζ‖ ^ 2), fderiv_norm_sq_apply]; ring
      have hd : HasFDerivAt (fun η : Euc2 ↦ -(witnessKernel ξ v) * (2 * ⟪η, v⟫_ℝ))
          ((-(witnessKernel ξ v) * 2) • (innerSL ℝ).flip v) ξ := by
        have hlin : HasFDerivAt (fun η : Euc2 ↦ ⟪η, v⟫_ℝ) ((innerSL ℝ).flip v) ξ :=
          ((innerSL ℝ : Euc2 →L[ℝ] Euc2 →L[ℝ] ℝ).flip v).hasFDerivAt
        refine ((hlin.const_mul 2).const_mul (-(witnessKernel ξ v))).congr_fderiv ?_
        ext u; simp [smul_apply, smul_eq_mul]; ring
      rw [hconst, hd.fderiv]; simp only [smul_apply, smul_eq_mul,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]; ring
    simp_rw [hdt, hdx, integral_witnessMeasure]; simp [witnessKernel]
  have hp2_sol : ∀ v, deriv (fun t ↦ p₀ ξ v t) σ + fderiv ℝ (fun η ↦ p₁ η v σ) ξ v =
      rankOneTurnOp witnessMeasure 1 (witnessKernel ξ) (fun w ↦ p₂ ξ w σ) v := fun v ↦ by
    rw [show (fun w ↦ p₂ ξ w σ) = -(1 : ℝ)⁻¹ • fun w ↦
        deriv (fun t ↦ p₀ ξ w t) σ + fderiv ℝ (fun η ↦ p₁ η w σ) ξ w from
      funext fun w ↦ by simp [p₂, smul_eq_mul]]
    exact (congrFun (rankOneTurnOp_pseudoInv one_ne_zero (witnessKernel ξ) hp2_int) v).symm
  have hlimit : deriv (fun t ↦ pHat₀ ξ t) σ =
      doubleDivTensor (fun η ↦ pHat₀ η σ • anisotropicDiffTensor witnessMeasure 1 witnessKernel η)
        ξ := by
    have ht : deriv (fun t ↦ pHat₀ ξ t) σ = 2 := deriv_norm_sq_add_two_mul ξ σ
    have hM : (fun η ↦ pHat₀ η σ • anisotropicDiffTensor witnessMeasure 1 witnessKernel η) =
        fun η ↦ Matrix.of fun i j : Fin 2 ↦
          if i = j then (if i = 0 then 2 / 3 * (‖η‖ ^ 2 + 2 * σ) else 1 / 3 * (‖η‖ ^ 2 + 2 * σ))
          else 0 := by
      ext η i j; rw [Matrix.smul_apply, smul_eq_mul, anisotropicDiffTensor_witnessKernel,
        Matrix.of_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp [pHat₀] <;> ring
    have hten : tensorDiv
        (fun η ↦ pHat₀ η σ • anisotropicDiffTensor witnessMeasure 1 witnessKernel η) =
        fun η ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 4 / 3 * η 0 else 2 / 3 * η 1 := by
      ext η i; rw [hM, tensorDiv_apply, Fin.sum_univ_two]
      fin_cases i <;>
        [simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.reduceEq];
         simp only [Fin.isValue, Matrix.of_apply, Fin.mk_one, Fin.reduceEq, ↓reduceIte]] <;>
        (rw [fderiv_const_mul_eq, smul_apply, smul_eq_mul,
          fderiv_add_const (f := fun z : Euc2 ↦ ‖z‖ ^ 2), fderiv_norm_sq_apply,
          EuclideanSpace.inner_single_right]; simp; ring)
    have hdiv : doubleDivTensor
        (fun η ↦ pHat₀ η σ • anisotropicDiffTensor witnessMeasure 1 witnessKernel η) ξ = 2 := by
      rw [doubleDivTensor_def, hten, vectorDiv_apply, Fin.sum_univ_two]
      let p0L : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
      let p1L : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
      have hL : (fun η : Euc2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then 4 / 3 * η 0 else 2 / 3 * η 1) =
          fun η ↦ (4 / 3 * p0L η) • e0 + (2 / 3 * p1L η) • e1 := funext fun η ↦ by
        ext k; fin_cases k <;> simp [p0L, p1L, e0, e1]
      have hfd : HasFDerivAt (fun η : Euc2 ↦ (4 / 3 * p0L η) • e0 + (2 / 3 * p1L η) • e1)
          (((4 / 3 : ℝ) • p0L).smulRight e0 + ((2 / 3 : ℝ) • p1L).smulRight e1) ξ :=
        ((p0L.hasFDerivAt.const_mul (4 / 3)).smul_const e0).add
          ((p1L.hasFDerivAt.const_mul (2 / 3)).smul_const e1)
      rw [hL, hfd.fderiv]; simp [p0L, p1L, e0, e1]; norm_num
    rw [ht, hdiv]
  exact ⟨hne, hp0_zero, hp1_mean, hp1_sol, hp2_sol, hlimit⟩

/-- **Concrete `[Nontrivial]` backward hierarchy witness** on `EuclideanSpace ℝ (Fin 2)` with a
4-point symmetric discrete velocity measure, non-uniform even kernel, and
`S₀(ξ, σ) = exp(-σ) cos(ξ₀) cos(ξ₁)`: verifies the `ε⁰`, `ε¹`, and `ε²` equations, the
parabolic limit `∂_σ S₀ = 𝔻 : ∇² S₀`, and the macroscopic MFPT identity `𝔻 : ∇² τ₀(0) = -1`. -/
theorem parabolicBackward_hierarchy_witness (ξ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (-EuclideanSpace.single 0 1) +
        Measure.dirac (EuclideanSpace.single 1 1) + Measure.dirac (-EuclideanSpace.single 1 1)
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ v ↦ (1 + (v 0 ^ 2 - v 1 ^ 2) / 3) / 4
    let S₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η s ↦ Real.exp (-s) * Real.cos (η 0) * Real.cos (η 1)
    let s₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun η _ s ↦ S₀ η s
    let s₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η v s ↦ (1 : ℝ)⁻¹ * fderiv ℝ (fun ζ ↦ S₀ ζ s) η v
    let s₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun η v s ↦ -(deriv (fun t ↦ s₀ η v t) s - fderiv ℝ (fun ζ ↦ s₁ ζ v s) η v)
    let τ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ ∫ t in Ioi (0 : ℝ), S₀ η t
    rankOneTurnAdjoint ν 1 (q ξ) (fun v ↦ s₀ ξ v σ) = 0 ∧
      (∀ v, -fderiv ℝ (fun η ↦ S₀ η σ) ξ v = rankOneTurnAdjoint ν 1 (q ξ) (fun w ↦ s₁ ξ w σ) v) ∧
      (∀ v, deriv (fun t ↦ s₀ ξ v t) σ - fderiv ℝ (fun η ↦ s₁ η v σ) ξ v =
        rankOneTurnAdjoint ν 1 (q ξ) (fun w ↦ s₂ ξ w σ) v) ∧
      deriv (fun t ↦ S₀ ξ t) σ =
        doubleContractionHessian (anisotropicDiffTensor ν 1 q ξ) (fun η ↦ S₀ η σ) ξ ∧
      doubleContractionHessian (anisotropicDiffTensor ν 1 q 0) τ₀ 0 = -1 := by
  intro ν q S₀ s₀ s₁ s₂ τ₀
  have hν_eq : ν = witnessMeasure := rfl
  have hq_eq : q = witnessKernel := rfl
  rw [hν_eq, hq_eq]
  have hs0_zero : rankOneTurnAdjoint witnessMeasure 1 (witnessKernel ξ) (fun v ↦ s₀ ξ v σ) = 0 :=
    (backwardOrderZero_iff one_ne_zero witnessKernel s₀ ξ σ (integral_witnessKernel ξ)).mpr
      ⟨S₀ ξ σ, fun _ ↦ rfl⟩
  have hs1_sol := backwardOrderOne_solve witnessMeasure_neg_invariant one_ne_zero witnessKernel
    S₀ ξ σ (witnessKernel_even ξ) (integrable_witnessMeasure _)
  have hs2_fn : ∀ (η : Euc2) (s : ℝ) (v : Euc2),
      deriv (fun t ↦ s₀ η v t) s - fderiv ℝ (fun ζ ↦ s₁ ζ v s) η v =
        rankOneTurnAdjoint witnessMeasure 1 (witnessKernel η) (fun w ↦ s₂ η w s) v :=
    fun η s v ↦ by
      rw [show (fun w ↦ s₂ η w s) = -(1 : ℝ)⁻¹ • fun w ↦
          deriv (fun t ↦ s₀ η w t) s - fderiv ℝ (fun ζ ↦ s₁ ζ w s) η w from
        funext fun w ↦ by simp [s₂, smul_eq_mul]]
      exact (congrFun (rankOneTurnAdjoint_pseudoInv one_ne_zero (witness_S0_order2_int η s))
        v).symm
  have hS₀_c2 : ∀ s : ℝ, ContDiff ℝ 2 (fun η : Euc2 ↦ S₀ η s) := fun s ↦ by
    rw [show (fun η : Euc2 ↦ S₀ η s) =
        fun η ↦ Real.exp (-s) * (Real.cos (η 0) * Real.cos (η 1)) from
      funext fun η ↦ mul_assoc _ _ _]
    exact contDiff_const.mul contDiff_witness_cos_prod
  have hpde : deriv (S₀ ξ) σ =
      doubleContractionHessian (anisotropicDiffTensor witnessMeasure 1 witnessKernel ξ)
        (fun η ↦ S₀ η σ) ξ :=
    backwardOrderTwo_eq_doubleContractionHessian 1 witnessKernel s₀ s₁ s₂ S₀ ξ σ
      (integrable_witnessMeasure _) (integral_witnessKernel ξ) (integrable_witnessMeasure _)
      (hs2_fn ξ σ) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [s₁])
      (hS₀_c2 σ).contDiffAt (fun _ _ ↦ integrable_witnessMeasure _)
  have hmacro : doubleContractionHessian (anisotropicDiffTensor witnessMeasure 1 witnessKernel 0)
      τ₀ 0 = -1 := by
    have hτ₀_eq : τ₀ = fun η ↦ Real.cos (η 0) * Real.cos (η 1) := funext fun η ↦ by
      simp only [τ₀, S₀, mul_assoc, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    rw [hτ₀_eq, anisotropicDiffTensor_witnessKernel, doubleContractionHessian_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero,
      zero_add, fderiv_fderiv_cos_prod_apply, PiLp.zero_apply, Real.cos_zero, Real.sin_zero,
      PiLp.single_apply]
    norm_num
  exact ⟨hs0_zero, hs1_sol, hs2_fn ξ σ, hpde, hmacro⟩

/-- **Concrete `[Nontrivial]` scaling counterexample witness** on `EuclideanSpace ℝ (Fin 2)`
with the quadratic solution `τ(ξ) = (1 - ‖ξ‖²) / 2` and `ε = 1 / 2`: verifies macroscale `-1`,
repaired `parabolicMFPTRescale (1 / 2) τ` giving `-1`, and positive-exponent
`T_err(x) = (1 / 2)² τ((1 / 2) • x)` giving `-(1 / 16) ≠ -1`. -/
theorem anisotropicMFPT_erratum_witness (x : EuclideanSpace ℝ (Fin 2)) :
    let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (1 - ‖ξ‖ ^ 2) / 2
    let ε : ℝ := 1 / 2
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ v ↦ (1 + (v 0 ^ 2 - v 1 ^ 2) / 3) / 4
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (-EuclideanSpace.single 0 1) +
        Measure.dirac (EuclideanSpace.single 1 1) + Measure.dirac (-EuclideanSpace.single 1 1)
    doubleContractionHessian (anisotropicDiffTensor ν 1 q (ε • x)) τ (ε • x) = -1 ∧
      doubleContractionHessian (anisotropicDiffTensor ν 1 q x) (parabolicMFPTRescale ε τ) x = -1 ∧
      IsAnisotropicMFPTSolOn (fun y ↦ anisotropicDiffTensor ν 1 q y)
        univ (parabolicMFPTRescale ε τ) ∧
      doubleContractionHessian (anisotropicDiffTensor ν 1 q x)
        (fun y ↦ ε ^ 2 * τ (ε • y)) x = -(1 / 16) ∧
      doubleContractionHessian (anisotropicDiffTensor ν 1 q x)
        (fun y ↦ ε ^ 2 * τ (ε • y)) x ≠ -1 := by
  intro τ ε q ν
  have hν_eq : ν = witnessMeasure := rfl
  have hq_eq : q = witnessKernel := rfl
  rw [hν_eq, hq_eq]
  have hτ_c2 : ContDiff ℝ 2 τ := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2
  have hτ_pt : ∀ ξ : Euc2,
      doubleContractionHessian (anisotropicDiffTensor witnessMeasure 1 witnessKernel ξ) τ ξ =
        -1 := fun ξ ↦ by
    have hfd : fderiv ℝ (fderiv ℝ τ) ξ =
        -(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fun η : Euc2 ↦ ‖η‖ ^ 2)) ξ := by
      have hrew : τ = fun η : Euc2 ↦ (1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * ‖η‖ ^ 2 := funext fun η ↦ by
        simp only [τ]; ring
      have h1 : fderiv ℝ τ = fun η ↦ (-(1 / 2 : ℝ)) • fderiv ℝ (fun ζ : Euc2 ↦ ‖ζ‖ ^ 2) η := by
        ext η v; rw [hrew, fderiv_const_add, fderiv_const_mul_eq]
      rw [h1, fderiv_const_smul_eq]
    rw [anisotropicDiffTensor_witnessKernel, doubleContractionHessian_def, hfd, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero,
      smul_apply, smul_eq_mul, fderiv_fderiv_norm_sq_apply, EuclideanSpace.inner_single_right,
      PiLp.single_apply, conj_trivial]
    norm_num
  have hrep :=
    doubleContractionHessian_parabolicMFPTRescale_eq_neg_one 1 witnessKernel witnessKernel
      (by norm_num : ε ≠ 0) τ x (fun _ ↦ rfl) (hτ_pt (ε • x))
  have hsol : IsAnisotropicMFPTSolOn
      (fun y ↦ anisotropicDiffTensor witnessMeasure 1 witnessKernel y) univ
      (parabolicMFPTRescale ε τ) := by
    refine anisotropicMFPT_microScale_repaired 1 witnessKernel witnessKernel
      (by norm_num : ε ≠ 0) univ τ (fun _ _ _ ↦ rfl) ?_
    rw [isAnisotropicMFPTSolOn_iff]
    refine ⟨fun ξ _ ↦ hτ_c2.contDiffAt, fun ξ _ ↦ ?_⟩
    rw [← doubleContractionHessian_eq_anisotropicMFPTOp]; exact hτ_pt ξ
  have herr_eq := doubleContractionHessian_erratumScale_eq 1 witnessKernel witnessKernel ε τ x
    (fun _ ↦ rfl) (hτ_pt (ε • x))
  have herr_val : doubleContractionHessian (anisotropicDiffTensor witnessMeasure 1 witnessKernel x)
      (fun y ↦ ε ^ 2 * τ (ε • y)) x = -(1 / 16) := by rw [herr_eq]; norm_num [ε]
  have herr_ne := anisotropicMFPT_erratum_formula_ne_neg_one 1 witnessKernel witnessKernel
    (by norm_num : 0 < ε) (by norm_num : ε ≠ 1) τ x (fun _ ↦ rfl) (hτ_pt (ε • x))
  exact ⟨hτ_pt (ε • x), hrep, hsol, herr_val, herr_ne⟩

end Witnesses

end RepairedRescalingAndErratum5

end Papers.arxiv_2404_00400
