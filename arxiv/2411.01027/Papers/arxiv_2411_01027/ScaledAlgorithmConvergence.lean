module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01027.AlgorithmConvergence

/-!
# Convergence of Scaled PnP-ISTA and Scaled PnP-FISTA (Kernel Denoisers) & Witnesses

This module formalizes Scaled PnP-ISTA and Scaled PnP-FISTA (Eq. (7), Section 2,
Section 4 Theorem 4.1, and Section 5) for nonsymmetric kernel denoisers `W = D⁻¹ K` from
Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity of PnP Regularization Using Linear
Denoisers"* (`arXiv:2411.01027v1`), together with concrete `Fin 2` non-vacuity witnesses for both
symmetric and nonsymmetric algorithms.

## Main declarations

- Scaled PnP-ISTA (`D = diag(K e)`, `∇_D ℓ_A = D⁻¹ ∇ℓ_A`):
  `Papers.arxiv_2411_01027.scaledPnpIstaStep`, `Papers.arxiv_2411_01027.scaledPnpIstaIter`,
  `Papers.arxiv_2411_01027.IsKernelMatrix.weightedNorm_kernelGrad_leastSquaresObj_sub_le`,
  `Papers.arxiv_2411_01027.IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaIter`,
  `Papers.arxiv_2411_01027.scaledPnpIsta_suboptimality_le` (`O(1 / k)`),
  `Papers.arxiv_2411_01027.scaledPnpIsta_tendsto_obj`, and
  `Papers.arxiv_2411_01027.scaledPnpIsta_tendsto` (plus repaired Corollary 3.2 cases).
- Scaled PnP-FISTA: `Papers.arxiv_2411_01027.scaledPnpFistaState`,
  `Papers.arxiv_2411_01027.scaledPnpFistaX`, `Papers.arxiv_2411_01027.scaledPnpFistaY`,
  `Papers.arxiv_2411_01027.IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaX`,
  `Papers.arxiv_2411_01027.scaledPnpFista_suboptimality_le` (`O(1 / k^2)`),
  `Papers.arxiv_2411_01027.scaledPnpFista_tendsto_obj`, and
  `Papers.arxiv_2411_01027.scaledPnpFista_tendsto` (plus repaired Corollary 3.2 cases).
- Non-vacuity `Fin 2` convergence witnesses:
  `Papers.arxiv_2411_01027.pnpIsta_pnpFista_fin_two_witness` and
  `Papers.arxiv_2411_01027.scaledPnp_fin_two_nonsym_witness`.

## Source correspondence

- `mansucript.tex`, Section 2 (Eq. (7), lines 233–240) and Section 4 (lines 428–438):
  `scaledPnpIstaStep`, `scaledPnpIstaIter`, `scaledPnpFistaState`, `scaledPnpFistaX`,
  `scaledPnpFistaY`.
- `mansucript.tex`, Theorem 4.1 (lines 430–433) and Conclusion (line 473):
  `scaledPnpIsta_tendsto`, `scaledPnpFista_tendsto`, and repaired inpainting, deblurring, and
  superresolution specializations.

## Formalization Notes

- The `scaledPnpIsta_*` and `scaledPnpFista_*` Corollary 3.2 specializations include the repaired
  irreducibility hypothesis `K.IsIrreducible`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology PaperLib
open scoped Matrix Matrix.Norms.L2Operator NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Scaled PnP-ISTA and Scaled PnP-FISTA for Nonsymmetric Kernel Denoisers -/

section ScaledKernelAlgorithms

variable {m n : ℕ}

/-- Rectangular `Matrix.toEuclideanLin` coordinate identity. -/
private lemma toEuclideanLin_ofLp_scaled {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- One Scaled PnP-ISTA update step (Eq. (3) with Eq. (7)):
`x ↦ W (x - γ ∇_D ℓ_A(x))`, where `W = D⁻¹ K` and `∇_D ℓ_A(x) = D⁻¹ Aᵀ (A x - b)`. -/
noncomputable def scaledPnpIstaStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (kernelDenoiser K).toEuclideanLin
    (x - (γ : ℝ) • kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) x)

/-- Definitional unfolding of `scaledPnpIstaStep`. -/
theorem scaledPnpIstaStep_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledPnpIstaStep A b K γ x =
      (kernelDenoiser K).toEuclideanLin
        (x - (γ : ℝ) • kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) x) := by
  rfl

/-- `D`-norm Lipschitz constant `L_D = ‖A D^{-1/2}‖ ^ 2` of the scaled gradient `∇_D ℓ_A`. -/
theorem IsKernelMatrix.weightedNorm_kernelGrad_leastSquaresObj_sub_le
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm (kernelNormDiag K)
        (kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) x -
          kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) y) ≤
      ‖A * kernelNormDiagInvSqrt K‖ ^ 2 *
        Matrix.weightedNorm (kernelNormDiag K) (x - y) := by
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self]
  have hlhs : (kernelNormDiagSqrt K).toEuclideanLin
      (kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) x -
        kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) y) =
      ((A * kernelNormDiagInvSqrt K)ᵀ * (A * kernelNormDiagInvSqrt K)).toEuclideanLin
        ((kernelNormDiagSqrt K).toEuclideanLin (x - y)) := by
    apply WithLp.ofLp_injective 2
    simp only [kernelGrad_def, ← map_sub, toEuclideanLin_ofLp_scaled]
    have hgrad_sub : Aᵀ *ᵥ ((A.toEuclideanLin x - b) - (A.toEuclideanLin y - b)).ofLp =
        Aᵀ *ᵥ (A *ᵥ (x - y).ofLp) := by
      congr 1
      have hlin : (A.toEuclideanLin x - b) - (A.toEuclideanLin y - b) =
          A.toEuclideanLin (x - y) := by
        rw [map_sub]; abel
      rw [hlin, toEuclideanLin_ofLp_scaled]
    rw [hgrad_sub]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    calc
      kernelNormDiagSqrt K * ((kernelNormDiag K)⁻¹ * (Aᵀ * A))
          = (kernelNormDiagSqrt K * (kernelNormDiag K)⁻¹) * (Aᵀ * A) := by
            simp only [Matrix.mul_assoc]
      _ = kernelNormDiagInvSqrt K * (Aᵀ * A) := by
            rw [hK.kernelNormDiagSqrt_mul_inv]
      _ = (kernelNormDiagInvSqrt K * (Aᵀ * A)) * 1 := (Matrix.mul_one _).symm
      _ = (kernelNormDiagInvSqrt K * (Aᵀ * A)) *
            (kernelNormDiagInvSqrt K * kernelNormDiagSqrt K) := by
            rw [hK.kernelNormDiagInvSqrt_mul_sqrt]
      _ = ((A * kernelNormDiagInvSqrt K)ᵀ * (A * kernelNormDiagInvSqrt K)) *
            kernelNormDiagSqrt K := by
            rw [Matrix.transpose_mul, kernelNormDiagInvSqrt_transpose]
            simp only [Matrix.mul_assoc]
  rw [hlhs]
  refine (Matrix.norm_toEuclideanLin_le _ _).trans ?_
  rw [Matrix.l2_opNorm_transpose_mul_self]

/-- Intertwining identity
`D^{1/2} (scaledPnpIstaStep A b K γ x) = pnpIstaStep (A D^{-1/2}) b W_s γ (D^{1/2} x)`. -/
theorem IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaStep
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpIstaStep A b K γ x) =
      pnpIstaStep (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
        ((kernelNormDiagSqrt K).toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  rw [scaledPnpIstaStep_def, pnpIstaStep_def]
  simp only [toEuclideanLin_ofLp_scaled, kernelGrad_def, WithLp.ofLp_sub, WithLp.ofLp_smul]
  rw [Matrix.mulVec_mulVec, hK.kernelNormDiagSqrt_mul_kernelDenoiser, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  congr 2
  rw [Matrix.mulVec_mulVec, hK.kernelNormDiagSqrt_mul_inv, Matrix.transpose_mul,
    kernelNormDiagInvSqrt_transpose, ← Matrix.mulVec_mulVec]
  congr 2
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hK.kernelNormDiagInvSqrt_mul_sqrt, Matrix.mul_one]

/-- Scaled PnP-ISTA iterate sequence `x_{k+1} = D⁻¹ K (x_k - γ D⁻¹ Aᵀ (A x_k - b))`. -/
noncomputable def scaledPnpIstaIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => scaledPnpIstaStep A b K γ (scaledPnpIstaIter A b K γ x₀ k)

/-- Initial Scaled PnP-ISTA iterate. -/
@[simp, grind =]
theorem scaledPnpIstaIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : scaledPnpIstaIter A b K γ x₀ 0 = x₀ := by
  rfl

/-- Successor step for `scaledPnpIstaIter`. -/
@[simp, grind =]
theorem scaledPnpIstaIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpIstaIter A b K γ x₀ (k + 1) =
      scaledPnpIstaStep A b K γ (scaledPnpIstaIter A b K γ x₀ k) := by
  rfl

/-- Definitional characterization of `scaledPnpIstaIter`. -/
theorem scaledPnpIstaIter_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpIstaIter A b K γ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ scaledPnpIstaStep A b K γ (scaledPnpIstaIter A b K γ x₀ m)) := by
  cases k <;> rfl

/-- Exact `D^{1/2}` conjugacy:
`D^{1/2} (scaledPnpIstaIter A b K γ x₀ k) = pnpIstaIter (A D^{-1/2}) b W_s γ (D^{1/2} x₀) k`. -/
theorem IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaIter
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpIstaIter A b K γ x₀ k) =
      pnpIstaIter (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
        ((kernelNormDiagSqrt K).toEuclideanLin x₀) k := by
  induction k with
  | zero => rw [scaledPnpIstaIter_zero, pnpIstaIter_zero]
  | succ k ih =>
    rw [scaledPnpIstaIter_succ, pnpIstaIter_succ,
      hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaStep A b γ, ih]

/-- Forward pullback identity
`kernelPnPObj A b K lam u = symmPnPObj (A D^{-1/2}) b W_s lam (D^{1/2} u)`. -/
theorem IsKernelMatrix.kernelPnPObj_eq_symmPnPObj_sqrt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kernelPnPObj A b K lam u =
      symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam
        ((kernelNormDiagSqrt K).toEuclideanLin u) := by
  have hid : (kernelNormDiagInvSqrt K).toEuclideanLin ((kernelNormDiagSqrt K).toEuclideanLin u) =
      u := by
    apply WithLp.ofLp_injective 2
    change kernelNormDiagInvSqrt K *ᵥ (kernelNormDiagSqrt K *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, hK.kernelNormDiagInvSqrt_mul_sqrt, Matrix.one_mulVec]
  conv_lhs => rw [← hid]
  exact hK.kernelPnPObj_mulVec_invSqrt A b lam _

/-- Helper: `IsMinOn (kernelPnPObj A b K lam) Set.univ xStar` pushes forward to
`IsMinOn (symmPnPObj (A D^{-1/2}) b W_s lam) Set.univ (D^{1/2} xStar)`. -/
private lemma isMinOn_symm_sqrt_of_isMinOn_kernel (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (lam : ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) :
    IsMinOn (symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam) Set.univ
      ((kernelNormDiagSqrt K).toEuclideanLin xStar) := by
  intro y _
  change symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam
      ((kernelNormDiagSqrt K).toEuclideanLin xStar) ≤
    symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam y
  rw [← hK.kernelPnPObj_eq_symmPnPObj_sqrt A b lam xStar,
    ← hK.kernelPnPObj_mulVec_invSqrt A b lam y]
  exact hmin (mem_univ _)

/-- Helper relating `(kernelPnPObj A b K γ⁻¹ u).toReal` to `TauCeti.compositeObj` at
`D^{1/2} u` whenever `symmDenoiserReg (W_s) (D^{1/2} u) ≠ ⊤`. -/
private lemma kernelPnPObj_toReal_eq_compositeObj_sqrt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : symmDenoiserReg (symmKernelMatrix K)
      ((kernelNormDiagSqrt K).toEuclideanLin u) ≠ ⊤) :
    (kernelPnPObj A b K (γ : ℝ)⁻¹ u).toReal =
      TauCeti.compositeObj
        (Optimization.leastSquaresObj
          (A * kernelNormDiagInvSqrt K).toEuclideanLin.toContinuousLinearMap b)
        (fun w ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg (symmKernelMatrix K) w)
        ((kernelNormDiagSqrt K).toEuclideanLin u) := by
  have hψdom : (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg (symmKernelMatrix K)
      ((kernelNormDiagSqrt K).toEuclideanLin u) ≠ ⊤ := by
    rw [← EReal.coe_toReal hu (symmDenoiserReg_ne_bot _ _), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have heq : ((TauCeti.compositeObj
      (Optimization.leastSquaresObj
        (A * kernelNormDiagInvSqrt K).toEuclideanLin.toContinuousLinearMap b)
      (fun w ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg (symmKernelMatrix K) w)
      ((kernelNormDiagSqrt K).toEuclideanLin u) : ℝ) : EReal) =
      kernelPnPObj A b K (γ : ℝ)⁻¹ u := by
    rw [← TauCeti.erealCompositeObj_eq_coe_compositeObj
      (f := Optimization.leastSquaresObj
        (A * kernelNormDiagInvSqrt K).toEuclideanLin.toContinuousLinearMap b)
      (ψ := fun w ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg (symmKernelMatrix K) w)
      ((isProper_inv_smul_symmDenoiserReg
        hK.isSymmContractionMatrix_symmKernelMatrix hγ).ne_bot _) hψdom]
    rw [hK.kernelPnPObj_eq_symmPnPObj_sqrt, symmPnPObj_def]
    rfl
  rw [← heq, EReal.toReal_coe]

/-- **Scaled PnP-ISTA `O(1 / k)` convergence rate in the `D`-weighted norm**. -/
theorem scaledPnpIsta_suboptimality_le (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : kernelDenoiserReg K z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (kernelPnPObj A b K (γ : ℝ)⁻¹ (scaledPnpIstaIter A b K γ x₀ k)).toReal -
        (kernelPnPObj A b K (γ : ℝ)⁻¹ z).toReal ≤
      Matrix.weightedNorm (kernelNormDiag K) (x₀ - z) ^ 2 / (2 * (γ : ℝ) * k) := by
  have hz' :
      symmDenoiserReg (symmKernelMatrix K) ((kernelNormDiagSqrt K).toEuclideanLin z) ≠ ⊤ := by
    simpa [kernelDenoiserReg_def] using hz
  have hrate := pnpIsta_suboptimality_le (A * kernelNormDiagInvSqrt K) b
    hK.isSymmContractionMatrix_symmKernelMatrix hγ hstep
    ((kernelNormDiagSqrt K).toEuclideanLin x₀) hz' hk
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  have hdom : symmDenoiserReg (symmKernelMatrix K)
      ((kernelNormDiagSqrt K).toEuclideanLin (scaledPnpIstaIter A b K γ x₀ k)) ≠ ⊤ := by
    have hψ := isProper_inv_smul_symmDenoiserReg hK.isSymmContractionMatrix_symmKernelMatrix hγ
    have hd := TauCeti.apply_proxGradIter_ne_top
      (fun u ↦ (A * kernelNormDiagInvSqrt K)ᵀ.toEuclideanLin
        ((A * kernelNormDiagInvSqrt K).toEuclideanLin u - b))
      hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg
        hK.isSymmContractionMatrix_symmKernelMatrix hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg
        hK.isSymmContractionMatrix_symmKernelMatrix hγ)
      hγ ((kernelNormDiagSqrt K).toEuclideanLin x₀) hk
    rw [← pnpIstaIter_eq_proxGradIter _ _ hK.isSymmContractionMatrix_symmKernelMatrix hγ,
      ← hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaIter A b γ x₀ k] at hd
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hγinv] at hd
    exact hd rfl
  have hk_real := kernelPnPObj_toReal_eq_compositeObj_sqrt A b hK hγ hdom
  rw [hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaIter A b γ x₀ k] at hk_real
  have hz_real := kernelPnPObj_toReal_eq_compositeObj_sqrt A b hK hγ hz'
  have hwn : ‖(kernelNormDiagSqrt K).toEuclideanLin x₀ -
      (kernelNormDiagSqrt K).toEuclideanLin z‖ =
      Matrix.weightedNorm (kernelNormDiag K) (x₀ - z) := by
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self,
      map_sub]
  rw [hk_real, hz_real]
  rwa [hwn] at hrate

/-- **Unconditional objective convergence for Scaled PnP-ISTA**. -/
theorem scaledPnpIsta_tendsto_obj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ kernelPnPObj A b K (γ : ℝ)⁻¹ (scaledPnpIstaIter A b K γ x₀ k))
      atTop (𝓝 (kernelPnPObj A b K (γ : ℝ)⁻¹ xStar)) := by
  have hmin' := isMinOn_symm_sqrt_of_isMinOn_kernel A b hK (γ : ℝ)⁻¹ hmin
  have hobj := pnpIsta_tendsto_obj (A * kernelNormDiagInvSqrt K) b
    hK.isSymmContractionMatrix_symmKernelMatrix hγ hstep hmin'
    ((kernelNormDiagSqrt K).toEuclideanLin x₀)
  rw [← hK.kernelPnPObj_eq_symmPnPObj_sqrt A b (γ : ℝ)⁻¹ xStar] at hobj
  refine hobj.congr fun k ↦ ?_
  rw [← hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaIter A b γ x₀ k,
    ← hK.kernelPnPObj_eq_symmPnPObj_sqrt A b (γ : ℝ)⁻¹ _]

/-- **Theorem 4.1 for Scaled PnP-ISTA (nonsymmetric kernel denoiser, general case)**. -/
theorem scaledPnpIsta_tendsto (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    (hker : LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin = ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpIstaIter A b K γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_kernel A b hK hγinv hker
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (scaledPnpIsta_tendsto_obj A b hK hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for Scaled PnP-ISTA (repaired Corollary 3.2 general forward model)**. -/
theorem scaledPnpIsta_tendsto_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpIstaIter A b K γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_kernel_of_isIrreducible hAe b hK hIrr hγinv
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (scaledPnpIsta_tendsto_obj A b hK hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for Scaled PnP-ISTA (repaired Corollary 3.2 inpainting)**. -/
theorem scaledPnpIsta_tendsto_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpIstaIter A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

/-- **Theorem 4.1 for Scaled PnP-ISTA (repaired Corollary 3.2 deblurring)**. -/
theorem scaledPnpIsta_tendsto_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpIstaIter A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

/-- **Theorem 4.1 for Scaled PnP-ISTA (repaired Corollary 3.2 superresolution)**. -/
theorem scaledPnpIsta_tendsto_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpIstaIter A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

/-- Coupled Scaled PnP-FISTA state recursion `(x_k, y_k)` for a kernel denoiser `D⁻¹ K`. -/
noncomputable def scaledPnpFistaState (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := scaledPnpFistaState A b K γ x₀ k
    let xNext := scaledPnpIstaStep A b K γ p.2
    (xNext,
      xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) • (xNext - p.1))

/-- Primal iterate `x_k` of Scaled PnP-FISTA. -/
noncomputable def scaledPnpFistaX (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (scaledPnpFistaState A b K γ x₀ k).1

/-- Extrapolated iterate `y_k` of Scaled PnP-FISTA. -/
noncomputable def scaledPnpFistaY (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (scaledPnpFistaState A b K γ x₀ k).2

/-- Definitional characterization of `scaledPnpFistaState`. -/
theorem scaledPnpFistaState_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaState A b K γ x₀ k =
      Nat.casesOn k (x₀, x₀) fun j ↦
        let p := scaledPnpFistaState A b K γ x₀ j
        let xNext := scaledPnpIstaStep A b K γ p.2
        (xNext,
          xNext + ((TauCeti.nesterovWeight j - 1) / TauCeti.nesterovWeight (j + 1)) •
            (xNext - p.1)) := by
  cases k <;> rfl

/-- Definitional unfolding of `scaledPnpFistaX`. -/
theorem scaledPnpFistaX_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaX A b K γ x₀ k = (scaledPnpFistaState A b K γ x₀ k).1 := by
  rfl

/-- Definitional unfolding of `scaledPnpFistaY`. -/
theorem scaledPnpFistaY_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaY A b K γ x₀ k = (scaledPnpFistaState A b K γ x₀ k).2 := by
  rfl

/-- Initial Scaled PnP-FISTA state. -/
@[simp, grind =]
theorem scaledPnpFistaState_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : scaledPnpFistaState A b K γ x₀ 0 = (x₀, x₀) := by
  rfl

/-- Successor Scaled PnP-FISTA state. -/
@[simp, grind =]
theorem scaledPnpFistaState_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaState A b K γ x₀ (k + 1) =
      let p := scaledPnpFistaState A b K γ x₀ k
      let xNext := scaledPnpIstaStep A b K γ p.2
      (xNext,
        xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
          (xNext - p.1)) := by
  rfl

/-- Initial primal Scaled PnP-FISTA iterate. -/
@[simp, grind =]
theorem scaledPnpFistaX_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : scaledPnpFistaX A b K γ x₀ 0 = x₀ := by
  rfl

/-- Initial extrapolated Scaled PnP-FISTA iterate. -/
@[simp, grind =]
theorem scaledPnpFistaY_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : scaledPnpFistaY A b K γ x₀ 0 = x₀ := by
  rfl

/-- Successor primal Scaled PnP-FISTA iterate. -/
@[simp, grind =]
theorem scaledPnpFistaX_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaX A b K γ x₀ (k + 1) =
      scaledPnpIstaStep A b K γ (scaledPnpFistaY A b K γ x₀ k) := by
  rfl

/-- Successor extrapolated Scaled PnP-FISTA iterate. -/
@[simp, grind =]
theorem scaledPnpFistaY_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaY A b K γ x₀ (k + 1) =
      let xNext := scaledPnpIstaStep A b K γ (scaledPnpFistaY A b K γ x₀ k)
      xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
        (xNext - scaledPnpFistaX A b K γ x₀ k) := by
  rfl

/-- Exact `D^{1/2}` conjugacy between Scaled PnP-FISTA and symmetric PnP-FISTA. -/
theorem IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaState
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaState A b K γ x₀ k).1,
        (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaState A b K γ x₀ k).2) =
      pnpFistaState (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
        ((kernelNormDiagSqrt K).toEuclideanLin x₀) k := by
  induction k with
  | zero =>
    rw [pnpFistaState_zero]
    rfl
  | succ k ih =>
    have ih1 : (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaState A b K γ x₀ k).1 =
        (pnpFistaState (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
          ((kernelNormDiagSqrt K).toEuclideanLin x₀) k).1 := congrArg Prod.fst ih
    have ih2 : (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaState A b K γ x₀ k).2 =
        (pnpFistaState (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
          ((kernelNormDiagSqrt K).toEuclideanLin x₀) k).2 := congrArg Prod.snd ih
    rw [pnpFistaState_succ]
    simp only [scaledPnpFistaState]
    ext1
    · dsimp only
      rw [hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaStep A b γ, ih2]
    · dsimp only
      rw [map_add, map_smul, map_sub,
        hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpIstaStep A b γ, ih1, ih2]

/-- Primal conjugacy `D^{1/2} (scaledPnpFistaX ... k) = pnpFistaX ... k`. -/
theorem IsKernelMatrix.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaX
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaX A b K γ x₀ k) =
      pnpFistaX (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) γ
        ((kernelNormDiagSqrt K).toEuclideanLin x₀) k := by
  rw [scaledPnpFistaX_def, pnpFistaX_def]
  exact congrArg Prod.fst (hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaState A b γ x₀ k)

/-- **Scaled PnP-FISTA `O(1 / k^2)` convergence rate in the `D`-weighted norm**. -/
theorem scaledPnpFista_suboptimality_le (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : kernelDenoiserReg K z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (kernelPnPObj A b K (γ : ℝ)⁻¹ (scaledPnpFistaX A b K γ x₀ k)).toReal -
        (kernelPnPObj A b K (γ : ℝ)⁻¹ z).toReal ≤
      2 * Matrix.weightedNorm (kernelNormDiag K) (x₀ - z) ^ 2 /
        ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  have hz' :
      symmDenoiserReg (symmKernelMatrix K) ((kernelNormDiagSqrt K).toEuclideanLin z) ≠ ⊤ := by
    simpa [kernelDenoiserReg_def] using hz
  have hrate := pnpFista_suboptimality_le (A * kernelNormDiagInvSqrt K) b
    hK.isSymmContractionMatrix_symmKernelMatrix hγ hstep
    ((kernelNormDiagSqrt K).toEuclideanLin x₀) hz' hk
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista
    (fun u ↦ (A * kernelNormDiagInvSqrt K)ᵀ.toEuclideanLin
      ((A * kernelNormDiagInvSqrt K).toEuclideanLin u - b))
    (fun u ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg (symmKernelMatrix K) u) γ
    TauCeti.isNesterovWeightSeq_nesterovWeight ((kernelNormDiagSqrt K).toEuclideanLin x₀)
  have hdom : symmDenoiserReg (symmKernelMatrix K)
      ((kernelNormDiagSqrt K).toEuclideanLin (scaledPnpFistaX A b K γ x₀ (m + 1))) ≠ ⊤ := by
    have hψ := isProper_inv_smul_symmDenoiserReg hK.isSymmContractionMatrix_symmKernelMatrix hγ
    have hd := TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg
        hK.isSymmContractionMatrix_symmKernelMatrix hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg hK.isSymmContractionMatrix_symmKernelMatrix hγ)
      hγ htraj m
    rw [← pnpFistaX_eq_fistaX _ _ hK.isSymmContractionMatrix_symmKernelMatrix hγ,
      ← hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaX A b γ x₀ (m + 1)] at hd
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hγinv] at hd
    exact hd rfl
  have hk_real := kernelPnPObj_toReal_eq_compositeObj_sqrt A b hK hγ hdom
  rw [hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaX A b γ x₀ (m + 1)] at hk_real
  have hz_real := kernelPnPObj_toReal_eq_compositeObj_sqrt A b hK hγ hz'
  have hwn : ‖(kernelNormDiagSqrt K).toEuclideanLin x₀ -
      (kernelNormDiagSqrt K).toEuclideanLin z‖ =
      Matrix.weightedNorm (kernelNormDiag K) (x₀ - z) := by
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self,
      map_sub]
  rw [hk_real, hz_real]
  rwa [hwn] at hrate

/-- **Unconditional objective convergence for Scaled PnP-FISTA**. -/
theorem scaledPnpFista_tendsto_obj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ kernelPnPObj A b K (γ : ℝ)⁻¹ (scaledPnpFistaX A b K γ x₀ k))
      atTop (𝓝 (kernelPnPObj A b K (γ : ℝ)⁻¹ xStar)) := by
  have hmin' := isMinOn_symm_sqrt_of_isMinOn_kernel A b hK (γ : ℝ)⁻¹ hmin
  have hobj := pnpFista_tendsto_obj (A * kernelNormDiagInvSqrt K) b
    hK.isSymmContractionMatrix_symmKernelMatrix hγ hstep hmin'
    ((kernelNormDiagSqrt K).toEuclideanLin x₀)
  rw [← hK.kernelPnPObj_eq_symmPnPObj_sqrt A b (γ : ℝ)⁻¹ xStar] at hobj
  refine hobj.congr fun k ↦ ?_
  rw [← hK.toEuclideanLin_kernelNormDiagSqrt_scaledPnpFistaX A b γ x₀ k,
    ← hK.kernelPnPObj_eq_symmPnPObj_sqrt A b (γ : ℝ)⁻¹ _]

/-- **Theorem 4.1 for Scaled PnP-FISTA (nonsymmetric kernel denoiser, general case)** — resolves
the iterate convergence of scaled PnP-FISTA highlighted in Section 5 (Conclusion). -/
theorem scaledPnpFista_tendsto (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1)
    (hker : LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin = ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpFistaX A b K γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_kernel A b hK hγinv hker
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (scaledPnpFista_tendsto_obj A b hK hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for Scaled PnP-FISTA (repaired Corollary 3.2 general forward model)**. -/
theorem scaledPnpFista_tendsto_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpFistaX A b K γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_kernel_of_isIrreducible hAe b hK hIrr hγinv
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (scaledPnpFista_tendsto_obj A b hK hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for Scaled PnP-FISTA (repaired Corollary 3.2 inpainting)**. -/
theorem scaledPnpFista_tendsto_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpFistaX A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

/-- **Theorem 4.1 for Scaled PnP-FISTA (repaired Corollary 3.2 deblurring)**. -/
theorem scaledPnpFista_tendsto_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpFistaX A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

/-- **Theorem 4.1 for Scaled PnP-FISTA (repaired Corollary 3.2 superresolution)**. -/
theorem scaledPnpFista_tendsto_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (scaledPnpFistaX A b K γ x₀) atTop (𝓝 xStar) :=
  scaledPnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hγ hstep

end ScaledKernelAlgorithms

/-! ### Non-Vacuity Convergence Witnesses on `Fin 2` -/

section Witnesses

/-- Active `Fin 2` non-vacuity witness for PnP-ISTA and PnP-FISTA convergence:
with `W = [[2/3, 1/3], [1/3, 2/3]]`, inpainting `A = [1, 0]`, and `γ = 1`, `(γ : ℝ) * ‖A‖ ^ 2 ≤ 1`
holds and both `pnpIstaIter` and `pnpFistaX` converge globally from any `x₀` to the unique
minimizer `x*` of `symmPnPObj A b W 1`. -/
theorem pnpIsta_pnpFista_fin_two_witness (b : EuclideanSpace ℝ (Fin 1)) :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
    let A : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsMinOn (symmPnPObj A b W 1) Set.univ xStar ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (pnpIstaIter A b W 1 x₀) atTop (𝓝 xStar) ∧
        Tendsto (pnpFistaX A b W 1 x₀) atTop (𝓝 xStar) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hWherm : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hWpsd : W.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hWherm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, W, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hWnn : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hWirr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hWnn]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [W]
  have hWstoch : W *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hAinp : IsInpaintingMatrix A := by
    rw [isInpaintingMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ⟨0, 0, ?_⟩⟩
    · fin_cases i; fin_cases j <;> simp [A]
    · fin_cases i; simp [A]
    · simp [A]
  have hAnorm : ‖A‖ ≤ 1 := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun u ↦ ?_
    rw [one_mul]
    have hsq : ‖A.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      have h0 : (A.toEuclideanLin u 0) = u 0 := by
        change (A *ᵥ u.ofLp) 0 = u 0
        simp [A, Matrix.mulVec, dotProduct]
      rw [h0]
      linarith [sq_nonneg ‖u 1‖]
    nlinarith [norm_nonneg (A.toEuclideanLin u), norm_nonneg u]
  have hstep : ((1 : ℝ≥0) : ℝ) * ‖A‖ ^ 2 ≤ 1 := by
    rw [NNReal.coe_one, one_mul]
    nlinarith [norm_nonneg A]
  obtain ⟨⟨xStar, hmin, huniq⟩, his⟩ :=
    pnpIsta_tendsto_inpainting hAinp b hWpsd hWirr hWstoch zero_lt_one hstep
  obtain ⟨_, hfista⟩ :=
    pnpFista_tendsto_inpainting hAinp b hWpsd hWirr hWstoch zero_lt_one hstep
  rw [show ((1 : ℝ≥0) : ℝ)⁻¹ = 1 by norm_num] at hmin huniq his hfista
  refine ⟨xStar, ⟨hmin, fun x₀ ↦ ⟨his hmin x₀, hfista hmin x₀⟩⟩, fun y ⟨hy_min, _⟩ ↦
    huniq y hy_min⟩

/-- Active `Fin 2` non-vacuity witness for Scaled PnP-ISTA and Scaled PnP-FISTA with a
nonsymmetric kernel denoiser (`K = [[3, 1], [1, 2]]`, inpainting `A = [1, 0]`, `γ = 1`). -/
theorem scaledPnp_fin_two_nonsym_witness (b : EuclideanSpace ℝ (Fin 1)) :
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 2
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsMinOn (kernelPnPObj A b K 1) Set.univ xStar ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (scaledPnpIstaIter A b K 1 x₀) atTop (𝓝 xStar) ∧
        Tendsto (scaledPnpFistaX A b K 1 x₀) atTop (𝓝 xStar) := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 2
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hKherm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hKpsd : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hKherm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, K, Matrix.of_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hKnn : ∀ i j : Fin 2, 0 ≤ K i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK : IsKernelMatrix K :=
    isKernelMatrix_iff.mpr ⟨hKpsd, hKnn, fun i ↦ by fin_cases i <;> simp [K]⟩
  have hKirr : K.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hKnn]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [K]
  have hAinp : IsInpaintingMatrix A := by
    rw [isInpaintingMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ⟨0, 0, ?_⟩⟩
    · fin_cases i; fin_cases j <;> simp [A]
    · fin_cases i; simp [A]
    · simp [A]
  have hAnorm : ‖A * kernelNormDiagInvSqrt K‖ ≤ 1 := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun u ↦ ?_
    rw [one_mul]
    have hrow0 : kernelRowSum K 0 = 4 := by
      simp [kernelRowSum_def, K, Fin.sum_univ_two]; norm_num
    have hsq : ‖(A * kernelNormDiagInvSqrt K).toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      have h0 : ((A * kernelNormDiagInvSqrt K).toEuclideanLin u) 0 = (1 / 2 : ℝ) * u 0 := by
        change ((A * kernelNormDiagInvSqrt K) *ᵥ u.ofLp) 0 = (1 / 2 : ℝ) * u 0
        have hsqrt : Real.sqrt (kernelRowSum K 0) = 2 := by
          rw [hrow0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← Matrix.mulVec_mulVec]
        simp [A, Matrix.mulVec, dotProduct, kernelNormDiagInvSqrt_apply, hsqrt]
      rw [h0, Real.norm_eq_abs, sq_abs]
      have h0sq : ((1 / 2 : ℝ) * u 0) ^ 2 ≤ ‖u 0‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (u 0)]
      linarith [sq_nonneg ‖u 1‖]
    nlinarith [norm_nonneg ((A * kernelNormDiagInvSqrt K).toEuclideanLin u), norm_nonneg u]
  have hstep : ((1 : ℝ≥0) : ℝ) * ‖A * kernelNormDiagInvSqrt K‖ ^ 2 ≤ 1 := by
    rw [NNReal.coe_one, one_mul]
    nlinarith [norm_nonneg (A * kernelNormDiagInvSqrt K)]
  obtain ⟨⟨xStar, hmin, huniq⟩, his⟩ :=
    scaledPnpIsta_tendsto_inpainting hAinp b hK hKirr zero_lt_one hstep
  obtain ⟨_, hfista⟩ :=
    scaledPnpFista_tendsto_inpainting hAinp b hK hKirr zero_lt_one hstep
  rw [show ((1 : ℝ≥0) : ℝ)⁻¹ = 1 by norm_num] at hmin huniq his hfista
  refine ⟨xStar, ⟨hmin, fun x₀ ↦ ⟨his hmin x₀, hfista hmin x₀⟩⟩, fun y ⟨hy_min, _⟩ ↦
    huniq y hy_min⟩

end Witnesses

end Papers.arxiv_2411_01027
