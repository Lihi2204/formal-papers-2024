module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Measurability
public import Papers.arxiv_2410_09663.ProblemSetup

import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Matrix-Normal Conditional Kernels and Block Stacking

This helper module provides matrix-normal conditional Markov kernels (`matrixNormalCondKernel`),
regular conditional distribution (`condDistrib`) characterizations
(`condDistrib_matrixNormalMeasure`), and independent block-row stacking
(`fromRows_matrixNormalMeasure`) inside `namespace Papers.arxiv_2410_09663` for use by
`ProblemTransformation.lean` and `EnsembleKalmanMPC.lean`.
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix

scoped instance instStandardBorelSpaceMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [StandardBorelSpace α] : StandardBorelSpace (Matrix m n α) :=
  inferInstanceAs <| StandardBorelSpace (m → n → α)

/-- Conditional matrix-normal Markov kernel
`X₂ ↦ MN(matrixNormalCondMean M U X₂, U.gaussianCondCov, V)`. -/
noncomputable def matrixNormalCondKernel {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (V : Matrix κ κ ℝ) :
    Kernel (Matrix ι₂ κ ℝ) (Matrix ι₁ κ ℝ) where
  toFun X₂ := matrixNormalMeasure (matrixNormalCondMean M U X₂) U.gaussianCondCov V
  measurable' := by
    have h1 : Measurable fun X₂ : Matrix ι₂ κ ℝ ↦
        ((matrixNormalCondMean M U X₂ : ι₁ → κ → ℝ),
          ((U.gaussianCondCov : ι₁ → ι₁ → ℝ), (V : κ → κ → ℝ))) := by
      refine Measurable.prodMk ?_ measurable_const
      refine Measurable.of_eval_matrix (fun X₂ ↦ matrixNormalCondMean M U X₂) fun i j ↦ ?_
      simp only [matrixNormalCondMean_def, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply]
      fun_prop
    exact measurable_matrixNormalMeasure.comp h1

instance isMarkovKernel_matrixNormalCondKernel {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) :
    IsMarkovKernel (matrixNormalCondKernel M U V) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (matrixNormalMeasure _ _ _); infer_instance⟩

@[simp]
theorem matrixNormalCondKernel_apply {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (V : Matrix κ κ ℝ) (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalCondKernel M U V X₂ =
      matrixNormalMeasure (matrixNormalCondMean M U X₂) U.gaussianCondCov V := by rfl

private lemma matrixVecMeasurableEquiv_symm_kronecker_one {ι ι' κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι' ι ℝ) (z : EuclideanSpace ℝ (κ × ι)) :
    (matrixVecMeasurableEquiv 2).symm (((1 : Matrix κ κ ℝ) ⊗ₖ A).toEuclideanLin z) =
      A * (matrixVecMeasurableEquiv 2).symm z := by
  ext i j
  rw [matrixVecMeasurableEquiv_symm_apply, Matrix.of_apply]
  have hlin : (((1 : Matrix κ κ ℝ) ⊗ₖ A).toEuclideanLin z).ofLp =
      ((1 : Matrix κ κ ℝ) ⊗ₖ A) *ᵥ z.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) ((1 : Matrix κ κ ℝ) ⊗ₖ A) z
  rw [hlin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
    matrixVecMeasurableEquiv_symm_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma indepFun_mul_matrixNormalMeasure {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [Finite ι₁] [Finite ι₂] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef)
    (A : Matrix ι₁ ι ℝ) (B : Matrix ι₂ ι ℝ) (hAB : A * U * Bᵀ = 0) :
    IndepFun (fun X : Matrix ι κ ℝ ↦ A * X) (fun X : Matrix ι κ ℝ ↦ B * X)
      (matrixNormalMeasure M U V) := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let K₁ : Matrix (κ × ι₁) (κ × ι) ℝ := (1 : Matrix κ κ ℝ) ⊗ₖ A
  let K₂ : Matrix (κ × ι₂) (κ × ι) ℝ := (1 : Matrix κ κ ℝ) ⊗ₖ B
  have hcross : K₁ * (V ⊗ₖ U) * K₂ᵀ = 0 := by
    have hprod : K₁ * (V ⊗ₖ U) * K₂ᵀ = ((1 : Matrix κ κ ℝ) * V * (1 : Matrix κ κ ℝ)ᵀ) ⊗ₖ
        (A * U * Bᵀ) := by
      simp only [K₁, K₂, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    rw [hprod, hAB]; ext ⟨_, _⟩ ⟨_, _⟩; simp
  have hindVec :=
    (indepFun_matrix_multivariateGaussian_iff (WithLp.toLp 2 M.vec) (hV.kronecker hU) K₁ K₂).mpr
      hcross
  have hindMat := hindVec.comp (matrixVecMeasurableEquiv 2).symm.measurable
    (matrixVecMeasurableEquiv 2).symm.measurable
  have hcompA : (matrixVecMeasurableEquiv 2).symm ∘ (fun z ↦ K₁.toEuclideanLin z) =
      fun z ↦ A * (matrixVecMeasurableEquiv 2).symm z :=
    funext (matrixVecMeasurableEquiv_symm_kronecker_one A)
  have hcompB : (matrixVecMeasurableEquiv 2).symm ∘ (fun z ↦ K₂.toEuclideanLin z) =
      fun z ↦ B * (matrixVecMeasurableEquiv 2).symm z :=
    funext (matrixVecMeasurableEquiv_symm_kronecker_one B)
  rw [hcompA, hcompB] at hindMat
  have hmeasA : Measurable (fun X : Matrix ι κ ℝ ↦ A * X) :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  have hmeasB : Measurable (fun X : Matrix ι κ ℝ ↦ B * X) :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hmeasA.aemeasurable hmeasB.aemeasurable,
    matrixNormalMeasure_of_posSemidef M hU hV,
    Measure.map_map (hmeasA.prodMk hmeasB) (matrixVecMeasurableEquiv 2).symm.measurable,
    Measure.map_map hmeasA (matrixVecMeasurableEquiv 2).symm.measurable,
    Measure.map_map hmeasB (matrixVecMeasurableEquiv 2).symm.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (hmeasA.comp (matrixVecMeasurableEquiv 2).symm.measurable).aemeasurable
    (hmeasB.comp (matrixVecMeasurableEquiv 2).symm.measurable).aemeasurable).mp hindMat

/-- Regular conditional distribution of the upper block of a matrix-normal random matrix given
the lower block. -/
theorem condDistrib_matrixNormalMeasure {Ω ι₁ ι₂ κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (X : Ω → Matrix (ι₁ ⊕ ι₂) κ ℝ) (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hX : HasLaw X (matrixNormalMeasure M U V) P)
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    condDistrib (fun ω ↦ (X ω).submatrix Sum.inl id)
        (fun ω ↦ (X ω).submatrix Sum.inr id) P =ᵐ[
      P.map (fun ω ↦ (X ω).submatrix Sum.inr id)] matrixNormalCondKernel M U V := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let A : Matrix ι₁ ι₂ ℝ :=
    U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  let Rmat : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 (-A)
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  have hblocks : Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
      (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) = U := by
    ext (i | i) (j | j) <;> rfl
  have hAU₂₂ : A * U.submatrix Sum.inr Sum.inr = U.submatrix Sum.inl Sum.inr := by
    simpa only [A, Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
      hU.toBlocks₁₂_mul_covariancePseudoInverse_mul
  have hP₂mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₂ * Z = Z.submatrix Sum.inr id := by
    ext i j; simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hRmul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
      Rmat * Z = Z.submatrix Sum.inl id - A * Z.submatrix Sum.inr id := by
    ext i j; simp [Rmat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
  have hP₂cov : P₂ * U * P₂ᵀ = U.submatrix Sum.inr Sum.inr := by
    calc P₂ * U * P₂ᵀ
        = Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1 *
            Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
              (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
            (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1)ᵀ := by rw [hblocks]
      _ = U.submatrix Sum.inr Sum.inr := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows]
  have hRcov : Rmat * U * Rmatᵀ = U.gaussianCondCov := by
    calc Rmat * U * Rmatᵀ
        = Matrix.fromCols 1 (-A) *
            Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
              (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
            (Matrix.fromCols 1 (-A))ᵀ := by rw [hblocks]
      _ = (U.submatrix Sum.inl Sum.inl - A * U.submatrix Sum.inr Sum.inl) * 1 +
            (U.submatrix Sum.inl Sum.inr - A * U.submatrix Sum.inr Sum.inr) * (-A)ᵀ := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
      _ = U.gaussianCondCov := by
          rw [hAU₂₂, sub_self]; simp [Matrix.gaussianCondCov_def, A, Matrix.mul_assoc]
  have hcross : P₂ * U * Rmatᵀ = 0 := by
    have hRU : Rmat * U * P₂ᵀ = 0 := by
      calc Rmat * U * P₂ᵀ
          = Matrix.fromCols 1 (-A) *
              Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
                (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
              (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1)ᵀ := by rw [hblocks]
        _ = (U.submatrix Sum.inl Sum.inl - A * U.submatrix Sum.inr Sum.inl) *
              (0 : Matrix ι₁ ι₂ ℝ) +
            (U.submatrix Sum.inl Sum.inr - A * U.submatrix Sum.inr Sum.inr) *
              (1 : Matrix ι₂ ι₂ ℝ) := by
            simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
              Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
        _ = 0 := by rw [hAU₂₂, sub_self]; simp
    have hT : (Rmat * U * P₂ᵀ)ᵀ = 0 := by rw [hRU, Matrix.transpose_zero]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hU.isHermitian.isSymm.eq] at hT
    simpa only [Matrix.mul_assoc] using hT
  have hmeasSub1 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasSub2 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasR : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  have hlaw2 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V)
      (matrixNormalMeasure M U V) := by
    refine ⟨hmeasSub2.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) =
        fun Z ↦ P₂ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₂mul]
    rw [hfun, map_mul_mul_add_matrixNormalMeasure M hU hV P₂ 1 0, hP₂mul, hP₂cov]; simp
  have hlawR : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z)
      (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V)
      (matrixNormalMeasure M U V) := by
    refine ⟨hmeasR.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z) =
        fun Z ↦ Rmat * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp
    rw [hfun, map_mul_mul_add_matrixNormalMeasure M hU hV Rmat 1 0, hRcov]; simp
  have hind : IndepFun (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z) (matrixNormalMeasure M U V) := by
    have h := indepFun_mul_matrixNormalMeasure M hU hV P₂ Rmat hcross
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₂ * Z) =
        fun Z ↦ Z.submatrix Sum.inr id := funext hP₂mul
    rwa [hfun] at h
  have hkern_eq (X₂ : Matrix ι₂ κ ℝ) :
      matrixNormalCondKernel M U V X₂ =
        (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V).map (fun R ↦ R + A * X₂) := by
    rw [matrixNormalCondKernel_apply]; symm
    have hfun : (fun R : Matrix ι₁ κ ℝ ↦ R + A * X₂) =
        fun R ↦ (1 : Matrix ι₁ ι₁ ℝ) * R * (1 : Matrix κ κ ℝ) + A * X₂ := by funext R; simp
    rw [hfun, map_mul_mul_add_matrixNormalMeasure (Rmat * M) hU.gaussianCondCov hV 1 1 (A * X₂)]
    congr 1
    · rw [Matrix.one_mul, Matrix.mul_one, hRmul, matrixNormalCondMean_def]
      simp only [A, Matrix.mul_sub]; abel
    · simp
    · simp
  have hmeasAdd (X₂ : Matrix ι₂ κ ℝ) : Measurable fun R : Matrix ι₁ κ ℝ ↦ R + A * X₂ :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.add_apply]; fun_prop
  have hmeasPairAdd :
      Measurable fun z : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦ (z.1, z.2 + A * z.1) :=
    measurable_fst.prodMk <| Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.mul_apply]; fun_prop
  have hcompProd :
      matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
          matrixNormalCondKernel M U V =
        ((matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V).prod
            (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V)).map
          (fun z : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦ (z.1, z.2 + A * z.1)) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hmeasPairAdd hs,
      Measure.prod_apply (hs.preimage hmeasPairAdd)]
    congr with X₂
    rw [hkern_eq X₂, Measure.map_apply (hmeasAdd X₂) (measurable_prodMk_left hs)]
    rfl
  have hjoint :
      (matrixNormalMeasure M U V).map
          (fun Z ↦ (Z.submatrix Sum.inr id, Z.submatrix Sum.inl id)) =
        matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
          matrixNormalCondKernel M U V := by
    have hprod := hind.hasLaw_prod hlaw2 hlawR
    rw [hcompProd, ← hprod.map_eq, Measure.map_map hmeasPairAdd (hmeasSub2.prodMk hmeasR)]
    congr 1; funext Z; simp only [Function.comp_apply, hRmul, sub_add_cancel]
  have hX₂ := hlaw2.comp hX
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (hmeasSub2.comp_aemeasurable hX.aemeasurable)
    (hmeasSub1.comp_aemeasurable hX.aemeasurable)
    (κ := matrixNormalCondKernel M U V) ?_
  rw [hX₂.map_eq, ← hjoint, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable (hmeasSub2.prodMk hmeasSub1).aemeasurable hX.aemeasurable]
  rfl

/-- Independent matrix-normal random matrices with shared column covariance `V` stack vertically
into a matrix-normal random matrix with block-diagonal row covariance. -/
theorem fromRows_matrixNormalMeasure {Ω ι₁ ι₂ κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    {X₁ : Ω → Matrix ι₁ κ ℝ} {X₂ : Ω → Matrix ι₂ κ ℝ}
    {M₁ : Matrix ι₁ κ ℝ} {M₂ : Matrix ι₂ κ ℝ}
    {U₁ : Matrix ι₁ ι₁ ℝ} {U₂ : Matrix ι₂ ι₂ ℝ} {V : Matrix κ κ ℝ}
    (hind : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (matrixNormalMeasure M₁ U₁ V) P)
    (hX₂ : HasLaw X₂ (matrixNormalMeasure M₂ U₂ V) P)
    (hU₁ : U₁.PosSemidef) (hU₂ : U₂.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (fun ω ↦ Matrix.fromRows (X₁ ω) (X₂ ω))
      (matrixNormalMeasure (Matrix.fromRows M₁ M₂) (Matrix.fromBlocks U₁ 0 0 U₂) V) P := by
  let _ : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  let Ublk : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks U₁ 0 0 U₂
  have hUblk : Ublk.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.fromBlocks hU₁.isHermitian (by simp) hU₂.isHermitian, fun x ↦ ?_⟩
    let x₁ : ι₁ → ℝ := fun i ↦ x (Sum.inl i)
    let x₂ : ι₂ → ℝ := fun i ↦ x (Sum.inr i)
    have hq : star x ⬝ᵥ (Ublk *ᵥ x) = star x₁ ⬝ᵥ (U₁ *ᵥ x₁) + star x₂ ⬝ᵥ (U₂ *ᵥ x₂) := by
      simp only [Ublk, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_add]
      rw [Finset.sum_add_distrib]; simp [x₁, x₂, add_comm]
    rw [hq]
    exact add_nonneg (hU₁.dotProduct_mulVec_nonneg x₁) (hU₂.dotProduct_mulVec_nonneg x₂)
  let P₁ : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 0
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  have hP₁mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₁ * Z = Z.submatrix Sum.inl id := by
    ext i j; simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP₂mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₂ * Z = Z.submatrix Sum.inr id := by
    ext i j; simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcross : P₁ * Ublk * P₂ᵀ = 0 := by
    simp [P₁, P₂, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hmeasSub1 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasSub2 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasFromRows :
      Measurable fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2 :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      rcases i with i₁ | i₂
      · simp only [Matrix.fromRows_apply_inl]; fun_prop
      · simp only [Matrix.fromRows_apply_inr]; fun_prop
  let μ := matrixNormalMeasure (Matrix.fromRows M₁ M₂) Ublk V
  have hlaw1 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id)
      (matrixNormalMeasure M₁ U₁ V) μ := by
    refine ⟨hmeasSub1.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id) =
        fun Z ↦ P₁ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₁mul]
    have hcov : P₁ * Ublk * P₁ᵀ = U₁ := by
      simp [P₁, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
    have hm : (Matrix.fromRows M₁ M₂).submatrix Sum.inl id = M₁ := by ext i j; rfl
    rw [hfun, map_mul_mul_add_matrixNormalMeasure _ hUblk hV P₁ 1 0, hP₁mul, hm, hcov]; simp
  have hlaw2 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (matrixNormalMeasure M₂ U₂ V) μ := by
    refine ⟨hmeasSub2.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) =
        fun Z ↦ P₂ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₂mul]
    have hcov : P₂ * Ublk * P₂ᵀ = U₂ := by
      simp [P₂, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
    have hm : (Matrix.fromRows M₁ M₂).submatrix Sum.inr id = M₂ := by ext i j; rfl
    rw [hfun, map_mul_mul_add_matrixNormalMeasure _ hUblk hV P₂ 1 0, hP₂mul, hm, hcov]; simp
  have hindμ : IndepFun (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id)
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) μ := by
    have h := indepFun_mul_matrixNormalMeasure (Matrix.fromRows M₁ M₂) hUblk hV P₁ P₂ hcross
    have h1 : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₁ * Z) = fun Z ↦ Z.submatrix Sum.inl id :=
      funext hP₁mul
    have h2 : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₂ * Z) = fun Z ↦ Z.submatrix Sum.inr id :=
      funext hP₂mul
    rwa [h1, h2] at h
  have hprodμ := hindμ.hasLaw_prod hlaw1 hlaw2
  have hprodP := hind.hasLaw_prod hX₁ hX₂
  refine ⟨hmeasFromRows.comp_aemeasurable (hX₁.aemeasurable.prodMk hX₂.aemeasurable), ?_⟩
  change P.map ((fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2) ∘
      fun ω ↦ (X₁ ω, X₂ ω)) = μ
  rw [← AEMeasurable.map_map_of_aemeasurable hmeasFromRows.aemeasurable hprodP.aemeasurable,
    hprodP.map_eq, ← hprodμ.map_eq,
    Measure.map_map hmeasFromRows (hmeasSub1.prodMk hmeasSub2)]
  have hid : ((fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2) ∘
      fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ (Z.submatrix Sum.inl id, Z.submatrix Sum.inr id)) = id := by
    funext Z; ext (i | i) j <;> rfl
  rw [hid, Measure.map_id]

section VolumeAndProductDensity

/-- Pushing forward a `withDensity` measure along a measure-preserving measurable equivalence
reindexes the density by the inverse equivalence. -/
theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun b ↦ f (e.symm b)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← he.map_eq]
  have hmap := setLIntegral_map (μ := μ) (f := fun b ↦ f (e.symm b)) hs
    (hf.comp e.symm.measurable) e.measurable
  simp only [MeasurableEquiv.symm_apply_apply] at hmap
  exact hmap.symm

/-- Measurable equivalence stacking two real matrices row-wise via `Matrix.fromRows`. -/
def fromRowsMeasurableEquiv (ι₁ ι₂ κ : Type*) :
    Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ≃ᵐ Matrix (ι₁ ⊕ ι₂) κ ℝ :=
  (((Matrix.ofMeasurableEquiv ι₁ κ ℝ).symm.prodCongr
      (Matrix.ofMeasurableEquiv ι₂ κ ℝ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ κ → ℝ)).symm).trans
    (Matrix.ofMeasurableEquiv (ι₁ ⊕ ι₂) κ ℝ)

@[simp]
theorem fromRowsMeasurableEquiv_apply {ι₁ ι₂ κ : Type*}
    (p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ) :
    fromRowsMeasurableEquiv ι₁ ι₂ κ p = Matrix.fromRows p.1 p.2 := by
  ext (i | i) j <;> rfl

@[simp]
theorem fromRowsMeasurableEquiv_symm_apply {ι₁ ι₂ κ : Type*}
    (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
    (fromRowsMeasurableEquiv ι₁ ι₂ κ).symm Z =
      (Z.submatrix Sum.inl id, Z.submatrix Sum.inr id) := by
  ext <;> rfl

/-- Row-stacking `Matrix.fromRows` preserves product Lebesgue volume. -/
theorem volumePreserving_fromRowsMeasurableEquiv (ι₁ ι₂ κ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] :
    MeasurePreserving (fromRowsMeasurableEquiv ι₁ ι₂ κ) volume volume := by
  refine (Matrix.volume_preserving_ofMeasurableEquiv (ι₁ ⊕ ι₂) κ ℝ).comp ?_
  refine (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι₁ ⊕ ι₂ ↦ κ → ℝ)).comp ?_
  exact (Matrix.volume_preserving_ofMeasurableEquiv ι₁ κ ℝ).symm.prod
    (Matrix.volume_preserving_ofMeasurableEquiv ι₂ κ ℝ).symm

private lemma lintegral_pi_prod_fin {α : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
      (g : Fin k → α → ℝ≥0∞) (_ : ∀ i, Measurable (g i)),
      ∫⁻ x, (∏ i, g i (x i)) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, g i y ∂(μ i)
  | 0, μ, _, g, _ => by
    rw [Measure.pi_of_empty]
    simp
  | k + 1, μ, hμ, g, hg => by
    let e : (Fin (k + 1) → α) ≃ᵐ α × (Fin k → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0
    have he : MeasurePreserving e.symm
        ((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have hmeas_tail : Measurable (fun w : Fin k → α ↦ ∏ j, g j.succ (w j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hg j.succ).comp (measurable_pi_apply j)
    have hmeas_all : Measurable (fun x : Fin (k + 1) → α ↦ ∏ i, g i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    have hmeas_pair : Measurable (fun p : α × (Fin k → α) ↦ g 0 p.1 * ∏ j, g j.succ (p.2 j)) :=
      ((hg 0).comp measurable_fst).mul (hmeas_tail.comp measurable_snd)
    have hcongr : (fun p : α × (Fin k → α) ↦ ∏ i : Fin (k + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ j, g j.succ (p.2 j) := by
      ext p
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [← he.map_eq, lintegral_map hmeas_all e.symm.measurable, hcongr,
      lintegral_prod _ hmeas_pair.aemeasurable]
    have hinner : ∀ y : α,
        ∫⁻ w : Fin k → α, g 0 (y, w).1 * ∏ j, g j.succ ((y, w).2 j)
          ∂(Measure.pi fun j : Fin k ↦ μ j.succ) =
          g 0 y * ∏ j : Fin k, ∫⁻ z, g j.succ z ∂(μ j.succ) := fun y ↦ by
      dsimp only
      rw [lintegral_const_mul _ hmeas_tail,
        lintegral_pi_prod_fin (fun j : Fin k ↦ μ j.succ) (fun j : Fin k ↦ g j.succ)
          (fun j : Fin k ↦ hg j.succ)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]

/-- A finite product over `Fin k` of `withDensity` measures equals the product measure weighted
by the pointwise product of the densities. -/
theorem pi_withDensity_fin {α : Type*} [MeasurableSpace α]
    {k : ℕ} (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : Fin k → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin k → α ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i, (s i).indicator (f i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind,
    lintegral_pi_prod_fin μ (fun i ↦ (s i).indicator (f i))
      (fun i ↦ (hf i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

/-- Product of `withDensity` measures on `Fin k` relative to Lebesgue `volume` equals `volume`
weighted by the product density. -/
theorem pi_volume_withDensity_fin {α : Type*} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] {k : ℕ}
    (f : Fin k → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((volume : Measure α).withDensity (f i))] :
    Measure.pi (fun i ↦ (volume : Measure α).withDensity (f i)) =
      (volume : Measure (Fin k → α)).withDensity (fun x ↦ ∏ i, f i (x i)) :=
  pi_withDensity_fin (fun _ ↦ volume) f hf

/-- Product Lebesgue measure on `Fin H → Matrix (Fin l) (Fin m) ℝ` assigns nonzero measure to
`Set.univ` for all dimensions `H, l, m : ℕ`. -/
theorem volume_univ_pi_matrix_ne_zero (H l m : ℕ) :
    (volume : Measure (Fin H → Matrix (Fin l) (Fin m) ℝ)) Set.univ ≠ 0 := by
  have hmat : (volume : Measure (Matrix (Fin l) (Fin m) ℝ)) Set.univ ≠ 0 := by
    rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin l) (Fin m) ℝ).map_eq,
      Measure.map_apply (Matrix.ofMeasurableEquiv (Fin l) (Fin m) ℝ).measurable MeasurableSet.univ,
      Set.preimage_univ, volume_pi, Measure.pi_univ]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
    rw [volume_pi, Measure.pi_univ]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
    simp
  rw [volume_pi, Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hmat

/-- For fixed covariance matrices `U` and `V`, `(M, X) ↦ matrixNormalPDFReal M U V X` is
jointly measurable in the mean and evaluated matrix. -/
@[fun_prop]
theorem measurable_matrixNormalPDFReal_uncurry {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    Measurable fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ matrixNormalPDFReal p.1 U V p.2 := by
  classical
  by_cases hUV : U.PosDef ∧ V.PosDef
  · have hfun : (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ matrixNormalPDFReal p.1 U V p.2) =
        fun p ↦ (2 * π) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
          U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) *
            exp (-(V⁻¹ * (p.2 - p.1)ᵀ * U⁻¹ * (p.2 - p.1)).trace / 2) := by
      ext p; exact matrixNormalPDFReal_of_posDef p.1 p.2 hUV.1 hUV.2
    rw [hfun]
    have htr : Measurable fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦
        (V⁻¹ * (p.2 - p.1)ᵀ * U⁻¹ * (p.2 - p.1)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sub_apply]
      fun_prop
    exact (measurable_const.mul ((htr.neg.div_const 2).exp))
  · have hfun : (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ matrixNormalPDFReal p.1 U V p.2) =
        fun _ ↦ 0 := by
      ext p; exact matrixNormalPDFReal_of_not_posDef p.1 p.2 hUV
    rw [hfun]
    exact measurable_const

end VolumeAndProductDensity

end Papers.arxiv_2410_09663
