module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13974.TemporalGrid

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Multidimensional $\tau$-Diagonalization, Preconditioner Invertibility, and GMRES Residual Bound

This module proves the multidimensional discrete sine diagonalization of $\mathbf{B}_\tau$,
positive definiteness and mesh-independent spectral lower bounds for the spatial operators,
invertibility and equivalence of the single-sided and auxiliary two-sided preconditioned
all-at-once systems, the GMRES Krylov residual minimization lemma, the single-sided versus
two-sided GMRES residual bound, and genuine-carrier counterexamples for the diffusion-omitted
unscaled expressions in Xuelei Lin, Jiamei Dong, and Sean Hon, *A single-sided all-at-once
preconditioning for linear system from a non-local evolutionary equation with weakly singular
kernels*, `arXiv:2404.13974v1`, under standard Lean axioms.

## Main declarations

- **Sine diagonalization**: `tauLambdaMatrix_eq_diagonal`,
  `tauSpatialMatrixEta_eq_sineTransform_conj`, `tauSpatialMatrix_eq_sineTransform_conj`,
  `multiSineTransform_mul_tauSpatialMatrix_mul`, `tauSpatialMatrix_unit_eq_unscaled_conj`.
- **Spatial positivity and $\check{c}$**: `tauDirEigenvalue_ge`, `tauDirEigenvalue_pos`,
  `tauMinBound_pos`, `posDef_tauLambdaMatrix`, `tauMinBound_smul_one_le_tauSpatialMatrix`,
  `posDef_tauSpatialMatrixEta`, `posDef_tauSpatialMatrix`, `posDef_spatialMatrix`,
  `tauMinBound_le_minEigenvalue_tauSpatialMatrix`,
  `tauMinBound_le_isHermitian_minEigenvalue_tauSpatialMatrix`,
  `bddBelow_minEigenvalue_tauSpatialMatrix`, `tauMinBound_le_sInf_minEigenvalue_tauSpatialMatrix`,
  `unscaledTauMinBound_pos`, `unscaledTauMinBound_le_minEigenvalue_tauSpatialMatrix`,
  `unscaledTauMinBound_le_sInf_minEigenvalue_tauSpatialMatrix`.
- **Factorization, invertibility, and equivalence**:
  `leftPreconditionerEta_mul_rightPreconditionerEta`,
  `leftPreconditioner_mul_rightPreconditioner`, `isUnit_allAtOnceMatrix`,
  `posDef_rightPreconditionerEta`, `isUnit_rightPreconditionerEta`, `isUnit_rightPreconditioner`,
  `isUnit_leftPreconditionerEta`, `isUnit_leftPreconditioner`, `isUnit_tauPreconditionerEta`,
  `isUnit_tauPreconditioner`, `isUnit_singleSidedMatrix`, `isUnit_twoSidedMatrixEta`,
  `isUnit_twoSidedMatrix`, `singleSided_mulVec_eq_iff_twoSided_mulVec_eq`,
  `twoSided_mulVec_eq_iff_singleSided_inv_mulVec_eq`.
- **GMRES Krylov optimality, residual bound, and unscaled counterexamples**:
  `gmres_krylov_residual_minimization`, `twoSidedMatrix_pow_eq`,
  `inv_rightPreconditioner_mem_krylovSubspace`, `norm_singleSidedResidual_le_div_sqrt_tauMinBound`,
  `norm_singleSidedResidual_unit_le_div_sqrt_unscaledTauMinBound`, `unitImpulseWeight`,
  `propertyOneInf_unitImpulseWeight`, `isSpatialSchemeWeights_unitImpulseWeight`,
  `unscaled_diagonalization_false`, `unscaled_minEigenvalue_bound_false`,
  `unscaled_residual_bound_false`, `exists_counterexample_unscaled_tau_formulas`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`), lines 268–412.
- In `main.tex` lines 275–277, 310–315, and 365–371, the printed formulas omit $c_i > 0$ entering
  $\mathbf{B}_\tau$ via $\eta_i = c_i / h_i^{\beta_i}$; Section 5 proves concrete counterexamples
  (`exists_counterexample_unscaled_tau_formulas`; see `Papers/arxiv_2404_13974/README.md`,
  `## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_13974

/-! ### 1. Multidimensional Sine Diagonalization of $\mathbf{B}_\tau$ -/

section SineDiagonalization

/-- Entrywise diagonal form of `tauLambdaMatrix` on `GridIndex m`. -/
theorem tauLambdaMatrix_eq_diagonal {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : tauLambdaMatrix c a_lo a_hi β w m = Matrix.diagonal fun x ↦
      ∑ i : Fin d, tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) (x i) := by
  rw [tauLambdaMatrix_def]; simp_rw [kroneckerInsert_diagonal]; ext x y; rw [Matrix.sum_apply]
  by_cases hxy : x = y <;> simp [hxy]

/-- Multidimensional DST-I diagonalization $\mathbf{B}_{\tau, \eta} = \eta \mathbf{S}
\mathbf{\Lambda} \mathbf{S}$. -/
theorem tauSpatialMatrixEta_eq_sineTransform_conj {d : ℕ} (η : ℝ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) : tauSpatialMatrixEta η c a_lo a_hi β w m =
      η • (multiSineTransform m * tauLambdaMatrix c a_lo a_hi β w m * multiSineTransform m) := by
  rw [tauSpatialMatrixEta_def, tauLambdaMatrix_def, Matrix.mul_sum, Matrix.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiSineTransform_def, multiKronecker_mul_kroneckerInsert_mul i _ _ _
    (fun j _ ↦ Matrix.sineTransform_mul_self (m j))]
  have hdir : tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) =
      spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) • Matrix.tauEigenvalues (m i) (w i) :=
    funext fun j ↦ tauDirEigenvalue_apply _ _ _ _ _ _ j
  rw [hdir, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, kroneckerInsert_smul,
    ← Matrix.tauMatrix_eq_sineTransform_mul_diagonal]

/-- Multidimensional DST-I diagonalization $\mathbf{B}_\tau = \frac{\sqrt{3}}{2} \mathbf{S}
\mathbf{\Lambda} \mathbf{S}$. -/
theorem tauSpatialMatrix_eq_sineTransform_conj {d : ℕ} (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) : tauSpatialMatrix c a_lo a_hi β w m = (Real.sqrt 3 / 2) •
      (multiSineTransform m * tauLambdaMatrix c a_lo a_hi β w m * multiSineTransform m) := by
  rw [tauSpatialMatrix_def, tauSpatialMatrixEta_eq_sineTransform_conj]

/-- Conjugating `tauSpatialMatrix` by `multiSineTransform m` yields $\frac{\sqrt{3}}{2}\Lambda$. -/
theorem multiSineTransform_mul_tauSpatialMatrix_mul {d : ℕ} (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    multiSineTransform m * tauSpatialMatrix c a_lo a_hi β w m * multiSineTransform m =
      (Real.sqrt 3 / 2) • tauLambdaMatrix c a_lo a_hi β w m := by
  rw [tauSpatialMatrix_eq_sineTransform_conj, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [← Matrix.mul_assoc, multiSineTransform_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, multiSineTransform_mul_self, Matrix.mul_one]

/-- Unit-diffusion ($c_i = 1$) specialization matching `unscaledTauLambdaMatrix`. -/
theorem tauSpatialMatrix_unit_eq_unscaled_conj {d : ℕ} (a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) : tauSpatialMatrix (fun _ ↦ 1) a_lo a_hi β w m =
      (Real.sqrt 3 / 2) • (multiSineTransform m *
        unscaledTauLambdaMatrix a_lo a_hi β w m * multiSineTransform m) := by
  rw [unscaledTauLambdaMatrix_def, tauSpatialMatrix_eq_sineTransform_conj]

end SineDiagonalization

/-! ### 2. Spatial Positivity and Mesh-Independent Lower Bound $\check{c}$ -/

section SpatialPositivity

/-- Uniform directional lower bound on $\lambda_{i, j}$ in terms of `propertyOneInf`. -/
theorem tauDirEigenvalue_ge {c a_lo a_hi : ℝ} (β : ℝ) (w : ℕ → ℝ) {m : ℕ} (hc : 0 < c)
    (ha : a_lo < a_hi) (hw : IsSpatialSchemeWeights β w) (j : Fin m) :
    (c / (a_hi - a_lo) ^ β) * propertyOneInf β w ≤ tauDirEigenvalue c a_lo a_hi β w m j := by
  let mp : ℕ+ := ⟨m, j.pos⟩
  have hsub : 0 < a_hi - a_lo := sub_pos.mpr ha
  have hscale_eq : spatialScale c a_lo a_hi β m =
      (c / (a_hi - a_lo) ^ β) * ((mp : ℝ) + 1) ^ β := by
    rw [spatialScale_def, spatialStep_def, Real.div_rpow hsub.le (by positivity),
      div_div_eq_mul_div, mul_div_right_comm]; rfl
  have htau_ge : w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k ≤ Matrix.tauEigenvalues m w j :=
    Matrix.tauEigenvalues_ge_of_nonpos (fun k hk ↦ hw.w_nonpos k (Finset.mem_Ico.mp hk).1) j
  calc (c / (a_hi - a_lo) ^ β) * propertyOneInf β w
      ≤ (c / (a_hi - a_lo) ^ β) * propertyOneTerm β w mp :=
        mul_le_mul_of_nonneg_left (hw.propertyOneInf_le mp)
          (div_pos hc (Real.rpow_pos_of_pos hsub β)).le
    _ = spatialScale c a_lo a_hi β m * (w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k) := by
        rw [propertyOneTerm_def, hscale_eq, mul_assoc]; rfl
    _ ≤ spatialScale c a_lo a_hi β m * Matrix.tauEigenvalues m w j :=
        mul_le_mul_of_nonneg_left htau_ge (spatialScale_pos hc ha m).le
    _ = tauDirEigenvalue c a_lo a_hi β w m j := (tauDirEigenvalue_apply _ _ _ _ _ _ _).symm

/-- Strict positivity of every directional $\tau$-eigenvalue $\lambda_{i, j} > 0$. -/
theorem tauDirEigenvalue_pos {c a_lo a_hi : ℝ} (β : ℝ) (w : ℕ → ℝ) {m : ℕ} (hc : 0 < c)
    (ha : a_lo < a_hi) (hw : IsSpatialSchemeWeights β w) (j : Fin m) :
    0 < tauDirEigenvalue c a_lo a_hi β w m j :=
  (mul_pos (div_pos hc (Real.rpow_pos_of_pos (sub_pos.mpr ha) β)) hw.inf_pos).trans_le
    (tauDirEigenvalue_ge β w hc ha hw j)

private lemma isSymm_tauSpatialMatrixEta {d : ℕ} (η : ℝ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) : (tauSpatialMatrixEta η c a_lo a_hi β w m).IsSymm := by
  rw [tauSpatialMatrixEta_def]; refine Matrix.IsSymm.smul ?_ η
  rw [Matrix.IsSymm, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, (kroneckerInsert_isSymm i (Matrix.isSymm_tauMatrix (m i) (w i))).eq]

private lemma dotProduct_sineTransform_conj_diagonal {d : ℕ} (m : Fin d → ℕ)
    (δ v : GridIndex m → ℝ) :
    v ⬝ᵥ (multiSineTransform m * Matrix.diagonal δ * multiSineTransform m) *ᵥ v =
      ∑ x : GridIndex m, δ x * ((multiSineTransform m *ᵥ v) x) ^ 2 := by
  set y := multiSineTransform m *ᵥ v
  calc v ⬝ᵥ (multiSineTransform m * Matrix.diagonal δ * multiSineTransform m) *ᵥ v
      = (v ᵥ* multiSineTransform m) ⬝ᵥ (Matrix.diagonal δ *ᵥ y) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
    _ = y ⬝ᵥ (Matrix.diagonal δ *ᵥ y) := by
        rw [← Matrix.mulVec_transpose, (isSymm_multiSineTransform m).eq]
    _ = ∑ x : GridIndex m, δ x * (y x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_multiSineTransform_self {d : ℕ} (m : Fin d → ℕ) (v : GridIndex m → ℝ) :
    (multiSineTransform m *ᵥ v) ⬝ᵥ (multiSineTransform m *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_multiSineTransform m).eq,
    Matrix.mulVec_mulVec, multiSineTransform_mul_self, Matrix.one_mulVec]

private lemma tauMinBound_mul_dotProduct_le_tauSpatialMatrix {d : ℕ} {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (v : GridIndex m → ℝ) :
    tauMinBound c a_lo a_hi β w * (v ⬝ᵥ v) ≤ v ⬝ᵥ tauSpatialMatrix c a_lo a_hi β w m *ᵥ v := by
  have hdiag : ∀ x : GridIndex m, tauMinBound c a_lo a_hi β w ≤ (Real.sqrt 3 / 2) * ∑ i : Fin d,
      tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) (x i) := fun x ↦ by
    rw [tauMinBound_def]; exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ tauDirEigenvalue_ge (β i) (w i) (hc i) (ha i) (hw i) (x i))
      (by positivity)
  rw [tauSpatialMatrix_eq_sineTransform_conj, tauLambdaMatrix_eq_diagonal, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_sineTransform_conj_diagonal, Finset.mul_sum,
    ← dotProduct_multiSineTransform_self m v]
  simp only [dotProduct, ← sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiag x) (sq_nonneg _)

/-- Uniform Loewner lower bound $\check{c} \mathbf{I}_J \preceq \mathbf{B}_\tau$. -/
theorem tauMinBound_smul_one_le_tauSpatialMatrix {d : ℕ} {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    tauMinBound c a_lo a_hi β w • (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ≤
      tauSpatialMatrix c a_lo a_hi β w m := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr <| by
    rw [tauSpatialMatrix_def]
    exact (isSymm_tauSpatialMatrixEta _ _ _ _ _ _ _).sub (Matrix.isSymm_one.smul _)) fun v ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact tauMinBound_mul_dotProduct_le_tauSpatialMatrix β w m hc ha hw v

section NeZeroDim
variable {d : ℕ} [NeZero d]

/-- Strict positivity of the mesh-independent spectral lower bound constant $\check{c} > 0$. -/
theorem tauMinBound_pos {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) : 0 < tauMinBound c a_lo a_hi β w := by
  rw [tauMinBound_def]; exact mul_pos (by positivity) <| Finset.sum_pos (fun i _ ↦ mul_pos
    (div_pos (hc i) (Real.rpow_pos_of_pos (sub_pos.mpr (ha i)) (β i))) (hw i).inf_pos)
    Finset.univ_nonempty

private lemma sum_tauDirEigenvalue_mul_sq_pos {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) {y : GridIndex m → ℝ} (hy : y ≠ 0) :
    0 < ∑ x : GridIndex m, (∑ i : Fin d,
      tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) (x i)) * (y x) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
      (tauDirEigenvalue_pos (β i) (w i) (hc i) (ha i) (hw i) (x i)).le) (sq_nonneg _))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (Finset.sum_pos (fun i _ ↦
      tauDirEigenvalue_pos (β i) (w i) (hc i) (ha i) (hw i) (x₀ i)) Finset.univ_nonempty)
      (sq_pos_of_ne_zero hx₀)⟩

/-- Positive definiteness $\mathbf{\Lambda} \succ \mathbf{O}$ of `tauLambdaMatrix`. -/
theorem posDef_tauLambdaMatrix {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (tauLambdaMatrix c a_lo a_hi β w m).PosDef := by
  rw [tauLambdaMatrix_eq_diagonal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun v hv ↦ ?_
  rw [star_trivial]; simp only [dotProduct, Matrix.mulVec_diagonal]
  convert sum_tauDirEigenvalue_mul_sq_pos β w m hc ha hw hv using 2 with x; ring

/-- Positive definiteness $\mathbf{B}_{\tau, \eta} \succ \mathbf{O}$ for $\eta > 0$. -/
theorem posDef_tauSpatialMatrixEta {η : ℝ} (hη : 0 < η) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (tauSpatialMatrixEta η c a_lo a_hi β w m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_tauSpatialMatrixEta η c a_lo a_hi β w m))
    fun v hv ↦ ?_
  rw [tauSpatialMatrixEta_eq_sineTransform_conj, tauLambdaMatrix_eq_diagonal, star_trivial,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sineTransform_conj_diagonal]
  refine mul_pos hη (sum_tauDirEigenvalue_mul_sq_pos β w m hc ha hw fun hy ↦ hv ?_)
  rw [← Matrix.one_mulVec v, ← multiSineTransform_mul_self m, ← Matrix.mulVec_mulVec, hy,
    Matrix.mulVec_zero]

/-- Positive definiteness $\mathbf{B}_\tau \succ \mathbf{O}$ of `tauSpatialMatrix`. -/
theorem posDef_tauSpatialMatrix {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (tauSpatialMatrix c a_lo a_hi β w m).PosDef := by
  rw [tauSpatialMatrix_def]; exact posDef_tauSpatialMatrixEta (by positivity) β w m hc ha hw

/-- Positive definiteness $\mathbf{B} \succ \mathbf{O}$ of `spatialMatrix`. -/
theorem posDef_spatialMatrix {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (spatialMatrix c a_lo a_hi β w m).PosDef := by
  rw [spatialMatrix_def]; exact Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦
    (kroneckerInsert_posDef i (posDef_spatialToeplitz (hw i) (m i))).smul
      (spatialScale_pos (hc i) (ha i) (m i))

/-- Mesh-independent spectral lower bound $\check{c} \le \lambda_{\min}(\mathbf{B}_\tau)$. -/
theorem tauMinBound_le_minEigenvalue_tauSpatialMatrix {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    tauMinBound c a_lo a_hi β w ≤
      (posDef_tauSpatialMatrix β w m hc ha hw).isHermitian.isSymm.minEigenvalue := by
  have : Nonempty (GridIndex m) := ⟨fun i ↦ ⟨0, hm i⟩⟩
  exact Matrix.IsSymm.le_minEigenvalue_of_forall_dotProduct_le _
    (tauMinBound_mul_dotProduct_le_tauSpatialMatrix β w m hc ha hw)

/-- Hermitian minimal-eigenvalue form of `tauMinBound_le_minEigenvalue_tauSpatialMatrix`. -/
theorem tauMinBound_le_isHermitian_minEigenvalue_tauSpatialMatrix {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) {m : Fin d → ℕ} [Nonempty (GridIndex m)]
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    tauMinBound c a_lo a_hi β w ≤
      (posDef_tauSpatialMatrix β w m hc ha hw).isHermitian.minEigenvalue := by
  obtain ⟨x₀⟩ := ‹Nonempty (GridIndex m)›
  have heq : (posDef_tauSpatialMatrix β w m hc ha hw).isHermitian.isSymm.minEigenvalue =
      (posDef_tauSpatialMatrix β w m hc ha hw).isHermitian.minEigenvalue := by
    rw [Matrix.IsSymm.minEigenvalue_def, Matrix.IsHermitian.minEigenvalue_eq_sInf_range]; congr 2
  exact heq ▸ tauMinBound_le_minEigenvalue_tauSpatialMatrix β w (fun i ↦ (x₀ i).pos) hc ha hw

/-- Boundedness below of $\lambda_{\min}(\mathbf{B}_\tau)$ across all positive spatial meshes. -/
theorem bddBelow_minEigenvalue_tauSpatialMatrix {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) : BddBelow {μ : ℝ | ∃ m : Fin d → ℕ+,
      μ = (posDef_tauSpatialMatrix β w (fun i ↦ (m i : ℕ)) hc ha hw
        ).isHermitian.isSymm.minEigenvalue} :=
  ⟨tauMinBound c a_lo a_hi β w, fun _ ⟨m, hμ⟩ ↦
    hμ ▸ tauMinBound_le_minEigenvalue_tauSpatialMatrix β w (fun i ↦ (m i).pos) hc ha hw⟩

/-- Infimum bound $\inf_{J > 0} \lambda_{\min}(\mathbf{B}_\tau) \ge \check{c}$ across $m_i > 0$. -/
theorem tauMinBound_le_sInf_minEigenvalue_tauSpatialMatrix {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) : tauMinBound c a_lo a_hi β w ≤ sInf
      {μ : ℝ | ∃ m : Fin d → ℕ+, μ = (posDef_tauSpatialMatrix β w (fun i ↦ (m i : ℕ)) hc ha hw
        ).isHermitian.isSymm.minEigenvalue} :=
  le_csInf ⟨_, ⟨fun _ ↦ 1, rfl⟩⟩ fun _ ⟨m, hμ⟩ ↦
    hμ ▸ tauMinBound_le_minEigenvalue_tauSpatialMatrix β w (fun i ↦ (m i).pos) hc ha hw

/-- Positivity of `unscaledTauMinBound` ($c_i = 1$). -/
theorem unscaledTauMinBound_pos {a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    0 < unscaledTauMinBound a_lo a_hi β w := by
  rw [unscaledTauMinBound_def]; exact tauMinBound_pos β w (fun _ ↦ zero_lt_one) ha hw

/-- Unit-diffusion ($c_i = 1$) specialization of spectral lower bound. -/
theorem unscaledTauMinBound_le_minEigenvalue_tauSpatialMatrix {a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) {m : Fin d → ℕ} (hm : ∀ i, 0 < m i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    unscaledTauMinBound a_lo a_hi β w ≤ (posDef_tauSpatialMatrix β w m
      (fun _ ↦ zero_lt_one) ha hw).isHermitian.isSymm.minEigenvalue := by
  rw [unscaledTauMinBound_def]
  exact tauMinBound_le_minEigenvalue_tauSpatialMatrix β w hm (fun _ ↦ zero_lt_one) ha hw

/-- Unit-diffusion ($c_i = 1$) specialization of infimum lower bound. -/
theorem unscaledTauMinBound_le_sInf_minEigenvalue_tauSpatialMatrix {a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) : unscaledTauMinBound a_lo a_hi β w ≤ sInf
      {μ : ℝ | ∃ m : Fin d → ℕ+, μ = (posDef_tauSpatialMatrix β w (fun i ↦ (m i : ℕ))
        (fun _ ↦ zero_lt_one) ha hw).isHermitian.isSymm.minEigenvalue} := by
  rw [unscaledTauMinBound_def]
  exact tauMinBound_le_sInf_minEigenvalue_tauSpatialMatrix β w (fun _ ↦ zero_lt_one) ha hw

end NeZeroDim
end SpatialPositivity

/-! ### 3. Preconditioner Factorization, System Invertibility, and Solution Equivalence -/

section PreconditionerAndEquivalence

private lemma posDef_cfcSqrt {d : ℕ} {m : Fin d → ℕ} {A : Matrix (GridIndex m) (GridIndex m) ℝ}
    (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private lemma isUnit_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) : IsUnit A⁻¹ :=
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma isUnit_kronecker_one_add_kronecker {d N : ℕ} {m : Fin d → ℕ}
    {X Y : Matrix (GridIndex m) (GridIndex m) ℝ} {T : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hT : (T + Tᵀ).PosDef) :
    IsUnit (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + Y ⊗ₖ T) := by
  refine Matrix.posDef_add_transpose_isUnit ?_
  have hsym : (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + Y ⊗ₖ T) +
      (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + Y ⊗ₖ T)ᵀ =
      (2 : ℝ) • (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) + Y ⊗ₖ (T + Tᵀ) := by
    rw [Matrix.transpose_add, Matrix.transpose_kronecker, Matrix.transpose_kronecker,
      hX.isHermitian.isSymm.eq, hY.isHermitian.isSymm.eq, Matrix.transpose_one, two_smul,
      Matrix.kronecker_add]; abel
  rw [hsym]
  exact ((hX.kronecker Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 2)).add (hY.kronecker hT)

variable {d : ℕ} [NeZero d]

/-- Factorization $\mathbf{P}_{l, \eta} \mathbf{P}_{r, \eta} = \mathbf{P}_\eta$ for $\eta > 0$. -/
theorem leftPreconditionerEta_mul_rightPreconditionerEta {η : ℝ} (hη : 0 < η) (α T : ℝ) (N : ℕ)
    {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    leftPreconditionerEta η α T N c a_lo a_hi β w m *
      rightPreconditionerEta η N c a_lo a_hi β w m =
      tauPreconditionerEta η α T N c a_lo a_hi β w m := by
  have hB := posDef_tauSpatialMatrixEta hη β w m hc ha hw
  set S := CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m)
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp (posDef_cfcSqrt hB).isUnit
  rw [leftPreconditionerEta_def, rightPreconditionerEta_def, tauPreconditionerEta_def,
    Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg, Matrix.mul_one]

/-- Factorization $\mathbf{P}_l \mathbf{P}_r = \mathbf{P}$ at $\eta = \sqrt{3}/2$. -/
theorem leftPreconditioner_mul_rightPreconditioner (α T : ℝ) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    leftPreconditioner α T N c a_lo a_hi β w m * rightPreconditioner N c a_lo a_hi β w m =
      tauPreconditioner α T N c a_lo a_hi β w m := by
  rw [leftPreconditioner_def, rightPreconditioner_def, tauPreconditioner_def]
  exact leftPreconditionerEta_mul_rightPreconditionerEta (by positivity) α T N β w m hc ha hw

/-- Nonsingularity of the all-at-once discretization matrix $\mathbf{A}$. -/
theorem isUnit_allAtOnceMatrix {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (allAtOnceMatrix α T N c a_lo a_hi β w m) := by
  rw [allAtOnceMatrix_def]; exact isUnit_kronecker_one_add_kronecker
    (posDef_spatialMatrix β w m hc ha hw) Matrix.PosDef.one
    (temporalToeplitz_posDef_add_transpose hα hT hN).2

/-- Positive definiteness of `rightPreconditionerEta` for $\eta > 0$. -/
theorem posDef_rightPreconditionerEta {η : ℝ} (hη : 0 < η) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (rightPreconditionerEta η N c a_lo a_hi β w m).PosDef := by
  rw [rightPreconditionerEta_def]
  exact (posDef_cfcSqrt (posDef_tauSpatialMatrixEta hη β w m hc ha hw)).kronecker Matrix.PosDef.one

/-- Nonsingularity of $\mathbf{P}_{r, \eta}$ for $\eta > 0$. -/
theorem isUnit_rightPreconditionerEta {η : ℝ} (hη : 0 < η) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (rightPreconditionerEta η N c a_lo a_hi β w m) :=
  (posDef_rightPreconditionerEta hη N β w m hc ha hw).isUnit

/-- Nonsingularity of $\mathbf{P}_r$. -/
theorem isUnit_rightPreconditioner (N : ℕ) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (rightPreconditioner N c a_lo a_hi β w m) := by
  rw [rightPreconditioner_def]
  exact isUnit_rightPreconditionerEta (by positivity) N β w m hc ha hw

/-- Nonsingularity of $\mathbf{P}_{l, \eta}$ for $\eta > 0$. -/
theorem isUnit_leftPreconditionerEta {η α T : ℝ} {N : ℕ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (leftPreconditionerEta η α T N c a_lo a_hi β w m) := by
  rw [leftPreconditionerEta_def, add_comm]
  have hS := posDef_cfcSqrt (posDef_tauSpatialMatrixEta hη β w m hc ha hw)
  exact isUnit_kronecker_one_add_kronecker hS hS.inv
    (temporalToeplitz_posDef_add_transpose hα hT hN).2

/-- Nonsingularity of $\mathbf{P}_l$. -/
theorem isUnit_leftPreconditioner {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (leftPreconditioner α T N c a_lo a_hi β w m) := by
  rw [leftPreconditioner_def]
  exact isUnit_leftPreconditionerEta (by positivity) hα hT hN β w m hc ha hw

/-- Nonsingularity of $\mathbf{P}_\eta$ for $\eta > 0$. -/
theorem isUnit_tauPreconditionerEta {η α T : ℝ} {N : ℕ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (tauPreconditionerEta η α T N c a_lo a_hi β w m) := by
  rw [← leftPreconditionerEta_mul_rightPreconditionerEta hη α T N β w m hc ha hw]
  exact (isUnit_leftPreconditionerEta hη hα hT hN β w m hc ha hw).mul
    (isUnit_rightPreconditionerEta hη N β w m hc ha hw)

/-- Nonsingularity of $\mathbf{P}$. -/
theorem isUnit_tauPreconditioner {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (tauPreconditioner α T N c a_lo a_hi β w m) := by
  rw [tauPreconditioner_def]
  exact isUnit_tauPreconditionerEta (by positivity) hα hT hN β w m hc ha hw

/-- Nonsingularity of $\mathbf{P}^{-1} \mathbf{A}$. -/
theorem isUnit_singleSidedMatrix {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (singleSidedMatrix α T N c a_lo a_hi β w m) := by
  rw [singleSidedMatrix_def]
  exact (isUnit_inv_of_isUnit (isUnit_tauPreconditioner hα hT hN β w m hc ha hw)).mul
    (isUnit_allAtOnceMatrix hα hT hN β w m hc ha hw)

/-- Nonsingularity of $\mathbf{P}_{l, \eta}^{-1} \mathbf{A} \mathbf{P}_{r, \eta}^{-1}$ for
$\eta > 0$. -/
theorem isUnit_twoSidedMatrixEta {η α T : ℝ} {N : ℕ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (twoSidedMatrixEta η α T N c a_lo a_hi β w m) := by
  rw [twoSidedMatrixEta_def]
  exact ((isUnit_inv_of_isUnit (isUnit_leftPreconditionerEta hη hα hT hN β w m hc ha hw)).mul
    (isUnit_allAtOnceMatrix hα hT hN β w m hc ha hw)).mul
    (isUnit_inv_of_isUnit (isUnit_rightPreconditionerEta hη N β w m hc ha hw))

/-- Nonsingularity of $\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1}$. -/
theorem isUnit_twoSidedMatrix {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    IsUnit (twoSidedMatrix α T N c a_lo a_hi β w m) := by
  rw [twoSidedMatrix_def]; exact isUnit_twoSidedMatrixEta (by positivity) hα hT hN β w m hc ha hw

private lemma tauPreconditioner_inv_eq (α T : ℝ) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) :
    (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ =
      (rightPreconditioner N c a_lo a_hi β w m)⁻¹ *
        (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹ := by
  rw [← leftPreconditioner_mul_rightPreconditioner α T N β w m hc ha hw, Matrix.mul_inv_rev]

/-- Solution equivalence between the single-sided and auxiliary two-sided systems under
$\hat{\mathbf{u}} = \mathbf{P}_r \mathbf{u}$. -/
theorem singleSided_mulVec_eq_iff_twoSided_mulVec_eq (α T : ℝ) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (u f : GridIndex m × Fin N → ℝ) :
    singleSidedMatrix α T N c a_lo a_hi β w m *ᵥ u =
        (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ *ᵥ f ↔
      twoSidedMatrix α T N c a_lo a_hi β w m *ᵥ (rightPreconditioner N c a_lo a_hi β w m *ᵥ u) =
        (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹ *ᵥ f := by
  set Pr := rightPreconditioner N c a_lo a_hi β w m with hPr_def
  set Pl := leftPreconditioner α T N c a_lo a_hi β w m with hPl_def
  have hPr_det := (Matrix.isUnit_iff_isUnit_det Pr).mp
    (isUnit_rightPreconditioner N β w m hc ha hw)
  have htwosided : twoSidedMatrix α T N c a_lo a_hi β w m *ᵥ (Pr *ᵥ u) =
      (Pl⁻¹ * allAtOnceMatrix α T N c a_lo a_hi β w m) *ᵥ u := by
    rw [twoSidedMatrix_def, twoSidedMatrixEta_def, ← rightPreconditioner_def,
      ← leftPreconditioner_def, ← hPr_def, ← hPl_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Pr hPr_det, Matrix.mul_one]
  rw [htwosided, singleSidedMatrix_def, tauPreconditioner_inv_eq α T N β w m hc ha hw, ← hPr_def,
    ← hPl_def]
  exact ⟨fun h ↦ by simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Pr hPr_det, Matrix.one_mul] using congrArg (Pr *ᵥ ·) h,
    fun h ↦ by simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using congrArg (Pr⁻¹ *ᵥ ·) h⟩

/-- Solution equivalence in terms of $\hat{\mathbf{u}}$ with $\mathbf{u} = \mathbf{P}_r^{-1}
\hat{\mathbf{u}}$. -/
theorem twoSided_mulVec_eq_iff_singleSided_inv_mulVec_eq (α T : ℝ) (N : ℕ)
    {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (uHat f : GridIndex m × Fin N → ℝ) :
    twoSidedMatrix α T N c a_lo a_hi β w m *ᵥ uHat =
        (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹ *ᵥ f ↔
      singleSidedMatrix α T N c a_lo a_hi β w m *ᵥ
          ((rightPreconditioner N c a_lo a_hi β w m)⁻¹ *ᵥ uHat) =
        (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ *ᵥ f := by
  set Pr := rightPreconditioner N c a_lo a_hi β w m
  have hPr_det := (Matrix.isUnit_iff_isUnit_det Pr).mp
    (isUnit_rightPreconditioner N β w m hc ha hw)
  rw [singleSided_mulVec_eq_iff_twoSided_mulVec_eq α T N β w m hc ha hw (Pr⁻¹ *ᵥ uHat) f,
    Matrix.mulVec_mulVec uHat Pr Pr⁻¹, Matrix.mul_nonsing_inv Pr hPr_det, Matrix.one_mulVec]

end PreconditionerAndEquivalence

/-! ### 4. GMRES Krylov Optimality and Single-Sided vs. Two-Sided Residual Bound -/

section GMRESResidualBound

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inv_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ ι) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  simp [Matrix.toEuclideanLin]

private lemma inv_toEuclideanLin_right {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ ι) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  simp [Matrix.toEuclideanLin]

/-- Krylov subspace characterization of GMRES iterates for nonsingular $\mathbf{Z}\mathbf{y} =
\mathbf{b}$: affine Krylov membership, residual norm optimality, and minimizer uniqueness. -/
theorem gmres_krylov_residual_minimization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} (hZ : IsUnit Z) (b y₀ : EuclideanSpace ℝ ι) (j : ℕ) :
    let r₀ := b - Z.toEuclideanLin y₀
    let y_j := Z.gmresIterate b y₀ j
    y_j - y₀ ∈ Module.End.krylovSubspace Z.toEuclideanLin r₀ j ∧
      IsLeast {t : ℝ | ∃ v : EuclideanSpace ℝ ι,
        v - y₀ ∈ Module.End.krylovSubspace Z.toEuclideanLin r₀ j ∧ t = ‖b - Z.toEuclideanLin v‖}
        ‖b - Z.toEuclideanLin y_j‖ ∧
      ∀ v : EuclideanSpace ℝ ι, v - y₀ ∈ Module.End.krylovSubspace Z.toEuclideanLin r₀ j →
        ‖b - Z.toEuclideanLin v‖ ≤ ‖b - Z.toEuclideanLin y_j‖ → v = y_j := by
  intro r₀ y_j
  refine ⟨Z.gmresIterate_sub_mem_krylovSubspace hZ b y₀ j,
    Z.isLeast_norm_sub_gmresIterate hZ b y₀ j, fun v hv hle ↦ ?_⟩
  let W := (Module.End.krylovSubspace Z.toEuclideanLin r₀ j).map Z.toEuclideanLin
  have hres_yj : b - Z.toEuclideanLin y_j = r₀ - W.starProjection r₀ := by
    change b - Z.toEuclideanLin (Z.gmresIterate b y₀ j) = r₀ - W.starProjection r₀
    rw [Matrix.gmresIterate_def, map_add, inv_toEuclideanLin_right hZ]; dsimp only [r₀]; abel
  have horth : ⟪r₀ - W.starProjection r₀,
      W.starProjection r₀ - Z.toEuclideanLin (v - y₀)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero r₀ _ (Submodule.sub_mem W
      (Submodule.starProjection_apply_mem W r₀) (Submodule.mem_map_of_mem hv))
  have hpyth : ‖b - Z.toEuclideanLin v‖ ^ 2 =
      ‖b - Z.toEuclideanLin y_j‖ ^ 2 + ‖W.starProjection r₀ - Z.toEuclideanLin (v - y₀)‖ ^ 2 := by
    have hbv : b - Z.toEuclideanLin v =
        (r₀ - W.starProjection r₀) + (W.starProjection r₀ - Z.toEuclideanLin (v - y₀)) := by
      rw [map_sub Z.toEuclideanLin v y₀]; dsimp only [r₀]; abel
    rw [hres_yj, hbv, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hw0 : W.starProjection r₀ - Z.toEuclideanLin (v - y₀) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hZ_eq : Z.toEuclideanLin (v - y₀) = Z.toEuclideanLin (y_j - y₀) := by
    have hyj_sub : Z.toEuclideanLin (y_j - y₀) = W.starProjection r₀ := by
      change Z.toEuclideanLin (Z.gmresIterate b y₀ j - y₀) = W.starProjection r₀
      rw [Matrix.gmresIterate_def, add_sub_cancel_left, inv_toEuclideanLin_right hZ]
    rw [hyj_sub, ← sub_eq_zero.mp hw0]
  exact sub_left_inj.mp <| by
    rw [← inv_toEuclideanLin_left hZ (v - y₀), hZ_eq, inv_toEuclideanLin_left hZ]

private lemma toEuclideanLin_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (k : ℕ) (v : EuclideanSpace ℝ ι) : ((M.toEuclideanLin :
      Module.End ℝ (EuclideanSpace ℝ ι)) ^ k) v = (M ^ k).toEuclideanLin v := by
  induction k with
  | zero => simp [Matrix.toEuclideanLin]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, ← toEuclideanLin_mul_apply, pow_succ']

section PreconditionedKrylov
variable {d : ℕ} [NeZero d]

/-- Similarity power identity $(\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1})^k =
\mathbf{P}_r (\mathbf{P}^{-1} \mathbf{A})^k \mathbf{P}_r^{-1}$ for $k \ge 0$. -/
theorem twoSidedMatrix_pow_eq (α T : ℝ) (N : ℕ) {c a_lo a_hi : Fin d → ℝ} (β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i)) (k : ℕ) :
    (twoSidedMatrix α T N c a_lo a_hi β w m) ^ k = rightPreconditioner N c a_lo a_hi β w m *
      (singleSidedMatrix α T N c a_lo a_hi β w m) ^ k *
      (rightPreconditioner N c a_lo a_hi β w m)⁻¹ := by
  set Pr := rightPreconditioner N c a_lo a_hi β w m with hPr_def
  set M1 := singleSidedMatrix α T N c a_lo a_hi β w m with hM1_def
  have hPr_det := (Matrix.isUnit_iff_isUnit_det Pr).mp
    (isUnit_rightPreconditioner N β w m hc ha hw)
  have hbase : twoSidedMatrix α T N c a_lo a_hi β w m = Pr * M1 * Pr⁻¹ := by
    rw [hM1_def, twoSidedMatrix_def, twoSidedMatrixEta_def, ← rightPreconditioner_def,
      ← leftPreconditioner_def, ← hPr_def, singleSidedMatrix_def,
      tauPreconditioner_inv_eq α T N β w m hc ha hw, ← hPr_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pr Pr⁻¹, Matrix.mul_nonsing_inv Pr hPr_det, Matrix.one_mul]
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_nonsing_inv Pr hPr_det]
  | succ k ih =>
    rw [pow_succ, ih, hbase, pow_succ]
    calc (Pr * M1 ^ k * Pr⁻¹) * (Pr * M1 * Pr⁻¹)
        = Pr * M1 ^ k * (Pr⁻¹ * Pr) * M1 * Pr⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Pr * (M1 ^ k * M1) * Pr⁻¹ := by
          rw [Matrix.nonsing_inv_mul Pr hPr_det]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Mapping of the two-sided Krylov subspace under $\mathbf{P}_r^{-1}$ into the single-sided
Krylov subspace when $\mathbf{u}_0 = \mathbf{P}_r^{-1} \hat{\mathbf{u}}_0$. -/
theorem inv_rightPreconditioner_mem_krylovSubspace (α T : ℝ) (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (f uHat₀ wVec : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ)
    (hwVec : wVec ∈ Module.End.krylovSubspace
      (twoSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
      ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        (twoSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin uHat₀) j) :
    let Pr := rightPreconditioner N c a_lo a_hi β w m
    let u₀ := Pr⁻¹.toEuclideanLin uHat₀
    Pr⁻¹.toEuclideanLin wVec ∈ Module.End.krylovSubspace
      (singleSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
      ((tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        (singleSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin u₀) j := by
  intro Pr u₀
  set M1 := singleSidedMatrix α T N c a_lo a_hi β w m
  set M2 := twoSidedMatrix α T N c a_lo a_hi β w m with hM2_def
  set rHat₀ := (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
    M2.toEuclideanLin uHat₀
  set r₀ := (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f - M1.toEuclideanLin u₀
  have hPr_det := (Matrix.isUnit_iff_isUnit_det Pr).mp
    (isUnit_rightPreconditioner N β w m hc ha hw)
  have hr₀_eq : Pr⁻¹.toEuclideanLin rHat₀ = r₀ := by
    have h1 : Pr⁻¹.toEuclideanLin
        ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) =
        (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f := by
      rw [← toEuclideanLin_mul_apply, ← tauPreconditioner_inv_eq α T N β w m hc ha hw]
    have h2 : Pr⁻¹.toEuclideanLin (M2.toEuclideanLin uHat₀) = M1.toEuclideanLin u₀ := by
      have hm2 := twoSidedMatrix_pow_eq α T N β w m hc ha hw 1; rw [pow_one, pow_one] at hm2
      rw [hM2_def, ← toEuclideanLin_mul_apply, hm2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Pr hPr_det, Matrix.one_mul, toEuclideanLin_mul_apply]
    dsimp only [rHat₀, r₀]; rw [map_sub, h1, h2]
  have hmap : Module.End.krylovSubspace M2.toEuclideanLin rHat₀ j ≤
      (Module.End.krylovSubspace M1.toEuclideanLin r₀ j).comap Pr⁻¹.toEuclideanLin := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [hM2_def, toEuclideanLin_pow_apply, ← toEuclideanLin_mul_apply,
      twoSidedMatrix_pow_eq α T N β w m hc ha hw k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Pr hPr_det, Matrix.one_mul, toEuclideanLin_mul_apply, hr₀_eq,
      ← toEuclideanLin_pow_apply]
    exact Module.End.pow_apply_mem_krylovSubspace M1.toEuclideanLin r₀ hk
  exact hmap hwVec

private lemma norm_inv_rightPreconditioner_le (N : ℕ) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (v : EuclideanSpace ℝ (GridIndex m × Fin N)) :
    ‖(rightPreconditioner N c a_lo a_hi β w m)⁻¹.toEuclideanLin v‖ ≤
      (1 / Real.sqrt (tauMinBound c a_lo a_hi β w)) * ‖v‖ := by
  set Pr := rightPreconditioner N c a_lo a_hi β w m with hPr_def
  set Bτ := tauSpatialMatrix c a_lo a_hi β w m with hBτ_def
  set cMin := tauMinBound c a_lo a_hi β w
  have hcMin_pos : 0 < cMin := tauMinBound_pos β w hc ha hw
  have hBτ_pos : Bτ.PosDef := posDef_tauSpatialMatrix β w m hc ha hw
  have hPr_pos : Pr.PosDef := by
    rw [hPr_def, rightPreconditioner_def]
    exact posDef_rightPreconditionerEta (by positivity) N β w m hc ha hw
  have hPr_inv_sq : Pr⁻¹ * Pr⁻¹ = Bτ⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have hPr_eq : Pr = CFC.sqrt Bτ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hPr_def, rightPreconditioner_def, rightPreconditionerEta_def, ← tauSpatialMatrix_def,
        ← hBτ_def]
    have hBτ_sqrt : Bτ⁻¹ = (CFC.sqrt Bτ)⁻¹ * (CFC.sqrt Bτ)⁻¹ := by
      rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Bτ hBτ_pos.posSemidef.nonneg]
    rw [hPr_eq, Matrix.inv_kronecker, Matrix.inv_eq_right_inv (Matrix.mul_one 1),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hBτ_sqrt]
  have hsmul_inv : (cMin • (1 : Matrix (GridIndex m) (GridIndex m) ℝ))⁻¹ = cMin⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul, mul_inv_cancel₀ hcMin_pos.ne', one_smul, Matrix.mul_one])
  have hloew : Bτ⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      cMin⁻¹ • (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) := by
    have h1 : Bτ⁻¹ ≤ cMin⁻¹ • (1 : Matrix (GridIndex m) (GridIndex m) ℝ) := by
      rw [← hsmul_inv]
      exact (Matrix.PosDef.one.smul hcMin_pos).inv_le_inv
        (tauMinBound_smul_one_le_tauSpatialMatrix β w m hc ha hw)
    simpa only [Matrix.smul_kronecker, Matrix.one_kronecker_one] using
      Matrix.PosSemidef.kronecker_mono_left Matrix.PosSemidef.one h1
  have hnorm_sq : ‖Pr⁻¹.toEuclideanLin v‖ ^ 2 ≤ (1 / cMin) * ‖v‖ ^ 2 := by
    have h1 : ‖Pr⁻¹.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ (Bτ⁻¹ ⊗ₖ 1) *ᵥ v.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (Pr⁻¹ *ᵥ v.ofLp) ⬝ᵥ (Pr⁻¹ *ᵥ v.ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPr_pos.inv.isHermitian.isSymm.eq,
        Matrix.mulVec_mulVec, hPr_inv_sq, dotProduct_comm]
    have h2 : 0 ≤ v.ofLp ⬝ᵥ ((cMin⁻¹ • 1 - Bτ⁻¹ ⊗ₖ 1) *ᵥ v.ofLp) := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hloew).dotProduct_mulVec_nonneg v.ofLp
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hvv, sub_nonneg, show cMin⁻¹ = 1 / cMin from (one_div cMin).symm] at h2
    exact h1.trans_le h2
  rw [← Real.sqrt_sq (norm_nonneg _),
    show (1 / Real.sqrt cMin) * ‖v‖ = Real.sqrt ((1 / cMin) * ‖v‖ ^ 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt hnorm_sq

/-- **Single-sided vs. two-sided GMRES residual bound**: with initial guess
$\mathbf{u}_0 = \mathbf{P}_r^{-1} \hat{\mathbf{u}}_0$, the $j$-th GMRES residual $\mathbf{r}_j$
satisfies $\|\mathbf{r}_j\|_2 \le \frac{1}{\sqrt{\check{c}}} \|\hat{\mathbf{r}}_j\|_2$. -/
theorem norm_singleSidedResidual_le_div_sqrt_tauMinBound {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N) {c a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, a_lo i < a_hi i) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    let u₀ := (rightPreconditioner N c a_lo a_hi β w m)⁻¹.toEuclideanLin uHat₀
    ‖singleSidedResidual α T N c a_lo a_hi β w m f u₀ j‖ ≤
      (1 / Real.sqrt (tauMinBound c a_lo a_hi β w)) *
        ‖twoSidedResidual α T N c a_lo a_hi β w m f uHat₀ j‖ := by
  intro u₀
  set Pr := rightPreconditioner N c a_lo a_hi β w m
  set M1 := singleSidedMatrix α T N c a_lo a_hi β w m
  set M2 := twoSidedMatrix α T N c a_lo a_hi β w m with hM2_def
  set uHat_j := twoSidedIterate α T N c a_lo a_hi β w m f uHat₀ j with huHat_def
  have hPr_det := (Matrix.isUnit_iff_isUnit_det Pr).mp
    (isUnit_rightPreconditioner N β w m hc ha hw)
  have hmin := (gmres_krylov_residual_minimization
    (isUnit_singleSidedMatrix hα hT hN β w m hc ha hw)
    ((tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) u₀ j).2.1
  have hmem2 : uHat_j - uHat₀ ∈ Module.End.krylovSubspace M2.toEuclideanLin
      ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        M2.toEuclideanLin uHat₀) j := by
    rw [huHat_def, twoSidedIterate_def, hM2_def]
    exact (gmres_krylov_residual_minimization (isUnit_twoSidedMatrix hα hT hN β w m hc ha hw)
      _ uHat₀ j).1
  have hcand_le : ‖singleSidedResidual α T N c a_lo a_hi β w m f u₀ j‖ ≤
      ‖(tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        M1.toEuclideanLin (Pr⁻¹.toEuclideanLin uHat_j)‖ := by
    rw [singleSidedResidual_def, singleSidedIterate_def]
    refine hmin.2 ⟨Pr⁻¹.toEuclideanLin uHat_j, ?_, rfl⟩
    simpa only [map_sub] using
      inv_rightPreconditioner_mem_krylovSubspace α T N β w m hc ha hw f uHat₀ _ j hmem2
  have hres_eq : (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
      M1.toEuclideanLin (Pr⁻¹.toEuclideanLin uHat_j) =
      Pr⁻¹.toEuclideanLin (twoSidedResidual α T N c a_lo a_hi β w m f uHat₀ j) := by
    have h1 : (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f = Pr⁻¹.toEuclideanLin
        ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) := by
      rw [← toEuclideanLin_mul_apply, tauPreconditioner_inv_eq α T N β w m hc ha hw]
    have h2 : M1.toEuclideanLin (Pr⁻¹.toEuclideanLin uHat_j) =
        Pr⁻¹.toEuclideanLin (M2.toEuclideanLin uHat_j) := by
      have hm2 := twoSidedMatrix_pow_eq α T N β w m hc ha hw 1; rw [pow_one, pow_one] at hm2
      rw [hM2_def, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hm2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Pr hPr_det, Matrix.one_mul]
    rw [twoSidedResidual_def, ← huHat_def, h1, h2, ← map_sub]
  exact hcand_le.trans (hres_eq ▸ norm_inv_rightPreconditioner_le N β w m hc ha hw _)

/-- Unit-diffusion ($c_i = 1$) specialization of residual bound. -/
theorem norm_singleSidedResidual_unit_le_div_sqrt_unscaledTauMinBound {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N) {a_lo a_hi : Fin d → ℝ}
    (β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (ha : ∀ i, a_lo i < a_hi i)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    let u₀ := (rightPreconditioner N (fun _ ↦ 1) a_lo a_hi β w m)⁻¹.toEuclideanLin uHat₀
    ‖singleSidedResidual α T N (fun _ ↦ 1) a_lo a_hi β w m f u₀ j‖ ≤
      (1 / Real.sqrt (unscaledTauMinBound a_lo a_hi β w)) *
        ‖twoSidedResidual α T N (fun _ ↦ 1) a_lo a_hi β w m f uHat₀ j‖ := by
  rw [unscaledTauMinBound_def]
  exact norm_singleSidedResidual_le_div_sqrt_tauMinBound hα hT hN β w m
    (fun _ ↦ zero_lt_one) ha hw f uHat₀ j

end PreconditionedKrylov
end GMRESResidualBound

/-! ### 5. Counterexamples for the Diffusion-Omitted Unscaled Formulas -/

section UnscaledCounterexample

/-- Unit-impulse stencil $w_0 = 1$, $w_k = 0$ ($k \ge 1$) witnessing failure of the unscaled
formulas when $c_1 \ne 1$. -/
def unitImpulseWeight : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0

theorem unitImpulseWeight_def : unitImpulseWeight = fun k ↦ if k = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem unitImpulseWeight_zero : unitImpulseWeight 0 = 1 := by rfl

@[simp, grind =]
theorem unitImpulseWeight_succ (k : ℕ) : unitImpulseWeight (k + 1) = 0 := by rfl

/-- Exact evaluation `propertyOneInf β unitImpulseWeight = 2 ^ β` for $\beta \ge 0$. -/
theorem propertyOneInf_unitImpulseWeight {β : ℝ} (hβ : 0 ≤ β) :
    propertyOneInf β unitImpulseWeight = (2 : ℝ) ^ β := by
  have hterm : ∀ m : ℕ+, propertyOneTerm β unitImpulseWeight m = ((m : ℝ) + 1) ^ β := fun m ↦ by
    rw [propertyOneTerm_def, unitImpulseWeight_zero]
    have hsum : ∑ k ∈ Finset.Ico 1 (m : ℕ), unitImpulseWeight k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk).1
        rw [add_comm 1 n, unitImpulseWeight_succ]
    rw [hsum]; ring
  rw [propertyOneInf_def]
  have hge : ∀ x ∈ Set.range (propertyOneTerm β unitImpulseWeight), (2 : ℝ) ^ β ≤ x := by
    rintro _ ⟨m, rfl⟩; rw [hterm]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast Nat.succ_le_succ m.pos) hβ
  exact le_antisymm (csInf_le ⟨(2 : ℝ) ^ β, hge⟩ ⟨1, by rw [hterm]; norm_num⟩)
    (le_csInf ⟨_, ⟨1, rfl⟩⟩ hge)

/-- `unitImpulseWeight` satisfies `IsSpatialSchemeWeights β` for every $\beta \ge 0$. -/
theorem isSpatialSchemeWeights_unitImpulseWeight {β : ℝ} (hβ : 0 ≤ β) :
    IsSpatialSchemeWeights β unitImpulseWeight where
  w_zero_pos := by simp
  w_nonpos k hk := by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 1 n]; simp
  inf_pos := by rw [propertyOneInf_unitImpulseWeight hβ]; positivity
  mono_from_one k hk := by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 1 n]; simp

private noncomputable abbrev unscaledExC : Fin 1 → ℝ := fun _ ↦ 1 / 16
private abbrev unscaledExALo : Fin 1 → ℝ := fun _ ↦ 0
private abbrev unscaledExAHi : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable abbrev unscaledExBeta : Fin 1 → ℝ := fun _ ↦ 3 / 2
private abbrev unscaledExW : Fin 1 → ℕ → ℝ := fun _ ↦ unitImpulseWeight
private abbrev unscaledExM : Fin 1 → ℕ := fun _ ↦ 1
private abbrev xZero : GridIndex unscaledExM := fun _ ↦ 0

private lemma gridIndex_one_eq_xZero (x : GridIndex unscaledExM) : x = xZero :=
  funext fun i ↦ Subsingleton.elim (x i) 0

private lemma spatialScale_unscaledEx (cVal : ℝ) :
    spatialScale cVal 0 1 (3 / 2) 1 = cVal * (2 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [spatialScale_def, spatialStep_def]; push_cast
  rw [show (1 - 0 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
    div_inv_eq_mul]

private lemma tauSpatialMatrix_unscaledEx_eq_smul_one (cVal : ℝ) :
    tauSpatialMatrix (fun _ : Fin 1 ↦ cVal)
        unscaledExALo unscaledExAHi unscaledExBeta unscaledExW unscaledExM =
      ((Real.sqrt 3 / 2) * (cVal * (2 : ℝ) ^ (3 / 2 : ℝ))) •
        (1 : Matrix (GridIndex unscaledExM) (GridIndex unscaledExM) ℝ) := by
  ext x y; rw [gridIndex_one_eq_xZero x, gridIndex_one_eq_xZero y, tauSpatialMatrix_def,
    tauSpatialMatrixEta_def, Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  simp only [smul_eq_mul, mul_one, spatialScale_unscaledEx, kroneckerInsert_apply]; simp

private lemma unscaledTauMinBound_unscaledEx :
    unscaledTauMinBound unscaledExALo unscaledExAHi unscaledExBeta unscaledExW =
      (Real.sqrt 3 / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [unscaledTauMinBound_def, tauMinBound_def, Fin.sum_univ_one]
  simp [propertyOneInf_unitImpulseWeight (by norm_num : (0 : ℝ) ≤ 3 / 2)]

/-- Counterexample to the literal unscaled sine diagonalization when $c_1 = 1/16$. -/
theorem unscaled_diagonalization_false :
    tauSpatialMatrix (fun _ : Fin 1 ↦ 1 / 16) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
        (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1) ≠
      (Real.sqrt 3 / 2) • (multiSineTransform (fun _ : Fin 1 ↦ 1) *
        unscaledTauLambdaMatrix (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
          (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1) *
        multiSineTransform (fun _ : Fin 1 ↦ 1)) := by
  intro hEq; rw [← tauSpatialMatrix_unit_eq_unscaled_conj] at hEq
  have h1 := congrArg (fun M ↦ M xZero xZero) hEq
  rw [tauSpatialMatrix_unscaledEx_eq_smul_one (1 / 16),
    tauSpatialMatrix_unscaledEx_eq_smul_one 1] at h1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul] at h1
  have hpos : 0 < (Real.sqrt 3 / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  linarith

/-- Counterexample to the literal unscaled minimal-eigenvalue bound when $c_1 = 1/16$:
$\lambda_{\min}(\mathbf{B}_\tau) < \check{c}_{\mathrm{unscaled}}$. -/
theorem unscaled_minEigenvalue_bound_false :
    (posDef_tauSpatialMatrix (c := fun _ : Fin 1 ↦ 1 / 16) (a_lo := fun _ ↦ 0) (a_hi := fun _ ↦ 1)
        (fun _ ↦ 3 / 2) (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num)
        (fun _ ↦ isSpatialSchemeWeights_unitImpulseWeight (by norm_num))
        ).isHermitian.isSymm.minEigenvalue <
      unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
        (fun _ ↦ unitImpulseWeight) := by
  have hc : ∀ i : Fin 1, (0 : ℝ) < unscaledExC i := fun _ ↦ by norm_num
  have ha : ∀ i : Fin 1, unscaledExALo i < unscaledExAHi i := fun _ ↦ by norm_num
  have hw : ∀ i : Fin 1, IsSpatialSchemeWeights (unscaledExBeta i) (unscaledExW i) :=
    fun _ ↦ isSpatialSchemeWeights_unitImpulseWeight (by norm_num)
  let bτ : ℝ := (Real.sqrt 3 / 2) * ((1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ))
  have hv_le := (posDef_tauSpatialMatrix unscaledExBeta unscaledExW unscaledExM hc ha hw
    ).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (fun _ ↦ (1 : ℝ))
  have hvv : (fun _ : GridIndex unscaledExM ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
    simp [dotProduct]
  have hBv : (fun _ : GridIndex unscaledExM ↦ (1 : ℝ)) ⬝ᵥ
      (tauSpatialMatrix unscaledExC unscaledExALo unscaledExAHi unscaledExBeta unscaledExW
        unscaledExM *ᵥ fun _ ↦ (1 : ℝ)) = bτ := by
    rw [tauSpatialMatrix_unscaledEx_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hvv, mul_one]
  rw [hvv, mul_one, hBv] at hv_le
  have hunscaled : unscaledTauMinBound unscaledExALo unscaledExAHi unscaledExBeta unscaledExW =
      16 * bτ := by
    rw [unscaledTauMinBound_unscaledEx]; dsimp only [bτ]; ring
  have hbτ_pos : 0 < bτ := by dsimp only [bτ]; positivity
  linarith

private lemma mulVec_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q p : ι) : (M *ᵥ Pi.single q (1 : ℝ)) p = M p q := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hmem; exact (hmem (Finset.mem_univ q)).elim

/-- Counterexample to the literal unscaled GMRES residual bound when $c_1 = 1/16$ ($j = 1$). -/
theorem unscaled_residual_bound_false :
    ∃ f uHat₀ : EuclideanSpace ℝ (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 2),
      let u₀ := (rightPreconditioner 2 (fun _ : Fin 1 ↦ 1 / 16) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 3 / 2) (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1))⁻¹.toEuclideanLin uHat₀
      (1 / Real.sqrt (unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
          (fun _ ↦ unitImpulseWeight))) *
          ‖twoSidedResidual (1 / 2) 1 2 (fun _ ↦ 1 / 16) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
            (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1) f uHat₀ 1‖ <
        ‖singleSidedResidual (1 / 2) 1 2 (fun _ ↦ 1 / 16) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2)
          (fun _ ↦ unitImpulseWeight) (fun _ ↦ 1) f u₀ 1‖ := by
  have hc : ∀ i : Fin 1, (0 : ℝ) < unscaledExC i := fun _ ↦ by norm_num
  have ha : ∀ i : Fin 1, unscaledExALo i < unscaledExAHi i := fun _ ↦ by norm_num
  have hw : ∀ i : Fin 1, IsSpatialSchemeWeights (unscaledExBeta i) (unscaledExW i) :=
    fun _ ↦ isSpatialSchemeWeights_unitImpulseWeight (by norm_num)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hN : 0 < 2 := by norm_num
  let bτ : ℝ := (Real.sqrt 3 / 2) * ((1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ))
  have hbτ_pos : 0 < bτ := by dsimp only [bτ]; positivity
  set Bτ := tauSpatialMatrix unscaledExC unscaledExALo unscaledExAHi unscaledExBeta unscaledExW
    unscaledExM with hBτ_def
  set S := CFC.sqrt Bτ with hS_def
  let r : ℝ := S xZero xZero
  have hS_eq : S = r • (1 : Matrix (GridIndex unscaledExM) (GridIndex unscaledExM) ℝ) := by
    ext x y; rw [gridIndex_one_eq_xZero x, gridIndex_one_eq_xZero y]; simp [r]
  have hr_nonneg : 0 ≤ r := by
    have hq := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Bτ)).dotProduct_mulVec_nonneg
      (fun _ ↦ (1 : ℝ))
    have h1 : star (fun _ : GridIndex unscaledExM ↦ (1 : ℝ)) ⬝ᵥ (S *ᵥ fun _ ↦ (1 : ℝ)) = r := by
      rw [star_trivial, hS_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]; simp [dotProduct]
    rwa [← hS_def, h1] at hq
  have hr_sq : r ^ 2 = bτ := by
    have hentry := congrArg (fun M ↦ M xZero xZero) (CFC.sqrt_mul_sqrt_self Bτ
      (posDef_tauSpatialMatrix unscaledExBeta unscaledExW unscaledExM hc ha hw).posSemidef.nonneg)
    rw [← hS_def, hS_eq, smul_mul_smul, Matrix.mul_one, hBτ_def,
      tauSpatialMatrix_unscaledEx_eq_smul_one, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← sq] at hentry
    exact hentry
  have hr_eq : r = Real.sqrt bτ := by rw [← hr_sq, Real.sqrt_sq hr_nonneg]
  have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hbτ_pos
  set Pr := rightPreconditioner 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta unscaledExW
    unscaledExM with hPr_def
  set Pl := leftPreconditioner (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
    unscaledExW unscaledExM with hPl_def
  set P := tauPreconditioner (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
    unscaledExW unscaledExM with hP_def
  set Z := singleSidedMatrix (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
    unscaledExW unscaledExM with hZ_def
  set M2 := twoSidedMatrix (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
    unscaledExW unscaledExM with hM2_def
  set A := allAtOnceMatrix (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
    unscaledExW unscaledExM with hA_def
  have hPr_eq : Pr = r •
      (1 : Matrix (GridIndex unscaledExM × Fin 2) (GridIndex unscaledExM × Fin 2) ℝ) := by
    rw [hPr_def, rightPreconditioner_def, rightPreconditionerEta_def, ← tauSpatialMatrix_def,
      ← hBτ_def, ← hS_def, hS_eq, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hPr_inv : Pr⁻¹ = r⁻¹ •
      (1 : Matrix (GridIndex unscaledExM × Fin 2) (GridIndex unscaledExM × Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [hPr_eq, smul_mul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, Matrix.mul_one])
  have hPl_inv : Pl⁻¹ = r • P⁻¹ := by
    rw [hP_def, tauPreconditioner_inv_eq (1 / 2) 1 2 unscaledExBeta unscaledExW unscaledExM
      hc ha hw, ← hPr_def, ← hPl_def, hPr_inv, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hM2_eq : M2 = Z := by
    have hm := twoSidedMatrix_pow_eq (1 / 2) 1 2 unscaledExBeta unscaledExW unscaledExM hc ha hw 1
    rw [pow_one, pow_one, ← hM2_def, ← hZ_def, ← hPr_def, hPr_inv, hPr_eq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hr_pos.ne',
      one_smul] at hm; exact hm
  let e₀ : EuclideanSpace ℝ (GridIndex unscaledExM × Fin 2) :=
    WithLp.toLp 2 (Pi.single (xZero, (0 : Fin 2)) (1 : ℝ))
  let f : EuclideanSpace ℝ (GridIndex unscaledExM × Fin 2) := P.toEuclideanLin e₀
  refine ⟨f, 0, ?_⟩; simp only [map_zero]
  have hP_unit := isUnit_tauPreconditioner hα hT hN unscaledExBeta unscaledExW unscaledExM hc ha hw
  have hb1 : P⁻¹.toEuclideanLin f = e₀ := inv_toEuclideanLin_left hP_unit e₀
  have hb2 : Pl⁻¹.toEuclideanLin f = r • e₀ := by
    have hlin : (r • P⁻¹).toEuclideanLin f = r • (P⁻¹.toEuclideanLin f) := by
      ext p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hPl_inv, hlin, hb1]
  have hres_scale :
      twoSidedResidual (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
        unscaledExW unscaledExM f 0 1 = r • singleSidedResidual (1 / 2) 1 2 unscaledExC
          unscaledExALo unscaledExAHi unscaledExBeta unscaledExW unscaledExM f 0 1 := by
    rw [twoSidedResidual_def, twoSidedIterate_def, singleSidedResidual_def,
      singleSidedIterate_def, ← hPl_def, ← hM2_def, ← hP_def, ← hZ_def, hM2_eq, hb1, hb2]
    have hK_eq : Module.End.krylovSubspace Z.toEuclideanLin (r • e₀ - Z.toEuclideanLin 0) 1 =
        Module.End.krylovSubspace Z.toEuclideanLin (e₀ - Z.toEuclideanLin 0) 1 := by
      simp only [map_zero, sub_zero, Module.End.krylovSubspace_one]
      exact Submodule.span_singleton_smul_eq hr_pos.ne'.isUnit e₀
    have hgmres : Z.gmresIterate (r • e₀) 0 1 = r • Z.gmresIterate e₀ 0 1 := by
      rw [Matrix.gmresIterate_def, Matrix.gmresIterate_def, hK_eq]
      simp only [zero_add, map_zero, sub_zero, map_smul]
    rw [hgmres, map_smul, smul_sub]
  have hres_ne :
      singleSidedResidual (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
        unscaledExW unscaledExM f 0 1 ≠ 0 := by
    intro hzero
    rw [singleSidedResidual_def, singleSidedIterate_def, ← hP_def, ← hZ_def, hb1] at hzero
    have hmem := Z.gmresIterate_sub_mem_krylovSubspace
      (isUnit_singleSidedMatrix hα hT hN unscaledExBeta unscaledExW unscaledExM hc ha hw) e₀ 0 1
    simp only [sub_zero, map_zero, Module.End.krylovSubspace_one,
      Submodule.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem; rw [← hs, map_smul, sub_eq_zero] at hzero
    have hPZ : P.toEuclideanLin (Z.toEuclideanLin e₀) = A.toEuclideanLin e₀ := by
      rw [← toEuclideanLin_mul_apply, hZ_def, singleSidedMatrix_def, ← hP_def, ← hA_def,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp
          hP_unit), Matrix.one_mul]
    have hAP : P *ᵥ e₀.ofLp = s • (A *ᵥ e₀.ofLp) := by
      have h1 := congrArg (fun v ↦ (P.toEuclideanLin v).ofLp) hzero; rw [map_smul, hPZ] at h1
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using h1
    have hrow1 := congrArg (fun v ↦ v (xZero, (1 : Fin 2))) hAP
    have hP1 : (P *ᵥ e₀.ofLp) (xZero, (1 : Fin 2)) = l1Weight (1 / 2) 1 2 1 := by
      rw [hP_def, mulVec_single_apply, tauPreconditioner_def, tauPreconditionerEta_def]
      simp [Matrix.kroneckerMap_apply]
    have hA1 : (A *ᵥ e₀.ofLp) (xZero, (1 : Fin 2)) = l1Weight (1 / 2) 1 2 1 := by
      rw [hA_def, mulVec_single_apply, allAtOnceMatrix_def]; simp [Matrix.kroneckerMap_apply]
    have hl1_neg : l1Weight (1 / 2) 1 2 1 < 0 := l1Weight_neg_of_pos hα hT hN (le_refl 1)
    simp only [Pi.smul_apply, smul_eq_mul, hP1, hA1] at hrow1
    have hs1 : s = 1 := mul_right_cancel₀ hl1_neg.ne (hrow1.symm.trans (one_mul _).symm)
    have hrow0 := congrArg (fun v ↦ v (xZero, (0 : Fin 2))) hAP
    have hP0 : (P *ᵥ e₀.ofLp) (xZero, (0 : Fin 2)) = bτ + l1Weight (1 / 2) 1 2 0 := by
      rw [hP_def, mulVec_single_apply, tauPreconditioner_def, tauPreconditionerEta_def,
        ← tauSpatialMatrix_def, tauSpatialMatrix_unscaledEx_eq_smul_one]
      simp [Matrix.kroneckerMap_apply]; dsimp only [bτ]; ring
    have hA0 : (A *ᵥ e₀.ofLp) (xZero, (0 : Fin 2)) =
        (1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) + l1Weight (1 / 2) 1 2 0 := by
      rw [hA_def, mulVec_single_apply, allAtOnceMatrix_def, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, spatialMatrix_def, Matrix.sum_apply,
        Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, spatialScale_unscaledEx,
        kroneckerInsert_apply]; simp
    simp only [Pi.smul_apply, smul_eq_mul, hs1, one_mul, hP0, hA0] at hrow0
    have hb_eq : (Real.sqrt 3 / 2) * ((1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) =
        (1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) := by dsimp only [bτ] at hrow0; linarith
    have hpos_b : 0 < (1 / 16 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hsqrt3 : Real.sqrt 3 = 2 := by
      have := mul_right_cancel₀ hpos_b.ne' (hb_eq.trans (one_mul _).symm); linarith
    have hsq3 : Real.sqrt 3 ^ 2 = (2 : ℝ) ^ 2 := congrArg (· ^ 2) hsqrt3
    rw [Real.sq_sqrt (by norm_num)] at hsq3; norm_num at hsq3
  have hnorm_pos : 0 < ‖singleSidedResidual (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi
      unscaledExBeta unscaledExW unscaledExM f 0 1‖ := norm_pos_iff.mpr hres_ne
  have hunscaled : unscaledTauMinBound unscaledExALo unscaledExAHi unscaledExBeta unscaledExW =
      16 * bτ := by
    rw [unscaledTauMinBound_unscaledEx]; dsimp only [bτ]; ring
  have hcoef : (1 / Real.sqrt (unscaledTauMinBound unscaledExALo unscaledExAHi unscaledExBeta
      unscaledExW)) * r = 1 / 4 := by
    rw [hunscaled, hr_eq, Real.sqrt_mul (by norm_num),
      show Real.sqrt 16 = (4 : ℝ) by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [(Real.sqrt_pos.mpr hbτ_pos).ne']
  change (1 / Real.sqrt (unscaledTauMinBound unscaledExALo unscaledExAHi unscaledExBeta
      unscaledExW)) * ‖twoSidedResidual (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi
        unscaledExBeta unscaledExW unscaledExM f 0 1‖ <
    ‖singleSidedResidual (1 / 2) 1 2 unscaledExC unscaledExALo unscaledExAHi unscaledExBeta
      unscaledExW unscaledExM f 0 1‖
  rw [hres_scale, norm_smul, Real.norm_of_nonneg hr_pos.le, ← mul_assoc, hcoef]; linarith

/-- Combined genuine-carrier counterexample showing that under all standing assumptions of the
discretized model, all three diffusion-omitted unscaled formulas fail simultaneously. -/
theorem exists_counterexample_unscaled_tau_formulas :
    ∃ (d : ℕ) (_ : NeZero d) (α T : ℝ) (N : ℕ)
      (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
      (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
      (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i),
      α ∈ Set.Ioo 0 1 ∧ 0 < T ∧ 0 < N ∧ (∀ i, 0 < m i) ∧ (∀ i, β i ∈ Set.Ioo 1 2) ∧
      tauSpatialMatrix c a_lo a_hi β w m ≠ (Real.sqrt 3 / 2) •
        (multiSineTransform m * unscaledTauLambdaMatrix a_lo a_hi β w m * multiSineTransform m) ∧
      (posDef_tauSpatialMatrix β w m hc ha hw).isHermitian.isSymm.minEigenvalue <
        unscaledTauMinBound a_lo a_hi β w ∧
      ∃ f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N),
        let u₀ := (rightPreconditioner N c a_lo a_hi β w m)⁻¹.toEuclideanLin uHat₀
        (1 / Real.sqrt (unscaledTauMinBound a_lo a_hi β w)) *
            ‖twoSidedResidual α T N c a_lo a_hi β w m f uHat₀ 1‖ <
          ‖singleSidedResidual α T N c a_lo a_hi β w m f u₀ 1‖ :=
  ⟨1, inferInstance, 1 / 2, 1, 2, unscaledExC, unscaledExALo, unscaledExAHi, unscaledExBeta,
    unscaledExW, unscaledExM,
    fun _ ↦ isSpatialSchemeWeights_unitImpulseWeight (by norm_num),
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ⟨by norm_num, by norm_num⟩,
    zero_lt_one, by norm_num, fun _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    unscaled_diagonalization_false, unscaled_minEigenvalue_bound_false,
    unscaled_residual_bound_false⟩

end UnscaledCounterexample

end Papers.arxiv_2404_13974
