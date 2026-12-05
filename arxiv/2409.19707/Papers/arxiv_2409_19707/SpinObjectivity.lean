module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.Defs

import PaperLib.Analysis.Matrix.DissipativeExponential
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Ordered Principal Eigenvalues and the Xiao–Bruhns–Meyers Objectivity Characterization

Spectral diagonalization via nonincreasingly ordered principal eigenvalues on `Sym3` and the
complete Xiao–Bruhns–Meyers characterization (Section 2.1, `\eqref{eqxiao1}`) of continuous spin
laws `Υ(B, D, W)` whose induced corotational rates are objective across spatial strain measures in
`arXiv:2409.19707v1`, formalized under standard Lean axioms.

## Main declarations

- `diagSym3`, `principalEigenvalues`, `exists_orthogonal_conj_principalEigenvalues`: diagonal `Sym3`
  constructor, ordered eigenvalue map `μ₀ ≥ μ₁ ≥ μ₂`, and orthogonal spectral diagonalization.
- `leftCauchyGreenStep`, `spinFrameTransform`, `strainCorotationalStep`: kinematic rate step of
  `B = F Fᵀ`, rigid-frame spin transformation `Θ + Q W Qᵀ`, and point-value corotational strain
  rate.
- `IsObjectiveSpinLawOnStrains`, `IsTrajectoryObjectiveSpinLawOnStrains`,
  `isTrajectoryObjectiveSpinLawOnStrains_iff_isObjectiveSpinLawOnStrains`: instantaneous and
  trajectory-level objectivity of corotational strain rates and their equivalence.
- `IsIsotropicRelativeSpin`, `isObjectiveSpinLawOnStrains_iff_exists_isotropicRelativeSpin`:
  characterization `Υ(B, D, W) = W + Υ̃(B, D)` with isotropic relative spin `Υ̃(B, D)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace ContDiff

/-! ### Diagonalization, Ordered Principal Eigenvalues, and Calculus Bridges -/

/-- Diagonal matrix `diagonal μ` packaged in `Sym3`. -/
def diagSym3 (μ : Fin 3 → ℝ) : Sym3 :=
  ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal μ)⟩
theorem diagSym3_def : diagSym3 = fun μ : Fin 3 → ℝ ↦
    ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal μ)⟩ := by rfl
@[simp, grind =] theorem coe_diagSym3 (μ : Fin 3 → ℝ) :
    (diagSym3 μ : Mat3) = Matrix.diagonal μ := by rfl

/-- `diagSym3 μ` is positive definite if and only if all three diagonal entries are positive. -/
theorem diagSym3_mem_symPosDef3_iff (μ : Fin 3 → ℝ) :
    diagSym3 μ ∈ SymPosDef3 ↔ ∀ i, 0 < μ i := by
  have h1 := Matrix.posDef_orthogonal_mul_diagonal_mul_transpose_iff
    (1 : Matrix.orthogonalGroup (Fin 3) ℝ) μ
  simp only [Submonoid.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h1
  exact (mem_symPosDef3_iff (diagSym3 μ)).trans h1

/-- Orthogonal permutation matrix associated with `π : Equiv.Perm (Fin 3)`. -/
def permOrthogonal (π : Equiv.Perm (Fin 3)) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun r c ↦ (1 : Mat3) (π r) c, by
    rw [mem_orthogonalGroup_fin3_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Entrywise action of conjugation by `permOrthogonal π`. -/
theorem permOrthogonal_conj_apply (π : Equiv.Perm (Fin 3)) (M : Mat3) (r c : Fin 3) :
    ((permOrthogonal π : Mat3) * M * (permOrthogonal π : Mat3)ᵀ) r c = M (π r) (π c) := by
  simp only [permOrthogonal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (π c)]
  · simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single (π r)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Nonincreasingly ordered eigenvalues `μ₀ ≥ μ₁ ≥ μ₂` of `B : Sym3` indexed by `Fin 3`. -/
noncomputable def principalEigenvalues (B : Sym3) (i : Fin 3) : ℝ :=
  (sym3_coe_isHermitian B).eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i)
theorem principalEigenvalues_def (B : Sym3) : principalEigenvalues B = fun i : Fin 3 ↦
    (sym3_coe_isHermitian B).eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) := by rfl
@[simp, grind =] theorem principalEigenvalues_apply (B : Sym3) (i : Fin 3) :
    principalEigenvalues B i =
      (sym3_coe_isHermitian B).eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) := by rfl

/-- `principalEigenvalues B` is antitone (`μ₀ ≥ μ₁ ≥ μ₂`). -/
theorem antitone_principalEigenvalues (B : Sym3) : Antitone (principalEigenvalues B) :=
  fun _ _ hij ↦ (sym3_coe_isHermitian B).eigenvalues₀_antitone (by simpa using hij)

/-- Every ordered eigenvalue of `B ∈ SymPosDef3` is strictly positive. -/
theorem principalEigenvalues_pos_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) (i : Fin 3) :
    0 < principalEigenvalues B i := by
  classical
  rw [principalEigenvalues_apply, ← (sym3_coe_isHermitian B).eigenvalues_apply_equivOfCardEq _]
  exact ((mem_symPosDef3_iff B).mp hB).eigenvalues_pos _

/-- Orthogonal invariance of `principalEigenvalues`. -/
theorem principalEigenvalues_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    principalEigenvalues (conjSym3 (Q : Mat3) B) = principalEigenvalues B := funext fun _ ↦
  congrFun (Matrix.eigenvalues₀_eq_of_unitary_conj (sym3_coe_isHermitian (conjSym3 (Q : Mat3) B))
    (sym3_coe_isHermitian B) Q.2 (by
      rw [coe_conjSym3, Matrix.conjTranspose_eq_transpose_of_trivial])) _

/-- Nonnegative homogeneity of `principalEigenvalues`. -/
theorem principalEigenvalues_smul_of_nonneg (B : Sym3) {α : ℝ} (hα : 0 ≤ α) :
    principalEigenvalues (α • B) = α • principalEigenvalues B :=
  funext fun _ ↦ Matrix.eigenvalues₀_smul_of_nonneg (sym3_coe_isHermitian B) hα _

/-- Orthogonal spectral decomposition `B = U * diag(principalEigenvalues B) * Uᵀ` in `Sym3`. -/
theorem exists_orthogonal_conj_principalEigenvalues (B : Sym3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      B = conjSym3 (U : Mat3) (diagSym3 (principalEigenvalues B)) := by
  classical
  set hB := sym3_coe_isHermitian B
  let e₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let σ : Equiv.Perm (Fin 3) := (finCongr (Fintype.card_fin 3).symm).trans e₀
  let P : Matrix.orthogonalGroup (Fin 3) ℝ := permOrthogonal σ.symm
  refine ⟨hB.eigenvectorUnitary * P, Subtype.ext ?_⟩
  have hspec : (B : Mat3) = (hB.eigenvectorUnitary : Mat3) * Matrix.diagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : Mat3)ᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hB.spectral_theorem
  have hdiag : (P : Mat3) * Matrix.diagonal (principalEigenvalues B) * (P : Mat3)ᵀ =
      Matrix.diagonal hB.eigenvalues := by
    ext i j; rw [permOrthogonal_conj_apply]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, principalEigenvalues_apply]
      rw [← hB.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin 3).symm (σ.symm i)),
        show e₀ (Fin.cast (Fintype.card_fin 3).symm (σ.symm i)) = i from σ.apply_symm_apply i]
    · simp [Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (fun h ↦ hij (σ.symm.injective h))]
  rw [coe_conjSym3, coe_diagSym3, Submonoid.coe_mul, Matrix.transpose_mul]
  calc (B : Mat3)
      = (hB.eigenvectorUnitary : Mat3) * ((P : Mat3) * Matrix.diagonal (principalEigenvalues B) *
          (P : Mat3)ᵀ) * (hB.eigenvectorUnitary : Mat3)ᵀ := by rw [hdiag, ← hspec]
    _ = _ := by simp only [Matrix.mul_assoc]

private def sym3CoeCLM : Sym3 →L[ℝ] Mat3 where
  toFun X := (X : Mat3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

private lemma mat3_deriv_eq {f : ℝ → Mat3} {f' : Mat3} {t : ℝ} (h : HasDerivAt f f' t) :
    deriv f t = f' := h.deriv

private lemma hasDerivAt_sym3_of_coe {f : ℝ → Sym3} {v : Sym3} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s : Mat3)) (v : Mat3) t) : HasDerivAt f v t := by
  refine ((symPartCLM.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · change f s = symPartCLM (f s : Mat3); rw [symPartCLM_apply, symPartSym3_coe]
  · change symPartCLM (v : Mat3) = v; rw [symPartCLM_apply, symPartSym3_coe]

private lemma hasDerivAt_coe_of_sym3 {f : ℝ → Sym3} {v : Sym3} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s : Mat3)) (v : Mat3) t :=
  ((sym3CoeCLM.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl

private lemma hasDerivAt_exp_smul_mat3_zero (A : Mat3) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) A 0 := by
  let toMat : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have htoMat_inv : ∀ M : Mat3, toMat (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) = M :=
    fun M ↦ LinearEquiv.symm_apply_apply Matrix.toEuclideanLin M
  have hclm := hasDerivAt_exp_smul_const (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) (0 : ℝ)
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)))
      (toMat (NormedSpace.exp ((0 : ℝ) • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) *
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)) 0 :=
    toMat.hasFDerivAt.comp_hasDerivAt 0 hclm
  have hfn : (fun s : ℝ ↦
      toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A))) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) := funext fun s ↦ by
    rw [← Matrix.toEuclideanCLM_exp_smul, htoMat_inv]
  have hval : toMat (NormedSpace.exp ((0 : ℝ) • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) *
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) = A := by
    rw [zero_smul, NormedSpace.exp_zero, one_mul, htoMat_inv]
  rwa [hfn, hval] at hcomp

private lemma hasDerivAt_mat3_exp_smul_mul (A C : Mat3) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * C) (A * C) 0 :=
  (hasDerivAt_exp_smul_mat3_zero A).mul_const C

/-! ### Section 2.1: Xiao–Bruhns–Meyers Objectivity Characterization -/

/-- Symmetry of the left Cauchy–Green rate expression `D B + B D + W B - B W`. -/
theorem isSymm_leftCauchyGreenStep (B D : Sym3) (W : Skew3) :
    ((D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
      (W : Mat3) * (B : Mat3) - (B : Mat3) * (W : Mat3)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    sym3_coe_transpose, sym3_coe_transpose, skew3_coe_transpose, Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Instantaneous material rate `D B + B D + W B - B W` of `B = F Fᵀ` packaged in `Sym3`. -/
def leftCauchyGreenStep (B D : Sym3) (W : Skew3) : Sym3 :=
  ⟨(D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
      (W : Mat3) * (B : Mat3) - (B : Mat3) * (W : Mat3),
    mem_selfAdjoint_mat3_iff.mpr (isSymm_leftCauchyGreenStep B D W)⟩
theorem leftCauchyGreenStep_def : leftCauchyGreenStep = fun B D W ↦
    ⟨(D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
        (W : Mat3) * (B : Mat3) - (B : Mat3) * (W : Mat3),
      mem_selfAdjoint_mat3_iff.mpr (isSymm_leftCauchyGreenStep B D W)⟩ := by rfl
@[simp, grind =] theorem coe_leftCauchyGreenStep (B D : Sym3) (W : Skew3) :
    (leftCauchyGreenStep B D W : Mat3) = (D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
      (W : Mat3) * (B : Mat3) - (B : Mat3) * (W : Mat3) := by rfl

/-- Skew-symmetry of `Θ + Q W Qᵀ` for `Q ∈ O(3)` and `Θ, W : Skew3`. -/
theorem transpose_spinFrameTransform_eq_neg (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ W : Skew3) :
    ((Θ : Mat3) + (Q : Mat3) * (W : Mat3) * (Q : Mat3)ᵀ)ᵀ =
      -((Θ : Mat3) + (Q : Mat3) * (W : Mat3) * (Q : Mat3)ᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, skew3_coe_transpose, skew3_coe_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- Transformation `Θ + Q W Qᵀ` of a spin tensor `W : Skew3` under a rigid frame `(Q, Θ)`. -/
def spinFrameTransform (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ W : Skew3) : Skew3 :=
  ⟨(Θ : Mat3) + (Q : Mat3) * (W : Mat3) * (Q : Mat3)ᵀ,
    mem_skewAdjoint_mat3_iff.mpr (transpose_spinFrameTransform_eq_neg Q Θ W)⟩
theorem spinFrameTransform_def : spinFrameTransform = fun Q Θ W ↦
    ⟨(Θ : Mat3) + (Q : Mat3) * (W : Mat3) * (Q : Mat3)ᵀ,
      mem_skewAdjoint_mat3_iff.mpr (transpose_spinFrameTransform_eq_neg Q Θ W)⟩ := by rfl
@[simp, grind =] theorem coe_spinFrameTransform (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (Θ W : Skew3) :
    (spinFrameTransform Q Θ W : Mat3) = (Θ : Mat3) + (Q : Mat3) * (W : Mat3) * (Q : Mat3)ᵀ := by
  rfl

/-- Point-value corotational rate of `primarySymFun e B` induced by a spin law `Υ(B, D, W)`. -/
noncomputable def strainCorotationalStep (Υ : Sym3 → Sym3 → Skew3 → Skew3) (e : ℝ → ℝ)
    (B D : Sym3) (W : Skew3) : Mat3 :=
  corotationalStep (Υ B D W : Mat3) (primarySymFun e B : Mat3)
    (fderiv ℝ (primarySymFun e) B (leftCauchyGreenStep B D W) : Mat3)
theorem strainCorotationalStep_def (Υ : Sym3 → Sym3 → Skew3 → Skew3) (e : ℝ → ℝ) :
    strainCorotationalStep Υ e = fun B D W ↦
      corotationalStep (Υ B D W : Mat3) (primarySymFun e B : Mat3)
        (fderiv ℝ (primarySymFun e) B (leftCauchyGreenStep B D W) : Mat3) := by rfl
@[simp, grind =] theorem strainCorotationalStep_apply (Υ : Sym3 → Sym3 → Skew3 → Skew3)
    (e : ℝ → ℝ) (B D : Sym3) (W : Skew3) :
    strainCorotationalStep Υ e B D W =
      corotationalStep (Υ B D W : Mat3) (primarySymFun e B : Mat3)
        (fderiv ℝ (primarySymFun e) B (leftCauchyGreenStep B D W) : Mat3) := by rfl

/-- Along any differentiable invertible deformation gradient trajectory `F`, the corotational time
derivative of `primarySymFun e (leftCauchyGreenSym3 (F s))` equals `strainCorotationalStep`. -/
theorem corotationalRate_primarySymFun_leftCauchyGreen (Υ : Sym3 → Sym3 → Skew3 → Skew3)
    {e : ℝ → ℝ} (he : ContDiffOn ℝ 1 e (Set.Ioi 0)) {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    corotationalRate
      (fun s ↦ (Υ (leftCauchyGreenSym3 (F s)) (eulerianStretching F s) (vorticity F s) : Mat3))
      (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3)) t =
      strainCorotationalStep Υ e (leftCauchyGreenSym3 (F t))
        (eulerianStretching F t) (vorticity F t) := by
  obtain ⟨hBderiv, hBdecomp⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hBcoe : HasDerivAt (fun s ↦ (leftCauchyGreenSym3 (F s) : Mat3))
      (leftCauchyGreenStep (leftCauchyGreenSym3 (F t))
        (eulerianStretching F t) (vorticity F t) : Mat3) t := by
    refine (hBderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      coe_leftCauchyGreenSym3 (F s))).congr_deriv ?_
    rw [hBdecomp, coe_leftCauchyGreenStep, coe_leftCauchyGreenSym3, eulerianStretching_apply,
      vorticity_apply, coe_symPartSym3, coe_skewPartSkew3, velocityGradient_apply]; rfl
  have hBpos := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have hfderiv := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) he
    (spectrum_subset_Ioi_of_mem_symPosDef3 hBpos)
  have hE_mat : HasDerivAt (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3))
      (fderiv ℝ (primarySymFun e) (leftCauchyGreenSym3 (F t))
        (leftCauchyGreenStep (leftCauchyGreenSym3 (F t))
          (eulerianStretching F t) (vorticity F t)) : Mat3) t :=
    (hasDerivAt_coe_of_sym3 ((hfderiv.comp_hasDerivAt t (hasDerivAt_sym3_of_coe hBcoe)).congr_deriv
      (congrFun (congrArg DFunLike.coe hfderiv.fderiv.symm) _))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [corotationalRate_eq_corotationalStep, mat3_deriv_eq hE_mat, strainCorotationalStep_apply]

private lemma exp_mul_exp_neg_mat3 (A : Mat3) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- For any `Q₀ ∈ O(3)` and `Θ : Skew3`, the smooth curve `s ↦ exp(s • Θ) * Q₀` lies in `O(3)`. -/
theorem exp_smul_skew3_mul_mem_orthogonalGroup (Q₀ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (Θ : Skew3) (s : ℝ) :
    NormedSpace.exp (s • (Θ : Mat3)) * (Q₀ : Mat3) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_mul, ← Matrix.exp_transpose,
    Matrix.transpose_smul, skew3_coe_transpose, smul_neg]
  calc NormedSpace.exp (s • (Θ : Mat3)) * (Q₀ : Mat3) *
        ((Q₀ : Mat3)ᵀ * NormedSpace.exp (-(s • (Θ : Mat3))))
      = NormedSpace.exp (s • (Θ : Mat3)) * ((Q₀ : Mat3) * (Q₀ : Mat3)ᵀ) *
          NormedSpace.exp (-(s • (Θ : Mat3))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mem_orthogonalGroup_fin3_iff.mp Q₀.2, Matrix.mul_one, exp_mul_exp_neg_mat3]

/-- Kinematic realization of any instantaneous orthogonal frame `(Q₀, Θ)` via `exp(s • Θ) * Q₀`. -/
theorem hasDerivAt_exp_smul_skew3_mul_zero (Q₀ : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3) :
    let Q := fun s : ℝ ↦ NormedSpace.exp (s • (Θ : Mat3)) * (Q₀ : Mat3)
    Q 0 = (Q₀ : Mat3) ∧ HasDerivAt Q ((Θ : Mat3) * (Q₀ : Mat3)) 0 ∧
      ((Θ : Mat3) * (Q₀ : Mat3)) * (Q 0)ᵀ = (Θ : Mat3) := by
  intro Q; have hQ0 : Q 0 = (Q₀ : Mat3) := by simp [Q]
  refine ⟨hQ0, hasDerivAt_mat3_exp_smul_mul (Θ : Mat3) (Q₀ : Mat3), ?_⟩
  rw [hQ0, Matrix.mul_assoc, mem_orthogonalGroup_fin3_iff.mp Q₀.2, Matrix.mul_one]

/-- Kinematic realization of any instantaneous deformation state `(B, D, W)` on `SymPosDef3`. -/
theorem exists_motion_realizing_kinematic_state {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) (W : Skew3) :
    let F := fun s : ℝ ↦ NormedSpace.exp (s • ((D : Mat3) + (W : Mat3))) * CFC.sqrt (B : Mat3)
    HasDerivAt F (((D : Mat3) + (W : Mat3)) * CFC.sqrt (B : Mat3)) 0 ∧
      (F 0).det ≠ 0 ∧ leftCauchyGreenSym3 (F 0) = B ∧
      eulerianStretching F 0 = D ∧ vorticity F 0 = W := by
  intro F
  have hBp : (B : Mat3).PosDef := (mem_symPosDef3_iff B).mp hB
  have hVsymm : (CFC.sqrt (B : Mat3)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (B : Mat3))).isHermitian
  have hVV : CFC.sqrt (B : Mat3) * CFC.sqrt (B : Mat3) = (B : Mat3) :=
    CFC.sqrt_mul_sqrt_self _ hBp.posSemidef.nonneg
  have hF0 : F 0 = CFC.sqrt (B : Mat3) := by simp [F]
  have hdet0 : (F 0).det ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) <| by
    have h := hBp.det_pos; rwa [← hVV, Matrix.det_mul, ← hF0, h0, zero_mul] at h
  have hFderiv : HasDerivAt F (((D : Mat3) + (W : Mat3)) * CFC.sqrt (B : Mat3)) 0 :=
    hasDerivAt_mat3_exp_smul_mul ((D : Mat3) + (W : Mat3)) (CFC.sqrt (B : Mat3))
  have hB0 : leftCauchyGreenSym3 (F 0) = B := Subtype.ext <| by
    rw [coe_leftCauchyGreenSym3, leftCauchyGreen_apply, hF0, hVsymm.eq, hVV]
  have hL0 : velocityGradient F 0 = (D : Mat3) + (W : Mat3) := by
    rw [velocityGradient_apply, mat3_deriv_eq hFderiv, hF0, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hF0 ▸ hdet0)), Matrix.mul_one]
  refine ⟨hFderiv, hdet0, hB0, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [eulerianStretching_apply, hL0, coe_symPartSym3, Matrix.infinitesimalStrain_add,
      Matrix.infinitesimalStrain_eq_self_of_isSymm (sym3_coe_isSymm D),
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg (skew3_coe_transpose W), add_zero]
  · rw [vorticity_apply, hL0, coe_skewPartSkew3, Matrix.infinitesimalRotation_add,
      Matrix.infinitesimalRotation_eq_zero_of_isSymm (sym3_coe_isSymm D),
      Matrix.infinitesimalRotation_eq_self_of_transpose_eq_neg (skew3_coe_transpose W), zero_add]

/-- Instantaneous objectivity of the corotational rate induced by `Υ(B, D, W)` across all spatial
strain scales `e` (`IsSpatialStrainScale e`). -/
def IsObjectiveSpinLawOnStrains (Υ : Sym3 → Sym3 → Skew3 → Skew3) : Prop :=
  ∀ e : ℝ → ℝ, IsSpatialStrainScale e → ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3),
    strainCorotationalStep Υ e (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D)
      (spinFrameTransform Q Θ W) = (Q : Mat3) * strainCorotationalStep Υ e B D W * (Q : Mat3)ᵀ

theorem isObjectiveSpinLawOnStrains_def (Υ : Sym3 → Sym3 → Skew3 → Skew3) :
    IsObjectiveSpinLawOnStrains Υ = ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
      ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3),
        strainCorotationalStep Υ e (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D)
          (spinFrameTransform Q Θ W) =
          (Q : Mat3) * strainCorotationalStep Υ e B D W * (Q : Mat3)ᵀ := by rfl

@[simp, grind =] theorem isObjectiveSpinLawOnStrains_iff (Υ : Sym3 → Sym3 → Skew3 → Skew3) :
    IsObjectiveSpinLawOnStrains Υ ↔ ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
      ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3),
        strainCorotationalStep Υ e (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D)
          (spinFrameTransform Q Θ W) =
          (Q : Mat3) * strainCorotationalStep Υ e B D W * (Q : Mat3)ᵀ := by rfl

/-- Trajectory-level objectivity of the corotational rate induced by `Υ(B, D, W)` under all
differentiable superimposed rigid rotations `F*(s) = Q(s) * F(s)`. -/
def IsTrajectoryObjectiveSpinLawOnStrains (Υ : Sym3 → Sym3 → Skew3 → Skew3) : Prop :=
  ∀ e : ℝ → ℝ, IsSpatialStrainScale e → ∀ (F Q : ℝ → Mat3) (t : ℝ),
    DifferentiableAt ℝ F t → (F t).det ≠ 0 → DifferentiableAt ℝ Q t →
    (∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) →
    let Fstar := fun s ↦ Q s * F s
    corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (Fstar s))
        (eulerianStretching Fstar s) (vorticity Fstar s) : Mat3))
      (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (Fstar s)) : Mat3)) t =
      Q t * corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (F s))
          (eulerianStretching F s) (vorticity F s) : Mat3))
        (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3)) t * (Q t)ᵀ

theorem isTrajectoryObjectiveSpinLawOnStrains_def (Υ : Sym3 → Sym3 → Skew3 → Skew3) :
    IsTrajectoryObjectiveSpinLawOnStrains Υ =
      ∀ e : ℝ → ℝ, IsSpatialStrainScale e → ∀ (F Q : ℝ → Mat3) (t : ℝ),
        DifferentiableAt ℝ F t → (F t).det ≠ 0 → DifferentiableAt ℝ Q t →
        (∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) →
        let Fstar := fun s ↦ Q s * F s
        corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (Fstar s))
            (eulerianStretching Fstar s) (vorticity Fstar s) : Mat3))
          (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (Fstar s)) : Mat3)) t =
          Q t * corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (F s))
              (eulerianStretching F s) (vorticity F s) : Mat3))
            (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3)) t * (Q t)ᵀ := by rfl

@[simp, grind =] theorem isTrajectoryObjectiveSpinLawOnStrains_iff
    (Υ : Sym3 → Sym3 → Skew3 → Skew3) :
    IsTrajectoryObjectiveSpinLawOnStrains Υ ↔
      ∀ e : ℝ → ℝ, IsSpatialStrainScale e → ∀ (F Q : ℝ → Mat3) (t : ℝ),
        DifferentiableAt ℝ F t → (F t).det ≠ 0 → DifferentiableAt ℝ Q t →
        (∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) →
        let Fstar := fun s ↦ Q s * F s
        corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (Fstar s))
            (eulerianStretching Fstar s) (vorticity Fstar s) : Mat3))
          (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (Fstar s)) : Mat3)) t =
          Q t * corotationalRate (fun s ↦ (Υ (leftCauchyGreenSym3 (F s))
              (eulerianStretching F s) (vorticity F s) : Mat3))
            (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3)) t * (Q t)ᵀ := by rfl

private lemma kinematics_superimposed_rotation {F Q : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) (hQ : DifferentiableAt ℝ Q t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    let Fstar := fun s ↦ Q s * F s
    let Qt : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Q t, hQ_orth.self_of_nhds⟩
    have hΘ_skew : (deriv Q t * (Q t)ᵀ)ᵀ = -(deriv Q t * (Q t)ᵀ) :=
      (backRotated_corotationalStep_of_eventually_orthogonal
        hQ.hasDerivAt (hasDerivAt_const t (0 : Mat3)) hQ_orth).2
    let Θ : Skew3 := ⟨deriv Q t * (Q t)ᵀ, mem_skewAdjoint_mat3_iff.mpr hΘ_skew⟩
    DifferentiableAt ℝ Fstar t ∧ (Fstar t).det ≠ 0 ∧
      leftCauchyGreenSym3 (Fstar t) = conjSym3 (Qt : Mat3) (leftCauchyGreenSym3 (F t)) ∧
      eulerianStretching Fstar t = conjSym3 (Qt : Mat3) (eulerianStretching F t) ∧
      vorticity Fstar t = spinFrameTransform Qt Θ (vorticity F t) := by
  intro Fstar Qt hΘ_skew Θ
  have hQQT : Q t * (Q t)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp Qt.2
  have hQdet : (Q t).det ≠ 0 := fun h0 ↦ by
    have h1 : (Q t * (Q t)ᵀ).det = 1 := by rw [hQQT, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  have hQinv : (Q t)⁻¹ = (Q t)ᵀ := by
    calc (Q t)⁻¹ = (Q t)⁻¹ * (Q t * (Q t)ᵀ) := by rw [hQQT, Matrix.mul_one]
      _ = ((Q t)⁻¹ * Q t) * (Q t)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Q t)ᵀ := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQdet), Matrix.one_mul]
  have hFprod : HasDerivAt Fstar (deriv Q t * F t + Q t * deriv F t) t :=
    (hQ.hasDerivAt.mul hF.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hLstar : velocityGradient Fstar t = (Θ : Mat3) + Q t * velocityGradient F t * (Q t)ᵀ := by
    rw [velocityGradient_apply, mat3_deriv_eq hFprod, show Fstar t = Q t * F t from rfl,
      Matrix.mul_inv_rev, hQinv, Matrix.add_mul]
    have h1 : deriv Q t * F t * ((F t)⁻¹ * (Q t)ᵀ) = (Θ : Mat3) := by
      calc deriv Q t * F t * ((F t)⁻¹ * (Q t)ᵀ)
          = deriv Q t * (F t * (F t)⁻¹) * (Q t)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (Θ : Mat3) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    rw [h1]; simp only [velocityGradient_apply, Matrix.mul_assoc]
  refine ⟨hFprod.differentiableAt, ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · dsimp only [Fstar]; rw [Matrix.det_mul]; exact mul_ne_zero hQdet hdet
  · dsimp only [Fstar, Qt]
    rw [coe_leftCauchyGreenSym3, coe_conjSym3, coe_leftCauchyGreenSym3, leftCauchyGreen_apply,
      leftCauchyGreen_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [eulerianStretching_apply, hLstar, coe_symPartSym3, coe_conjSym3, eulerianStretching_apply,
      coe_symPartSym3, Matrix.infinitesimalStrain_add,
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΘ_skew, zero_add]
    simp only [Matrix.infinitesimalStrain_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; rfl
  · rw [vorticity_apply, hLstar, coe_skewPartSkew3, coe_spinFrameTransform, vorticity_apply,
      coe_skewPartSkew3, Matrix.infinitesimalRotation_add,
      Matrix.infinitesimalRotation_eq_self_of_transpose_eq_neg hΘ_skew]; congr 1
    simp only [Matrix.infinitesimalRotation_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; rfl

/-- Equivalence between trajectory-level objectivity along differentiable motions and the
instantaneous frame-indifference condition `IsObjectiveSpinLawOnStrains`. -/
theorem isTrajectoryObjectiveSpinLawOnStrains_iff_isObjectiveSpinLawOnStrains
    (Υ : Sym3 → Sym3 → Skew3 → Skew3) :
    IsTrajectoryObjectiveSpinLawOnStrains Υ ↔ IsObjectiveSpinLawOnStrains Υ := by
  refine ⟨fun htraj e he B hB D W Q₀ Θ ↦ ?_, fun hinst e he F Q t hF hdet hQ hQ_orth ↦ ?_⟩
  · have he1 := ((isStronglyMonotoneScale_iff e).mp ((isSpatialStrainScale_iff e).mp he).1).1
    obtain ⟨hFderiv, hdet0, hB0, hD0, hW0⟩ := exists_motion_realizing_kinematic_state hB D W
    set F := fun s : ℝ ↦ NormedSpace.exp (s • ((D : Mat3) + (W : Mat3))) * CFC.sqrt (B : Mat3)
    obtain ⟨hQ0, hQderiv, hΘ0⟩ := hasDerivAt_exp_smul_skew3_mul_zero Q₀ Θ
    set Q := fun s : ℝ ↦ NormedSpace.exp (s • (Θ : Mat3)) * (Q₀ : Mat3)
    have hQ_orth : ∀ᶠ s in nhds (0 : ℝ), Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Filter.Eventually.of_forall (exp_smul_skew3_mul_mem_orthogonalGroup Q₀ Θ)
    obtain ⟨hFs_diff, hFs_det, hBs, hDs, hWs⟩ :=
      kinematics_superimposed_rotation hFderiv.differentiableAt hdet0 hQderiv.differentiableAt
        hQ_orth
    have heq := htraj e he F Q 0 hFderiv.differentiableAt hdet0 hQderiv.differentiableAt hQ_orth
    dsimp only at heq
    rw [corotationalRate_primarySymFun_leftCauchyGreen Υ he1 hFs_diff hFs_det,
      corotationalRate_primarySymFun_leftCauchyGreen Υ he1 hFderiv.differentiableAt hdet0,
      hBs, hDs, hWs, hB0, hD0, hW0] at heq
    have hQt_eq : (⟨Q 0, hQ_orth.self_of_nhds⟩ : Matrix.orthogonalGroup (Fin 3) ℝ) = Q₀ :=
      Subtype.ext hQ0
    have hΘ_eq : (⟨deriv Q 0 * (Q 0)ᵀ, mem_skewAdjoint_mat3_iff.mpr
        (backRotated_corotationalStep_of_eventually_orthogonal hQderiv.differentiableAt.hasDerivAt
          (hasDerivAt_const 0 (0 : Mat3)) hQ_orth).2⟩ : Skew3) = Θ :=
      Subtype.ext (by change deriv Q 0 * (Q 0)ᵀ = (Θ : Mat3); rw [mat3_deriv_eq hQderiv, hΘ0])
    rwa [hQt_eq, hΘ_eq, hQ0] at heq
  · have he1 := ((isStronglyMonotoneScale_iff e).mp ((isSpatialStrainScale_iff e).mp he).1).1
    obtain ⟨hFs_diff, hFs_det, hBs, hDs, hWs⟩ :=
      kinematics_superimposed_rotation hF hdet hQ hQ_orth
    dsimp only
    rw [corotationalRate_primarySymFun_leftCauchyGreen Υ he1 hFs_diff hFs_det,
      corotationalRate_primarySymFun_leftCauchyGreen Υ he1 hF hdet, hBs, hDs, hWs]
    exact hinst e he _ ((leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet) _ _ _ _

private def spinObjDefect (Υ : Sym3 → Sym3 → Skew3 → Skew3) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (Θ : Skew3) (B D : Sym3) (W : Skew3) : Mat3 :=
  (Υ (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) (spinFrameTransform Q Θ W) : Mat3) -
    ((Θ : Mat3) + (Q : Mat3) * (Υ B D W : Mat3) * (Q : Mat3)ᵀ)

/-- Algebraic defect identity for `strainCorotationalStep` under a rigid frame change `(Q, Θ)`:
the objectivity residual equals `[E(B*), Δ]` for `Δ = Υ(B*, D*, W*) - (Θ + Q Υ(B, D, W) Qᵀ)`. -/
theorem strainCorotationalStep_frameTransform_sub (Υ : Sym3 → Sym3 → Skew3 → Skew3)
    {e : ℝ → ℝ} (he : ContDiffOn ℝ 1 e (Set.Ioi 0)) {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) (W : Skew3) (Q₀ : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3) :
    let Bstar := conjSym3 (Q₀ : Mat3) B
    let Dstar := conjSym3 (Q₀ : Mat3) D
    let Wstar := spinFrameTransform Q₀ Θ W
    let Δ := (Υ Bstar Dstar Wstar : Mat3) -
      ((Θ : Mat3) + (Q₀ : Mat3) * (Υ B D W : Mat3) * (Q₀ : Mat3)ᵀ)
    strainCorotationalStep Υ e Bstar Dstar Wstar -
        (Q₀ : Mat3) * strainCorotationalStep Υ e B D W * (Q₀ : Mat3)ᵀ =
      (primarySymFun e Bstar : Mat3) * Δ - Δ * (primarySymFun e Bstar : Mat3) := by
  intro Bstar Dstar Wstar Δ
  obtain ⟨hFderiv, hdet0, hB0, hD0, hW0⟩ := exists_motion_realizing_kinematic_state hB D W
  set F := fun s : ℝ ↦ NormedSpace.exp (s • ((D : Mat3) + (W : Mat3))) * CFC.sqrt (B : Mat3)
  obtain ⟨hQ0, hQderiv, hΘ0⟩ := hasDerivAt_exp_smul_skew3_mul_zero Q₀ Θ
  set Q := fun s : ℝ ↦ NormedSpace.exp (s • (Θ : Mat3)) * (Q₀ : Mat3)
  have hQ_all := exp_smul_skew3_mul_mem_orthogonalGroup Q₀ Θ
  set Fstar := fun s : ℝ ↦ Q s * F s
  have hQ_ev : ∀ᶠ s in nhds (0 : ℝ), Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall hQ_all
  obtain ⟨hFs_diff, hFs_det, hBs, hDs, hWs⟩ :=
    kinematics_superimposed_rotation hFderiv.differentiableAt hdet0 hQderiv.differentiableAt hQ_ev
  have hQt_eq : (⟨Q 0, hQ_ev.self_of_nhds⟩ : Matrix.orthogonalGroup (Fin 3) ℝ) = Q₀ :=
    Subtype.ext hQ0
  have hΘ_eq : (⟨deriv Q 0 * (Q 0)ᵀ, mem_skewAdjoint_mat3_iff.mpr
      (backRotated_corotationalStep_of_eventually_orthogonal hQderiv.differentiableAt.hasDerivAt
        (hasDerivAt_const 0 (0 : Mat3)) hQ_ev).2⟩ : Skew3) = Θ :=
    Subtype.ext (by change deriv Q 0 * (Q 0)ᵀ = (Θ : Mat3); rw [mat3_deriv_eq hQderiv, hΘ0])
  set σ := fun s : ℝ ↦ (primarySymFun e (leftCauchyGreenSym3 (F s)) : Mat3)
  set σstar := fun s : ℝ ↦ (primarySymFun e (leftCauchyGreenSym3 (Fstar s)) : Mat3)
  have hσ_iso : ∀ s, σstar s = Q s * σ s * (Q s)ᵀ := fun s ↦ by
    have hBs_s : leftCauchyGreenSym3 (Fstar s) = conjSym3 (Q s) (leftCauchyGreenSym3 (F s)) :=
      Subtype.ext (by simp [Fstar, coe_leftCauchyGreenSym3, coe_conjSym3, leftCauchyGreen_apply,
        Matrix.transpose_mul, Matrix.mul_assoc])
    simpa only [σstar, σ, hBs_s] using
      (isIsotropicSymFun_iff _).mp (isIsotropicSymFun_primarySymFun e)
        ⟨Q s, hQ_all s⟩ (leftCauchyGreenSym3 (F s))
  obtain ⟨hB_curve, hB_dec⟩ := hasDerivAt_leftCauchyGreen hFderiv.differentiableAt.hasDerivAt hdet0
  have hBcoe : HasDerivAt (fun s ↦ (leftCauchyGreenSym3 (F s) : Mat3))
      (leftCauchyGreenStep B D W : Mat3) 0 := by
    refine (hB_curve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      coe_leftCauchyGreenSym3 (F s))).congr_deriv ?_
    rw [hB_dec, ← hB0, ← hD0, ← hW0, coe_leftCauchyGreenStep, coe_leftCauchyGreenSym3,
      eulerianStretching_apply, vorticity_apply, coe_symPartSym3, coe_skewPartSkew3,
      velocityGradient_apply]; rfl
  have hfderivB := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) he
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)
  have hfderivB0 : HasFDerivAt (primarySymFun e) (fderiv ℝ (primarySymFun e) B)
      (leftCauchyGreenSym3 (F 0)) := by rw [hB0]; exact hfderivB.fderiv ▸ hfderivB
  have hσ_deriv : HasDerivAt σ
      (fderiv ℝ (primarySymFun e) B (leftCauchyGreenStep B D W) : Mat3) 0 :=
    (hasDerivAt_coe_of_sym3 (hfderivB0.comp_hasDerivAt 0 (hasDerivAt_sym3_of_coe hBcoe)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hQT_deriv : HasDerivAt (fun s ↦ (Q s)ᵀ) (-(Q₀ : Mat3)ᵀ * (Θ : Mat3)) 0 :=
    (hasDerivAt_mat3_transpose hQderiv).congr_deriv <| by
      rw [Matrix.transpose_mul, skew3_coe_transpose, Matrix.mul_neg, Matrix.neg_mul]
  have hprod : HasDerivAt σstar
      (((Θ : Mat3) * (Q₀ : Mat3) * σ 0 +
          (Q₀ : Mat3) * (fderiv ℝ (primarySymFun e) B (leftCauchyGreenStep B D W) : Mat3)) *
          (Q₀ : Mat3)ᵀ + (Q₀ : Mat3) * σ 0 * (-(Q₀ : Mat3)ᵀ * (Θ : Mat3))) 0 :=
    (((hQderiv.mul hσ_deriv).mul hQT_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hσ_iso)).congr_deriv (by simp only [Pi.mul_apply, hQ0])
  have hlhs1 := corotationalRate_primarySymFun_leftCauchyGreen Υ he hFs_diff hFs_det
  rw [corotationalRate_eq_corotationalStep,
    show deriv (fun s ↦ (primarySymFun e (leftCauchyGreenSym3 (Fstar s)) : Mat3)) 0 =
      deriv σstar 0 from rfl, mat3_deriv_eq hprod, hBs, hDs, hWs, hQt_eq, hΘ_eq, hB0, hD0, hW0]
    at hlhs1
  have hσ0 : σ 0 = (primarySymFun e B : Mat3) := by dsimp only [σ]; rw [hB0]
  have hE1 : (Q₀ : Mat3) * ((primarySymFun e B : Mat3) * (Q₀ : Mat3)ᵀ) =
      (primarySymFun e Bstar : Mat3) := by
    simpa only [Matrix.mul_assoc] using
      ((isIsotropicSymFun_iff _).mp (isIsotropicSymFun_primarySymFun e) Q₀ B).symm
  have hQTQ : (Q₀ : Mat3)ᵀ * (Q₀ : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp Q₀.2
  have hE2 (M : Mat3) : (Q₀ : Mat3) * ((primarySymFun e B : Mat3) * (M * (Q₀ : Mat3)ᵀ)) =
      (primarySymFun e Bstar : Mat3) * ((Q₀ : Mat3) * (M * (Q₀ : Mat3)ᵀ)) := by
    rw [← hE1]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (Q₀ : Mat3)ᵀ (Q₀ : Mat3), hQTQ, Matrix.mul_one]
  have hE3 (M : Mat3) : (Q₀ : Mat3) * (M * ((primarySymFun e B : Mat3) * (Q₀ : Mat3)ᵀ)) =
      ((Q₀ : Mat3) * (M * (Q₀ : Mat3)ᵀ)) * (primarySymFun e Bstar : Mat3) := by
    rw [← hE1]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (Q₀ : Mat3)ᵀ (Q₀ : Mat3), hQTQ, Matrix.mul_one]
  have hE4 (M : Mat3) : (Q₀ : Mat3) * ((primarySymFun e B : Mat3) * ((Q₀ : Mat3)ᵀ * M)) =
      (primarySymFun e Bstar : Mat3) * M := by
    rw [← Matrix.mul_assoc (primarySymFun e B : Mat3), ← Matrix.mul_assoc (Q₀ : Mat3), hE1]
  dsimp only [Bstar, Dstar, Wstar, Δ]
  rw [← hlhs1, hσ0, strainCorotationalStep_apply, corotationalStep_apply, corotationalStep_apply]
  dsimp only [Bstar] at hE1 hE2 hE3 hE4
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc, hE1, hE2, hE3, hE4]; abel

/-- Orthogonal equivariance `Υ̃(Q B Qᵀ, Q D Qᵀ) = Q Υ̃(B, D) Qᵀ` on `SymPosDef3 × Sym3`. -/
def IsIsotropicRelativeSpin (Υtilde : Sym3 → Sym3 → Skew3) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3, ∀ D : Sym3,
    (Υtilde (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) : Mat3) =
      (Q : Mat3) * (Υtilde B D : Mat3) * (Q : Mat3)ᵀ
theorem isIsotropicRelativeSpin_def (Υtilde : Sym3 → Sym3 → Skew3) :
    IsIsotropicRelativeSpin Υtilde = ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3,
      ∀ D : Sym3, (Υtilde (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) : Mat3) =
        (Q : Mat3) * (Υtilde B D : Mat3) * (Q : Mat3)ᵀ := by rfl
@[simp, grind =] theorem isIsotropicRelativeSpin_iff (Υtilde : Sym3 → Sym3 → Skew3) :
    IsIsotropicRelativeSpin Υtilde ↔ ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3,
      ∀ D : Sym3, (Υtilde (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) : Mat3) =
        (Q : Mat3) * (Υtilde B D : Mat3) * (Q : Mat3)ᵀ := by rfl

/-- Sufficiency of the additive relative-spin decomposition `Ω° = W + Υ̃(B, D)` for objectivity
across all spatial strain measures. -/
theorem isObjectiveSpinLawOnStrains_of_add_isotropicRelativeSpin
    {Υ : Sym3 → Sym3 → Skew3 → Skew3} {Υtilde : Sym3 → Sym3 → Skew3}
    (hiso : IsIsotropicRelativeSpin Υtilde)
    (hadd : ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3), Υ B D W = W + Υtilde B D) :
    IsObjectiveSpinLawOnStrains Υ := by
  intro e he B hB D W Q Θ
  have he1 := ((isStronglyMonotoneScale_iff e).mp ((isSpatialStrainScale_iff e).mp he).1).1
  have hsub := strainCorotationalStep_frameTransform_sub Υ he1 hB D W Q Θ
  dsimp only at hsub
  have hΔ : spinObjDefect Υ Q Θ B D W = 0 := by
    dsimp only [spinObjDefect]
    rw [hadd _ ((conjSym3_mem_symPosDef3_iff Q B).mpr hB), hadd B hB, AddSubgroup.coe_add,
      AddSubgroup.coe_add, coe_spinFrameTransform, hiso Q B hB D, Matrix.mul_add, Matrix.add_mul]
    abel
  change _ = _ * spinObjDefect Υ Q Θ B D W - spinObjDefect Υ Q Θ B D W * _ at hsub
  rw [hΔ, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hsub; exact sub_eq_zero.mp hsub

private lemma coe_sethHillStrain_one_aux (B : Sym3) :
    (primarySymFun (sethHillScale 1) B : Mat3) = (1 / 2 : ℝ) • ((B : Mat3) - 1) := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  have h1 : (primarySymFun (sethHillScale 1) B : Mat3) =
      (U : Mat3) * Matrix.diagonal (sethHillScale 1 ∘ principalEigenvalues B) * (U : Mat3)ᵀ := by
    conv_lhs => rw [hBU]; exact coe_primarySymFun_conj_diagonal (sethHillScale 1) U _
  have h2 : Matrix.diagonal (sethHillScale 1 ∘ principalEigenvalues B) =
      (1 / 2 : ℝ) • (Matrix.diagonal (principalEigenvalues B) - 1) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [sethHillScale_apply]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hBmat : (B : Mat3) = (U : Mat3) * Matrix.diagonal (principalEigenvalues B) * (U : Mat3)ᵀ :=
    by simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hBU
  rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, mem_orthogonalGroup_fin3_iff.mp U.2, ← hBmat]

private lemma skew_eq_zero_of_commute_distinct_eigenvalues
    {R : Matrix.orthogonalGroup (Fin 3) ℝ} {μ : Fin 3 → ℝ} (hinj : Function.Injective μ)
    {A : Mat3} (hskew : Aᵀ = -A)
    (hcomm : ((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ) * A -
      A * ((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ) = 0) : A = 0 := by
  have hRTR := mem_orthogonalGroup_fin3_iff'.mp R.2
  have hRRT := mem_orthogonalGroup_fin3_iff.mp R.2
  set A' : Mat3 := (R : Mat3)ᵀ * A * (R : Mat3)
  have hA'_skew : A'ᵀ = -A' := by
    dsimp only [A']; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hskew]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hA'_comm : Matrix.diagonal μ * A' - A' * Matrix.diagonal μ = 0 := by
    have hconj : (R : Mat3)ᵀ * (((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ) * A -
        A * ((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ)) * (R : Mat3) = 0 := by
      rw [hcomm, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul] at hconj
    have hL : (R : Mat3)ᵀ * (((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ) * A) * (R : Mat3) =
        Matrix.diagonal μ * A' := by
      dsimp only [A']; simp only [← Matrix.mul_assoc, hRTR, Matrix.one_mul]
    have hR : (R : Mat3)ᵀ * (A * ((R : Mat3) * Matrix.diagonal μ * (R : Mat3)ᵀ)) * (R : Mat3) =
        A' * Matrix.diagonal μ := by
      dsimp only [A']; simp only [Matrix.mul_assoc, hRTR, Matrix.mul_one]
    rwa [hL, hR] at hconj
  have hA'0 : A' = 0 := by
    ext i j; rw [Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      have hdiag := congrFun (congrFun hA'_skew i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag; linarith
    · have heq := congrFun (congrFun hA'_comm i) j
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.zero_apply] at heq
      exact (mul_eq_zero.mp (by linarith : (μ i - μ j) * A' i j = 0)).resolve_left
        (sub_ne_zero.mpr (hinj.ne hij))
  calc A = ((R : Mat3) * (R : Mat3)ᵀ) * A * ((R : Mat3) * (R : Mat3)ᵀ) := by
          rw [hRRT, Matrix.one_mul, Matrix.mul_one]
    _ = (R : Mat3) * A' * (R : Mat3)ᵀ := by dsimp only [A']; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA'0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Xiao–Bruhns–Meyers Objectivity Characterization.** Under continuity of `Υ(·, D, W)` on
`SymPosDef3`, the corotational rate of every normalized spatial strain tensor induced by `Υ` is
objective if and only if `Υ(B, D, W) = W + Υ̃(B, D)` on `SymPosDef3` for an isotropic
skew-symmetric function `Υ̃` continuous in `B` on `SymPosDef3`. -/
theorem isObjectiveSpinLawOnStrains_iff_exists_isotropicRelativeSpin
    {Υ : Sym3 → Sym3 → Skew3 → Skew3}
    (hcont : ∀ (D : Sym3) (W : Skew3), ContinuousOn (fun B ↦ Υ B D W) SymPosDef3) :
    IsObjectiveSpinLawOnStrains Υ ↔
      ∃ Υtilde : Sym3 → Sym3 → Skew3,
        IsIsotropicRelativeSpin Υtilde ∧
        (∀ D : Sym3, ContinuousOn (fun B ↦ Υtilde B D) SymPosDef3) ∧
        ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3), Υ B D W = W + Υtilde B D := by
  refine ⟨fun hobj ↦ ?_, fun ⟨Υtilde, hiso, _, hadd⟩ ↦
    isObjectiveSpinLawOnStrains_of_add_isotropicRelativeSpin hiso hadd⟩
  have he1 := isSpatialStrainScale_sethHillScale 1
  have he1_cd := ((isStronglyMonotoneScale_iff _).mp ((isSpatialStrainScale_iff _).mp he1).1).1
  have hcomm_all : ∀ X ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3)
      (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3),
      (conjSym3 (Q : Mat3) X : Mat3) * spinObjDefect Υ Q Θ X D W -
        spinObjDefect Υ Q Θ X D W * (conjSym3 (Q : Mat3) X : Mat3) = 0 := by
    intro X hX D W Q Θ
    have hsub := strainCorotationalStep_frameTransform_sub Υ he1_cd hX D W Q Θ
    dsimp only at hsub
    rw [hobj (sethHillScale 1) he1 X hX D W Q Θ, sub_self, coe_sethHillStrain_one_aux] at hsub
    change 0 = ((1 / 2 : ℝ) • ((conjSym3 (Q : Mat3) X : Mat3) - 1)) * spinObjDefect Υ Q Θ X D W -
      spinObjDefect Υ Q Θ X D W * ((1 / 2 : ℝ) • ((conjSym3 (Q : Mat3) X : Mat3) - 1)) at hsub
    have h' := hsub.symm
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right] at h'
    exact (smul_eq_zero.mp h').resolve_left (by norm_num)
  have hΔ_zero : ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3)
      (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (Θ : Skew3), spinObjDefect Υ Q Θ B D W = 0 := by
    intro B hB D W Q Θ
    obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
    let w3 : Fin 3 → ℝ := fun i ↦ (3 : ℝ) - (i : ℕ)
    let μseq : ℕ → Fin 3 → ℝ := fun n i ↦ principalEigenvalues B i + w3 i / ((n : ℝ) + 1)
    let Bseq : ℕ → Sym3 := fun n ↦ conjSym3 (U : Mat3) (diagSym3 (μseq n))
    have hBseq_pos : ∀ n, Bseq n ∈ SymPosDef3 := fun n ↦ by
      rw [conjSym3_mem_symPosDef3_iff, diagSym3_mem_symPosDef3_iff]; intro i
      have hw : 0 < w3 i := by fin_cases i <;> norm_num [w3]
      linarith [principalEigenvalues_pos_of_mem_symPosDef3 hB i,
        div_pos hw (by positivity : (0 : ℝ) < n + 1)]
    have hΔ_seq : ∀ n, spinObjDefect Υ Q Θ (Bseq n) D W = 0 := fun n ↦ by
      have hsanti : StrictAnti (μseq n) := fun i j hij ↦ by
        have hlt_w : w3 j < w3 i := by
          dsimp only [w3]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
        linarith [antitone_principalEigenvalues B hij.le,
          div_lt_div_of_pos_right hlt_w (by positivity : (0 : ℝ) < n + 1)]
      have hΔn_skew : (spinObjDefect Υ Q Θ (Bseq n) D W)ᵀ = -spinObjDefect Υ Q Θ (Bseq n) D W := by
        dsimp only [spinObjDefect]
        rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, skew3_coe_transpose,
          skew3_coe_transpose, skew3_coe_transpose]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
      have hQU : (conjSym3 (Q : Mat3) (Bseq n) : Mat3) =
          ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) * Matrix.diagonal (μseq n) *
            ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ := by
        simp only [Bseq, coe_conjSym3, coe_diagSym3, Submonoid.coe_mul, Matrix.transpose_mul,
          Matrix.mul_assoc]
      have hcomm_n := hcomm_all (Bseq n) (hBseq_pos n) D W Q Θ; rw [hQU] at hcomm_n
      exact skew_eq_zero_of_commute_distinct_eigenvalues hsanti.injective hΔn_skew hcomm_n
    have hμ_tendsto : Filter.Tendsto μseq Filter.atTop (nhds (principalEigenvalues B)) := by
      rw [tendsto_pi_nhds]; intro i
      simpa only [μseq, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    have hconj_cont (M : Mat3) : Continuous (conjSym3 M) := by
      have hfun : conjSym3 M = fun X : Sym3 ↦ symPartCLM (M * (X : Mat3) * Mᵀ) :=
        funext fun X ↦ Subtype.ext <| by
          rw [symPartCLM_apply, coe_symPartSym3, coe_conjSym3]
          exact (Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_conj_mat3 M X)).symm
      rw [hfun]; exact symPartCLM.continuous.comp
        ((continuous_const.mul (continuous_subtype_val (p := fun X : Mat3 ↦ IsSelfAdjoint X))).mul
          continuous_const)
    have hdiag_sym_cont : Continuous diagSym3 := by
      have hfun : diagSym3 = fun v : Fin 3 → ℝ ↦ symPartCLM (Matrix.diagonal v) :=
        funext fun v ↦ Subtype.ext <| by
          rw [symPartCLM_apply, coe_symPartSym3, coe_diagSym3]
          exact (Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_diagonal v)).symm
      rw [hfun]; refine symPartCLM.continuous.comp (continuous_matrix fun i j ↦ ?_)
      by_cases hij : i = j
      · subst hij; simpa only [Matrix.diagonal_apply_eq] using continuous_apply i
      · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const
    have hBseq_tendsto : Filter.Tendsto Bseq Filter.atTop (nhds B) := by
      have ht := (hconj_cont (U : Mat3)).continuousAt.tendsto.comp
        (hdiag_sym_cont.continuousAt.tendsto.comp hμ_tendsto)
      rwa [Function.comp_def, Function.comp_def, ← hBU] at ht
    have hQBseq_tendsto := (hconj_cont (Q : Mat3)).continuousAt.tendsto.comp hBseq_tendsto
    have hBstar_pos := (conjSym3_mem_symPosDef3_iff Q B).mpr hB
    have hQBseq_mem := fun n ↦ (conjSym3_mem_symPosDef3_iff Q (Bseq n)).mpr (hBseq_pos n)
    have ht1 : Filter.Tendsto
        (fun n ↦ (Υ (conjSym3 (Q : Mat3) (Bseq n)) (conjSym3 (Q : Mat3) D)
          (spinFrameTransform Q Θ W) : Mat3))
        Filter.atTop
        (nhds (Υ (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D)
          (spinFrameTransform Q Θ W) : Mat3)) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (((hcont (conjSym3 (Q : Mat3) D) (spinFrameTransform Q Θ W)).continuousWithinAt
          hBstar_pos).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hQBseq_tendsto (Filter.Eventually.of_forall hQBseq_mem)))
    have ht2 : Filter.Tendsto (fun n ↦ (Υ (Bseq n) D W : Mat3)) Filter.atTop
        (nhds (Υ B D W : Mat3)) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (((hcont D W).continuousWithinAt hB).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hBseq_tendsto (Filter.Eventually.of_forall hBseq_pos)))
    have htΔ : Filter.Tendsto (fun n ↦ spinObjDefect Υ Q Θ (Bseq n) D W) Filter.atTop
        (nhds (spinObjDefect Υ Q Θ B D W)) :=
      ht1.sub ((tendsto_const_nhds (x := (Θ : Mat3))).add
        (((tendsto_const_nhds (x := (Q : Mat3))).mul ht2).mul
          (tendsto_const_nhds (x := (Q : Mat3)ᵀ))))
    exact tendsto_nhds_unique htΔ (by simpa only [hΔ_seq] using tendsto_const_nhds)
  refine ⟨fun B D ↦ Υ B D 0, fun Q B hB D ↦ ?_, fun D ↦ hcont D 0, fun B hB D W ↦ Subtype.ext ?_⟩
  · have h0 := hΔ_zero B hB D 0 Q 0; dsimp only [spinObjDefect] at h0
    rw [show spinFrameTransform Q 0 0 = 0 from Subtype.ext (by simp [coe_spinFrameTransform]),
      AddSubgroup.coe_zero, zero_add] at h0
    exact sub_eq_zero.mp h0
  · have h1 := hΔ_zero B hB D 0 1 W; dsimp only [spinObjDefect] at h1
    rw [show conjSym3 ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) B = B from
          Subtype.ext (by simp [coe_conjSym3]),
        show conjSym3 ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) D = D from
          Subtype.ext (by simp [coe_conjSym3]),
        show spinFrameTransform 1 W 0 = W from Subtype.ext (by simp [coe_spinFrameTransform])] at h1
    simp only [Submonoid.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h1
    rw [AddSubgroup.coe_add]; exact sub_eq_zero.mp h1

/-- Uniqueness of the relative spin `Υ̃(B, D) = Υ(B, D, 0)` on `SymPosDef3` in `Υ = W + Υ̃`. -/
theorem eq_eval_zero_of_add_relativeSpin {Υ : Sym3 → Sym3 → Skew3 → Skew3}
    {Υtilde : Sym3 → Sym3 → Skew3}
    (hadd : ∀ B ∈ SymPosDef3, ∀ (D : Sym3) (W : Skew3), Υ B D W = W + Υtilde B D)
    {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) : Υtilde B D = Υ B D 0 := by
  simpa only [zero_add] using (hadd B hB D 0).symm

end Papers.arxiv_2409_19707
