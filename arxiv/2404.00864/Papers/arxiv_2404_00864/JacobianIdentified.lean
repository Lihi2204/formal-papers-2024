module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2404_00864.ScoreHessian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2404_00864.IdentificationPolar
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.PosDef

/-!
# Jacobian for the Identified Scale Matrix and Chain-Rule Identities

Formalizes $\Xi(\tilde{\Xi}) = \tilde{\Xi} P(\tilde{\Xi})$, its Kronecker Jacobian
$M_{\tilde{\Xi}}$, $M_\Xi M_\Xi^+ = \Pi_{\mathrm{sym}}$ via `Matrix.pinv`, and identified score,
Hessian, and Fisher-congruence identities (`arXiv:2404.00864v1`, Sec. 6.2.1 and App. C)
under standard Lean axioms.

## Main declarations
* `polarOrthogonalizer`, `identifiedBlockP`, `identifiedXiMap`: polar map and invariances.
* `polarOrthogonalizerTransposeJacobian`, `identifiedPiSubBlock`, `identifiedGammaBlock`,
  `identifiedJacobianMatrix`, `hasFDerivAt_identifiedXiMap`, `vec_identifiedXiFDerivCLM_eq`.
* `xiDiagSymmSubspace`, `xiDiagSymmProjMatrix`, `identifiedJacobianMatrix_mul_pinv`,
  `scoreXi_identified_eq`, `hessXiMu_identified_eq`, `hessXiNuMatrix_identified_eq`,
  `hasFDerivWithinAt_identifiedScoreXi`, `hessXiXi_sum_identified_of_sum_scoreXi_eq_zero`,
  `hasFDerivAt_mulVec_kronecker`, `identified_congruence_of_jacobian_invariant`.

## Source correspondence
* Section 6.2.1 (`lem:JacobianMatrix`, `eq:HessXi`, `Convolt.tex` lines 1065–1113, 1150–1157) and
  Appendix C (`Convolt.tex` lines 2602–2682) of `arXiv:2404.00864v1`.

## Formalization notes
* `eq:HessXi` (`Convolt.tex` line 1099): $(\nabla_{\tilde{\Xi}}' \otimes I_n)$ uses $I_n$ instead
  of $I_{n^2}$ (`hasFDerivAt_mulVec_kronecker` uses $I_p$, $p = n^2$).
* `eq:HessXi` (`Convolt.tex` line 1101): $\nabla_{\tilde{\Xi}\nu\mu'}$ has an extraneous $\nu$ for
  $\nabla_{\tilde{\Xi}\mu'}$ (`hessXiMu_identified_eq`).
-/

public section
noncomputable section
open Filter Set Topology
open scoped BigOperators ContDiff Kronecker Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2404_00864
/-! ### 1. Single-Block Polar Orthogonalizer and Kronecker Preliminaries -/
section PolarSingle
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- Polar orthogonalizer $P(D) = D^{\top} (D D^{\top})^{-1/2}$ of a square real matrix `D`. -/
def polarOrthogonalizer (D : Matrix m m ℝ) : Matrix m m ℝ :=
  Dᵀ * Matrix.posSemidefRpow (-1 / 2) (D * Dᵀ)
omit [DecidableEq m] in
private lemma posSemidef_mul_transpose (D : Matrix m m ℝ) : (D * Dᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose D
/-- Unconditional polar identity $D P(D) = (D D^{\top})^{1/2}$ for every square matrix `D`. -/
theorem mul_polarOrthogonalizer_eq (D : Matrix m m ℝ) :
    D * polarOrthogonalizer D = Matrix.posSemidefRpow (1 / 2) (D * Dᵀ) := by
  have hS := posSemidef_mul_transpose D; rw [polarOrthogonalizer, ← Matrix.mul_assoc]
  conv_lhs => lhs; rw [← Matrix.posSemidefRpow_one hS.isHermitian]
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS]; ring_nf
theorem isSymm_mul_polarOrthogonalizer (D : Matrix m m ℝ) : (D * polarOrthogonalizer D).IsSymm :=
  mul_polarOrthogonalizer_eq D ▸ Matrix.isSymm_posSemidefRpow (1 / 2) (D * Dᵀ)
theorem transpose_polarOrthogonalizer_mul_self {D : Matrix m m ℝ} (hD : D.det ≠ 0) :
    (polarOrthogonalizer D)ᵀ * polarOrthogonalizer D = 1 :=
  (orthogonalizer_posDef_of_det_ne_zero hD).1
theorem polarOrthogonalizer_mul_transpose_self {D : Matrix m m ℝ} (hD : D.det ≠ 0) :
    polarOrthogonalizer D * (polarOrthogonalizer D)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl m)).mp (transpose_polarOrthogonalizer_mul_self hD)
theorem posDef_mul_polarOrthogonalizer {D : Matrix m m ℝ} (hD : D.det ≠ 0) :
    (D * polarOrthogonalizer D).PosDef := (orthogonalizer_posDef_of_det_ne_zero hD).2.2
/-- If `D` is symmetric positive definite, then `polarOrthogonalizer D = 1`. -/
theorem polarOrthogonalizer_eq_one_of_posDef {D : Matrix m m ℝ} (hD : D.PosDef) :
    polarOrthogonalizer D = 1 :=
  (eq_of_posDef_mul_orthogonal (transpose_polarOrthogonalizer_mul_self hD.det_pos.ne') hD
    (posDef_mul_polarOrthogonalizer hD.det_pos.ne')).2
end PolarSingle
section JacobianSingle
private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    NormedCLM (Matrix m n ℝ) ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (M : Matrix m n ℝ) : matrixEntryCLM i j M = M i j := by rfl
private def piToMatrixCLM (m n : Type*) [Fintype m] [Fintype n] :
    NormedCLM (m → n → ℝ) (Matrix m n ℝ) := LinearMap.toContinuousLinearMap
  { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma contDiff_matrix_entry {m n : Type*} [Fintype m] [Fintype n] {k : ℕ∞ω}
    (i : m) (j : n) : ContDiff ℝ k (fun M : Matrix m n ℝ ↦ M i j) := (matrixEntryCLM i j).contDiff
private lemma contDiffOn_matrix_of_entries {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n] {F : E → Matrix m n ℝ} {U : Set E} {k : ℕ∞ω}
    (h : ∀ i j, ContDiffOn ℝ k (fun x ↦ F x i j) U) : ContDiffOn ℝ k F U :=
  ((piToMatrixCLM m n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ h i j)).congr fun _ _ ↦ rfl
private lemma isOpen_det_ne_zero (m : Type*) [Fintype m] [DecidableEq m] :
    IsOpen {D : Matrix m m ℝ | D.det ≠ 0} := isOpen_compl_singleton.preimage
  (ContDiff.matrix_det (n := ∞) (fun i j ↦ contDiff_matrix_entry i j)).continuous
private lemma posDef_kroneckerSum {m : Type*} [Finite m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : (Matrix.kroneckerSum R R).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m; refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hR.isHermitian.kroneckerSum hR.isHermitian, fun {w} hw ↦ ?_⟩
  simp only [star_trivial]; let X := (Matrix.vecLinearEquiv ℝ m m).symm w
  have hXvec : X.vec = w := by
    simpa only [Matrix.coe_vecLinearEquiv] using (Matrix.vecLinearEquiv ℝ m m).apply_symm_apply w
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h0; exact hw (by rw [← hXvec, Matrix.ext h0]; rfl)
  have htr (Y : Matrix m m ℝ) :
      (Yᵀ * (R * Y)).trace = ∑ j : m, (fun i ↦ Y i j) ⬝ᵥ (R *ᵥ fun i ↦ Y i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec]
  rw [← hXvec, ← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, Matrix.vec_dotProduct_vec,
    Matrix.mul_add, Matrix.trace_add, htr X]
  have h2 : (Xᵀ * (X * Rᵀ)).trace = ((Xᵀ)ᵀ * (R * Xᵀ)).trace := by
    rw [Matrix.transpose_transpose, hR.isHermitian.isSymm.eq, Matrix.trace_mul_comm Xᵀ (X * R),
      Matrix.mul_assoc]
  rw [h2, htr Xᵀ]; have hcol : (fun i ↦ X i j₀) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun _ _ ↦ hR.posSemidef.dotProduct_mulVec_nonneg _) ⟨j₀, Finset.mem_univ _,
      by simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hcol⟩)
    (Finset.sum_nonneg fun _ _ ↦ hR.posSemidef.dotProduct_mulVec_nonneg _)
/-- Invertibility of $I \otimes D + (D P(D)) \otimes P(D)^{\top}$ when $\det(D) \ne 0$. -/
theorem isUnit_polarLyapunovMatrix {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix m m ℝ}
    (hD : D.det ≠ 0) : IsUnit ((1 : Matrix m m ℝ) ⊗ₖ D +
      (D * polarOrthogonalizer D) ⊗ₖ (polarOrthogonalizer D)ᵀ) := by
  set P := polarOrthogonalizer D; set R := D * P; set L := (1 : Matrix m m ℝ) ⊗ₖ D + R ⊗ₖ Pᵀ
  have hP1 := transpose_polarOrthogonalizer_mul_self hD
  have hLP : L * ((1 : Matrix m m ℝ) ⊗ₖ P) = Matrix.kroneckerSum R R := by
    dsimp only [L, R]; rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hP1, Matrix.kroneckerSum_def,
      add_comm]
  have hKS : IsUnit (Matrix.kroneckerSum R R) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (posDef_kroneckerSum (posDef_mul_polarOrthogonalizer hD)).det_pos.ne'.isUnit
  have hL_eq : L = Matrix.kroneckerSum R R * ((1 : Matrix m m ℝ) ⊗ₖ Pᵀ) := by
    rw [← hLP, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      polarOrthogonalizer_mul_transpose_self hD, Matrix.one_kronecker_one, Matrix.mul_one]
  exact hL_eq ▸ hKS.mul (IsUnit.of_mul_eq_one ((1 : Matrix m m ℝ) ⊗ₖ P) (by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hP1, Matrix.one_kronecker_one]))
/-- Kronecker Jacobian of `polarOrthogonalizer` in transposed `vec` coordinates. -/
def polarOrthogonalizerTransposeJacobian {m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℝ) : Matrix (m × m) (m × m) ℝ :=
  let P := polarOrthogonalizer D; let R := D * P; let K := Matrix.kroneckerComm ℝ m m
  let I1 := (1 : Matrix m m ℝ); let I2 := (1 : Matrix (m × m) (m × m) ℝ)
  K * (R⁻¹ ⊗ₖ I1) * (I2 - (I1 ⊗ₖ D + R ⊗ₖ Pᵀ)⁻¹ * (I2 + K) * (I1 ⊗ₖ D))
/-- $C^\infty$ smoothness of `polarOrthogonalizer` on `{D | D.det ≠ 0}`. -/
theorem contDiffOn_polarOrthogonalizer (m : Type*) [Fintype m] [DecidableEq m] :
    ContDiffOn ℝ ∞ (polarOrthogonalizer : Matrix m m ℝ → Matrix m m ℝ) {D | D.det ≠ 0} := by
  have hgram (i j : m) :
      ContDiffOn ℝ ∞ (fun D : Matrix m m ℝ ↦ (D * Dᵀ) i j) {D | D.det ≠ 0} := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact (ContDiff.sum fun r _ ↦
      (contDiff_matrix_entry i r).mul (contDiff_matrix_entry j r)).contDiffOn
  have hpd : ∀ D ∈ ({D : Matrix m m ℝ | D.det ≠ 0} : Set (Matrix m m ℝ)), (D * Dᵀ).PosDef :=
    fun D hD ↦ (posSemidef_mul_transpose D).posDef_iff_det_ne_zero.mpr
      (by rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hD hD)
  refine contDiffOn_matrix_of_entries fun i j ↦ ?_
  simp only [polarOrthogonalizer, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun r _ ↦ (contDiff_matrix_entry r i).contDiffOn.mul
    (Matrix.contDiffOn_posSemidefRpow_apply_of_posDef (-1 / 2) hgram hpd r j)
/-- Continuous linear map representing the Fréchet derivative of `polarOrthogonalizer` at `D`. -/
def polarOrthogonalizerCLM {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    NormedCLM (Matrix m m ℝ) (Matrix m m ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun H ↦ ((Matrix.vecLinearEquiv ℝ m m).symm
      (polarOrthogonalizerTransposeJacobian D *ᵥ Matrix.vecLinearEquiv ℝ m m Hᵀ))ᵀ
    map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add]
    map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
@[simp] theorem vec_transpose_polarOrthogonalizerCLM {m : Type*} [Fintype m] [DecidableEq m]
    (D H : Matrix m m ℝ) : Matrix.vecLinearEquiv ℝ m m (polarOrthogonalizerCLM D H)ᵀ =
      polarOrthogonalizerTransposeJacobian D *ᵥ Matrix.vecLinearEquiv ℝ m m Hᵀ := by
  simp [polarOrthogonalizerCLM]
private def transposeMatCLM (m n : Type*) [Fintype m] [Fintype n] :
    NormedCLM (Matrix m n ℝ) (Matrix n m ℝ) := LinearMap.toContinuousLinearMap
  { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Exact Fréchet derivative of `polarOrthogonalizer` at any nonsingular matrix `D`. -/
theorem hasFDerivAt_polarOrthogonalizer {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix m m ℝ}
    (hD : D.det ≠ 0) : HasFDerivAt polarOrthogonalizer (polarOrthogonalizerCLM D) D := by
  have hmem : {X : Matrix m m ℝ | X.det ≠ 0} ∈ 𝓝 D := (isOpen_det_ne_zero m).mem_nhds hD
  have hd : HasFDerivAt polarOrthogonalizer (fderiv ℝ polarOrthogonalizer D) D :=
    (((contDiffOn_polarOrthogonalizer m).contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  set P := polarOrthogonalizer D; set R := D * P; set dP := fderiv ℝ polarOrthogonalizer D H
  have hPt := (transposeMatCLM m m).hasFDerivAt.comp D hd
  have horth_d := ((hPt.mul' hd).congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun _ hX ↦
    (transpose_polarOrthogonalizer_mul_self hX).symm)).unique (hasFDerivAt_const 1 D)
  have hskew : dPᵀ * P + Pᵀ * dP = 0 := by rw [add_comm]; exact congrArg (fun f ↦ f H) horth_d
  have hsym_ev : (fun _ : Matrix m m ℝ ↦ (0 : Matrix m m ℝ)) =ᶠ[𝓝 D]
      fun X ↦ X * polarOrthogonalizer X - (polarOrthogonalizer X)ᵀ * Xᵀ :=
    Filter.Eventually.of_forall fun X ↦ by
      rw [eq_comm, sub_eq_zero]
      simpa only [Matrix.transpose_mul] using (isSymm_mul_polarOrthogonalizer X).eq.symm
  have hsym_d := (((hasFDerivAt_id D).mul' hd).sub
    (hPt.mul' (transposeMatCLM m m).hasFDerivAt)).congr_of_eventuallyEq hsym_ev |>.unique
      (hasFDerivAt_const 0 D)
  have hlyap0 : D * dP + H * P - (Pᵀ * Hᵀ + dPᵀ * Dᵀ) = 0 := congrArg (fun f ↦ f H) hsym_d
  have hP2 : P * Pᵀ = 1 := polarOrthogonalizer_mul_transpose_self hD
  have hRsym : Rᵀ = R := (isSymm_mul_polarOrthogonalizer D).eq
  have hPtDt : Pᵀ * Dᵀ = R := by rw [← Matrix.transpose_mul, hRsym]
  have hdPt : dPᵀ = -(Pᵀ * dP) * Pᵀ := by
    rw [← Matrix.mul_one dPᵀ, ← hP2, ← Matrix.mul_assoc dPᵀ, eq_neg_of_add_eq_zero_left hskew]
  have hlyap : D * dP + Pᵀ * dP * R = Pᵀ * Hᵀ - H * P := by
    have hsub := sub_eq_zero.mp hlyap0; rw [hdPt, Matrix.mul_assoc, hPtDt, Matrix.neg_mul] at hsub
    calc D * dP + Pᵀ * dP * R = (D * dP + H * P) - H * P + Pᵀ * dP * R := by abel
      _ = Pᵀ * Hᵀ - H * P := by rw [hsub]; abel
  set K := Matrix.kroneckerComm ℝ m m; set I1 := (1 : Matrix m m ℝ)
  set I2 := (1 : Matrix (m × m) (m × m) ℝ); set L := I1 ⊗ₖ D + R ⊗ₖ Pᵀ
  have hL_unit := (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_polarLyapunovMatrix hD)
  have hR_det : IsUnit R.det := (posDef_mul_polarOrthogonalizer hD).det_pos.ne'.isUnit
  have hL_act (Y : Matrix m m ℝ) : L *ᵥ Y.vec = (D * Y + Pᵀ * Y * R).vec := by
    dsimp only [L, I1]; rw [Matrix.add_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, hRsym, Matrix.vec_add]
  have hcomm_RL : (R ⊗ₖ I1) * L = L * (R ⊗ₖ I1) := by
    dsimp only [L, I1]; rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  have hRkr {A B : Matrix m m ℝ} (h : A * B = 1) : (A ⊗ₖ I1) * (B ⊗ₖ I1) = I2 := by
    rw [← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_kronecker_one]
  have hPR : P * R = Dᵀ := by rw [← hPtDt, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
  set M0 := (R⁻¹ ⊗ₖ I1) * (I2 - L⁻¹ * (I2 + K) * (I1 ⊗ₖ D))
  have hRL_eq : (R ⊗ₖ I1) *ᵥ (L *ᵥ (M0 *ᵥ Hᵀ.vec)) = (R ⊗ₖ I1) *ᵥ (L *ᵥ dP.vec) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm_RL, Matrix.mul_assoc L,
      ← Matrix.mul_assoc (R ⊗ₖ I1) (R⁻¹ ⊗ₖ I1), hRkr (R.mul_nonsing_inv hR_det), Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L,
      L.mul_nonsing_inv hL_unit, Matrix.one_mul, Matrix.sub_mulVec, hL_act Hᵀ, hL_act dP, hlyap,
      Matrix.kronecker_mulVec_vec, Matrix.one_mul, hRsym]
    have hIK : ((I2 + K) * (I1 ⊗ₖ D)) *ᵥ Hᵀ.vec = (D * Hᵀ + H * Dᵀ).vec := by
      rw [← Matrix.mulVec_mulVec, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
        Matrix.mul_one, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.kroneckerComm_mulVec_vec,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.vec_add]
    rw [hIK, ← Matrix.vec_sub]; congr 1; rw [Matrix.sub_mul, Matrix.mul_assoc H P R, hPR]; abel
  have hL_eq : L *ᵥ (M0 *ᵥ Hᵀ.vec) = L *ᵥ dP.vec := by
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRkr (R.nonsing_inv_mul hR_det), I2,
      Matrix.one_mul, Matrix.one_mulVec] using congrArg ((R⁻¹ ⊗ₖ I1) *ᵥ ·) hRL_eq
  have hdP_vec : dP.vec = M0 *ᵥ Hᵀ.vec := by
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, L.nonsing_inv_mul hL_unit,
      Matrix.one_mul, Matrix.one_mulVec] using congrArg (L⁻¹ *ᵥ ·) hL_eq.symm
  have hdPt_vec : dPᵀ.vec = polarOrthogonalizerTransposeJacobian D *ᵥ Hᵀ.vec := by
    rw [← Matrix.kroneckerComm_mulVec_vec, hdP_vec, Matrix.mulVec_mulVec,
      polarOrthogonalizerTransposeJacobian]; simp only [P, R, K, I1, I2, L, M0, Matrix.mul_assoc]
  have hv := vec_transpose_polarOrthogonalizerCLM D H; simp only [Matrix.coe_vecLinearEquiv] at hv
  exact Matrix.transpose_inj.mp (Matrix.vec_inj.mp (hdPt_vec.trans hv.symm))
end JacobianSingle

section MoorePenroseGeneral
/-- If `P` is symmetric with `P * M = M` and `M * P = P`, then `M * M.pinv = P`. -/
theorem mul_pinv_eq_of_proj {m : Type*} [Fintype m] {M P : Matrix m m ℝ}
    (hPsym : P.IsSymm) (hPM : P * M = M) (hMP : M * P = P) : M * M.pinv = P := by
  set Q := M * M.pinv; have hQsym : Qᵀ = Q := (Matrix.isHermitian_mul_pinv M).isSymm.eq
  have hPQ : P * Q = Q := by dsimp only [Q]; rw [← Matrix.mul_assoc, hPM]
  have hQP1 : Q * P = Q := by rw [← hQsym, ← hPsym.eq, ← Matrix.transpose_mul, hPQ]
  have hQP2 : Q * P = P := by
    dsimp only [Q]; rw [← hMP, ← Matrix.mul_assoc (M * M.pinv), Matrix.mul_pinv_mul_self]
  exact hQP1.symm.trans hQP2
/-- Congruence corollary: if `Mᵀ * S * M = S`, then `(M.pinv)ᵀ * S * M.pinv = P * S * P`. -/
theorem pinv_transpose_mul_mul_pinv_eq_of_proj {m : Type*} [Fintype m] {M P S : Matrix m m ℝ}
    (hPsym : P.IsSymm) (hPM : P * M = M) (hMP : M * P = P) (hS : Mᵀ * S * M = S) :
    (M.pinv)ᵀ * S * M.pinv = P * S * P := by
  have hMP_pinv := mul_pinv_eq_of_proj hPsym hPM hMP
  calc (M.pinv)ᵀ * S * M.pinv = ((M.pinv)ᵀ * Mᵀ) * S * (M * M.pinv) := by
        nth_rw 1 [← hS]; simp only [Matrix.mul_assoc]
    _ = P * S * P := by rw [← Matrix.transpose_mul, hMP_pinv, hPsym.eq]
/-- Matrix-vector Kronecker product rule for `x ↦ G x *ᵥ s x` with identity factor $I_p$. -/
theorem hasFDerivAt_mulVec_kronecker {E p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype p] [DecidableEq p] [Fintype q] {G : E → Matrix p q ℝ}
    {G' : NormedCLM E (Matrix p q ℝ)} {s : E → (q → ℝ)} {s' : E →L[ℝ] (q → ℝ)} {x₀ : E}
    (hG : HasFDerivAt G G' x₀) (hs : HasFDerivAt s s' x₀) :
    ∃ L : E →L[ℝ] (p → ℝ), HasFDerivAt (fun x ↦ G x *ᵥ s x) L x₀ ∧ ∀ h : E,
      (Matrix.replicateCol (Fin 1) (L h)).vec = (Matrix.replicateCol (Fin 1) (G x₀ *ᵥ s' h)).vec +
        (Matrix.replicateRow (Fin 1) (s x₀) ⊗ₖ (1 : Matrix p p ℝ)) *ᵥ
          Matrix.vecLinearEquiv ℝ p q (G' h) := by
  let termCLM (i : p) : E →L[ℝ] ℝ := ∑ j : q, (s x₀ j • (matrixEntryCLM i j).comp G' +
    G x₀ i j • (ContinuousLinearMap.proj (R := ℝ) j).comp s')
  have hd_coord (i : p) : HasFDerivAt (fun x ↦ (G x *ᵥ s x) i) (termCLM i) x₀ := by
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((matrixEntryCLM i j).hasFDerivAt.comp x₀ hG).mul
        ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x₀ hs)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
    · simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    · ext h; simp only [termCLM, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
        matrixEntryCLM_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  refine ⟨ContinuousLinearMap.pi termCLM, hasFDerivAt_pi.mpr hd_coord, fun h ↦ ?_⟩
  rw [Matrix.coe_vecLinearEquiv, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    Matrix.transpose_replicateRow]; ext ⟨_, i⟩
  simp only [Matrix.vec, Matrix.replicateCol_apply, Pi.add_apply, Matrix.mul_apply,
    ContinuousLinearMap.pi_apply, termCLM, FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    matrixEntryCLM_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (s x₀ j) (G' h i j)
end MoorePenroseGeneral

/-! ### 2. Identified Scale Map, Block-Diagonal Jacobian $M_{\tilde{\Xi}}$, and `eq:HessXi` -/

section IdentifiedBlocks
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ2" => Matrix (((k : κ) × ι k) × ((k : κ) × ι k))
  (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ
local notation "vecΞ" => Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k)
/-- Diagonal-block polar orthogonalizer
$P_{kk} = \tilde{\Xi}_{kk}' (\tilde{\Xi}_{kk} \tilde{\Xi}_{kk}')^{-1/2}$. -/
def identifiedBlockP (Ξtilde : MatΞ) (k : κ) : Matrix (ι k) (ι k) ℝ :=
  polarOrthogonalizer (subBlock Ξtilde k k)
/-- Canonical identified loading-matrix map $\Xi(\tilde{\Xi}) = \tilde{\Xi} P(\tilde{\Xi})$. -/
def identifiedXiMap (Ξtilde : MatΞ) : MatΞ :=
  Ξtilde * Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde)
private lemma blockDiagonal'_mul_eBlock (B : ∀ k, Matrix (ι k) (ι k) ℝ) (k : κ) :
    Matrix.blockDiagonal' B * eBlock (ι := ι) k = eBlock (ι := ι) k * B k := by
  ext ⟨j, i⟩ a; simp only [Matrix.mul_apply, eBlock_apply]; rw [Finset.sum_eq_single ⟨k, a⟩]
  · by_cases hjk : j = k
    · subst hjk; rw [Finset.sum_eq_single i]
      · simp [Matrix.blockDiagonal'_apply_eq]
      · intro b _ hbi
        simp [show (⟨j, i⟩ : Σι) ≠ ⟨j, b⟩ from fun h ↦ hbi (eq_of_heq (Sigma.mk.inj h).2).symm]
      · simp
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hjk,
        show ∀ b : ι k, (⟨j, i⟩ : Σι) ≠ ⟨k, b⟩ from fun _ h ↦ hjk (congrArg Sigma.fst h)]
  · intro _ _ hp; simp [hp]
  · simp
/-- Column-block identity $\Xi_k = \tilde{\Xi}_k P_{kk}$ under `identifiedXiMap`. -/
theorem colBlock_identifiedXiMap (Ξtilde : MatΞ) (k : κ) :
    colBlock (identifiedXiMap ι Ξtilde) k = colBlock Ξtilde k * identifiedBlockP ι Ξtilde k := by
  rw [colBlock_def, identifiedXiMap, Matrix.mul_assoc, blockDiagonal'_mul_eBlock,
    ← Matrix.mul_assoc, ← colBlock_def]
/-- Subblock identity $\Xi_{ik} = \tilde{\Xi}_{ik} P_{kk}$ under `identifiedXiMap`. -/
theorem subBlock_identifiedXiMap (Ξtilde : MatΞ) (i k : κ) :
    subBlock (identifiedXiMap ι Ξtilde) i k =
      subBlock Ξtilde i k * identifiedBlockP ι Ξtilde k := by
  ext a b; rw [subBlock_apply, ← colBlock_apply (identifiedXiMap ι Ξtilde) k ⟨i, a⟩ b,
    colBlock_identifiedXiMap, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [colBlock_apply, subBlock_apply]
theorem subBlock_identifiedXiMap_diag (Ξtilde : MatΞ) (k : κ) :
    subBlock (identifiedXiMap ι Ξtilde) k k =
      Matrix.posSemidefRpow (1 / 2) (subBlock Ξtilde k k * (subBlock Ξtilde k k)ᵀ) := by
  rw [subBlock_identifiedXiMap, identifiedBlockP, mul_polarOrthogonalizer_eq]
theorem isSymm_subBlock_identifiedXiMap (Ξtilde : MatΞ) (k : κ) :
    (subBlock (identifiedXiMap ι Ξtilde) k k).IsSymm :=
  subBlock_identifiedXiMap ι Ξtilde k k ▸ isSymm_mul_polarOrthogonalizer (subBlock Ξtilde k k)
theorem transpose_identifiedBlockP_mul_self {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) (k : κ) :
    (identifiedBlockP ι Ξtilde k)ᵀ * identifiedBlockP ι Ξtilde k = 1 :=
  transpose_polarOrthogonalizer_mul_self (hdet k)
theorem identifiedBlockP_mul_transpose_self {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) (k : κ) :
    identifiedBlockP ι Ξtilde k * (identifiedBlockP ι Ξtilde k)ᵀ = 1 :=
  polarOrthogonalizer_mul_transpose_self (hdet k)
private lemma blockDiagonal'_identifiedBlockP_mul_transpose {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) :
    Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde) *
      (Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde))ᵀ = 1 := by
  rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  exact congrArg Matrix.blockDiagonal' (funext (identifiedBlockP_mul_transpose_self ι hdet))
theorem posDef_subBlock_identifiedXiMap {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) (k : κ) :
    (subBlock (identifiedXiMap ι Ξtilde) k k).PosDef :=
  subBlock_identifiedXiMap ι Ξtilde k k ▸ posDef_mul_polarOrthogonalizer (hdet k)
/-- Gram preservation $\Xi(\tilde{\Xi}) \Xi(\tilde{\Xi})' = \tilde{\Xi} \tilde{\Xi}'$. -/
theorem identifiedXiMap_mul_transpose {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) :
    identifiedXiMap ι Ξtilde * (identifiedXiMap ι Ξtilde)ᵀ = Ξtilde * Ξtildeᵀ := by
  rw [identifiedXiMap, Matrix.transpose_mul, Matrix.mul_assoc Ξtilde,
    ← Matrix.mul_assoc (Matrix.blockDiagonal' _),
    blockDiagonal'_identifiedBlockP_mul_transpose ι hdet, Matrix.one_mul]
theorem identifiedBlockP_eq_one_of_posDef {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef)
    (k : κ) : identifiedBlockP ι Ξ k = 1 := polarOrthogonalizer_eq_one_of_posDef (hpd k)
/-- Fixed-point identity `identifiedXiMap ι Ξ = Ξ` when all `subBlock Ξ k k` are `PosDef`. -/
theorem identifiedXiMap_eq_self_of_posDef {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef) :
    identifiedXiMap ι Ξ = Ξ := by
  have h1 : identifiedBlockP ι Ξ = 1 := funext (identifiedBlockP_eq_one_of_posDef ι hpd)
  rw [identifiedXiMap, h1, Matrix.blockDiagonal'_one, Matrix.mul_one]
private lemma inv_identifiedXiMap {Ξtilde : MatΞ} (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) :
    (identifiedXiMap ι Ξtilde)⁻¹ =
      (Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde))ᵀ * Ξtilde⁻¹ := by
  rw [identifiedXiMap, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv (blockDiagonal'_identifiedBlockP_mul_transpose ι hdet)]
private lemma convTClusterResponse_identifiedXiMap (μ : EucΞ) {Ξtilde : MatΞ}
    (hdet : ∀ j, (subBlock Ξtilde j j).det ≠ 0) (k : κ) (y : EucΞ) :
    convTClusterResponse ι μ (identifiedXiMap ι Ξtilde) k y =
      (identifiedBlockP ι Ξtilde k)ᵀ.toEuclideanLin (convTClusterResponse ι μ Ξtilde k y) := by
  have hblock : (eBlock (ι := ι) k)ᵀ * (Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde))ᵀ =
      (identifiedBlockP ι Ξtilde k)ᵀ * (eBlock (ι := ι) k)ᵀ := by
    simpa only [Matrix.transpose_mul] using
      congrArg Matrix.transpose (blockDiagonal'_mul_eBlock ι (identifiedBlockP ι Ξtilde) k)
  rw [convTClusterResponse_def, convTClusterResponse_def, convTResponse_def, convTResponse_def,
    inv_identifiedXiMap ι hdet, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hblock, Matrix.mul_assoc]
private lemma norm_sq_orthogonal_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P * Pᵀ = 1) (v : EuclideanSpace ℝ m) :
    ‖Pᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_one,
    hP] using Matrix.inner_toEuclideanLin_toEuclideanLin Pᵀ (1 : Matrix m m ℝ) v
/-- Log-likelihood invariance under `identifiedXiMap ι` when $\det(\tilde{\Xi}_{kk}) \ne 0$. -/
theorem convTLogLik_identifiedXiMap (μ : EucΞ) {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) (ν : κ → ℝ) (y : EucΞ) :
    convTLogLik ι μ (identifiedXiMap ι Ξtilde) ν y = convTLogLik ι μ Ξtilde ν y := by
  rw [convTLogLik_def, convTLogLik_def, identifiedXiMap_mul_transpose ι hdet]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [convTClusterResponse_identifiedXiMap ι μ hdet k y,
      norm_sq_orthogonal_toEuclideanLin (identifiedBlockP_mul_transpose_self ι hdet k)]
/-- Location-score invariance under `identifiedXiMap ι` when $\det(\tilde{\Xi}_{kk}) \ne 0$. -/
theorem scoreMu_identifiedXiMap (μ : EucΞ) {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) (ν : κ → ℝ) (y : EucΞ) :
    scoreMu ι μ (identifiedXiMap ι Ξtilde) ν y = scoreMu ι μ Ξtilde ν y := by
  rw [scoreMu_def, scoreMu_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
  have hXk := convTClusterResponse_identifiedXiMap ι μ hdet k y
  have hW : convTWeight ι (ν k) (convTClusterResponse ι μ (identifiedXiMap ι Ξtilde) k y) =
      convTWeight ι (ν k) (convTClusterResponse ι μ Ξtilde k y) := by
    rw [convTWeight_def, convTWeight_def, hXk,
      norm_sq_orthogonal_toEuclideanLin (identifiedBlockP_mul_transpose_self ι hdet k)]
  rw [hW, hXk, inv_identifiedXiMap ι hdet, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, blockDiagonal'_mul_eBlock]; congr 1
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc, Matrix.mul_assoc,
    identifiedBlockP_mul_transpose_self ι hdet k, Matrix.mul_one]
/-- Degrees-of-freedom score invariance under `identifiedXiMap ι`. -/
theorem scoreNu_identifiedXiMap (μ : EucΞ) {Ξtilde : MatΞ}
    (hdet : ∀ j, (subBlock Ξtilde j j).det ≠ 0) (ν : κ → ℝ) (y : EucΞ) (k : κ) :
    scoreNu ι μ (identifiedXiMap ι Ξtilde) ν y k = scoreNu ι μ Ξtilde ν y k := by
  rw [scoreNu_def, scoreNu_def]; dsimp only
  rw [convTWeight_def, convTWeight_def, convTClusterResponse_identifiedXiMap ι μ hdet k y,
    norm_sq_orthogonal_toEuclideanLin (identifiedBlockP_mul_transpose_self ι hdet k)]
@[simp] theorem subBlock_add (A B : MatΞ) (i j : κ) :
    subBlock (A + B) i j = subBlock A i j + subBlock B i j := by ext; simp
@[simp] theorem subBlock_smul (c : ℝ) (A : MatΞ) (i j : κ) :
    subBlock (c • A) i j = c • subBlock A i j := by ext; simp
/-- Submatrix $\Pi^{(k)}_{ij}$ of the $k$-th column-block Jacobian. -/
def identifiedPiSubBlock (Ξtilde : MatΞ) (k i j : κ) : Matrix (ι i × ι k) (ι j × ι k) ℝ :=
  (if hij : i = j then ((1 : Matrix (ι i) (ι i) ℝ) ⊗ₖ (identifiedBlockP ι Ξtilde k)ᵀ).submatrix id
      (Equiv.prodCongr (Equiv.cast (congrArg ι hij.symm)) (Equiv.refl (ι k))) else 0) +
  (if hjk : j = k then ((subBlock Ξtilde i k ⊗ₖ (1 : Matrix (ι k) (ι k) ℝ)) *
      polarOrthogonalizerTransposeJacobian (subBlock Ξtilde k k)).submatrix id
      (Equiv.prodCongr (Equiv.cast (congrArg ι hjk)) (Equiv.refl (ι k))) else 0)
theorem identifiedPiSubBlock_ne_ne (Ξtilde : MatΞ) {k i j : κ} (hij : i ≠ j) (hjk : j ≠ k) :
    identifiedPiSubBlock ι Ξtilde k i j = 0 := by simp [identifiedPiSubBlock, hij, hjk]
theorem identifiedPiSubBlock_eq_ne (Ξtilde : MatΞ) {k i : κ} (hik : i ≠ k) :
    identifiedPiSubBlock ι Ξtilde k i i = (1 : Matrix (ι i) (ι i) ℝ) ⊗ₖ
      (identifiedBlockP ι Ξtilde k)ᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; simp [identifiedPiSubBlock, hik]
theorem identifiedPiSubBlock_ne_eq (Ξtilde : MatΞ) {k i : κ} (hik : i ≠ k) :
    identifiedPiSubBlock ι Ξtilde k i k = (subBlock Ξtilde i k ⊗ₖ (1 : Matrix (ι k) (ι k) ℝ)) *
      polarOrthogonalizerTransposeJacobian (subBlock Ξtilde k k) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [identifiedPiSubBlock, hik]
theorem identifiedPiSubBlock_eq_eq (Ξtilde : MatΞ) (k : κ) : identifiedPiSubBlock ι Ξtilde k k k =
    ((1 : Matrix (ι k) (ι k) ℝ) ⊗ₖ (identifiedBlockP ι Ξtilde k)ᵀ) +
      (subBlock Ξtilde k k ⊗ₖ (1 : Matrix (ι k) (ι k) ℝ)) *
        polarOrthogonalizerTransposeJacobian (subBlock Ξtilde k k) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [identifiedPiSubBlock]
/-- Assembled $n n_k \times n n_k$ matrix $\Pi^{(k)} = (\Pi^{(k)}_{ij})_{i,j \in \kappa}$. -/
def identifiedPiMatrix (Ξtilde : MatΞ) (k : κ) : Matrix (Σι × ι k) (Σι × ι k) ℝ := Matrix.of
  fun ⟨⟨i, a₁⟩, b₁⟩ ⟨⟨j, a₂⟩, b₂⟩ ↦ identifiedPiSubBlock ι Ξtilde k i j (a₁, b₁) (a₂, b₂)
/-- Diagonal Jacobian block $\Gamma_{kk} = K_{n_k, n} \Pi^{(k)} K_{n, n_k}$. -/
def identifiedGammaBlock (Ξtilde : MatΞ) (k : κ) : Matrix (ι k × Σι) (ι k × Σι) ℝ :=
  Matrix.kroneckerComm ℝ (ι k) Σι * identifiedPiMatrix ι Ξtilde k *
    Matrix.kroneckerComm ℝ Σι (ι k)
omit [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] in
/-- Canonical column-block reindexing equivalence between `Σ k, (ι k × Σι)` and `Σι × Σι`. -/
def vecColBlockEquiv : ((k : κ) × (ι k × Σι)) ≃ (Σι × Σι) :=
  ⟨fun x ↦ (⟨x.1, x.2.1⟩, x.2.2), fun y ↦ ⟨y.1.1, (y.1.2, y.2)⟩,
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
/-- Full $n^2 \times n^2$ Jacobian matrix $M_{\tilde{\Xi}}$ in `vec` coordinates. -/
def identifiedJacobianMatrix (Ξtilde : MatΞ) : Matrix (Σι × Σι) (Σι × Σι) ℝ :=
  (Matrix.blockDiagonal' (identifiedGammaBlock ι Ξtilde)).reindex
    (vecColBlockEquiv ι) (vecColBlockEquiv ι)
local notation "MΞ" => identifiedJacobianMatrix ι
private def subBlockCLM (i j : κ) : NormedCLM MatΞ (Matrix (ι i) (ι j) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ subBlock M i j, map_add' := fun A B ↦ subBlock_add ι A B i j,
      map_smul' := fun c A ↦ by rw [subBlock_smul, RingHom.id_apply] }
omit [∀ k, DecidableEq (ι k)] in
private def blockDiagonal'CLM : NormedCLM (∀ k : κ, Matrix (ι k) (ι k) ℝ) MatΞ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.blockDiagonal', map_add' := Matrix.blockDiagonal'_add,
      map_smul' := fun c M ↦ by rw [Matrix.blockDiagonal'_smul, RingHom.id_apply] }
/-- Continuous linear map for the Fréchet derivative of `identifiedXiMap ι` at `Ξtilde`. -/
def identifiedXiFDerivCLM (Ξtilde : MatΞ) : NormedCLM MatΞ MatΞ := LinearMap.toContinuousLinearMap
  { toFun := fun H ↦ H * Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde) +
      Ξtilde * Matrix.blockDiagonal' fun k ↦
        polarOrthogonalizerCLM (subBlock Ξtilde k k) (subBlock H k k)
    map_add' := fun _ _ ↦ by
      simp only [subBlock_add, map_add, ← Pi.add_def, Matrix.add_mul, Matrix.blockDiagonal'_add,
        Matrix.mul_add]; abel
    map_smul' := fun _ _ ↦ by
      simp only [subBlock_smul, map_smul, ← Pi.smul_def, Matrix.smul_mul,
        Matrix.blockDiagonal'_smul, Matrix.mul_smul, smul_add, RingHom.id_apply] }
@[simp] theorem identifiedXiFDerivCLM_apply (Ξtilde H : MatΞ) :
    identifiedXiFDerivCLM ι Ξtilde H = H * Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde) +
      Ξtilde * Matrix.blockDiagonal' fun k ↦
        polarOrthogonalizerCLM (subBlock Ξtilde k k) (subBlock H k k) := by rfl
/-- $C^\infty$ smoothness of `identifiedXiMap ι` when all $\det(\tilde{\Xi}_{kk}) \ne 0$. -/
theorem contDiffOn_identifiedXiMap :
    ContDiffOn ℝ ∞ (identifiedXiMap ι) {Ξtilde : MatΞ | ∀ k, (subBlock Ξtilde k k).det ≠ 0} := by
  set U := {Ξtilde : MatΞ | ∀ k, (subBlock Ξtilde k k).det ≠ 0}
  have hP (k : κ) : ContDiffOn ℝ ∞ (fun Ξtilde ↦ identifiedBlockP ι Ξtilde k) U :=
    (contDiffOn_polarOrthogonalizer (ι k)).comp (subBlockCLM ι k k).contDiff.contDiffOn
      fun Ξtilde hΞ ↦ hΞ k
  refine contDiffOn_matrix_of_entries fun p q ↦ ?_
  have hent (Ξtilde : MatΞ) : identifiedXiMap ι Ξtilde p q = ∑ r : ι q.1,
      Ξtilde p (Sigma.mk q.1 r) * identifiedBlockP ι Ξtilde q.1 r q.2 := by
    rcases q with ⟨j₂, a₂⟩; rw [← colBlock_apply (identifiedXiMap ι Ξtilde) j₂ p a₂,
      colBlock_identifiedXiMap, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [colBlock_apply]
  refine (ContDiffOn.sum fun r _ ↦ (contDiff_matrix_entry p (Sigma.mk q.1 r)).contDiffOn.mul
    ((contDiff_matrix_entry r q.2).contDiffOn.comp (hP q.1) (mapsTo_univ _ _))).congr
      fun Ξtilde _ ↦ hent Ξtilde
/-- Fréchet derivative of `identifiedXiMap ι` when all $\det(\tilde{\Xi}_{kk}) \ne 0$. -/
theorem hasFDerivAt_identifiedXiMap {Ξtilde : MatΞ} (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) :
    HasFDerivAt (identifiedXiMap ι) (identifiedXiFDerivCLM ι Ξtilde) Ξtilde := by
  have hpi := hasFDerivAt_pi.mpr fun k : κ ↦
    (hasFDerivAt_polarOrthogonalizer (hdet k)).comp Ξtilde (subBlockCLM ι k k).hasFDerivAt
  refine ((hasFDerivAt_id Ξtilde).mul' ((blockDiagonal'CLM ι).hasFDerivAt.comp Ξtilde
    hpi)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  exact (add_comm _ _ : Ξtilde * Matrix.blockDiagonal' (fun k ↦
    polarOrthogonalizerCLM (subBlock Ξtilde k k) (subBlock H k k)) +
    H * Matrix.blockDiagonal' (identifiedBlockP ι Ξtilde) = _)
private lemma sum_submatrix_colBlock_vec {i r j k : κ} (A : Matrix (ι i × ι k) (ι r × ι k) ℝ)
    (hrj : r = j) (H : MatΞ) (b₁ : ι i) (a₁ : ι k) : (∑ b₂ : ι j, ∑ a₂ : ι k, A.submatrix id
      (Equiv.prodCongr (Equiv.cast (congrArg ι hrj.symm)) (Equiv.refl (ι k))) (b₁, a₁) (b₂, a₂) *
      (colBlock H k)ᵀ.vec (⟨j, b₂⟩, a₂)) = (A *ᵥ (subBlock H r k)ᵀ.vec) (b₁, a₁) := by
  subst hrj; simp only [Matrix.submatrix_apply, id_eq, Equiv.prodCongr_apply, Equiv.cast_refl,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.vec]
/-- Exact Kronecker/block-diagonal representation `M_{Ξtilde}` of `identifiedXiFDerivCLM`. -/
theorem vec_identifiedXiFDerivCLM_eq (Ξtilde H : MatΞ) :
    vecΞ (identifiedXiFDerivCLM ι Ξtilde H) = MΞ Ξtilde *ᵥ vecΞ H := by
  simp only [Matrix.coe_vecLinearEquiv]
  suffices hcol : ∀ k : κ, (colBlock (identifiedXiFDerivCLM ι Ξtilde H) k).vec =
      identifiedGammaBlock ι Ξtilde k *ᵥ (colBlock H k).vec by
    ext ⟨⟨k, a⟩, p⟩; have hlhs : (identifiedXiFDerivCLM ι Ξtilde H).vec (⟨k, a⟩, p) =
        (colBlock (identifiedXiFDerivCLM ι Ξtilde H) k).vec (a, p) := by simp [Matrix.vec]
    rw [hlhs, hcol k, identifiedJacobianMatrix]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      vecColBlockEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Eq.symm ((Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (by simp)).trans ?_)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk')]
    · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.vec, colBlock_apply]
  intro k; have hcol_d : colBlock (identifiedXiFDerivCLM ι Ξtilde H) k =
      colBlock H k * identifiedBlockP ι Ξtilde k +
        colBlock Ξtilde k * polarOrthogonalizerCLM (subBlock Ξtilde k k) (subBlock H k k) := by
    rw [colBlock_def, identifiedXiFDerivCLM_apply, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, blockDiagonal'_mul_eBlock, blockDiagonal'_mul_eBlock,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← colBlock_def, ← colBlock_def]
  suffices hpi : ((colBlock (identifiedXiFDerivCLM ι Ξtilde H) k)ᵀ).vec =
      identifiedPiMatrix ι Ξtilde k *ᵥ ((colBlock H k)ᵀ).vec by
    rw [identifiedGammaBlock, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.kroneckerComm_mulVec_vec, ← hpi, Matrix.kroneckerComm_mulVec_vec,
      Matrix.transpose_transpose]
  ext ⟨⟨i, b₁⟩, a₁⟩
  have hlhs_i : ((colBlock (identifiedXiFDerivCLM ι Ξtilde H) k)ᵀ).vec (⟨i, b₁⟩, a₁) =
      ((subBlock H i k * identifiedBlockP ι Ξtilde k)ᵀ).vec (b₁, a₁) + ((subBlock Ξtilde i k *
        polarOrthogonalizerCLM (subBlock Ξtilde k k) (subBlock H k k))ᵀ).vec (b₁, a₁) := by
    change colBlock (identifiedXiFDerivCLM ι Ξtilde H) k ⟨i, b₁⟩ a₁ = _; rw [hcol_d]
    simp [Matrix.vec, Matrix.mul_apply, colBlock_apply, subBlock_apply]
  rw [hlhs_i]; simp only [Matrix.mulVec, dotProduct, identifiedPiMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  have hsplit (j : κ) : (∑ b₂ : ι j, ∑ a₂ : ι k,
      identifiedPiSubBlock ι Ξtilde k i j (b₁, a₁) (b₂, a₂) *
      ((colBlock H k)ᵀ).vec (⟨j, b₂⟩, a₂)) = (if j = i then
      ((subBlock H i k * identifiedBlockP ι Ξtilde k)ᵀ).vec (b₁, a₁) else 0) + (if j = k then
      ((subBlock Ξtilde i k * polarOrthogonalizerCLM (subBlock Ξtilde k k)
        (subBlock H k k))ᵀ).vec (b₁, a₁) else 0) := by
    simp only [identifiedPiSubBlock, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; congr 1
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte, ↓reduceIte, sum_submatrix_colBlock_vec ι _ rfl]
        rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one,
          Matrix.transpose_mul]
      · simp [hij, Ne.symm hij]
    · by_cases hjk : j = k
      · subst hjk; simp only [↓reduceDIte, ↓reduceIte, sum_submatrix_colBlock_vec ι _ rfl]
        have hJ := vec_transpose_polarOrthogonalizerCLM (subBlock Ξtilde j j) (subBlock H j j)
        simp only [Matrix.coe_vecLinearEquiv] at hJ
        rw [← Matrix.mulVec_mulVec, ← hJ, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
          Matrix.transpose_mul]
      · simp [hjk]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Linear subspace of loading matrices with symmetric diagonal blocks (`subBlock H k k`). -/
def xiDiagSymmSubspace : Submodule ℝ MatΞ where
  carrier := {H | ∀ k : κ, (subBlock H k k).IsSymm}
  add_mem' {H₁ H₂} h₁ h₂ k := by rw [subBlock_add]; exact (h₁ k).add (h₂ k)
  zero_mem' k := (show subBlock (0 : MatΞ) k k = 0 by ext; simp) ▸ Matrix.isSymm_zero
  smul_mem' c {H} h k := by rw [subBlock_smul]; exact (h k).smul c
theorem mem_xiDiagSymmSubspace_iff {H : MatΞ} :
    H ∈ xiDiagSymmSubspace ι ↔ ∀ k : κ, (subBlock H k k).IsSymm := Iff.rfl
omit [Fintype κ] [∀ k, Fintype (ι k)] in
/-- Orthogonal projection matrix onto `xiDiagSymmSubspace ι` in `vec` coordinates. -/
def xiDiagSymmProjMatrix : MatΞ2 := Matrix.of fun u v ↦ if u.1.1 = u.2.1 ∧ v.1.1 = v.2.1 then
  (if u = v then (1 / 2 : ℝ) else 0) + (if u.swap = v then (1 / 2 : ℝ) else 0)
  else if u = v then 1 else 0
local notation "Πsym" => xiDiagSymmProjMatrix ι
theorem xiDiagSymmProjMatrix_mulVec_apply (w : (Σι × Σι) → ℝ) (u : Σι × Σι) : (Πsym *ᵥ w) u =
    if u.1.1 = u.2.1 then (1 / 2 : ℝ) * w u + (1 / 2 : ℝ) * w u.swap else w u := by
  simp only [xiDiagSymmProjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hu : u.1.1 = u.2.1
  · simp only [hu, true_and, ↓reduceIte]
    have hsplit (v : Σι × Σι) : (if v.1.1 = v.2.1 then (if u = v then (1 / 2 : ℝ) else 0) +
          (if u.swap = v then (1 / 2 : ℝ) else 0) else if u = v then 1 else 0) * w v =
        (if u = v then (1 / 2 : ℝ) * w v else 0) +
          (if u.swap = v then (1 / 2 : ℝ) * w v else 0) := by
      by_cases hv : v.1.1 = v.2.1
      · simp only [hv, ↓reduceIte, add_mul, ite_mul, zero_mul]
      · simp [hv, show u ≠ v from fun h ↦ hv (h ▸ hu),
          show u.swap ≠ v from fun h ↦ hv (by rw [← h]; exact hu.symm)]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp [hu]
omit [Fintype κ] [∀ k, Fintype (ι k)] in
theorem isSymm_xiDiagSymmProjMatrix : Πsym.IsSymm := by
  ext u v; have hsw : (v.swap = u) ↔ (u.swap = v) := by
    cases u; cases v; simp [Prod.ext_iff, and_comm, eq_comm]
  simp only [Matrix.transpose_apply, xiDiagSymmProjMatrix, Matrix.of_apply,
    and_comm (a := v.1.1 = v.2.1), eq_comm (a := v) (b := u), hsw]
theorem xiDiagSymmProjMatrix_mul_self : Πsym * Πsym = Πsym := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_); ext u
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    xiDiagSymmProjMatrix_mulVec_apply]
  by_cases hu : u.1.1 = u.2.1
  · simp only [hu, ↓reduceIte, xiDiagSymmProjMatrix_mulVec_apply,
      show u.swap.1.1 = u.swap.2.1 from hu.symm, Prod.swap_swap]; ring
  · simp only [hu, ↓reduceIte, xiDiagSymmProjMatrix_mulVec_apply]
theorem xiDiagSymmProjMatrix_mulVec_eq_self_iff (H : MatΞ) :
    Πsym *ᵥ vecΞ H = vecΞ H ↔ H ∈ xiDiagSymmSubspace ι := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · ext i j; have hu := congrFun h (⟨k, i⟩, ⟨k, j⟩)
    simp only [xiDiagSymmProjMatrix_mulVec_apply, ↓reduceIte, Matrix.vecLinearEquiv_apply,
      Prod.swap_prod_mk, Matrix.transpose_apply, subBlock_apply] at hu ⊢; linarith
  · ext ⟨⟨k₁, i₁⟩, ⟨k₂, i₂⟩⟩; rw [xiDiagSymmProjMatrix_mulVec_apply]; by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte, Matrix.vecLinearEquiv_apply, Prod.swap_prod_mk]
      have hsym : H ⟨k₁, i₁⟩ ⟨k₁, i₂⟩ = H ⟨k₁, i₂⟩ ⟨k₁, i₁⟩ := by
        simpa [Matrix.transpose_apply, subBlock_apply] using congrFun (congrFun (h k₁).eq i₂) i₁
      linarith
    · simp [hk]
theorem identifiedXiMap_mem_xiDiagSymmSubspace (Ξtilde : MatΞ) :
    identifiedXiMap ι Ξtilde ∈ xiDiagSymmSubspace ι :=
  fun k ↦ isSymm_subBlock_identifiedXiMap ι Ξtilde k
theorem xiDiagSymmProjMatrix_mul_identifiedJacobianMatrix {Ξtilde : MatΞ}
    (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0) : Πsym * MΞ Ξtilde = MΞ Ξtilde := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  let H := (vecΞ).symm v; have hv : vecΞ H = v := LinearEquiv.apply_symm_apply _ v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hv,
    ← vec_identifiedXiFDerivCLM_eq]
  let V : NormedCLM MatΞ ((Σι × Σι) → ℝ) := LinearMap.toContinuousLinearMap (vecΞ).toLinearMap
  let P_clm := LinearMap.toContinuousLinearMap Πsym.mulVecLin
  have hd1 := (P_clm.comp V).hasFDerivAt.comp Ξtilde (hasFDerivAt_identifiedXiMap ι hdet)
  have hd2 := V.hasFDerivAt.comp Ξtilde (hasFDerivAt_identifiedXiMap ι hdet)
  have hev : V ∘ identifiedXiMap ι =ᶠ[𝓝 Ξtilde] (P_clm.comp V) ∘ identifiedXiMap ι :=
    Filter.Eventually.of_forall fun X ↦ ((xiDiagSymmProjMatrix_mulVec_eq_self_iff ι
      (identifiedXiMap ι X)).mpr (identifiedXiMap_mem_xiDiagSymmSubspace ι X)).symm
  exact congrArg (fun L ↦ L H) ((hd1.congr_of_eventuallyEq hev).unique hd2)
private lemma isOpen_subBlock_quadPos :
    IsOpen {M : MatΞ | ∀ k : κ, ∀ x : ι k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (subBlock M k k *ᵥ x)} := by
  rw [Set.ofPred_forall]; refine isOpen_iInter_of_finite fun k ↦ ?_
  have hk : IsOpen {B : Matrix (ι k) (ι k) ℝ | ∀ x : ι k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ B *ᵥ x} := by
    simpa only [star_trivial, RCLike.re_to_real] using
      TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι k) (𝕜 := ℝ)
  exact hk.preimage (subBlockCLM ι k k).continuous
private lemma mem_quadPos_of_posDef {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef) :
    Ξ ∈ {M : MatΞ | ∀ k : κ, ∀ x : ι k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (subBlock M k k *ᵥ x)} :=
  fun k _ hx ↦ by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd k)).2 hx
omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma posDef_of_isSymm_quadPos {k : κ} {B : Matrix (ι k) (ι k) ℝ} (hs : B.IsSymm)
    (hq : ∀ x : ι k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x)) : B.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hs,
    fun {_} hx ↦ by simpa only [star_trivial] using hq _ hx⟩
theorem identifiedJacobianMatrix_mul_xiDiagSymmProjMatrix {Ξ : MatΞ}
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) : MΞ Ξ * Πsym = Πsym := by
  have hdet : ∀ k, (subBlock Ξ k k).det ≠ 0 := fun k ↦ (hpd k).det_pos.ne'
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  let w := Πsym *ᵥ v; let H := (vecΞ).symm w
  have hw : vecΞ H = w := LinearEquiv.apply_symm_apply _ w
  have hH_mem : H ∈ xiDiagSymmSubspace ι := by
    rw [← xiDiagSymmProjMatrix_mulVec_eq_self_iff, hw]; dsimp only [w]
    rw [Matrix.mulVec_mulVec, xiDiagSymmProjMatrix_mul_self]
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  change MΞ Ξ *ᵥ w = w; rw [← hw, ← vec_identifiedXiFDerivCLM_eq]; congr 1
  let rayCLM : NormedCLM ℝ MatΞ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) H
  let ray : ℝ → MatΞ := fun t ↦ Ξ + rayCLM t; have hray0 : ray 0 = Ξ := by simp [ray, rayCLM]
  have hd_ray : HasFDerivAt ray rayCLM 0 := rayCLM.hasFDerivAt.const_add Ξ
  have hev : ray =ᶠ[𝓝 (0 : ℝ)] identifiedXiMap ι ∘ ray := by
    filter_upwards [hd_ray.continuousAt ((isOpen_subBlock_quadPos ι).mem_nhds
      (hray0.symm ▸ mem_quadPos_of_posDef ι hpd))] with t ht
    refine (identifiedXiMap_eq_self_of_posDef ι fun k ↦ posDef_of_isSymm_quadPos ι ?_ (ht k)).symm
    have hs : subBlock (ray t) k k = subBlock Ξ k k + t • subBlock H k k := by
      ext; simp [ray, rayCLM]
    exact hs ▸ (hpd k).isHermitian.isSymm.add ((hH_mem k).smul t)
  have hd_xi : HasFDerivAt (identifiedXiMap ι) (identifiedXiFDerivCLM ι Ξ) (ray 0) :=
    hray0.symm ▸ hasFDerivAt_identifiedXiMap ι hdet
  simpa [rayCLM] using congrArg (fun L ↦ L (1 : ℝ))
    (((hd_xi.comp (0 : ℝ) hd_ray).congr_of_eventuallyEq hev).unique hd_ray)
theorem identifiedJacobianMatrix_mul_self {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef) :
    MΞ Ξ * MΞ Ξ = MΞ Ξ := by
  have hdet : ∀ k, (subBlock Ξ k k).det ≠ 0 := fun k ↦ (hpd k).det_pos.ne'
  calc MΞ Ξ * MΞ Ξ = (MΞ Ξ * Πsym) * MΞ Ξ := by
        rw [Matrix.mul_assoc, xiDiagSymmProjMatrix_mul_identifiedJacobianMatrix ι hdet]
    _ = MΞ Ξ := by rw [identifiedJacobianMatrix_mul_xiDiagSymmProjMatrix ι hpd,
        xiDiagSymmProjMatrix_mul_identifiedJacobianMatrix ι hdet]
/-- Moore–Penrose range-projection identity `M_Ξ * M_Ξ.pinv = xiDiagSymmProjMatrix ι`. -/
theorem identifiedJacobianMatrix_mul_pinv {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef) :
    MΞ Ξ * (MΞ Ξ).pinv = Πsym := mul_pinv_eq_of_proj (isSymm_xiDiagSymmProjMatrix ι)
  (xiDiagSymmProjMatrix_mul_identifiedJacobianMatrix ι fun k ↦ (hpd k).det_pos.ne')
  (identifiedJacobianMatrix_mul_xiDiagSymmProjMatrix ι hpd)
private lemma pinv_transpose_mul_self_eq {Ξ : MatΞ} (hpd : ∀ k, (subBlock Ξ k k).PosDef) :
    ((MΞ Ξ).pinv)ᵀ * (MΞ Ξ)ᵀ = Πsym := by
  rw [← Matrix.transpose_mul, identifiedJacobianMatrix_mul_pinv ι hpd,
    (isSymm_xiDiagSymmProjMatrix ι).eq]
private lemma isOpen_subBlock_det_ne_zero :
    IsOpen {M : MatΞ | ∀ k, (subBlock M k k).det ≠ 0} := by
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun k ↦
    (isOpen_det_ne_zero (ι k)).preimage (subBlockCLM ι k k).continuous
theorem identifiedJacobianMatrix_transpose_mulVec_scoreXi (μ : EucΞ) {Ξtilde : MatΞ}
    (hΞtilde : Ξtilde.det ≠ 0) (hdet : ∀ k, (subBlock Ξtilde k k).det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EucΞ) :
    (MΞ Ξtilde)ᵀ *ᵥ vecΞ (scoreXi ι μ (identifiedXiMap ι Ξtilde) ν y) =
      vecΞ (scoreXi ι μ Ξtilde ν y) := by
  have hΞid : (identifiedXiMap ι Ξtilde).det ≠ 0 := fun h0 ↦ by
    have hsq := congrArg Matrix.det (identifiedXiMap_mul_transpose ι hdet)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_mul, Matrix.det_transpose] at hsq
    exact mul_ne_zero hΞtilde hΞtilde hsq.symm
  have huniq := (((hasFDerivAt_convTLogLik_xi ι μ hΞid hν y).comp Ξtilde
    (hasFDerivAt_identifiedXiMap ι hdet)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_subBlock_det_ne_zero ι).mem_nhds hdet) fun _ hM ↦
      (convTLogLik_identifiedXiMap ι μ hM ν y).symm)).unique
    (hasFDerivAt_convTLogLik_xi ι μ hΞtilde hν y)
  ext u; let E_u := (vecΞ).symm (Pi.single u 1)
  have hEu : vecΞ E_u = Pi.single u 1 := LinearEquiv.apply_symm_apply _ _
  have hu := congrArg (fun L ↦ L E_u) huniq
  simp only [ContinuousLinearMap.comp_apply, frobInnerCLM_apply] at hu
  rw [← Matrix.vec_dotProduct_vec, ← Matrix.vec_dotProduct_vec,
    ← Matrix.coe_vecLinearEquiv (R := ℝ), vec_identifiedXiFDerivCLM_eq, hEu,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hu
  simpa only [Matrix.coe_vecLinearEquiv, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hu
theorem identifiedJacobianMatrix_transpose_mulVec_scoreXi_self (μ : EucΞ) {Ξ : MatΞ}
    (hΞ : Ξ.det ≠ 0) (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EucΞ) : (MΞ Ξ)ᵀ *ᵥ vecΞ (scoreXi ι μ Ξ ν y) = vecΞ (scoreXi ι μ Ξ ν y) := by
  have h := identifiedJacobianMatrix_transpose_mulVec_scoreXi ι μ hΞ
    (fun k ↦ (hpd k).det_pos.ne') hν y; rwa [identifiedXiMap_eq_self_of_posDef ι hpd] at h
/-- Identified scale score
$\nabla_\Xi = M_\Xi^{+\prime} \nabla_{\tilde{\Xi}} = \Pi_{\mathrm{sym}} \nabla_{\tilde{\Xi}}$. -/
theorem scoreXi_identified_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EucΞ) :
    ((MΞ Ξ).pinv)ᵀ *ᵥ vecΞ (scoreXi ι μ Ξ ν y) = Πsym *ᵥ vecΞ (scoreXi ι μ Ξ ν y) := by
  nth_rw 1 [← identifiedJacobianMatrix_transpose_mulVec_scoreXi_self ι μ hΞ hpd hν y]
  rw [Matrix.mulVec_mulVec, pinv_transpose_mul_self_eq ι hpd]
/-- Identified scale-location cross-Hessian $\nabla_{\Xi\mu'} = M_\Xi^{+\prime}
\nabla_{\tilde{\Xi}\mu'} = \Pi_{\mathrm{sym}} \nabla_{\tilde{\Xi}\mu'}$. -/
theorem hessXiMu_identified_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EucΞ) :
    ((MΞ Ξ).pinv)ᵀ * (hessMuXiMatrix ι μ Ξ ν y)ᵀ = Πsym * (hessMuXiMatrix ι μ Ξ ν y)ᵀ := by
  have hr : hessMuXiMatrix ι μ Ξ ν y * MΞ Ξ = hessMuXiMatrix ι μ Ξ ν y := by
    have hdet : ∀ k, (subBlock Ξ k k).det ≠ 0 := fun k ↦ (hpd k).det_pos.ne'
    have hd_mu : HasFDerivAt (fun M ↦ scoreMu ι μ M ν y) (hessMuXiCLM ι μ Ξ ν y)
        (identifiedXiMap ι Ξ) :=
      (identifiedXiMap_eq_self_of_posDef ι hpd).symm ▸ hasFDerivAt_scoreMu_xi ι μ hΞ hν y
    have huniq := ((hd_mu.comp Ξ (hasFDerivAt_identifiedXiMap ι hdet)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_subBlock_det_ne_zero ι).mem_nhds hdet) fun _ hM ↦
        (scoreMu_identifiedXiMap ι μ hM ν y).symm)).unique (hasFDerivAt_scoreMu_xi ι μ hΞ hν y)
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    let H := (vecΞ).symm v; have hv : vecΞ H = v := LinearEquiv.apply_symm_apply _ v
    have hH := congrArg (fun L ↦ (Matrix.replicateCol Unit (L H).ofLp).vec) huniq
    simp only [ContinuousLinearMap.comp_apply, hessMuXiCLM_apply] at hH
    rw [vec_hessMuXiApply_eq, vec_hessMuXiApply_eq, vec_identifiedXiFDerivCLM_eq, hv,
      Matrix.mulVec_mulVec] at hH; simpa only [Matrix.toLin'_apply] using hH
  have hinv : (MΞ Ξ)ᵀ * (hessMuXiMatrix ι μ Ξ ν y)ᵀ = (hessMuXiMatrix ι μ Ξ ν y)ᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hr
  nth_rw 1 [← hinv]; rw [← Matrix.mul_assoc, pinv_transpose_mul_self_eq ι hpd]
/-- Vectorized cross-Hessian column $\nabla_{\tilde{\Xi}\nu_k}$ in `vec` coordinates. -/
def hessXiNuVector (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) (k : κ) : (Σι × Σι) → ℝ :=
  let X := convTResponse ι μ Ξ y; let Xk := convTClusterResponse ι μ Ξ k y
  let Wk := convTWeight ι (ν k) Xk
  vecΞ (((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
    ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp))
theorem hessXiNuVector_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) (k : κ) :
    hessXiNuVector ι μ Ξ ν y k =
      let X := convTResponse ι μ Ξ y; let Xk := convTClusterResponse ι μ Ξ k y
      let Wk := convTWeight ι (ν k) Xk
      vecΞ (((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
        ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp)) := by
  rfl
/-- Assembled $n^2 \times K$ cross-Hessian matrix $\nabla_{\tilde{\Xi}\nu'}$. -/
def hessXiNuMatrix (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) : Matrix (Σι × Σι) κ ℝ :=
  Matrix.of fun u k ↦ hessXiNuVector ι μ Ξ ν y k u
@[simp] theorem hessXiNuMatrix_apply (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ)
    (u : Σι × Σι) (k : κ) :
    hessXiNuMatrix ι μ Ξ ν y u k = hessXiNuVector ι μ Ξ ν y k u := by
  rfl
/-- Identified scale-shape cross-Hessian column identity. -/
theorem hessXiNuVector_identified_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ j, (subBlock Ξ j j).PosDef) {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) (y : EucΞ) :
    ((MΞ Ξ).pinv)ᵀ *ᵥ hessXiNuVector ι μ Ξ ν y k = Πsym *ᵥ hessXiNuVector ι μ Ξ ν y k := by
  have hinv : (MΞ Ξ)ᵀ *ᵥ hessXiNuVector ι μ Ξ ν y k = hessXiNuVector ι μ Ξ ν y k := by
    let V : NormedCLM MatΞ ((Σι × Σι) → ℝ) := LinearMap.toContinuousLinearMap (vecΞ).toLinearMap
    let MT := LinearMap.toContinuousLinearMap (MΞ Ξ)ᵀ.mulVecLin
    have hd_s := V.hasFDerivAt.comp_hasDerivAt (ν k) (hasDerivAt_scoreXi_nu ι μ Ξ hν k y)
    have hev : (V ∘ fun t ↦ scoreXi ι μ Ξ (Function.update ν k t) y) =ᶠ[𝓝 (ν k)]
        MT ∘ V ∘ fun t ↦ scoreXi ι μ Ξ (Function.update ν k t) y := by
      filter_upwards [isOpen_Ioi.mem_nhds (hν k)] with t ht
      have hν' (j : κ) : 0 < Function.update ν k t j := by
        by_cases hj : j = k; · subst hj; simpa using ht
        · rw [Function.update_of_ne hj]; exact hν j
      simpa only [Function.comp_apply, V, MT, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe, Matrix.mulVecLin_apply] using
        (identifiedJacobianMatrix_transpose_mulVec_scoreXi_self ι μ hΞ hpd hν' y).symm
    simpa only [V, MT, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      Matrix.mulVecLin_apply, hessXiNuVector] using
      ((MT.hasFDerivAt.comp_hasDerivAt (ν k) hd_s).congr_of_eventuallyEq hev).unique hd_s
  nth_rw 1 [← hinv]; rw [Matrix.mulVec_mulVec, pinv_transpose_mul_self_eq ι hpd]
/-- Identified scale-shape cross-Hessian
$\nabla_{\Xi\nu'} = \Pi_{\mathrm{sym}} \nabla_{\tilde{\Xi}\nu'}$. -/
theorem hessXiNuMatrix_identified_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ j, (subBlock Ξ j j).PosDef) {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (y : EucΞ) :
    ((MΞ Ξ).pinv)ᵀ * hessXiNuMatrix ι μ Ξ ν y = Πsym * hessXiNuMatrix ι μ Ξ ν y := by
  ext u k; exact congrFun (hessXiNuVector_identified_eq ι μ hΞ hpd hν k y) u
/-- Subspace Hessian derivative along `xiDiagSymmSubspace ι` of the identified scale score. -/
theorem hasFDerivWithinAt_identifiedScoreXi (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EucΞ) :
    ∃ L : NormedCLM MatΞ ((Σι × Σι) → ℝ), HasFDerivWithinAt
      (fun M ↦ ((MΞ M).pinv)ᵀ *ᵥ vecΞ (scoreXi ι μ M ν y)) L (xiDiagSymmSubspace ι : Set MatΞ) Ξ ∧
      ∀ H ∈ xiDiagSymmSubspace ι, L H = (Πsym * hessXiXiMatrix ι μ Ξ ν y * Πsym) *ᵥ vecΞ H := by
  let PV : NormedCLM MatΞ ((Σι × Σι) → ℝ) :=
    LinearMap.toContinuousLinearMap (Πsym.mulVecLin.comp (vecΞ).toLinearMap)
  have hd_amb := PV.hasFDerivAt.comp Ξ (hasFDerivAt_scoreXi_xi ι μ hΞ hν y)
  have hU_open := (isOpen_det_ne_zero _).inter (isOpen_subBlock_quadPos ι)
  have hev : (fun M ↦ ((MΞ M).pinv)ᵀ *ᵥ vecΞ (scoreXi ι μ M ν y)) =ᶠ[𝓝[xiDiagSymmSubspace ι] Ξ]
      fun M ↦ Πsym *ᵥ vecΞ (scoreXi ι μ M ν y) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hΞ, mem_quadPos_of_posDef ι hpd⟩),
      self_mem_nhdsWithin] with M hMU hMsym
    exact scoreXi_identified_eq ι μ hMU.1 (fun k ↦ posDef_of_isSymm_quadPos ι (hMsym k)
      (hMU.2 k)) hν y
  refine ⟨PV.comp (hessXiXiCLM ι μ Ξ ν y), hd_amb.hasFDerivWithinAt.congr_of_eventuallyEq hev
    (scoreXi_identified_eq ι μ hΞ hpd hν y), fun H hH ↦ ?_⟩
  simp only [PV, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_coe, hessXiXiCLM_apply]
  rw [vec_hessXiXiApply_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    (xiDiagSymmProjMatrix_mulVec_eq_self_iff ι H).mpr hH]
theorem identifiedJacobianMatrix_hessXiXi_sum_of_sum_scoreXi_eq_zero {τ : Type*} (s : Finset τ)
    (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (hpd : ∀ k, (subBlock Ξ k k).PosDef)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : τ → EucΞ) (hcrit : ∑ t ∈ s, scoreXi ι μ Ξ ν (y t) = 0) :
    (MΞ Ξ)ᵀ * (∑ t ∈ s, hessXiXiMatrix ι μ Ξ ν (y t)) * MΞ Ξ =
      ∑ t ∈ s, hessXiXiMatrix ι μ Ξ ν (y t) := by
  let S (M : MatΞ) : MatΞ := ∑ t ∈ s, scoreXi ι μ M ν (y t)
  let Hsum : MatΞ2 := ∑ t ∈ s, hessXiXiMatrix ι μ Ξ ν (y t)
  have hdet : ∀ k, (subBlock Ξ k k).det ≠ 0 := fun k ↦ (hpd k).det_pos.ne'
  have hid : identifiedXiMap ι Ξ = Ξ := identifiedXiMap_eq_self_of_posDef ι hpd
  have hU_mem := (isOpen_subBlock_det_ne_zero ι).mem_nhds hdet
  have hW := ((isOpen_det_ne_zero _).inter (isOpen_subBlock_det_ne_zero ι)).mem_nhds ⟨hΞ, hdet⟩
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (identifiedXiMap ι)) Ξ :=
    (((contDiffOn_identifiedXiMap ι).contDiffAt hU_mem).fderiv_right (m := (1 : ℕ∞ω))
      (by simp)).differentiableAt (by simp)
  have hd_raw : HasFDerivAt S (∑ t ∈ s, hessXiXiCLM ι μ Ξ ν (y t)) Ξ :=
    (HasFDerivAt.sum fun t _ ↦ hasFDerivAt_scoreXi_xi ι μ hΞ hν (y t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [S, Finset.sum_apply])
  have hd_raw_id : HasFDerivAt S (∑ t ∈ s, hessXiXiCLM ι μ Ξ ν (y t)) (identifiedXiMap ι Ξ) :=
    hid.symm ▸ hd_raw
  have hd_comp := hd_raw_id.comp Ξ (hasFDerivAt_identifiedXiMap ι hdet)
  refine Matrix.toLin'.injective (LinearMap.ext fun v₁ ↦ ?_); ext u
  let H₁ := (vecΞ).symm v₁; have hv₁ : vecΞ H₁ = v₁ := LinearEquiv.apply_symm_apply _ _
  let E_u := (vecΞ).symm (Pi.single u 1)
  have hEu : vecΞ E_u = Pi.single u 1 := LinearEquiv.apply_symm_apply _ _
  let evalCLM : NormedCLM (NormedCLM MatΞ MatΞ) MatΞ := ContinuousLinearMap.apply ℝ _ E_u
  let col_u : MatΞ → MatΞ := fun M ↦ evalCLM (fderiv ℝ (identifiedXiMap ι) M)
  have hcol_diff : DifferentiableAt ℝ col_u Ξ := evalCLM.differentiableAt.comp Ξ hdiff_fd
  have hM_entry (M : MatΞ) (hM : ∀ k, (subBlock M k k).det ≠ 0) (w : Σι × Σι) :
      col_u M w.2 w.1 = MΞ M w u := by
    have hf : col_u M = identifiedXiFDerivCLM ι M E_u :=
      congrArg evalCLM (hasFDerivAt_identifiedXiMap ι hM).fderiv
    have hw := congrFun (vec_identifiedXiFDerivCLM_eq ι M E_u) w; rw [hEu] at hw; rw [hf]
    simpa only [Matrix.vecLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hw
  have hd_lhs := HasFDerivAt.sum fun (w : Σι × Σι) (_ : w ∈ Finset.univ) ↦
    (((matrixEntryCLM w.2 w.1).differentiableAt.comp Ξ hcol_diff).hasFDerivAt).mul
      ((matrixEntryCLM w.2 w.1).hasFDerivAt.comp Ξ hd_comp)
  have hd_rhs := (matrixEntryCLM u.2 u.1).hasFDerivAt.comp Ξ hd_raw
  have hev : (matrixEntryCLM u.2 u.1) ∘ S =ᶠ[𝓝 Ξ] ∑ w : Σι × Σι,
      ((matrixEntryCLM w.2 w.1) ∘ col_u) * ((matrixEntryCLM w.2 w.1) ∘ S ∘ identifiedXiMap ι) :=
    Filter.eventually_of_mem hW fun M hM ↦ by
      have hsum_inv : (MΞ M)ᵀ *ᵥ vecΞ (S (identifiedXiMap ι M)) = vecΞ (S M) := by
        dsimp only [S]; rw [map_sum, map_sum, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun t _ ↦
          identifiedJacobianMatrix_transpose_mulVec_scoreXi ι μ hM.1 hM.2 hν (y t)
      simpa only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply, matrixEntryCLM_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecLinearEquiv_apply,
        ← hM_entry M hM.2] using (congrFun hsum_inv u).symm
  have huniq := congrArg (fun L ↦ L H₁) ((hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs)
  have hScrit : S (identifiedXiMap ι Ξ) = 0 := by dsimp only [S]; rw [hid, hcrit]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, hScrit, matrixEntryCLM_apply, Matrix.zero_apply, zero_smul, add_zero,
    smul_eq_mul, hessXiXiCLM_apply] at huniq; simp_rw [hM_entry Ξ hdet] at huniq
  have hv_sum (B : MatΞ) : vecΞ (∑ t ∈ s, hessXiXiApply ι μ Ξ ν (y t) B) = Hsum *ᵥ vecΞ B := by
    dsimp only [Hsum]; rw [map_sum, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun _ _ ↦ vec_hessXiXiApply_eq ..
  have hlhs_eq : (∑ w : Σι × Σι, MΞ Ξ w u *
        (∑ t ∈ s, hessXiXiApply ι μ Ξ ν (y t) (identifiedXiFDerivCLM ι Ξ H₁)) w.2 w.1) =
      (((MΞ Ξ)ᵀ * Hsum * MΞ Ξ) *ᵥ v₁) u := by
    trans ((MΞ Ξ)ᵀ *ᵥ
      vecΞ (∑ t ∈ s, hessXiXiApply ι μ Ξ ν (y t) (identifiedXiFDerivCLM ι Ξ H₁))) u
    · simp [Matrix.mulVec, dotProduct]
    · rw [hv_sum, vec_identifiedXiFDerivCLM_eq, hv₁, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hrhs_eq : (∑ t ∈ s, hessXiXiApply ι μ Ξ ν (y t) H₁) u.2 u.1 = (Hsum *ᵥ v₁) u :=
    (Matrix.vecLinearEquiv_apply _ u).symm.trans (congrFun (by rw [hv_sum, hv₁]) u)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← hlhs_eq, ← hrhs_eq]; exact huniq
/-- Fisher/Hessian congruence: if $M_\Xi' S M_\Xi = S$, then
$M_\Xi^{+\prime} S M_\Xi^+ = \Pi_{\mathrm{sym}} S \Pi_{\mathrm{sym}}$. -/
theorem identified_congruence_of_jacobian_invariant {Ξ : MatΞ}
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {S : MatΞ2} (hS : (MΞ Ξ)ᵀ * S * MΞ Ξ = S) :
    ((MΞ Ξ).pinv)ᵀ * S * (MΞ Ξ).pinv = Πsym * S * Πsym :=
  pinv_transpose_mul_mul_pinv_eq_of_proj (isSymm_xiDiagSymmProjMatrix ι)
    (xiDiagSymmProjMatrix_mul_identifiedJacobianMatrix ι fun k ↦ (hpd k).det_pos.ne')
    (identifiedJacobianMatrix_mul_xiDiagSymmProjMatrix ι hpd) hS
/-- Critical-point sample-sum Hessian congruence:
$M_\Xi^{+\prime} H_{\tilde{\Xi}} M_\Xi^+ = \Pi_{\mathrm{sym}} H_{\tilde{\Xi}} \Pi_{\mathrm{sym}}$
(`Convolt.tex` line 1155). -/
theorem hessXiXi_sum_identified_of_sum_scoreXi_eq_zero {τ : Type*} (s : Finset τ) (μ : EucΞ)
    {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (hpd : ∀ k, (subBlock Ξ k k).PosDef)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : τ → EucΞ) (hcrit : ∑ t ∈ s, scoreXi ι μ Ξ ν (y t) = 0) :
    ((MΞ Ξ).pinv)ᵀ * (∑ t ∈ s, hessXiXiMatrix ι μ Ξ ν (y t)) * (MΞ Ξ).pinv =
      Πsym * (∑ t ∈ s, hessXiXiMatrix ι μ Ξ ν (y t)) * Πsym :=
  identified_congruence_of_jacobian_invariant ι hpd
    (identifiedJacobianMatrix_hessXiXi_sum_of_sum_scoreXi_eq_zero ι s μ hΞ hpd hν y hcrit)
/-- Single-observation critical-point Hessian congruence when `scoreXi ι μ Ξ ν y = 0`. -/
theorem hessXiXi_identified_of_scoreXi_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) {y : EucΞ}
    (hcrit : scoreXi ι μ Ξ ν y = 0) :
    ((MΞ Ξ).pinv)ᵀ * hessXiXiMatrix ι μ Ξ ν y * (MΞ Ξ).pinv =
      Πsym * hessXiXiMatrix ι μ Ξ ν y * Πsym := by
  simpa using hessXiXi_sum_identified_of_sum_scoreXi_eq_zero ι ({()} : Finset Unit) μ hΞ hpd hν
    (fun _ ↦ y) (by simpa using hcrit)
/-- Sample score outer-product congruence. -/
theorem scoreXi_outer_identified_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EucΞ) :
    let s := vecΞ (scoreXi ι μ Ξ ν y)
    ((MΞ Ξ).pinv)ᵀ * Matrix.vecMulVec s s * (MΞ Ξ).pinv = Πsym * Matrix.vecMulVec s s * Πsym := by
  intro s; refine identified_congruence_of_jacobian_invariant ι hpd ?_
  have hs := identifiedJacobianMatrix_transpose_mulVec_scoreXi_self ι μ hΞ hpd hν y
  rw [Matrix.mul_vecMulVec, hs, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hs]

/-- Dimension-mismatch counterexample and exact Kronecker product rule for `(eq:HessXi)`
(`Convolt.tex` lines 1099 and 1101, repeated at line 2835): differentiating
$\nabla_\Xi = M_\Xi^{+\prime} \nabla_{\tilde{\Xi}}$ (`G : E → MatΞ2`, `s : E → (Σι × Σι → ℝ)`)
via `hasFDerivAt_mulVec_kronecker` uses the $n^2 \times n^2$ identity
`(1 : Matrix (Σι × Σι) (Σι × Σι) ℝ)` ($I_{n^2}$) rather than the $n \times n$ identity $I_n$
printed in `Convolt.tex:1099`. On $n = 2$ ($K = 1, n_1 = 2$), $(\nabla_{\tilde{\Xi}}' \otimes I_n)$
has $n = 2 \neq 4 = n^2$ rows and $n^3 = 8 \neq 16 = n^4$ columns (incompatible with
$\partial\mathrm{vec}(M_\Xi^{+\prime}) / \partial\mathrm{vec}(\Xi)' \in
\mathbb{R}^{n^4 \times n^2}$), and at `Convolt.tex:1101` the cross-Hessian
$\nabla_{\Xi\mu'} = M_\Xi^{+\prime} \nabla_{\tilde{\Xi}\mu'}$ has $n = 2$ columns (`Σι`) whereas
$\nabla_{\tilde{\Xi}\nu\mu'}$ conflates $\mu'$ with $\nu'$ ($K = 1$ column). -/
theorem eq_HessXi_line1099_dim_counterexample :
    let ι₂ : Fin 1 → Type := fun _ => Fin 2
    let Idx₂ := (k : Fin 1) × ι₂ k
    Fintype.card Idx₂ = 2 ∧
      Fintype.card (Idx₂ × Idx₂) = 4 ∧
      Fintype.card (Idx₂ × (Idx₂ × Idx₂)) = 8 ∧
      Fintype.card ((Idx₂ × Idx₂) × (Idx₂ × Idx₂)) = 16 ∧
      Fintype.card (Idx₂ × (Idx₂ × Idx₂)) ≠ Fintype.card ((Idx₂ × Idx₂) × (Idx₂ × Idx₂)) ∧
      (1 : Matrix Idx₂ Idx₂ ℝ).trace ≠ (1 : Matrix (Idx₂ × Idx₂) (Idx₂ × Idx₂) ℝ).trace ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {G : E → Matrix (Idx₂ × Idx₂) (Idx₂ × Idx₂) ℝ}
        {G' : NormedCLM E (Matrix (Idx₂ × Idx₂) (Idx₂ × Idx₂) ℝ)}
        {s : E → (Idx₂ × Idx₂ → ℝ)} {s' : E →L[ℝ] (Idx₂ × Idx₂ → ℝ)} {x₀ : E},
        HasFDerivAt G G' x₀ → HasFDerivAt s s' x₀ →
        ∃ L : E →L[ℝ] (Idx₂ × Idx₂ → ℝ), HasFDerivAt (fun x ↦ G x *ᵥ s x) L x₀ ∧ ∀ h : E,
          (Matrix.replicateCol (Fin 1) (L h)).vec =
            (Matrix.replicateCol (Fin 1) (G x₀ *ᵥ s' h)).vec +
              (Matrix.replicateRow (Fin 1) (s x₀) ⊗ₖ
                (1 : Matrix (Idx₂ × Idx₂) (Idx₂ × Idx₂) ℝ)) *ᵥ
                Matrix.vecLinearEquiv ℝ (Idx₂ × Idx₂) (Idx₂ × Idx₂) (G' h) := by
  dsimp only
  have hc1 : Fintype.card ((k : Fin 1) × Fin 2) = 2 := by simp
  have hc2 : Fintype.card (((k : Fin 1) × Fin 2) × ((k : Fin 1) × Fin 2)) = 4 := by simp
  have hc3 :
      Fintype.card (((k : Fin 1) × Fin 2) × (((k : Fin 1) × Fin 2) × ((k : Fin 1) × Fin 2))) =
        8 := by simp
  have hc4 :
      Fintype.card ((((k : Fin 1) × Fin 2) × ((k : Fin 1) × Fin 2)) ×
        (((k : Fin 1) × Fin 2) × ((k : Fin 1) × Fin 2))) = 16 := by simp
  refine ⟨hc1, hc2, hc3, hc4, by omega, ?_, fun hG hs ↦ hasFDerivAt_mulVec_kronecker hG hs⟩
  simp only [Matrix.trace_one, hc1, hc2]
  norm_num

end IdentifiedBlocks

end Papers.arxiv_2404_00864
