module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen, "Graph Neural Preconditioners for
   Iterative Solutions of Sparse Linear Systems", arXiv:2406.00809,
   https://arxiv.org/abs/2406.00809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Nonlinearly Preconditioned Flexible GMRES Convergence Analysis

Formalization of the flexible GMRES (FGMRES) framework and convergence bounds from Jie Chen,
*Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*
(`arXiv:2406.00809`):

1. **Nonlinear-preconditioned Arnoldi basis and FGMRES runs**: columnwise application
   `nonlinearPrecondBasis M V` of a (possibly nonlinear) preconditioner operator
   $M : (I \to \mathbb{R}) \to (I \to \mathbb{R})$ to the Arnoldi basis $V_{m+1}$, bridge to
   `Matrix.varPrecondBasis` for matrix preconditioners, canonical FGMRES iterates and residuals
   (`fgmresIterate`, `fgmresResidual`), unrestarted breakdown-free FGMRES runs
   (`IsUnrestartedFGMRESRun`), and square orthogonal completion identities ($V^\top V = I_n \implies
   V V^\top = I_n$).
2. **Thin-$Q$ factorization and orthogonal residual projector**: existence of thin-$Q$ factors
   `IsThinQFactor B Q` ($Q^\top Q = I_m$, $B = Q R$ with $R$ invertible) whenever $\ker(B) = \{0\}$
   via positive-definite upper Cholesky factorization of $B^\top B$, exact projector representation
   $r_m = r_0 - Q_m Q_m^\top r_0$, and perturbation bound
   $\|r_m - \widetilde{r}_m\|_2 \le \|Q_m Q_m^\top - \widetilde{Q}_m \widetilde{Q}_m^\top\|_2
   \|r_0\|_2$.
3. **Minimax residual-polynomial error and fixed-preconditioner bound**: definition and
   nonnegativity of $\epsilon^{(m)}(\Lambda) = \inf_{p \in \mathcal{P}_m^{(1)}(\mathbb{C})}
   \sup_i |p(\lambda_i)|$ (`minimaxResidualPolyError`) and the diagonalizable fixed-preconditioner
   residual bound $\|\widetilde{r}_m\|_2 \le \kappa_2(X) \epsilon^{(m)}(\Lambda) \|r_0\|_2$.
4. **Main convergence results and non-vacuity check**: a posteriori convergence theorem for
   nonlinearly preconditioned FGMRES (`thm_fgmres`), completion convergence corollary in terms of
   the Hessenberg spectrum (`cor_fgmres`), and an explicit `Fin 2` non-vacuity witness on a
   non-symmetric matrix with a genuinely nonlinear preconditioner.

## Main declarations

- `Papers.arxiv_2406_00809.nonlinearPrecondBasis`,
  `Papers.arxiv_2406_00809.nonlinearPrecondBasis_mulVec_eq_varPrecondBasis`,
  `Papers.arxiv_2406_00809.fgmresIterate`, `Papers.arxiv_2406_00809.fgmresResidual`,
  `Papers.arxiv_2406_00809.IsUnrestartedFGMRESRun`,
  `Papers.arxiv_2406_00809.mul_transpose_eq_one_of_transpose_mul_eq_one`.
- `Papers.arxiv_2406_00809.IsThinQFactor`,
  `Papers.arxiv_2406_00809.exists_isThinQFactor_of_ker_eq_bot`,
  `Papers.arxiv_2406_00809.fgmresResidual_eq_sub_thinQ_proj`,
  `Papers.arxiv_2406_00809.norm_fgmresResidual_sub_le_thinQ_diff`.
- `Papers.arxiv_2406_00809.minimaxResidualPolyError`,
  `Papers.arxiv_2406_00809.minimaxResidualPolyError_nonneg`,
  `Papers.arxiv_2406_00809.minimaxResidualPolyError_le_of_mem_residualPolySet`,
  `Papers.arxiv_2406_00809.norm_fgmresResidual_fixedPrecond_le`.
- `Papers.arxiv_2406_00809.thm_fgmres`, `Papers.arxiv_2406_00809.fgmresCompletionZ`,
  `Papers.arxiv_2406_00809.fgmresCompletionH`, `Papers.arxiv_2406_00809.cor_fgmres`,
  `Papers.arxiv_2406_00809.nonvacuity_fin_two`.

## Source correspondence

- `iclr2025_conference.tex`:
  - Section 2.1, Equation (1), and Appendix B (Algorithm 1): `nonlinearPrecondBasis`,
    `fgmresIterate`, `fgmresResidual`, `IsUnrestartedFGMRESRun`,
    `mul_transpose_eq_one_of_transpose_mul_eq_one`.
  - Appendix C, thin-$Q$ projector identity: `IsThinQFactor`,
    `exists_isThinQFactor_of_ker_eq_bot`, `fgmresResidual_eq_sub_thinQ_proj`,
    `norm_fgmresResidual_sub_le_thinQ_diff`.
  - Appendix C, fixed-preconditioner GMRES bound:
    `minimaxResidualPolyError`, `norm_fgmresResidual_fixedPrecond_le`.
  - Theorem 1: `thm_fgmres`.
  - Corollary 2: `fgmresCompletionZ`, `fgmresCompletionH`, `cor_fgmres`.
-/

public section

namespace Papers.arxiv_2406_00809

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Nonlinear-preconditioned Arnoldi basis and FGMRES runs -/

section NonlinearBasis

/-- The nonlinear-preconditioned search-direction matrix $Z_m = [M(v_0), \dots, M(v_{m-1})]$
whose $j$-th column applies $M : (I \to \mathbb{R}) \to (I \to \mathbb{R})$ to column $j$ of
`V : Matrix I (Fin (m + 1)) ℝ`. -/
def nonlinearPrecondBasis {I : Type*} {m : ℕ} (M : (I → ℝ) → (I → ℝ))
    (V : Matrix I (Fin (m + 1)) ℝ) : Matrix I (Fin m) ℝ :=
  Matrix.of fun i j ↦ M (fun r ↦ V r j.castSucc) i

/-- Definitional expansion of `nonlinearPrecondBasis`. -/
theorem nonlinearPrecondBasis_def {I : Type*} {m : ℕ} (M : (I → ℝ) → (I → ℝ))
    (V : Matrix I (Fin (m + 1)) ℝ) :
    nonlinearPrecondBasis M V = Matrix.of fun i j ↦ M (fun r ↦ V r j.castSucc) i := by rfl

/-- Entrywise evaluation of `nonlinearPrecondBasis`. -/
@[simp, grind =] theorem nonlinearPrecondBasis_apply {I : Type*} {m : ℕ}
    (M : (I → ℝ) → (I → ℝ)) (V : Matrix I (Fin (m + 1)) ℝ) (i : I) (j : Fin m) :
    nonlinearPrecondBasis M V i j = M (fun r ↦ V r j.castSucc) i := by rfl

/-- When `M = fun v ↦ B *ᵥ v` is linear, `nonlinearPrecondBasis M V` coincides with the constant
variable-preconditioned basis `Matrix.varPrecondBasis (fun _ ↦ B) V`. -/
theorem nonlinearPrecondBasis_mulVec_eq_varPrecondBasis {I : Type*} [Fintype I] {m : ℕ}
    (B : Matrix I I ℝ) (V : Matrix I (Fin (m + 1)) ℝ) :
    nonlinearPrecondBasis (fun v ↦ B *ᵥ v) V =
      Matrix.varPrecondBasis (fun _ : Fin m ↦ B) V := by
  ext i j; simp [nonlinearPrecondBasis_apply, Matrix.varPrecondBasis_apply]

/-- When `M = fun v ↦ B *ᵥ v` is linear, `nonlinearPrecondBasis M V` equals `B * V.firstCols`. -/
theorem nonlinearPrecondBasis_mulVec_eq_mul_firstCols {I : Type*} [Fintype I] {m : ℕ}
    (B : Matrix I I ℝ) (V : Matrix I (Fin (m + 1)) ℝ) :
    nonlinearPrecondBasis (fun v ↦ B *ᵥ v) V = B * V.firstCols := by
  rw [nonlinearPrecondBasis_mulVec_eq_varPrecondBasis, Matrix.varPrecondBasis_const]

/-- The $m$-step FGMRES approximate solution $x_m = x_0 + Z_m y_{\star}$ minimizing
$\|b - A(x_0 + Z_m y)\|_2 = \|\beta e_0 - \overline{H}_m y\|_2$. -/
noncomputable def fgmresIterate {I : Type*} {m : ℕ} (x₀ : EuclideanSpace ℝ I)
    (Z : Matrix I (Fin m) ℝ) (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) :
    EuclideanSpace ℝ I :=
  Matrix.fgmresUpdate x₀ Z H β

/-- Definitional expansion of `fgmresIterate`. -/
theorem fgmresIterate_def {I : Type*} {m : ℕ} (x₀ : EuclideanSpace ℝ I)
    (Z : Matrix I (Fin m) ℝ) (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) :
    fgmresIterate x₀ Z H β = Matrix.fgmresUpdate x₀ Z H β := by rfl

/-- The $m$-step FGMRES residual vector $r_m = b - A x_m$. -/
noncomputable def fgmresResidual {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (Z : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) : EuclideanSpace ℝ I :=
  A.linearResidual b (fgmresIterate x₀ Z H β)

/-- Definitional expansion of `fgmresResidual`. -/
theorem fgmresResidual_def {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (Z : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) :
    fgmresResidual A b x₀ Z H β = A.linearResidual b (fgmresIterate x₀ Z H β) := by rfl

/-- Unrestarted, breakdown-free $m$-step FGMRES run predicate:
- `A.IsFlexibleArnoldi (nonlinearPrecondBasis M V) V H` ($A Z_m = V_{m+1} \overline{H}_m$ with
  orthonormal columns $V_{m+1}$ and rectangular upper Hessenberg $\overline{H}_m$);
- initial residual alignment $b - A x_0 = \beta v_0$;
- no breakdown on the subdiagonal: $H_{j+1, j} \ne 0$ whenever $j + 1 < m$ or $m < |I|$. -/
def IsUnrestartedFGMRESRun {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (M : (I → ℝ) → (I → ℝ))
    (V : Matrix I (Fin (m + 1)) ℝ) (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) : Prop :=
  A.IsFlexibleArnoldi (nonlinearPrecondBasis M V) V H ∧
    b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
    ∀ j : Fin m, ((j : ℕ) + 1 < m ∨ m < Fintype.card I) → H j.succ j ≠ 0

/-- Definitional expansion of `IsUnrestartedFGMRESRun`. -/
theorem isUnrestartedFGMRESRun_def {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (M : (I → ℝ) → (I → ℝ))
    (V : Matrix I (Fin (m + 1)) ℝ) (H : Matrix (Fin (m + 1)) (Fin m) ℝ) (β : ℝ) :
    IsUnrestartedFGMRESRun A b x₀ M V H β ↔
      A.IsFlexibleArnoldi (nonlinearPrecondBasis M V) V H ∧
        b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ∀ j : Fin m, ((j : ℕ) + 1 < m ∨ m < Fintype.card I) → H j.succ j ≠ 0 := by rfl

/-- Equivalence characterization of `IsUnrestartedFGMRESRun`. -/
@[grind =] theorem isUnrestartedFGMRESRun_iff {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I} {M : (I → ℝ) → (I → ℝ)}
    {V : Matrix I (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ} :
    IsUnrestartedFGMRESRun A b x₀ M V H β ↔
      A.IsFlexibleArnoldi (nonlinearPrecondBasis M V) V H ∧
        b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ∀ j : Fin m, ((j : ℕ) + 1 < m ∨ m < Fintype.card I) → H j.succ j ≠ 0 := by rfl

/-- For a square real matrix `V : Matrix I (Fin n) ℝ` with `Fintype.card I = n`, column
orthonormality `Vᵀ * V = 1` implies row orthonormality `V * Vᵀ = 1`. -/
theorem mul_transpose_eq_one_of_transpose_mul_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (hn : Fintype.card I = n) {V : Matrix I (Fin n) ℝ} (hV : Vᵀ * V = 1) :
    V * Vᵀ = 1 := by
  let e : I ≃ Fin n := Fintype.equivOfCardEq (hn.trans (Fintype.card_fin n).symm)
  let U : Matrix (Fin n) (Fin n) ℝ := V.submatrix e.symm id
  have hU_left : Uᵀ * U = 1 := by
    ext r s
    have hrs := congr_fun (congr_fun hV r) s
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hrs ⊢
    exact (e.symm.sum_comp fun i ↦ V i r * V i s).trans hrs
  have hU_right : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU_left
  ext i j
  have hij := congr_fun (congr_fun hU_right (e i)) (e j)
  simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, e.injective.eq_iff] at hij ⊢
  simpa using hij

end NonlinearBasis

/-! ### 2. Thin-Q factorization and orthogonal residual projector -/

section ThinQProjector

/-- A matrix $Q \in \mathbb{R}^{I \times m}$ is a *thin-$Q$ factor* of
$B \in \mathbb{R}^{I \times m}$ if $Q$ has orthonormal columns ($Q^\top Q = I_m$) and $B = Q R$
for an invertible $R \in \mathbb{R}^{m \times m}$. -/
def IsThinQFactor {I : Type*} [Fintype I] {m : ℕ}
    (B Q : Matrix I (Fin m) ℝ) : Prop :=
  Q.IsUnitaryCols ∧ ∃ R : Matrix (Fin m) (Fin m) ℝ, IsUnit R ∧ B = Q * R

/-- Definitional expansion of `IsThinQFactor`. -/
theorem isThinQFactor_def {I : Type*} [Fintype I] {m : ℕ}
    (B Q : Matrix I (Fin m) ℝ) :
    IsThinQFactor B Q ↔
      Q.IsUnitaryCols ∧ ∃ R : Matrix (Fin m) (Fin m) ℝ, IsUnit R ∧ B = Q * R := by rfl

/-- Equivalence characterization of `IsThinQFactor`. -/
@[grind =] theorem isThinQFactor_iff {I : Type*} [Fintype I] {m : ℕ}
    {B Q : Matrix I (Fin m) ℝ} :
    IsThinQFactor B Q ↔
      Q.IsUnitaryCols ∧ ∃ R : Matrix (Fin m) (Fin m) ℝ, IsUnit R ∧ B = Q * R := by rfl

/-- Existence of a thin-$Q$ factor for any full-column-rank matrix $B \in \mathbb{R}^{I \times m}$
($\ker(B) = \{0\}$), constructed via positive-definite upper Cholesky factorization
$B^\top B = R^\top R$ and $Q = B R^{-1}$. -/
theorem exists_isThinQFactor_of_ker_eq_bot {I : Type*} [Fintype I] {m : ℕ}
    {B : Matrix I (Fin m) ℝ} (hker : LinearMap.ker B.toEuclideanLin = ⊥) :
    ∃ Q : Matrix I (Fin m) ℝ, IsThinQFactor B Q := by
  classical
  have hinj : Function.Injective B.mulVec := by
    intro x y hxy
    have hlin : B.toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 := by
      have hsub : B *ᵥ (x - y) = 0 := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
          Pi.zero_apply, sub_eq_zero]
        exact congr_fun hxy j
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply, hsub]
    have hmem : WithLp.toLp 2 (x - y) ∈ LinearMap.ker B.toEuclideanLin :=
      LinearMap.mem_ker.mpr hlin
    rw [hker, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp hmem)
  have hpos : (Bᵀ * B).PosDef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := I) (R := ℝ)).conjTranspose_mul_mul_same hinj
  obtain ⟨R, ⟨hRtri, hRpos, hRgram⟩, -⟩ :=
    hpos.existsUnique_isUpperTriangular_transpose_mul_self
  have hRunit : IsUnit R := hRtri.isUnit_of_diag_ne_zero fun i ↦ (hRpos i).ne'
  have hRdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hRunit
  let Q : Matrix I (Fin m) ℝ := B * R⁻¹
  refine ⟨Q, ?_, R, hRunit, ?_⟩
  · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (B * R⁻¹)ᵀ * (B * R⁻¹)
        = (R⁻¹)ᵀ * (Bᵀ * B) * R⁻¹ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((R⁻¹)ᵀ * Rᵀ) * (R * R⁻¹) := by rw [← hRgram]; simp only [Matrix.mul_assoc]
      _ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv R hRdet, Matrix.transpose_one, Matrix.one_mul]
  · dsimp only [Q]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]

/-- Orthogonal projector formula for the $m$-step FGMRES residual: when $Q$ is a thin-$Q$ factor
of $A Z$, $r_m = r_0 - (Q Q^\top) r_0$. -/
theorem fgmresResidual_eq_sub_thinQ_proj {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I} {Z : Matrix I (Fin m) ℝ}
    {V : Matrix I (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ}
    {Q : Matrix I (Fin m) ℝ} (hflex : A.IsFlexibleArnoldi Z V H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hQ : IsThinQFactor (A * Z) Q) :
    fgmresResidual A b x₀ Z H β =
      (b - A.toEuclideanLin x₀) - (Q * Qᵀ).toEuclideanLin (b - A.toEuclideanLin x₀) := by
  rcases hQ with ⟨hQcols, R, hRunit, hAZ_QR⟩
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  let y_star : EuclideanSpace ℝ (Fin m) := Matrix.fgmresCoeff H β
  have hmin : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖(A * Z).toEuclideanLin y_star - r₀‖ ≤ ‖(A * Z).toEuclideanLin y - r₀‖ := by
    intro y
    have hle := hflex.norm_linearResidual_fgmresUpdate_le hres₀ y
    have heq : ∀ w : EuclideanSpace ℝ (Fin m),
        A.linearResidual b (x₀ + Z.toEuclideanLin w) = r₀ - (A * Z).toEuclideanLin w := by
      intro w
      rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub]
      simp only [r₀, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [Matrix.fgmresUpdate_def, heq y_star, heq y,
      norm_sub_rev r₀ ((A * Z).toEuclideanLin y_star),
      norm_sub_rev r₀ ((A * Z).toEuclideanLin y)] at hle
    exact hle
  have hnorm_eq : ((A * Z)ᴴ * (A * Z)).toEuclideanLin y_star = (A * Z)ᴴ.toEuclideanLin r₀ :=
    Matrix.isLeastSquaresSol_iff_normal_eq.mp hmin
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp hQcols
  have hRT_gram : (A * Z)ᴴ * (A * Z) = Rᵀ * R := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAZ_QR]
    calc (Q * R)ᵀ * (Q * R) = Rᵀ * (Qᵀ * Q) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQ_orth, Matrix.mul_one]
  have hRT_rhs : (A * Z)ᴴ = Rᵀ * Qᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAZ_QR, Matrix.transpose_mul]
  rw [hRT_gram, hRT_rhs] at hnorm_eq
  have hRT_det : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose]
    exact R.isUnit_iff_isUnit_det.mp hRunit
  have hRy : R.toEuclideanLin y_star = Qᵀ.toEuclideanLin r₀ := by
    have hmul := congr_arg Rᵀ⁻¹.toEuclideanLin hnorm_eq
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Rᵀ hRT_det, Matrix.one_mul] at hmul
    exact hmul
  have hAZy : (A * Z).toEuclideanLin y_star = (Q * Qᵀ).toEuclideanLin r₀ := by
    rw [hAZ_QR, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hRy,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [fgmresResidual_def, fgmresIterate_def, Matrix.fgmresUpdate_def, Matrix.linearResidual_def,
    map_add, sub_add_eq_sub_sub]
  have hcomp : A.toEuclideanLin (Z.toEuclideanLin y_star) = (A * Z).toEuclideanLin y_star := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hcomp, hAZy]

/-- Residual difference bound in terms of thin-$Q$ orthogonal projectors:
$\|r_m - \widetilde{r}_m\|_2 \le \|Q_m Q_m^\top - \widetilde{Q}_m \widetilde{Q}_m^\top\|_2
\|r_0\|_2$. -/
theorem norm_fgmresResidual_sub_le_thinQ_diff {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I}
    {Z : Matrix I (Fin m) ℝ} {V : Matrix I (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ} {Q : Matrix I (Fin m) ℝ}
    {Ztilde : Matrix I (Fin m) ℝ} {Vtilde : Matrix I (Fin (m + 1)) ℝ}
    {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ} {βtilde : ℝ} {Qtilde : Matrix I (Fin m) ℝ}
    (hflex : A.IsFlexibleArnoldi Z V H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hQ : IsThinQFactor (A * Z) Q)
    (hflextilde : A.IsFlexibleArnoldi Ztilde Vtilde Htilde)
    (hrestilde : b - A.toEuclideanLin x₀ =
      βtilde • Vtilde.toEuclideanLin (EuclideanSpace.single 0 1))
    (hQtilde : IsThinQFactor (A * Ztilde) Qtilde) :
    ‖fgmresResidual A b x₀ Z H β - fgmresResidual A b x₀ Ztilde Htilde βtilde‖ ≤
      ‖Q * Qᵀ - Qtilde * Qtildeᵀ‖ * ‖b - A.toEuclideanLin x₀‖ := by
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  rw [fgmresResidual_eq_sub_thinQ_proj hflex hres₀ hQ,
    fgmresResidual_eq_sub_thinQ_proj hflextilde hrestilde hQtilde]
  have hsub_lin : (Q * Qᵀ - Qtilde * Qtildeᵀ).toEuclideanLin r₀ =
      (Q * Qᵀ).toEuclideanLin r₀ - (Qtilde * Qtildeᵀ).toEuclideanLin r₀ := by
    apply WithLp.ofLp_injective 2; ext i
    simp [Matrix.toLpLin_apply]
  have hdiff : (r₀ - (Q * Qᵀ).toEuclideanLin r₀) - (r₀ - (Qtilde * Qtildeᵀ).toEuclideanLin r₀) =
      -((Q * Qᵀ - Qtilde * Qtildeᵀ).toEuclideanLin r₀) := by
    rw [hsub_lin]; abel
  rw [hdiff, norm_neg]
  exact (Q * Qᵀ - Qtilde * Qtildeᵀ).l2_opNorm_mulVec r₀

end ThinQProjector

/-! ### 3. Minimax residual-polynomial error and fixed-preconditioner GMRES bound -/

section MinimaxAndFixedPrecond

/-- The minimax residual-polynomial approximation error
$\epsilon^{(m)}(\Lambda) = \inf_{p \in \mathcal{P}_m^{(1)}(\mathbb{C})} \sup_i |p(d_i)|$,
computed in $\mathbb{R}_{\ge 0}^\infty$ before taking `.toReal` so that unbounded polynomials
evaluate to $\top$ rather than collapsing to $0$. -/
noncomputable def minimaxResidualPolyError {n : Type*} (d : n → ℂ) (m : ℕ) : ℝ :=
  (⨅ p ∈ Polynomial.residualPolySet ℂ m, ⨆ i : n, ENNReal.ofReal ‖p.eval (d i)‖).toReal

/-- Definitional expansion of `minimaxResidualPolyError`. -/
theorem minimaxResidualPolyError_def {n : Type*} (d : n → ℂ) (m : ℕ) :
    minimaxResidualPolyError d m =
      (⨅ p ∈ Polynomial.residualPolySet ℂ m,
        ⨆ i : n, ENNReal.ofReal ‖p.eval (d i)‖).toReal := by
  rfl

/-- `minimaxResidualPolyError d m` is always nonnegative. -/
theorem minimaxResidualPolyError_nonneg {n : Type*} (d : n → ℂ) (m : ℕ) :
    0 ≤ minimaxResidualPolyError d m :=
  ENNReal.toReal_nonneg

/-- Upper bound on `minimaxResidualPolyError d m` from any bounded witness polynomial
$p \in \mathcal{P}_m^{(1)}(\mathbb{C})$. -/
theorem minimaxResidualPolyError_le_of_mem_residualPolySet {n : Type*} (d : n → ℂ)
    {m : ℕ} {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ m)
    (hbdd : BddAbove (Set.range fun i : n ↦ ‖p.eval (d i)‖)) :
    minimaxResidualPolyError d m ≤ ⨆ i : n, ‖p.eval (d i)‖ := by
  have hle : (⨅ q ∈ Polynomial.residualPolySet ℂ m, ⨆ i : n, ENNReal.ofReal ‖q.eval (d i)‖) ≤
      ENNReal.ofReal (⨆ i : n, ‖p.eval (d i)‖) :=
    (iInf₂_le p hp).trans (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd i))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.iSup_nonneg fun i ↦ norm_nonneg _))

/-- `minimaxResidualPolyError d m` is at most `1` (witnessed by $p = 1$). -/
theorem minimaxResidualPolyError_le_one {n : Type*} (d : n → ℂ) (m : ℕ) :
    minimaxResidualPolyError d m ≤ 1 := by
  have h : (⨅ p ∈ Polynomial.residualPolySet ℂ m,
      ⨆ i : n, ENNReal.ofReal ‖p.eval (d i)‖) ≤ 1 :=
    (iInf₂_le (1 : ℂ[X]) (Polynomial.one_mem_residualPolySet m)).trans (iSup_le fun _ ↦ by simp)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one

private lemma le_minimaxResidualPolyError {n : Type*} {d : n → ℂ} {m : ℕ} {c : ℝ}
    (hc : ∀ p ∈ Polynomial.residualPolySet ℂ m, ∃ i : n, c ≤ ‖p.eval (d i)‖) :
    c ≤ minimaxResidualPolyError d m := by
  have hne : (⨅ p ∈ Polynomial.residualPolySet ℂ m,
      ⨆ i : n, ENNReal.ofReal ‖p.eval (d i)‖) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((iInf₂_le (1 : ℂ[X]) (Polynomial.one_mem_residualPolySet m)).trans (iSup_le fun _ ↦ by simp))
  have hle : ENNReal.ofReal c ≤
      ⨅ p ∈ Polynomial.residualPolySet ℂ m, ⨆ i : n, ENNReal.ofReal ‖p.eval (d i)‖ :=
    le_iInf₂ fun p hp ↦ let ⟨i, hi⟩ := hc p hp
      (ENNReal.ofReal_le_ofReal hi).trans (le_iSup (fun j : n ↦ ENNReal.ofReal ‖p.eval (d j)‖) i)
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle

private noncomputable def toComplexEuclidean {I : Type*} (v : EuclideanSpace ℝ I) :
    EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)

private lemma norm_toComplexEuclidean {I : Type*} [Fintype I] (v : EuclideanSpace ℝ I) :
    ‖toComplexEuclidean v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toComplexEuclidean, Complex.norm_real]

private lemma toComplexEuclidean_toEuclideanLin {I J : Type*} [Fintype J]
    [DecidableEq J] (C : Matrix I J ℝ) (y : EuclideanSpace ℝ J) :
    toComplexEuclidean (C.toEuclideanLin y) =
      (C.map (algebraMap ℝ ℂ)).toEuclideanLin (toComplexEuclidean y) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toComplexEuclidean, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toComplexEuclidean_eq_zero {I : Type*} [Fintype I]
    {u v : EuclideanSpace ℝ I} (h : ⟪u, v⟫_ℝ = 0) :
    ⟪toComplexEuclidean u, toComplexEuclidean v⟫_ℂ = 0 := by
  have hreal : ∑ i : I, v.ofLp i * u.ofLp i = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h
  have hsum : (∑ i : I, (v.ofLp i : ℂ) * (u.ofLp i : ℂ)) =
      ((∑ i : I, v.ofLp i * u.ofLp i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toComplexEuclidean, dotProduct, WithLp.ofLp_toLp, Pi.star_apply,
    RCLike.star_def, Complex.conj_ofReal]
  rw [hsum, hreal, Complex.ofReal_zero]

private lemma aeval_map_algebraMap_toComplexEuclidean {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (q : ℝ[X]) (v : EuclideanSpace ℝ I) :
    (aeval (B.map (algebraMap ℝ ℂ)) (q.map (algebraMap ℝ ℂ))).toEuclideanLin
        (toComplexEuclidean v) =
      toComplexEuclidean (WithLp.toLp 2 ((aeval B q) *ᵥ v.ofLp)) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, hp₁, hp₂]
    apply WithLp.ofLp_injective 2; ext i
    simp [toComplexEuclidean, Matrix.add_mulVec]
  | monomial k c =>
    have hpow : (B.map (algebraMap ℝ ℂ)) ^ k = (B ^ k).map (algebraMap ℝ ℂ) := by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
      | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, hpow]
    apply WithLp.ofLp_injective 2; ext i
    simp [toComplexEuclidean, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Algebra.algebraMap_eq_smul_one]

private lemma pow_mulVec_col_zero_mem_range_firstCols {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {B : Matrix I I ℝ} {Vtilde : Matrix I (Fin (m + 1)) ℝ}
    {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hHtilde : Htilde.IsRectUpperHessenberg)
    (hBH : B * Vtilde.firstCols = Vtilde * Htilde) :
    ∀ k : ℕ, k < m →
      ∃ u : Fin m → ℝ, (∀ t : Fin m, k < (t : ℕ) → u t = 0) ∧
        (B ^ k) *ᵥ (fun r ↦ Vtilde r 0) = Vtilde.firstCols *ᵥ u := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨Pi.single ⟨0, hk⟩ 1, fun t ht ↦ ?_, ?_⟩
    · exact Pi.single_eq_of_ne (fun h ↦ by simp [h] at ht) _
    · ext i
      simp [Matrix.mulVec, dotProduct, Matrix.firstCols_apply, Pi.single_apply, Matrix.one_apply]
  | succ k ih =>
    obtain ⟨u, hsupp, hu⟩ := ih (Nat.lt_of_succ_lt hk)
    let u' : Fin m → ℝ := fun t ↦
      if (t : ℕ) ≤ k + 1 then ∑ s : Fin m, Htilde t.castSucc s * u s else 0
    refine ⟨u', fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec, hBH]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.firstCols_apply]
    have hswap : (∑ s : Fin m, (∑ l : Fin (m + 1), Vtilde i l * Htilde l s) * u s) =
        ∑ l : Fin (m + 1), Vtilde i l * ∑ s : Fin m, Htilde l s * u s := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    symm
    refine Finset.sum_of_injOn Fin.castSucc
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun t _ ↦ ?_)
    · have hl_ge : m ≤ (l : ℕ) := by
        by_contra hlt
        exact hl ⟨⟨l.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hzero : (∑ s : Fin m, Htilde l s * u s) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hs : k < (s : ℕ)
        · rw [hsupp s hs, mul_zero]
        · rw [Matrix.isRectUpperHessenberg_iff.mp hHtilde l s (by omega), zero_mul]
      rw [hzero, mul_zero]
    · dsimp only [u']
      split_ifs with ht
      · rw [mul_comm]
      · have hzero : (∑ s : Fin m, Htilde t.castSucc s * u s) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hs : k < (s : ℕ)
          · rw [hsupp s hs, mul_zero]
          · rw [Matrix.isRectUpperHessenberg_iff.mp hHtilde t.castSucc s (by simp; omega), zero_mul]
        rw [hzero]

private lemma aeval_degreeLT_mulVec_col_zero_mem_range_firstCols {I : Type*} [Fintype I]
    [DecidableEq I] {m : ℕ} {B : Matrix I I ℝ} {Vtilde : Matrix I (Fin (m + 1)) ℝ}
    {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hHtilde : Htilde.IsRectUpperHessenberg)
    (hBH : B * Vtilde.firstCols = Vtilde * Htilde)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ m) :
    ∃ u : Fin m → ℝ, (aeval B q) *ᵥ (fun r ↦ Vtilde r 0) = Vtilde.firstCols *ᵥ u := by
  have hspan : ∀ k ≤ m, ∀ r : ℝ[X], r ∈ Polynomial.degreeLT ℝ k →
      ∃ u : Fin m → ℝ, (aeval B r) *ᵥ (fun idx ↦ Vtilde idx 0) = Vtilde.firstCols *ᵥ u := by
    intro k hk
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by
        ext j
        rw [Polynomial.coeff_zero]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hr).trans_le (WithBot.coe_le_coe.mpr (Nat.zero_le j)))
      subst hr0
      exact ⟨0, by simp⟩
    | succ k ih =>
      intro r hr
      let r₀ : ℝ[X] := r - C (r.coeff k) * X ^ k
      have hr₀ : r₀ ∈ Polynomial.degreeLT ℝ k := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        simp only [r₀, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le hj with rfl | hgt
        · simp
        · have hrj : r.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.mem_degreeLT.mp hr).trans_le
                (WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt hgt)))
          have hne : j ≠ k := by omega
          simp [hrj, hne]
      obtain ⟨u₀, hu₀⟩ := ih (Nat.le_of_succ_le hk) r₀ hr₀
      obtain ⟨uk, -, huk⟩ := pow_mulVec_col_zero_mem_range_firstCols hHtilde hBH k hk
      refine ⟨r.coeff k • uk + u₀, ?_⟩
      have hr_eq : r = C (r.coeff k) * X ^ k + r₀ := by simp [r₀]
      conv_lhs => rw [hr_eq]
      rw [map_add, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.add_mulVec, Matrix.smul_mulVec, huk, hu₀,
        Matrix.mulVec_add, Matrix.mulVec_smul]
  exact hspan m le_rfl q hq

private lemma norm_aeval_toComplexEuclidean_le_of_conj_diagonal {I : Type*} [Fintype I]
    [DecidableEq I] {B_ℂ X : Matrix I I ℂ} {d : I → ℂ}
    (hX : IsUnit X) (hB_diag : B_ℂ = X * Matrix.diagonal d * X⁻¹)
    (p : ℂ[X]) (r₀ : EuclideanSpace ℝ I) :
    ‖(aeval B_ℂ p).toEuclideanLin (toComplexEuclidean r₀)‖ ≤
      X.l2CondNumber * (⨆ i : I, ‖p.eval (d i)‖) * ‖r₀‖ := by
  have hdiag_norm : ‖Matrix.diagonal fun i : I ↦ p.eval (d i)‖ ≤ ⨆ i : I, ‖p.eval (d i)‖ :=
    (Matrix.l2_opNorm_diagonal (fun i : I ↦ p.eval (d i))).trans_le
      ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg _)).mpr fun i ↦
        le_ciSup (f := fun j : I ↦ ‖p.eval (d j)‖) (Finite.bddAbove_range _) i)
  have hpB_norm : ‖aeval B_ℂ p‖ ≤ X.l2CondNumber * (⨆ i : I, ‖p.eval (d i)‖) := by
    rw [Matrix.aeval_conj_diagonal hX d hB_diag p, Matrix.l2CondNumber_def]
    calc ‖X * Matrix.diagonal (fun i : I ↦ p.eval (d i)) * X⁻¹‖
        ≤ ‖X‖ * ‖Matrix.diagonal (fun i : I ↦ p.eval (d i))‖ * ‖X⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖X‖ * (⨆ i : I, ‖p.eval (d i)‖) * ‖X⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖X‖ * ‖X⁻¹‖ * (⨆ i : I, ‖p.eval (d i)‖) := by ring
  exact ((aeval B_ℂ p).l2_opNorm_mulVec (toComplexEuclidean r₀)).trans (by
    rw [norm_toComplexEuclidean]
    exact mul_le_mul_of_nonneg_right hpB_norm (norm_nonneg r₀))

private lemma norm_fgmresResidual_fixedPrecond_le_poly {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {A Mtilde : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I}
    {Vtilde : Matrix I (Fin (m + 1)) ℝ} {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ}
    {βtilde : ℝ} {X : Matrix I I ℂ} {d : I → ℂ}
    (hflextilde : A.IsFlexibleArnoldi (Mtilde * Vtilde.firstCols) Vtilde Htilde)
    (hrestilde : b - A.toEuclideanLin x₀ =
      βtilde • Vtilde.toEuclideanLin (EuclideanSpace.single 0 1))
    (hX : IsUnit X)
    (hdiag : X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X = Matrix.diagonal d)
    (p : ℂ[X]) (hp : p ∈ Polynomial.residualPolySet ℂ m) :
    ‖fgmresResidual A b x₀ (Mtilde * Vtilde.firstCols) Htilde βtilde‖ ≤
      X.l2CondNumber * (⨆ i : I, ‖p.eval (d i)‖) * ‖b - A.toEuclideanLin x₀‖ := by
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  let Ztilde : Matrix I (Fin m) ℝ := Mtilde * Vtilde.firstCols
  let rtilde : EuclideanSpace ℝ I := fgmresResidual A b x₀ Ztilde Htilde βtilde
  have hXdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hAM_diag : (A * Mtilde).map (algebraMap ℝ ℂ) = X * Matrix.diagonal d * X⁻¹ := by
    calc (A * Mtilde).map (algebraMap ℝ ℂ)
        = X * (X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X) * X⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXdet,
            Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXdet, Matrix.mul_one]
      _ = X * Matrix.diagonal d * X⁻¹ := by rw [hdiag]
  have horth_real : ∀ y : EuclideanSpace ℝ (Fin m),
      ⟪rtilde, (A * Ztilde).toEuclideanLin y⟫_ℝ = 0 := by
    intro y
    let y_star := Matrix.fgmresCoeff Htilde βtilde
    have hnorm_eq : ((A * Ztilde)ᴴ * (A * Ztilde)).toEuclideanLin y_star =
        (A * Ztilde)ᴴ.toEuclideanLin r₀ :=
      Matrix.isLeastSquaresSol_iff_normal_eq.mp (by
        intro y'
        have hle := hflextilde.norm_linearResidual_fgmresUpdate_le hrestilde y'
        have heq : ∀ w : EuclideanSpace ℝ (Fin m),
            A.linearResidual b (x₀ + Ztilde.toEuclideanLin w) =
              r₀ - (A * Ztilde).toEuclideanLin w := by
          intro w
          rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub]
          simp only [r₀, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rw [Matrix.fgmresUpdate_def, heq y_star, heq y',
          norm_sub_rev r₀ ((A * Ztilde).toEuclideanLin y_star),
          norm_sub_rev r₀ ((A * Ztilde).toEuclideanLin y')] at hle
        exact hle)
    have hrtilde_eq : rtilde = r₀ - (A * Ztilde).toEuclideanLin y_star := by
      dsimp only [rtilde]
      rw [fgmresResidual_def, fgmresIterate_def, Matrix.fgmresUpdate_def,
        Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub]
      simp only [r₀, y_star, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hrtilde_eq, inner_sub_left]
    have hadj : ⟪(A * Ztilde).toEuclideanLin y_star, (A * Ztilde).toEuclideanLin y⟫_ℝ =
        ⟪((A * Ztilde)ᴴ * (A * Ztilde)).toEuclideanLin y_star, y⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [hadj, hnorm_eq, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact sub_self _
  have hflex_prop := Matrix.isFlexibleArnoldi_iff.mp hflextilde
  have hBH : (A * Mtilde) * Vtilde.firstCols = Vtilde * Htilde := by
    rw [Matrix.mul_assoc]; exact hflex_prop.2.2
  obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
  let q_re : ℝ[X] := ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).re
  let q_im : ℝ[X] := ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).im
  have hsum_coeff : ∀ (f : ℕ → ℝ) (k : ℕ),
      (∑ x ∈ q.support, Polynomial.monomial x (f x)).coeff k =
        if k ∈ q.support then f k else 0 := by
    intro f k
    induction q.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
      by_cases hka : a = k
      · subst hka; simp [ha]
      · simp [Ne.symm hka]
  have hq_re_coeff : ∀ k : ℕ, q_re.coeff k = (q.coeff k).re := fun k ↦ by
    rw [show q_re = ∑ x ∈ q.support, Polynomial.monomial x (q.coeff x).re from rfl, hsum_coeff]
    split_ifs with hk
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hk, Complex.zero_re]
  have hq_im_coeff : ∀ k : ℕ, q_im.coeff k = (q.coeff k).im := fun k ↦ by
    rw [show q_im = ∑ x ∈ q.support, Polynomial.monomial x (q.coeff x).im from rfl, hsum_coeff]
    split_ifs with hk
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hk, Complex.zero_im]
  have hq_re_deg : q_re ∈ Polynomial.degreeLT ℝ m := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    have hqk : q.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hq).trans_le (WithBot.coe_le_coe.mpr hk))
    rw [hq_re_coeff, hqk, Complex.zero_re]
  have hq_im_deg : q_im ∈ Polynomial.degreeLT ℝ m := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    have hqk : q.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hq).trans_le (WithBot.coe_le_coe.mpr hk))
    rw [hq_im_coeff, hqk, Complex.zero_im]
  obtain ⟨u_re, hu_re⟩ :=
    aeval_degreeLT_mulVec_col_zero_mem_range_firstCols hflex_prop.2.1 hBH hq_re_deg
  obtain ⟨u_im, hu_im⟩ :=
    aeval_degreeLT_mulVec_col_zero_mem_range_firstCols hflex_prop.2.1 hBH hq_im_deg
  let y_re : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (βtilde • u_re)
  let y_im : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (βtilde • u_im)
  let w_re : EuclideanSpace ℝ I := (A * Ztilde).toEuclideanLin y_re
  let w_im : EuclideanSpace ℝ I := (A * Ztilde).toEuclideanLin y_im
  let w_ℂ : EuclideanSpace ℂ I := toComplexEuclidean w_re + Complex.I • toComplexEuclidean w_im
  have horth_ℂ : ⟪toComplexEuclidean rtilde, w_ℂ⟫_ℂ = 0 := by
    simp only [w_ℂ, inner_add_right, inner_smul_right]
    rw [inner_toComplexEuclidean_eq_zero (horth_real y_re),
      inner_toComplexEuclidean_eq_zero (horth_real y_im)]
    ring
  have hq_split : q =
      Polynomial.map (algebraMap ℝ ℂ) q_re + Complex.I • Polynomial.map (algebraMap ℝ ℂ) q_im := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, hq_re_coeff, hq_im_coeff]
    simpa [mul_comm] using (Complex.re_add_im (q.coeff k)).symm
  have hr₀_v0 : r₀.ofLp = βtilde • (fun r ↦ Vtilde r 0) := by
    have h := congr_arg WithLp.ofLp hrestilde
    ext i
    simpa [r₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using congr_fun h i
  have hw_re_eq :
      w_re = WithLp.toLp 2 ((A * Mtilde) *ᵥ ((aeval (A * Mtilde) q_re) *ᵥ r₀.ofLp)) := by
    apply WithLp.ofLp_injective 2
    rw [hr₀_v0, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_re]
    simp [w_re, y_re, Ztilde, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mulVec_smul]
  have hw_im_eq :
      w_im = WithLp.toLp 2 ((A * Mtilde) *ᵥ ((aeval (A * Mtilde) q_im) *ᵥ r₀.ofLp)) := by
    apply WithLp.ofLp_injective 2
    rw [hr₀_v0, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_im]
    simp [w_im, y_im, Ztilde, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mulVec_smul]
  let B_ℂ : Matrix I I ℂ := (A * Mtilde).map (algebraMap ℝ ℂ)
  have hq_act : (aeval B_ℂ q).toEuclideanLin (toComplexEuclidean r₀) =
      toComplexEuclidean (WithLp.toLp 2 ((aeval (A * Mtilde) q_re) *ᵥ r₀.ofLp)) +
        Complex.I • toComplexEuclidean (WithLp.toLp 2 ((aeval (A * Mtilde) q_im) *ᵥ r₀.ofLp)) := by
    rw [hq_split, map_add, map_smul, map_add Matrix.toEuclideanLin,
      map_smul Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
      aeval_map_algebraMap_toComplexEuclidean (A * Mtilde) q_re r₀,
      aeval_map_algebraMap_toComplexEuclidean (A * Mtilde) q_im r₀]
  have hXq_act : (aeval B_ℂ (Polynomial.X * q)).toEuclideanLin (toComplexEuclidean r₀) = w_ℂ := by
    rw [map_mul, aeval_X, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hq_act, map_add, map_smul]
    have h1 : B_ℂ.toEuclideanLin
        (toComplexEuclidean (WithLp.toLp 2 ((aeval (A * Mtilde) q_re) *ᵥ r₀.ofLp))) =
        toComplexEuclidean w_re := by
      rw [hw_re_eq, ← toComplexEuclidean_toEuclideanLin]; rfl
    have h2 : B_ℂ.toEuclideanLin
        (toComplexEuclidean (WithLp.toLp 2 ((aeval (A * Mtilde) q_im) *ᵥ r₀.ofLp))) =
        toComplexEuclidean w_im := by
      rw [hw_im_eq, ← toComplexEuclidean_toEuclideanLin]; rfl
    simp only [w_ℂ, h1, h2]
  have hp_apply : (aeval B_ℂ (1 - Polynomial.X * q)).toEuclideanLin (toComplexEuclidean r₀) =
      toComplexEuclidean r₀ - w_ℂ := by
    rw [map_sub, map_one, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hXq_act]
  have hrtilde_le :
      ‖rtilde‖ ≤ ‖(aeval B_ℂ (1 - Polynomial.X * q)).toEuclideanLin (toComplexEuclidean r₀)‖ := by
    rw [hp_apply, ← norm_toComplexEuclidean rtilde]
    have hr₀_eq : toComplexEuclidean r₀ - w_ℂ = toComplexEuclidean rtilde +
        (toComplexEuclidean (r₀ - rtilde) - w_ℂ) := by
      apply WithLp.ofLp_injective 2; ext i; simp [toComplexEuclidean]; ring
    have horth_diff : ⟪toComplexEuclidean rtilde,
        toComplexEuclidean (r₀ - rtilde) - w_ℂ⟫_ℂ = 0 := by
      have hry : r₀ - rtilde = (A * Ztilde).toEuclideanLin (Matrix.fgmresCoeff Htilde βtilde) := by
        dsimp only [rtilde]
        rw [fgmresResidual_def, fgmresIterate_def, Matrix.fgmresUpdate_def,
          Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub]
        simp only [r₀, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        abel
      rw [inner_sub_right, hry,
        inner_toComplexEuclidean_eq_zero (horth_real (Matrix.fgmresCoeff Htilde βtilde)),
        horth_ℂ, sub_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (toComplexEuclidean rtilde) (toComplexEuclidean (r₀ - rtilde) - w_ℂ) horth_diff
    rw [← hr₀_eq] at hpyth
    have hsq : ‖toComplexEuclidean rtilde‖ ^ 2 ≤ ‖toComplexEuclidean r₀ - w_ℂ‖ ^ 2 := by
      nlinarith [sq_nonneg ‖toComplexEuclidean (r₀ - rtilde) - w_ℂ‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact hrtilde_le.trans
    (norm_aeval_toComplexEuclidean_le_of_conj_diagonal hX hAM_diag (1 - Polynomial.X * q) r₀)

/-- **Fixed-preconditioner GMRES convergence bound** (Appendix C): when FGMRES is run
with a fixed preconditioner matrix $\widetilde{M}$ and $A \widetilde{M}$ is diagonalized over
$\mathbb{C}$ as $X^{-1} (A \widetilde{M}) X = \mathrm{diag}(d)$,
$\|\widetilde{r}_m\|_2 \le \kappa_2(X) \epsilon^{(m)}(d) \|r_0\|_2$. -/
theorem norm_fgmresResidual_fixedPrecond_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A Mtilde : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I}
    {Vtilde : Matrix I (Fin (m + 1)) ℝ} {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ}
    {βtilde : ℝ} {X : Matrix I I ℂ} {d : I → ℂ}
    (hflextilde : A.IsFlexibleArnoldi (Mtilde * Vtilde.firstCols) Vtilde Htilde)
    (hrestilde : b - A.toEuclideanLin x₀ =
      βtilde • Vtilde.toEuclideanLin (EuclideanSpace.single 0 1))
    (hX : IsUnit X)
    (hdiag : X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X = Matrix.diagonal d) :
    ‖fgmresResidual A b x₀ (Mtilde * Vtilde.firstCols) Htilde βtilde‖ ≤
      X.l2CondNumber * minimaxResidualPolyError d m * ‖b - A.toEuclideanLin x₀‖ := by
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  let rtilde : EuclideanSpace ℝ I :=
    fgmresResidual A b x₀ (Mtilde * Vtilde.firstCols) Htilde βtilde
  by_cases hI : Nonempty I
  · have : Nonempty I := hI
    have hpoly_bound :=
      norm_fgmresResidual_fixedPrecond_le_poly hflextilde hrestilde hX hdiag
    have hnonneg_fac : 0 ≤ X.l2CondNumber * ‖r₀‖ :=
      mul_nonneg X.l2CondNumber_nonneg (norm_nonneg r₀)
    by_cases hfac0 : X.l2CondNumber * ‖r₀‖ = 0
    · have h1 := hpoly_bound 1 (Polynomial.one_mem_residualPolySet m)
      have hmul0 : X.l2CondNumber * (⨆ i : I, ‖(1 : ℂ[X]).eval (d i)‖) * ‖r₀‖ = 0 := by
        calc X.l2CondNumber * (⨆ i : I, ‖(1 : ℂ[X]).eval (d i)‖) * ‖r₀‖
            = (X.l2CondNumber * ‖r₀‖) * (⨆ i : I, ‖(1 : ℂ[X]).eval (d i)‖) := by ring
          _ = 0 := by rw [hfac0, zero_mul]
      rw [hmul0] at h1
      have hrt0 : ‖rtilde‖ = 0 := le_antisymm h1 (norm_nonneg _)
      change ‖rtilde‖ ≤ _
      rw [hrt0]
      exact mul_nonneg (mul_nonneg X.l2CondNumber_nonneg (minimaxResidualPolyError_nonneg d m))
        (norm_nonneg r₀)
    · have hfac_pos : 0 < X.l2CondNumber * ‖r₀‖ := lt_of_le_of_ne hnonneg_fac (Ne.symm hfac0)
      have hdiv_le : ‖rtilde‖ / (X.l2CondNumber * ‖r₀‖) ≤ minimaxResidualPolyError d m := by
        refine le_minimaxResidualPolyError fun p hp ↦ ?_
        have hp_le : ‖rtilde‖ / (X.l2CondNumber * ‖r₀‖) ≤ ⨆ i : I, ‖p.eval (d i)‖ := by
          rw [div_le_iff₀ hfac_pos]
          calc ‖rtilde‖ ≤ X.l2CondNumber * (⨆ i : I, ‖p.eval (d i)‖) * ‖r₀‖ := hpoly_bound p hp
            _ = (⨆ i : I, ‖p.eval (d i)‖) * (X.l2CondNumber * ‖r₀‖) := by ring
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : I ↦ ‖p.eval (d i)‖)
        exact ⟨i, hi ▸ hp_le⟩
      rw [div_le_iff₀ hfac_pos] at hdiv_le
      change ‖rtilde‖ ≤ _
      calc ‖rtilde‖ ≤ minimaxResidualPolyError d m * (X.l2CondNumber * ‖r₀‖) := hdiv_le
        _ = X.l2CondNumber * minimaxResidualPolyError d m * ‖r₀‖ := by ring
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have hrt0 : rtilde = 0 := by
      apply WithLp.ofLp_injective 2; ext i; exact False.elim (IsEmpty.false i)
    change ‖rtilde‖ ≤ _
    rw [hrt0, norm_zero]
    exact mul_nonneg (mul_nonneg X.l2CondNumber_nonneg (minimaxResidualPolyError_nonneg d m))
      (norm_nonneg r₀)

end MinimaxAndFixedPrecond

/-! ### 4. Main FGMRES convergence theorem (Theorem 1) -/

section MainTheorem

/-- **Theorem 1**: Suppose FGMRES is run without restart and without
breakdown for $m$ steps with preconditioner $M$, producing
$Z_m = \text{nonlinearPrecondBasis}(M, V)$ with thin-$Q$ factor $Q_m$ of $A Z_m$. For any fixed
preconditioner matrix $\widetilde{M}$ producing $\widetilde{Z}_m = \widetilde{M} \widetilde{V}_m$
with thin-$Q$ factor $\widetilde{Q}_m$ of $A \widetilde{Z}_m$ such that $A \widetilde{M}$ is
diagonalized over $\mathbb{C}$ as $X^{-1} (A \widetilde{M}) X = \mathrm{diag}(d)$,
$$\|r_m\|_2 \le \kappa_2(X) \epsilon^{(m)}(d) \|r_0\|_2 +
  \|Q_m Q_m^\top - \widetilde{Q}_m \widetilde{Q}_m^\top\|_2 \|r_0\|_2.$$ -/
theorem thm_fgmres {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I}
    {M : (I → ℝ) → (I → ℝ)} {V : Matrix I (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ} {Q : Matrix I (Fin m) ℝ}
    {Mtilde : Matrix I I ℝ} {Vtilde : Matrix I (Fin (m + 1)) ℝ}
    {Htilde : Matrix (Fin (m + 1)) (Fin m) ℝ} {βtilde : ℝ} {Qtilde : Matrix I (Fin m) ℝ}
    {X : Matrix I I ℂ} {d : I → ℂ}
    (hrun : IsUnrestartedFGMRESRun A b x₀ M V H β)
    (hQ : IsThinQFactor (A * nonlinearPrecondBasis M V) Q)
    (hrun_tilde : IsUnrestartedFGMRESRun A b x₀ (fun v ↦ Mtilde *ᵥ v) Vtilde Htilde βtilde)
    (hQtilde : IsThinQFactor (A * nonlinearPrecondBasis (fun v ↦ Mtilde *ᵥ v) Vtilde) Qtilde)
    (hX : IsUnit X)
    (hdiag : X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X = Matrix.diagonal d) :
    ‖fgmresResidual A b x₀ (nonlinearPrecondBasis M V) H β‖ ≤
      X.l2CondNumber * minimaxResidualPolyError d m * ‖b - A.toEuclideanLin x₀‖ +
        ‖Q * Qᵀ - Qtilde * Qtildeᵀ‖ * ‖b - A.toEuclideanLin x₀‖ := by
  let Z := nonlinearPrecondBasis M V
  let Ztilde := Mtilde * Vtilde.firstCols
  have hZtilde_eq : nonlinearPrecondBasis (fun v ↦ Mtilde *ᵥ v) Vtilde = Ztilde :=
    nonlinearPrecondBasis_mulVec_eq_mul_firstCols Mtilde Vtilde
  have hflextilde : A.IsFlexibleArnoldi Ztilde Vtilde Htilde := hZtilde_eq ▸ hrun_tilde.1
  have hQtilde' : IsThinQFactor (A * Ztilde) Qtilde := hZtilde_eq ▸ hQtilde
  calc ‖fgmresResidual A b x₀ Z H β‖
      = ‖fgmresResidual A b x₀ Ztilde Htilde βtilde +
          (fgmresResidual A b x₀ Z H β - fgmresResidual A b x₀ Ztilde Htilde βtilde)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖fgmresResidual A b x₀ Ztilde Htilde βtilde‖ +
          ‖fgmresResidual A b x₀ Z H β - fgmresResidual A b x₀ Ztilde Htilde βtilde‖ :=
        norm_add_le _ _
    _ ≤ X.l2CondNumber * minimaxResidualPolyError d m * ‖b - A.toEuclideanLin x₀‖ +
          ‖Q * Qᵀ - Qtilde * Qtildeᵀ‖ * ‖b - A.toEuclideanLin x₀‖ :=
        add_le_add
          (norm_fgmresResidual_fixedPrecond_le hflextilde hrun_tilde.2.1 hX hdiag)
          (norm_fgmresResidual_sub_le_thinQ_diff hrun.1 hrun.2.1 hQ
            hflextilde hrun_tilde.2.1 hQtilde')

end MainTheorem

/-! ### 5. Completion convergence corollary (Corollary 2) -/

section CompletionCorollary

/-- The $m$-step search-direction matrix extracted from a full-run completion basis
$Z \in \mathbb{R}^{I \times n}$: equals the leading $m$ columns of $Z$ for $m \le n$, and pads
with zero columns for $m > n$ (where the FGMRES iterate stabilizes at $x_n$). -/
def fgmresCompletionZ {I : Type*} {n : ℕ} (Z : Matrix I (Fin n) ℝ) (m : ℕ) :
    Matrix I (Fin m) ℝ :=
  Matrix.of fun (i : I) (j : Fin m) ↦ if hj : (j : ℕ) < n then Z i ⟨j.1, hj⟩ else 0

/-- Definitional expansion of `fgmresCompletionZ`. -/
theorem fgmresCompletionZ_def {I : Type*} {n : ℕ} (Z : Matrix I (Fin n) ℝ) (m : ℕ) :
    fgmresCompletionZ Z m =
      Matrix.of fun (i : I) (j : Fin m) ↦ if hj : (j : ℕ) < n then Z i ⟨j.1, hj⟩ else 0 := by rfl

/-- The $(m + 1) \times m$ Hessenberg matrix extracted from a full-run completion Hessenberg
matrix $H \in \mathbb{R}^{n \times n}$: equals the leading $(m + 1) \times m$ block
$\overline{H}_m$ for $m < n$, extends $H$ with a zero bottom row for $m = n$, and pads with zeros
for $m > n$. -/
def fgmresCompletionH {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then H ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Definitional expansion of `fgmresCompletionH`. -/
theorem fgmresCompletionH_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    fgmresCompletionH H m =
      Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦
        if hi : (i : ℕ) < n then
          if hj : (j : ℕ) < n then H ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 := by rfl

private noncomputable def euclideanSpaceCongr {I J 𝕜 : Type*} [Fintype I] [Fintype J]
    [RCLike 𝕜] (e : I ≃ J) : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  invFun y := WithLp.toLp 2 (y.ofLp ∘ e)
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

@[simp] private lemma euclideanSpaceCongr_apply {I J 𝕜 : Type*} [Fintype I] [Fintype J]
    [RCLike 𝕜] (e : I ≃ J) (x : EuclideanSpace 𝕜 I) (j : J) :
    (euclideanSpaceCongr e x).ofLp j = x.ofLp (e.symm j) := rfl

@[simp] private lemma euclideanSpaceCongr_symm_apply {I J 𝕜 : Type*} [Fintype I] [Fintype J]
    [RCLike 𝕜] (e : I ≃ J) (y : EuclideanSpace 𝕜 J) (i : I) :
    ((euclideanSpaceCongr e).symm y).ofLp i = y.ofLp (e i) := rfl

private lemma l2_opNorm_submatrix_equiv_le {A B 𝕜 : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [RCLike 𝕜] (f : A ≃ B) (N : Matrix B B 𝕜) :
    ‖N.submatrix f f‖ ≤ ‖N‖ := by
  by_cases hA : Nonempty A
  · have : Nonempty A := hA
    obtain ⟨v, hv1, -, hv_norm⟩ :=
      Matrix.exists_unit_eigenvector_conjTranspose_mul_self (N.submatrix f f)
    have hinter : (N.submatrix f f).toEuclideanLin v =
        (euclideanSpaceCongr f).symm (N.toEuclideanLin (euclideanSpaceCongr f v)) := by
      apply WithLp.ofLp_injective 2
      ext a
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        euclideanSpaceCongr_symm_apply, euclideanSpaceCongr_apply]
      refine Eq.trans ?_ (f.sum_comp fun b ↦ N (f a) b * v.ofLp (f.symm b))
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    calc ‖N.submatrix f f‖
        = ‖(N.submatrix f f).toEuclideanLin v‖ := hv_norm.symm
      _ = ‖N.toEuclideanLin (euclideanSpaceCongr f v)‖ := by
          rw [hinter, LinearIsometryEquiv.norm_map]
      _ ≤ ‖N‖ * ‖euclideanSpaceCongr f v‖ := N.l2_opNorm_mulVec (euclideanSpaceCongr f v)
      _ = ‖N‖ := by rw [LinearIsometryEquiv.norm_map, hv1, mul_one]
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have h0 : N.submatrix f f = 0 := by ext a b; exact False.elim (IsEmpty.false a)
    rw [h0, norm_zero]
    exact norm_nonneg N

private lemma l2_opNorm_submatrix_equiv {I J 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [RCLike 𝕜] (e : I ≃ J) (M : Matrix J J 𝕜) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e M) ?_
  have hback : (M.submatrix e e).submatrix e.symm e.symm = M := by ext a b; simp
  calc ‖M‖ = ‖(M.submatrix e e).submatrix e.symm e.symm‖ := by rw [hback]
    _ ≤ ‖M.submatrix e e‖ := l2_opNorm_submatrix_equiv_le e.symm (M.submatrix e e)

private lemma l2CondNumber_submatrix_equiv {I J 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [RCLike 𝕜] (e : I ≃ J) (M : Matrix J J 𝕜) :
    (M.submatrix e e).l2CondNumber = M.l2CondNumber := by
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    by_cases hM : IsUnit M
    · have hMdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
      exact (e.sum_comp fun a ↦ M (e i) a * M⁻¹ a (e j)).trans
        (by simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
          congr_fun (congr_fun (Matrix.mul_nonsing_inv M hMdet) (e i)) (e j))
    · have hnot : ¬ IsUnit M.det := mt M.isUnit_iff_isUnit_det.mpr hM
      have hdet0 : M.det = 0 := by by_contra hne; exact hnot (Ne.isUnit hne)
      have hsub_det0 : (M.submatrix e e).det = 0 := by
        rw [Matrix.det_submatrix_equiv_self, hdet0]
      rw [Matrix.nonsing_inv_apply_not_isUnit M hnot,
        Matrix.nonsing_inv_apply_not_isUnit (M.submatrix e e) (by simp [hsub_det0])]
      ext i j; simp
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hinv,
    l2_opNorm_submatrix_equiv e M, l2_opNorm_submatrix_equiv e M⁻¹]

private lemma fgmresResidual_completion_ge_card_of_mul_eq {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I} {Z : Matrix I (Fin n) ℝ}
    {V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hAZ : A * Z = V * H) {m : ℕ} (hnm : n ≤ m) :
    fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β =
      fgmresResidual A b x₀ Z (fgmresCompletionH H n) β := by
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  let Zm := fgmresCompletionZ Z m
  let Hm := fgmresCompletionH H m
  let Hn := fgmresCompletionH H n
  let ym := Matrix.fgmresCoeff Hm β
  let yn := Matrix.fgmresCoeff Hn β
  have hHm_eq : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖β • EuclideanSpace.single (0 : Fin (m + 1)) 1 - Hm.toEuclideanLin y‖ =
        ‖β • EuclideanSpace.single (0 : Fin (n + 1)) 1 -
          Hn.toEuclideanLin (WithLp.toLp 2 fun j : Fin n ↦ y.ofLp (Fin.castLE hnm j))‖ := by
    intro y
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hnm))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ hi ↦ ?_) (fun i _ ↦ ?_)
    · have hi_ge : n + 1 ≤ (i : ℕ) := by
        by_contra hlt
        exact hi ⟨(⟨i.1, not_le.mp hlt⟩ : Fin (n + 1)), Finset.mem_univ _, Fin.ext rfl⟩
      have hi0 : i ≠ (0 : Fin (m + 1)) := fun h ↦ by simp [h] at hi_ge
      have hrow0 : (Hm.toEuclideanLin y).ofLp i = 0 := by
        simp only [Hm, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, WithLp.ofLp_toLp]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (i : ℕ) < n := by omega
        simp [hnot]
      simp [EuclideanSpace.single, hi0, hrow0]
    · congr 1
      have h0_iff : (Fin.castLE (Nat.succ_le_succ hnm) i = (0 : Fin (m + 1))) ↔
          (i = (0 : Fin (n + 1))) :=
        ⟨fun h ↦ Fin.ext (congr_arg (Fin.val : Fin (m + 1) → ℕ) h), fun h ↦ by rw [h]; rfl⟩
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, h0_iff]
      congr 1
      simp only [Hm, Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, WithLp.ofLp_toLp]
      congr 1
      refine Finset.sum_of_injOn (ι := Fin n) (κ := Fin m) (M := ℝ) (Fin.castLE hnm)
        (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
        (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
      · have hj_ge : n ≤ (j : ℕ) := by
          by_contra hlt
          exact hj ⟨(⟨j.1, not_le.mp hlt⟩ : Fin n), Finset.mem_univ _, Fin.ext rfl⟩
        have hnot : ¬ (j : ℕ) < n := by omega
        split_ifs
        · rw [zero_mul]
        · rw [zero_mul]
      · simp [j.isLt]
  let ym_trunc : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ ym.ofLp (Fin.castLE hnm j)
  have hym_trunc : Hn.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) ym_trunc := by
    intro z
    let z_pad : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun j : Fin m ↦ if hj : (j : ℕ) < n then z.ofLp ⟨j.1, hj⟩ else 0
    have hz_trunc : (WithLp.toLp 2 fun j : Fin n ↦ z_pad.ofLp (Fin.castLE hnm j)) = z := by
      apply WithLp.ofLp_injective 2; ext j; simp [z_pad, j.isLt]
    have hleast := Matrix.isLeastSquaresSol_fgmresCoeff Hm β z_pad
    rw [norm_sub_rev (Hm.toEuclideanLin (Hm.fgmresCoeff β)),
      norm_sub_rev (Hm.toEuclideanLin z_pad),
      hHm_eq ym, hHm_eq z_pad, hz_trunc] at hleast
    rw [norm_sub_rev (Hn.toEuclideanLin ym_trunc), norm_sub_rev (Hn.toEuclideanLin z)]
    exact hleast
  have hHn_eq : Hn.toEuclideanLin yn = Hn.toEuclideanLin ym_trunc := by
    have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_fgmresCoeff Hn β)
    have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hym_trunc
    exact h1.trans h2.symm
  have hH_eq : H.toEuclideanLin yn = H.toEuclideanLin ym_trunc := by
    apply WithLp.ofLp_injective 2; ext i
    have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.ofLp i.castSucc) hHn_eq
    simpa [Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, i.isLt] using hi
  have hZ_trunc : Zm.toEuclideanLin ym = Z.toEuclideanLin ym_trunc := by
    apply WithLp.ofLp_injective 2; ext idx
    simp only [Zm, fgmresCompletionZ, ym_trunc, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, WithLp.ofLp_toLp]
    symm
    refine Finset.sum_of_injOn (Fin.castLE hnm)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
    · have hj_ge : n ≤ (j : ℕ) := by
        by_contra hlt
        exact hj ⟨(⟨j.1, not_le.mp hlt⟩ : Fin n), Finset.mem_univ _, Fin.ext rfl⟩
      have hnot : ¬ (j : ℕ) < n := by omega
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    · simp [j.isLt]
  have hAZ_eq : (A * Zm).toEuclideanLin ym = (A * Z).toEuclideanLin yn := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hZ_trunc,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hAZ, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, ← hH_eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [fgmresResidual_def, fgmresResidual_def, fgmresIterate_def, fgmresIterate_def,
    Matrix.fgmresUpdate_def, Matrix.fgmresUpdate_def, Matrix.linearResidual_def,
    Matrix.linearResidual_def, map_add, map_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
  have hcomp1 : A.toEuclideanLin (Zm.toEuclideanLin ym) = (A * Zm).toEuclideanLin ym := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hcomp2 : A.toEuclideanLin (Z.toEuclideanLin yn) = (A * Z).toEuclideanLin yn := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hcomp1, hcomp2, hAZ_eq]

/-- **Corollary 2**: Suppose FGMRES runs without restart and without
breakdown to completion on `I` ($n = |I|$), producing orthogonal $V \in \mathbb{R}^{I \times n}$
($V^\top V = I_n$), upper Hessenberg $H \in \mathbb{R}^{n \times n}$, and search directions
$Z \in \mathbb{R}^{I \times n}$ with $A Z = V H$ and $b - A x_0 = \beta v_0$. If $H$ is
diagonalized over $\mathbb{C}$ as $Y^{-1} H Y = \mathrm{diag}(\sigma_1, \dots, \sigma_n)$, then
for every $m \in \mathbb{N}$,
$$\|r_m\|_2 \le \kappa_2(Y) \epsilon^{(m)}(\Sigma) \|r_0\|_2.$$ -/
theorem cor_fgmres {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (hn : Fintype.card I = n)
    {A : Matrix I I ℝ} (hA : IsUnit A) {b x₀ : EuclideanSpace ℝ I}
    {Z : Matrix I (Fin n) ℝ} {V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg)
    (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ}
    (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      Y.l2CondNumber * minimaxResidualPolyError σ m * ‖b - A.toEuclideanLin x₀‖ := by
  let r₀ : EuclideanSpace ℝ I := b - A.toEuclideanLin x₀
  by_cases hm : m < n
  · have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    let Mtilde : Matrix I I ℝ := A⁻¹ * V * H * Vᵀ
    have hAMtilde : A * Mtilde = V * H * Vᵀ := by
      simp only [Mtilde, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
    let Vm : Matrix I (Fin (m + 1)) ℝ := V.submatrix id (Fin.castLE (Nat.succ_le_of_lt hm))
    let Hm : Matrix (Fin (m + 1)) (Fin m) ℝ := fgmresCompletionH H m
    let Zm : Matrix I (Fin m) ℝ := fgmresCompletionZ Z m
    have hVm_cols : Vm.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext r s
      have hrs := congr_fun (congr_fun hV (Fin.castLE (Nat.succ_le_of_lt hm) r))
        (Fin.castLE (Nat.succ_le_of_lt hm) s)
      simpa [Vm, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hrs
    have hHm_hess : Hm.IsRectUpperHessenberg := by
      rw [Matrix.isRectUpperHessenberg_iff]
      intro i j hij
      have hi : (i : ℕ) < n := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hm)
      have hj : (j : ℕ) < n := Nat.lt_trans j.isLt hm
      simp only [Hm, fgmresCompletionH, Matrix.of_apply, hi, hj, ↓reduceDIte]
      exact Matrix.isUpperHessenberg_fin_iff.mp hH ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by simpa using hij)
    have hAZm_eq : A * Zm = Vm * Hm := by
      ext i j
      have hj : (j : ℕ) < n := Nat.lt_trans j.isLt hm
      have hij := congr_fun (congr_fun hAZ i) ⟨j.1, hj⟩
      have hleft : (A * Zm) i j = (A * Z) i ⟨j.1, hj⟩ := by
        simp [Zm, fgmresCompletionZ, Matrix.mul_apply, hj]
      rw [hleft, hij, Matrix.mul_apply, Matrix.mul_apply]
      symm
      refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_of_lt hm))
        (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
        (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun l _ ↦ ?_)
      · have hl_ge : m + 1 ≤ (l : ℕ) := by
          by_contra hlt
          exact hl ⟨(⟨l.1, not_le.mp hlt⟩ : Fin (m + 1)), Finset.mem_univ _, Fin.ext rfl⟩
        rw [Matrix.isUpperHessenberg_fin_iff.mp hH l ⟨j.1, hj⟩ (by simp; omega), mul_zero]
      · have hl : (l : ℕ) < n := Nat.lt_of_lt_of_le l.isLt (Nat.succ_le_of_lt hm)
        simp only [Vm, Hm, fgmresCompletionH, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
          hl, hj, ↓reduceDIte]
        rfl
    have hAMVm : A * (Mtilde * Vm.firstCols) = Vm * Hm := by
      have hVTVm : Vᵀ * Vm.firstCols = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id
          (Fin.castLE hm.le) := by
        ext r j
        have hj : (j : ℕ) < n := Nat.lt_trans j.isLt hm
        have hrs := congr_fun (congr_fun hV r) (Fin.castLE hm.le j)
        simpa [Vm, Matrix.firstCols_apply, Matrix.mul_apply, Matrix.one_apply,
          Fin.ext_iff] using hrs
      calc A * (Mtilde * Vm.firstCols)
          = (A * Mtilde) * Vm.firstCols := (Matrix.mul_assoc A Mtilde Vm.firstCols).symm
        _ = (V * H * Vᵀ) * Vm.firstCols := by rw [hAMtilde]
        _ = (V * H) * (Vᵀ * Vm.firstCols) := by simp only [Matrix.mul_assoc]
        _ = (A * Z) * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hm.le)) := by
            rw [hAZ, hVTVm]
        _ = A * Zm := by
            rw [Matrix.mul_assoc]
            congr 1
            ext r j
            have hj : (j : ℕ) < n := Nat.lt_trans j.isLt hm
            simp only [Zm, fgmresCompletionZ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
              Matrix.one_apply, Matrix.of_apply, hj, ↓reduceDIte, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rfl
        _ = Vm * Hm := hAZm_eq
    have hflextilde : A.IsFlexibleArnoldi (Mtilde * Vm.firstCols) Vm Hm := by
      rw [Matrix.isFlexibleArnoldi_iff]
      exact ⟨hVm_cols, hHm_hess, hAMVm⟩
    have hrestilde : r₀ = β • Vm.toEuclideanLin (EuclideanSpace.single 0 1) := by
      dsimp only [r₀]
      rw [hres₀]
      congr 1
      apply WithLp.ofLp_injective 2; ext i
      have hcast0 : (Fin.castLE (Nat.succ_le_of_lt hm) (0 : Fin (m + 1))) = (0 : Fin n) := rfl
      simp [Vm, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, hcast0]
    let e : I ≃ Fin n := Fintype.equivOfCardEq (hn.trans (Fintype.card_fin n).symm)
    let V_ℂ : Matrix I (Fin n) ℂ := V.map (algebraMap ℝ ℂ)
    let V_sq_ℂ : Matrix (Fin n) (Fin n) ℂ := V_ℂ.submatrix e.symm id
    have hVsq_left : V_sq_ℂᴴ * V_sq_ℂ = 1 := by
      ext r s
      have hrs := congr_fun (congr_fun hV r) s
      simp only [Matrix.mul_apply] at hrs ⊢
      have hconj : ∀ j : Fin n, V_sq_ℂᴴ r j = V_ℂ (e.symm j) r := fun j ↦ by
        simp [V_sq_ℂ, V_ℂ]
      simp_rw [hconj]
      have hsum : (∑ j : Fin n, V_ℂ (e.symm j) r * V_sq_ℂ j s) =
          algebraMap ℝ ℂ (∑ i : I, Vᵀ r i * V i s) := by
        rw [map_sum]
        refine (e.symm.sum_comp fun i ↦ V_ℂ i r * V_ℂ i s).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [V_ℂ, Matrix.transpose_apply]
      rw [hsum, hrs]
      simp [Matrix.one_apply]
    have hVsq_right : V_sq_ℂ * V_sq_ℂᴴ = 1 := mul_eq_one_comm.mp hVsq_left
    have hVsq_mem : V_sq_ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr hVsq_right
    have hVsq_unit : IsUnit V_sq_ℂ :=
      isUnit_iff_exists_inv.mpr ⟨V_sq_ℂᴴ, hVsq_right⟩
    let X : Matrix I I ℂ := (V_sq_ℂ * Y).submatrix e e
    have hX : IsUnit X := by
      have hXY : IsUnit (V_sq_ℂ * Y) := hVsq_unit.mul hY
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
      exact (V_sq_ℂ * Y).isUnit_iff_isUnit_det.mp hXY
    have hYdet : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY
    have hAM_conj : X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X = Matrix.diagonal (σ ∘ e) := by
      let P : Matrix I (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id
      have hPP : Pᴴ * P = 1 := by
        ext r s
        simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
          id_eq, Matrix.one_apply]
        exact (e.sum_comp fun a ↦ star (if a = r then (1 : ℂ) else 0) *
          if a = s then 1 else 0).trans (by simp [eq_comm])
      have hVP : V.map (algebraMap ℝ ℂ) = P * V_sq_ℂ := by
        ext i j; simp [P, V_sq_ℂ, V_ℂ, Matrix.mul_apply, Matrix.one_apply]
      have hVTP : Vᵀ.map (algebraMap ℝ ℂ) = V_sq_ℂᴴ * Pᴴ := by
        ext j i; simp [P, V_sq_ℂ, V_ℂ, Matrix.mul_apply, Matrix.one_apply]
      have hXP : X = P * (V_sq_ℂ * Y) * Pᴴ := by
        ext i j; simp [X, P, Matrix.mul_apply, Matrix.one_apply]
      have hXinv : X⁻¹ = P * (Y⁻¹ * V_sq_ℂᴴ) * Pᴴ := by
        refine Matrix.inv_eq_right_inv ?_
        calc X * (P * (Y⁻¹ * V_sq_ℂᴴ) * Pᴴ)
            = P * (V_sq_ℂ * Y) * (Pᴴ * P) * (Y⁻¹ * V_sq_ℂᴴ) * Pᴴ := by
              rw [hXP]; simp only [Matrix.mul_assoc]
          _ = P * (V_sq_ℂ * (Y * Y⁻¹) * V_sq_ℂᴴ) * Pᴴ := by
              rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = P * Pᴴ := by
              rw [Matrix.mul_nonsing_inv Y hYdet, Matrix.mul_one, hVsq_right, Matrix.mul_one]
          _ = 1 := by
              ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
      calc X⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * X
          = P * (Y⁻¹ * V_sq_ℂᴴ) * (Pᴴ * P) * (V_sq_ℂ * H.map (algebraMap ℝ ℂ) * V_sq_ℂᴴ) *
              (Pᴴ * P) * (V_sq_ℂ * Y) * Pᴴ := by
            rw [hXinv, hAMtilde, Matrix.map_mul, Matrix.map_mul, hVP, hVTP, hXP]
            simp only [Matrix.mul_assoc]
        _ = P * (Y⁻¹ * (V_sq_ℂᴴ * V_sq_ℂ) * H.map (algebraMap ℝ ℂ) *
              (V_sq_ℂᴴ * V_sq_ℂ) * Y) * Pᴴ := by
            rw [hPP, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * Matrix.diagonal σ * Pᴴ := by
            rw [hVsq_left, Matrix.mul_one, Matrix.mul_one, hHdiag]
        _ = Matrix.diagonal (σ ∘ e) := by
            ext i j
            simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
              Matrix.conjTranspose_apply, id_eq, Matrix.one_apply, Function.comp_apply]
            split_ifs with hij <;> simp [hij]
    have hXcond : X.l2CondNumber = Y.l2CondNumber := by
      rw [l2CondNumber_submatrix_equiv e (V_sq_ℂ * Y)]
      simpa using Matrix.l2CondNumber_unitary_mul_mul Y hVsq_mem
        (one_mem (Matrix.unitaryGroup (Fin n) ℂ))
    have herr_eq : minimaxResidualPolyError (σ ∘ e) m = minimaxResidualPolyError σ m := by
      simp only [minimaxResidualPolyError]
      congr 1
      refine iInf_congr fun p ↦ iInf_congr fun _ ↦ ?_
      exact e.iSup_comp (g := fun j ↦ ENNReal.ofReal ‖p.eval (σ j)‖)
    have hres_eq : fgmresResidual A b x₀ Zm Hm β =
        fgmresResidual A b x₀ (Mtilde * Vm.firstCols) Hm β := by
      rw [fgmresResidual_def, fgmresResidual_def, fgmresIterate_def, fgmresIterate_def,
        Matrix.fgmresUpdate_def, Matrix.fgmresUpdate_def, Matrix.linearResidual_def,
        Matrix.linearResidual_def, map_add, map_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
      have h1 : A.toEuclideanLin (Zm.toEuclideanLin (Matrix.fgmresCoeff Hm β)) =
          (A * Zm).toEuclideanLin (Matrix.fgmresCoeff Hm β) := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      have h2 :
          A.toEuclideanLin ((Mtilde * Vm.firstCols).toEuclideanLin (Matrix.fgmresCoeff Hm β)) =
            (A * (Mtilde * Vm.firstCols)).toEuclideanLin (Matrix.fgmresCoeff Hm β) := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      rw [h1, h2, hAZm_eq, ← hAMVm]
    rw [hres_eq]
    calc ‖fgmresResidual A b x₀ (Mtilde * Vm.firstCols) Hm β‖
        ≤ X.l2CondNumber * minimaxResidualPolyError (σ ∘ e) m * ‖r₀‖ :=
          norm_fgmresResidual_fixedPrecond_le hflextilde hrestilde hX hAM_conj
      _ = Y.l2CondNumber * minimaxResidualPolyError σ m * ‖r₀‖ := by rw [hXcond, herr_eq]
  · have hnm : n ≤ m := not_lt.mp hm
    rw [fgmresResidual_completion_ge_card_of_mul_eq hAZ hnm]
    let Hn := fgmresCompletionH H n
    let yn := Matrix.fgmresCoeff Hn β
    have hV_cols : V.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hV
    have hnorm_rel : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ =
          ‖β • EuclideanSpace.single (0 : Fin (n + 1)) 1 - Hn.toEuclideanLin y‖ := by
      intro y
      have hAZy : A.toEuclideanLin (Z.toEuclideanLin y) =
          V.toEuclideanLin (H.toEuclideanLin y) := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hAZ]
      have h1 : A.linearResidual b (x₀ + Z.toEuclideanLin y) =
          V.toEuclideanLin (β • EuclideanSpace.single (0 : Fin n) 1 - H.toEuclideanLin y) := by
        rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub, hres₀, hAZy, map_sub, map_smul]
      rw [h1, hV_cols.norm_toEuclideanLin, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hlast : (β • EuclideanSpace.single (0 : Fin (n + 1)) 1 - Hn.toEuclideanLin y).ofLp
          (Fin.last n) = 0 := by
        have h0ne : (Fin.last n : Fin (n + 1)) ≠ 0 := by
          intro h0
          have hm0 := congr_arg Fin.val h0
          simp only [Fin.val_last, Fin.val_zero] at hm0
          exact absurd hm0 (NeZero.ne n)
        simp [Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          EuclideanSpace.single, h0ne]
      rw [hlast, norm_zero, sq, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have h0iff : (i.castSucc = (0 : Fin (n + 1))) ↔ (i = (0 : Fin n)) :=
        ⟨fun h ↦ Fin.ext (congr_arg (Fin.val : Fin (n + 1) → ℕ) h), fun h ↦ by rw [h]; rfl⟩
      simp [Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, h0iff, i.isLt]
    have hopt : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖fgmresResidual A b x₀ Z Hn β‖ ≤ ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ := by
      intro y
      rw [fgmresResidual_def, fgmresIterate_def, Matrix.fgmresUpdate_def, hnorm_rel yn,
        hnorm_rel y,
        norm_sub_rev (β • EuclideanSpace.single (0 : Fin (n + 1)) 1) (Hn.toEuclideanLin yn),
        norm_sub_rev (β • EuclideanSpace.single (0 : Fin (n + 1)) 1) (Hn.toEuclideanLin y)]
      exact Matrix.isLeastSquaresSol_fgmresCoeff Hn β y
    by_cases h0 : ∃ i : Fin n, σ i = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      have : Nonempty (Fin n) := ⟨i₀⟩
      have hYcond : 1 ≤ Y.l2CondNumber := Matrix.one_le_l2CondNumber hY
      have herr_ge : 1 ≤ minimaxResidualPolyError σ m :=
        le_minimaxResidualPolyError fun p hp ↦
          ⟨i₀, by rw [hi₀, (Polynomial.mem_residualPolySet_iff.mp hp).2, norm_one]⟩
      have hle_r0 : ‖fgmresResidual A b x₀ Z Hn β‖ ≤ ‖r₀‖ := by
        have h0_opt := hopt 0
        rw [map_zero, add_zero, Matrix.linearResidual_def] at h0_opt
        exact h0_opt
      calc ‖fgmresResidual A b x₀ Z Hn β‖
          ≤ 1 * 1 * ‖r₀‖ := by simpa using hle_r0
        _ ≤ Y.l2CondNumber * minimaxResidualPolyError σ m * ‖r₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hYcond herr_ge zero_le_one Y.l2CondNumber_nonneg) (norm_nonneg r₀)
    · push Not at h0
      have hYdet : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY
      have hH_ℂ : H.map (algebraMap ℝ ℂ) = Y * Matrix.diagonal σ * Y⁻¹ := by
        calc H.map (algebraMap ℝ ℂ)
            = Y * (Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y) * Y⁻¹ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Y hYdet,
                Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv Y hYdet, Matrix.mul_one]
          _ = Y * Matrix.diagonal σ * Y⁻¹ := by rw [hHdiag]
      have hdiag_unit : IsUnit (Matrix.diagonal σ) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h0 i
      have hYinv_unit : IsUnit Y⁻¹ :=
        isUnit_iff_exists_inv.mpr ⟨Y, Matrix.nonsing_inv_mul Y hYdet⟩
      have hH_ℂ_unit : IsUnit (H.map (algebraMap ℝ ℂ)) := by
        rw [hH_ℂ]
        exact (hY.mul hdiag_unit).mul hYinv_unit
      have hH_unit : IsUnit H := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hH_ℂ_unit ⊢
        intro hdet0
        apply hH_ℂ_unit
        have hmap_det : (H.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ H.det :=
          (RingHom.map_det (algebraMap ℝ ℂ) H).symm
        rw [hmap_det, hdet0, map_zero]
      have hHdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH_unit
      let y_ex : EuclideanSpace ℝ (Fin n) :=
        H⁻¹.toEuclideanLin (β • EuclideanSpace.single (0 : Fin n) 1)
      have hHy_ex : H.toEuclideanLin y_ex = β • EuclideanSpace.single (0 : Fin n) 1 := by
        simp only [y_ex, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv H hHdet, Matrix.toLpLin_one, LinearMap.id_apply]
      have hHny_ex : Hn.toEuclideanLin y_ex = β • EuclideanSpace.single (0 : Fin (n + 1)) 1 := by
        apply WithLp.ofLp_injective 2; ext i
        cases i using Fin.lastCases with
        | last =>
          have h0ne : (Fin.last n : Fin (n + 1)) ≠ 0 := by
            intro h0
            have hm0 := congr_arg Fin.val h0
            simp only [Fin.val_last, Fin.val_zero] at hm0
            exact absurd hm0 (NeZero.ne n)
          simp [Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            EuclideanSpace.single, h0ne]
        | cast r =>
          have hr := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp r) hHy_ex
          have h0iff : (r.castSucc = (0 : Fin (n + 1))) ↔ (r = (0 : Fin n)) :=
            ⟨fun h ↦ Fin.ext (congr_arg (Fin.val : Fin (n + 1) → ℕ) h), fun h ↦ by rw [h]; rfl⟩
          simpa [Hn, fgmresCompletionH, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            EuclideanSpace.single, h0iff, r.isLt] using hr
      have hzero : ‖fgmresResidual A b x₀ Z Hn β‖ ≤ 0 := by
        have h := hopt y_ex
        rw [hnorm_rel y_ex, hHny_ex, sub_self, norm_zero] at h
        exact h
      rw [le_antisymm hzero (norm_nonneg _)]
      exact mul_nonneg (mul_nonneg Y.l2CondNumber_nonneg (minimaxResidualPolyError_nonneg σ m))
        (norm_nonneg r₀)

end CompletionCorollary

/-! ### 6. Concrete `Fin 2` non-vacuity check -/

section NonVacuity

/-- Concrete non-vacuity witness on `Fin 2`: exhibits a non-symmetric invertible matrix
$A = \begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}$, a genuinely nonlinear preconditioner
$M(v) = (\frac{1}{2} v_0 - \frac{1}{6} |v_1|, \frac{1}{3} v_0 + \frac{1}{3} v_1)^\top$,
an unrestarted breakdown-free FGMRES run with thin-$Q$ factor $Q_1 = (4/5, 3/5)^\top$, and
explicit instantiations of both `thm_fgmres` and `cor_fgmres`. -/
theorem nonvacuity_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
      (β : ℝ) (Q₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧
      M (-fun i ↦ if i = 1 then (1 : ℝ) else 0) ≠ -M (fun i ↦ if i = 1 then 1 else 0) ∧
      IsUnrestartedFGMRESRun A b x₀ M V (fgmresCompletionH H 1) β ∧
      IsThinQFactor (A * nonlinearPrecondBasis M V) Q₁ ∧
      (‖fgmresResidual A b x₀ (nonlinearPrecondBasis M V) (fgmresCompletionH H 1) β‖ ≤
        Y.l2CondNumber * minimaxResidualPolyError σ 1 * ‖b - A.toEuclideanLin x₀‖ +
          ‖Q₁ * Q₁ᵀ - Q₁ * Q₁ᵀ‖ * ‖b - A.toEuclideanLin x₀‖) ∧
      (∀ m : ℕ, ‖fgmresResidual A b x₀
          (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        Y.l2CondNumber * minimaxResidualPolyError σ m * ‖b - A.toEuclideanLin x₀‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 3]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let M : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    ![(1 / 2 : ℝ) * v 0 - (1 / 6 : ℝ) * |v 1|, (1 / 3 : ℝ) * v 0 + (1 / 3 : ℝ) * v 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), -(1 / 6 : ℝ)], ![1 / 3, 1 / 3]]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 / 3 : ℝ), 0], ![1, 1]]
  let Q₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![3, 1]]
  let Yinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![-3, 1]]
  let σ : Fin 2 → ℂ := ![(4 / 3 : ℂ), 1]
  have hAnonsym : Aᵀ ≠ A := fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [A] at h01
  have hAunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by rw [Matrix.det_fin_two]; simp [A])
  have hMnonlin : M (-fun i ↦ if i = 1 then (1 : ℝ) else 0) ≠
      -M (fun i ↦ if i = 1 then 1 else 0) := fun h ↦ by
    have h0 := congr_fun h 0; simp [M] at h0; norm_num at h0
  have hZ1_eq : nonlinearPrecondBasis M V = Matrix.of ![![(1 / 2 : ℝ)], ![1 / 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonlinearPrecondBasis, M, V, Matrix.one_apply]
  have hAZ : A * Z = V * H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Z, V, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV_orth : Vᵀ * V = 1 := by simp [V]
  have hH_hess : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
  have hres₀ : b - A.toEuclideanLin x₀ =
      (1 : ℝ) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by simp [b, x₀, V]
  have hrun : IsUnrestartedFGMRESRun A b x₀ M V (fgmresCompletionH H 1) 1 := by
    refine ⟨?_, hres₀, ?_⟩
    · rw [Matrix.isFlexibleArnoldi_iff]
      refine ⟨Matrix.isUnitaryCols_one, ?_, ?_⟩
      · rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
      · ext i j; fin_cases i
        · fin_cases j
          simp [A, hZ1_eq, V, H, fgmresCompletionH, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
        · fin_cases j; simp [A, hZ1_eq, V, H, fgmresCompletionH, Matrix.mul_apply, Fin.sum_univ_two]
    · intro j _; fin_cases j; simp [fgmresCompletionH, H]
  have hQ₁ : IsThinQFactor (A * nonlinearPrecondBasis M V) Q₁ := by
    refine ⟨?_, Matrix.of ![![(5 / 3 : ℝ)]], ?_, ?_⟩
    · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; simp [Q₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]; norm_num
    · ext i j; fin_cases i
      · fin_cases j; simp [A, hZ1_eq, Q₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      · fin_cases j; simp [A, hZ1_eq, Q₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hYYinv : Y * Yinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hYunit : IsUnit Y := isUnit_iff_exists_inv.mpr ⟨Yinv, hYYinv⟩
  have hH_ℂ : H.map (algebraMap ℝ ℂ) = Matrix.of ![![(4 / 3 : ℂ), 0], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ := by
    rw [Matrix.inv_eq_right_inv hYYinv, hH_ℂ]
    ext i j; fin_cases i
    · fin_cases j <;> simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      · simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]
  have hcor := cor_fgmres (Fintype.card_fin 2) hAunit hV_orth hH_hess hAZ hres₀ hYunit hHdiag
  let Mtilde : Matrix (Fin 2) (Fin 2) ℝ := A⁻¹ * V * H * Vᵀ
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hAunit
  have hAMtilde : A * Mtilde = V * H * Vᵀ := by
    simp only [Mtilde, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
  have hMtilde_eq : Mtilde = Z := by
    rw [show Mtilde = A⁻¹ * (V * H) * Vᵀ by simp [Mtilde, Matrix.mul_assoc], ← hAZ,
      show V = 1 from rfl, Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]
  have hbasis_eq : nonlinearPrecondBasis (fun v ↦ Mtilde *ᵥ v) V = nonlinearPrecondBasis M V := by
    rw [hMtilde_eq, nonlinearPrecondBasis_mulVec_eq_mul_firstCols]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, V, Matrix.firstCols_apply, Matrix.mul_apply, nonlinearPrecondBasis, M]
  have hrun_tilde : IsUnrestartedFGMRESRun A b x₀ (fun v ↦ Mtilde *ᵥ v) V
      (fgmresCompletionH H 1) 1 := by simpa [isUnrestartedFGMRESRun_iff, hbasis_eq] using hrun
  have hAMdiag : Y⁻¹ * (A * Mtilde).map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ := by
    rw [hAMtilde, show V = 1 from rfl, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    exact hHdiag
  exact ⟨A, b, x₀, M, V, Z, H, 1, Q₁, Y, σ, hAnonsym, hAunit, hMnonlin, hrun, hQ₁,
    thm_fgmres hrun hQ₁ hrun_tilde (hbasis_eq.symm ▸ hQ₁) hYunit hAMdiag, hcor⟩
end NonVacuity
end Papers.arxiv_2406_00809
