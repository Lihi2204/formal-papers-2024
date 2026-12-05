module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Shubin Fu, Yingjie Zhou,
   Changqing Ye, Eric T. Chung, "Learning a generalized multiscale prolongation operator",
   arXiv:2410.06832, https://arxiv.org/abs/2410.06832. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06832.Discretization
public import Papers.arxiv_2410_06832.SubspaceDistance
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Two-Grid Preconditioner and Xu–Zikatanov Convergence Rate

Formalizes the symmetric two-grid preconditioner (`\label{alg:tgp}`), two-grid error propagation
operators (`\label{lemma2}`), and the Xu–Zikatanov exact two-grid convergence rate
(`\label{lemma3}`):

1. **Two-grid preconditioner (`twoGridPrecondStep`, `twoGridPrecondMatrix`) and error operator
   (`twoGridErrorOp`, `twoGridOneSidedErrorOp`)**:
   explicit 3-step pre-smoothing, Galerkin coarse-grid correction, and post-smoothing algorithm
   (`Algorithm 1`), matrix representation $B^{-1}$, exact error identity
   $I - B^{-1} A = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - R A)$, and relation to
   $E = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - A R)$.
2. **Xu–Zikatanov two-grid convergence rate (`xuZikatanovConst`, `twoGridEnergyNormSq`,
   `twoGridOneSided_energyNormSq_eq`)**:
   proves $\|E_{\mathrm{TG}}\|_A^2 = 1 - 1 / K(P)$ from scratch under standard Lean axioms via
   Cauchy–Schwarz on $(\mathrm{im}\, P)^{\perp_A}$ and compactness of the $A$-unit sphere in finite
   dimensions (`IsCompact.exists_isMinOn`).

## Main declarations

- `Papers.arxiv_2410_06832.twoGridPrecondStep`,
  `Papers.arxiv_2410_06832.twoGridPrecondMatrix`,
  `Papers.arxiv_2410_06832.twoGridPrecondMatrix_mulVec`,
  `Papers.arxiv_2410_06832.one_sub_twoGridPrecondMatrix_mul`,
  `Papers.arxiv_2410_06832.twoGridErrorOp`,
  `Papers.arxiv_2410_06832.twoGridOneSidedErrorOp`.
- `Papers.arxiv_2410_06832.dotProduct_mulVec_symm`,
  `Papers.arxiv_2410_06832.dotProduct_mulVec_left`,
  `Papers.arxiv_2410_06832.coarseApproxErrSq`,
  `Papers.arxiv_2410_06832.xuZikatanovConst`,
  `Papers.arxiv_2410_06832.twoGridEnergyNormSq`,
  `Papers.arxiv_2410_06832.twoGridOneSided_energyNormSq_eq`.

## Source correspondence

- `main.tex` (`arXiv:2410.06832v2`):
  - `\label{alg:tgp}` (Algorithm 1): `twoGridPrecondStep`, `twoGridPrecondMatrix`,
    `twoGridPrecondMatrix_mulVec`.
  - `\label{lemma2}` (Definition 2): `one_sub_twoGridPrecondMatrix_mul`, `twoGridErrorOp`,
    `twoGridErrorOp_eq_twoGridErrorMatrix`.
  - `\label{lemma3}` (Lemma 3.2): `coarseApproxErrSq`, `xuZikatanovConst`,
    `twoGridEnergyNormSq`, `twoGridOneSided_energyNormSq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06832

open Matrix

/-! ### 1. Two-Grid Preconditioner (`\label{alg:tgp}`) and Error Operator (`\label{lemma2}`) -/

section TwoGridPrecond

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Three-step two-grid preconditioner action $r \mapsto B^{-1} r$ (`\label{alg:tgp}`):
1. Pre-smoothing: $w_1 = R r$;
2. Coarse-grid correction: $w_2 = w_1 + P B^c P^\intercal (r - A w_1)$ with
   $B^c = (P^\intercal A P)^{-1}$;
3. Post-smoothing: $B^{-1} r = w_2 + R (r - A w_2)$. -/
noncomputable def twoGridPrecondStep (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ)
    (r : I → ℝ) : I → ℝ :=
  let w₁ := R *ᵥ r
  let Bc := (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹
  let w₂ := w₁ + P *ᵥ (Bc *ᵥ (Pᵀ *ᵥ (r - A *ᵥ w₁)))
  w₂ + R *ᵥ (r - A *ᵥ w₂)

/-- Matrix form $B^{-1}$ of the two-grid preconditioner (`\label{alg:tgp}`):
$B^{-1} = R + (I - R A) P (P^\intercal A P)^{-1} P^\intercal (I - A R) + R (I - A R)$. -/
noncomputable def twoGridPrecondMatrix (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ) :
    Matrix I I ℝ :=
  R + (1 - R * A) * Matrix.amgCoarseCorrection Pᵀ A P * (1 - A * R) + R * (1 - A * R)

/-- Definitional expansion of `twoGridPrecondMatrix`. -/
theorem twoGridPrecondMatrix_def (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ) :
    twoGridPrecondMatrix A P R =
      R + (1 - R * A) * Matrix.amgCoarseCorrection Pᵀ A P * (1 - A * R) + R * (1 - A * R) := rfl

/-- Matrix-vector equivalence `twoGridPrecondMatrix A P R *ᵥ r = twoGridPrecondStep A P R r`. -/
theorem twoGridPrecondMatrix_mulVec (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ)
    (r : I → ℝ) :
    twoGridPrecondMatrix A P R *ᵥ r = twoGridPrecondStep A P R r := by
  simp only [twoGridPrecondMatrix, twoGridPrecondStep, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec,
    Matrix.amgCoarseCorrection_def]
  abel

/-- Exact error propagation operator of Algorithm 1:
$I - B^{-1} A = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - R A)$. -/
theorem one_sub_twoGridPrecondMatrix_mul (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ) :
    1 - twoGridPrecondMatrix A P R * A =
      (1 - R * A) * Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A) := by
  simp only [twoGridPrecondMatrix, Matrix.amgErrorPropagation_def,
    Matrix.amgCoarseCorrection_def, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Definition 2 (`\label{lemma2}`) two-grid error operator:
$E = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - A R)$. -/
noncomputable def twoGridErrorOp (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ) :
    Matrix I I ℝ :=
  (1 - R * A) * Matrix.amgErrorPropagation Pᵀ A P * (1 - A * R)

/-- Definitional expansion of `twoGridErrorOp`. -/
theorem twoGridErrorOp_def (A : Matrix I I ℝ) (P : Matrix I J ℝ) (R : Matrix I I ℝ) :
    twoGridErrorOp A P R =
      (1 - R * A) * Matrix.amgErrorPropagation Pᵀ A P * (1 - A * R) := rfl

/-- Bridge between `twoGridErrorOp` and `Matrix.twoGridErrorMatrix` at smoothing step count `1`. -/
theorem twoGridErrorOp_eq_twoGridErrorMatrix (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (R : Matrix I I ℝ) :
    twoGridErrorOp A P R = Matrix.twoGridErrorMatrix A P (1 - A * R) (1 - R * A) 1 := by
  rw [twoGridErrorOp, Matrix.twoGridErrorMatrix_one]

/-- When `R` and `A` commute (`R * A = A * R`), `twoGridErrorOp A P R = 1 - B⁻¹ * A`. -/
theorem twoGridErrorOp_eq_one_sub_precond_mul_of_comm {A R : Matrix I I ℝ}
    (hcomm : R * A = A * R) (P : Matrix I J ℝ) :
    twoGridErrorOp A P R = 1 - twoGridPrecondMatrix A P R * A := by
  rw [twoGridErrorOp, one_sub_twoGridPrecondMatrix_mul, hcomm]

/-- One-sided Xu–Zikatanov two-grid error operator
$E_{\mathrm{TG}} = (I - P A_c^{-1} P^\intercal A)(I - \bar{R} A)$ with symmetrized smoother
$\bar{R}$. -/
noncomputable def twoGridOneSidedErrorOp (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (Rbar : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.amgErrorPropagation Pᵀ A P * (1 - Rbar * A)

/-- Symmetrized smoother identity $I - (2 R - R A R) A = (I - R A)^2$. -/
theorem one_sub_symmSmoother_mul (A R : Matrix I I ℝ) :
    1 - ((2 : ℝ) • R - R * A * R) * A = (1 - R * A) ^ 2 := by
  rw [sq, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, two_smul, Matrix.mul_assoc]
  abel

end TwoGridPrecond

/-! ### 2. Xu–Zikatanov Two-Grid Convergence Rate (`\label{lemma3}`) -/

section XuZikatanov

/-- Symmetry of the bilinear form `dotProduct x (M *ᵥ y)` for a symmetric real matrix `M`. -/
theorem dotProduct_mulVec_symm {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : M.IsSymm) (x y : I → ℝ) :
    dotProduct y (M *ᵥ x) = dotProduct x (M *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq]

/-- Adjointness of matrix-vector multiplication on the left of `dotProduct`:
`dotProduct (M *ᵥ c) y = dotProduct c (Mᵀ *ᵥ y)`. -/
theorem dotProduct_mulVec_left {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) :
    dotProduct (M *ᵥ c) y = dotProduct c (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Best coarse-space approximation error squared in the $M_R$-inner product ($M_R = R^{-1}$):
$\min_{v_c \in \mathbb{R}^{N^c}} \|v - P v_c\|_{M_R}^2 =
\|(I - P (P^\intercal M_R P)^{-1} P^\intercal M_R) v\|_{M_R}^2$. -/
noncomputable def coarseApproxErrSq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (MR : Matrix I I ℝ) (P : Matrix I J ℝ) (v : I → ℝ) : ℝ :=
  Matrix.energyQuad MR (Matrix.amgErrorPropagation Pᵀ MR P *ᵥ v)

/-- Definitional expansion of `coarseApproxErrSq`. -/
theorem coarseApproxErrSq_def {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (MR : Matrix I I ℝ) (P : Matrix I J ℝ) (v : I → ℝ) :
    coarseApproxErrSq MR P v =
      Matrix.energyQuad MR (Matrix.amgErrorPropagation Pᵀ MR P *ᵥ v) := rfl

/-- Nonnegativity of `coarseApproxErrSq` when `MR` is positive definite. -/
theorem coarseApproxErrSq_nonneg {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {MR : Matrix I I ℝ} (hMR : MR.PosDef) (P : Matrix I J ℝ)
    (v : I → ℝ) : 0 ≤ coarseApproxErrSq MR P v :=
  hMR.energyQuad_nonneg _

/-- Variational optimality of `coarseApproxErrSq`: for every $v_c : J \to \mathbb{R}$,
`coarseApproxErrSq MR P v ≤ Matrix.energyQuad MR (v - P *ᵥ v_c)`. -/
theorem coarseApproxErrSq_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {MR : Matrix I I ℝ} (hMR : MR.PosDef) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) (v : I → ℝ) (vc : J → ℝ) :
    coarseApproxErrSq MR P v ≤ Matrix.energyQuad MR (v - P *ᵥ vc) := by
  have hAc_pos : (Matrix.amgCoarseMatrix Pᵀ MR P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hMR hP
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix Pᵀ MR P) := hAc_pos.isUnit
  let e₀ := Matrix.amgErrorPropagation Pᵀ MR P *ᵥ v
  let vc₀ := (Matrix.amgCoarseMatrix Pᵀ MR P)⁻¹ *ᵥ (Pᵀ *ᵥ (MR *ᵥ v))
  have hv_split : v - P *ᵥ vc = e₀ + P *ᵥ (vc₀ - vc) := by
    simp only [e₀, vc₀, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have horth : dotProduct e₀ (MR *ᵥ (P *ᵥ (vc₀ - vc))) = 0 := by
    have h1 : Pᵀ *ᵥ (MR *ᵥ e₀) = 0 := by
      have hrest := Matrix.restriction_mul_mul_amgErrorPropagation hAc_unit
      calc Pᵀ *ᵥ (MR *ᵥ e₀)
          = (Pᵀ * MR * Matrix.amgErrorPropagation Pᵀ MR P) *ᵥ v := by
            simp only [e₀, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 *ᵥ v := by rw [hrest]
        _ = 0 := Matrix.zero_mulVec v
    calc dotProduct e₀ (MR *ᵥ (P *ᵥ (vc₀ - vc)))
        = dotProduct (P *ᵥ (vc₀ - vc)) (MR *ᵥ e₀) :=
          (dotProduct_mulVec_symm hMR.isHermitian.isSymm e₀ _).symm
      _ = dotProduct (vc₀ - vc) (Pᵀ *ᵥ (MR *ᵥ e₀)) :=
          dotProduct_mulVec_left P (vc₀ - vc) (MR *ᵥ e₀)
      _ = 0 := by rw [h1, dotProduct_zero]
  have hpyth : Matrix.energyQuad MR (e₀ + P *ᵥ (vc₀ - vc)) =
      Matrix.energyQuad MR e₀ + Matrix.energyQuad MR (P *ᵥ (vc₀ - vc)) := by
    have horth' : dotProduct (P *ᵥ (vc₀ - vc)) (MR *ᵥ e₀) = 0 :=
      (dotProduct_mulVec_symm hMR.isHermitian.isSymm e₀ _).trans horth
    simp only [Matrix.energyQuad_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    linarith
  rw [hv_split, hpyth]
  exact le_add_of_nonneg_right (hMR.energyQuad_nonneg _)

/-- Attainment of `coarseApproxErrSq` at the $M_R$-orthogonal projection $v_c^*$. -/
theorem exists_coarseApproxErrSq_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (MR : Matrix I I ℝ) (P : Matrix I J ℝ) (v : I → ℝ) :
    ∃ vc : J → ℝ, coarseApproxErrSq MR P v = Matrix.energyQuad MR (v - P *ᵥ vc) := by
  refine ⟨(Matrix.amgCoarseMatrix Pᵀ MR P)⁻¹ *ᵥ (Pᵀ *ᵥ (MR *ᵥ v)), ?_⟩
  simp only [coarseApproxErrSq, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]

/-- Upper bound `coarseApproxErrSq MR P v ≤ Matrix.energyQuad MR v` (setting `vc = 0`). -/
theorem coarseApproxErrSq_le_energyQuad {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {MR : Matrix I I ℝ} (hMR : MR.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (v : I → ℝ) :
    coarseApproxErrSq MR P v ≤ Matrix.energyQuad MR v := by
  simpa using coarseApproxErrSq_le hMR hP v 0

/-- $M_R$-energy bound on the $M_R$-orthogonal projection onto $\mathrm{im}(P)$:
`Matrix.energyQuad MR (Matrix.amgCoarseCorrection Pᵀ MR P *ᵥ (MR *ᵥ v)) ≤ Matrix.energyQuad MR v`.
-/
theorem energyQuad_amgCoarseCorrection_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {MR : Matrix I I ℝ} (hMR : MR.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (v : I → ℝ) :
    Matrix.energyQuad MR (Matrix.amgCoarseCorrection Pᵀ MR P *ᵥ (MR *ᵥ v)) ≤
      Matrix.energyQuad MR v := by
  classical
  have hAc_pos : (Matrix.amgCoarseMatrix Pᵀ MR P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hMR hP
  have hpyth := Matrix.amgErrorPropagation_energy_pythagorean hMR.isHermitian hAc_pos.isUnit v
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mulVec_mulVec] at hpyth
  have he := coarseApproxErrSq_nonneg hMR P v
  simp only [coarseApproxErrSq, Matrix.energyQuad_apply] at he ⊢
  linarith

/-- Xu–Zikatanov constant (`\label{lemma3}`):
$K(P) = \sup_{v : \|v\|_A^2 > 0} \frac{\min_{v_c} \|v - P v_c\|_{M_R}^2}{\|v\|_A^2}$. -/
noncomputable def xuZikatanovConst {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A MR : Matrix I I ℝ) (P : Matrix I J ℝ) : ℝ :=
  sSup { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
    q = coarseApproxErrSq MR P v / Matrix.energyQuad A v }

/-- Definitional expansion of `xuZikatanovConst`. -/
theorem xuZikatanovConst_def {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A MR : Matrix I I ℝ) (P : Matrix I J ℝ) :
    xuZikatanovConst A MR P =
      sSup { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
        q = coarseApproxErrSq MR P v / Matrix.energyQuad A v } := rfl

/-- Squared $A$-operator norm of a matrix $E : \mathrm{Matrix}\, I\, I\, \mathbb{R}$:
$\|E\|_A^2 = \sup_{v : \|v\|_A^2 > 0} \frac{\|E v\|_A^2}{\|v\|_A^2}$. -/
noncomputable def twoGridEnergyNormSq {I : Type*} [Fintype I] (A E : Matrix I I ℝ) : ℝ :=
  sSup { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
    q = Matrix.energyQuad A (E *ᵥ v) / Matrix.energyQuad A v }

/-- Upper bound `xuZikatanovConst A MR P ≤ Ca` whenever `coarseApproxErrSq MR P v ≤ Ca * ‖v‖_A^2`
for all `v`. -/
theorem xuZikatanovConst_le_of_bound {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ}
    (P : Matrix I J ℝ) {Ca : ℝ} (hCa : 0 ≤ Ca)
    (hbound : ∀ v : I → ℝ, coarseApproxErrSq MR P v ≤ Ca * Matrix.energyQuad A v) :
    xuZikatanovConst A MR P ≤ Ca := by
  by_cases hempty : { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
      q = coarseApproxErrSq MR P v / Matrix.energyQuad A v }.Nonempty
  · refine csSup_le hempty ?_
    rintro q ⟨v, hv_pos, rfl⟩
    exact (div_le_iff₀ hv_pos).mpr (hbound v)
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp only [xuZikatanovConst, hempty, Real.sSup_empty]
    exact hCa

/-- Pointwise bound `coarseApproxErrSq MR P v ≤ xuZikatanovConst A MR P * Matrix.energyQuad A v`
when `0 < Matrix.energyQuad A v` and `coarseApproxErrSq MR P w ≤ Ca * Matrix.energyQuad A w`
holds globally for some `Ca`. -/
theorem coarseApproxErrSq_le_xuZikatanovConst_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ}
    (P : Matrix I J ℝ) {Ca : ℝ}
    (hbound : ∀ w : I → ℝ, coarseApproxErrSq MR P w ≤ Ca * Matrix.energyQuad A w)
    {v : I → ℝ} (hv : 0 < Matrix.energyQuad A v) :
    coarseApproxErrSq MR P v ≤ xuZikatanovConst A MR P * Matrix.energyQuad A v := by
  have hbdd : BddAbove { q : ℝ | ∃ w : I → ℝ, 0 < Matrix.energyQuad A w ∧
      q = coarseApproxErrSq MR P w / Matrix.energyQuad A w } := by
    refine ⟨Ca, ?_⟩
    rintro q ⟨w, hw, rfl⟩
    exact (div_le_iff₀ hw).mpr (hbound w)
  have hmem : coarseApproxErrSq MR P v / Matrix.energyQuad A v ∈
      { q : ℝ | ∃ w : I → ℝ, 0 < Matrix.energyQuad A w ∧
        q = coarseApproxErrSq MR P w / Matrix.energyQuad A w } := ⟨v, hv, rfl⟩
  exact (div_le_iff₀ hv).mp (le_csSup hbdd hmem)

/-- Nonnegativity of `xuZikatanovConst A MR P`. -/
theorem xuZikatanovConst_nonneg {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ} (hMR : MR.PosDef) (P : Matrix I J ℝ) :
    0 ≤ xuZikatanovConst A MR P := by
  by_cases hempty : { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
      q = coarseApproxErrSq MR P v / Matrix.energyQuad A v }.Nonempty
  · obtain ⟨q₀, v₀, hv₀, rfl⟩ := hempty
    by_cases hbdd : BddAbove { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
        q = coarseApproxErrSq MR P v / Matrix.energyQuad A v }
    · exact le_trans (div_nonneg (coarseApproxErrSq_nonneg hMR P v₀) hv₀.le)
        (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
    · simp only [xuZikatanovConst, Real.sSup_of_not_bddAbove hbdd, le_refl]
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp only [xuZikatanovConst, hempty, Real.sSup_empty, le_refl]

/-- Cauchy–Schwarz inequality in the positive definite inner product `dotProduct x (M *ᵥ y)`. -/
theorem sq_dotProduct_mulVec_le {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : M.PosDef) (x y : I → ℝ) :
    (dotProduct x (M *ᵥ y)) ^ 2 ≤ Matrix.energyQuad M x * Matrix.energyQuad M y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hy_pos : 0 < Matrix.energyQuad M y := hM.energyQuad_pos hy
    let t : ℝ := dotProduct x (M *ᵥ y) / Matrix.energyQuad M y
    have hnonneg : 0 ≤ Matrix.energyQuad M (x - t • y) := hM.energyQuad_nonneg _
    have hxy_symm : dotProduct y (M *ᵥ x) = dotProduct x (M *ᵥ y) :=
      dotProduct_mulVec_symm hM.isHermitian.isSymm x y
    have hexp : Matrix.energyQuad M (x - t • y) =
        Matrix.energyQuad M x - 2 * t * dotProduct x (M *ᵥ y) +
          t ^ 2 * Matrix.energyQuad M y := by
      simp only [Matrix.energyQuad_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hxy_symm]
      ring
    rw [hexp] at hnonneg
    have hsub : Matrix.energyQuad M x -
        (dotProduct x (M *ᵥ y)) ^ 2 / Matrix.energyQuad M y ≥ 0 := by
      have ht_eq : 2 * t * dotProduct x (M *ᵥ y) - t ^ 2 * Matrix.energyQuad M y =
          (dotProduct x (M *ᵥ y)) ^ 2 / Matrix.energyQuad M y := by
        simp only [t]
        field_simp [hy_pos.ne']
        ring
      linarith
    exact (div_le_iff₀ hy_pos).mp (by linarith)

private theorem energyQuad_one_sub_mul_of_sq {I : Type*} [Fintype I] [DecidableEq I]
    {A R MR : Matrix I I ℝ} (hA : A.IsSymm) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A) (z : I → ℝ) :
    Matrix.energyQuad A ((1 - R * A) *ᵥ z) =
      Matrix.energyQuad A z - Matrix.energyQuad MR⁻¹ (A *ᵥ z) := by
  have hadj : A * (1 - R * A) = (1 - R * A)ᵀ * A := by
    rw [transpose_sub, transpose_one, transpose_mul, hR.eq, hA.eq, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have h1 : Matrix.energyQuad A ((1 - R * A) *ᵥ z) =
      dotProduct z (A *ᵥ (((1 - R * A) ^ 2) *ᵥ z)) := by
    calc Matrix.energyQuad A ((1 - R * A) *ᵥ z)
        = dotProduct ((1 - R * A) *ᵥ z) (A *ᵥ ((1 - R * A) *ᵥ z)) :=
          Matrix.energyQuad_apply A _
      _ = dotProduct z ((1 - R * A)ᵀ *ᵥ (A *ᵥ ((1 - R * A) *ᵥ z))) :=
          dotProduct_mulVec_left _ _ _
      _ = dotProduct z (((1 - R * A)ᵀ * A) *ᵥ ((1 - R * A) *ᵥ z)) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct z ((A * (1 - R * A)) *ᵥ ((1 - R * A) *ᵥ z)) := by
          rw [← hadj]
      _ = dotProduct z (A *ᵥ (((1 - R * A) * (1 - R * A)) *ᵥ z)) := by
          simp only [← Matrix.mulVec_mulVec]
      _ = dotProduct z (A *ᵥ (((1 - R * A) ^ 2) *ᵥ z)) := by
          rw [sq]
  calc Matrix.energyQuad A ((1 - R * A) *ᵥ z)
      = dotProduct z (A *ᵥ (((1 - R * A) ^ 2) *ᵥ z)) := h1
    _ = dotProduct z (A *ᵥ ((1 - MR⁻¹ * A) *ᵥ z)) := by rw [hsq]
    _ = dotProduct z (A *ᵥ (z - MR⁻¹ *ᵥ (A *ᵥ z))) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    _ = dotProduct z (A *ᵥ z - A *ᵥ (MR⁻¹ *ᵥ (A *ᵥ z))) := by
        rw [Matrix.mulVec_sub]
    _ = dotProduct z (A *ᵥ z) - dotProduct z (A *ᵥ (MR⁻¹ *ᵥ (A *ᵥ z))) :=
        dotProduct_sub _ _ _
    _ = Matrix.energyQuad A z - dotProduct (A *ᵥ z) (MR⁻¹ *ᵥ (A *ᵥ z)) := by
        rw [← Matrix.energyQuad_apply,
          (dotProduct_mulVec_symm hA (MR⁻¹ *ᵥ (A *ᵥ z)) z).trans (dotProduct_comm _ _)]
    _ = Matrix.energyQuad A z - Matrix.energyQuad MR⁻¹ (A *ᵥ z) := by
        rw [← Matrix.energyQuad_apply]

private theorem xuZikatanovConst_lower_of_orth {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ}
    (hMR : MR.PosDef) (P : Matrix I J ℝ) {Ca : ℝ}
    (hCa : ∀ v : I → ℝ, coarseApproxErrSq MR P v ≤ Ca * Matrix.energyQuad A v)
    {z : I → ℝ} (hz_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0)
    (hz_norm : Matrix.energyQuad A z = 1) :
    1 ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ z) * xuZikatanovConst A MR P := by
  have hMRinv_pos : MR⁻¹.PosDef := hMR.inv
  obtain ⟨vc, hvc⟩ := exists_coarseApproxErrSq_eq MR P z
  have horth_vc : dotProduct (A *ᵥ z) (z - P *ᵥ vc) = 1 := by
    have hp : dotProduct (A *ᵥ z) (P *ᵥ vc) = 0 := by
      rw [dotProduct_comm, hz_orth vc]
    rw [dotProduct_sub, hp, sub_zero, dotProduct_comm, ← Matrix.energyQuad_apply, hz_norm]
  have hMR_det : IsUnit MR.det := (Matrix.isUnit_iff_isUnit_det MR).mp hMR.isUnit
  have hMR_id : dotProduct (A *ᵥ z) (z - P *ᵥ vc) =
      dotProduct (A *ᵥ z) (MR⁻¹ *ᵥ (MR *ᵥ (z - P *ᵥ vc))) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMR_det, Matrix.one_mulVec]
  have hcs := sq_dotProduct_mulVec_le hMRinv_pos (A *ᵥ z) (MR *ᵥ (z - P *ᵥ vc))
  rw [← hMR_id, horth_vc, one_pow] at hcs
  have hMR_quad : Matrix.energyQuad MR⁻¹ (MR *ᵥ (z - P *ᵥ vc)) =
      Matrix.energyQuad MR (z - P *ᵥ vc) := by
    rw [Matrix.energyQuad_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMR_det,
      Matrix.one_mulVec, dotProduct_comm, ← Matrix.energyQuad_apply]
  rw [hMR_quad, ← hvc] at hcs
  have hk_le := coarseApproxErrSq_le_xuZikatanovConst_mul P hCa
    (by rw [hz_norm]; exact zero_lt_one)
  rw [hz_norm, mul_one] at hk_le
  exact hcs.trans (mul_le_mul_of_nonneg_left hk_le (hMRinv_pos.energyQuad_nonneg _))

private theorem coarseApproxErrSq_le_inv_min_eig {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ}
    (hA : A.PosDef) (hMR : MR.PosDef) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀)
    (hmin_y : ∀ y : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ y) = 0) →
      0 < Matrix.energyQuad A y → lam₀ * Matrix.energyQuad A y ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ y))
    (v : I → ℝ) :
    coarseApproxErrSq MR P v ≤ (1 / lam₀) * Matrix.energyQuad A v := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hMR_det : IsUnit MR.det := (Matrix.isUnit_iff_isUnit_det MR).mp hMR.isUnit
  have hAc_pos : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hA hP
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := hAc_pos.isUnit
  have hMRc_pos : (Matrix.amgCoarseMatrix Pᵀ MR P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hMR hP
  have hMRc_unit : IsUnit (Matrix.amgCoarseMatrix Pᵀ MR P) := hMRc_pos.isUnit
  let cA := (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ v))
  let z := Matrix.amgErrorPropagation Pᵀ A P *ᵥ v
  have hz_decomp : v = P *ᵥ cA + z := by
    simp only [cA, z, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hz_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0 := by
    intro c
    have hrest : Pᵀ *ᵥ (A *ᵥ z) = 0 := by
      calc Pᵀ *ᵥ (A *ᵥ z)
          = (Pᵀ * A * Matrix.amgErrorPropagation Pᵀ A P) *ᵥ v := by
            simp only [z, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 *ᵥ v := by rw [Matrix.restriction_mul_mul_amgErrorPropagation hAc_unit]
        _ = 0 := Matrix.zero_mulVec v
    rw [dotProduct_mulVec_left, hrest, dotProduct_zero]
  have hz_energy_le : Matrix.energyQuad A z ≤ Matrix.energyQuad A v := by
    have horth_pz : dotProduct (P *ᵥ cA) (A *ᵥ z) = 0 := hz_orth cA
    have horth_zp : dotProduct z (A *ᵥ (P *ᵥ cA)) = 0 := by
      rw [dotProduct_mulVec_symm hA.isHermitian.isSymm (P *ᵥ cA) z, horth_pz]
    have hpyth : Matrix.energyQuad A v =
        Matrix.energyQuad A (P *ᵥ cA) + Matrix.energyQuad A z := by
      rw [hz_decomp]
      simp only [Matrix.energyQuad_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        horth_pz, horth_zp, add_zero, zero_add]
    linarith [hA.energyQuad_nonneg (P *ᵥ cA)]
  let cM := (Matrix.amgCoarseMatrix Pᵀ MR P)⁻¹ *ᵥ (Pᵀ *ᵥ (MR *ᵥ z))
  let ztilde := Matrix.amgErrorPropagation Pᵀ MR P *ᵥ z
  have hzt_decomp : z = P *ᵥ cM + ztilde := by
    simp only [cM, ztilde, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hzt_orth_MR : Pᵀ *ᵥ (MR *ᵥ ztilde) = 0 := by
    calc Pᵀ *ᵥ (MR *ᵥ ztilde)
        = (Pᵀ * MR * Matrix.amgErrorPropagation Pᵀ MR P) *ᵥ z := by
          simp only [ztilde, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 *ᵥ z := by rw [Matrix.restriction_mul_mul_amgErrorPropagation hMRc_unit]
      _ = 0 := Matrix.zero_mulVec z
  have hcoarse_le_zt : coarseApproxErrSq MR P v ≤ Matrix.energyQuad MR ztilde := by
    have hv_diff : v - P *ᵥ (cA + cM) = ztilde := by
      rw [hz_decomp, hzt_decomp, Matrix.mulVec_add]
      abel
    calc coarseApproxErrSq MR P v
        ≤ Matrix.energyQuad MR (v - P *ᵥ (cA + cM)) := coarseApproxErrSq_le hMR hP v (cA + cM)
      _ = Matrix.energyQuad MR ztilde := by rw [hv_diff]
  by_cases hzt0 : ztilde = 0
  · have hzt_zero : Matrix.energyQuad MR ztilde = 0 := by
      rw [hzt0, Matrix.energyQuad_zero]
    exact hcoarse_le_zt.trans (hzt_zero ▸ mul_nonneg (by positivity) (hA.energyQuad_nonneg v))
  · have hzt_pos : 0 < Matrix.energyQuad MR ztilde := hMR.energyQuad_pos hzt0
    let y := A⁻¹ *ᵥ (MR *ᵥ ztilde)
    have hAy : A *ᵥ y = MR *ᵥ ztilde := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]
    have hy_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ y) = 0 := by
      intro c
      rw [hAy, dotProduct_mulVec_left, hzt_orth_MR, dotProduct_zero]
    have hzy : dotProduct z (A *ᵥ y) = Matrix.energyQuad MR ztilde := by
      rw [hAy, hzt_decomp, add_dotProduct, dotProduct_mulVec_left, hzt_orth_MR,
        dotProduct_zero, zero_add, ← Matrix.energyQuad_apply]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, Matrix.mulVec_zero, dotProduct_zero] at hzy
      linarith
    have hy_pos : 0 < Matrix.energyQuad A y := hA.energyQuad_pos hy_ne
    have hmin_y' := hmin_y y hy_orth hy_pos
    have hinv_id : MR⁻¹ *ᵥ (MR *ᵥ ztilde) = ztilde := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMR_det, Matrix.one_mulVec]
    have hMy_eq : Matrix.energyQuad MR⁻¹ (A *ᵥ y) = Matrix.energyQuad MR ztilde := by
      rw [hAy, Matrix.energyQuad_apply, hinv_id, dotProduct_comm, ← Matrix.energyQuad_apply]
    rw [hMy_eq] at hmin_y'
    have hcs_zy := sq_dotProduct_mulVec_le hA z y
    rw [hzy] at hcs_zy
    have hprod1 : lam₀ * Matrix.energyQuad MR ztilde ^ 2 ≤
        Matrix.energyQuad A z * Matrix.energyQuad MR ztilde := by
      calc lam₀ * Matrix.energyQuad MR ztilde ^ 2
          ≤ lam₀ * (Matrix.energyQuad A z * Matrix.energyQuad A y) :=
            mul_le_mul_of_nonneg_left hcs_zy hlam₀_pos.le
        _ = Matrix.energyQuad A z * (lam₀ * Matrix.energyQuad A y) := by ring
        _ ≤ Matrix.energyQuad A z * Matrix.energyQuad MR ztilde :=
            mul_le_mul_of_nonneg_left hmin_y' (hA.energyQuad_nonneg z)
    have hzt_le_z : lam₀ * Matrix.energyQuad MR ztilde ≤ Matrix.energyQuad A z := by
      nlinarith
    have hzt_le_v : Matrix.energyQuad MR ztilde ≤ (1 / lam₀) * Matrix.energyQuad A v := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam₀_pos]
      linarith [mul_comm (Matrix.energyQuad MR ztilde) lam₀]
    exact hcoarse_le_zt.trans hzt_le_v

private theorem twoGridOneSided_energyQuad_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR R : Matrix I I ℝ}
    (hA : A.PosDef) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    {lam₀ : ℝ} (h1_sub_nonneg : 0 ≤ 1 - lam₀)
    (hmin_z : ∀ z : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0) →
      0 < Matrix.energyQuad A z →
      lam₀ * Matrix.energyQuad A z ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ z))
    (v : I → ℝ) :
    Matrix.energyQuad A ((Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) *ᵥ v) ≤
      (1 - lam₀) * Matrix.energyQuad A v := by
  have hAc_pos : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hA hP
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := hAc_pos.isUnit
  have hadj_S : A * (1 - R * A) = (1 - R * A)ᵀ * A := by
    rw [transpose_sub, transpose_one, transpose_mul, hR.eq, hA.isHermitian.isSymm.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hadj_P : A * Matrix.amgErrorPropagation Pᵀ A P =
      (Matrix.amgErrorPropagation Pᵀ A P)ᵀ * A :=
    Matrix.mul_amgErrorPropagation_eq_transpose_mul hA.isHermitian.isSymm P
  have hidem_P : Matrix.amgErrorPropagation Pᵀ A P * Matrix.amgErrorPropagation Pᵀ A P =
      Matrix.amgErrorPropagation Pᵀ A P :=
    Matrix.amgErrorPropagation_mul_self hAc_unit
  set z := (Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) *ᵥ v
  by_cases hz : z = 0
  · rw [hz, Matrix.energyQuad_zero]
    exact mul_nonneg h1_sub_nonneg (hA.energyQuad_nonneg v)
  · have hz_pos : 0 < Matrix.energyQuad A z := hA.energyQuad_pos hz
    have hz_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0 := by
      intro c
      have hrest : Pᵀ *ᵥ (A *ᵥ z) = 0 := by
        calc Pᵀ *ᵥ (A *ᵥ z)
            = (Pᵀ * A * Matrix.amgErrorPropagation Pᵀ A P) *ᵥ ((1 - R * A) *ᵥ v) := by
              simp only [z, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by
              rw [Matrix.restriction_mul_mul_amgErrorPropagation hAc_unit, Matrix.zero_mulVec]
      rw [dotProduct_mulVec_left, hrest, dotProduct_zero]
    have hmin_z' := hmin_z z hz_orth hz_pos
    have hSz_le : Matrix.energyQuad A ((1 - R * A) *ᵥ z) ≤
        (1 - lam₀) * Matrix.energyQuad A z := by
      rw [energyQuad_one_sub_mul_of_sq hA.isHermitian.isSymm hR hsq z]
      linarith
    have hPz : Matrix.amgErrorPropagation Pᵀ A P *ᵥ z = z := by
      calc Matrix.amgErrorPropagation Pᵀ A P *ᵥ z
          = (Matrix.amgErrorPropagation Pᵀ A P * Matrix.amgErrorPropagation Pᵀ A P) *ᵥ
              ((1 - R * A) *ᵥ v) := by
            simp only [z, ← Matrix.mulVec_mulVec]
        _ = z := by
            rw [hidem_P]
            simp only [z, ← Matrix.mulVec_mulVec]
    have hzz : Matrix.energyQuad A z = dotProduct v (A *ᵥ ((1 - R * A) *ᵥ z)) := by
      calc Matrix.energyQuad A z
          = dotProduct z (A *ᵥ z) := Matrix.energyQuad_apply A z
        _ = dotProduct (Matrix.amgErrorPropagation Pᵀ A P *ᵥ ((1 - R * A) *ᵥ v)) (A *ᵥ z) := by
            simp only [z, ← Matrix.mulVec_mulVec]
        _ = dotProduct ((1 - R * A) *ᵥ v)
              (((Matrix.amgErrorPropagation Pᵀ A P)ᵀ * A) *ᵥ z) := by
            rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
        _ = dotProduct ((1 - R * A) *ᵥ v) (A *ᵥ (Matrix.amgErrorPropagation Pᵀ A P *ᵥ z)) := by
            rw [← hadj_P, ← Matrix.mulVec_mulVec]
        _ = dotProduct ((1 - R * A) *ᵥ v) (A *ᵥ z) := by rw [hPz]
        _ = dotProduct v (((1 - R * A)ᵀ * A) *ᵥ z) := by
            rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
        _ = dotProduct v (A *ᵥ ((1 - R * A) *ᵥ z)) := by
            rw [← hadj_S, ← Matrix.mulVec_mulVec]
    have hcsA := sq_dotProduct_mulVec_le hA v ((1 - R * A) *ᵥ z)
    rw [← hzz] at hcsA
    have hmul : Matrix.energyQuad A z * Matrix.energyQuad A z ≤
        ((1 - lam₀) * Matrix.energyQuad A v) * Matrix.energyQuad A z := by
      calc Matrix.energyQuad A z * Matrix.energyQuad A z
          = Matrix.energyQuad A z ^ 2 := (sq _).symm
        _ ≤ Matrix.energyQuad A v * ((1 - lam₀) * Matrix.energyQuad A z) :=
            hcsA.trans (mul_le_mul_of_nonneg_left hSz_le (hA.energyQuad_nonneg v))
        _ = ((1 - lam₀) * Matrix.energyQuad A v) * Matrix.energyQuad A z := by ring
    exact le_of_mul_le_mul_right hmul hz_pos

private theorem dotProduct_min_eig_twoGridOneSided_eq {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {A MR R E : Matrix I I ℝ}
    (hA : A.PosDef) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A)
    {P : Matrix I J ℝ}
    (hE : E = Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A))
    {z₀ w₀ : I → ℝ} (hw₀ : w₀ = (1 - R * A) *ᵥ z₀)
    (hz₀_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z₀) = 0)
    (hz₀_norm : Matrix.energyQuad A z₀ = 1)
    {lam₀ : ℝ} (hlam₀_eq : lam₀ = Matrix.energyQuad MR⁻¹ (A *ᵥ z₀)) :
    dotProduct z₀ (A *ᵥ (E *ᵥ w₀)) = 1 - lam₀ := by
  have hadj_S : A * (1 - R * A) = (1 - R * A)ᵀ * A := by
    rw [transpose_sub, transpose_one, transpose_mul, hR.eq, hA.isHermitian.isSymm.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hadj_P : A * Matrix.amgErrorPropagation Pᵀ A P =
      (Matrix.amgErrorPropagation Pᵀ A P)ᵀ * A :=
    Matrix.mul_amgErrorPropagation_eq_transpose_mul hA.isHermitian.isSymm P
  have hw₀_A : Matrix.energyQuad A w₀ = 1 - lam₀ := by
    rw [hw₀, energyQuad_one_sub_mul_of_sq hA.isHermitian.isSymm hR hsq z₀,
      hz₀_norm, ← hlam₀_eq]
  have hPz₀ : Matrix.amgErrorPropagation Pᵀ A P *ᵥ z₀ = z₀ := by
    have h1 : Pᵀ *ᵥ (A *ᵥ z₀) = 0 := by
      ext j
      have hcol : P.col j = P *ᵥ Pi.single j 1 := by simp [Matrix.mulVec_single]
      have horth_j := hz₀_orth (Pi.single j 1)
      rw [← hcol] at horth_j
      simpa [Matrix.mulVec, dotProduct] using horth_j
    simp only [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero, sub_zero]
  rw [hE]
  calc
    dotProduct z₀ (A *ᵥ ((Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) *ᵥ w₀))
      = dotProduct z₀
          ((A * Matrix.amgErrorPropagation Pᵀ A P) *ᵥ ((1 - R * A) *ᵥ w₀)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = dotProduct z₀
          (((Matrix.amgErrorPropagation Pᵀ A P)ᵀ * A) *ᵥ ((1 - R * A) *ᵥ w₀)) := by
        rw [hadj_P]
    _ = dotProduct (Matrix.amgErrorPropagation Pᵀ A P *ᵥ z₀)
          (A *ᵥ ((1 - R * A) *ᵥ w₀)) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left]
    _ = dotProduct z₀ (A *ᵥ ((1 - R * A) *ᵥ w₀)) := by rw [hPz₀]
    _ = dotProduct z₀ (((1 - R * A)ᵀ * A) *ᵥ w₀) := by
        rw [Matrix.mulVec_mulVec, hadj_S]
    _ = dotProduct ((1 - R * A) *ᵥ z₀) (A *ᵥ w₀) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left]
    _ = dotProduct w₀ (A *ᵥ w₀) := by rw [← hw₀]
    _ = 1 - lam₀ := hw₀_A

private theorem twoGridOneSided_energyNormSq_le {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {A MR R E : Matrix I I ℝ}
    (hA : A.PosDef) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hE : E = Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A))
    {z₀ : I → ℝ} (hz₀_norm : Matrix.energyQuad A z₀ = 1)
    {lam₀ : ℝ} (hlam₀_eq : lam₀ = Matrix.energyQuad MR⁻¹ (A *ᵥ z₀))
    (hmin_z : ∀ z : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0) →
      0 < Matrix.energyQuad A z →
      lam₀ * Matrix.energyQuad A z ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ z)) :
    twoGridEnergyNormSq A E ≤ 1 - lam₀ := by
  have h1_sub_nonneg : 0 ≤ 1 - lam₀ := by
    have h0 := energyQuad_one_sub_mul_of_sq hA.isHermitian.isSymm hR hsq z₀
    rw [hz₀_norm, ← hlam₀_eq] at h0
    have hnn := hA.energyQuad_nonneg ((1 - R * A) *ᵥ z₀)
    linarith
  have hub_E : ∀ v : I → ℝ, Matrix.energyQuad A (E *ᵥ v) ≤ (1 - lam₀) * Matrix.energyQuad A v := by
    intro v
    rw [hE]
    exact twoGridOneSided_energyQuad_le hA hR hsq hP h1_sub_nonneg hmin_z v
  refine csSup_le ⟨Matrix.energyQuad A (E *ᵥ z₀) / Matrix.energyQuad A z₀, z₀,
    by rw [hz₀_norm]; exact zero_lt_one, rfl⟩ ?_
  rintro q ⟨v, hv_pos, rfl⟩
  exact (div_le_iff₀ hv_pos).mpr (hub_E v)

private theorem twoGridOneSided_energyNormSq_ge {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {A MR R E : Matrix I I ℝ}
    (hA : A.PosDef) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hE : E = Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A))
    {z₀ w₀ : I → ℝ} (hw₀ : w₀ = (1 - R * A) *ᵥ z₀)
    (hz₀_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z₀) = 0)
    (hz₀_norm : Matrix.energyQuad A z₀ = 1)
    {lam₀ : ℝ} (hlam₀_eq : lam₀ = Matrix.energyQuad MR⁻¹ (A *ᵥ z₀))
    (hmin_z : ∀ z : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0) →
      0 < Matrix.energyQuad A z →
      lam₀ * Matrix.energyQuad A z ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ z)) :
    1 - lam₀ ≤ twoGridEnergyNormSq A E := by
  have h1_sub_nonneg : 0 ≤ 1 - lam₀ := by
    have h0 := energyQuad_one_sub_mul_of_sq hA.isHermitian.isSymm hR hsq z₀
    rw [hz₀_norm, ← hlam₀_eq] at h0
    have hnn := hA.energyQuad_nonneg ((1 - R * A) *ᵥ z₀)
    linarith
  have hub_E : ∀ v : I → ℝ, Matrix.energyQuad A (E *ᵥ v) ≤ (1 - lam₀) * Matrix.energyQuad A v := by
    intro v
    rw [hE]
    exact twoGridOneSided_energyQuad_le hA hR hsq hP h1_sub_nonneg hmin_z v
  have hbdd : BddAbove { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
      q = Matrix.energyQuad A (E *ᵥ v) / Matrix.energyQuad A v } := by
    refine ⟨1 - lam₀, ?_⟩
    rintro q ⟨v, hv_pos, rfl⟩
    exact (div_le_iff₀ hv_pos).mpr (hub_E v)
  rcases eq_or_lt_of_le h1_sub_nonneg with hzero | hpos_sub
  · rw [← hzero]
    have hmem0 : Matrix.energyQuad A (E *ᵥ z₀) / Matrix.energyQuad A z₀ ∈
        { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
          q = Matrix.energyQuad A (E *ᵥ v) / Matrix.energyQuad A v } :=
      ⟨z₀, by rw [hz₀_norm]; exact zero_lt_one, rfl⟩
    exact (div_nonneg (hA.energyQuad_nonneg _) (hA.energyQuad_nonneg _)).trans
      (le_csSup hbdd hmem0)
  · have hw₀_A : Matrix.energyQuad A w₀ = 1 - lam₀ := by
      rw [hw₀, energyQuad_one_sub_mul_of_sq hA.isHermitian.isSymm hR hsq z₀,
        hz₀_norm, ← hlam₀_eq]
    have hw₀_pos : 0 < Matrix.energyQuad A w₀ := hw₀_A ▸ hpos_sub
    have hinner := dotProduct_min_eig_twoGridOneSided_eq hA hR hsq hE hw₀
      hz₀_orth hz₀_norm hlam₀_eq
    have hcs0 := sq_dotProduct_mulVec_le hA z₀ (E *ᵥ w₀)
    rw [hinner, hz₀_norm, one_mul] at hcs0
    have hdiv : 1 - lam₀ ≤ Matrix.energyQuad A (E *ᵥ w₀) / Matrix.energyQuad A w₀ := by
      rw [le_div_iff₀ hw₀_pos, hw₀_A]
      calc (1 - lam₀) * (1 - lam₀) = (1 - lam₀) ^ 2 := (sq _).symm
        _ ≤ Matrix.energyQuad A (E *ᵥ w₀) := hcs0
    have hmem : Matrix.energyQuad A (E *ᵥ w₀) / Matrix.energyQuad A w₀ ∈
        { q : ℝ | ∃ v : I → ℝ, 0 < Matrix.energyQuad A v ∧
          q = Matrix.energyQuad A (E *ᵥ v) / Matrix.energyQuad A v } :=
      ⟨w₀, hw₀_pos, rfl⟩
    exact hdiv.trans (le_csSup hbdd hmem)

private lemma exists_energyQuad_coercive {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (hI_ne : Nonempty I) :
    ∃ c > 0, ∀ v : I → ℝ, c * ‖v‖ ^ 2 ≤ Matrix.energyQuad A v := by
  classical
  have hcontA : Continuous (fun v : I → ℝ ↦ Matrix.energyQuad A v) :=
    Continuous.dotProduct continuous_id A.mulVecLin.continuous_of_finiteDimensional
  have hsphere : IsCompact (Metric.sphere (0 : I → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : I → ℝ) 1).Nonempty := by
    obtain ⟨i₀⟩ := hI_ne
    refine ⟨(Pi.single i₀ (1 : ℝ) : I → ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · by_cases hi : i = i₀
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · simpa using norm_le_pi_norm (Pi.single i₀ (1 : ℝ) : I → ℝ) i₀
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hsphere.exists_isMinOn hne hcontA.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv₀_mem; norm_num at hv₀_mem
  refine ⟨Matrix.energyQuad A v₀, hA.energyQuad_pos hv₀_ne, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : I → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    have hle : Matrix.energyQuad A v₀ ≤ Matrix.energyQuad A (‖v‖⁻¹ • v) := hv₀_min hmem
    rw [Matrix.energyQuad_smul, inv_pow] at hle
    exact mul_comm (Matrix.energyQuad A v₀) (‖v‖ ^ 2) ▸
      (le_inv_mul_iff₀ (sq_pos_of_pos hnv)).mp hle

private lemma exists_coarseApproxErrSq_le_mul_energyQuad {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR : Matrix I I ℝ} (hA : A.PosDef) (hMR : MR.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (hI_ne : Nonempty I) :
    ∃ Ca : ℝ, ∀ v : I → ℝ, coarseApproxErrSq MR P v ≤ Ca * Matrix.energyQuad A v := by
  classical
  obtain ⟨c_coerc, hc_coerc_pos, hc_coerc⟩ := exists_energyQuad_coercive hA hI_ne
  have hcontA : Continuous (fun v : I → ℝ ↦ Matrix.energyQuad A v) :=
    Continuous.dotProduct continuous_id A.mulVecLin.continuous_of_finiteDimensional
  have hcontMR : Continuous (fun v : I → ℝ ↦ Matrix.energyQuad MR v) :=
    Continuous.dotProduct continuous_id MR.mulVecLin.continuous_of_finiteDimensional
  have hcomp : IsCompact { v : I → ℝ | Matrix.energyQuad A v = 1 } := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_eq hcontA continuous_const, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (1 / c_coerc), fun v hv ↦ ?_⟩
    have hle := hc_coerc v
    rw [hv] at hle
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc_coerc_pos).mpr (by linarith only [hle]))
  obtain ⟨i₀⟩ := hI_ne
  have he₀_ne : (Pi.single i₀ (1 : ℝ) : I → ℝ) ≠ 0 := by simp
  have hpos_e₀ := hA.energyQuad_pos he₀_ne
  have hneA : { v : I → ℝ | Matrix.energyQuad A v = 1 }.Nonempty := by
    refine ⟨(Real.sqrt (Matrix.energyQuad A (Pi.single i₀ (1 : ℝ))))⁻¹ •
      (Pi.single i₀ (1 : ℝ) : I → ℝ), ?_⟩
    rw [Set.mem_ofPred_eq, Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hpos_e₀.le,
      inv_mul_cancel₀ hpos_e₀.ne']
  obtain ⟨v₁, _, hv₁_max⟩ := hcomp.exists_isMaxOn hneA hcontMR.continuousOn
  refine ⟨max (Matrix.energyQuad MR v₁) 1, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [coarseApproxErrSq]
  · have hpos : 0 < Matrix.energyQuad A v := hA.energyQuad_pos hv
    let s := Real.sqrt (Matrix.energyQuad A v)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hunit : Matrix.energyQuad A (s⁻¹ • v) = 1 := by
      rw [Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle1 : Matrix.energyQuad MR (s⁻¹ • v) ≤ Matrix.energyQuad MR v₁ := hv₁_max hunit
    rw [Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hpos.le,
      inv_mul_le_iff₀ hpos] at hle1
    calc coarseApproxErrSq MR P v
        ≤ Matrix.energyQuad MR v := coarseApproxErrSq_le_energyQuad hMR hP v
      _ ≤ Matrix.energyQuad MR v₁ * Matrix.energyQuad A v := by
          simpa [mul_comm] using hle1
      _ ≤ max (Matrix.energyQuad MR v₁) 1 * Matrix.energyQuad A v :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le

private lemma orth_unit_sphere_nonempty {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hdim : Fintype.card J < Fintype.card I) :
    { z : I → ℝ | (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0) ∧
      Matrix.energyQuad A z = 1 }.Nonempty := by
  classical
  have hAc_pos : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_amgCoarseMatrix hA hP
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := hAc_pos.isUnit
  have hfr_lt : Module.finrank ℝ (LinearMap.range P.mulVecLin) <
      Module.finrank ℝ (I → ℝ) := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective P.mulVecLin from hP),
      Module.finrank_pi]
    simpa using hdim
  have hnot_top : LinearMap.range P.mulVecLin ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfr_lt
    exact lt_irrefl _ hfr_lt
  obtain ⟨w, hw_not⟩ : ∃ w : I → ℝ, w ∉ LinearMap.range P.mulVecLin := by
    by_contra hall
    push Not at hall
    exact hnot_top (Submodule.eq_top_iff'.mpr hall)
  let z := Matrix.amgErrorPropagation Pᵀ A P *ᵥ w
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hw_not
    refine ⟨(Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ w)), ?_⟩
    have hsub : w - P *ᵥ ((Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ w))) = z := by
      simp only [z, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp (hsub.trans hz0)).symm
  have hz_orth : ∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0 := by
    intro c
    have hrest : Pᵀ *ᵥ (A *ᵥ z) = 0 := by
      calc Pᵀ *ᵥ (A *ᵥ z)
          = (Pᵀ * A * Matrix.amgErrorPropagation Pᵀ A P) *ᵥ w := by
            simp only [z, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 *ᵥ w := by rw [Matrix.restriction_mul_mul_amgErrorPropagation hAc_unit]
        _ = 0 := Matrix.zero_mulVec w
    rw [dotProduct_mulVec_left, hrest, dotProduct_zero]
  have hpos := hA.energyQuad_pos hz_ne
  let s := Real.sqrt (Matrix.energyQuad A z)
  refine ⟨s⁻¹ • z, fun c ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_smul, dotProduct_smul, hz_orth c, smul_zero]
  · rw [Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma orth_unit_sphere_isCompact {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I J ℝ)
    (hI_ne : Nonempty I) :
    IsCompact { z : I → ℝ | (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z) = 0) ∧
      Matrix.energyQuad A z = 1 } := by
  obtain ⟨c_coerc, hc_coerc_pos, hc_coerc⟩ := exists_energyQuad_coercive hA hI_ne
  have hcontA : Continuous (fun v : I → ℝ ↦ Matrix.energyQuad A v) :=
    Continuous.dotProduct continuous_id A.mulVecLin.continuous_of_finiteDimensional
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_eq hcontA continuous_const)
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun c ↦ isClosed_eq ?_ continuous_const
    exact Continuous.dotProduct continuous_const A.mulVecLin.continuous_of_finiteDimensional
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (1 / c_coerc), fun z hz ↦ ?_⟩
    have hle := hc_coerc z
    rw [hz.2] at hle
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc_coerc_pos).mpr (by linarith only [hle]))

private lemma exists_orth_unit_min_inv_energyQuad {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] {A MR : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hdim : Fintype.card J < Fintype.card I) :
    ∃ z₀ : I → ℝ,
      (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ z₀) = 0) ∧
      Matrix.energyQuad A z₀ = 1 ∧
      ∀ y : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ y) = 0) →
        0 < Matrix.energyQuad A y →
        Matrix.energyQuad MR⁻¹ (A *ᵥ z₀) * Matrix.energyQuad A y ≤
          Matrix.energyQuad MR⁻¹ (A *ᵥ y) := by
  have hI_ne : Nonempty I := by
    by_contra hemp
    have := not_nonempty_iff.mp hemp
    simp at hdim
  have hq_cont : Continuous (fun z : I → ℝ ↦ Matrix.energyQuad MR⁻¹ (A *ᵥ z)) :=
    Continuous.dotProduct A.mulVecLin.continuous_of_finiteDimensional
      (MR⁻¹.mulVecLin.continuous_of_finiteDimensional.comp
        A.mulVecLin.continuous_of_finiteDimensional)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (orth_unit_sphere_isCompact hA P hI_ne).exists_isMinOn
      (orth_unit_sphere_nonempty hA hP hdim) hq_cont.continuousOn
  refine ⟨z₀, hz₀_mem.1, hz₀_mem.2, fun y hy_orth hy_pos ↦ ?_⟩
  let sy := Real.sqrt (Matrix.energyQuad A y)
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
  have hy_mem : (sy⁻¹ • y) ∈
      { w : I → ℝ | (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ w) = 0) ∧
        Matrix.energyQuad A w = 1 } := by
    refine ⟨fun c ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul, dotProduct_smul, hy_orth c, smul_zero]
    · rw [Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
  have hmin_y : Matrix.energyQuad MR⁻¹ (A *ᵥ z₀) ≤
      Matrix.energyQuad MR⁻¹ (A *ᵥ (sy⁻¹ • y)) := hz₀_min hy_mem
  rw [Matrix.mulVec_smul, Matrix.energyQuad_smul, inv_pow, Real.sq_sqrt hy_pos.le,
    le_inv_mul_iff₀ hy_pos] at hmin_y
  calc Matrix.energyQuad MR⁻¹ (A *ᵥ z₀) * Matrix.energyQuad A y
      = Matrix.energyQuad A y * Matrix.energyQuad MR⁻¹ (A *ᵥ z₀) := mul_comm _ _
    _ ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ y) := hmin_y

/-- **Lemma 3.2 (`\label{lemma3}`, Xu–Zikatanov identity)**:
For positive definite $A$, positive definite smoother metric $M_R$ ($M_R = R^{-1}$ in the paper's
notation) with symmetrized smoother $(1 - R A)^2 = 1 - M_R^{-1} A$, and injective prolongation
$P$ with $\mathrm{range}(P) \neq \top$ (`Fintype.card J < Fintype.card I`), the two-grid error
propagator $E_{\mathrm{half}} = \Pi_A^\perp (1 - R A)$ satisfies
$$\|E_{\mathrm{half}}\|_A^2 = 1 - \frac{1}{K(P)}.$$
In particular, the symmetric two-grid preconditioner error operator
$E_{\mathrm{sym}} = I - B^{-1} A = (1 - R A) \Pi_A^\perp (1 - R A)$ satisfies
$\|E_{\mathrm{sym}}\|_A = \|E_{\mathrm{half}}\|_A^2 = 1 - \frac{1}{K(P)}$. -/
theorem twoGridOneSided_energyNormSq_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A MR R : Matrix I I ℝ}
    (hA : A.PosDef) (hMR : MR.PosDef) (hR : R.IsSymm)
    (hsq : (1 - R * A) ^ 2 = 1 - MR⁻¹ * A)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hdim : Fintype.card J < Fintype.card I) :
    twoGridEnergyNormSq A (Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) =
      1 - 1 / xuZikatanovConst A MR P := by
  have hI_ne : Nonempty I := by
    by_contra hemp
    have := not_nonempty_iff.mp hemp
    simp at hdim
  obtain ⟨Ca, hCa⟩ := exists_coarseApproxErrSq_le_mul_energyQuad hA hMR hP hI_ne
  obtain ⟨z₀, hz₀_orth, hz₀_norm, hmin_all⟩ :=
    exists_orth_unit_min_inv_energyQuad hA hP hdim
  have hAz₀_ne : A *ᵥ z₀ ≠ 0 := by
    intro h0
    have h1 := hz₀_norm
    rw [Matrix.energyQuad_apply, h0, dotProduct_zero] at h1
    norm_num at h1
  obtain ⟨lam₀, hlam₀_def⟩ : ∃ l : ℝ, l = Matrix.energyQuad MR⁻¹ (A *ᵥ z₀) := ⟨_, rfl⟩
  have hlam₀_pos : 0 < lam₀ := hlam₀_def ▸ hMR.inv.energyQuad_pos hAz₀_ne
  have hCS_z₀ : 1 ≤ lam₀ * xuZikatanovConst A MR P := by
    rw [hlam₀_def]
    exact xuZikatanovConst_lower_of_orth hMR P hCa hz₀_orth hz₀_norm
  have hK_pos : 0 < xuZikatanovConst A MR P := by
    by_contra hle
    push Not at hle
    have hnonpos : lam₀ * xuZikatanovConst A MR P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam₀_pos.le hle
    linarith only [hCS_z₀, hnonpos]
  have hinvK_le : 1 / xuZikatanovConst A MR P ≤ lam₀ := by
    rw [div_le_iff₀ hK_pos]
    exact hCS_z₀
  have hmin_all' : ∀ y : I → ℝ, (∀ c : J → ℝ, dotProduct (P *ᵥ c) (A *ᵥ y) = 0) →
      0 < Matrix.energyQuad A y →
      lam₀ * Matrix.energyQuad A y ≤ Matrix.energyQuad MR⁻¹ (A *ᵥ y) := by
    intro y hy_orth hy_pos
    rw [hlam₀_def]
    exact hmin_all y hy_orth hy_pos
  have hbound_K : ∀ v : I → ℝ, coarseApproxErrSq MR P v ≤ (1 / lam₀) * Matrix.energyQuad A v :=
    coarseApproxErrSq_le_inv_min_eig (MR := MR) (lam₀ := lam₀) hA hMR hP hlam₀_pos hmin_all'
  have hK_le : xuZikatanovConst A MR P ≤ 1 / lam₀ :=
    xuZikatanovConst_le_of_bound P (one_div_nonneg.mpr hlam₀_pos.le) hbound_K
  have hlam₀_le_invK : lam₀ ≤ 1 / xuZikatanovConst A MR P := by
    rw [le_div_iff₀ hK_pos]
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hlam₀_pos).mp hK_le)
  have hlam₀_eq : lam₀ = 1 / xuZikatanovConst A MR P := le_antisymm hlam₀_le_invK hinvK_le
  have hle_ub : twoGridEnergyNormSq A (Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) ≤
      1 - lam₀ :=
    twoGridOneSided_energyNormSq_le
      (MR := MR) (E := Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) (lam₀ := lam₀)
      hA hR hsq hP rfl hz₀_norm hlam₀_def hmin_all'
  have hge_lb : 1 - lam₀ ≤
      twoGridEnergyNormSq A (Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) :=
    twoGridOneSided_energyNormSq_ge
      (MR := MR) (E := Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A))
      (w₀ := (1 - R * A) *ᵥ z₀) (lam₀ := lam₀)
      hA hR hsq hP rfl rfl hz₀_orth hz₀_norm hlam₀_def hmin_all'
  have hmain_lam₀ : twoGridEnergyNormSq A (Matrix.amgErrorPropagation Pᵀ A P * (1 - R * A)) =
      1 - lam₀ := le_antisymm hle_ub hge_lb
  exact hmain_lam₀.trans (congrArg (fun x : ℝ ↦ 1 - x) hlam₀_eq)

end XuZikatanov

end Papers.arxiv_2410_06832
