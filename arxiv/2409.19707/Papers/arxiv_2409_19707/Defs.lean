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

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Analysis.Matrix.SymmetricAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Polar

/-!
# Core Continuum Kinematics, Stress Rates, and Spatial Strain Definitions

Foundational carriers, continuum-mechanical kinematics, fourth-order symmetric operator predicates,
objective and corotational stress rates, isotropic and primary matrix functions, Seth–Hill spatial
strain tensors, and the invertibility, positivity, and structure-preservation predicates for
`arXiv:2409.19707v1`, formalized under standard Lean axioms.

## Source correspondence

- Appendix A (`Notation`): `Mat3`, `Sym3`, `Skew3`, `SymPosDef3`, `SymPosSemidef3`, `symPartSym3`,
  `skewPartSkew3`, `materialTimeDeriv`, `velocityGradient_motion_eq`, `leftCauchyGreen`,
  `rightStretch`, `leftStretch`, `polarRotation`, `henckyStrain`, `velocityGradient`,
  `eulerianStretching`, `vorticity`, `hasDerivAt_leftCauchyGreen`, `IsMinorSymmetric`,
  `IsMajorSymmetric`, `IsPosDefSym4`, `InSym4PosDef`, `sym6CoordEquiv`.
- Section 1.1–1.3 (`pos_cor_1_2509.tex`): `cotterRivlinRate`, `oldroydRate`, `biezenoHenckyRate`,
  `truesdellRate`, `corotationalStep`, `corotationalRate`, `zarembaJaumannRate`,
  `IsIsotropicSymFun`, `primarySymFun`, `IsStronglyMonotoneScale`, `IsSpatialStrainScale`,
  `sethHillScale`, `sethHillStrain`, `IsInvertibleCorotationalOp`, `IsPositiveCorotationalOp`,
  `StructurePreservingConjecture`.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Canonical Matrix Spaces and Symmetric/Skew-Symmetric Bridges -/

/-- Real `3 × 3` second-order tensors. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ
/-- Symmetric real `3 × 3` second-order tensors as the self-adjoint subgroup of `Mat3`. -/
abbrev Sym3 : Type := selfAdjoint Mat3
/-- Skew-symmetric real `3 × 3` second-order tensors as the skew-adjoint subgroup of `Mat3`. -/
abbrev Skew3 : Type := skewAdjoint Mat3

/-- Scoped continuous scalar multiplication on `Sym3`, inherited from `selfAdjoint.submodule`. -/
scoped instance instContinuousSMulSym3 : ContinuousSMul ℝ Sym3 :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat3))

/-- The open cone of symmetric positive-definite `3 × 3` real matrices inside `Sym3`. -/
def SymPosDef3 : Set Sym3 := {B : Sym3 | (B : Mat3).PosDef}
theorem symPosDef3_def : SymPosDef3 = {B : Sym3 | (B : Mat3).PosDef} := by rfl
@[simp, grind =] theorem mem_symPosDef3_iff (B : Sym3) : B ∈ SymPosDef3 ↔ (B : Mat3).PosDef := by
  rfl

/-- The cone of symmetric positive-semidefinite `3 × 3` real matrices inside `Sym3`. -/
def SymPosSemidef3 : Set Sym3 := {B : Sym3 | (B : Mat3).PosSemidef}
theorem symPosSemidef3_def : SymPosSemidef3 = {B : Sym3 | (B : Mat3).PosSemidef} := by rfl
@[simp, grind =] theorem mem_symPosSemidef3_iff (B : Sym3) :
    B ∈ SymPosSemidef3 ↔ (B : Mat3).PosSemidef := by rfl

/-- `SymPosDef3` is an open subset of `Sym3`. -/
theorem isOpen_symPosDef3 : IsOpen SymPosDef3 := Matrix.isOpen_setOfPred_posDef_selfAdjoint
theorem mem_symPosSemidef3_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    B ∈ SymPosSemidef3 := hB.posSemidef

@[simp, grind =] theorem mem_selfAdjoint_mat3_iff {X : Mat3} : X ∈ selfAdjoint Mat3 ↔ X.IsSymm := by
  rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm]

@[simp, grind =] theorem mem_skewAdjoint_mat3_iff {X : Mat3} : X ∈ skewAdjoint Mat3 ↔ Xᵀ = -X := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem mem_orthogonalGroup_fin3_iff {Q : Mat3} :
    Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ↔ Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff (A := Q))

theorem mem_orthogonalGroup_fin3_iff' {Q : Mat3} :
    Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ↔ Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff' (A := Q))

@[simp, grind =] theorem sym3_coe_transpose (A : Sym3) : (A : Mat3)ᵀ = (A : Mat3) :=
  (mem_selfAdjoint_mat3_iff.mp A.2).eq
theorem sym3_coe_isSymm (A : Sym3) : (A : Mat3).IsSymm := mem_selfAdjoint_mat3_iff.mp A.2
theorem sym3_coe_isHermitian (A : Sym3) : (A : Mat3).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
@[simp, grind =] theorem skew3_coe_transpose (Ω : Skew3) : (Ω : Mat3)ᵀ = -(Ω : Mat3) :=
  mem_skewAdjoint_mat3_iff.mp Ω.2

/-- The identity matrix viewed as an element of `Sym3`. -/
def sym3One : Sym3 := ⟨1, IsSelfAdjoint.one Mat3⟩
theorem sym3One_def : sym3One = ⟨1, IsSelfAdjoint.one Mat3⟩ := by rfl
@[simp, grind =] theorem coe_sym3One : (sym3One : Mat3) = 1 := by rfl
theorem sym3One_mem_symPosDef3 : sym3One ∈ SymPosDef3 := Matrix.PosDef.one

/-- Symmetric part `(1 / 2) • (X + Xᵀ)` of a `3 × 3` matrix as an element of `Sym3`. -/
noncomputable def symPartSym3 (X : Mat3) : Sym3 :=
  ⟨Matrix.infinitesimalStrain X, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_infinitesimalStrain X)⟩
theorem symPartSym3_def : symPartSym3 = fun X ↦ ⟨Matrix.infinitesimalStrain X,
    mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_infinitesimalStrain X)⟩ := by rfl
@[simp, grind =] theorem coe_symPartSym3 (X : Mat3) :
    (symPartSym3 X : Mat3) = Matrix.infinitesimalStrain X := by rfl

/-- Skew-symmetric part `(1 / 2) • (X - Xᵀ)` of a `3 × 3` matrix as an element of `Skew3`. -/
noncomputable def skewPartSkew3 (X : Mat3) : Skew3 :=
  ⟨Matrix.infinitesimalRotation X,
    mem_skewAdjoint_mat3_iff.mpr (Matrix.transpose_infinitesimalRotation X)⟩
theorem skewPartSkew3_def : skewPartSkew3 = fun X ↦ ⟨Matrix.infinitesimalRotation X,
    mem_skewAdjoint_mat3_iff.mpr (Matrix.transpose_infinitesimalRotation X)⟩ := by rfl
@[simp, grind =] theorem coe_skewPartSkew3 (X : Mat3) :
    (skewPartSkew3 X : Mat3) = Matrix.infinitesimalRotation X := by rfl

/-- Additive decomposition of any `3 × 3` matrix into its symmetric and skew-symmetric parts. -/
theorem eq_coe_symPartSym3_add_coe_skewPartSkew3 (X : Mat3) :
    X = (symPartSym3 X : Mat3) + (skewPartSkew3 X : Mat3) :=
  (Matrix.infinitesimalStrain_add_infinitesimalRotation X).symm

@[simp, grind =] theorem symPartSym3_coe (S : Sym3) : symPartSym3 (S : Mat3) = S :=
  Subtype.ext (Matrix.infinitesimalStrain_eq_self_of_isSymm (sym3_coe_isSymm S))
@[simp, grind =] theorem skewPartSkew3_coe_sym3 (S : Sym3) : skewPartSkew3 (S : Mat3) = 0 :=
  Subtype.ext (Matrix.infinitesimalRotation_eq_zero_of_isSymm (sym3_coe_isSymm S))
@[simp, grind =] theorem symPartSym3_coe_skew3 (Ω : Skew3) : symPartSym3 (Ω : Mat3) = 0 :=
  Subtype.ext (Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg (skew3_coe_transpose Ω))
@[simp, grind =] theorem skewPartSkew3_coe (Ω : Skew3) : skewPartSkew3 (Ω : Mat3) = Ω :=
  Subtype.ext (Matrix.infinitesimalRotation_eq_self_of_transpose_eq_neg (skew3_coe_transpose Ω))

/-- Continuous `ℝ`-linear projection `X ↦ symPartSym3 X` from `Mat3` onto `Sym3`. -/
noncomputable def symPartCLM : Mat3 →L[ℝ] Sym3 where
  toFun := symPartSym3
  map_add' X Y := Subtype.ext (Matrix.infinitesimalStrain_add X Y)
  map_smul' r X := Subtype.ext <| by
    have hcoe (Y : Sym3) : ((r • Y : Sym3) : Mat3) = r • (Y : Mat3) := rfl
    rw [RingHom.id_apply, hcoe]; ext i j
    simp only [coe_symPartSym3, Matrix.smul_apply, Matrix.infinitesimalStrain_apply, smul_eq_mul]
    ring
  cont := by
    have hfun : symPartSym3 = fun X : Mat3 ↦
        ⟨(1 / 2 : ℝ) • (X + Xᵀ), mem_selfAdjoint_mat3_iff.mpr <| by
          rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
            Matrix.transpose_transpose, add_comm]⟩ :=
      funext fun X ↦ Subtype.ext (Matrix.infinitesimalStrain_def X)
    rw [hfun]; exact Continuous.subtype_mk ((continuous_const (y := (1 / 2 : ℝ))).smul
      ((continuous_id (X := Mat3)).add (continuous_id (X := Mat3)).matrix_transpose)) _

theorem symPartCLM_def : (symPartCLM : Mat3 → Sym3) = symPartSym3 := by rfl
@[simp, grind =] theorem symPartCLM_apply (X : Mat3) : symPartCLM X = symPartSym3 X := by rfl

/-- Frobenius inner product on `Mat3` as `tr(Xᵀ * Y)` and `tr(X * Yᵀ)`. -/
theorem frobenius_inner_mat3_eq_trace_transpose_mul (X Y : Mat3) : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem frobenius_inner_mat3_eq_trace_mul_transpose (X Y : Mat3) : ⟪X, Y⟫_ℝ = (X * Yᵀ).trace := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

@[grind =] theorem frobenius_inner_mat3_one_right (X : Mat3) : ⟪X, (1 : Mat3)⟫_ℝ = X.trace := by
  rw [frobenius_inner_mat3_eq_trace_mul_transpose, Matrix.transpose_one, Matrix.mul_one]

theorem frobenius_inner_sym3_eq_trace_mul_transpose (A B : Sym3) :
    ⟪(A : Mat3), (B : Mat3)⟫_ℝ = ((A : Mat3) * (B : Mat3)ᵀ).trace :=
  frobenius_inner_mat3_eq_trace_mul_transpose (A : Mat3) (B : Mat3)

theorem frobenius_inner_sym3_eq_trace_mul (A B : Sym3) :
    ⟪(A : Mat3), (B : Mat3)⟫_ℝ = ((A : Mat3) * (B : Mat3)).trace := by
  rw [frobenius_inner_sym3_eq_trace_mul_transpose, sym3_coe_transpose]

/-- Symmetry of the commutator `B * Ω - Ω * B` for `B : Sym3` and `Ω : Skew3`. -/
theorem isSymm_mul_skew_sub_skew_mul (B : Sym3) (Ω : Skew3) :
    ((B : Mat3) * (Ω : Mat3) - (Ω : Mat3) * (B : Mat3)).IsSymm := by
  simpa only [Matrix.adCommutator_apply] using
    Matrix.isSymm_adCommutator_of_isSymm_of_skew (sym3_coe_isSymm B) (skew3_coe_transpose Ω)

/-- Commutator `B * Ω - Ω * B` of `B : Sym3` and `Ω : Skew3` packaged in `Sym3`. -/
def mkSym3_commutator_skew (B : Sym3) (Ω : Skew3) : Sym3 :=
  ⟨(B : Mat3) * (Ω : Mat3) - (Ω : Mat3) * (B : Mat3),
    mem_selfAdjoint_mat3_iff.mpr (isSymm_mul_skew_sub_skew_mul B Ω)⟩
theorem mkSym3_commutator_skew_def : mkSym3_commutator_skew = fun B Ω ↦
    ⟨(B : Mat3) * (Ω : Mat3) - (Ω : Mat3) * (B : Mat3),
      mem_selfAdjoint_mat3_iff.mpr (isSymm_mul_skew_sub_skew_mul B Ω)⟩ := by rfl
@[simp, grind =] theorem coe_mkSym3_commutator_skew (B : Sym3) (Ω : Skew3) :
    (mkSym3_commutator_skew B Ω : Mat3) = (B : Mat3) * (Ω : Mat3) - (Ω : Mat3) * (B : Mat3) := by
  rfl

theorem isSymm_conj_mat3 (Q : Mat3) (B : Sym3) : (Q * (B : Mat3) * Qᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    sym3_coe_transpose, Matrix.mul_assoc]

/-- Congruence `Q * B * Qᵀ` of `B : Sym3` by an arbitrary matrix `Q : Mat3`, landing in `Sym3`. -/
def conjSym3 (Q : Mat3) (B : Sym3) : Sym3 :=
  ⟨Q * (B : Mat3) * Qᵀ, mem_selfAdjoint_mat3_iff.mpr (isSymm_conj_mat3 Q B)⟩
theorem conjSym3_def : conjSym3 = fun Q B ↦
    ⟨Q * (B : Mat3) * Qᵀ, mem_selfAdjoint_mat3_iff.mpr (isSymm_conj_mat3 Q B)⟩ := by rfl
@[simp, grind =] theorem coe_conjSym3 (Q : Mat3) (B : Sym3) :
    (conjSym3 Q B : Mat3) = Q * (B : Mat3) * Qᵀ := by rfl

private lemma mulVec_injective_of_transpose_mul_self {M : Mat3} (h : Mᵀ * M = 1) :
    Function.Injective M.mulVec := fun x y hxy ↦ by
  calc x = (Mᵀ * M) *ᵥ x := by rw [h, Matrix.one_mulVec]
    _ = Mᵀ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem conjSym3_mem_symPosDef3_iff (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    conjSym3 (Q : Mat3) B ∈ SymPosDef3 ↔ B ∈ SymPosDef3 := by
  have hQTQ : (Q : Mat3)ᵀ * (Q : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp Q.2
  have hQQT : (Q : Mat3) * (Q : Mat3)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp Q.2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ((Q : Mat3)ᵀ * (conjSym3 (Q : Mat3) B : Mat3) * (Q : Mat3)).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        h.conjTranspose_mul_mul_same (B := (Q : Mat3)) (mulVec_injective_of_transpose_mul_self hQTQ)
    have heq : (Q : Mat3)ᵀ * (conjSym3 (Q : Mat3) B : Mat3) * (Q : Mat3) = (B : Mat3) := by
      calc (Q : Mat3)ᵀ * ((Q : Mat3) * (B : Mat3) * (Q : Mat3)ᵀ) * (Q : Mat3)
          = ((Q : Mat3)ᵀ * (Q : Mat3)) * (B : Mat3) * ((Q : Mat3)ᵀ * (Q : Mat3)) := by
            simp only [Matrix.mul_assoc]
        _ = (B : Mat3) := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h'
  · simpa only [mem_symPosDef3_iff, coe_conjSym3, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] using h.conjTranspose_mul_mul_same (B := (Q : Mat3)ᵀ)
      (mulVec_injective_of_transpose_mul_self (by rwa [Matrix.transpose_transpose]))

/-! ### Kinematics, Stretch Tensors, and Polar Decomposition -/

/-- Entrywise time derivative of the transpose of a differentiable matrix curve. -/
theorem hasDerivAt_mat3_transpose {A : ℝ → Mat3} {A' : Mat3} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) A'ᵀ t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i

/-- Material time derivative of a spatial field `q` along a motion `φ` at `(x, t)`. -/
noncomputable def materialTimeDeriv {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (q : EuclideanSpace ℝ (Fin 3) → ℝ → α)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : α :=
  deriv (fun s ↦ Continuum.timeLagrangianField q φ x s) t
theorem materialTimeDeriv_def {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (q : EuclideanSpace ℝ (Fin 3) → ℝ → α)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) :
    materialTimeDeriv q φ = fun x t ↦ deriv (fun s ↦ Continuum.timeLagrangianField q φ x s) t := by
  rfl
@[simp, grind =] theorem materialTimeDeriv_apply {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (q : EuclideanSpace ℝ (Fin 3) → ℝ → α)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    materialTimeDeriv q φ x t = deriv (fun s ↦ Continuum.timeLagrangianField q φ x s) t := by rfl

/-- Eulerian expansion of the material time derivative into convective and partial time parts. -/
theorem materialTimeDeriv_eq_fderiv_add_deriv {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {q : EuclideanSpace ℝ (Fin 3) → ℝ → α}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x v_xt : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q p.2 p.1) (t, φ x t))
    (hφ : HasDerivAt (φ x) v_xt t) :
    materialTimeDeriv q φ x t =
      fderiv ℝ (fun ξ ↦ q ξ t) (φ x t) v_xt + deriv (fun s ↦ q (φ x t) s) t := by
  have hcomp := TauCeti.hasDerivAt_comp_prodMk (F := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    q p.2 p.1) hq hφ
  have hlag : (fun s ↦ Continuum.timeLagrangianField q φ x s) = fun s ↦ q (φ x s) s :=
    funext fun s ↦ Continuum.timeLagrangianField_apply q φ x s
  rw [materialTimeDeriv_apply, hlag, hcomp.deriv, (hasDerivAt_parameterCurve hq).deriv.symm,
    (fderiv_timeSlice hq).symm, add_comm]

/-- Spatial velocity gradient `L(t) = Ḟ(t) * F(t)⁻¹` of a deformation gradient curve. -/
noncomputable def velocityGradient (F : ℝ → Mat3) (t : ℝ) : Mat3 := deriv F t * (F t)⁻¹
theorem velocityGradient_def (F : ℝ → Mat3) : velocityGradient F = fun t ↦ deriv F t * (F t)⁻¹ := by
  rfl
@[simp, grind =] theorem velocityGradient_apply (F : ℝ → Mat3) (t : ℝ) :
    velocityGradient F t = deriv F t * (F t)⁻¹ := by rfl

/-- Compatibility of `Ḟ(t) * F(t)⁻¹` with the spatial Jacobian of the Eulerian velocity field `v`
along a `C²` motion `φ`. -/
theorem velocityGradient_motion_eq
    {φ v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, t))
    (hv : DifferentiableAt ℝ (fun ξ ↦ v ξ t) (φ x t)) (hvel : ∀ y, deriv (φ y) t = v (φ y t) t)
    (hdet : (Matrix.deformationMatrix (fun y ↦ φ y t) x).det ≠ 0) :
    velocityGradient (fun s ↦ Matrix.deformationMatrix (fun y ↦ φ y s) x) t =
      Matrix.deformationMatrix (fun ξ ↦ v ξ t) (φ x t) := by
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦ φ p.2 p.1
  have hG : ContDiffAt ℝ 2 G (t, x) := hφ.comp (t, x) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have hG1 : ContDiffAt ℝ 1 G (t, x) := hG.of_le one_le_two
  have hev_vel : ∀ᶠ z in nhds x, HasDerivAt (fun s ↦ G (s, z)) (v (φ z t) t) t :=
    ((continuousAt_const.prodMk continuousAt_id).eventually (hG1.eventually (by simp))).mono
      fun z hz ↦ by
        have hd : DifferentiableAt ℝ (G ∘ fun s : ℝ ↦ (s, z)) t :=
          (hz.differentiableAt one_ne_zero).comp t
            (differentiableAt_id.prodMk (differentiableAt_const z))
        simpa only [Function.comp_def, G, hvel z] using hd.hasDerivAt
  have hfderiv : HasDerivAt (fun s ↦ fderiv ℝ (fun z ↦ φ z s) x)
      (fderiv ℝ (fun z ↦ v (φ z t) t) x) t :=
    ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (by simpa using hG) hev_vel
  let toMat : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have hφx : DifferentiableAt ℝ (G ∘ fun y ↦ (t, y)) x := (hG1.differentiableAt one_ne_zero).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  have hd_eq : deriv (fun s ↦ Matrix.deformationMatrix (fun y ↦ φ y s) x) t =
      Matrix.deformationMatrix (fun ξ ↦ v ξ t) (φ x t) *
        Matrix.deformationMatrix (fun y ↦ φ y t) x :=
    (((toMat.hasFDerivAt.comp_hasDerivAt t hfderiv).congr_deriv
      ((Matrix.deformationMatrix_def ((fun ξ ↦ v ξ t) ∘ fun y ↦ φ y t) x).symm.trans
        (Matrix.deformationMatrix_comp (χ₁ := fun ξ ↦ v ξ t) (χ₂ := fun y ↦ φ y t) hv hφx))
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ Matrix.deformationMatrix_def (fun y ↦ φ y s) x)).deriv
  rw [velocityGradient_apply, hd_eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- Left Cauchy–Green (Finger) deformation tensor `B = F * Fᵀ`. -/
def leftCauchyGreen (F : Mat3) : Mat3 := F * Fᵀ
theorem leftCauchyGreen_def : leftCauchyGreen = fun F ↦ F * Fᵀ := by rfl
@[simp, grind =] theorem leftCauchyGreen_apply (F : Mat3) : leftCauchyGreen F = F * Fᵀ := by rfl
@[grind =] theorem leftCauchyGreen_one : leftCauchyGreen 1 = 1 := by simp [leftCauchyGreen_apply]

theorem isSymm_leftCauchyGreen (F : Mat3) : (leftCauchyGreen F).IsSymm := by
  rw [Matrix.IsSymm, leftCauchyGreen_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
theorem isHermitian_leftCauchyGreen (F : Mat3) : (leftCauchyGreen F).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_leftCauchyGreen F)
theorem posSemidef_leftCauchyGreen (F : Mat3) : (leftCauchyGreen F).PosSemidef := by
  simpa only [leftCauchyGreen_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose F

theorem posDef_leftCauchyGreen_iff (F : Mat3) : (leftCauchyGreen F).PosDef ↔ F.det ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦
    Matrix.posDef_mul_transpose_of_isUnit_det (isUnit_iff_ne_zero.mpr h)⟩
  have hpos := h.det_pos
  rw [leftCauchyGreen_apply, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- Left Cauchy–Green tensor packaged in `Sym3`. -/
def leftCauchyGreenSym3 (F : Mat3) : Sym3 :=
  ⟨leftCauchyGreen F, mem_selfAdjoint_mat3_iff.mpr (isSymm_leftCauchyGreen F)⟩
theorem leftCauchyGreenSym3_def : leftCauchyGreenSym3 = fun F ↦
    ⟨leftCauchyGreen F, mem_selfAdjoint_mat3_iff.mpr (isSymm_leftCauchyGreen F)⟩ := by rfl
@[simp, grind =] theorem coe_leftCauchyGreenSym3 (F : Mat3) :
    (leftCauchyGreenSym3 F : Mat3) = leftCauchyGreen F := by rfl
theorem leftCauchyGreenSym3_mem_symPosDef3_iff (F : Mat3) :
    leftCauchyGreenSym3 F ∈ SymPosDef3 ↔ F.det ≠ 0 := posDef_leftCauchyGreen_iff F
theorem leftCauchyGreen_eq_one_of_mem_orthogonalGroup {Q : Mat3}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : leftCauchyGreen Q = 1 :=
  mem_orthogonalGroup_fin3_iff.mp hQ

/-- Right stretch tensor `U = √(Fᵀ * F)`. -/
noncomputable def rightStretch (F : Mat3) : Mat3 := CFC.sqrt (Matrix.rightCauchyGreen F)
theorem rightStretch_def : rightStretch = fun F ↦ CFC.sqrt (Matrix.rightCauchyGreen F) := by rfl
@[simp, grind =] theorem rightStretch_apply (F : Mat3) :
    rightStretch F = CFC.sqrt (Matrix.rightCauchyGreen F) := by rfl

/-- Left stretch tensor `V = √(F * Fᵀ)`. -/
noncomputable def leftStretch (F : Mat3) : Mat3 := CFC.sqrt (leftCauchyGreen F)
theorem leftStretch_def : leftStretch = fun F ↦ CFC.sqrt (leftCauchyGreen F) := by rfl
@[simp, grind =] theorem leftStretch_apply (F : Mat3) :
    leftStretch F = CFC.sqrt (leftCauchyGreen F) := by rfl

private lemma posSemidef_cfc_sqrt (S : Mat3) : (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
private lemma isSymm_cfc_sqrt (S : Mat3) : (CFC.sqrt S).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_cfc_sqrt S).isHermitian
private lemma posDef_cfc_sqrt_of_posDef {S : Mat3} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  rw [← hC]; simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.GeneralLinearGroup.posDef_sqrt_mul_star C

theorem posSemidef_rightStretch (F : Mat3) : (rightStretch F).PosSemidef :=
  posSemidef_cfc_sqrt (Matrix.rightCauchyGreen F)
theorem posSemidef_leftStretch (F : Mat3) : (leftStretch F).PosSemidef :=
  posSemidef_cfc_sqrt (leftCauchyGreen F)
theorem isSymm_rightStretch (F : Mat3) : (rightStretch F).IsSymm :=
  isSymm_cfc_sqrt (Matrix.rightCauchyGreen F)
theorem isSymm_leftStretch (F : Mat3) : (leftStretch F).IsSymm :=
  isSymm_cfc_sqrt (leftCauchyGreen F)
@[grind =] theorem rightStretch_transpose (F : Mat3) : (rightStretch F)ᵀ = rightStretch F :=
  (isSymm_rightStretch F).eq
@[grind =] theorem leftStretch_transpose (F : Mat3) : (leftStretch F)ᵀ = leftStretch F :=
  (isSymm_leftStretch F).eq

theorem rightStretch_mul_self (F : Mat3) :
    rightStretch F * rightStretch F = Matrix.rightCauchyGreen F :=
  CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_rightCauchyGreen F).nonneg
theorem leftStretch_mul_self (F : Mat3) : leftStretch F * leftStretch F = leftCauchyGreen F :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_leftCauchyGreen F).nonneg
@[grind =] theorem rightStretch_sq (F : Mat3) : rightStretch F ^ 2 = Matrix.rightCauchyGreen F := by
  rw [sq, rightStretch_mul_self]
@[grind =] theorem leftStretch_sq (F : Mat3) : leftStretch F ^ 2 = leftCauchyGreen F := by
  rw [sq, leftStretch_mul_self]

theorem posDef_rightStretch_of_det_ne_zero {F : Mat3} (hF : F.det ≠ 0) :
    (rightStretch F).PosDef :=
  posDef_cfc_sqrt_of_posDef (Matrix.posDef_rightCauchyGreen_iff_det_ne_zero.mpr hF)
theorem posDef_leftStretch_of_det_ne_zero {F : Mat3} (hF : F.det ≠ 0) : (leftStretch F).PosDef :=
  posDef_cfc_sqrt_of_posDef ((posDef_leftCauchyGreen_iff F).mpr hF)

/-- Polar rotation factor `R = V⁻¹ * F` associated with `F : Mat3`. -/
noncomputable def polarRotation (F : Mat3) : Mat3 := (leftStretch F)⁻¹ * F
theorem polarRotation_def : polarRotation = fun F ↦ (leftStretch F)⁻¹ * F := by rfl
@[simp, grind =] theorem polarRotation_apply (F : Mat3) : polarRotation F = (leftStretch F)⁻¹ * F :=
  by rfl

/-- Left polar decomposition `F = V * R` for invertible `F`. -/
theorem eq_leftStretch_mul_polarRotation {F : Mat3} (hF : F.det ≠ 0) :
    F = leftStretch F * polarRotation F := by
  have hV := isUnit_iff_ne_zero.mpr (posDef_leftStretch_of_det_ne_zero hF).det_pos.ne'
  rw [polarRotation_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.one_mul]

/-- When `F.det ≠ 0`, `polarRotation F` is an orthogonal matrix. -/
theorem polarRotation_mem_orthogonalGroup {F : Mat3} (hF : F.det ≠ 0) :
    polarRotation F ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hVdet := isUnit_iff_ne_zero.mpr (posDef_leftStretch_of_det_ne_zero hF).det_pos.ne'
  rw [mem_orthogonalGroup_fin3_iff, polarRotation_apply, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, leftStretch_transpose]
  calc ((leftStretch F)⁻¹ * F) * (Fᵀ * (leftStretch F)⁻¹)
      = (leftStretch F)⁻¹ * (F * Fᵀ) * (leftStretch F)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((leftStretch F)⁻¹ * leftStretch F) * (leftStretch F * (leftStretch F)⁻¹) := by
          rw [← leftCauchyGreen_apply, ← leftStretch_mul_self]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hVdet, Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]

/-- Right stretch equals `Rᵀ * V * R` for invertible `F`. -/
theorem rightStretch_eq_conj_leftStretch {F : Mat3} (hF : F.det ≠ 0) :
    rightStretch F = (polarRotation F)ᵀ * leftStretch F * polarRotation F := by
  have hR := polarRotation_mem_orthogonalGroup hF
  have hRTR : (polarRotation F)ᵀ * polarRotation F = 1 := mem_orthogonalGroup_fin3_iff'.mp hR
  have hRRT : polarRotation F * (polarRotation F)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp hR
  set W : Mat3 := (polarRotation F)ᵀ * leftStretch F * polarRotation F
  have hWpos : W.PosDef := by
    simpa only [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_leftStretch_of_det_ne_zero hF).conjTranspose_mul_mul_same
        (mulVec_injective_of_transpose_mul_self hRTR)
  have hWsq : W * W = Matrix.rightCauchyGreen F := by
    calc W * W = (polarRotation F)ᵀ * leftStretch F * (polarRotation F * (polarRotation F)ᵀ) *
            leftStretch F * polarRotation F := by simp only [W, Matrix.mul_assoc]
      _ = (leftStretch F * polarRotation F)ᵀ * (leftStretch F * polarRotation F) := by
            rw [hRRT, Matrix.mul_one, Matrix.transpose_mul, leftStretch_transpose]
            simp only [Matrix.mul_assoc]
      _ = Matrix.rightCauchyGreen F := by
            rw [← eq_leftStretch_mul_polarRotation hF, Matrix.rightCauchyGreen_def]
  exact (CFC.sqrt_eq_iff _ W (Matrix.posSemidef_rightCauchyGreen F).nonneg
    hWpos.posSemidef.nonneg).mpr hWsq

/-- Right polar decomposition `F = R * U` for invertible `F`. -/
theorem eq_polarRotation_mul_rightStretch {F : Mat3} (hF : F.det ≠ 0) :
    F = polarRotation F * rightStretch F := by
  have hRRT := mem_orthogonalGroup_fin3_iff.mp (polarRotation_mem_orthogonalGroup hF)
  rw [rightStretch_eq_conj_leftStretch hF]
  calc F = (polarRotation F * (polarRotation F)ᵀ) * leftStretch F * polarRotation F := by
          rw [hRRT, Matrix.one_mul, ← eq_leftStretch_mul_polarRotation hF]
    _ = polarRotation F * ((polarRotation F)ᵀ * leftStretch F * polarRotation F) := by
          simp only [Matrix.mul_assoc]

/-- When `0 < F.det`, `polarRotation F` lies in `SO(3)`. -/
theorem polarRotation_mem_specialOrthogonalGroup {F : Mat3} (hF : 0 < F.det) :
    polarRotation F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨polarRotation_mem_orthogonalGroup hF.ne', ?_⟩
  have hdet_sq := mem_orthogonalGroup_fin3_iff.mp (polarRotation_mem_orthogonalGroup hF.ne')
  have hdet_pm : (polarRotation F).det = 1 ∨ (polarRotation F).det = -1 := mul_self_eq_one_iff.mp <|
    by simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
         congrArg Matrix.det hdet_sq
  have hVpos : 0 < (leftStretch F).det := (posDef_leftStretch_of_det_ne_zero hF.ne').det_pos
  have hFdet : F.det = (leftStretch F).det * (polarRotation F).det := by
    conv_lhs => rw [eq_leftStretch_mul_polarRotation hF.ne']
    exact Matrix.det_mul _ _
  exact hdet_pm.resolve_right fun hm1 ↦ by rw [hm1, mul_neg_one] at hFdet; linarith

/-- Spatial logarithmic (Hencky) strain `(1 / 2) • log B`. -/
noncomputable def henckyStrain (B : Mat3) : Mat3 := (1 / 2 : ℝ) • cfc Real.log B
theorem henckyStrain_def : henckyStrain = fun B ↦ (1 / 2 : ℝ) • cfc Real.log B := by rfl
@[simp, grind =] theorem henckyStrain_apply (B : Mat3) :
    henckyStrain B = (1 / 2 : ℝ) • cfc Real.log B := by rfl

/-- For positive-definite `B`, `log (√B) = (1 / 2) • log B`. -/
theorem cfc_log_sqrt_eq_henckyStrain {B : Mat3} (hB : B.PosDef) :
    cfc Real.log (CFC.sqrt B) = henckyStrain B := by
  have hH : ((1 / 2 : ℝ) • cfc Real.log B).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_cfc_log_of_posDef hB)).smul
      (IsSelfAdjoint.all (1 / 2 : ℝ))
  rw [CFC.sqrt_eq_rpow, hB.rpow_eq_exp_smul_cfc_log (1 / 2 : ℝ), hH.cfc_log_exp, henckyStrain_apply]

/-- Eulerian stretching (spatial rate of deformation) `D = sym L` in `Sym3`. -/
noncomputable def eulerianStretching (F : ℝ → Mat3) (t : ℝ) : Sym3 :=
  symPartSym3 (velocityGradient F t)
theorem eulerianStretching_def (F : ℝ → Mat3) :
    eulerianStretching F = fun t ↦ symPartSym3 (velocityGradient F t) := by rfl
@[simp, grind =] theorem eulerianStretching_apply (F : ℝ → Mat3) (t : ℝ) :
    eulerianStretching F t = symPartSym3 (velocityGradient F t) := by rfl

/-- Spatial vorticity (spin) tensor `W = skew L` in `Skew3`. -/
noncomputable def vorticity (F : ℝ → Mat3) (t : ℝ) : Skew3 := skewPartSkew3 (velocityGradient F t)
theorem vorticity_def (F : ℝ → Mat3) :
    vorticity F = fun t ↦ skewPartSkew3 (velocityGradient F t) := by rfl
@[simp, grind =] theorem vorticity_apply (F : ℝ → Mat3) (t : ℝ) :
    vorticity F t = skewPartSkew3 (velocityGradient F t) := by rfl

/-- Time derivative of `leftCauchyGreen (F s)`: `Ḃ = L * B + B * Lᵀ` and its `D`/`W` split. -/
theorem hasDerivAt_leftCauchyGreen {F : ℝ → Mat3} {F' : Mat3} {t : ℝ}
    (hF : HasDerivAt F F' t) (hdet : (F t).det ≠ 0) :
    let L := F' * (F t)⁻¹
    let D := Matrix.infinitesimalStrain L
    let W := Matrix.infinitesimalRotation L
    let B := leftCauchyGreen (F t)
    HasDerivAt (fun s ↦ leftCauchyGreen (F s)) (L * B + B * Lᵀ) t ∧
      L * B + B * Lᵀ = D * B + B * D + W * B - B * W := by
  intro L D W B
  have hLF : L * F t = F' := by
    dsimp only [L]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have hLB : L * B + B * Lᵀ = F' * (F t)ᵀ + F t * F'ᵀ := by
    dsimp only [B]
    rw [leftCauchyGreen_apply, ← Matrix.mul_assoc L, hLF, Matrix.mul_assoc (F t),
      ← Matrix.transpose_mul, hLF]
  refine ⟨hLB ▸ hF.mul (hasDerivAt_mat3_transpose hF), ?_⟩
  have hLDW : L = D + W := (Matrix.infinitesimalStrain_add_infinitesimalRotation L).symm
  have hLT : Lᵀ = D - W := by
    rw [hLDW, Matrix.transpose_add, (Matrix.isSymm_infinitesimalStrain L).eq,
      Matrix.transpose_infinitesimalRotation, sub_eq_add_neg]
  rw [hLT]; conv_lhs => rw [hLDW]
  rw [Matrix.add_mul, Matrix.mul_sub]; abel

/-! ### Fourth-Order Symmetric Operators and `Sym(3) ≃ ℝ⁶` Coordinates -/

/-- Minor symmetry of a fourth-order linear map `C : Mat3 →ₗ[ℝ] Mat3`: `C X = sym (C (sym X))`. -/
def IsMinorSymmetric (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ X : Mat3, C X = Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X))
theorem isMinorSymmetric_def (C : Mat3 →ₗ[ℝ] Mat3) : IsMinorSymmetric C =
    ∀ X : Mat3, C X = Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X)) := by rfl
@[simp, grind =] theorem isMinorSymmetric_iff (C : Mat3 →ₗ[ℝ] Mat3) : IsMinorSymmetric C ↔
    ∀ X : Mat3, C X = Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X)) := by rfl

/-- Minor symmetry is equivalent to preserving symmetric matrices and annihilating skew matrices. -/
theorem isMinorSymmetric_iff_mapsTo_and_skew_eq_zero (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMinorSymmetric C ↔
      (∀ S : Mat3, S.IsSymm → (C S).IsSymm) ∧ (∀ Ω : Mat3, Ωᵀ = -Ω → C Ω = 0) := by
  refine ⟨fun h ↦ ⟨fun S hS ↦ ?_, fun Ω hΩ ↦ ?_⟩, fun ⟨hsym, hskew⟩ X ↦ ?_⟩
  · rw [h S, Matrix.infinitesimalStrain_eq_self_of_isSymm hS]
    exact Matrix.isSymm_infinitesimalStrain (C S)
  · rw [h Ω, Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΩ, map_zero,
      Matrix.infinitesimalStrain_zero]
  · conv_lhs => rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation X]
    rw [map_add, hskew _ (Matrix.transpose_infinitesimalRotation X), add_zero]
    exact (Matrix.infinitesimalStrain_eq_self_of_isSymm
      (hsym _ (Matrix.isSymm_infinitesimalStrain X))).symm

/-- Major symmetry (Frobenius self-adjointness) of `𝔸 : Sym3 →ₗ[ℝ] Sym3`. -/
def IsMajorSymmetric (𝔸 : Sym3 →ₗ[ℝ] Sym3) : Prop :=
  ∀ S₁ S₂ : Sym3, ⟪(𝔸 S₁ : Mat3), (S₂ : Mat3)⟫_ℝ = ⟪(𝔸 S₂ : Mat3), (S₁ : Mat3)⟫_ℝ
theorem isMajorSymmetric_def (𝔸 : Sym3 →ₗ[ℝ] Sym3) : IsMajorSymmetric 𝔸 =
    ∀ S₁ S₂ : Sym3, ⟪(𝔸 S₁ : Mat3), (S₂ : Mat3)⟫_ℝ = ⟪(𝔸 S₂ : Mat3), (S₁ : Mat3)⟫_ℝ := by rfl
@[simp, grind =] theorem isMajorSymmetric_iff (𝔸 : Sym3 →ₗ[ℝ] Sym3) : IsMajorSymmetric 𝔸 ↔
    ∀ S₁ S₂ : Sym3, ⟪(𝔸 S₁ : Mat3), (S₂ : Mat3)⟫_ℝ = ⟪(𝔸 S₂ : Mat3), (S₁ : Mat3)⟫_ℝ := by rfl

/-- Strict positive-definiteness `<𝔸 D, D> > 0` for all `D ∈ Sym(3) \ {0}`. -/
def IsPosDefSym4 (𝔸 : Sym3 →ₗ[ℝ] Sym3) : Prop :=
  ∀ D : Sym3, D ≠ 0 → 0 < ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ
theorem isPosDefSym4_def (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    IsPosDefSym4 𝔸 = ∀ D : Sym3, D ≠ 0 → 0 < ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ := by rfl
@[simp, grind =] theorem isPosDefSym4_iff (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    IsPosDefSym4 𝔸 ↔ ∀ D : Sym3, D ≠ 0 → 0 < ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ := by rfl

/-- Positive-semidefiniteness `<𝔸 D, D> ≥ 0` for all `D ∈ Sym(3)`. -/
def IsPosSemidefSym4 (𝔸 : Sym3 →ₗ[ℝ] Sym3) : Prop := ∀ D : Sym3, 0 ≤ ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ
theorem isPosSemidefSym4_def (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    IsPosSemidefSym4 𝔸 = ∀ D : Sym3, 0 ≤ ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ := by rfl
@[simp, grind =] theorem isPosSemidefSym4_iff (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    IsPosSemidefSym4 𝔸 ↔ ∀ D : Sym3, 0 ≤ ⟪(𝔸 D : Mat3), (D : Mat3)⟫_ℝ := by rfl

/-- Membership in `Sym_4^{++}(6)`: major symmetric and positive definite on `Sym3`. -/
def InSym4PosDef (𝔸 : Sym3 →ₗ[ℝ] Sym3) : Prop := IsMajorSymmetric 𝔸 ∧ IsPosDefSym4 𝔸
theorem inSym4PosDef_def (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosDef 𝔸 = (IsMajorSymmetric 𝔸 ∧ IsPosDefSym4 𝔸) := by rfl
@[simp, grind =] theorem inSym4PosDef_iff (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosDef 𝔸 ↔ IsMajorSymmetric 𝔸 ∧ IsPosDefSym4 𝔸 := by rfl

/-- Membership in `Sym_4^+(6)`: major symmetric and positive semidefinite on `Sym3`. -/
def InSym4PosSemidef (𝔸 : Sym3 →ₗ[ℝ] Sym3) : Prop := IsMajorSymmetric 𝔸 ∧ IsPosSemidefSym4 𝔸
theorem inSym4PosSemidef_def (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosSemidef 𝔸 = (IsMajorSymmetric 𝔸 ∧ IsPosSemidefSym4 𝔸) := by rfl
@[simp, grind =] theorem inSym4PosSemidef_iff (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosSemidef 𝔸 ↔ IsMajorSymmetric 𝔸 ∧ IsPosSemidefSym4 𝔸 := by rfl

theorem IsPosDefSym4.isPosSemidefSym4 {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : IsPosDefSym4 𝔸) :
    IsPosSemidefSym4 𝔸 := fun D ↦ by
  rcases eq_or_ne D 0 with rfl | hD; · simp
  exact (h𝔸 D hD).le

theorem IsPosDefSym4.eq_zero_iff {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : IsPosDefSym4 𝔸) (D : Sym3) :
    𝔸 D = 0 ↔ D = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hD ↦ ?_, fun hD ↦ by rw [hD, map_zero]⟩
  have hpos := h𝔸 D hD
  rw [h0, AddSubgroup.coe_zero, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

theorem IsPosDefSym4.injective {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : IsPosDefSym4 𝔸) :
    Function.Injective 𝔸 := fun D₁ D₂ h ↦
  sub_eq_zero.mp <| (h𝔸.eq_zero_iff (D₁ - D₂)).mp (by rw [map_sub, h, sub_self])

/-- Six-component coordinate tuple `(H₀₀, H₁₁, H₂₂, H₀₁, H₀₂, H₁₂)` of `H : Sym3`. -/
def sym6Coord (H : Sym3) : Fin 6 → ℝ :=
  ![(H : Mat3) 0 0, (H : Mat3) 1 1, (H : Mat3) 2 2, (H : Mat3) 0 1, (H : Mat3) 0 2, (H : Mat3) 1 2]
theorem sym6Coord_def : sym6Coord = fun H : Sym3 ↦
    ![(H : Mat3) 0 0, (H : Mat3) 1 1, (H : Mat3) 2 2,
      (H : Mat3) 0 1, (H : Mat3) 0 2, (H : Mat3) 1 2] := by rfl
@[simp, grind =] theorem sym6Coord_apply_zero (H : Sym3) : sym6Coord H 0 = (H : Mat3) 0 0 := by rfl
@[simp, grind =] theorem sym6Coord_apply_one (H : Sym3) : sym6Coord H 1 = (H : Mat3) 1 1 := by rfl
@[simp, grind =] theorem sym6Coord_apply_two (H : Sym3) : sym6Coord H 2 = (H : Mat3) 2 2 := by rfl
@[simp, grind =] theorem sym6Coord_apply_three (H : Sym3) : sym6Coord H 3 = (H : Mat3) 0 1 := by rfl
@[simp, grind =] theorem sym6Coord_apply_four (H : Sym3) : sym6Coord H 4 = (H : Mat3) 0 2 := by rfl
@[simp, grind =] theorem sym6Coord_apply_five (H : Sym3) : sym6Coord H 5 = (H : Mat3) 1 2 := by rfl

/-- Reconstruction of a symmetric `3 × 3` matrix in `Sym3` from its six coordinates. -/
def sym6CoordInv (v : Fin 6 → ℝ) : Sym3 :=
  ⟨!![v 0, v 3, v 4; v 3, v 1, v 5; v 4, v 5, v 2], mem_selfAdjoint_mat3_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
theorem sym6CoordInv_def : sym6CoordInv = fun v : Fin 6 → ℝ ↦
    ⟨!![v 0, v 3, v 4; v 3, v 1, v 5; v 4, v 5, v 2], mem_selfAdjoint_mat3_iff.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> rfl⟩ := by rfl
@[simp, grind =] theorem coe_sym6CoordInv (v : Fin 6 → ℝ) :
    (sym6CoordInv v : Mat3) = !![v 0, v 3, v 4; v 3, v 1, v 5; v 4, v 5, v 2] := by rfl

/-- Linear isomorphism `Sym3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)` induced by `sym6Coord`. -/
noncomputable def sym6CoordEquiv : Sym3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun H := WithLp.toLp 2 (sym6Coord H)
  invFun w := sym6CoordInv (WithLp.ofLp w)
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  left_inv H := Subtype.ext <| by
    have hsym := sym3_coe_isSymm H
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (hsym.apply _ _).symm
  right_inv _ := by ext k; fin_cases k <;> rfl

theorem sym6CoordEquiv_def (H : Sym3) : sym6CoordEquiv H = WithLp.toLp 2 (sym6Coord H) := by rfl
@[simp, grind =] theorem ofLp_sym6CoordEquiv (H : Sym3) :
    WithLp.ofLp (sym6CoordEquiv H) = sym6Coord H := by rfl
@[simp, grind =] theorem sym6CoordEquiv_symm_apply (w : EuclideanSpace ℝ (Fin 6)) :
    sym6CoordEquiv.symm w = sym6CoordInv (WithLp.ofLp w) := by rfl

/-- `Sym3` has real dimension `6`. -/
theorem finrank_sym3 : Module.finrank ℝ Sym3 = 6 := by
  rw [sym6CoordEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]

/-- Any positive-definite fourth-order operator `𝔸 : Sym3 →ₗ[ℝ] Sym3` is bijective. -/
theorem IsPosDefSym4.bijective {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : IsPosDefSym4 𝔸) :
    Function.Bijective 𝔸 := by
  have : Module.Finite ℝ Sym3 :=
    Module.Finite.of_injective sym6CoordEquiv.toLinearMap sym6CoordEquiv.injective
  exact ⟨h𝔸.injective, LinearMap.injective_iff_surjective.mp h𝔸.injective⟩

/-- Linear equivalence `Sym3 ≃ₗ[ℝ] Sym3` induced by `IsPosDefSym4 𝔸`. -/
noncomputable def IsPosDefSym4.linearEquiv {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : IsPosDefSym4 𝔸) :
    Sym3 ≃ₗ[ℝ] Sym3 := LinearEquiv.ofBijective 𝔸 h𝔸.bijective

/-! ### Objective and Corotational Stress Rates -/

/-- Non-corotational Cotter–Rivlin stress rate `σ' + Lᵀ * σ + σ * L`. -/
noncomputable def cotterRivlinRate (L σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  deriv σ t + (L t)ᵀ * σ t + σ t * L t
theorem cotterRivlinRate_def (L σ : ℝ → Mat3) :
    cotterRivlinRate L σ = fun t ↦ deriv σ t + (L t)ᵀ * σ t + σ t * L t := by rfl
@[simp, grind =] theorem cotterRivlinRate_apply (L σ : ℝ → Mat3) (t : ℝ) :
    cotterRivlinRate L σ t = deriv σ t + (L t)ᵀ * σ t + σ t * L t := by rfl

/-- Non-corotational convective contravariant Oldroyd stress rate `σ' - (L * σ + σ * Lᵀ)`. -/
noncomputable def oldroydRate (L σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  deriv σ t - (L t * σ t + σ t * (L t)ᵀ)
theorem oldroydRate_def (L σ : ℝ → Mat3) :
    oldroydRate L σ = fun t ↦ deriv σ t - (L t * σ t + σ t * (L t)ᵀ) := by rfl
@[simp, grind =] theorem oldroydRate_apply (L σ : ℝ → Mat3) (t : ℝ) :
    oldroydRate L σ t = deriv σ t - (L t * σ t + σ t * (L t)ᵀ) := by rfl

/-- Non-corotational Biezeno–Hencky (Hill) stress rate `σ' + σ * W - W * σ + tr(D) • σ`. -/
noncomputable def biezenoHenckyRate (L σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  deriv σ t + σ t * Matrix.infinitesimalRotation (L t) -
    Matrix.infinitesimalRotation (L t) * σ t + (Matrix.infinitesimalStrain (L t)).trace • σ t
theorem biezenoHenckyRate_def (L σ : ℝ → Mat3) : biezenoHenckyRate L σ = fun t ↦
    deriv σ t + σ t * Matrix.infinitesimalRotation (L t) -
      Matrix.infinitesimalRotation (L t) * σ t +
      (Matrix.infinitesimalStrain (L t)).trace • σ t := by rfl
@[simp, grind =] theorem biezenoHenckyRate_apply (L σ : ℝ → Mat3) (t : ℝ) :
    biezenoHenckyRate L σ t = deriv σ t + σ t * Matrix.infinitesimalRotation (L t) -
      Matrix.infinitesimalRotation (L t) * σ t +
      (Matrix.infinitesimalStrain (L t)).trace • σ t := by rfl

/-- Non-corotational Truesdell stress rate `σ' - (L * σ + σ * Lᵀ) + tr(D) • σ`. -/
noncomputable def truesdellRate (L σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  deriv σ t - (L t * σ t + σ t * (L t)ᵀ) + (Matrix.infinitesimalStrain (L t)).trace • σ t
theorem truesdellRate_def (L σ : ℝ → Mat3) : truesdellRate L σ = fun t ↦
    deriv σ t - (L t * σ t + σ t * (L t)ᵀ) +
      (Matrix.infinitesimalStrain (L t)).trace • σ t := by rfl
@[simp, grind =] theorem truesdellRate_apply (L σ : ℝ → Mat3) (t : ℝ) : truesdellRate L σ t =
    deriv σ t - (L t * σ t + σ t * (L t)ᵀ) +
      (Matrix.infinitesimalStrain (L t)).trace • σ t := by rfl

/-- Algebraic point-value corotational operator `σ' + σ * Ω - Ω * σ`. -/
def corotationalStep (Ω σ σ' : Mat3) : Mat3 := σ' + σ * Ω - Ω * σ
theorem corotationalStep_def : corotationalStep = fun Ω σ σ' ↦ σ' + σ * Ω - Ω * σ := by rfl
@[simp, grind =] theorem corotationalStep_apply (Ω σ σ' : Mat3) :
    corotationalStep Ω σ σ' = σ' + σ * Ω - Ω * σ := by rfl
theorem corotationalStep_eq_sub_add (Ω σ σ' : Mat3) :
    corotationalStep Ω σ σ' = σ' - Ω * σ + σ * Ω := by rw [corotationalStep_apply]; abel

/-- General corotational time derivative `deriv σ t + σ t * Ω t - Ω t * σ t` with spin `Ω`. -/
noncomputable def corotationalRate (Ω σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  deriv σ t + σ t * Ω t - Ω t * σ t
theorem corotationalRate_def (Ω σ : ℝ → Mat3) :
    corotationalRate Ω σ = fun t ↦ deriv σ t + σ t * Ω t - Ω t * σ t := by rfl
@[simp, grind =] theorem corotationalRate_apply (Ω σ : ℝ → Mat3) (t : ℝ) :
    corotationalRate Ω σ t = deriv σ t + σ t * Ω t - Ω t * σ t := by rfl
theorem corotationalRate_eq_corotationalStep (Ω σ : ℝ → Mat3) (t : ℝ) :
    corotationalRate Ω σ t = corotationalStep (Ω t) (σ t) (deriv σ t) := by rfl

/-- Back-rotated frame representation of a corotational rate and skew-symmetry of `Ω = Q' * Qᵀ`
for a curve `Q` locally in `O(3)`. -/
theorem backRotated_corotationalStep_of_eventually_orthogonal {Q σ : ℝ → Mat3} {Q' σ' : Mat3}
    {t : ℝ} (hQ : HasDerivAt Q Q' t) (hσ : HasDerivAt σ σ' t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    let Ω := Q' * (Q t)ᵀ
    Q t * deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t * (Q t)ᵀ = corotationalStep Ω (σ t) σ' ∧
      Ωᵀ = -Ω := by
  intro Ω
  have hQQT : Q t * (Q t)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp hQ_orth.self_of_nhds
  have hzero : Q' * (Q t)ᵀ + Q t * Q'ᵀ = 0 :=
    (hQ.mul (hasDerivAt_mat3_transpose hQ)).unique
      ((hasDerivAt_const t (1 : Mat3)).congr_of_eventuallyEq
        (hQ_orth.mono fun _ hs ↦ mem_orthogonalGroup_fin3_iff.mp hs))
  have hΩT : Q t * Q'ᵀ = Ωᵀ := by
    dsimp only [Ω]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩ_skew : Ωᵀ = -Ω := by rw [← hΩT, eq_neg_iff_add_eq_zero, add_comm]; exact hzero
  have hrot : deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t =
      (Q'ᵀ * σ t + (Q t)ᵀ * σ') * Q t + (Q t)ᵀ * σ t * Q' :=
    (((hasDerivAt_mat3_transpose hQ).mul hσ).mul hQ).deriv
  refine ⟨?_, hΩ_skew⟩
  rw [hrot, corotationalStep_apply]
  calc Q t * ((Q'ᵀ * σ t + (Q t)ᵀ * σ') * Q t + (Q t)ᵀ * σ t * Q') * (Q t)ᵀ
      = (Q t * Q'ᵀ) * σ t * (Q t * (Q t)ᵀ) + (Q t * (Q t)ᵀ) * σ' * (Q t * (Q t)ᵀ) +
          (Q t * (Q t)ᵀ) * σ t * (Q' * (Q t)ᵀ) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = Ωᵀ * σ t + σ' + σ t * Ω := by simp only [hΩT, hQQT, Matrix.mul_one, Matrix.one_mul]; rfl
    _ = σ' + σ t * Ω - Ω * σ t := by rw [hΩ_skew, Matrix.neg_mul]; abel

/-- Global-in-time orthogonal-frame version of `backRotated_corotationalStep`. -/
theorem backRotated_corotationalStep {Q σ : ℝ → Mat3} {Q' σ' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : HasDerivAt σ σ' t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    let Ω := Q' * (Q t)ᵀ
    Q t * deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t * (Q t)ᵀ = corotationalStep Ω (σ t) σ' ∧
      Ωᵀ = -Ω :=
  backRotated_corotationalStep_of_eventually_orthogonal hQ hσ (Filter.Eventually.of_forall hQ_orth)

/-- Zaremba–Jaumann corotational stress rate with vorticity spin `W = skew L`. -/
noncomputable def zarembaJaumannRate (L σ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  corotationalRate (fun s ↦ Matrix.infinitesimalRotation (L s)) σ t
theorem zarembaJaumannRate_def (L σ : ℝ → Mat3) : zarembaJaumannRate L σ =
    fun t ↦ corotationalRate (fun s ↦ Matrix.infinitesimalRotation (L s)) σ t := by rfl
@[simp, grind =] theorem zarembaJaumannRate_apply (L σ : ℝ → Mat3) (t : ℝ) :
    zarembaJaumannRate L σ t = deriv σ t + σ t * Matrix.infinitesimalRotation (L t) -
      Matrix.infinitesimalRotation (L t) * σ t := by rfl

/-- Along differentiable invertible `F`, the Zaremba–Jaumann rate of `B = F Fᵀ` is `D B + B D`. -/
theorem zarembaJaumannRate_leftCauchyGreen {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    zarembaJaumannRate (velocityGradient F) (fun s ↦ leftCauchyGreen (F s)) t =
      (eulerianStretching F t : Mat3) * leftCauchyGreen (F t) +
        leftCauchyGreen (F t) * (eulerianStretching F t : Mat3) := by
  obtain ⟨hBderiv, hBdecomp⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hd : deriv (fun s ↦ leftCauchyGreen (F s)) t =
      deriv F t * (F t)⁻¹ * leftCauchyGreen (F t) +
        leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹)ᵀ := hBderiv.deriv
  have hBdecomp' : deriv F t * (F t)⁻¹ * leftCauchyGreen (F t) +
      leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹)ᵀ =
      Matrix.infinitesimalStrain (deriv F t * (F t)⁻¹) * leftCauchyGreen (F t) +
        leftCauchyGreen (F t) * Matrix.infinitesimalStrain (deriv F t * (F t)⁻¹) +
        Matrix.infinitesimalRotation (deriv F t * (F t)⁻¹) * leftCauchyGreen (F t) -
        leftCauchyGreen (F t) * Matrix.infinitesimalRotation (deriv F t * (F t)⁻¹) := hBdecomp
  rw [zarembaJaumannRate_apply, hd, eulerianStretching_apply, coe_symPartSym3,
    velocityGradient_apply, hBdecomp']; abel

/-! ### Isotropic and Primary Matrix Functions and Spatial Strain Tensors -/

/-- Orthogonal equivariance `σ (Q * B * Qᵀ) = Q * σ(B) * Qᵀ` for `σ : Sym3 → Sym3`. -/
def IsIsotropicSymFun (σ : Sym3 → Sym3) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3),
    (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ
theorem isIsotropicSymFun_def (σ : Sym3 → Sym3) : IsIsotropicSymFun σ =
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3),
      (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ := by rfl
@[simp, grind =] theorem isIsotropicSymFun_iff (σ : Sym3 → Sym3) : IsIsotropicSymFun σ ↔
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3),
      (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ := by rfl

/-- Orthogonal equivariance restricted to positive-definite symmetric tensors `SymPosDef3`. -/
def IsIsotropicOnPosDef (σ : Sym3 → Sym3) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3,
    (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ
theorem isIsotropicOnPosDef_def (σ : Sym3 → Sym3) : IsIsotropicOnPosDef σ =
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3,
      (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ := by rfl
@[simp, grind =] theorem isIsotropicOnPosDef_iff (σ : Sym3 → Sym3) : IsIsotropicOnPosDef σ ↔
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ), ∀ B ∈ SymPosDef3,
      (σ (conjSym3 (Q : Mat3) B) : Mat3) = (Q : Mat3) * (σ B : Mat3) * (Q : Mat3)ᵀ := by rfl

theorem IsIsotropicSymFun.isIsotropicOnPosDef {σ : Sym3 → Sym3} (hσ : IsIsotropicSymFun σ) :
    IsIsotropicOnPosDef σ := fun Q B _ ↦ hσ Q B

/-- Orthogonal invariance `I (Q * B * Qᵀ) = I B` of a scalar function `I : Sym3 → ℝ`. -/
def IsIsotropicScalar (I : Sym3 → ℝ) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3), I (conjSym3 (Q : Mat3) B) = I B
theorem isIsotropicScalar_def (I : Sym3 → ℝ) : IsIsotropicScalar I =
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3), I (conjSym3 (Q : Mat3) B) = I B := by rfl
@[simp, grind =] theorem isIsotropicScalar_iff (I : Sym3 → ℝ) : IsIsotropicScalar I ↔
    ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3), I (conjSym3 (Q : Mat3) B) = I B := by rfl

/-- Primary matrix function `B ↦ e(B)` on `Sym3` induced by scalar scale `e : ℝ → ℝ`. -/
noncomputable def primarySymFun (e : ℝ → ℝ) (B : Sym3) : Sym3 :=
  ⟨Matrix.spectralFun e B,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_spectralFun e B)⟩
theorem primarySymFun_def (e : ℝ → ℝ) : primarySymFun e = fun B ↦ ⟨Matrix.spectralFun e B,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_spectralFun e B)⟩ := by rfl
theorem coe_primarySymFun_eq_spectralFun (e : ℝ → ℝ) (B : Sym3) :
    (primarySymFun e B : Mat3) = Matrix.spectralFun e B := by rfl
@[simp, grind =] theorem coe_primarySymFun (e : ℝ → ℝ) (B : Sym3) :
    (primarySymFun e B : Mat3) = cfc e (B : Mat3) := by
  rw [coe_primarySymFun_eq_spectralFun, Matrix.spectralFun_def]

/-- Every primary matrix function `primarySymFun e` is isotropic. -/
theorem isIsotropicSymFun_primarySymFun (e : ℝ → ℝ) : IsIsotropicSymFun (primarySymFun e) := by
  intro Q B
  have hQTQ : (Q : Mat3)ᵀ * (Q : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp Q.2
  have hQQT : (Q : Mat3) * (Q : Mat3)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp Q.2
  have hint : (conjSym3 (Q : Mat3) B : Mat3) * (Q : Mat3) = (Q : Mat3) * (B : Mat3) := by
    rw [coe_conjSym3, Matrix.mul_assoc _ _ (Q : Mat3), hQTQ, Matrix.mul_one]
  have hcfc := (sym3_coe_isHermitian _).cfc_mul_eq_mul_cfc (sym3_coe_isHermitian B) hint e
  calc (primarySymFun e (conjSym3 (Q : Mat3) B) : Mat3)
      = (cfc e (conjSym3 (Q : Mat3) B : Mat3) * (Q : Mat3)) * (Q : Mat3)ᵀ := by
          rw [coe_primarySymFun, Matrix.mul_assoc, hQQT, Matrix.mul_one]
    _ = (Q : Mat3) * (primarySymFun e B : Mat3) * (Q : Mat3)ᵀ := by rw [hcfc, coe_primarySymFun]

/-- Functional calculus `cfc e` on a real diagonal matrix evaluates entrywise on the diagonal. -/
theorem cfc_diagonal_real (e : ℝ → ℝ) (μ : Fin 3 → ℝ) :
    cfc e (Matrix.diagonal μ) = Matrix.diagonal (e ∘ μ) := by
  classical
  have hdiagH : (Matrix.diagonal μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  set s : Finset ℝ := (Matrix.diagonal μ).finite_real_spectrum.toFinset ∪ Finset.image μ Finset.univ
  set q : Polynomial ℝ := Lagrange.interpolate s id e
  have hq : ∀ t ∈ s, q.eval t = e t := fun t ht ↦
    Lagrange.eval_interpolate_at_node e (Set.injOn_id _) ht
  have hcfc : cfc e (Matrix.diagonal μ) = Polynomial.aeval (Matrix.diagonal μ) q := by
    rw [← cfc_polynomial q (Matrix.diagonal μ) hdiagH.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t
      (Finset.mem_union_left _ ((Matrix.diagonal μ).finite_real_spectrum.mem_toFinset.mpr ht))).symm
  have haeval (p : Polynomial ℝ) :
      Polynomial.aeval (Matrix.diagonal μ) p = Matrix.diagonal (fun i ↦ p.eval (μ i)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, hp₁, hp₂]; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Matrix.diagonal_pow, Algebra.algebraMap_eq_smul_one]
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Polynomial.eval_monomial]
  rw [hcfc, haeval q]; ext i j
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq, Function.comp_apply] using
      hq (μ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem μ (Finset.mem_univ i)))
  · simp [Matrix.diagonal, hij]

/-- Evaluation of `primarySymFun e` on `Qᵀ * diagonal μ * Q` and `Q * diagonal μ * Qᵀ`. -/
theorem coe_primarySymFun_conj_transpose_diagonal (e : ℝ → ℝ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (μ : Fin 3 → ℝ) :
    (primarySymFun e (conjSym3 (Q : Mat3)ᵀ ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr
      (Matrix.isSymm_diagonal μ)⟩) : Mat3) =
      (Q : Mat3)ᵀ * Matrix.diagonal (e ∘ μ) * (Q : Mat3) := by
  let QT : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨(Q : Mat3)ᵀ, by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_transpose]
    exact mem_orthogonalGroup_fin3_iff'.mp Q.2⟩
  simpa only [QT, Matrix.transpose_transpose, coe_primarySymFun, cfc_diagonal_real] using
    isIsotropicSymFun_primarySymFun e QT
      ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal μ)⟩

theorem coe_primarySymFun_conj_diagonal (e : ℝ → ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (μ : Fin 3 → ℝ) :
    (primarySymFun e (conjSym3 (Q : Mat3) ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr
      (Matrix.isSymm_diagonal μ)⟩) : Mat3) =
      (Q : Mat3) * Matrix.diagonal (e ∘ μ) * (Q : Mat3)ᵀ := by
  simpa only [coe_primarySymFun, cfc_diagonal_real] using isIsotropicSymFun_primarySymFun e Q
    ⟨Matrix.diagonal μ, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal μ)⟩

/-- Every matrix in `SymPosDef3` has real spectrum strictly contained in `(0, ∞)`. -/
theorem spectrum_subset_Ioi_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    spectrum ℝ (B : Mat3) ⊆ Set.Ioi 0 := by
  intro x hx; rw [hB.isHermitian.spectrum_eq_image_range] at hx
  rcases hx with ⟨_, ⟨i, rfl⟩, rfl⟩; exact hB.eigenvalues_pos i

/-- The Daleckii–Krein derivative of `spectralFun e` takes symmetric values on `Sym3`. -/
theorem isSymm_daleckiiKreinCLM (e : ℝ → ℝ) (B H : Sym3) :
    (Matrix.daleckiiKreinCLM e B H).IsSymm := by
  rw [Matrix.daleckiiKreinCLM_apply]; dsimp only
  set hB : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  set U : Mat3 := (hB.eigenvectorUnitary : Mat3)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.transpose_hadamard]
  have hΓ : ((Matrix.dividedDiffMatrix e (B : Mat3) hB).map (algebraMap ℝ ℝ))ᵀ =
      (Matrix.dividedDiffMatrix e (B : Mat3) hB).map (algebraMap ℝ ℝ) := by
    simp [Matrix.dividedDiffMatrix_transpose]
  have hUH : (Uᵀ * (H : Mat3) * U)ᵀ = Uᵀ * (H : Mat3) * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      sym3_coe_transpose, Matrix.mul_assoc]
  rw [hΓ, hUH]; simp only [Matrix.mul_assoc]

/-- Continuous `ℝ`-linear Daleckii–Krein derivative of `primarySymFun e` on `Sym3`. -/
noncomputable def primarySymFunCLM (e : ℝ → ℝ) (B : Sym3) : Sym3 →L[ℝ] Sym3 :=
  symPartCLM.comp (Matrix.daleckiiKreinCLM e B)
theorem primarySymFunCLM_def (e : ℝ → ℝ) (B : Sym3) :
    primarySymFunCLM e B = symPartCLM.comp (Matrix.daleckiiKreinCLM e B) := by rfl
@[simp, grind =] theorem coe_primarySymFunCLM_apply (e : ℝ → ℝ) (B H : Sym3) :
    (primarySymFunCLM e B H : Mat3) = Matrix.daleckiiKreinCLM e B H := by
  rw [primarySymFunCLM_def, ContinuousLinearMap.comp_apply, symPartCLM_apply, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_daleckiiKreinCLM e B H)

/-- Local `C¹` Fréchet differentiability of `primarySymFun e` on `Sym3`. -/
theorem hasFDerivAt_primarySymFun_of_contDiffOn {e : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (he : ContDiffOn ℝ 1 e s)
    {B : Sym3} (hspec : spectrum ℝ (B : Mat3) ⊆ s) :
    HasFDerivAt (primarySymFun e) (primarySymFunCLM e B) B := by
  have hcomp : primarySymFun e = symPartCLM ∘ Matrix.spectralFun e := funext fun X ↦ Subtype.ext <|
    by rw [Function.comp_apply, symPartCLM_apply, coe_symPartSym3, coe_primarySymFun_eq_spectralFun]
       exact (Matrix.infinitesimalStrain_eq_self_of_isSymm
         (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_spectralFun e X))).symm
  rw [hcomp, primarySymFunCLM_def]
  exact symPartCLM.hasFDerivAt.comp B
    (Matrix.hasFDerivAt_spectralFun_of_contDiffOn hs_open hs_conv he hspec)

/-- Fréchet derivative of `primarySymFun e` at `B ∈ SymPosDef3` for `C¹` scale `e` on `(0, ∞)`. -/
theorem coe_fderiv_primarySymFun_of_mem_symPosDef3 {e : ℝ → ℝ}
    (he : ContDiffOn ℝ 1 e (Set.Ioi 0)) {B : Sym3} (hB : B ∈ SymPosDef3) (H : Sym3) :
    (fderiv ℝ (primarySymFun e) B H : Mat3) = Matrix.daleckiiKreinCLM e B H := by
  rw [(hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) he
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).fderiv, coe_primarySymFunCLM_apply]

/-- Strongly monotone `C¹` scale function on `(0, ∞)` with strictly positive derivative. -/
def IsStronglyMonotoneScale (e : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 e (Set.Ioi 0) ∧ ∀ x > 0, 0 < deriv e x
theorem isStronglyMonotoneScale_def (e : ℝ → ℝ) :
    IsStronglyMonotoneScale e = (ContDiffOn ℝ 1 e (Set.Ioi 0) ∧ ∀ x > 0, 0 < deriv e x) := by rfl
@[simp, grind =] theorem isStronglyMonotoneScale_iff (e : ℝ → ℝ) :
    IsStronglyMonotoneScale e ↔ ContDiffOn ℝ 1 e (Set.Ioi 0) ∧ ∀ x > 0, 0 < deriv e x := by rfl

theorem IsStronglyMonotoneScale.strictMonoOn {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e) :
    StrictMonoOn e (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) he.1.continuousOn fun x hx ↦
    he.2 x (by simpa only [interior_Ioi, Set.mem_Ioi] using hx)

/-- Normalized spatial strain scale function: strongly monotone on `(0, ∞)` with `e 1 = 0`. -/
def IsSpatialStrainScale (e : ℝ → ℝ) : Prop := IsStronglyMonotoneScale e ∧ e 1 = 0
theorem isSpatialStrainScale_def (e : ℝ → ℝ) :
    IsSpatialStrainScale e = (IsStronglyMonotoneScale e ∧ e 1 = 0) := by rfl
@[simp, grind =] theorem isSpatialStrainScale_iff (e : ℝ → ℝ) :
    IsSpatialStrainScale e ↔ IsStronglyMonotoneScale e ∧ e 1 = 0 := by rfl

theorem IsSpatialStrainScale.eq_zero_iff_of_pos {e : ℝ → ℝ} (he : IsSpatialStrainScale e)
    {x : ℝ} (hx : 0 < x) : e x = 0 ↔ x = 1 :=
  ⟨fun h0 ↦ he.1.strictMonoOn.injOn hx zero_lt_one (h0.trans he.2.symm), fun h1 ↦ h1 ▸ he.2⟩

/-- Normalization of a spatial strain tensor on `SymPosDef3`: `primarySymFun e B = 0 ↔ B = 1`. -/
theorem IsSpatialStrainScale.primarySymFun_eq_zero_iff_eq_sym3One {e : ℝ → ℝ}
    (he : IsSpatialStrainScale e) {B : Sym3} (hB : B ∈ SymPosDef3) :
    primarySymFun e B = 0 ↔ B = sym3One := by
  obtain ⟨Q, d, hdpos, hBdiag⟩ := hB.exists_orthogonal_mul_diagonal_mul_transpose
  have hQTQ : (Q : Mat3)ᵀ * (Q : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp Q.2
  have hBeq : B = conjSym3 (Q : Mat3)
      ⟨Matrix.diagonal d, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal d)⟩ :=
    Subtype.ext hBdiag
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hmat : (Q : Mat3) * Matrix.diagonal (e ∘ d) * (Q : Mat3)ᵀ = 0 := by
      rw [← coe_primarySymFun_conj_diagonal e Q d, ← hBeq, h0, AddSubgroup.coe_zero]
    have hdiag0 : Matrix.diagonal (e ∘ d) = 0 := by
      calc Matrix.diagonal (e ∘ d)
          = (Q : Mat3)ᵀ * ((Q : Mat3) * Matrix.diagonal (e ∘ d) * (Q : Mat3)ᵀ) * (Q : Mat3) := by
              simp only [← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
              rw [Matrix.mul_assoc, hQTQ, Matrix.mul_one]
        _ = 0 := by rw [hmat, Matrix.mul_zero, Matrix.zero_mul]
    have hd1 : d = 1 := funext fun i ↦ (he.eq_zero_iff_of_pos (hdpos i)).mp <| by
      simpa only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.zero_apply] using
        congrFun (congrFun hdiag0 i) i
    apply Subtype.ext; rw [hBdiag, hd1, Matrix.diagonal_one', Matrix.mul_one, coe_sym3One]
    exact mem_orthogonalGroup_fin3_iff.mp Q.2
  · subst h1; apply Subtype.ext
    have h1eq : sym3One = ⟨Matrix.diagonal (1 : Fin 3 → ℝ),
        mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal 1)⟩ :=
      Subtype.ext Matrix.diagonal_one'.symm
    have he1 : e ∘ (1 : Fin 3 → ℝ) = fun _ ↦ 0 := funext fun _ ↦ he.2
    rw [h1eq, coe_primarySymFun, cfc_diagonal_real, he1, Matrix.diagonal_zero, AddSubgroup.coe_zero]

/-- Seth–Hill scalar strain scale `e_m(χ)`: `(1 / 2) * log χ` at `m = 0` and
`(1 / (2 * m)) * (χ ^ m - 1)` for `m ≠ 0`. -/
noncomputable def sethHillScale (m χ : ℝ) : ℝ :=
  if m = 0 then (1 / 2 : ℝ) * Real.log χ else (1 / (2 * m)) * (χ ^ m - 1)
theorem sethHillScale_def (m : ℝ) : sethHillScale m = fun χ ↦
    if m = 0 then (1 / 2 : ℝ) * Real.log χ else (1 / (2 * m)) * (χ ^ m - 1) := by rfl
@[simp, grind =] theorem sethHillScale_apply (m χ : ℝ) : sethHillScale m χ =
    if m = 0 then (1 / 2 : ℝ) * Real.log χ else (1 / (2 * m)) * (χ ^ m - 1) := by rfl
@[grind =] theorem sethHillScale_zero (χ : ℝ) : sethHillScale 0 χ = (1 / 2 : ℝ) * Real.log χ := by
  simp [sethHillScale_apply]
theorem sethHillScale_of_ne_zero {m : ℝ} (hm : m ≠ 0) (χ : ℝ) :
    sethHillScale m χ = (1 / (2 * m)) * (χ ^ m - 1) := by simp [sethHillScale_apply, hm]
@[grind =] theorem sethHillScale_one (m : ℝ) : sethHillScale m 1 = 0 := by
  by_cases hm : m = 0 <;> simp [sethHillScale_apply, hm]

/-- Every member of the Seth–Hill scale family is a valid normalized spatial strain scale. -/
theorem isSpatialStrainScale_sethHillScale (m : ℝ) : IsSpatialStrainScale (sethHillScale m) := by
  refine ⟨⟨?_, fun x hx ↦ ?_⟩, sethHillScale_one m⟩
  · by_cases hm : m = 0
    · subst hm; rw [show sethHillScale 0 = fun χ ↦ (1 / 2 : ℝ) * Real.log χ from
        funext sethHillScale_zero]
      exact contDiffOn_const.mul
        ((Real.contDiffOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').of_le le_top)
    · rw [show sethHillScale m = fun χ ↦ (1 / (2 * m)) * (χ ^ m - 1) from
        funext (sethHillScale_of_ne_zero hm)]
      have hrpow : ContDiffOn ℝ 1 (fun χ : ℝ ↦ χ ^ m) (Set.Ioi 0) := fun _ hx ↦
        (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
      exact contDiffOn_const.mul (hrpow.sub contDiffOn_const)
  · by_cases hm : m = 0
    · subst hm
      have hd : HasDerivAt (sethHillScale 0) ((1 / 2 : ℝ) * x⁻¹) x := by
        rw [show sethHillScale 0 = fun χ ↦ (1 / 2 : ℝ) * Real.log χ from funext sethHillScale_zero]
        exact (Real.hasDerivAt_log hx.ne').const_mul _
      rw [hd.deriv]; positivity
    · have hd : HasDerivAt (sethHillScale m) ((1 / (2 * m)) * (m * x ^ (m - 1))) x := by
        rw [show sethHillScale m = fun χ ↦ (1 / (2 * m)) * (χ ^ m - 1) from
          funext (sethHillScale_of_ne_zero hm)]
        exact ((Real.hasDerivAt_rpow_const (p := m) (Or.inl hx.ne')).sub_const 1).const_mul _
      have hpos : 0 < x ^ (m - 1) := Real.rpow_pos_of_pos hx (m - 1)
      rw [hd.deriv, show (1 / (2 * m)) * (m * x ^ (m - 1)) = (1 / 2 : ℝ) * x ^ (m - 1) by
        field_simp [hm]]
      positivity

/-- Seth–Hill spatial strain tensor family `E_m(B) = primarySymFun (sethHillScale m) B`. -/
noncomputable def sethHillStrain (m : ℝ) : Sym3 → Sym3 := primarySymFun (sethHillScale m)
theorem sethHillStrain_def (m : ℝ) : sethHillStrain m = primarySymFun (sethHillScale m) := by rfl
@[simp, grind =] theorem sethHillStrain_apply (m : ℝ) (B : Sym3) :
    sethHillStrain m B = primarySymFun (sethHillScale m) B := by rfl

/-- At `m = 0`, the Seth–Hill strain equals the Hencky logarithmic strain `(1 / 2) • log B`. -/
theorem coe_sethHillStrain_zero (B : Sym3) :
    (sethHillStrain 0 B : Mat3) = henckyStrain (B : Mat3) := by
  rw [sethHillStrain_apply, coe_primarySymFun, henckyStrain_apply,
    show sethHillScale 0 = fun χ ↦ (1 / 2 : ℝ) • Real.log χ from
      funext fun χ ↦ by simp [sethHillScale_apply, smul_eq_mul],
    cfc_smul (1 / 2 : ℝ) Real.log (B : Mat3) ((B : Mat3).finite_real_spectrum.continuousOn _)]

/-! ### Invertible and Positive Corotational Operators and Structure Preservation -/

/-- Logarithmic-stretch representation `ê(y) = e(exp y)` of a 1D scale function `e`. -/
noncomputable def logScaleRep (e : ℝ → ℝ) (y : ℝ) : ℝ := e (Real.exp y)
theorem logScaleRep_def (e : ℝ → ℝ) : logScaleRep e = fun y ↦ e (Real.exp y) := by rfl
@[simp, grind =] theorem logScaleRep_apply (e : ℝ → ℝ) (y : ℝ) :
    logScaleRep e y = e (Real.exp y) := by rfl
@[grind =] theorem logScaleRep_log_of_pos (e : ℝ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    logScaleRep e (Real.log ℓ) = e ℓ := by rw [logScaleRep_apply, Real.exp_log hℓ]

/-- Invertibility of a corotational rate operator `𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3` on `SymPosDef3`. -/
def IsInvertibleCorotationalOp (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) : Prop :=
  ∀ B ∈ SymPosDef3, ∀ D : Sym3, 𝔸 B D = 0 ↔ D = 0
theorem isInvertibleCorotationalOp_def (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    IsInvertibleCorotationalOp 𝔸 = ∀ B ∈ SymPosDef3, ∀ D : Sym3, 𝔸 B D = 0 ↔ D = 0 := by rfl
@[simp, grind =] theorem isInvertibleCorotationalOp_iff (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    IsInvertibleCorotationalOp 𝔸 ↔ ∀ B ∈ SymPosDef3, ∀ D : Sym3, 𝔸 B D = 0 ↔ D = 0 := by rfl

/-- Positivity of a corotational rate operator `𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3` on `SymPosDef3`. -/
def IsPositiveCorotationalOp (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) : Prop :=
  ∀ B ∈ SymPosDef3, IsPosDefSym4 (𝔸 B)
theorem isPositiveCorotationalOp_def (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    IsPositiveCorotationalOp 𝔸 = ∀ B ∈ SymPosDef3, IsPosDefSym4 (𝔸 B) := by rfl
@[simp, grind =] theorem isPositiveCorotationalOp_iff (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    IsPositiveCorotationalOp 𝔸 ↔ ∀ B ∈ SymPosDef3, IsPosDefSym4 (𝔸 B) := by rfl

/-- Every positive corotational rate operator is an invertible corotational rate operator. -/
theorem IsPositiveCorotationalOp.isInvertibleCorotationalOp {𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3}
    (h𝔸 : IsPositiveCorotationalOp 𝔸) : IsInvertibleCorotationalOp 𝔸 :=
  fun B hB D ↦ (h𝔸 B hB).eq_zero_iff D

/-- Structure-preserving positivity conjecture for a corotational rate operator `𝔸`:
positivity `<𝔸 B D, D> > 0` on `SymPosDef3` is equivalent to 1D stretch/log-stretch rate
positivity together with 3D spatial-strain rate positivity `<D_B E(B)[𝔸 B D], D> > 0` across all
normalized strongly monotone spatial strain scales `e`. -/
def StructurePreservingConjecture (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) : Prop :=
  IsPositiveCorotationalOp 𝔸 ↔
    ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
        0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
      (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
        0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)

theorem structurePreservingConjecture_def (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    StructurePreservingConjecture 𝔸 = (IsPositiveCorotationalOp 𝔸 ↔
      ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
        (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
        (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
          0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
        (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
          0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)) := by rfl

@[simp, grind =] theorem structurePreservingConjecture_iff (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    StructurePreservingConjecture 𝔸 ↔ (IsPositiveCorotationalOp 𝔸 ↔
      ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
        (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
        (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
          0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
        (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
          0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)) := by rfl

end Papers.arxiv_2409_19707
