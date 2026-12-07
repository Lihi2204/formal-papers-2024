module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v2),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Definitions, Jacobi/LDU Decomposition, and Trivial Vector Identity

Foundational definitions and deterministic matrix results for the formalization of
A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random
isotropic fields* (`arXiv:2409.04131v2`, *Phys. Rev. Fluids* 10, L022602).

## Main declarations

* `Papers.«arxiv-2409-04131».gramMatrix`, `leadingMinorSq`, `leadingMinorSqrt`,
  `leadingMinorSqrtFin`, `jacobiCoeff`: the symmetric Gram matrix `Γ = Aᵀ * A`, its leading
  principal minors `s_k^2`, their square roots `s_k`, and the Jacobi coefficients
  `D_i = s_i / s_{i-1}`.
* `Papers.«arxiv-2409-04131».exists_unique_jacobi_decomposition`, `jacobiCoeff_sq_eq_ratio`:
  existence and uniqueness of the LDU/Jacobi decomposition `Γ = Zᵀ * D^2 * Z` for
  positive-definite `Γ` and the leading-minor ratio identity.
* `Papers.«arxiv-2409-04131».jacobiMonomial`, `jacobiCorrelatorENN`, `jacobiCorrelator`:
  the generalized Jacobi-coefficient product and its `ℝ≥0∞` and `ℝ` expectations.
* `Papers.«arxiv-2409-04131».planeRotation`, `adjPlaneRotation`, `IsPlaneRotationInvariant`,
  `IsSOInvariant`, `IsIsotropicMatrixLaw`: planar rotation matrices and rotational invariance
  predicates for random second-rank tensors.
* `Papers.«arxiv-2409-04131».axisPermInvariant_unit_sq_expectation`,
  `exists_axisPermInvariant_not_orthogonalInvariant`: the unit-vector second-moment identity on
  `ℝ^d` under coordinate-axis permutation invariance and its separation from `O(3)` isotropy.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v2`):
  - Eq. (`\label{0}`, L118-L125) -> `axisPermInvariant_unit_sq_expectation`,
    `exists_axisPermInvariant_not_orthogonalInvariant`
  - Eq. (`\label{E:Gamma}`, L142-L146) -> `exists_unique_jacobi_decomposition`
  - L150-L153 -> `jacobiCoeff_ne_eigenvalue_and_basis_dependent_finTwo`
  - Eq. (`\label{E:Jacobi}`, L156-L159) -> `jacobiCoeff_sq_eq_ratio`
  - Eq. (`\label{E:p-iso}`, L170-L172) -> `IsPlaneRotationInvariant`
  - Eq. (`\label{E:correlator}`, L175-L177) -> `jacobiCorrelatorENN`, `jacobiCorrelator`
  - Eq. (6) (L184-L186) -> `IsIsotropicMatrixLaw`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Gram matrix, leading principal minors, and Jacobi coefficients -/

section GramAndJacobi

variable {d : ℕ}

/-- The symmetric Gram matrix `Γ = Aᵀ * A` associated with `A : Matrix (Fin d) (Fin d) ℝ`. -/
def gramMatrix (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Aᵀ * A

theorem gramMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) : gramMatrix A = Aᵀ * A := by
  rw [gramMatrix]

@[simp]
theorem gramMatrix_transpose (A : Matrix (Fin d) (Fin d) ℝ) : (gramMatrix A)ᵀ = gramMatrix A := by
  simp [gramMatrix_def, Matrix.transpose_mul]

theorem gramMatrix_posSemidef (A : Matrix (Fin d) (Fin d) ℝ) : (gramMatrix A).PosSemidef := by
  simpa [gramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- When `det A ≠ 0`, `gramMatrix A = Aᵀ * A` is symmetric positive definite. -/
theorem gramMatrix_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    (gramMatrix A).PosDef := by
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  simpa [gramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hinj

@[simp]
theorem gramMatrix_det (A : Matrix (Fin d) (Fin d) ℝ) : (gramMatrix A).det = A.det ^ 2 := by
  rw [gramMatrix_def, Matrix.det_mul, Matrix.det_transpose, sq]

@[simp]
theorem gramMatrix_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    gramMatrix (c • A) = (c ^ 2) • gramMatrix A := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]

/-- Conjugating `A` by an orthogonal matrix conjugates `gramMatrix A` by the same matrix. -/
theorem gramMatrix_conj_orthogonal {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    gramMatrix (Oᵀ * A * O) = Oᵀ * gramMatrix A * O := by
  rw [Matrix.mem_orthogonalGroup_iff] at hO
  calc
    gramMatrix (Oᵀ * A * O) = Oᵀ * Aᵀ * (O * Oᵀ) * A * O := by
      simp only [gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Oᵀ * (Aᵀ * A) * O := by
      rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Oᵀ * gramMatrix A * O := by rw [gramMatrix_def]

/-- Left multiplication by an orthogonal matrix preserves `gramMatrix A`. -/
theorem gramMatrix_orthogonal_mul {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    gramMatrix (O * A) = gramMatrix A := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hO
  calc
    gramMatrix (O * A) = Aᵀ * (Oᵀ * O) * A := by
      simp only [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gramMatrix A := by rw [hO, Matrix.mul_one, gramMatrix_def]

/-- The `k`-th leading principal minor `s_k^2` of `Γ`. -/
def leadingMinorSq (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) : ℝ :=
  Γ.leadingPrincipalMinor hk

theorem leadingMinorSq_def (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    leadingMinorSq Γ k hk = Γ.leadingPrincipalMinor hk := by
  rw [leadingMinorSq]

@[simp]
theorem leadingMinorSq_zero (Γ : Matrix (Fin d) (Fin d) ℝ) (hk : 0 ≤ d := Nat.zero_le d) :
    leadingMinorSq Γ 0 hk = 1 := by
  rw [leadingMinorSq_def, Matrix.leadingPrincipalMinor_zero]

@[simp]
theorem leadingMinorSq_self (Γ : Matrix (Fin d) (Fin d) ℝ) (hk : d ≤ d := le_rfl) :
    leadingMinorSq Γ d hk = Γ.det := by
  rw [leadingMinorSq_def, Matrix.leadingPrincipalMinor_self]

theorem leadingMinorSq_pos {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (k : ℕ)
    (hk : k ≤ d) : 0 < leadingMinorSq Γ k hk :=
  hΓ.leadingPrincipalMinor_pos hk

/-- The square root `s_k = √(leadingPrincipalMinor Γ k)` of the `k`-th leading minor. -/
noncomputable def leadingMinorSqrt (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) : ℝ :=
  Real.sqrt (Γ.leadingPrincipalMinor hk)

theorem leadingMinorSqrt_def (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    leadingMinorSqrt Γ k hk = Real.sqrt (Γ.leadingPrincipalMinor hk) := by
  rw [leadingMinorSqrt]

@[simp]
theorem leadingMinorSqrt_zero (Γ : Matrix (Fin d) (Fin d) ℝ) (hk : 0 ≤ d := Nat.zero_le d) :
    leadingMinorSqrt Γ 0 hk = 1 := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_zero, Real.sqrt_one]

@[simp]
theorem leadingMinorSqrt_nonneg (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    0 ≤ leadingMinorSqrt Γ k hk :=
  Real.sqrt_nonneg _

theorem leadingMinorSqrt_sq {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (k : ℕ)
    (hk : k ≤ d) : leadingMinorSqrt Γ k hk ^ 2 = Γ.leadingPrincipalMinor hk := by
  rw [leadingMinorSqrt_def]
  exact Real.sq_sqrt (hΓ.leadingPrincipalMinor_pos hk).le

theorem leadingMinorSqrt_pos {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (k : ℕ)
    (hk : k ≤ d) : 0 < leadingMinorSqrt Γ k hk := by
  rw [leadingMinorSqrt_def]
  exact Real.sqrt_pos.mpr (hΓ.leadingPrincipalMinor_pos hk)

theorem leadingMinorSqrt_self_gramMatrix (A : Matrix (Fin d) (Fin d) ℝ)
    (hk : d ≤ d := le_rfl) : leadingMinorSqrt (gramMatrix A) d hk = |A.det| := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_self, gramMatrix_det,
    Real.sqrt_sq_eq_abs]

theorem leadingMinorSqrt_smul_sq (c : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    leadingMinorSqrt ((c ^ 2) • Γ) k hk = |c| ^ k * leadingMinorSqrt Γ k hk := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_smul, Real.sqrt_mul (by positivity),
    ← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq_eq_abs, ← leadingMinorSqrt_def, abs_pow]

/-- Indexed leading-minor square root `s_{i+1}` for `i : Fin d`. -/
noncomputable def leadingMinorSqrtFin (Γ : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  leadingMinorSqrt Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt)

theorem leadingMinorSqrtFin_def (Γ : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    leadingMinorSqrtFin Γ i = leadingMinorSqrt Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt) := by
  rw [leadingMinorSqrtFin]

theorem leadingMinorSqrtFin_pos {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (i : Fin d) :
    0 < leadingMinorSqrtFin Γ i := by
  rw [leadingMinorSqrtFin_def]
  exact leadingMinorSqrt_pos hΓ (i.val + 1) (Nat.succ_le_of_lt i.isLt)

@[fun_prop]
theorem continuous_leadingMinorSqrt (k : ℕ) (hk : k ≤ d) :
    Continuous fun Γ : Matrix (Fin d) (Fin d) ℝ ↦ leadingMinorSqrt Γ k hk := by
  simp_rw [leadingMinorSqrt_def]
  exact (Matrix.continuous_leadingPrincipalMinor hk).sqrt

@[fun_prop]
theorem measurable_leadingMinorSqrt (k : ℕ) (hk : k ≤ d) :
    Measurable fun Γ : Matrix (Fin d) (Fin d) ℝ ↦ leadingMinorSqrt Γ k hk :=
  (continuous_leadingMinorSqrt k hk).measurable

/-- The `i`-th Jacobi coefficient `D_{i+1} = s_{i+1} / s_i` of `Γ`. -/
noncomputable def jacobiCoeff (Γ : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  leadingMinorSqrt Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt) /
    leadingMinorSqrt Γ i.val (Nat.le_of_lt i.isLt)

theorem jacobiCoeff_def (Γ : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    jacobiCoeff Γ i = leadingMinorSqrt Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt) /
      leadingMinorSqrt Γ i.val (Nat.le_of_lt i.isLt) := by
  rw [jacobiCoeff]

theorem jacobiCoeff_pos {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (i : Fin d) :
    0 < jacobiCoeff Γ i := by
  rw [jacobiCoeff_def]
  exact div_pos (leadingMinorSqrt_pos hΓ _ _) (leadingMinorSqrt_pos hΓ _ _)

/-- Eq. (3): `D_{i+1}^2 = s_{i+1}^2 / s_i^2` for positive-definite `Γ`. -/
theorem jacobiCoeff_sq_eq_ratio {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (i : Fin d) :
    jacobiCoeff Γ i ^ 2 =
      leadingMinorSq Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt) /
        leadingMinorSq Γ i.val (Nat.le_of_lt i.isLt) := by
  rw [jacobiCoeff_def, div_pow, leadingMinorSqrt_sq hΓ, leadingMinorSqrt_sq hΓ,
    leadingMinorSq_def, leadingMinorSq_def]

theorem jacobiCoeff_smul_sq {c : ℝ} (hc : c ≠ 0) (Γ : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    jacobiCoeff ((c ^ 2) • Γ) i = |c| * jacobiCoeff Γ i := by
  have habs : 0 < |c| := abs_pos.mpr hc
  have hpow : |c| ^ i.val ≠ 0 := pow_ne_zero i.val habs.ne'
  rw [jacobiCoeff_def, leadingMinorSqrt_smul_sq, leadingMinorSqrt_smul_sq, pow_succ',
    jacobiCoeff_def]
  field_simp [hpow]

theorem jacobiCoeff_smul_gramMatrix {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : jacobiCoeff (gramMatrix (c • A)) i = |c| * jacobiCoeff (gramMatrix A) i := by
  rw [gramMatrix_smul]
  exact jacobiCoeff_smul_sq hc (gramMatrix A) i

/-- Telescoping product: `∏_{i < k} D_{i+1} = s_k`. -/
theorem prod_jacobiCoeff_eq_leadingMinorSqrt {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (k : ℕ) (hk : k ≤ d) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), jacobiCoeff Γ i) =
      leadingMinorSqrt Γ k hk := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ d := Nat.le_of_lt hk
    let im : Fin d := ⟨m, hk⟩
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
        insert im (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, im]
      omega
    have hnot : im ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by simp [im]
    rw [hfilt, Finset.prod_insert hnot, ih hm, jacobiCoeff_def]
    exact div_mul_cancel₀ _ (leadingMinorSqrt_pos hΓ m hm).ne'

@[fun_prop]
theorem measurable_jacobiCoeff (i : Fin d) :
    Measurable fun Γ : Matrix (Fin d) (Fin d) ℝ ↦ jacobiCoeff Γ i := by
  simp_rw [jacobiCoeff_def]
  exact (measurable_leadingMinorSqrt _ _).div (measurable_leadingMinorSqrt _ _)

end GramAndJacobi

/-! ### 2. Jacobi / LDU decomposition `Γ = Zᵀ D² Z` (Section 2, Eq. (2)) -/

section JacobiDecomposition

variable {d : ℕ}

private noncomputable def jacobiZ {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  (LDL.lower hΓ)ᵀ

private theorem jacobiZ_isUpperTriangular {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    (jacobiZ hΓ).IsUpperTriangular := by
  intro i j hij
  exact LDL.isLowerTriangular_lower hΓ (OrderDual.toDual_lt_toDual.mpr hij)

private theorem jacobiZ_diag {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (i : Fin d) :
    jacobiZ hΓ i i = 1 :=
  LDL.lower_apply_diag hΓ i

private theorem jacobiCoeff_sq_eq_ldl_diag {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (i : Fin d) : jacobiCoeff Γ i ^ 2 = LDL.diagEntries hΓ i := by
  have hU : (LDL.lower hΓ)ᴴ.IsUpperTriangular := (LDL.isLowerTriangular_lower hΓ).conjTranspose
  have hminor (k : ℕ) (hk : k ≤ d) :
      Γ.leadingPrincipalMinor hk = ∏ j : Fin k, LDL.diagEntries hΓ (Fin.castLE hk j) := by
    conv_lhs => rw [← LDL.lower_conj_diag hΓ]
    rw [Matrix.leadingPrincipalMinor_mul_mul_of_triangular
      (LDL.isLowerTriangular_lower hΓ) hU hk,
      (LDL.isLowerTriangular_lower hΓ).leadingPrincipalMinor hk,
      hU.leadingPrincipalMinor hk, LDL.diag, Matrix.leadingPrincipalMinor_diagonal]
    have hprod1 : (∏ j : Fin k, LDL.lower hΓ (Fin.castLE hk j) (Fin.castLE hk j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ LDL.lower_apply_diag hΓ _
    have hprod2 : (∏ j : Fin k, (LDL.lower hΓ)ᴴ (Fin.castLE hk j) (Fin.castLE hk j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [Matrix.conjTranspose_apply, LDL.lower_apply_diag]
    rw [hprod1, hprod2, one_mul, mul_one]
  rw [jacobiCoeff_sq_eq_ratio hΓ, leadingMinorSq_def, leadingMinorSq_def,
    hminor (i.val + 1) (Nat.succ_le_of_lt i.isLt), hminor i.val (Nat.le_of_lt i.isLt),
    Fin.prod_univ_castSucc]
  have hcast : ∀ j : Fin i.val,
      Fin.castLE (Nat.succ_le_of_lt i.isLt) j.castSucc = Fin.castLE (Nat.le_of_lt i.isLt) j :=
    fun _ ↦ rfl
  simp_rw [hcast]
  have hlast : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  rw [hlast]
  have hne : (∏ j : Fin i.val, LDL.diagEntries hΓ (Fin.castLE (Nat.le_of_lt i.isLt) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (LDL.diagEntries_pos hΓ _).ne'
  exact mul_div_cancel_left₀ _ hne

private theorem jacobi_decomposition_aux {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    (jacobiZ hΓ)ᵀ * (Matrix.diagonal (jacobiCoeff Γ)) ^ 2 * jacobiZ hΓ = Γ := by
  have hD : (Matrix.diagonal (jacobiCoeff Γ)) ^ 2 = LDL.diag hΓ := by
    rw [sq, Matrix.diagonal_mul_diagonal, LDL.diag]
    congr 1; funext i
    rw [← sq, jacobiCoeff_sq_eq_ldl_diag hΓ i]
  rw [jacobiZ, Matrix.transpose_transpose, hD]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hΓ

/-- Eq. (2): existence and uniqueness of the Jacobi / LDU decomposition
`Γ = Zᵀ * D² * Z` with unit upper-triangular `Z` and positive diagonal `D`. -/
theorem exists_unique_jacobi_decomposition {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    ∃! p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ),
      p.1.IsUpperTriangular ∧ (∀ i, p.1 i i = 1) ∧ (∀ i, 0 < p.2 i) ∧
        p.1ᵀ * (Matrix.diagonal p.2) ^ 2 * p.1 = Γ := by
  refine ⟨⟨jacobiZ hΓ, jacobiCoeff Γ⟩,
    ⟨jacobiZ_isUpperTriangular hΓ, jacobiZ_diag hΓ, jacobiCoeff_pos hΓ,
      jacobi_decomposition_aux hΓ⟩, ?_⟩
  rintro ⟨Z, D⟩ ⟨hZu, hZ1, hDpos, hfac⟩
  dsimp only at hZu hZ1 hDpos hfac
  have hunit1 : (jacobiZ hΓ).BlockUnitriangular id :=
    Matrix.blockUnitriangular_iff.mpr ⟨jacobiZ_isUpperTriangular hΓ, fun i j hij ↦ by
      rw [id] at hij; subst hij; rw [Matrix.one_apply_eq, jacobiZ_diag hΓ]⟩
  have hunit2 : Z.BlockUnitriangular id :=
    Matrix.blockUnitriangular_iff.mpr ⟨hZu, fun i j hij ↦ by
      rw [id] at hij; subst hij; rw [Matrix.one_apply_eq, hZ1 i]⟩
  have heq : (jacobiZ hΓ)ᵀ * (Matrix.diagonal fun i ↦ jacobiCoeff Γ i ^ 2) * jacobiZ hΓ =
      Zᵀ * (Matrix.diagonal fun i ↦ D i ^ 2) * Z := by
    have hDsq1 : (Matrix.diagonal (jacobiCoeff Γ)) ^ 2 =
        Matrix.diagonal (fun i ↦ jacobiCoeff Γ i ^ 2) := by
      rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; funext i; rw [sq]
    have hDsq2 : (Matrix.diagonal D) ^ 2 = Matrix.diagonal (fun i ↦ D i ^ 2) := by
      rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; funext i; rw [sq]
    rw [← hDsq1, ← hDsq2, jacobi_decomposition_aux hΓ, hfac]
  have hDdet : IsUnit (Matrix.diagonal fun i ↦ jacobiCoeff Γ i ^ 2).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (jacobiCoeff_pos hΓ i).ne'
  obtain ⟨_, hDeq, hZeq⟩ := Matrix.eq_of_blockLDU_eq
    (Matrix.blockUnitriangular_transpose_iff.mpr hunit1)
    (Matrix.blockTriangular_diagonal _) (Matrix.blockTriangular_diagonal _) hunit1
    (Matrix.blockUnitriangular_transpose_iff.mpr hunit2)
    (Matrix.blockTriangular_diagonal _) (Matrix.blockTriangular_diagonal _) hunit2 hDdet heq
  have hDfun : D = jacobiCoeff Γ := by
    funext i
    have hi := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) hDeq
    simp only [Matrix.diagonal_apply_eq] at hi
    exact (sq_eq_sq₀ (jacobiCoeff_pos hΓ i).le (hDpos i).le).mp hi |>.symm
  exact Prod.ext hZeq.symm hDfun

/-- Non-eigenvalue and basis-dependence witness (Section 2, L150-L153): on a positive-definite
`2 × 2` matrix, Jacobi coefficients differ from eigenvalues and change under basis rotation. -/
theorem jacobiCoeff_ne_eigenvalue_and_basis_dependent_finTwo :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    Γ.PosDef ∧ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      jacobiCoeff Γ 0 = Real.sqrt 2 ∧ jacobiCoeff Γ 1 = Real.sqrt (3 / 2) ∧
      jacobiCoeff Γ 0 ^ 2 ≠ 1 ∧ jacobiCoeff Γ 0 ^ 2 ≠ 3 ∧
      ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
        jacobiCoeff (Rᵀ * Γ * R) 0 ≠ jacobiCoeff Γ 0 := by
  intro Γ Q
  have hΓ : Γ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
    · have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hnot; push Not at hnot; apply hx; ext i; fin_cases i <;> simp [hnot]
      have hquad : star x ⬝ᵥ (Γ *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [Γ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; rcases hx01 with h0 | h1 <;> positivity
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hm1 : Γ.leadingPrincipalMinor (by decide : 1 ≤ 2) = 2 := by
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]; rfl
  have hm2 : Γ.leadingPrincipalMinor (by decide : 2 ≤ 2) = 3 := by
    rw [Matrix.leadingPrincipalMinor_self, Matrix.det_fin_two]
    simp [Γ]; norm_num
  have hD0 : jacobiCoeff Γ 0 = Real.sqrt 2 := by
    have hden : leadingMinorSqrt Γ (0 : Fin 2).val (Nat.le_of_lt (0 : Fin 2).isLt) = 1 := by
      have hz : ((0 : Fin 2).val) = 0 := Fin.val_zero _
      rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def]
      have he : IsEmpty (Fin ((0 : Fin 2).val)) := by rw [hz]; exact inferInstance
      rw [Matrix.det_isEmpty, Real.sqrt_one]
    rw [jacobiCoeff_def, hden, div_one, leadingMinorSqrt_def, hm1]
  have hD1 : jacobiCoeff Γ 1 = Real.sqrt (3 / 2) := by
    rw [jacobiCoeff_def, leadingMinorSqrt_def, leadingMinorSqrt_def, hm1, hm2,
      Real.sqrt_div (by norm_num)]
  have hsq0 : jacobiCoeff Γ 0 ^ 2 = 2 := by rw [hD0, Real.sq_sqrt (by norm_num)]
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / Real.sqrt 2, -(1 / Real.sqrt 2)], ![1 / Real.sqrt 2, 1 / Real.sqrt 2]]
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, by simp [R], ?_⟩
    simp [R, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hR00 : (Rᵀ * Γ * R) 0 0 = 3 := by
    simp only [R, Γ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      one_div]
    have hinv : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    calc
      ((Real.sqrt 2)⁻¹ * 2 + (Real.sqrt 2)⁻¹ * 1) * (Real.sqrt 2)⁻¹ +
          ((Real.sqrt 2)⁻¹ * 1 + (Real.sqrt 2)⁻¹ * 2) * (Real.sqrt 2)⁻¹ =
        6 * ((Real.sqrt 2)⁻¹ ^ 2) := by ring
      _ = 3 := by rw [hinv]; norm_num
  have hRD0 : jacobiCoeff (Rᵀ * Γ * R) 0 = Real.sqrt 3 := by
    have hden :
        leadingMinorSqrt (Rᵀ * Γ * R) (0 : Fin 2).val (Nat.le_of_lt (0 : Fin 2).isLt) = 1 := by
      have hz : ((0 : Fin 2).val) = 0 := Fin.val_zero _
      rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def]
      have he : IsEmpty (Fin ((0 : Fin 2).val)) := by rw [hz]; exact inferInstance
      rw [Matrix.det_isEmpty, Real.sqrt_one]
    rw [jacobiCoeff_def, hden, div_one, leadingMinorSqrt_def]
    have hm0 : (Rᵀ * Γ * R).leadingPrincipalMinor (Nat.succ_le_of_lt (0 : Fin 2).isLt) = 3 := by
      rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
      exact hR00
    rw [hm0]
  refine ⟨hΓ, hQ, hD0, hD1, by rw [hsq0]; norm_num, by rw [hsq0]; norm_num, R, hR, ?_⟩
  rw [hRD0, hD0]
  intro heq
  have := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
  norm_num at this

end JacobiDecomposition

/-! ### 3. Jacobi correlators, planar rotations, and symmetry predicates -/

section CorrelatorsAndRotations

variable {d : ℕ}

/-- Monomial `∏_{i=1}^d D_i^{m_i + i}` appearing inside the correlator `C(m_1, ..., m_d)`
(Eq. (5)). -/
noncomputable def jacobiMonomial (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∏ i : Fin d, jacobiCoeff (gramMatrix A) i ^ (m i + (i.val + 1 : ℝ))

theorem jacobiMonomial_def (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    jacobiMonomial m A =
      ∏ i : Fin d, jacobiCoeff (gramMatrix A) i ^ (m i + (i.val + 1 : ℝ)) := by
  rw [jacobiMonomial]

theorem jacobiMonomial_nonneg (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ jacobiMonomial m A := by
  rw [jacobiMonomial_def]
  exact Finset.prod_nonneg fun i _ ↦ by
    rw [jacobiCoeff_def]
    exact Real.rpow_nonneg (div_nonneg (leadingMinorSqrt_nonneg _ _ _)
      (leadingMinorSqrt_nonneg _ _ _)) _

theorem jacobiMonomial_pos (m : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    0 < jacobiMonomial m A := by
  rw [jacobiMonomial_def]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (jacobiCoeff_pos (gramMatrix_posDef hA) i) _

@[fun_prop]
theorem measurable_jacobiMonomial (m : Fin d → ℝ) : Measurable (jacobiMonomial m) := by
  have hfun : jacobiMonomial m = fun A ↦
      ∏ i : Fin d, jacobiCoeff (gramMatrix A) i ^ (m i + (i.val + 1 : ℝ)) := by
    ext A; exact jacobiMonomial_def m A
  rw [hfun]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hg : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ gramMatrix A := by
    simp_rw [gramMatrix_def]
    exact continuous_id.matrix_transpose.mul continuous_id
  exact ((measurable_jacobiCoeff i).comp hg.measurable).pow_const _

/-- Bridge connecting `jacobiMonomial` to `Matrix.realGeneralizedPower` on `gramMatrix A`
when `A.det ≠ 0`. -/
theorem jacobiMonomial_eq_realGeneralizedPower (m : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) :
    jacobiMonomial m A =
      Matrix.realGeneralizedPower (fun i ↦ (m i + (i.val + 1 : ℝ)) / 2) (gramMatrix A) := by
  cases d with
  | zero => simp [jacobiMonomial_def, Matrix.realGeneralizedPower_zero_dim]
  | succ n =>
    let Γ := gramMatrix A
    have hΓ : Γ.PosDef := gramMatrix_posDef hA
    let κ : Fin (n + 1) → ℝ := fun i ↦ (m i + (i.val + 1 : ℝ)) / 2
    have hrpow (i : Fin (n + 1)) (k : ℕ) (hk : k ≤ n + 1) :
        leadingMinorSqrt Γ k hk ^ (m i + (i.val + 1 : ℝ)) =
          Γ.leadingPrincipalMinor hk ^ κ i := by
      have hsq : leadingMinorSqrt Γ k hk = Γ.leadingPrincipalMinor hk ^ ((1 : ℝ) / 2) := by
        rw [leadingMinorSqrt_def, Real.sqrt_eq_rpow]
      rw [hsq, ← Real.rpow_mul (hΓ.leadingPrincipalMinor_pos hk).le]
      congr 1; dsimp [κ]; ring
    rw [jacobiMonomial_def]
    have hterm : (∏ i : Fin (n + 1), jacobiCoeff Γ i ^ (m i + (i.val + 1 : ℝ))) =
        (∏ i : Fin (n + 1),
          Γ.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ^ κ i) /
        (∏ i : Fin (n + 1),
          Γ.leadingPrincipalMinor (Nat.le_of_lt i.isLt) ^ κ i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [jacobiCoeff_def,
        Real.div_rpow (leadingMinorSqrt_nonneg _ _ _) (leadingMinorSqrt_nonneg _ _ _),
        hrpow i _ _, hrpow i _ _]
    rw [hterm, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hzero : Γ.leadingPrincipalMinor (Nat.le_of_lt (0 : Fin (n + 1)).isLt) ^ κ 0 = 1 := by
      have hz : ((0 : Fin (n + 1)).val) = 0 := Fin.val_zero _
      rw [Matrix.leadingPrincipalMinor_def]
      have he : IsEmpty (Fin ((0 : Fin (n + 1)).val)) := by rw [hz]; exact inferInstance
      rw [Matrix.det_isEmpty, Real.one_rpow]
    rw [hzero, one_mul]
    have hnum_cast :
        (∏ i : Fin n, Γ.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt) ^ κ i.castSucc) /
          (∏ i : Fin n, Γ.leadingPrincipalMinor (Nat.le_of_lt i.succ.isLt) ^ κ i.succ) =
        ∏ i : Fin n,
          Γ.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt) ^
            (κ i.castSucc - κ i.succ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpos : 0 < Γ.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt) :=
        hΓ.leadingPrincipalMinor_pos _
      have hle : Nat.le_of_lt i.succ.isLt = Nat.succ_le_of_lt i.castSucc.isLt := rfl
      rw [hle, ← Real.rpow_sub hpos]
    have hlast : Γ.leadingPrincipalMinor (Nat.succ_le_of_lt (Fin.last n).isLt) ^ κ (Fin.last n) =
        Γ.det ^ κ (Fin.last n) := by
      have hl : Nat.succ_le_of_lt (Fin.last n).isLt = (le_rfl : n + 1 ≤ n + 1) := rfl
      rw [hl, Matrix.leadingPrincipalMinor_self]
    rw [mul_div_right_comm, hlast, mul_comm, hnum_cast,
      ← Matrix.realGeneralizedPower_eq_det_mul_prod κ Γ]

/-- Extended nonnegative correlator `C(m_1, ..., m_d)` in `ℝ≥0∞` (Eq. (5)).
-/
noncomputable def jacobiCorrelatorENN (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (m : Fin d → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (jacobiMonomial m A) ∂μ

theorem jacobiCorrelatorENN_def (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (m : Fin d → ℝ) :
    jacobiCorrelatorENN μ m = ∫⁻ A, ENNReal.ofReal (jacobiMonomial m A) ∂μ := by
  rw [jacobiCorrelatorENN]

/-- Real-valued correlator `C(m_1, ..., m_d) = ⟨D_1^{m_1+1} ... D_d^{m_d+d}⟩` (Eq. (5)). -/
noncomputable def jacobiCorrelator (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (m : Fin d → ℝ) : ℝ :=
  ∫ A, jacobiMonomial m A ∂μ

theorem jacobiCorrelator_def (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (m : Fin d → ℝ) :
    jacobiCorrelator μ m = ∫ A, jacobiMonomial m A ∂μ := by
  rw [jacobiCorrelator]

/-- Planar Givens rotation matrix by angle `θ` in the `(p, q)` coordinate plane (`p ≠ q`). -/
noncomputable def planeRotation (p q : Fin d) (_hpq : p ≠ q) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = p ∧ j = p then Real.cos θ
    else if i = q ∧ j = q then Real.cos θ
    else if i = p ∧ j = q then -Real.sin θ
    else if i = q ∧ j = p then Real.sin θ
    else if i = j then 1
    else 0

@[simp]
theorem planeRotation_apply (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) (i j : Fin d) :
    planeRotation p q hpq θ i j =
      if i = p ∧ j = p then Real.cos θ
      else if i = q ∧ j = q then Real.cos θ
      else if i = p ∧ j = q then -Real.sin θ
      else if i = q ∧ j = p then Real.sin θ
      else if i = j then 1
      else 0 := by
  rw [planeRotation]; rfl

private def planeStep (p q : Fin d) (_hpq : p ≠ q) (c s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = p ∧ j = p then c
    else if i = q ∧ j = q then c
    else if i = p ∧ j = q then -s
    else if i = q ∧ j = p then s
    else if i = j then 1
    else 0

private lemma planeRotation_eq_planeStep (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) :
    planeRotation p q hpq θ = planeStep p q hpq (Real.cos θ) (Real.sin θ) := by
  ext i j
  simp [planeRotation_apply, planeStep]

private lemma planeStep_apply_of_row_ne {p q : Fin d} (hpq : p ≠ q) (c s : ℝ) {i : Fin d}
    (hip : i ≠ p) (hiq : i ≠ q) (j : Fin d) :
    planeStep p q hpq c s i j = if i = j then 1 else 0 := by
  simp [planeStep, hip, hiq]

private lemma planeStep_apply_of_col_ne {p q : Fin d} (hpq : p ≠ q) (c s : ℝ) (i : Fin d)
    {j : Fin d} (hjp : j ≠ p) (hjq : j ≠ q) :
    planeStep p q hpq c s i j = if i = j then 1 else 0 := by
  simp [planeStep, hjp, hjq]

private lemma planeStep_zero_one (p q : Fin d) (hpq : p ≠ q) :
    planeStep p q hpq 1 0 = 1 := by
  ext i j
  rw [planeStep, Matrix.of_apply, Matrix.one_apply, neg_zero]
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p <;> by_cases hiq : i = q <;> simp [hip, hiq]
  · by_cases hip : i = p
    · rw [hip] at hij ⊢
      by_cases hjp : j = p
      · exact absurd hjp.symm hij
      · by_cases hjq : j = q
        · rw [hjq]; simp [hpq, hpq.symm]
        · have hpj : p ≠ j := fun h ↦ hjp h.symm
          simp [hpq, hjp, hjq, hpj]
    · by_cases hiq : i = q
      · rw [hiq] at hij ⊢
        by_cases hjp : j = p
        · rw [hjp]; simp [hpq, hpq.symm]
        · by_cases hjq : j = q
          · exact absurd hjq.symm hij
          · have hqj : q ≠ j := fun h ↦ hjq h.symm
            simp [hpq.symm, hjp, hjq, hqj]
      · simp [hip, hiq, hij]

private lemma planeStep_transpose (p q : Fin d) (hpq : p ≠ q) (c s : ℝ) :
    (planeStep p q hpq c s)ᵀ = planeStep p q hpq c (-s) := by
  ext i j
  rw [Matrix.transpose_apply, planeStep, planeStep, Matrix.of_apply, Matrix.of_apply, neg_neg]
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p <;> by_cases hiq : i = q <;> simp [hip, hiq]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    by_cases hip : i = p
    · rw [hip] at hij hji ⊢
      by_cases hjp : j = p
      · exact absurd hjp.symm hij
      · by_cases hjq : j = q
        · rw [hjq]; simp [hpq, hpq.symm]
        · have hpj : p ≠ j := fun h ↦ hjp h.symm
          simp [hpq, hjp, hjq, hpj]
    · by_cases hiq : i = q
      · rw [hiq] at hij hji ⊢
        by_cases hjp : j = p
        · rw [hjp]; simp [hpq, hpq.symm]
        · by_cases hjq : j = q
          · exact absurd hjq.symm hij
          · have hqj : q ≠ j := fun h ↦ hjq h.symm
            simp [hpq.symm, hjp, hjq, hqj]
      · by_cases hjp : j = p
        · rw [hjp] at hij hji ⊢; simp [hip, hiq, hji]
        · by_cases hjq : j = q
          · rw [hjq] at hij hji ⊢; simp [hip, hiq, hji]
          · simp [hip, hiq, hjp, hjq, hij, hji]

@[simp]
theorem planeRotation_zero (p q : Fin d) (hpq : p ≠ q) :
    planeRotation p q hpq 0 = 1 := by
  rw [planeRotation_eq_planeStep, Real.cos_zero, Real.sin_zero, planeStep_zero_one]

@[simp]
theorem planeRotation_transpose (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) :
    (planeRotation p q hpq θ)ᵀ = planeRotation p q hpq (-θ) := by
  rw [planeRotation_eq_planeStep, planeRotation_eq_planeStep, planeStep_transpose,
    Real.cos_neg, Real.sin_neg]

theorem planeRotation_mulVec_of_ne (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) (v : Fin d → ℝ)
    {i : Fin d} (hip : i ≠ p) (hiq : i ≠ q) :
    (planeRotation p q hpq θ *ᵥ v) i = v i := by
  rw [planeRotation_eq_planeStep, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [planeStep_apply_of_row_ne hpq _ _ hip hiq]
    simp
  · intro j _ hji
    have hij : i ≠ j := fun h ↦ hji h.symm
    rw [planeStep_apply_of_row_ne hpq _ _ hip hiq]
    simp [hij]
  · simp

private lemma sum_fin_eq_add_pair {M : Type*} [AddCommMonoid M] (p q : Fin d) (hpq : p ≠ q)
    (f : Fin d → M) (hzero : ∀ k : Fin d, k ≠ p → k ≠ q → f k = 0) :
    (∑ k : Fin d, f k) = f p + f q := by
  rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin d)))
    (fun k _ hk ↦ hzero k (fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h)))
      (fun h ↦ hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))),
    Finset.sum_pair hpq]

theorem planeRotation_mulVec_left (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) (v : Fin d → ℝ) :
    (planeRotation p q hpq θ *ᵥ v) p = Real.cos θ * v p - Real.sin θ * v q := by
  rw [planeRotation_eq_planeStep, Matrix.mulVec, dotProduct, sum_fin_eq_add_pair p q hpq]
  · simp [planeStep, hpq, hpq.symm, sub_eq_add_neg, neg_mul]
  · intro k hkp hkq
    rw [planeStep_apply_of_col_ne hpq _ _ p hkp hkq]
    have hpk : p ≠ k := fun h ↦ hkp h.symm
    simp [hpk]

theorem planeRotation_mulVec_right (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) (v : Fin d → ℝ) :
    (planeRotation p q hpq θ *ᵥ v) q = Real.sin θ * v p + Real.cos θ * v q := by
  rw [planeRotation_eq_planeStep, Matrix.mulVec, dotProduct, sum_fin_eq_add_pair p q hpq]
  · simp [planeStep, hpq, hpq.symm]
  · intro k hkp hkq
    rw [planeStep_apply_of_col_ne hpq _ _ q hkp hkq]
    have hqk : q ≠ k := fun h ↦ hkq h.symm
    simp [hqk]

private lemma planeStep_mul (p q : Fin d) (hpq : p ≠ q) (c₁ s₁ c₂ s₂ : ℝ) :
    planeStep p q hpq c₁ s₁ * planeStep p q hpq c₂ s₂ =
      planeStep p q hpq (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · rw [hip, sum_fin_eq_add_pair p q hpq]
    · by_cases hjp : j = p
      · rw [hjp]; simp [planeStep, hpq, hpq.symm]; ring
      · by_cases hjq : j = q
        · rw [hjq]; simp [planeStep, hpq, hpq.symm]
        · rw [planeStep_apply_of_col_ne hpq _ _ p hjp hjq,
            planeStep_apply_of_col_ne hpq _ _ q hjp hjq]
          have hpj : p ≠ j := fun h ↦ hjp h.symm
          have hqj : q ≠ j := fun h ↦ hjq h.symm
          simp [planeStep, hpq, hjp, hjq, hpj, hqj]
    · intro k hkp hkq
      rw [planeStep_apply_of_col_ne hpq _ _ p hkp hkq]
      have hpk : p ≠ k := fun h ↦ hkp h.symm
      simp [hpk]
  · by_cases hiq : i = q
    · rw [hiq, sum_fin_eq_add_pair p q hpq]
      · by_cases hjp : j = p
        · rw [hjp]; simp [planeStep, hpq, hpq.symm]
        · by_cases hjq : j = q
          · rw [hjq]; simp [planeStep, hpq, hpq.symm]; ring
          · rw [planeStep_apply_of_col_ne hpq _ _ p hjp hjq,
              planeStep_apply_of_col_ne hpq _ _ q hjp hjq]
            have hpj : p ≠ j := fun h ↦ hjp h.symm
            have hqj : q ≠ j := fun h ↦ hjq h.symm
            simp [planeStep, hpq.symm, hjp, hjq, hpj, hqj]
      · intro k hkp hkq
        rw [planeStep_apply_of_col_ne hpq _ _ q hkp hkq]
        have hqk : q ≠ k := fun h ↦ hkq h.symm
        simp [hqk]
    · rw [Finset.sum_eq_single i]
      · rw [planeStep_apply_of_row_ne hpq _ _ hip hiq i,
          planeStep_apply_of_row_ne hpq _ _ hip hiq j]
        simp [planeStep, hip, hiq]
      · intro k _ hki
        have hik : i ≠ k := fun h ↦ hki h.symm
        rw [planeStep_apply_of_row_ne hpq _ _ hip hiq k]
        simp [hik]
      · simp

theorem planeRotation_add (p q : Fin d) (hpq : p ≠ q) (θ₁ θ₂ : ℝ) :
    planeRotation p q hpq (θ₁ + θ₂) = planeRotation p q hpq θ₁ * planeRotation p q hpq θ₂ := by
  rw [planeRotation_eq_planeStep, planeRotation_eq_planeStep, planeRotation_eq_planeStep,
    planeStep_mul, Real.cos_add, Real.sin_add]

theorem planeRotation_mem_orthogonalGroup (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) :
    planeRotation p q hpq θ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, planeRotation_transpose, ← planeRotation_add,
    add_neg_cancel, planeRotation_zero]

theorem planeRotation_det (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) :
    (planeRotation p q hpq θ).det = 1 := by
  have hcont : Continuous fun t : ℝ ↦ (planeRotation p q hpq t).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp_rw [planeRotation_apply]
    split_ifs <;> fun_prop
  have hset : ∀ t : ℝ, (planeRotation p q hpq t).det = 1 ∨
      (planeRotation p q hpq t).det = -1 := fun t ↦ by
    have hmem := planeRotation_mem_orthogonalGroup p q hpq t
    rw [Matrix.mem_orthogonalGroup_iff'] at hmem
    have hsqt : (planeRotation p q hpq t).det ^ 2 = 1 := by
      rw [sq]
      nth_rw 1 [← Matrix.det_transpose]
      rw [← Matrix.det_mul, hmem, Matrix.det_one]
    exact sq_eq_one_iff.mp hsqt
  by_contra hne
  have hval : (planeRotation p q hpq θ).det = -1 := (hset θ).resolve_left hne
  have hmem0 : (0 : ℝ) ∈ Set.Icc ((planeRotation p q hpq θ).det)
      ((planeRotation p q hpq 0).det) := by
    rw [hval, planeRotation_zero, Matrix.det_one]; norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ θ 0 hcont hmem0
  rcases hset t with h1 | h1 <;> linarith

theorem planeRotation_mem_specialOrthogonalGroup (p q : Fin d) (hpq : p ≠ q) (θ : ℝ) :
    planeRotation p q hpq θ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨planeRotation_mem_orthogonalGroup p q hpq θ, planeRotation_det p q hpq θ⟩

@[fun_prop]
theorem continuous_planeRotation (p q : Fin d) (hpq : p ≠ q) :
    Continuous (planeRotation p q hpq) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [planeRotation_apply]
  split_ifs <;> fun_prop

@[fun_prop]
theorem measurable_planeRotation (p q : Fin d) (hpq : p ≠ q) :
    Measurable (planeRotation p q hpq) :=
  (continuous_planeRotation p q hpq).measurable

/-- Adjacent planar rotation in the `(p, p + 1)` plane for `p : Fin (d - 1)`. -/
noncomputable def adjPlaneRotation (p : Fin (d - 1)) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  planeRotation ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) θ

theorem adjPlaneRotation_def (p : Fin (d - 1)) (θ : ℝ) :
    adjPlaneRotation p θ =
      planeRotation ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega)) θ := by
  rw [adjPlaneRotation]

theorem adjPlaneRotation_mem_orthogonalGroup (p : Fin (d - 1)) (θ : ℝ) :
    adjPlaneRotation p θ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [adjPlaneRotation_def]
  exact planeRotation_mem_orthogonalGroup _ _ _ θ

theorem adjPlaneRotation_mem_specialOrthogonalGroup (p : Fin (d - 1)) (θ : ℝ) :
    adjPlaneRotation p θ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [adjPlaneRotation_def]
  exact planeRotation_mem_specialOrthogonalGroup _ _ _ θ

@[fun_prop]
theorem continuous_adjPlaneRotation (p : Fin (d - 1)) :
    Continuous (adjPlaneRotation (d := d) p) := by
  rw [show adjPlaneRotation (d := d) p = fun θ ↦
      planeRotation ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega)) θ by
    funext θ; exact adjPlaneRotation_def p θ]
  exact continuous_planeRotation _ _ _

/-- Eq. (4): probability measure invariant under conjugation by planar
rotations in the `(p, p + 1)` plane. -/
def IsPlaneRotationInvariant (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (p : Fin (d - 1)) : Prop :=
  ∀ θ : ℝ, Measure.map (fun A ↦ (adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ) μ = μ

theorem isPlaneRotationInvariant_iff (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (p : Fin (d - 1)) :
    IsPlaneRotationInvariant μ p ↔
      ∀ θ : ℝ, Measure.map (fun A ↦ (adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ) μ = μ := by
  rw [IsPlaneRotationInvariant]

/-- Measure invariant under conjugation by every special orthogonal matrix `O ∈ SO(d)`. -/
def IsSOInvariant (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ O ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, Measure.map (fun A ↦ Oᵀ * A * O) μ = μ

theorem isSOInvariant_iff (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) :
    IsSOInvariant μ ↔
      ∀ O ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, Measure.map (fun A ↦ Oᵀ * A * O) μ = μ := by
  rw [IsSOInvariant]

/-- Eq. (6): isotropic tensor measure invariant under conjugation by every `O ∈ O(d)`. -/
def IsIsotropicMatrixLaw (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ, Measure.map (fun A ↦ Oᵀ * A * O) μ = μ

theorem isIsotropicMatrixLaw_iff (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) :
    IsIsotropicMatrixLaw μ ↔
      ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ, Measure.map (fun A ↦ Oᵀ * A * O) μ = μ := by
  rw [IsIsotropicMatrixLaw]

theorem IsIsotropicMatrixLaw.isSOInvariant {μ : Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hμ : IsIsotropicMatrixLaw μ) : IsSOInvariant μ := by
  rw [isSOInvariant_iff]
  intro O hO
  exact (isIsotropicMatrixLaw_iff μ).mp hμ O (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1

theorem IsSOInvariant.isPlaneRotationInvariant {μ : Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hμ : IsSOInvariant μ) (p : Fin (d - 1)) : IsPlaneRotationInvariant μ p := by
  rw [isPlaneRotationInvariant_iff]
  intro θ
  exact (isSOInvariant_iff μ).mp hμ (adjPlaneRotation p θ)
    (adjPlaneRotation_mem_specialOrthogonalGroup p θ)

theorem IsIsotropicMatrixLaw.isPlaneRotationInvariant {μ : Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hμ : IsIsotropicMatrixLaw μ) (p : Fin (d - 1)) : IsPlaneRotationInvariant μ p :=
  hμ.isSOInvariant.isPlaneRotationInvariant p

end CorrelatorsAndRotations

/-! ### 4. Introductory unit-vector identity (Section 1, Eq. (1)) -/

section VectorIdentity

variable {d : ℕ}

/-- Coordinate-axis permutation map on `EuclideanSpace ℝ (Fin d)`. -/
def axisPermVec (σ : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ v (σ i))

@[simp]
theorem axisPermVec_apply (σ : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    axisPermVec σ v i = v (σ i) := by
  rw [axisPermVec]

@[fun_prop]
theorem continuous_axisPermVec (σ : Equiv.Perm (Fin d)) : Continuous (axisPermVec σ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun k ↦ (EuclideanSpace.proj (σ k)).continuous)

@[fun_prop]
theorem measurable_axisPermVec (σ : Equiv.Perm (Fin d)) : Measurable (axisPermVec σ) :=
  (continuous_axisPermVec σ).measurable

theorem axisPermVec_norm (σ : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖axisPermVec σ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, axisPermVec_apply]
  exact Equiv.sum_comp σ fun k ↦ (v k) ^ 2

/-- Law on `EuclideanSpace ℝ (Fin d)` invariant under all coordinate-axis permutations. -/
def IsAxisPermInvariantVec (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), Measure.map (axisPermVec σ) μ = μ

theorem isAxisPermInvariantVec_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsAxisPermInvariantVec μ ↔ ∀ σ : Equiv.Perm (Fin d), Measure.map (axisPermVec σ) μ = μ := by
  rw [IsAxisPermInvariantVec]

/-- Law on `EuclideanSpace ℝ (Fin d)` invariant under all orthogonal transformations `O ∈ O(d)`. -/
def IsOrthogonalInvariantVec (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    Measure.map (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (O *ᵥ v.ofLp)) μ = μ

theorem isOrthogonalInvariantVec_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalInvariantVec μ ↔ ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (O *ᵥ v.ofLp)) μ = μ := by
  rw [IsOrthogonalInvariantVec]

theorem IsOrthogonalInvariantVec.isAxisPermInvariantVec
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsOrthogonalInvariantVec μ) :
    IsAxisPermInvariantVec μ := by
  rw [isAxisPermInvariantVec_iff]
  intro σ
  let P : Matrix (Fin d) (Fin d) ℝ := σ.permMatrix ℝ
  have hP : P ∈ Matrix.orthogonalGroup (Fin d) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ
  have hmap : (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (P *ᵥ v.ofLp)) =
      axisPermVec σ := by
    ext v i
    change (P *ᵥ v.ofLp) i = v.ofLp (σ i)
    rw [Matrix.permMatrix_mulVec]
    rfl
  rw [← hmap]
  exact (isOrthogonalInvariantVec_iff μ).mp hμ P hP

/-- Eq. (1) in arbitrary dimension `d ≥ 1`: for a nonzero random vector with
coordinate-permutation-invariant probability law, `𝔼[(v_i / ‖v‖)^2] = 1 / d`. -/
theorem axisPermInvariant_unit_sq_expectation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hd : 0 < d) (hμ : IsAxisPermInvariantVec μ)
    (hne : ∀ᵐ v ∂μ, v ≠ 0) (i : Fin d) :
    (∫ v, (v i / ‖v‖) ^ 2 ∂μ) = (1 : ℝ) / d := by
  let f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j v ↦ (v j / ‖v‖) ^ 2
  have hf_meas (j : Fin d) : Measurable (f j) := by
    have hv : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ v j :=
      (EuclideanSpace.proj j).continuous
    exact (hv.measurable.div continuous_norm.measurable).pow_const 2
  have hf_int (j : Fin d) : Integrable (f j) μ := by
    refine Integrable.of_bound (hf_meas j).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · have hle : |v j| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      have hsq : v j ^ 2 ≤ ‖v‖ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v j)]) hle
      rw [div_pow]
      exact div_le_one_of_le₀ hsq (sq_nonneg _)
  have hperm_eq (j : Fin d) : (∫ v, f j v ∂μ) = ∫ v, f i v ∂μ := by
    let σ := Equiv.swap j i
    have hcomp (v : EuclideanSpace ℝ (Fin d)) : f j (axisPermVec σ v) = f i v := by
      simp [f, σ, axisPermVec_norm]
    calc
      (∫ v, f j v ∂μ) = ∫ v, f j v ∂(Measure.map (axisPermVec σ) μ) := by
        rw [(isAxisPermInvariantVec_iff μ).mp hμ σ]
      _ = ∫ v, f j (axisPermVec σ v) ∂μ :=
        integral_map (measurable_axisPermVec σ).aemeasurable (hf_meas j).aestronglyMeasurable
      _ = ∫ v, f i v ∂μ := by simp_rw [hcomp]
  have hsum : (∑ j : Fin d, ∫ v, f j v ∂μ) = 1 := by
    have hfin_int : ∀ s : Finset (Fin d), Integrable (fun v ↦ ∑ j ∈ s, f j v) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have heq : (fun v ↦ ∑ j ∈ insert a s, f j v) = fun v ↦ f a v + ∑ j ∈ s, f j v := by
          funext v; exact Finset.sum_insert ha
        rw [heq]
        exact (hf_int a).add ih
    have hfin_sum : ∀ s : Finset (Fin d),
        (∑ j ∈ s, ∫ v, f j v ∂μ) = ∫ v, ∑ j ∈ s, f j v ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← integral_add (hf_int a) (hfin_int s)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [Finset.sum_insert ha]
    rw [hfin_sum]
    have hae : (fun v ↦ ∑ j : Fin d, f j v) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hne] with v hv
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      simp only [f, div_pow, ← Finset.sum_div]
      have hnsq : (∑ j : Fin d, v j ^ 2) = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      rw [hnsq, div_self (pow_ne_zero 2 hnv)]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hconst : (∑ _j : Fin d, ∫ v, f i v ∂μ) = 1 := by
    calc
      (∑ _j : Fin d, ∫ v, f i v ∂μ) = ∑ j : Fin d, ∫ v, f j v ∂μ :=
        Finset.sum_congr rfl fun j _ ↦ (hperm_eq j).symm
      _ = 1 := hsum
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hconst
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact (eq_div_iff hd_ne).mpr (by linarith)

/-- Specialization of Eq. (1) to 3D: `𝔼[(δu_i / ‖δu‖)^2] = 1 / 3`. -/
theorem unit_sq_expectation_fin_three {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    [IsProbabilityMeasure μ] (hμ : IsAxisPermInvariantVec μ) (hne : ∀ᵐ v ∂μ, v ≠ 0)
    (i : Fin 3) : (∫ v, (v i / ‖v‖) ^ 2 ∂μ) = 1 / 3 := by
  simpa using axisPermInvariant_unit_sq_expectation (d := 3) (by omega) hμ hne i

/-- Separation remark (Section 1, L124-L125): there exists a probability measure on `ℝ^3`
satisfying coordinate-axis permutation invariance (hence Eq. (1)) that is not `O(3)`-isotropic. -/
theorem exists_axisPermInvariant_not_orthogonalInvariant :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure μ ∧ IsAxisPermInvariantVec μ ∧ (∀ᵐ v ∂μ, v ≠ 0) ∧
        ¬IsOrthogonalInvariantVec μ := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ((1 : ℝ≥0∞) / 3) • (Measure.dirac (e 0) + Measure.dirac (e 1) + Measure.dirac (e 2))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hperm : IsAxisPermInvariantVec μ := by
    rw [isAxisPermInvariantVec_iff]
    intro σ
    have hTe (i : Fin 3) : axisPermVec σ (e i) = e (σ⁻¹ i) := by
      ext k
      change EuclideanSpace.single i (1 : ℝ) (σ k) = EuclideanSpace.single (σ⁻¹ i) (1 : ℝ) k
      by_cases hk : k = σ⁻¹ i
      · subst hk; simp
      · have hne : σ k ≠ i := fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h)
        have hk' : k ≠ Equiv.symm σ i := hk
        rw [EuclideanSpace.single, EuclideanSpace.single, PiLp.single_apply, PiLp.single_apply]
        simp [hk', hne]
    rw [Measure.map_smul,
      Measure.map_add (μ := Measure.dirac (e 0) + Measure.dirac (e 1))
        (ν := Measure.dirac (e 2)) (measurable_axisPermVec σ),
      Measure.map_add (μ := Measure.dirac (e 0)) (ν := Measure.dirac (e 1))
        (measurable_axisPermVec σ),
      Measure.map_dirac (e 0), Measure.map_dirac (e 1), Measure.map_dirac (e 2),
      hTe 0, hTe 1, hTe 2]
    · congr 1
      ext s hs
      simp only [add_apply, Measure.dirac_apply' _ hs]
      let g : Fin 3 → ℝ≥0∞ := fun j ↦ s.indicator 1 (e j)
      have hsum_inv : g (σ⁻¹ 0) + g (σ⁻¹ 1) + g (σ⁻¹ 2) = ∑ j : Fin 3, g (σ⁻¹ j) := by
        rw [Fin.sum_univ_three, add_assoc]
      have hsum_id : g 0 + g 1 + g 2 = ∑ j : Fin 3, g j := by
        rw [Fin.sum_univ_three, add_assoc]
      change g (σ⁻¹ 0) + g (σ⁻¹ 1) + g (σ⁻¹ 2) = g 0 + g 1 + g 2
      rw [hsum_inv, hsum_id]
      exact Equiv.sum_comp σ⁻¹ g
    · exact (measurable_axisPermVec σ).aemeasurable
  have hne : ∀ᵐ v ∂μ, v ≠ 0 := by
    rw [ae_iff]
    have h0 (i : Fin 3) : e i ∉ {v : EuclideanSpace ℝ (Fin 3) | ¬v ≠ 0} := by
      simp only [Set.mem_ofPred_eq, not_not]
      intro h
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
      simp [e] at hi
    have hmeas : MeasurableSet {v : EuclideanSpace ℝ (Fin 3) | ¬v ≠ 0} := by
      simp
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ hmeas,
      Set.indicator_apply, h0, ↓reduceIte, add_zero, smul_eq_mul, mul_zero]
  have hnot : ¬IsOrthogonalInvariantVec μ := by
    rw [isOrthogonalInvariantVec_iff]
    intro hiso
    let negI : Matrix (Fin 3) (Fin 3) ℝ := (-(1 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hO : negI ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp [negI, Matrix.mul_apply, Matrix.one_apply]
    have hmap := hiso negI hO
    let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun v ↦ WithLp.toLp 2 (negI *ᵥ v.ofLp)
    have hSmeas : Measurable S :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun k ↦ by
          have hk : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (negI *ᵥ v.ofLp) k) =
              fun v ↦ -(v k) := by
            funext v
            simp [negI, Matrix.mulVec, dotProduct, Matrix.one_apply]
          rw [hk]
          exact (EuclideanSpace.proj k).continuous.neg)).measurable
    have hSe (i : Fin 3) : S (e i) = -e i := by
      ext k
      change (negI *ᵥ (e i).ofLp) k = -(e i) k
      simp [negI, e, Matrix.mulVec, dotProduct, Matrix.one_apply]
    have hset := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 3)) ↦ ν {e 0}) hmap
    rw [Measure.map_apply hSmeas (MeasurableSet.singleton (e 0))] at hset
    have hpre : ∀ i : Fin 3, e i ∉ S ⁻¹' {e 0} := by
      intro i hi
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hSe i] at hi
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hi
      by_cases hi0 : i = 0 <;> simp [e, hi0] at h0; linarith
    have hpre_meas : MeasurableSet (S ⁻¹' {e 0}) :=
      hSmeas (MeasurableSet.singleton (e 0))
    have hlhs : μ (S ⁻¹' {e 0}) = 0 := by
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ hpre_meas,
        Set.indicator_of_notMem (hpre _), add_zero, smul_eq_mul, mul_zero]
    have hrhs : μ {e 0} = (1 : ℝ≥0∞) / 3 := by
      have hm : MeasurableSet ({e 0} : Set (EuclideanSpace ℝ (Fin 3))) := MeasurableSet.singleton _
      have hene (i : Fin 3) : e i ∈ ({e 0} : Set (EuclideanSpace ℝ (Fin 3))) ↔ i = 0 := by
        simp only [Set.mem_singleton_iff]
        constructor
        · intro h
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
          by_contra hne0
          simp [e, hne0] at hi
        · rintro rfl; rfl
      simp [μ, smul_apply, add_apply, Measure.dirac_apply' _ hm, hene]
    rw [hlhs, hrhs] at hset
    have h13 : ((1 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    exact h13 hset.symm
  exact ⟨μ, hprob, hperm, hne, hnot⟩

end VectorIdentity

end Papers.arxiv_2409_04131
