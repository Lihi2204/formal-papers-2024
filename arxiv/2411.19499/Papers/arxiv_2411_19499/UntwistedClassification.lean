module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic
public import Papers.arxiv_2411_19499.ConformalFactorODE
public import Papers.arxiv_2411_19499.MovingFrameCongruence
public import Papers.arxiv_2411_19499.SpacelikeAssociate
public import Papers.arxiv_2411_19499.SurfacesOfRevolution
public import Papers.arxiv_2411_19499.TimelikeAssociate
public import Papers.arxiv_2411_19499.TwistTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Untwisted Zero Mean Curvature Surfaces (Theorem 3.11)

Formalization of Section 3.3 (Theorem 3.11, lines 916–970 of
`smyth-surfaces-finalversion.tex`, `arXiv:2411.19499v1`) of Seher
Kaya and Rafael López, *On intrinsic rotational surfaces in the Lorentz-Minkowski space*, proving
unconditionally across all seven geometric branches (spacelike elliptic/parabolic/hyperbolic,
timelike `(1, -1)` catenoid, and timelike `(-1, 1)` hyperbolic/parabolic/elliptic) that every
intrinsic rotational zero mean curvature surface in $\mathbb{E}_1^3$ with constant twist
$\alpha(v) = c$ and no open set of umbilic points is an associate surface of a ZMC surface of
revolution.

## Main declarations

- **Rotation subgroups & surfaces of revolution**: `ellipticRot3`, `hyperbolicRot1`,
  `parabolicRotNull`, `IsSurfaceOfRevolutionOn` (`.congr`, `.rigidMotion`, `.homothety`,
  `isSurfaceOfRevolutionOn_of_std`), and compatibility with `revTimelikeAxis`,
  `revSpacelikeAxisCosh`, `revSpacelikeAxisSinh`, `revLightlikeAxis`.
- **All seven explicit ZMC catenoid models**: `untwistedEllipticCatenoid`,
  `untwistedSpacelikeParabolic`, `untwistedSpacelikeHyperbolic`, `untwistedTimelikeCatenoid`,
  `untwistedTimelikeNegHyp`, `untwistedTimelikeParabolic`, `untwistedTimelikeElliptic`.
- **Proof-detail errata witnesses**: `untwistedEllipticCatenoid_degeneracy_locus_witness` (line
  938: degeneracy at `u = -log A / B`, not `u = 0` when `A ≠ 1`),
  `untwistedCatenoid_rotation_speed_witness` (lines 948, 968: rotation speed `B`, not `1`).
- **Theorem 3.11**: `theorem_untwisted_spacelike_zmc_associate_of_revolution`,
  `theorem_untwisted_timelike_zmc_associate_of_revolution`,
  `theorem_untwisted_zmc_associate_of_revolution`.
-/

public section

open scoped ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_2411_19499

/-! ### 1. One-Parameter Rotation Subgroups of `O(2, 1)` and Surfaces of Revolution -/

section RotationSubgroups

/-- Elliptic one-parameter rotation subgroup `\Psi_\theta^e` about the timelike `x₃`-axis. -/
noncomputable def ellipticRot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

/-- Definitional unfolding of `ellipticRot3`. -/
theorem ellipticRot3_def (θ : ℝ) : ellipticRot3 θ =
    Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  unfold ellipticRot3; rfl

/-- Hyperbolic one-parameter rotation subgroup `\Psi_\theta^h` about the spacelike `x₁`-axis. -/
noncomputable def hyperbolicRot1 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cosh θ, Real.sinh θ], ![0, Real.sinh θ, Real.cosh θ]]

/-- Definitional unfolding of `hyperbolicRot1`. -/
theorem hyperbolicRot1_def (θ : ℝ) : hyperbolicRot1 θ =
    Matrix.of ![![1, 0, 0], ![0, Real.cosh θ, Real.sinh θ], ![0, Real.sinh θ, Real.cosh θ]] := by
  unfold hyperbolicRot1; rfl

/-- Parabolic (null) one-parameter rotation subgroup about the lightlike `(1, 0, 1)`-axis. -/
noncomputable def parabolicRotNull (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - θ ^ 2 / 2, θ, θ ^ 2 / 2], ![-θ, 1, θ], ![-(θ ^ 2 / 2), θ, 1 + θ ^ 2 / 2]]

/-- Definitional unfolding of `parabolicRotNull`. -/
theorem parabolicRotNull_def (θ : ℝ) : parabolicRotNull θ =
    Matrix.of ![![1 - θ ^ 2 / 2, θ, θ ^ 2 / 2], ![-θ, 1, θ],
      ![-(θ ^ 2 / 2), θ, 1 + θ ^ 2 / 2]] := by unfold parabolicRotNull; rfl

/-- `ellipticRot3 θ` lies in `O(2, 1)`. -/
theorem ellipticRot3_isLorentzOrthogonal (θ : ℝ) : IsLorentzOrthogonal (ellipticRot3 θ) := by
  rw [isLorentzOrthogonal_iff_matrix]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, ellipticRot3_def,
    minkowski3MetricMat_def, Matrix.diagonal_apply, minkowski3Sign_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, ↓reduceIte, mul_one,
      one_ne_zero, zero_ne_one, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_neg, neg_mul,
      neg_zero, neg_neg] <;>
    (first | (ring; done) | linear_combination Real.cos_sq_add_sin_sq θ)

/-- `ellipticRot3 θ` has determinant `1`. -/
theorem ellipticRot3_det (θ : ℝ) : (ellipticRot3 θ).det = 1 := by
  rw [ellipticRot3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- `ellipticRot3 0 = 1`. -/
theorem ellipticRot3_zero : ellipticRot3 0 = 1 := by
  ext i j; rw [ellipticRot3_def]; fin_cases i <;> fin_cases j <;> simp

/-- Group law `ellipticRot3 θ₁ * ellipticRot3 θ₂ = ellipticRot3 (θ₁ + θ₂)`. -/
theorem ellipticRot3_mul (θ₁ θ₂ : ℝ) :
    ellipticRot3 θ₁ * ellipticRot3 θ₂ = ellipticRot3 (θ₁ + θ₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, ellipticRot3_def, ellipticRot3_def,
    ellipticRot3_def]; fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- `ellipticRot3 θ` fixes the timelike `x₃`-axis vector `![0, 0, 1]`. -/
theorem ellipticRot3_fix_axis (θ : ℝ) : (ellipticRot3 θ).mulVec ![0, 0, 1] = ![0, 0, 1] := by
  ext i; rw [ellipticRot3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases i <;> simp

/-- `hyperbolicRot1 θ` lies in `O(2, 1)`. -/
theorem hyperbolicRot1_isLorentzOrthogonal (θ : ℝ) : IsLorentzOrthogonal (hyperbolicRot1 θ) := by
  rw [isLorentzOrthogonal_iff_matrix]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, hyperbolicRot1_def,
    minkowski3MetricMat_def, Matrix.diagonal_apply, minkowski3Sign_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, ↓reduceIte, mul_one,
      one_ne_zero, zero_ne_one, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_neg, neg_mul,
      neg_zero] <;>
    (first | (ring; done) | linear_combination Real.cosh_sq_sub_sinh_sq θ |
      linear_combination -Real.cosh_sq_sub_sinh_sq θ)

/-- `hyperbolicRot1 θ` has determinant `1`. -/
theorem hyperbolicRot1_det (θ : ℝ) : (hyperbolicRot1 θ).det = 1 := by
  rw [hyperbolicRot1_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination Real.cosh_sq_sub_sinh_sq θ

/-- `hyperbolicRot1 0 = 1`. -/
theorem hyperbolicRot1_zero : hyperbolicRot1 0 = 1 := by
  ext i j; rw [hyperbolicRot1_def]; fin_cases i <;> fin_cases j <;> simp

/-- Group law `hyperbolicRot1 θ₁ * hyperbolicRot1 θ₂ = hyperbolicRot1 (θ₁ + θ₂)`. -/
theorem hyperbolicRot1_mul (θ₁ θ₂ : ℝ) :
    hyperbolicRot1 θ₁ * hyperbolicRot1 θ₂ = hyperbolicRot1 (θ₁ + θ₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, hyperbolicRot1_def, hyperbolicRot1_def,
    hyperbolicRot1_def]
  fin_cases i <;> fin_cases j <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- `hyperbolicRot1 θ` fixes the spacelike `x₁`-axis vector `![1, 0, 0]`. -/
theorem hyperbolicRot1_fix_axis (θ : ℝ) : (hyperbolicRot1 θ).mulVec ![1, 0, 0] = ![1, 0, 0] := by
  ext i; rw [hyperbolicRot1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- `parabolicRotNull θ` lies in `O(2, 1)`. -/
theorem parabolicRotNull_isLorentzOrthogonal (θ : ℝ) :
    IsLorentzOrthogonal (parabolicRotNull θ) := by
  rw [isLorentzOrthogonal_iff_matrix]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, parabolicRotNull_def,
    minkowski3MetricMat_def, Matrix.diagonal_apply, minkowski3Sign_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `parabolicRotNull θ` has determinant `1`. -/
theorem parabolicRotNull_det (θ : ℝ) : (parabolicRotNull θ).det = 1 := by
  rw [parabolicRotNull_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- `parabolicRotNull 0 = 1`. -/
theorem parabolicRotNull_zero : parabolicRotNull 0 = 1 := by
  ext i j; rw [parabolicRotNull_def]; fin_cases i <;> fin_cases j <;> simp

/-- Group law `parabolicRotNull θ₁ * parabolicRotNull θ₂ = parabolicRotNull (θ₁ + θ₂)`. -/
theorem parabolicRotNull_mul (θ₁ θ₂ : ℝ) :
    parabolicRotNull θ₁ * parabolicRotNull θ₂ = parabolicRotNull (θ₁ + θ₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, parabolicRotNull_def, parabolicRotNull_def,
    parabolicRotNull_def]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `parabolicRotNull θ` fixes the lightlike `(1, 0, 1)`-axis vector `![1, 0, 1]`. -/
theorem parabolicRotNull_fix_axis (θ : ℝ) :
    (parabolicRotNull θ).mulVec ![1, 0, 1] = ![1, 0, 1] := by
  ext i; rw [parabolicRotNull_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Coordinate-free surface-of-revolution predicate on `I × J`: `X` is invariant along `v`-shifts
under a conjugate in `O(2, 1)` of `ellipticRot3`, `hyperbolicRot1`, or `parabolicRotNull` with
nonzero angular speed `spd ≠ 0` centered at `c₀`. -/
def IsSurfaceOfRevolutionOn (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ) : Prop :=
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ) (spd : ℝ)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
    IsLorentzOrthogonal Q ∧ spd ≠ 0 ∧
      (R = ellipticRot3 ∨ R = hyperbolicRot1 ∨ R = parabolicRotNull) ∧
      ∀ u ∈ I, ∀ v ∈ J, ∀ θ : ℝ, v + θ ∈ J →
        X (uvVec u (v + θ)) = (Q * R (spd * θ) * Q⁻¹).mulVec (X (uvVec u v) - c₀) + c₀

/-- Definitional unfolding of `IsSurfaceOfRevolutionOn`. -/
theorem isSurfaceOfRevolutionOn_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn X I J =
      (∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ) (spd : ℝ)
        (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
        IsLorentzOrthogonal Q ∧ spd ≠ 0 ∧
          (R = ellipticRot3 ∨ R = hyperbolicRot1 ∨ R = parabolicRotNull) ∧
          ∀ u ∈ I, ∀ v ∈ J, ∀ θ : ℝ, v + θ ∈ J →
            X (uvVec u (v + θ)) =
              (Q * R (spd * θ) * Q⁻¹).mulVec (X (uvVec u v) - c₀) + c₀) := by
  unfold IsSurfaceOfRevolutionOn; rfl

/-- `IsSurfaceOfRevolutionOn` depends only on the values of `X` on `rectDomain I J`. -/
theorem IsSurfaceOfRevolutionOn.congr {X Y : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    (hX : IsSurfaceOfRevolutionOn X I J) (hXY : ∀ p ∈ rectDomain I J, Y p = X p) :
    IsSurfaceOfRevolutionOn Y I J := by
  rw [isSurfaceOfRevolutionOn_def] at hX ⊢
  obtain ⟨Q, c₀, spd, R, hQ, hspd, hR, hact⟩ := hX
  exact ⟨Q, c₀, spd, R, hQ, hspd, hR, fun u hu v hv θ hvθ ↦ by
    rw [hXY (uvVec u (v + θ)) ⟨hu, hvθ⟩, hXY (uvVec u v) ⟨hu, hv⟩]; exact hact u hu v hv θ hvθ⟩

/-- Lorentzian rigid motions `p ↦ P *ᵥ X p + d` preserve `IsSurfaceOfRevolutionOn`. -/
theorem IsSurfaceOfRevolutionOn.rigidMotion {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    (hX : IsSurfaceOfRevolutionOn X I J) {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsLorentzOrthogonal P) (d : Fin 3 → ℝ) :
    IsSurfaceOfRevolutionOn (fun p ↦ P.mulVec (X p) + d) I J := by
  rw [isSurfaceOfRevolutionOn_def] at hX ⊢
  obtain ⟨Q, c₀, spd, R, hQ, hspd, hR, hact⟩ := hX
  have hinv : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ}, IsLorentzOrthogonal M → M * M⁻¹ = 1 := fun hM ↦
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hsq := hM.det_sq_eq_one; rw [h0] at hsq; norm_num at hsq)
  have hPQinv : (P * Q)⁻¹ = Q⁻¹ * P⁻¹ := Matrix.inv_eq_right_inv <| by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q⁻¹, hinv hQ, Matrix.one_mul, hinv hP]
  have hPinv_mul : P⁻¹ * P = 1 := mul_eq_one_comm.mp (hinv hP)
  refine ⟨P * Q, P.mulVec c₀ + d, spd, R, hP.mul hQ, hspd, hR, fun u hu v hv θ hvθ ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hPQinv, Matrix.mulVec_mulVec,
    hact u hu v hv θ hvθ, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  congr 2; simp only [Matrix.mul_assoc, hPinv_mul, Matrix.mul_one]

/-- Homothety scaling `p ↦ s • X p` preserves `IsSurfaceOfRevolutionOn`. -/
theorem IsSurfaceOfRevolutionOn.homothety {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    (hX : IsSurfaceOfRevolutionOn X I J) {s : ℝ} :
    IsSurfaceOfRevolutionOn (fun p ↦ s • X p) I J := by
  rw [isSurfaceOfRevolutionOn_def] at hX ⊢
  obtain ⟨Q, c₀, spd, R, hQ, hspd, hR, hact⟩ := hX
  exact ⟨Q, s • c₀, spd, R, hQ, hspd, hR, fun u hu v hv θ hvθ ↦ by
    rw [← smul_sub, Matrix.mulVec_smul, ← smul_add, ← hact u hu v hv θ hvθ]⟩

/-- Direct constructor for `IsSurfaceOfRevolutionOn` in standard coordinates (`Q = 1, c₀ = 0`). -/
theorem isSurfaceOfRevolutionOn_of_std {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {spd : ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hspd : spd ≠ 0)
    (hR : R = ellipticRot3 ∨ R = hyperbolicRot1 ∨ R = parabolicRotNull)
    (hact : ∀ u ∈ I, ∀ v ∈ J, ∀ θ : ℝ, v + θ ∈ J →
      X (uvVec u (v + θ)) = (R (spd * θ)).mulVec (X (uvVec u v))) :
    IsSurfaceOfRevolutionOn X I J := by
  rw [isSurfaceOfRevolutionOn_def]
  have h1inv : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  exact ⟨1, 0, spd, R, IsLorentzOrthogonal.one, hspd, hR, fun u hu v hv θ hvθ ↦ by
    simp only [Matrix.one_mul, h1inv, Matrix.mul_one, sub_zero, add_zero]
    exact hact u hu v hv θ hvθ⟩

/-- Compatibility with `SurfacesOfRevolution`: `revTimelikeAxis f` is a surface of revolution. -/
theorem revTimelikeAxis_isSurfaceOfRevolutionOn (f : ℝ → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (revTimelikeAxis f) I J :=
  isSurfaceOfRevolutionOn_of_std one_ne_zero (Or.inl rfl) fun u _ v _ θ _ ↦ by
    ext i; rw [one_mul, ellipticRot3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      revTimelikeAxis_apply, revTimelikeAxis_apply]
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Compatibility with `SurfacesOfRevolution`: `revSpacelikeAxisCosh f` is a surface of
revolution. -/
theorem revSpacelikeAxisCosh_isSurfaceOfRevolutionOn (f : ℝ → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (revSpacelikeAxisCosh f) I J :=
  isSurfaceOfRevolutionOn_of_std one_ne_zero (Or.inr (Or.inl rfl)) fun u _ v _ θ _ ↦ by
    ext i; rw [one_mul, hyperbolicRot1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      revSpacelikeAxisCosh_apply, revSpacelikeAxisCosh_apply]
    fin_cases i <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- Compatibility with `SurfacesOfRevolution`: `revSpacelikeAxisSinh f` is a surface of
revolution. -/
theorem revSpacelikeAxisSinh_isSurfaceOfRevolutionOn (f : ℝ → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (revSpacelikeAxisSinh f) I J :=
  isSurfaceOfRevolutionOn_of_std one_ne_zero (Or.inr (Or.inl rfl)) fun u _ v _ θ _ ↦ by
    ext i; rw [one_mul, hyperbolicRot1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      revSpacelikeAxisSinh_apply, revSpacelikeAxisSinh_apply]
    fin_cases i <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- Compatibility with `SurfacesOfRevolution`: `revLightlikeAxis f` is a surface of revolution. -/
theorem revLightlikeAxis_isSurfaceOfRevolutionOn (f : ℝ → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (revLightlikeAxis f) I J :=
  isSurfaceOfRevolutionOn_of_std one_ne_zero (Or.inr (Or.inr rfl)) fun u _ v _ θ _ ↦ by
    ext i; rw [one_mul, parabolicRotNull_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      revLightlikeAxis_apply, revLightlikeAxis_apply]
    fin_cases i <;> simp <;> ring

end RotationSubgroups

/-! ### 2. All Seven Explicit Untwisted ZMC Catenoid Models -/

section ModelHelpers

private lemma lorentzInner_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    lorentzInner ![a₀, a₁, a₂] ![b₀, b₁, b₂] = a₀ * b₀ + a₁ * b₁ - a₂ * b₂ := by
  rw [lorentzInner_apply]; simp

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ} (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun x ↦ ![f₀ x, f₁ x, f₂ x]) ![d₀, d₁, d₂] t :=
  hasDerivAt_pi.mpr fun k ↦ by fin_cases k <;> assumption

private lemma contDiffOn_vec3 {n : ℕ∞ω} {s : Set (Fin 2 → ℝ)} {f₀ f₁ f₂ : (Fin 2 → ℝ) → ℝ}
    (h₀ : ContDiffOn ℝ n f₀ s) (h₁ : ContDiffOn ℝ n f₁ s) (h₂ : ContDiffOn ℝ n f₂ s) :
    ContDiffOn ℝ n (fun p ↦ ![f₀ p, f₁ p, f₂ p]) s :=
  contDiffOn_pi.mpr fun k ↦ match k with | 0 => h₀ | 1 => h₁ | 2 => h₂

private lemma contDiff_exp_mul (c : ℝ) : ContDiff ℝ 3 (fun x : ℝ ↦ Real.exp (c * x)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_sinh_three : ContDiff ℝ 3 Real.sinh := by
  rw [show Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_cosh_three : ContDiff ℝ 3 Real.cosh := by
  rw [show Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma hasDerivAt_exp_cmul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp

private lemma hasDerivAt_cos_cmul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (c * x)) (-c * Real.sin (c * t)) t := by
  convert ((hasDerivAt_id' t).const_mul c).cos using 1; ring

private lemma hasDerivAt_sin_cmul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) (c * Real.cos (c * t)) t := by
  convert ((hasDerivAt_id' t).const_mul c).sin using 1; ring

private lemma firstFundForm_eq_of_partials {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    {v₀ v₁ : Fin 3 → ℝ} {r δ ε : ℝ} (hp0 : coordPartial 0 X p = v₀) (hp1 : coordPartial 1 X p = v₁)
    (h00 : lorentzInner v₀ v₀ = r ^ 2 * δ) (h01 : lorentzInner v₀ v₁ = 0)
    (h11 : lorentzInner v₁ v₁ = r ^ 2 * ε) :
    firstFundForm minkowski3Sign X p = r ^ 2 • Matrix.diagonal ![δ, ε] := by
  ext i j; rw [firstFundForm_apply, ← lorentzInner_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hp0, hp1, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero]
  exacts [h00, h01, by rw [lorentzInner_comm]; exact h01, h11]

private lemma secondFundForm_eq_of_partials {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    {w00 w01 w10 w11 : Fin 3 → ℝ} {δ ε : ℝ} (h00 : secondPartial 0 0 X p = w00)
    (h01 : secondPartial 0 1 X p = w01) (h10 : secondPartial 1 0 X p = w10)
    (h11 : secondPartial 1 1 X p = w11) (hi00 : lorentzInner w00 (N p) = δ)
    (hi01 : lorentzInner w01 (N p) = 0) (hi10 : lorentzInner w10 (N p) = 0)
    (hi11 : lorentzInner w11 (N p) = -ε) :
    secondFundForm minkowski3Sign X N p = Matrix.diagonal ![δ, -ε] := by
  ext i j; rw [secondFundForm_apply, ← lorentzInner_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h00, h01, h10, h11, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one,
      one_ne_zero]
  exacts [hi00, hi01, hi10, hi11]

private lemma hasTwistOn_zero_of_forms {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ : ℝ → ℝ} {δ ε : ℝ} (hrot : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, IsUnitNormalAt minkowski3Sign X N p)
    (hN2 : ContDiffOn ℝ 2 N (rectDomain I J))
    (hII : ∀ p ∈ rectDomain I J, secondFundForm minkowski3Sign X N p = Matrix.diagonal ![δ, -ε]) :
    HasTwistOn X N I J ρ δ ε (fun _ ↦ 0) (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) := by
  refine ⟨hrot, hN, hN2, contDiff_const, fun p hp ↦ ?_⟩
  rw [show shapeOp minkowski3Sign X N p =
      Matrix.diagonal ![1 / ρ (p 0) ^ 2, -(1 / ρ (p 0) ^ 2)] by
    rw [shapeOp_def, hrot.firstFundForm_inv hp, hII p hp, Matrix.smul_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, mul_neg, ← sq, hrot.delta_sq_eq_one,
        hrot.eps_sq_eq_one, mul_one, one_div]]
  split_ifs <;> simp only [neg_zero, rotMatrix_zero, hypRotMatrix_zero, Matrix.one_mul,
    Matrix.mul_one]

private lemma coordPartial_vec3_eq {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {i : Fin 2} {p : Fin 2 → ℝ}
    {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ : ℝ} (h₀ : HasDerivAt f₀ d₀ (p i))
    (h₁ : HasDerivAt f₁ d₁ (p i)) (h₂ : HasDerivAt f₂ d₂ (p i))
    (heq : ∀ t, X (Function.update p i t) = ![f₀ t, f₁ t, f₂ t]) :
    coordPartial i X p = ![d₀, d₁, d₂] :=
  ((hasDerivAt_vec3 h₀ h₁ h₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall heq)).coordPartial_eq

private lemma secondPartial_vec3_eq {X g : (Fin 2 → ℝ) → Fin 3 → ℝ} {i j : Fin 2} {p : Fin 2 → ℝ}
    {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ : ℝ} (hg : ∀ q, coordPartial j X q = g q)
    (h₀ : HasDerivAt f₀ d₀ (p i)) (h₁ : HasDerivAt f₁ d₁ (p i)) (h₂ : HasDerivAt f₂ d₂ (p i))
    (heq : ∀ t, g (Function.update p i t) = ![f₀ t, f₁ t, f₂ t]) :
    secondPartial i j X p = ![d₀, d₁, d₂] := by
  rw [secondPartial_def, show coordPartial j X = g from funext hg]
  exact coordPartial_vec3_eq h₀ h₁ h₂ heq

/-- Unified verification for elliptic-axis ZMC models `![f(u) cos(w v), f(u) sin(w v), u / w]`
(covering Models 1 and 7 with `δ ∈ {1, -1}`, `ε = 1`). -/
private lemma ellipticModel_hasTwistOn {f f' ρ : ℝ → ℝ} {w δ : ℝ} {I J : Set ℝ}
    (hw : w ≠ 0) (hδ : δ ^ 2 = 1) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hf3 : ContDiff ℝ 3 f) (hf'2 : ContDiff ℝ 2 f')
    (hdf : ∀ u, HasDerivAt f (f' u) u) (hdf' : ∀ u, HasDerivAt f' (δ * w ^ 2 * f u) u)
    (hode : ∀ u, f' u ^ 2 - 1 / w ^ 2 = δ * (w * f u) ^ 2)
    (hρ2 : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hρsq : ∀ u ∈ I, ρ u ^ 2 = (w * f u) ^ 2) :
    let X : (Fin 2 → ℝ) → Fin 3 → ℝ :=
      fun p ↦ ![f (p 0) * Real.cos (w * p 1), f (p 0) * Real.sin (w * p 1), p 0 / w]
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn X N I J ρ δ 1 (fun _ ↦ 0) (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0) := by
  intro X
  let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
    ![Real.cos (w * p 1) / (w ^ 2 * f (p 0)), Real.sin (w * p 1) / (w ^ 2 * f (p 0)),
      f' (p 0) / (w * f (p 0))]
  have hfne : ∀ u ∈ I, f u ≠ 0 := fun u hu h0 ↦
    pow_ne_zero 2 (hρpos u hu).ne' (by simpa [h0] using hρsq u hu)
  have hcos3 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.cos (w * p 1)) :=
    (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul (contDiff_fin2_proj 1))
  have hsin3 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.sin (w * p 1)) :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul (contDiff_fin2_proj 1))
  have hX3 : ContDiffOn ℝ 3 X (rectDomain I J) :=
    contDiffOn_vec3 ((hf3.comp (contDiff_fin2_proj 0)).mul hcos3).contDiffOn
      ((hf3.comp (contDiff_fin2_proj 0)).mul hsin3).contDiffOn
      ((contDiff_fin2_proj 0).div_const w).contDiffOn
  have hN2 : ContDiffOn ℝ 2 N (rectDomain I J) := by
    have hfp2 : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ f (p 0)) (rectDomain I J) :=
      ((hf3.comp (contDiff_fin2_proj 0)).of_le (by decide)).contDiffOn
    exact contDiffOn_vec3
      ((hcos3.of_le (by decide)).contDiffOn.div (contDiffOn_const.mul hfp2)
        fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hw) (hfne (p 0) hp.1))
      ((hsin3.of_le (by decide)).contDiffOn.div (contDiffOn_const.mul hfp2)
        fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hw) (hfne (p 0) hp.1))
      ((hf'2.comp (contDiff_fin2_proj 0)).contDiffOn.div (contDiffOn_const.mul hfp2)
        fun p hp ↦ mul_ne_zero hw (hfne (p 0) hp.1))
  have hpar0 : ∀ p, coordPartial 0 X p =
      ![f' (p 0) * Real.cos (w * p 1), f' (p 0) * Real.sin (w * p 1), 1 / w] := fun p ↦
    coordPartial_vec3_eq ((hdf (p 0)).mul_const _) ((hdf (p 0)).mul_const _)
      ((hasDerivAt_id' (p 0)).div_const w) fun t ↦ by ext k; fin_cases k <;> simp [X]
  have hpar1 : ∀ p, coordPartial 1 X p =
      ![-(w * f (p 0)) * Real.sin (w * p 1), (w * f (p 0)) * Real.cos (w * p 1), 0] := fun p ↦
    coordPartial_vec3_eq (((hasDerivAt_cos_cmul w (p 1)).const_mul (f (p 0))).congr_deriv (by ring))
      (((hasDerivAt_sin_cmul w (p 1)).const_mul (f (p 0))).congr_deriv (by ring))
      (hasDerivAt_const (p 1) (p 0 / w)) fun t ↦ by ext k; fin_cases k <;> simp [X]
  have hrot : IsIntrinsicRotationalOn X I J ρ δ 1 :=
    ⟨hI, hJ, hX3, hρ2, hρpos, hδ, by norm_num, by rintro ⟨_, h1⟩; norm_num at h1, fun p hp ↦ by
      have hcs := Real.cos_sq_add_sin_sq (w * p 1)
      refine firstFundForm_eq_of_partials (hpar0 p) (hpar1 p) ?_ (by rw [lorentzInner_vec3]; ring)
        (by rw [lorentzInner_vec3, hρsq (p 0) hp.1]; linear_combination (w * f (p 0)) ^ 2 * hcs)
      rw [lorentzInner_vec3, hρsq (p 0) hp.1, show (1 / w) * (1 / w) = 1 / w ^ 2 by field_simp [hw]]
      linear_combination f' (p 0) ^ 2 * hcs + hode (p 0)⟩
  have hNu : ∀ p ∈ rectDomain I J, IsUnitNormalAt minkowski3Sign X N p := fun p hp ↦ by
    have hfn := hfne (p 0) hp.1; have hcs := Real.cos_sq_add_sin_sq (w * p 1)
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← lorentzInner_def, show lorentzInner (N p) (N p) = -δ by
        rw [lorentzInner_vec3]
        have hode' : w ^ 2 * f' (p 0) ^ 2 - 1 = δ * w ^ 4 * f (p 0) ^ 2 := by
          have h := congrArg (w ^ 2 * ·) (hode (p 0)); field_simp [hw] at h ⊢; linarith
        field_simp [hw, hfn]; linear_combination hcs - hode', neg_sq]; exact hδ
    · rw [← lorentzInner_def]; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hpar0 p, lorentzInner_vec3]; field_simp [hw, hfn]; linear_combination f' (p 0) * hcs
      · rw [hpar1 p, lorentzInner_vec3]; ring
  have hII : ∀ p ∈ rectDomain I J, secondFundForm minkowski3Sign X N p =
      Matrix.diagonal ![δ, -1] := fun p hp ↦ by
    have hfn := hfne (p 0) hp.1; have hcs := Real.cos_sq_add_sin_sq (w * p 1)
    let cs := Real.cos (w * p 1); let sn := Real.sin (w * p 1)
    refine secondFundForm_eq_of_partials
      (secondPartial_vec3_eq hpar0 ((hdf' (p 0)).mul_const cs) ((hdf' (p 0)).mul_const sn)
        (hasDerivAt_const (p 0) (1 / w)) fun t ↦ by ext k; fin_cases k <;> simp [cs, sn])
      (secondPartial_vec3_eq hpar1 (((hdf (p 0)).const_mul w).neg.mul_const sn)
        (((hdf (p 0)).const_mul w).mul_const cs) (hasDerivAt_const (p 0) (0 : ℝ))
        fun t ↦ by ext k; fin_cases k <;> simp [cs, sn])
      (secondPartial_vec3_eq hpar0 ((hasDerivAt_cos_cmul w (p 1)).const_mul (f' (p 0)))
        ((hasDerivAt_sin_cmul w (p 1)).const_mul (f' (p 0))) (hasDerivAt_const (p 1) (1 / w))
        fun t ↦ by ext k; fin_cases k <;> simp)
      (secondPartial_vec3_eq hpar1 ((hasDerivAt_sin_cmul w (p 1)).const_mul (-(w * f (p 0))))
        ((hasDerivAt_cos_cmul w (p 1)).const_mul (w * f (p 0))) (hasDerivAt_const (p 1) (0 : ℝ))
        fun t ↦ by ext k; fin_cases k <;> simp)
      (by rw [lorentzInner_vec3]; field_simp [hw, hfn]; linear_combination δ * (w * f (p 0)) * hcs)
      (by rw [lorentzInner_vec3]; ring) (by rw [lorentzInner_vec3]; ring)
      (by rw [lorentzInner_vec3]; field_simp [hw, hfn]; linear_combination -(w * f (p 0)) * hcs)
  have htw := hasTwistOn_zero_of_forms hrot hNu hN2 hII
  exact ⟨N, htw, fun p hp ↦ by rw [htw.meanCurv_eq hp]; ring⟩

/-- Unified verification for hyperbolic-axis ZMC models `![u / w, f(u) c₁(w v), f(u) c₂(w v)]`
where `(c₁, c₂) = (sinh, cosh)` (`ε = 1`, Models 3 & 5) or `(cosh, sinh)` (`ε = -1`, Model 4). -/
private lemma hypModel_hasTwistOn {f f' c₁ c₂ ρ : ℝ → ℝ} {w δ ε : ℝ} {I J : Set ℝ}
    (hw : w ≠ 0) (hδ : δ ^ 2 = 1) (hε : ε ^ 2 = 1) (hne : ¬(δ = -1 ∧ ε = -1))
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hf3 : ContDiff ℝ 3 f) (hf'2 : ContDiff ℝ 2 f')
    (hc13 : ContDiff ℝ 3 c₁) (hc23 : ContDiff ℝ 3 c₂)
    (hdf : ∀ u, HasDerivAt f (f' u) u) (hdf' : ∀ u, HasDerivAt f' (-(δ * ε) * w ^ 2 * f u) u)
    (hdc1 : ∀ t, HasDerivAt c₁ (c₂ t) t) (hdc2 : ∀ t, HasDerivAt c₂ (c₁ t) t)
    (hc12 : ∀ t, c₁ t ^ 2 - c₂ t ^ 2 = -ε)
    (hode : ∀ u, 1 / w ^ 2 - ε * f' u ^ 2 = δ * (w * f u) ^ 2)
    (hρ2 : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hρsq : ∀ u ∈ I, ρ u ^ 2 = (w * f u) ^ 2) :
    let X : (Fin 2 → ℝ) → Fin 3 → ℝ :=
      fun p ↦ ![p 0 / w, f (p 0) * c₁ (w * p 1), f (p 0) * c₂ (w * p 1)]
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn X N I J ρ δ ε (fun _ ↦ 0) (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0) := by
  intro X
  let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
    ![ε * f' (p 0) / (w * f (p 0)), c₁ (w * p 1) / (w ^ 2 * f (p 0)),
      c₂ (w * p 1) / (w ^ 2 * f (p 0))]
  have hfne : ∀ u ∈ I, f u ≠ 0 := fun u hu h0 ↦
    pow_ne_zero 2 (hρpos u hu).ne' (by simpa [h0] using hρsq u hu)
  have hc1p : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ c₁ (w * p 1)) :=
    hc13.comp (contDiff_const.mul (contDiff_fin2_proj 1))
  have hc2p : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ c₂ (w * p 1)) :=
    hc23.comp (contDiff_const.mul (contDiff_fin2_proj 1))
  have hX3 : ContDiffOn ℝ 3 X (rectDomain I J) :=
    contDiffOn_vec3 ((contDiff_fin2_proj 0).div_const w).contDiffOn
      ((hf3.comp (contDiff_fin2_proj 0)).mul hc1p).contDiffOn
      ((hf3.comp (contDiff_fin2_proj 0)).mul hc2p).contDiffOn
  have hN2 : ContDiffOn ℝ 2 N (rectDomain I J) := by
    have hfp2 : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ f (p 0)) (rectDomain I J) :=
      ((hf3.comp (contDiff_fin2_proj 0)).of_le (by decide)).contDiffOn
    exact contDiffOn_vec3
      ((contDiffOn_const.mul (hf'2.comp (contDiff_fin2_proj 0)).contDiffOn).div
        (contDiffOn_const.mul hfp2) fun p hp ↦ mul_ne_zero hw (hfne (p 0) hp.1))
      ((hc1p.of_le (by decide)).contDiffOn.div (contDiffOn_const.mul hfp2)
        fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hw) (hfne (p 0) hp.1))
      ((hc2p.of_le (by decide)).contDiffOn.div (contDiffOn_const.mul hfp2)
        fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hw) (hfne (p 0) hp.1))
  have hdc1w : ∀ t, HasDerivAt (fun x ↦ c₁ (w * x)) (w * c₂ (w * t)) t := fun t ↦
    ((hdc1 (w * t)).comp t ((hasDerivAt_id' t).const_mul w)).congr_deriv (by ring)
  have hdc2w : ∀ t, HasDerivAt (fun x ↦ c₂ (w * x)) (w * c₁ (w * t)) t := fun t ↦
    ((hdc2 (w * t)).comp t ((hasDerivAt_id' t).const_mul w)).congr_deriv (by ring)
  have hpar0 : ∀ p, coordPartial 0 X p =
      ![1 / w, f' (p 0) * c₁ (w * p 1), f' (p 0) * c₂ (w * p 1)] := fun p ↦
    coordPartial_vec3_eq ((hasDerivAt_id' (p 0)).div_const w) ((hdf (p 0)).mul_const _)
      ((hdf (p 0)).mul_const _) fun t ↦ by ext k; fin_cases k <;> simp [X]
  have hpar1 : ∀ p, coordPartial 1 X p =
      ![0, (w * f (p 0)) * c₂ (w * p 1), (w * f (p 0)) * c₁ (w * p 1)] := fun p ↦
    coordPartial_vec3_eq (hasDerivAt_const (p 1) (p 0 / w))
      (((hdc1w (p 1)).const_mul (f (p 0))).congr_deriv (by ring))
      (((hdc2w (p 1)).const_mul (f (p 0))).congr_deriv (by ring))
      fun t ↦ by ext k; fin_cases k <;> simp [X]
  have hrot : IsIntrinsicRotationalOn X I J ρ δ ε :=
    ⟨hI, hJ, hX3, hρ2, hρpos, hδ, hε, hne, fun p hp ↦ by
      have hc := hc12 (w * p 1)
      refine firstFundForm_eq_of_partials (hpar0 p) (hpar1 p) ?_ (by rw [lorentzInner_vec3]; ring)
        (by rw [lorentzInner_vec3, hρsq (p 0) hp.1]; linear_combination -((w * f (p 0)) ^ 2 * hc))
      rw [lorentzInner_vec3, hρsq (p 0) hp.1, show (1 / w) * (1 / w) = 1 / w ^ 2 by field_simp [hw]]
      linear_combination f' (p 0) ^ 2 * hc + hode (p 0)⟩
  have hNu : ∀ p ∈ rectDomain I J, IsUnitNormalAt minkowski3Sign X N p := fun p hp ↦ by
    have hfn := hfne (p 0) hp.1; have hc := hc12 (w * p 1)
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← lorentzInner_def, show lorentzInner (N p) (N p) = -(δ * ε) by
        rw [lorentzInner_vec3]
        have hode' : 1 - ε * w ^ 2 * f' (p 0) ^ 2 = δ * w ^ 4 * f (p 0) ^ 2 := by
          have h := congrArg (w ^ 2 * ·) (hode (p 0)); field_simp [hw] at h ⊢; linarith
        field_simp [hw, hfn]; linear_combination hc - ε * hode', neg_sq, mul_pow, hδ, hε, one_mul]
    · rw [← lorentzInner_def]; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hpar0 p, lorentzInner_vec3]; field_simp [hw, hfn]; linear_combination f' (p 0) * hc
      · rw [hpar1 p, lorentzInner_vec3]; ring
  have hII : ∀ p ∈ rectDomain I J, secondFundForm minkowski3Sign X N p =
      Matrix.diagonal ![δ, -ε] := fun p hp ↦ by
    have hfn := hfne (p 0) hp.1; have hc := hc12 (w * p 1)
    let a₁ := c₁ (w * p 1); let a₂ := c₂ (w * p 1)
    refine secondFundForm_eq_of_partials
      (secondPartial_vec3_eq hpar0 (hasDerivAt_const (p 0) (1 / w))
        ((hdf' (p 0)).mul_const a₁) ((hdf' (p 0)).mul_const a₂)
        fun t ↦ by ext k; fin_cases k <;> simp [a₁, a₂])
      (secondPartial_vec3_eq hpar1 (hasDerivAt_const (p 0) (0 : ℝ))
        (((hdf (p 0)).const_mul w).mul_const a₂) (((hdf (p 0)).const_mul w).mul_const a₁)
        fun t ↦ by ext k; fin_cases k <;> simp [a₁, a₂])
      (secondPartial_vec3_eq hpar0 (hasDerivAt_const (p 1) (1 / w))
        ((hdc1w (p 1)).const_mul (f' (p 0))) ((hdc2w (p 1)).const_mul (f' (p 0)))
        fun t ↦ by ext k; fin_cases k <;> simp)
      (secondPartial_vec3_eq hpar1 (hasDerivAt_const (p 1) (0 : ℝ))
        ((hdc2w (p 1)).const_mul (w * f (p 0))) ((hdc1w (p 1)).const_mul (w * f (p 0)))
        fun t ↦ by ext k; fin_cases k <;> simp)
      (by rw [lorentzInner_vec3]; field_simp [hw, hfn]
          linear_combination -(δ * ε) * (w * f (p 0)) * hc + δ * (w * f (p 0)) * hε)
      (by rw [lorentzInner_vec3]; ring) (by rw [lorentzInner_vec3]; ring)
      (by rw [lorentzInner_vec3]; field_simp [hw, hfn]; linear_combination (w * f (p 0)) * hc)
  have htw := hasTwistOn_zero_of_forms hrot hNu hN2 hII
  exact ⟨N, htw, fun p hp ↦ by rw [htw.meanCurv_eq hp]; ring⟩

/-- Unified verification for lightlike-axis parabolic ZMC models (Models 2 and 6 with
`δ ∈ {1, -1}`, `ε = 1`, `s² = 1`, and `r(u) = s u + c₀ > 0`). -/
private lemma parabolicModel_hasTwistOn {s c₀ δ : ℝ} {I J : Set ℝ}
    (hs : s ^ 2 = 1) (hδ : δ ^ 2 = 1) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hrpos : ∀ u ∈ I, 0 < s * u + c₀) :
    let X : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
      let r := s * p 0 + c₀
      ![δ * (1 / 6) * r ^ 3 + (1 / 2) * r * (1 - p 1 ^ 2), -r * p 1,
        δ * (1 / 6) * r ^ 3 - (1 / 2) * r * (1 + p 1 ^ 2)]
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn X N I J (fun u ↦ s * u + c₀) δ 1 (fun _ ↦ 0)
        (fun u ↦ 1 / (s * u + c₀) ^ 2) (fun u ↦ -(1 / (s * u + c₀) ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0) := by
  intro X
  let r : ℝ → ℝ := fun u ↦ s * u + c₀
  let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
    ![(1 - δ * r (p 0) ^ 2 - p 1 ^ 2) / (2 * r (p 0)), -p 1 / r (p 0),
      -(1 + δ * r (p 0) ^ 2 + p 1 ^ 2) / (2 * r (p 0))]
  have hp1 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ p 1) := contDiff_fin2_proj 1
  have hrp : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ r (p 0)) :=
    (contDiff_const.mul (contDiff_fin2_proj 0)).add contDiff_const
  have hX3 : ContDiffOn ℝ 3 X (rectDomain I J) :=
    contDiffOn_vec3
      (((contDiff_const.mul (hrp.pow 3)).add
        ((contDiff_const.mul hrp).mul (contDiff_const.sub (hp1.pow 2))))).contDiffOn
      (hrp.neg.mul hp1).contDiffOn
      (((contDiff_const.mul (hrp.pow 3)).sub
        ((contDiff_const.mul hrp).mul (contDiff_const.add (hp1.pow 2))))).contDiffOn
  have hN2 : ContDiffOn ℝ 2 N (rectDomain I J) := by
    have hr2 : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ r (p 0)) (rectDomain I J) :=
      (hrp.of_le (by decide)).contDiffOn
    have hp12 : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ p 1) (rectDomain I J) :=
      (hp1.of_le (by decide)).contDiffOn
    have h2r : ∀ p ∈ rectDomain I J, 2 * r (p 0) ≠ 0 := fun p hp ↦
      mul_ne_zero two_ne_zero (hrpos (p 0) hp.1).ne'
    exact contDiffOn_vec3
      (((contDiffOn_const.sub (contDiffOn_const.mul (hr2.pow 2))).sub (hp12.pow 2)).div
        (contDiffOn_const.mul hr2) h2r)
      (hp12.neg.div hr2 fun p hp ↦ (hrpos (p 0) hp.1).ne')
      ((((contDiffOn_const.add (contDiffOn_const.mul (hr2.pow 2))).add (hp12.pow 2)).neg).div
        (contDiffOn_const.mul hr2) h2r)
  have hdr : ∀ u : ℝ, HasDerivAt r s u := fun u ↦ by
    simpa [r] using ((hasDerivAt_id' u).const_mul s).add_const c₀
  have hpar0 : ∀ p, coordPartial 0 X p =
      ![s * (δ * r (p 0) ^ 2 / 2 + (1 - p 1 ^ 2) / 2), -s * p 1,
        s * (δ * r (p 0) ^ 2 / 2 - (1 + p 1 ^ 2) / 2)] := fun p ↦
    coordPartial_vec3_eq
      (((((hdr (p 0)).pow 3).const_mul (δ * (1 / 6))).add
        (((hdr (p 0)).const_mul (1 / 2)).mul_const (1 - p 1 ^ 2))).congr_deriv (by ring))
      ((hdr (p 0)).neg.mul_const _)
      (((((hdr (p 0)).pow 3).const_mul (δ * (1 / 6))).sub
        (((hdr (p 0)).const_mul (1 / 2)).mul_const (1 + p 1 ^ 2))).congr_deriv (by ring))
      fun t ↦ by ext k; fin_cases k <;> simp [X, r]
  have hpar1 : ∀ p, coordPartial 1 X p = ![-r (p 0) * p 1, -r (p 0), -r (p 0) * p 1] := fun p ↦
    coordPartial_vec3_eq
      (((hasDerivAt_const (p 1) (δ * (1 / 6) * r (p 0) ^ 3)).add
        (((hasDerivAt_const (p 1) (1 : ℝ)).sub (hasDerivAt_pow 2 (p 1))).const_mul
          ((1 / 2) * r (p 0)))).congr_deriv (by ring))
      (((hasDerivAt_id' (p 1)).const_mul (-r (p 0))).congr_deriv (by ring))
      (((hasDerivAt_const (p 1) (δ * (1 / 6) * r (p 0) ^ 3)).sub
        (((hasDerivAt_const (p 1) (1 : ℝ)).add (hasDerivAt_pow 2 (p 1))).const_mul
          ((1 / 2) * r (p 0)))).congr_deriv (by ring))
      fun t ↦ by ext k; fin_cases k <;> simp [X, r]
  have hrot : IsIntrinsicRotationalOn X I J r δ 1 :=
    ⟨hI, hJ, hX3, ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn, hrpos,
      hδ, by norm_num, by rintro ⟨_, h1⟩; norm_num at h1, fun p _ ↦
      firstFundForm_eq_of_partials (hpar0 p) (hpar1 p)
        (by rw [lorentzInner_vec3]; linear_combination δ * r (p 0) ^ 2 * hs)
        (by rw [lorentzInner_vec3]; ring) (by rw [lorentzInner_vec3]; ring)⟩
  have hNu : ∀ p ∈ rectDomain I J, IsUnitNormalAt minkowski3Sign X N p := fun p hp ↦ by
    have hrne : r (p 0) ≠ 0 := (hrpos (p 0) hp.1).ne'
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← lorentzInner_def, show lorentzInner (N p) (N p) = -δ by
        rw [lorentzInner_vec3]; field_simp [hrne]; ring, neg_sq]; exact hδ
    · rw [← lorentzInner_def]; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hpar0 p, lorentzInner_vec3]; field_simp [hrne]; ring
      · rw [hpar1 p, lorentzInner_vec3]; field_simp [hrne]; ring
  have hII : ∀ p ∈ rectDomain I J, secondFundForm minkowski3Sign X N p =
      Matrix.diagonal ![δ, -1] := fun p hp ↦ by
    have hrne : r (p 0) ≠ 0 := (hrpos (p 0) hp.1).ne'
    let a := (1 - p 1 ^ 2) / 2; let b := (1 + p 1 ^ 2) / 2; let c := δ * r (p 0) ^ 2 / 2
    refine secondFundForm_eq_of_partials
      (secondPartial_vec3_eq hpar0
        ((((((hdr (p 0)).pow 2).const_mul δ).div_const 2).add_const a).const_mul s)
        (hasDerivAt_const (p 0) (-s * p 1))
        ((((((hdr (p 0)).pow 2).const_mul δ).div_const 2).sub_const b).const_mul s)
        fun t ↦ by ext k; fin_cases k <;> simp [a, b])
      (secondPartial_vec3_eq hpar1 ((hdr (p 0)).neg.mul_const (p 1)) (hdr (p 0)).neg
        ((hdr (p 0)).neg.mul_const (p 1)) fun t ↦ by ext k; fin_cases k <;> simp)
      (secondPartial_vec3_eq hpar0
        (((hasDerivAt_const (p 1) c).add
          (((hasDerivAt_const (p 1) 1).sub (hasDerivAt_pow 2 (p 1))).div_const 2)).const_mul s)
        ((hasDerivAt_id' (p 1)).const_mul (-s))
        (((hasDerivAt_const (p 1) c).sub
          (((hasDerivAt_const (p 1) 1).add (hasDerivAt_pow 2 (p 1))).div_const 2)).const_mul s)
        fun t ↦ by ext k; fin_cases k <;> simp [c])
      (secondPartial_vec3_eq hpar1 ((hasDerivAt_id' (p 1)).const_mul (-r (p 0)))
        (hasDerivAt_const (p 1) (-r (p 0))) ((hasDerivAt_id' (p 1)).const_mul (-r (p 0)))
        fun t ↦ by ext k; fin_cases k <;> simp)
      (by rw [lorentzInner_vec3]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
          field_simp [hrne]; linear_combination 2 * δ * r (p 0) * hs)
      (by rw [lorentzInner_vec3]; field_simp [hrne]; ring)
      (by rw [lorentzInner_vec3]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
          field_simp [hrne]; ring)
      (by rw [lorentzInner_vec3]; field_simp [hrne]; ring)
  have htw := hasTwistOn_zero_of_forms hrot hNu hN2 hII
  exact ⟨N, htw, fun p hp ↦ by rw [htw.meanCurv_eq hp]; ring⟩

end ModelHelpers

section ExplicitModels

private lemma expSigned_ode_data {A B sg : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) + sg * A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2)
    let f' : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) - sg * A⁻¹ * Real.exp (-B * u)) / (2 * B)
    ContDiff ℝ 3 f ∧ ContDiff ℝ 2 f' ∧ (∀ u, HasDerivAt f (f' u) u) ∧
      (∀ u, HasDerivAt f' (B ^ 2 * f u) u) ∧ ∀ u, f' u ^ 2 + sg / B ^ 2 = (B * f u) ^ 2 := by
  intro f f'
  refine ⟨((contDiff_const.mul (contDiff_exp_mul B)).add
      (contDiff_const.mul (contDiff_exp_mul (-B)))).div_const (2 * B ^ 2),
    (((contDiff_const.mul (contDiff_exp_mul B)).sub
      (contDiff_const.mul (contDiff_exp_mul (-B)))).div_const (2 * B)).of_le (by decide),
    fun u ↦ by
      convert (((hasDerivAt_exp_cmul B u).const_mul A).add
        ((hasDerivAt_exp_cmul (-B) u).const_mul (sg * A⁻¹))).div_const (2 * B ^ 2) using 1
      dsimp [f']; field_simp [hA, hB]; ring,
    fun u ↦ by
      convert (((hasDerivAt_exp_cmul B u).const_mul A).sub
        ((hasDerivAt_exp_cmul (-B) u).const_mul (sg * A⁻¹))).div_const (2 * B) using 1
      dsimp [f]; field_simp [hA, hB]; ring,
    fun u ↦ by
      have hexp : Real.exp (B * u) * Real.exp (-B * u) = 1 := by rw [← Real.exp_add]; simp
      set S := A * Real.exp (B * u) + sg * A⁻¹ * Real.exp (-B * u)
      set D := A * Real.exp (B * u) - sg * A⁻¹ * Real.exp (-B * u)
      change (D / (2 * B)) ^ 2 + sg / B ^ 2 = (B * (S / (2 * B ^ 2))) ^ 2; field_simp [hB]
      calc D ^ 2 + 2 ^ 2 * sg
          = D ^ 2 + 4 * sg * (A * A⁻¹) * (Real.exp (B * u) * Real.exp (-B * u)) := by
            rw [mul_inv_cancel₀ hA, hexp]; ring
        _ = S ^ 2 := by dsimp [S, D]; ring⟩

private lemma expDiff_ode_data {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2)
    let f' : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B)
    ContDiff ℝ 3 f ∧ ContDiff ℝ 2 f' ∧ (∀ u, HasDerivAt f (f' u) u) ∧
      (∀ u, HasDerivAt f' (B ^ 2 * f u) u) ∧ ∀ u, f' u ^ 2 - 1 / B ^ 2 = (B * f u) ^ 2 := by
  simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_div] using
    expSigned_ode_data (sg := -1) hA hB

private lemma cosModel_ode_data {μ φ : ℝ} (hμ : μ ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ Real.cos (μ * u - φ) / μ ^ 2
    let f' : ℝ → ℝ := fun u ↦ -Real.sin (μ * u - φ) / μ
    ContDiff ℝ 3 f ∧ ContDiff ℝ 2 f' ∧ ContDiff ℝ 2 (fun u ↦ Real.cos (μ * u - φ) / μ) ∧
      (∀ u, HasDerivAt f (f' u) u) ∧ (∀ u, HasDerivAt f' (-μ ^ 2 * f u) u) ∧
      ∀ u, 1 / μ ^ 2 - f' u ^ 2 = (μ * f u) ^ 2 := by
  intro f f'
  have hlin : ContDiff ℝ 3 (fun u : ℝ ↦ μ * u - φ) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨((Real.contDiff_cos.of_le le_top).comp hlin).div_const (μ ^ 2),
    (((Real.contDiff_sin.of_le le_top).comp hlin).neg.div_const μ).of_le (by decide),
    (((Real.contDiff_cos.of_le le_top).comp hlin).div_const μ).of_le (by decide),
    fun u ↦ by
      convert ((((hasDerivAt_id' u).const_mul μ).sub_const φ).cos).div_const (μ ^ 2) using 1
      dsimp [f']; field_simp [hμ],
    fun u ↦ by
      convert (((((hasDerivAt_id' u).const_mul μ).sub_const φ).sin).neg).div_const μ using 1
      dsimp [f]; field_simp [hμ],
    fun u ↦ by
      dsimp [f, f']; field_simp [hμ]; linear_combination -Real.cos_sq_add_sin_sq (μ * u - φ)⟩

private lemma isRev_elliptic_std {f : ℝ → ℝ} {w : ℝ} (hw : w ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn
      (fun p ↦ ![f (p 0) * Real.cos (w * p 1), f (p 0) * Real.sin (w * p 1), p 0 / w]) I J :=
  isSurfaceOfRevolutionOn_of_std hw (Or.inl rfl) fun u _ v _ θ _ ↦ by
    ext i; rw [ellipticRot3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uvVec_zero, uvVec_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, show w * (v + θ) = w * v + w * θ by ring,
      Real.cos_add, Real.sin_add] <;> ring

private lemma isRev_hyp_std {f : ℝ → ℝ} {w : ℝ} (hw : w ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn
      (fun p ↦ ![p 0 / w, f (p 0) * Real.sinh (w * p 1), f (p 0) * Real.cosh (w * p 1)]) I J :=
  isSurfaceOfRevolutionOn_of_std hw (Or.inr (Or.inl rfl)) fun u _ v _ θ _ ↦ by
    ext i; rw [hyperbolicRot1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uvVec_zero, uvVec_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, show w * (v + θ) = w * v + w * θ by ring,
      Real.cosh_add, Real.sinh_add] <;> ring

private lemma isRev_parabolic_std (f g : ℝ → ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (fun p ↦ revLightlikeAxis f (uvVec (g (p 0)) (p 1))) I J :=
  isSurfaceOfRevolutionOn_of_std one_ne_zero (Or.inr (Or.inr rfl)) fun u _ v _ θ _ ↦ by
    ext i; rw [one_mul, parabolicRotNull_def, revLightlikeAxis_apply, revLightlikeAxis_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring

/-! #### Model 1: Spacelike Elliptic Catenoid (`δ = 1, ε = 1, C > 0`, `\eqref{untwisted}`) -/

/-- Spacelike elliptic catenoid `\eqref{untwisted}` (Section 3.3, lines 934–938). -/
noncomputable def untwistedEllipticCatenoid (A B : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.cos (B * p 1),
    (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.sin (B * p 1),
    p 0 / B]

/-- Definitional unfolding of `untwistedEllipticCatenoid`. -/
theorem untwistedEllipticCatenoid_def (A B : ℝ) (p : Fin 2 → ℝ) :
    untwistedEllipticCatenoid A B p =
      ![(A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.cos (B * p 1),
        (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.sin (B * p 1),
        p 0 / B] := by unfold untwistedEllipticCatenoid; rfl

/-- Base curve `c(u) = X(u, 0)` of `untwistedEllipticCatenoid` matches line 931. -/
theorem untwistedEllipticCatenoid_baseCurve (A B u : ℝ) :
    untwistedEllipticCatenoid A B (uvVec u 0) =
      ![(A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2), 0, u / B] := by
  ext k; rw [untwistedEllipticCatenoid_def]; fin_cases k <;> simp

/-- Exact rotational symmetry of `untwistedEllipticCatenoid` with angular speed `B`. -/
theorem untwistedEllipticCatenoid_rot (A B u v θ : ℝ) :
    (ellipticRot3 (B * θ)).mulVec (untwistedEllipticCatenoid A B (uvVec u v)) =
      untwistedEllipticCatenoid A B (uvVec u (v + θ)) := by
  ext i; rw [ellipticRot3_def, untwistedEllipticCatenoid_def, untwistedEllipticCatenoid_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uvVec_zero, uvVec_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, show B * (v + θ) = B * v + B * θ by ring,
    Real.cos_add, Real.sin_add] <;> ring

/-- `untwistedEllipticCatenoid A B` is a surface of revolution whenever `B ≠ 0`. -/
theorem untwistedEllipticCatenoid_isSurfaceOfRevolutionOn {A B : ℝ} (hB : B ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedEllipticCatenoid A B) I J :=
  isSurfaceOfRevolutionOn_of_std hB (Or.inl rfl) fun u _ v _ θ _ ↦
    (untwistedEllipticCatenoid_rot A B u v θ).symm

/-- Explicit first fundamental form of `untwistedEllipticCatenoid A B` on all of `ℝ²`. -/
theorem untwistedEllipticCatenoid_firstFundForm {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (p : Fin 2 → ℝ) :
    firstFundForm minkowski3Sign (untwistedEllipticCatenoid A B) p =
      ((A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B)) ^ 2 •
        Matrix.diagonal ![1, 1] := by
  obtain ⟨_, _, hdf, _, hode⟩ := expDiff_ode_data hA hB
  let f : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2)
  let f' : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B)
  have hBf : B * f (p 0) = (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B) := by
    dsimp [f]; field_simp [hA, hB]
  have hcs := Real.cos_sq_add_sin_sq (B * p 1)
  refine firstFundForm_eq_of_partials
    (coordPartial_vec3_eq ((hdf (p 0)).mul_const (Real.cos (B * p 1)))
      ((hdf (p 0)).mul_const (Real.sin (B * p 1))) ((hasDerivAt_id' (p 0)).div_const B)
      fun t ↦ by ext k; rw [untwistedEllipticCatenoid_def]; fin_cases k <;> simp)
    (coordPartial_vec3_eq ((hasDerivAt_cos_cmul B (p 1)).const_mul (f (p 0)))
      ((hasDerivAt_sin_cmul B (p 1)).const_mul (f (p 0))) (hasDerivAt_const (p 1) (p 0 / B))
      fun t ↦ by ext k; rw [untwistedEllipticCatenoid_def]; fin_cases k <;> simp [f])
    ?_ (by rw [lorentzInner_vec3]; ring)
    (by rw [lorentzInner_vec3, ← hBf]; linear_combination (B * f (p 0)) ^ 2 * hcs)
  rw [lorentzInner_vec3, ← hBf, show (1 / B) * (1 / B) = 1 / B ^ 2 by field_simp [hB]]
  linear_combination f' (p 0) ^ 2 * hcs + hode (p 0)

/-- Model 1 (`δ = 1, ε = 1`, `C > 0`): `untwistedEllipticCatenoid A B` has twist `0` and `H = 0`. -/
theorem untwistedEllipticCatenoid_hasTwistOn {A B : ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ2 : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hρsq : ∀ u ∈ I,
      ρ u ^ 2 = ((A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B)) ^ 2) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedEllipticCatenoid A B) N I J ρ 1 1 (fun _ ↦ 0)
        (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedEllipticCatenoid A B) N p = 0) := by
  obtain ⟨hf3, hf'2, hdf, hdf', hode⟩ := expDiff_ode_data hA hB
  let f : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2)
  rw [show untwistedEllipticCatenoid A B =
      fun p ↦ ![f (p 0) * Real.cos (B * p 1), f (p 0) * Real.sin (B * p 1), p 0 / B] from
    funext fun p ↦ untwistedEllipticCatenoid_def A B p]
  exact ellipticModel_hasTwistOn hB (by norm_num) hI hJ hf3 hf'2 hdf
    (fun u ↦ by dsimp [f]; convert hdf' u using 1; ring)
    (fun u ↦ by dsimp [f]; linarith [hode u]) hρ2 hρpos
    (fun u hu ↦ by rw [hρsq u hu]; dsimp [f]; field_simp [hA, hB])

/-! #### Model 2: Spacelike Parabolic Catenoid (`δ = 1, ε = 1, C = 0`) -/

/-- Spacelike parabolic catenoid (`δ = 1, ε = 1`, `C = 0` branch). -/
noncomputable def untwistedSpacelikeParabolic (s c₀ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r := s * p 0 + c₀
  ![(1 / 6) * r ^ 3 + (1 / 2) * r * (1 - p 1 ^ 2), -r * p 1,
    (1 / 6) * r ^ 3 - (1 / 2) * r * (1 + p 1 ^ 2)]

/-- Definitional unfolding of `untwistedSpacelikeParabolic`. -/
theorem untwistedSpacelikeParabolic_def (s c₀ : ℝ) (p : Fin 2 → ℝ) :
    untwistedSpacelikeParabolic s c₀ p =
      ![(1 / 6) * (s * p 0 + c₀) ^ 3 + (1 / 2) * (s * p 0 + c₀) * (1 - p 1 ^ 2),
        -(s * p 0 + c₀) * p 1,
        (1 / 6) * (s * p 0 + c₀) ^ 3 - (1 / 2) * (s * p 0 + c₀) * (1 + p 1 ^ 2)] := by
  unfold untwistedSpacelikeParabolic; rfl

/-- `untwistedSpacelikeParabolic` matches `revLightlikeAxis (fun t ↦ (4 / 3) * t ^ 3)`. -/
theorem untwistedSpacelikeParabolic_eq_revLightlikeAxis (s c₀ : ℝ) (p : Fin 2 → ℝ) :
    untwistedSpacelikeParabolic s c₀ p =
      revLightlikeAxis (fun t ↦ (4 / 3) * t ^ 3) (uvVec ((s * p 0 + c₀) / 2) (p 1)) := by
  ext k; rw [untwistedSpacelikeParabolic_def, revLightlikeAxis_apply]; fin_cases k <;> simp <;> ring

/-- `untwistedSpacelikeParabolic s c₀` is a surface of revolution about the lightlike axis. -/
theorem untwistedSpacelikeParabolic_isSurfaceOfRevolutionOn (s c₀ : ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedSpacelikeParabolic s c₀) I J :=
  (isRev_parabolic_std (fun t ↦ (4 / 3) * t ^ 3) (fun u ↦ (s * u + c₀) / 2) I J).congr fun p _ ↦
    untwistedSpacelikeParabolic_eq_revLightlikeAxis s c₀ p

/-- Model 2 (`δ = 1, ε = 1, C = 0`): `untwistedSpacelikeParabolic s c₀` has twist `0`, `H = 0`. -/
theorem untwistedSpacelikeParabolic_hasTwistOn {s c₀ : ℝ} {I J : Set ℝ}
    (hs : s ^ 2 = 1) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hrpos : ∀ u ∈ I, 0 < s * u + c₀) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedSpacelikeParabolic s c₀) N I J (fun u ↦ s * u + c₀) 1 1 (fun _ ↦ 0)
        (fun u ↦ 1 / (s * u + c₀) ^ 2) (fun u ↦ -(1 / (s * u + c₀) ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedSpacelikeParabolic s c₀) N p = 0 := by
  rw [show untwistedSpacelikeParabolic s c₀ = fun p ↦ let r := s * p 0 + c₀
      ![(1 : ℝ) * (1 / 6) * r ^ 3 + (1 / 2) * r * (1 - p 1 ^ 2), -r * p 1,
        (1 : ℝ) * (1 / 6) * r ^ 3 - (1 / 2) * r * (1 + p 1 ^ 2)] from
    funext fun p ↦ by rw [untwistedSpacelikeParabolic_def]; simp]
  exact parabolicModel_hasTwistOn hs (by norm_num) hI hJ hrpos

/-! #### Model 3: Spacelike Hyperbolic Catenoid (`δ = 1, ε = 1, C < 0`) -/

/-- Spacelike hyperbolic catenoid (`δ = 1, ε = 1`, `C < 0` branch). -/
noncomputable def untwistedSpacelikeHyperbolic (μ φ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 / μ, Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.sinh (μ * p 1),
    Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.cosh (μ * p 1)]

/-- Definitional unfolding of `untwistedSpacelikeHyperbolic`. -/
theorem untwistedSpacelikeHyperbolic_def (μ φ : ℝ) (p : Fin 2 → ℝ) :
    untwistedSpacelikeHyperbolic μ φ p =
      ![p 0 / μ, Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.sinh (μ * p 1),
        Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.cosh (μ * p 1)] := by
  unfold untwistedSpacelikeHyperbolic; rfl

/-- `untwistedSpacelikeHyperbolic μ φ` is a surface of revolution about the spacelike `x₁`-axis. -/
theorem untwistedSpacelikeHyperbolic_isSurfaceOfRevolutionOn {μ φ : ℝ} (hμ : μ ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedSpacelikeHyperbolic μ φ) I J :=
  (isRev_hyp_std (f := fun u ↦ Real.cos (μ * u - φ) / μ ^ 2) hμ I J).congr fun p _ ↦
    untwistedSpacelikeHyperbolic_def μ φ p

/-- Model 3 (`δ = 1, ε = 1, C < 0`): `untwistedSpacelikeHyperbolic μ φ` has twist `0`, `H = 0`. -/
theorem untwistedSpacelikeHyperbolic_hasTwistOn {μ φ : ℝ} {I J : Set ℝ}
    (hμ : 0 < μ) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hcos : ∀ u ∈ I, 0 < Real.cos (μ * u - φ)) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedSpacelikeHyperbolic μ φ) N I J
        (fun u ↦ Real.cos (μ * u - φ) / μ) 1 1 (fun _ ↦ 0)
        (fun u ↦ 1 / (Real.cos (μ * u - φ) / μ) ^ 2)
        (fun u ↦ -(1 / (Real.cos (μ * u - φ) / μ) ^ 2)) ∧
      ∀ p ∈ rectDomain I J,
        meanCurv minkowski3Sign (untwistedSpacelikeHyperbolic μ φ) N p = 0 := by
  obtain ⟨hf3, hf'2, hρ2, hdf, hdf', hode⟩ := cosModel_ode_data (φ := φ) hμ.ne'
  let f : ℝ → ℝ := fun u ↦ Real.cos (μ * u - φ) / μ ^ 2
  rw [show untwistedSpacelikeHyperbolic μ φ =
      fun p ↦ ![p 0 / μ, f (p 0) * Real.sinh (μ * p 1), f (p 0) * Real.cosh (μ * p 1)] from
    funext fun p ↦ untwistedSpacelikeHyperbolic_def μ φ p]
  exact hypModel_hasTwistOn hμ.ne' (by norm_num) (by norm_num) (by norm_num) hI hJ
    hf3 hf'2 contDiff_sinh_three contDiff_cosh_three hdf
    (fun u ↦ by dsimp [f]; convert hdf' u using 1; ring) Real.hasDerivAt_sinh Real.hasDerivAt_cosh
    (fun t ↦ by linear_combination -Real.cosh_sq_sub_sinh_sq t)
    (fun u ↦ by dsimp [f]; linarith [hode u]) hρ2.contDiffOn
    (fun u hu ↦ div_pos (hcos u hu) hμ) (fun u _ ↦ by dsimp [f]; field_simp [hμ.ne'])

/-! #### Model 4: Timelike `(1, -1)` Catenoid (`δ = 1, ε = -1, C > 0`, lines 955–959) -/

/-- Timelike `(1, -1)` catenoid (Section 3.3, lines 955–959). -/
noncomputable def untwistedTimelikeCatenoid (A B : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 / B,
    -(A * Real.exp (B * p 0) + A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.cosh (B * p 1),
    -(A * Real.exp (B * p 0) + A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.sinh (B * p 1)]

/-- Definitional unfolding of `untwistedTimelikeCatenoid`. -/
theorem untwistedTimelikeCatenoid_def (A B : ℝ) (p : Fin 2 → ℝ) :
    untwistedTimelikeCatenoid A B p =
      ![p 0 / B,
        -(A * Real.exp (B * p 0) + A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.cosh (B * p 1),
        -(A * Real.exp (B * p 0) + A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) *
          Real.sinh (B * p 1)] := by unfold untwistedTimelikeCatenoid; rfl

/-- Base curve `c(u) = X(u, 0)` of `untwistedTimelikeCatenoid` matches line 953. -/
theorem untwistedTimelikeCatenoid_baseCurve (A B u : ℝ) :
    untwistedTimelikeCatenoid A B (uvVec u 0) =
      ![u / B, -(A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2), 0] := by
  ext k; rw [untwistedTimelikeCatenoid_def]; fin_cases k <;> simp

/-- Exact hyperbolic rotational symmetry of `untwistedTimelikeCatenoid` with angular speed `B`. -/
theorem untwistedTimelikeCatenoid_rot (A B u v θ : ℝ) :
    (hyperbolicRot1 (B * θ)).mulVec (untwistedTimelikeCatenoid A B (uvVec u v)) =
      untwistedTimelikeCatenoid A B (uvVec u (v + θ)) := by
  ext i; rw [hyperbolicRot1_def, untwistedTimelikeCatenoid_def, untwistedTimelikeCatenoid_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uvVec_zero, uvVec_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, show B * (v + θ) = B * v + B * θ by ring,
    Real.cosh_add, Real.sinh_add] <;> ring

/-- `untwistedTimelikeCatenoid A B` is a surface of revolution whenever `B ≠ 0`. -/
theorem untwistedTimelikeCatenoid_isSurfaceOfRevolutionOn {A B : ℝ} (hB : B ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedTimelikeCatenoid A B) I J :=
  isSurfaceOfRevolutionOn_of_std hB (Or.inr (Or.inl rfl)) fun u _ v _ θ _ ↦
    (untwistedTimelikeCatenoid_rot A B u v θ).symm

/-- Model 4 (`δ = 1, ε = -1`, `C > 0`): `untwistedTimelikeCatenoid A B` has twist `0`, `H = 0`. -/
theorem untwistedTimelikeCatenoid_hasTwistOn {A B : ℝ} {I J : Set ℝ}
    (hA : 0 < A) (hB : 0 < B) (hI : IsOpenInterval I) (hJ : IsOpenInterval J) :
    let ρ := paperConformalFactor (-1) 0 A B
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedTimelikeCatenoid A B) N I J ρ 1 (-1) (fun _ ↦ 0)
        (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedTimelikeCatenoid A B) N p = 0) := by
  intro ρ
  obtain ⟨hg3, hg'2, hdg, hdg', hode⟩ :=
    expSigned_ode_data (A := A) (B := B) (sg := 1) hA.ne' hB.ne'
  let f : ℝ → ℝ := fun u ↦ -((A * Real.exp (B * u) + 1 * A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2))
  let f' : ℝ → ℝ := fun u ↦ -((A * Real.exp (B * u) - 1 * A⁻¹ * Real.exp (-B * u)) / (2 * B))
  rw [show untwistedTimelikeCatenoid A B =
      fun p ↦ ![p 0 / B, f (p 0) * Real.cosh (B * p 1), f (p 0) * Real.sinh (B * p 1)] from
    funext fun p ↦ by
      rw [untwistedTimelikeCatenoid_def]; ext k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, f] <;> ring]
  exact hypModel_hasTwistOn (f := f) (f' := f') (c₁ := Real.cosh) (c₂ := Real.sinh)
    hB.ne' (by norm_num) (by norm_num) (by norm_num) hI hJ hg3.neg hg'2.neg
    contDiff_cosh_three contDiff_sinh_three (fun u ↦ (hdg u).neg)
    (fun u ↦ ((hdg' u).neg).congr_deriv (by dsimp [f]; ring))
    Real.hasDerivAt_cosh Real.hasDerivAt_sinh
    (fun t ↦ by linear_combination Real.cosh_sq_sub_sinh_sq t)
    (fun u ↦ by dsimp [f, f']; linear_combination hode u)
    ((contDiff_paperConformalFactor (-1) 0 A B).of_le (by simp)).contDiffOn
    (fun u _ ↦ (paperConformalFactor_neg_isSol 0 A B hA hB).2.1 u trivial)
    (fun u _ ↦ by dsimp [ρ, f]; rw [paperConformalFactor_def]
                  simp only [mul_zero, zero_mul, Real.exp_zero]; field_simp [hA.ne', hB.ne'])

/-! #### Model 5: Timelike `(-1, 1)` Hyperbolic Catenoid (`δ = -1, ε = 1, C > 0`) -/

/-- Timelike `(-1, 1)` hyperbolic catenoid (`C > 0` branch). -/
noncomputable def untwistedTimelikeNegHyp (A B : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 / B,
    (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.sinh (B * p 1),
    (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.cosh (B * p 1)]

/-- Definitional unfolding of `untwistedTimelikeNegHyp`. -/
theorem untwistedTimelikeNegHyp_def (A B : ℝ) (p : Fin 2 → ℝ) :
    untwistedTimelikeNegHyp A B p =
      ![p 0 / B,
        (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) * Real.sinh (B * p 1),
        (A * Real.exp (B * p 0) - A⁻¹ * Real.exp (-B * p 0)) / (2 * B ^ 2) *
          Real.cosh (B * p 1)] := by unfold untwistedTimelikeNegHyp; rfl

/-- `untwistedTimelikeNegHyp A B` is a surface of revolution whenever `B ≠ 0`. -/
theorem untwistedTimelikeNegHyp_isSurfaceOfRevolutionOn {A B : ℝ} (hB : B ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedTimelikeNegHyp A B) I J :=
  (isRev_hyp_std (f := fun u ↦ (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2))
    hB I J).congr fun p _ ↦ untwistedTimelikeNegHyp_def A B p

/-- Model 5 (`δ = -1, ε = 1`, `C > 0`): `untwistedTimelikeNegHyp A B` has twist `0`, `H = 0`. -/
theorem untwistedTimelikeNegHyp_hasTwistOn {A B : ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ2 : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hρsq : ∀ u ∈ I,
      ρ u ^ 2 = ((A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B)) ^ 2) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedTimelikeNegHyp A B) N I J ρ (-1) 1 (fun _ ↦ 0)
        (fun u ↦ 1 / ρ u ^ 2) (fun u ↦ -(1 / ρ u ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedTimelikeNegHyp A B) N p = 0) := by
  obtain ⟨hf3, hf'2, hdf, hdf', hode⟩ := expDiff_ode_data hA hB
  let f : ℝ → ℝ := fun u ↦ (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B ^ 2)
  rw [show untwistedTimelikeNegHyp A B =
      fun p ↦ ![p 0 / B, f (p 0) * Real.sinh (B * p 1), f (p 0) * Real.cosh (B * p 1)] from
    funext fun p ↦ untwistedTimelikeNegHyp_def A B p]
  exact hypModel_hasTwistOn hB (by norm_num) (by norm_num) (by norm_num) hI hJ
    hf3 hf'2 contDiff_sinh_three contDiff_cosh_three hdf
    (fun u ↦ by dsimp [f]; convert hdf' u using 1; ring) Real.hasDerivAt_sinh Real.hasDerivAt_cosh
    (fun t ↦ by linear_combination -Real.cosh_sq_sub_sinh_sq t)
    (fun u ↦ by dsimp [f]; linarith [hode u]) hρ2 hρpos
    (fun u hu ↦ by rw [hρsq u hu]; dsimp [f]; field_simp [hA, hB])

/-! #### Model 6: Timelike `(-1, 1)` Parabolic Catenoid (`δ = -1, ε = 1, C = 0`) -/

/-- Timelike `(-1, 1)` parabolic catenoid (`C = 0` branch). -/
noncomputable def untwistedTimelikeParabolic (s c₀ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r := s * p 0 + c₀
  ![-(1 / 6) * r ^ 3 + (1 / 2) * r * (1 - p 1 ^ 2), -r * p 1,
    -(1 / 6) * r ^ 3 - (1 / 2) * r * (1 + p 1 ^ 2)]

/-- Definitional unfolding of `untwistedTimelikeParabolic`. -/
theorem untwistedTimelikeParabolic_def (s c₀ : ℝ) (p : Fin 2 → ℝ) :
    untwistedTimelikeParabolic s c₀ p =
      ![-(1 / 6) * (s * p 0 + c₀) ^ 3 + (1 / 2) * (s * p 0 + c₀) * (1 - p 1 ^ 2),
        -(s * p 0 + c₀) * p 1,
        -(1 / 6) * (s * p 0 + c₀) ^ 3 - (1 / 2) * (s * p 0 + c₀) * (1 + p 1 ^ 2)] := by
  unfold untwistedTimelikeParabolic; rfl

/-- `untwistedTimelikeParabolic` matches `revLightlikeAxis (fun t ↦ -(4 / 3) * t ^ 3)`. -/
theorem untwistedTimelikeParabolic_eq_revLightlikeAxis (s c₀ : ℝ) (p : Fin 2 → ℝ) :
    untwistedTimelikeParabolic s c₀ p =
      revLightlikeAxis (fun t ↦ -(4 / 3) * t ^ 3) (uvVec ((s * p 0 + c₀) / 2) (p 1)) := by
  ext k; rw [untwistedTimelikeParabolic_def, revLightlikeAxis_apply]; fin_cases k <;> simp <;> ring

/-- `untwistedTimelikeParabolic s c₀` is a surface of revolution about the lightlike axis. -/
theorem untwistedTimelikeParabolic_isSurfaceOfRevolutionOn (s c₀ : ℝ) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedTimelikeParabolic s c₀) I J :=
  (isRev_parabolic_std (fun t ↦ -(4 / 3) * t ^ 3) (fun u ↦ (s * u + c₀) / 2) I J).congr fun p _ ↦
    untwistedTimelikeParabolic_eq_revLightlikeAxis s c₀ p

/-- Model 6 (`δ = -1, ε = 1, C = 0`): `untwistedTimelikeParabolic s c₀` has twist `0`, `H = 0`. -/
theorem untwistedTimelikeParabolic_hasTwistOn {s c₀ : ℝ} {I J : Set ℝ}
    (hs : s ^ 2 = 1) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hrpos : ∀ u ∈ I, 0 < s * u + c₀) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedTimelikeParabolic s c₀) N I J (fun u ↦ s * u + c₀) (-1) 1 (fun _ ↦ 0)
        (fun u ↦ 1 / (s * u + c₀) ^ 2) (fun u ↦ -(1 / (s * u + c₀) ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedTimelikeParabolic s c₀) N p = 0 := by
  rw [show untwistedTimelikeParabolic s c₀ = fun p ↦ let r := s * p 0 + c₀
      ![(-1 : ℝ) * (1 / 6) * r ^ 3 + (1 / 2) * r * (1 - p 1 ^ 2), -r * p 1,
        (-1 : ℝ) * (1 / 6) * r ^ 3 - (1 / 2) * r * (1 + p 1 ^ 2)] from
    funext fun p ↦ by rw [untwistedTimelikeParabolic_def]; simp]
  exact parabolicModel_hasTwistOn hs (by norm_num) hI hJ hrpos

/-! #### Model 7: Timelike `(-1, 1)` Elliptic Catenoid (`δ = -1, ε = 1, C < 0`) -/

/-- Timelike `(-1, 1)` elliptic catenoid (`C < 0` branch). -/
noncomputable def untwistedTimelikeElliptic (μ φ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.cos (μ * p 1),
    Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.sin (μ * p 1), p 0 / μ]

/-- Definitional unfolding of `untwistedTimelikeElliptic`. -/
theorem untwistedTimelikeElliptic_def (μ φ : ℝ) (p : Fin 2 → ℝ) :
    untwistedTimelikeElliptic μ φ p =
      ![Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.cos (μ * p 1),
        Real.cos (μ * p 0 - φ) / μ ^ 2 * Real.sin (μ * p 1), p 0 / μ] := by
  unfold untwistedTimelikeElliptic; rfl

/-- `untwistedTimelikeElliptic μ φ` is a surface of revolution about the timelike `x₃`-axis. -/
theorem untwistedTimelikeElliptic_isSurfaceOfRevolutionOn {μ φ : ℝ} (hμ : μ ≠ 0) (I J : Set ℝ) :
    IsSurfaceOfRevolutionOn (untwistedTimelikeElliptic μ φ) I J :=
  (isRev_elliptic_std (f := fun u ↦ Real.cos (μ * u - φ) / μ ^ 2) hμ I J).congr fun p _ ↦
    untwistedTimelikeElliptic_def μ φ p

/-- Model 7 (`δ = -1, ε = 1, C < 0`): `untwistedTimelikeElliptic μ φ` has twist `0`, `H = 0`. -/
theorem untwistedTimelikeElliptic_hasTwistOn {μ φ : ℝ} {I J : Set ℝ}
    (hμ : 0 < μ) (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hcos : ∀ u ∈ I, 0 < Real.cos (μ * u - φ)) :
    ∃ N : (Fin 2 → ℝ) → Fin 3 → ℝ,
      HasTwistOn (untwistedTimelikeElliptic μ φ) N I J
        (fun u ↦ Real.cos (μ * u - φ) / μ) (-1) 1 (fun _ ↦ 0)
        (fun u ↦ 1 / (Real.cos (μ * u - φ) / μ) ^ 2)
        (fun u ↦ -(1 / (Real.cos (μ * u - φ) / μ) ^ 2)) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (untwistedTimelikeElliptic μ φ) N p = 0) := by
  obtain ⟨hf3, hf'2, hρ2, hdf, hdf', hode⟩ := cosModel_ode_data (φ := φ) hμ.ne'
  let f : ℝ → ℝ := fun u ↦ Real.cos (μ * u - φ) / μ ^ 2
  rw [show untwistedTimelikeElliptic μ φ =
      fun p ↦ ![f (p 0) * Real.cos (μ * p 1), f (p 0) * Real.sin (μ * p 1), p 0 / μ] from
    funext fun p ↦ untwistedTimelikeElliptic_def μ φ p]
  exact ellipticModel_hasTwistOn hμ.ne' (by norm_num) hI hJ hf3 hf'2 hdf
    (fun u ↦ by dsimp [f]; convert hdf' u using 1; ring)
    (fun u ↦ by dsimp [f]; linarith [hode u]) hρ2.contDiffOn
    (fun u hu ↦ div_pos (hcos u hu) hμ) (fun u _ ↦ by dsimp [f]; field_simp [hμ.ne'])

end ExplicitModels

/-! ### 3. Proof-Detail Errata Witnesses (Section 3.3, lines 938, 948, 968) -/

section ErrataWitnesses

/-- Proof-detail erratum witness (line 938): for `A = 2, B = 1`, `untwistedEllipticCatenoid 2 1` is
regular at `u = 0` (`firstFundForm ≠ 0`) and degenerates at `u = -Real.log 2 ≠ 0`
(`firstFundForm = 0`), whereas line 938 writes `u ≠ 0` (which only matches `A = 1`). -/
theorem untwistedEllipticCatenoid_degeneracy_locus_witness :
    let u₀ : ℝ := -Real.log 2
    u₀ ≠ 0 ∧
      firstFundForm minkowski3Sign (untwistedEllipticCatenoid 2 1) (uvVec 0 0) ≠ 0 ∧
      firstFundForm minkowski3Sign (untwistedEllipticCatenoid 2 1) (uvVec u₀ 0) = 0 := by
  intro u₀
  refine ⟨neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne', ?_, ?_⟩
  · rw [untwistedEllipticCatenoid_firstFundForm (by norm_num) one_ne_zero]; intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [uvVec_zero, mul_zero, Real.exp_zero, mul_one, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, Matrix.zero_apply] at h00
    norm_num at h00
  · rw [untwistedEllipticCatenoid_firstFundForm (by norm_num) one_ne_zero]
    have h1 : Real.exp (1 * u₀) = 2⁻¹ := by rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    have h2 : Real.exp (-1 * u₀) = 2 := by rw [neg_one_mul, neg_neg, Real.exp_log (by norm_num)]
    simp only [uvVec_zero, h1, h2]
    rw [show ((2 : ℝ) * 2⁻¹ - 2⁻¹ * 2) / (2 * 1) = 0 by norm_num, zero_pow two_ne_zero, zero_smul]

/-- Proof-detail erratum witness (lines 948 and 968): for `A = 1, B = 2`, the unit-speed rotations
`ellipticRot3 θ` and `hyperbolicRot1 θ` do NOT shift `v ↦ v + θ` on
`untwistedEllipticCatenoid 1 2` and `untwistedTimelikeCatenoid 1 2`; instead the exact symmetry
uses speed `B = 2` (`ellipticRot3 (2 * θ)` and `hyperbolicRot1 (2 * θ)`). -/
theorem untwistedCatenoid_rotation_speed_witness :
    ((ellipticRot3 (Real.pi / 2)).mulVec (untwistedEllipticCatenoid 1 2 (uvVec 1 0)) ≠
        untwistedEllipticCatenoid 1 2 (uvVec 1 (0 + Real.pi / 2)) ∧
      ∀ u v θ : ℝ,
        (ellipticRot3 (2 * θ)).mulVec (untwistedEllipticCatenoid 1 2 (uvVec u v)) =
          untwistedEllipticCatenoid 1 2 (uvVec u (v + θ))) ∧
    ((hyperbolicRot1 1).mulVec (untwistedTimelikeCatenoid 1 2 (uvVec 0 0)) ≠
        untwistedTimelikeCatenoid 1 2 (uvVec 0 (0 + 1)) ∧
      ∀ u v θ : ℝ,
        (hyperbolicRot1 (2 * θ)).mulVec (untwistedTimelikeCatenoid 1 2 (uvVec u v)) =
          untwistedTimelikeCatenoid 1 2 (uvVec u (v + θ))) := by
  refine ⟨⟨?_, untwistedEllipticCatenoid_rot 1 2⟩, ⟨?_, untwistedTimelikeCatenoid_rot 1 2⟩⟩
  · intro h; have h0 := congr_fun h 0
    rw [ellipticRot3_def, untwistedEllipticCatenoid_def, untwistedEllipticCatenoid_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    simp only [uvVec_zero, uvVec_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_add, mul_zero, mul_one,
      inv_one, one_mul, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] at h0
    linarith [Real.exp_lt_exp.mpr (show (-2 : ℝ) < 2 by norm_num)]
  · intro h; have h1 := congr_fun h 1
    rw [hyperbolicRot1_def, untwistedTimelikeCatenoid_def, untwistedTimelikeCatenoid_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    simp only [uvVec_zero, uvVec_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_add, mul_zero, mul_one,
      inv_one, Real.exp_zero, Real.cosh_zero, Real.sinh_zero] at h1
    have hlt : Real.cosh 1 < Real.cosh 2 := by
      rw [Real.cosh_eq, Real.cosh_eq, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add,
        show -(1 + 1 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add, Real.exp_neg]
      have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have ha : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1e
      have hmul : 0 < (Real.exp 1 - 1) * (Real.exp 1 * Real.exp 1 - (Real.exp 1)⁻¹) :=
        mul_pos (by linarith) (by nlinarith)
      nlinarith [mul_inv_cancel₀ (Real.exp_pos 1).ne']
    linarith

end ErrataWitnesses

/-! ### 4. Theorem 3.11: Classification of Untwisted ZMC Surfaces -/

section Theorem311

private lemma hasTwistOn_congr_u {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ ρ' α lam1 lam2 lam1' lam2' : ℝ → ℝ} {δ ε : ℝ}
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hρ' : ContDiffOn ℝ 2 ρ' I) (hρeq : ∀ u ∈ I, ρ' u = ρ u)
    (hl1 : ∀ u ∈ I, lam1' u = lam1 u) (hl2 : ∀ u ∈ I, lam2' u = lam2 u) :
    HasTwistOn X N I J ρ' δ ε α lam1' lam2' := by
  have hr := h.isIntrinsicRotational
  exact ⟨⟨hr.isOpenInterval_left, hr.isOpenInterval_right, hr.contDiffOn_X, hρ',
      fun u hu ↦ by rw [hρeq u hu]; exact hr.rho_pos hu, hr.delta_sq_eq_one, hr.eps_sq_eq_one,
      hr.not_both_neg_one, fun p hp ↦ by rw [hρeq (p 0) hp.1]; exact hr.firstFundForm_eq hp⟩,
    fun p hp ↦ h.isUnitNormalAt hp, h.contDiffOn_N, h.contDiff_alpha,
    fun p hp ↦ by rw [hl1 (p 0) hp.1, hl2 (p 0) hp.1]; exact h.shapeOp_eq hp⟩

private lemma hasTwistOn_const_linear {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ α lam1 lam2 : ℝ → ℝ} {δ ε c : ℝ}
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) (hα : ∀ v ∈ J, α v = c) :
    HasTwistOn X N I J ρ δ ε (fun v ↦ 0 * v + c) lam1 lam2 :=
  ⟨h.isIntrinsicRotational, fun p hp ↦ h.isUnitNormalAt hp, h.contDiffOn_N,
    (contDiff_const.mul contDiff_id).add contDiff_const, fun p hp ↦ by
      dsimp only; rw [zero_mul, zero_add, ← hα (p 1) hp.2]; exact h.shapeOp_eq hp⟩

private lemma trig_amplitude_phase {μ c₁ c₂ : ℝ} (hμ : 0 < μ)
    (hsq : c₁ ^ 2 + c₂ ^ 2 = μ⁻¹ ^ 2) :
    ∃ φ : ℝ, ∀ u : ℝ, c₁ * Real.cos (μ * u) + c₂ * Real.sin (μ * u) = Real.cos (μ * u - φ) / μ := by
  let z : ℂ := ⟨μ * c₁, μ * c₂⟩
  have hnorm : ‖z‖ = 1 := by
    have hns : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (μ * c₁) * (μ * c₁) + (μ * c₂) * (μ * c₂) = 1
      calc _ = μ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) := by ring
        _ = μ ^ 2 * μ⁻¹ ^ 2 := by rw [hsq]
        _ = 1 := by field_simp [hμ.ne']
    nlinarith [norm_nonneg z]
  have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, fun u ↦ ?_⟩
  rw [Real.cos_sub, show Real.cos z.arg = μ * c₁ by simpa [z, hnorm] using Complex.cos_arg hzne,
    show Real.sin z.arg = μ * c₂ by simpa [z, hnorm] using Complex.sin_arg z]
  field_simp [hμ.ne']

/-- Core classification for twist-zero ZMC surfaces across all 7 geometric branches. -/
private lemma untwisted_zero_zmc_isSurfaceOfRevolutionOn {Y N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {δ ε : ℝ}
    (hY : HasTwistOn Y N I J ρ δ ε (fun _ ↦ 0) lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    IsSurfaceOfRevolutionOn Y I J := by
  have hr := hY.isIntrinsicRotational
  have hI := hr.isOpenInterval_left; have hJ := hr.isOpenInterval_right
  obtain ⟨b, hb_ne, hl1, hl2, hode⟩ :=
    corollary_principalCurv_and_conformalODE_of_cmc_linear hY humb hH (a := 0) (c := 0)
      (fun _ _ ↦ by ring)
  have habs_pos : 0 < |b| := abs_pos.mpr hb_ne
  let N₁ : (Fin 2 → ℝ) → Fin 3 → ℝ := if 0 < b then N else -N
  have hY₁ : HasTwistOn Y N₁ I J ρ δ ε (fun _ ↦ 0)
      (fun u ↦ |b| / ρ u ^ 2) (fun u ↦ -(|b| / ρ u ^ 2)) := by
    by_cases hbp : 0 < b
    · rw [show N₁ = N by simp [N₁, hbp]]
      exact hasTwistOn_congr_u hY hr.contDiffOn_rho (fun _ _ ↦ rfl)
        (fun u hu ↦ by rw [abs_of_pos hbp, hl1 u hu]; simp)
        (fun u hu ↦ by rw [abs_of_pos hbp, hl2 u hu]; simp)
    · have habs : |b| = -b := abs_of_neg (lt_of_le_of_ne (not_lt.mp hbp) hb_ne)
      rw [show N₁ = -N by simp [N₁, hbp]]
      exact hasTwistOn_congr_u hY.neg_normal hr.contDiffOn_rho (fun _ _ ↦ rfl)
        (fun u hu ↦ by rw [habs, hl1 u hu]; simp; ring)
        (fun u hu ↦ by rw [habs, hl2 u hu]; simp; ring)
  set s : ℝ := |b|⁻¹; set Ys : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ s • Y p
  set ρs : ℝ → ℝ := fun u ↦ s * ρ u
  have hYs_raw := hY₁.homothety (inv_pos.mpr habs_pos)
  have hYs : HasTwistOn Ys N₁ I J ρs δ ε (fun _ ↦ 0)
      (fun u ↦ 1 / ρs u ^ 2) (fun u ↦ -(1 / ρs u ^ 2)) := by
    refine hasTwistOn_congr_u hYs_raw hYs_raw.isIntrinsicRotational.contDiffOn_rho
      (fun _ _ ↦ rfl) (fun u hu ↦ ?_) (fun u hu ↦ ?_) <;>
      · dsimp [ρs, s]; have hρu := (hr.rho_pos hu).ne'; field_simp [habs_pos.ne', hρu]
  have hρs_sol : IsConformalFactorODESolOn ε 0 ρs I := by
    refine ⟨hYs.isIntrinsicRotational.contDiffOn_rho,
      fun u hu ↦ hYs.isIntrinsicRotational.rho_pos hu, fun u hu ↦ ?_⟩
    have hd1 : ∀ t ∈ I, deriv ρs t = s * deriv ρ t := fun t ht ↦
      (((hr.contDiffOn_rho.contDiffAt (hI.isOpen.mem_nhds ht)).differentiableAt
        (by simp)).hasDerivAt.const_mul s).deriv
    have hd2 : deriv (deriv ρs) u = s * deriv (deriv ρ) u := by
      have hdρ1 : ContDiffOn ℝ 1 (deriv ρ) I := by
        simpa using hr.contDiffOn_rho.deriv_of_isOpen hI.isOpen (m := 1) (by decide)
      exact ((((hdρ1.contDiffAt (hI.isOpen.mem_nhds hu)).differentiableAt
        (by simp)).hasDerivAt.const_mul s).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hI.isOpen.mem_nhds hu) hd1)).deriv
    rw [hd1 u hu, hd2]
    have hode_u := hode u hu
    simp only [mul_zero, zero_mul, Real.exp_zero, zero_pow two_ne_zero, mul_one,
      zero_sub] at hode_u ⊢
    have hs2 : s ^ 2 * b ^ 2 = 1 := by
      dsimp [s]; rw [← mul_pow, inv_mul_eq_div, div_pow, sq_abs, div_self (pow_ne_zero 2 hb_ne)]
    calc ρs u * (s * deriv (deriv ρ) u) - (s * deriv ρ u) ^ 2 + ε
        = s ^ 2 * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) + ε := by dsimp [ρs]; ring
      _ = -ε * (s ^ 2 * b ^ 2) + ε := by rw [hode_u]; ring
      _ = 0 := by rw [hs2]; ring
  have hfrom_mod : ∀ {Xmod Nmod : (Fin 2 → ℝ) → Fin 3 → ℝ} {ρm : ℝ → ℝ},
      (∀ u ∈ I, ρs u = ρm u) →
      HasTwistOn Xmod Nmod I J ρm δ ε (fun _ ↦ 0)
        (fun u ↦ 1 / ρm u ^ 2) (fun u ↦ -(1 / ρm u ^ 2)) →
      IsSurfaceOfRevolutionOn Xmod I J → IsSurfaceOfRevolutionOn Y I J := by
    intro Xmod Nmod ρm hρeq hMod hModRev
    have hMod' : HasTwistOn Xmod Nmod I J ρs δ ε (fun _ ↦ 0)
        (fun u ↦ 1 / ρs u ^ 2) (fun u ↦ -(1 / ρs u ^ 2)) :=
      hasTwistOn_congr_u hMod hYs.isIntrinsicRotational.contDiffOn_rho hρeq
        (fun u hu ↦ by rw [hρeq u hu]) (fun u hu ↦ by rw [hρeq u hu])
    obtain ⟨Q, c₀, hQ, hYq, _⟩ := hasTwistOn_congruence hMod' hYs
    refine ((hModRev.rigidMotion hQ c₀).congr hYq).homothety (s := |b|) |>.congr fun p _ ↦ ?_
    dsimp [Ys, s]; rw [smul_smul, mul_inv_cancel₀ habs_pos.ne', one_smul]
  rcases sq_eq_one_iff.mp hr.eps_sq_eq_one with rfl | rfl
  · have hCpos : ∀ {A B : ℝ}, A ≠ 0 → B ≠ 0 →
        (∀ u ∈ I, ρs u ^ 2 = ((A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / (2 * B)) ^ 2) →
        IsSurfaceOfRevolutionOn Y I J := fun {A B} hA hB hρsq ↦ by
      have hρc := hYs.isIntrinsicRotational.contDiffOn_rho
      have hρp : ∀ u ∈ I, 0 < ρs u := fun _ hu ↦ hYs.isIntrinsicRotational.rho_pos hu
      rcases sq_eq_one_iff.mp hr.delta_sq_eq_one with rfl | rfl
      · obtain ⟨_, hM, _⟩ := untwistedEllipticCatenoid_hasTwistOn hA hB hI hJ hρc hρp hρsq
        exact hfrom_mod (fun _ _ ↦ rfl) hM
          (untwistedEllipticCatenoid_isSurfaceOfRevolutionOn hB I J)
      · obtain ⟨_, hM, _⟩ := untwistedTimelikeNegHyp_hasTwistOn hA hB hI hJ hρc hρp hρsq
        exact hfrom_mod (fun _ _ ↦ rfl) hM (untwistedTimelikeNegHyp_isSurfaceOfRevolutionOn hB I J)
    rcases hI.conformalFactorODE_pos_classification hρs_sol with
      ⟨A, hA, B, hB, hρeq⟩ | ⟨A, hA, B, hB, hρeq⟩ | ⟨sg, hsg, c₀, hρeq⟩ |
        ⟨μ, hμ, c₁, c₂, hcsq, hρeq⟩
    · exact hCpos hA.ne' hB.ne' fun u hu ↦ by
        rw [hρeq u hu, paperConformalFactor_def]
        simp only [mul_zero, zero_mul, Real.exp_zero]; ring
    · exact hCpos hA.ne' hB.ne' fun u hu ↦ by
        rw [hρeq u hu]; simp only [mul_zero, zero_mul, Real.exp_zero]; ring
    · have hρs_eq : ∀ u ∈ I, ρs u = sg * u + c₀ := fun u hu ↦ by simpa using hρeq u hu
      have hrpos : ∀ u ∈ I, 0 < sg * u + c₀ := fun u hu ↦
        hρs_eq u hu ▸ hYs.isIntrinsicRotational.rho_pos hu
      rcases sq_eq_one_iff.mp hr.delta_sq_eq_one with rfl | rfl
      · obtain ⟨_, hM, _⟩ := untwistedSpacelikeParabolic_hasTwistOn hsg hI hJ hrpos
        exact hfrom_mod hρs_eq hM (untwistedSpacelikeParabolic_isSurfaceOfRevolutionOn sg c₀ I J)
      · obtain ⟨_, hM, _⟩ := untwistedTimelikeParabolic_hasTwistOn hsg hI hJ hrpos
        exact hfrom_mod hρs_eq hM (untwistedTimelikeParabolic_isSurfaceOfRevolutionOn sg c₀ I J)
    · obtain ⟨φ, hφ⟩ := trig_amplitude_phase hμ hcsq
      have hρs_eq : ∀ u ∈ I, ρs u = Real.cos (μ * u - φ) / μ := fun u hu ↦ by
        simpa [hφ u] using hρeq u hu
      have hcos : ∀ u ∈ I, 0 < Real.cos (μ * u - φ) := fun u hu ↦
        (div_pos_iff_of_pos_right hμ).mp (hρs_eq u hu ▸ hYs.isIntrinsicRotational.rho_pos hu)
      rcases sq_eq_one_iff.mp hr.delta_sq_eq_one with rfl | rfl
      · obtain ⟨_, hM, _⟩ := untwistedSpacelikeHyperbolic_hasTwistOn hμ hI hJ hcos
        exact hfrom_mod hρs_eq hM (untwistedSpacelikeHyperbolic_isSurfaceOfRevolutionOn hμ.ne' I J)
      · obtain ⟨_, hM, _⟩ := untwistedTimelikeElliptic_hasTwistOn hμ hI hJ hcos
        exact hfrom_mod hρs_eq hM (untwistedTimelikeElliptic_isSurfaceOfRevolutionOn hμ.ne' I J)
  · have hδ1 : δ = 1 :=
      (sq_eq_one_iff.mp hr.delta_sq_eq_one).resolve_right fun h ↦ hr.not_both_neg_one ⟨h, rfl⟩
    subst hδ1
    obtain ⟨A, hA, B, hB, hρeq⟩ := hI.conformalFactorODE_neg_classification hρs_sol
    obtain ⟨_, hM, _⟩ := untwistedTimelikeCatenoid_hasTwistOn hA hB hI hJ
    exact hfrom_mod hρeq hM (untwistedTimelikeCatenoid_isSurfaceOfRevolutionOn hB.ne' I J)

/-- Theorem 3.11, spacelike case (`δ = 1, ε = 1`): every spacelike intrinsic
rotational ZMC surface with constant twist `α(v) = c` on `J` and no open set of umbilic points is
a spacelike associate surface (`associateSpacelike Y Ystar (2 * c)`) of a twist-zero spacelike ZMC
surface of revolution `Y`. -/
theorem theorem_untwisted_spacelike_zmc_associate_of_revolution
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {c : ℝ}
    (h : HasTwistOn X N I J ρ 1 1 α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (hα : ∀ v ∈ J, α v = c) (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ (Y Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
      HasTwistOn Y N I J ρ 1 1 (fun _ ↦ 0) lam1 lam2 ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0) ∧
      IsSurfaceOfRevolutionOn Y I J ∧
      ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
      (∀ p ∈ rectDomain I J,
        coordPartial 0 Ystar p = coordPartial 1 Y p ∧
          coordPartial 1 Ystar p = -coordPartial 0 Y p) ∧
      X = associateSpacelike Y Ystar (2 * c) := by
  obtain ⟨Xstar, Ystar, _, _, hYtw, hYH, hYs3, hCR, hrec⟩ :=
    exists_associateSpacelike_zero_shift (hasTwistOn_const_linear h hα) hH
  have hY0 : HasTwistOn (associateSpacelike X Xstar (-2 * c)) N I J ρ 1 1
      (fun _ ↦ 0) lam1 lam2 := by
    simpa only [zero_mul] using hYtw
  exact ⟨associateSpacelike X Xstar (-2 * c), Ystar, hY0, hYH,
    untwisted_zero_zmc_isSurfaceOfRevolutionOn hY0 hYH humb, hYs3, hCR, hrec⟩

/-- Theorem 3.11, timelike case (`δ * ε = -1`, covering both `(1, -1)` and
`(-1, 1)`): every timelike intrinsic rotational ZMC surface with constant twist `α(v) = c` on `J`
and no open set of umbilic points is a timelike associate surface
(`associateTimelike Y Ystar (2 * c)`) of a twist-zero timelike ZMC surface of revolution `Y`. -/
theorem theorem_untwisted_timelike_zmc_associate_of_revolution
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε c : ℝ}
    (hδε : δ * ε = -1) (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (hα : ∀ v ∈ J, α v = c) (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ (Y Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
      HasTwistOn Y N I J ρ δ ε (fun _ ↦ 0) lam1 lam2 ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0) ∧
      IsSurfaceOfRevolutionOn Y I J ∧
      ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
      (∀ p ∈ rectDomain I J,
        coordPartial 0 Ystar p = coordPartial 1 Y p ∧
          coordPartial 1 Ystar p = coordPartial 0 Y p) ∧
      X = associateTimelike Y Ystar (2 * c) := by
  obtain ⟨Xstar, Ystar, _, _, hYtw, hYH, hYs3, hCR, hrec⟩ :=
    exists_associateTimelike_zero_shift hδε (hasTwistOn_const_linear h hα) hH
  have hY0 : HasTwistOn (associateTimelike X Xstar (-2 * c)) N I J ρ δ ε (fun _ ↦ 0) lam1 lam2 := by
    simpa only [zero_mul] using hYtw
  exact ⟨associateTimelike X Xstar (-2 * c), Ystar, hY0, hYH,
    untwisted_zero_zmc_isSurfaceOfRevolutionOn hY0 hYH humb, hYs3, hCR, hrec⟩

/-- Theorem 3.11, unified unconditional classification: every intrinsic rotational
zero mean curvature surface in $\mathbb{E}_1^3$ with constant twist `α(v) = c` on `J` and no open
set of umbilic points is an associate surface (spacelike when `δ * ε = 1`, timelike when
`δ * ε = -1`) of a twist-zero ZMC surface of revolution across all seven geometric branches. -/
theorem theorem_untwisted_zmc_associate_of_revolution
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε c : ℝ}
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (hα : ∀ v ∈ J, α v = c) (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ (Y Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
      HasTwistOn Y N I J ρ δ ε (fun _ ↦ 0) lam1 lam2 ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0) ∧
      IsSurfaceOfRevolutionOn Y I J ∧
      ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
      ((δ * ε = 1 ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Ystar p = coordPartial 1 Y p ∧
            coordPartial 1 Ystar p = -coordPartial 0 Y p) ∧
        X = associateSpacelike Y Ystar (2 * c)) ∨
       (δ * ε = -1 ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Ystar p = coordPartial 1 Y p ∧
            coordPartial 1 Ystar p = coordPartial 0 Y p) ∧
        X = associateTimelike Y Ystar (2 * c))) := by
  rcases h.isIntrinsicRotational.sigma_eq_one_or_neg_one with hs | hs
  · obtain ⟨rfl, rfl⟩ := h.isIntrinsicRotational.sigma_eq_one_iff.mp hs
    obtain ⟨Y, Ystar, hY, hYH, hRev, hYs, hCR, hrec⟩ :=
      theorem_untwisted_spacelike_zmc_associate_of_revolution h hH hα humb
    exact ⟨Y, Ystar, hY, hYH, hRev, hYs, Or.inl ⟨by norm_num, hCR, hrec⟩⟩
  · obtain ⟨Y, Ystar, hY, hYH, hRev, hYs, hCR, hrec⟩ :=
      theorem_untwisted_timelike_zmc_associate_of_revolution hs h hH hα humb
    exact ⟨Y, Ystar, hY, hYH, hRev, hYs, Or.inr ⟨hs, hCR, hrec⟩⟩

end Theorem311

end Papers.arxiv_2411_19499
