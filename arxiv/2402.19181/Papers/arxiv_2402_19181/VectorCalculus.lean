module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Euclidean 3-Space Vector Calculus and Gravitational Force Derivatives

This module develops three-dimensional Euclidean vector calculus on `EuclideanSpace ℝ (Fin 3)` for
rotating-frame astrodynamics: orthonormal frame vectors, bilinear cross product, skew-symmetric
Coriolis matrix `[S]`, rank-one outer products, and Fréchet and curve derivatives of Euclidean
norms, inverse distances, and inverse-cube gravitational force fields (`arXiv:2402.19181`).

## Main declarations

- **Rotating-frame basis and angular velocity**: `iHat`, `jHat`, `kHat`, `omegaVec`.
- **Cross product, Coriolis matrix, and outer product**: `euclidCross`, `euclidCross_omegaVec`,
  `coriolisMatrixS`, `vecOuterProd`, `toEuclideanLin_vecOuterProd`, `transpose_vecOuterProd`.
- **Norm and inverse-cube derivatives**: `hasFDerivAt_norm_euclid`, `hasDerivAt_norm_euclid`,
  `hasFDerivAt_inv_norm`, `hasFDerivAt_inv_norm_add_const`, `hasFDerivAt_inv_norm_sub_const`,
  `hasFDerivAt_neg_inv_norm_cube_smul`, `hasFDerivAt_neg_inv_norm_cube_smul_add_const`,
  `hasFDerivAt_neg_inv_norm_cube_smul_sub_const`, `hasDerivAt_neg_inv_norm_cube_smul`.

## Source correspondence

- `2_1_H4EM.tex`: rotating-frame basis `\label{eqn:EOMS1}`.
- `A1_HEOM.tex`: Coriolis matrix `[S]` in `\label{eqn:EOMD2A}` and
  outer-product tidal Hessian structure in `\label{eqn:EOMD3Vrr}`, `\label{eqn:EOMD4}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### Rotating-frame basis vectors in Euclidean 3-space -/

/-- First orthonormal basis vector `(1, 0, 0)` of the rotating frame in
`EuclideanSpace ℝ (Fin 3)`. -/
def iHat : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

lemma iHat_def : iHat = !₂[(1 : ℝ), 0, 0] := by rfl

@[simp] lemma iHat_apply_zero : iHat 0 = 1 := by rfl
@[simp] lemma iHat_apply_one : iHat 1 = 0 := by rfl
@[simp] lemma iHat_apply_two : iHat 2 = 0 := by rfl

@[simp]
lemma norm_iHat : ‖iHat‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- Second orthonormal basis vector `(0, 1, 0)` of the rotating frame in
`EuclideanSpace ℝ (Fin 3)`. -/
def jHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]

lemma jHat_def : jHat = !₂[(0 : ℝ), 1, 0] := by rfl

@[simp] lemma jHat_apply_zero : jHat 0 = 0 := by rfl
@[simp] lemma jHat_apply_one : jHat 1 = 1 := by rfl
@[simp] lemma jHat_apply_two : jHat 2 = 0 := by rfl

@[simp]
lemma norm_jHat : ‖jHat‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- Third orthonormal basis vector `(0, 0, 1)` of the rotating frame in
`EuclideanSpace ℝ (Fin 3)`. -/
def kHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

lemma kHat_def : kHat = !₂[(0 : ℝ), 0, 1] := by rfl

@[simp] lemma kHat_apply_zero : kHat 0 = 0 := by rfl
@[simp] lemma kHat_apply_one : kHat 1 = 0 := by rfl
@[simp] lemma kHat_apply_two : kHat 2 = 1 := by rfl

@[simp]
lemma norm_kHat : ‖kHat‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- Constant angular-velocity direction vector `(0, 0, 1)` of the rotating frame. -/
def omegaVec : EuclideanSpace ℝ (Fin 3) := kHat

lemma omegaVec_def : omegaVec = kHat := by rfl

@[simp] lemma omegaVec_apply_zero : omegaVec 0 = 0 := by rfl
@[simp] lemma omegaVec_apply_one : omegaVec 1 = 0 := by rfl
@[simp] lemma omegaVec_apply_two : omegaVec 2 = 1 := by rfl

@[simp]
lemma norm_omegaVec : ‖omegaVec‖ = 1 := norm_kHat

/-! ### Bilinear cross product, Coriolis matrix, and vector outer product -/

/-- Bilinear Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` lifted from `crossProduct`. -/
def euclidCross :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun u v ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)))
    (fun u₁ u₂ v ↦ by simp [map_add])
    (fun c u v ↦ by simp [map_smul])
    (fun u v₁ v₂ ↦ by simp [map_add])
    (fun c u v ↦ by simp [map_smul])

lemma euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  rfl

lemma euclidCross_eq_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v =
      !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  rfl

@[simp]
lemma ofLp_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (euclidCross u v) = crossProduct (WithLp.ofLp u) (WithLp.ofLp v) := by
  rfl

@[simp]
lemma euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  rfl

@[simp]
lemma euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  rfl

@[simp]
lemma euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rfl

@[simp]
lemma euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Anticommutativity of the Euclidean cross product. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = -euclidCross v u := by
  ext i
  fin_cases i <;> simp <;> ring

lemma neg_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    -euclidCross u v = euclidCross v u := by
  rw [euclidCross_anticomm, neg_neg]

@[simp]
lemma inner_euclidCross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (euclidCross u v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two,
    RCLike.inner_apply, conj_trivial]
  ring

@[simp]
lemma inner_euclidCross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (euclidCross u v) = 0 := by
  rw [euclidCross_anticomm, inner_neg_right, inner_euclidCross_self_left, neg_zero]

@[simp]
lemma inner_euclidCross_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) u = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_left]

@[simp]
lemma inner_euclidCross_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) v = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_right]

/-- Cross product with the rotating-frame angular-velocity vector `omegaVec` rotates planar
coordinates by `π / 2` (`!₂[-v 1, v 0, 0]`). -/
theorem euclidCross_omegaVec (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross omegaVec v = !₂[-v 1, v 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Skew-symmetric `3 × 3` Coriolis matrix representing `v ↦ -(omegaVec × v)` in the rotating
frame. -/
def coriolisMatrixS : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]

lemma coriolisMatrixS_def :
    coriolisMatrixS = Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] := by
  rfl

@[simp]
lemma transpose_coriolisMatrixS : coriolisMatrixS.transpose = -coriolisMatrixS := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisMatrixS]

/-- Action of `coriolisMatrixS` on `EuclideanSpace ℝ (Fin 3)` equals `-euclidCross omegaVec v`. -/
theorem toEuclideanLin_coriolisMatrixS (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin coriolisMatrixS v = -euclidCross omegaVec v := by
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three, coriolisMatrixS, PiLp.toLp_apply]

/-- Action of `2 • coriolisMatrixS` on `EuclideanSpace ℝ (Fin 3)` reproduces the unperturbed
Coriolis acceleration `-(2 : ℝ) • euclidCross omegaVec v`. -/
theorem toEuclideanLin_two_smul_coriolisMatrixS (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (2 • coriolisMatrixS) v = -(2 : ℝ) • euclidCross omegaVec v := by
  rw [two_smul, map_add, LinearMap.add_apply, toEuclideanLin_coriolisMatrixS, neg_smul,
    two_smul, neg_add]

/-- Scaled Coriolis operator `(2 * (1 + m)) • Matrix.toEuclideanLin coriolisMatrixS` matches
`-(2 * (1 + m)) • euclidCross omegaVec v`. -/
theorem smul_toEuclideanLin_coriolisMatrixS (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (2 * (1 + m)) • Matrix.toEuclideanLin coriolisMatrixS v =
      -(2 * (1 + m)) • euclidCross omegaVec v := by
  rw [toEuclideanLin_coriolisMatrixS, smul_neg, neg_smul]

/-- Matrix-scaled Coriolis operator `Matrix.toEuclideanLin ((2 * (1 + m)) • coriolisMatrixS)`
matches `-(2 * (1 + m)) • euclidCross omegaVec v`. -/
theorem toEuclideanLin_coriolis_factor_smul (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin ((2 * (1 + m)) • coriolisMatrixS) v =
      -(2 * (1 + m)) • euclidCross omegaVec v := by
  rw [map_smul, LinearMap.smul_apply, smul_toEuclideanLin_coriolisMatrixS]

/-- Rank-one outer product matrix `u vᵀ` (`fun i j ↦ u i * v j`) of two vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
def vecOuterProd (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j ↦ u i * v j)

lemma vecOuterProd_def (u v : EuclideanSpace ℝ (Fin 3)) :
    vecOuterProd u v = Matrix.of (fun i j ↦ u i * v j) := by
  rfl

@[simp]
lemma vecOuterProd_apply (u v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    vecOuterProd u v i j = u i * v j := by
  rfl

/-- Applying `Matrix.toEuclideanLin (vecOuterProd u v)` to `w` computes `inner ℝ v w • u`. -/
theorem toEuclideanLin_vecOuterProd (u v w : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (vecOuterProd u v) w = inner ℝ v w • u := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, vecOuterProd_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
lemma transpose_vecOuterProd (u v : EuclideanSpace ℝ (Fin 3)) :
    (vecOuterProd u v).transpose = vecOuterProd v u := by
  ext i j
  simp [mul_comm]

/-! ### Reusable gravitational norm-power calculus on Euclidean 3-space -/

/-- Fréchet derivative of the Euclidean norm `x ↦ ‖x‖` at any nonzero
`r : EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_norm_euclid {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) (‖r‖⁻¹ • innerSL ℝ r) r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hsq : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  have h := (hasStrictFDerivAt_norm_sq r).hasFDerivAt.sqrt hsq
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2)) = fun x ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  have hder : (1 / (2 * Real.sqrt (‖r‖ ^ 2))) • (2 • innerSL ℝ r) = ‖r‖⁻¹ • innerSL ℝ r := by
    rw [Real.sqrt_sq (norm_nonneg r), two_smul]
    ext w
    simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hnorm]
    ring
  rwa [hfun, hder] at h

/-- Curve derivative of the Euclidean norm `t ↦ ‖γ t‖` at `t₀` when `γ t₀ ≠ 0`. -/
theorem hasDerivAt_norm_euclid {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} (hγ : HasDerivAt γ v t₀) (h0 : γ t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ‖γ t‖) (inner ℝ (γ t₀) v / ‖γ t₀‖) t₀ := by
  have h := (hasFDerivAt_norm_euclid h0).comp_hasDerivAt t₀ hγ
  have hder : (‖γ t₀‖⁻¹ • innerSL ℝ (γ t₀)) v = inner ℝ (γ t₀) v / ‖γ t₀‖ := by
    rw [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]
  exact hder ▸ h

/-- Fréchet derivative of the Newtonian reciprocal distance `x ↦ ‖x‖⁻¹` at `r ≠ 0`. -/
theorem hasFDerivAt_inv_norm {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) (-(‖r‖ ^ 3)⁻¹ • innerSL ℝ r) r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have h := (hasDerivAt_inv hnorm).comp_hasFDerivAt r (hasFDerivAt_norm_euclid hr)
  have hder : -(‖r‖ ^ 2)⁻¹ • (‖r‖⁻¹ • innerSL ℝ r) = -(‖r‖ ^ 3)⁻¹ • innerSL ℝ r := by
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hnorm]
  exact hder ▸ h

/-- Shifted Fréchet derivative of `x ↦ ‖x + c‖⁻¹` at `r` when `r + c ≠ 0`. -/
theorem hasFDerivAt_inv_norm_add_const {r c : EuclideanSpace ℝ (Fin 3)} (hrc : r + c ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x + c‖⁻¹)
      (-(‖r + c‖ ^ 3)⁻¹ • innerSL ℝ (r + c)) r := by
  have h := (hasFDerivAt_inv_norm hrc).comp r ((hasFDerivAt_id r).add_const c)
  have hder :
      (-(‖id r + c‖ ^ 3)⁻¹ • innerSL ℝ (id r + c)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) =
        -(‖r + c‖ ^ 3)⁻¹ • innerSL ℝ (r + c) :=
    ContinuousLinearMap.comp_id _
  exact hder ▸ h

/-- Shifted Fréchet derivative of `x ↦ ‖x - c‖⁻¹` at `r` when `r - c ≠ 0`. -/
theorem hasFDerivAt_inv_norm_sub_const {r c : EuclideanSpace ℝ (Fin 3)} (hrc : r - c ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - c‖⁻¹)
      (-(‖r - c‖ ^ 3)⁻¹ • innerSL ℝ (r - c)) r := by
  have hrc' : r + -c ≠ 0 := by rwa [← sub_eq_add_neg]
  have h := hasFDerivAt_inv_norm_add_const hrc'
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x + -c‖⁻¹) = fun x ↦ ‖x - c‖⁻¹ :=
    funext fun x ↦ by rw [sub_eq_add_neg]
  have hpt : r + -c = r - c := (sub_eq_add_neg r c).symm
  rwa [hfun, hpt] at h

private lemma hasFDerivAt_neg_inv_norm_cube {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x‖ ^ 3)⁻¹)
      ((3 / ‖r‖ ^ 5) • innerSL ℝ r) r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hpow : HasDerivAt (fun y : ℝ ↦ -(y ^ 3)⁻¹) (3 * ‖r‖ ^ 2 / (‖r‖ ^ 3) ^ 2) ‖r‖ := by
    have hp := ((hasDerivAt_pow 3 ‖r‖).inv (pow_ne_zero 3 hnorm)).neg
    have hp_eq : -(-(3 * ‖r‖ ^ (3 - 1)) / (‖r‖ ^ 3) ^ 2) = 3 * ‖r‖ ^ 2 / (‖r‖ ^ 3) ^ 2 := by ring
    exact hp_eq ▸ hp
  have h := hpow.comp_hasFDerivAt r (hasFDerivAt_norm_euclid hr)
  have hder : (3 * ‖r‖ ^ 2 / (‖r‖ ^ 3) ^ 2) • (‖r‖⁻¹ • innerSL ℝ r) =
      (3 / ‖r‖ ^ 5) • innerSL ℝ r := by
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hnorm]
  exact hder ▸ h

/-- Fréchet derivative of the inverse-cube force field `x ↦ -(‖x‖ ^ 3)⁻¹ • x` at `r ≠ 0`, yielding
the symmetric tidal Hessian tensor `-(‖r‖ ^ 3)⁻¹ • 1 + (3 / ‖r‖ ^ 5) • vecOuterProd r r`. -/
theorem hasFDerivAt_neg_inv_norm_cube_smul {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x‖ ^ 3)⁻¹ • x)
      ((Matrix.toEuclideanLin
        (-(‖r‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖r‖ ^ 5) • vecOuterProd r r)).toContinuousLinearMap) r := by
  have h := (hasFDerivAt_neg_inv_norm_cube hr).smul (hasFDerivAt_id r)
  have hfun : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x‖ ^ 3)⁻¹) • id) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x‖ ^ 3)⁻¹ • x :=
    funext fun x ↦ by simp [neg_smul]
  have hder :
      (-(‖r‖ ^ 3)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        ((3 / ‖r‖ ^ 5) • innerSL ℝ r).smulRight (id r) =
      (Matrix.toEuclideanLin
        (-(‖r‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖r‖ ^ 5) • vecOuterProd r r)).toContinuousLinearMap := by
    ext w i
    rw [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_vecOuterProd]
    have hid : Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) w = w := by
      simp [Matrix.toEuclideanLin]
    rw [hid]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, id_eq, smul_eq_mul, neg_mul]
    ring
  rwa [hfun, hder] at h

/-- Shifted Fréchet derivative of `x ↦ -(‖x + c‖ ^ 3)⁻¹ • (x + c)` at `r` when `r + c ≠ 0`. -/
theorem hasFDerivAt_neg_inv_norm_cube_smul_add_const {r c : EuclideanSpace ℝ (Fin 3)}
    (hrc : r + c ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x + c‖ ^ 3)⁻¹ • (x + c))
      ((Matrix.toEuclideanLin
        (-(‖r + c‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖r + c‖ ^ 5) • vecOuterProd (r + c) (r + c))).toContinuousLinearMap) r := by
  have h := (hasFDerivAt_neg_inv_norm_cube_smul hrc).comp r ((hasFDerivAt_id r).add_const c)
  have hder :
      ((Matrix.toEuclideanLin
        (-(‖id r + c‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖id r + c‖ ^ 5) • vecOuterProd (id r + c) (id r + c))).toContinuousLinearMap).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) =
      (Matrix.toEuclideanLin
        (-(‖r + c‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖r + c‖ ^ 5) • vecOuterProd (r + c) (r + c))).toContinuousLinearMap :=
    ContinuousLinearMap.comp_id _
  exact hder ▸ h

/-- Shifted Fréchet derivative of `x ↦ -(‖x - c‖ ^ 3)⁻¹ • (x - c)` at `r` when `r - c ≠ 0`. -/
theorem hasFDerivAt_neg_inv_norm_cube_smul_sub_const {r c : EuclideanSpace ℝ (Fin 3)}
    (hrc : r - c ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x - c‖ ^ 3)⁻¹ • (x - c))
      ((Matrix.toEuclideanLin
        (-(‖r - c‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖r - c‖ ^ 5) • vecOuterProd (r - c) (r - c))).toContinuousLinearMap) r := by
  have hrc' : r + -c ≠ 0 := by rwa [← sub_eq_add_neg]
  have h := hasFDerivAt_neg_inv_norm_cube_smul_add_const hrc'
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(‖x + -c‖ ^ 3)⁻¹ • (x + -c)) =
      fun x ↦ -(‖x - c‖ ^ 3)⁻¹ • (x - c) :=
    funext fun x ↦ by rw [sub_eq_add_neg]
  have hpt : r + -c = r - c := (sub_eq_add_neg r c).symm
  rwa [hfun, hpt] at h

/-- Curve derivative of `t ↦ -(‖γ t‖ ^ 3)⁻¹ • γ t` along a differentiable curve `γ` with
`γ t₀ ≠ 0`. -/
theorem hasDerivAt_neg_inv_norm_cube_smul {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hγ : HasDerivAt γ v t₀) (h0 : γ t₀ ≠ 0) :
    HasDerivAt (fun t ↦ -(‖γ t‖ ^ 3)⁻¹ • γ t)
      (-(‖γ t₀‖ ^ 3)⁻¹ • v + (3 * inner ℝ (γ t₀) v / ‖γ t₀‖ ^ 5) • γ t₀) t₀ := by
  have h := (hasFDerivAt_neg_inv_norm_cube_smul h0).comp_hasDerivAt t₀ hγ
  have hder :
      ((Matrix.toEuclideanLin
        (-(‖γ t₀‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖γ t₀‖ ^ 5) • vecOuterProd (γ t₀) (γ t₀))).toContinuousLinearMap) v =
      -(‖γ t₀‖ ^ 3)⁻¹ • v + (3 * inner ℝ (γ t₀) v / ‖γ t₀‖ ^ 5) • γ t₀ := by
    rw [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_vecOuterProd]
    have hid : Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
      simp [Matrix.toEuclideanLin]
    rw [hid, neg_smul, smul_smul]
    congr 2
    ring
  exact hder ▸ h

end Papers.arxiv_2402_19181

end

end
