module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2405_02182.ModelDefs
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Face-Oriented Numerical Flux Rotation and Face DOF Reduction

Formalizes Section 3.2 (face-oriented numerical flux) of Ho and Shumlak (`arXiv:2405.02182`):
1. The right-handed orthonormal face frame `(n, b, t)` with `t = n × b`, its `Orthonormal`
   realization in `EuclideanSpace ℝ (Fin 3)`, the face rotation matrix
   `faceRotationMatrix n b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`, coordinate transforms
   `toFaceCoords`, and adjacent-face sign reversal.
2. The scalar and vector diffusion central numerical fluxes in global and rotated face
   coordinates, plus a concrete counterexample (erratum at lines 628–629) showing that
   literal isotropic scalar stabilization `τ > 0` leaves nonzero tangential flux components.
3. Normal-stabilized diffusion flux (`τ (n · (q⁻ - λ)) n`), elimination of the two tangential
   face DOFs, rotation covariance of `viscousStressTensor`, and the two-fluid scalar-field
   reduction from `42` element scalar fields to `34` face scalar fields (`8` eliminated).

## Main declarations

* `Papers.arxiv_2405_02182.faceTangent`, `Papers.arxiv_2405_02182.orthonormal_faceFrame`.
* `Papers.arxiv_2405_02182.faceRotationMatrix`,
  `Papers.arxiv_2405_02182.faceRotationMatrix_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2405_02182.toFaceCoords`,
  `Papers.arxiv_2405_02182.fromFaceCoords_toFaceCoords`.
* `Papers.arxiv_2405_02182.diffusionCentralFluxScalar`,
  `Papers.arxiv_2405_02182.diffusionCentralFluxVec`,
  `Papers.arxiv_2405_02182.diffusionNormalStabFluxVec`.
* `Papers.arxiv_2405_02182.erratum_line628_tangential_flux_nonzero`,
  `Papers.arxiv_2405_02182.toFaceCoords_diffusionNormalStabFluxVec`,
  `Papers.arxiv_2405_02182.toFaceCoords_viscousStressTensor_mulVec_normal`.

## Source correspondence

* `siam_tf_hdg_paper.tex`, Section 3.2, lines 572–635, and
  `figures/mesh/coord_system.pdf`.
-/

namespace Papers.arxiv_2405_02182

open Matrix

public section

noncomputable section

/-! ### Right-Handed Face Orthonormal Frame and `SO(3)` Rotation -/

/-- Tangent vector `t = n × b` completing the right-handed face frame `(n, b, t)`. -/
def faceTangent (n b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  n ⨯₃ b

/-- Definitional unfolding of `faceTangent`. -/
theorem faceTangent_def :
    faceTangent = fun n b : Fin 3 → ℝ ↦ n ⨯₃ b := by
  rfl

/-- Componentwise evaluation of `faceTangent`. -/
@[simp]
theorem faceTangent_apply (n b : Fin 3 → ℝ) (i : Fin 3) :
    faceTangent n b i = (n ⨯₃ b) i := by
  rfl

/-- `faceTangent n b` has unit norm whenever `n` and `b` are orthonormal. -/
theorem faceTangent_dot_self {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) : faceTangent n b ⬝ᵥ faceTangent n b = 1 := by
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  rw [faceTangent_def]
  dsimp only
  rw [cross_dot_cross, hn, hb, hnb, hbn]
  ring

/-- The normal vector `n` is orthogonal to `faceTangent n b`. -/
theorem dot_faceTangent_left (n b : Fin 3 → ℝ) :
    n ⬝ᵥ faceTangent n b = 0 := by
  exact dot_self_cross n b

/-- The binormal vector `b` is orthogonal to `faceTangent n b`. -/
theorem dot_faceTangent_right (n b : Fin 3 → ℝ) :
    b ⬝ᵥ faceTangent n b = 0 := by
  exact dot_cross_self n b

/-- The triple `![n, b, n × b]` forms an orthonormal family in `EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal_faceFrame {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) :
    Orthonormal ℝ (fun i : Fin 3 ↦ WithLp.toLp 2 (![n, b, faceTangent n b] i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_toLp_toLp]
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  have htn : faceTangent n b ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_faceTangent_left]
  have htb : faceTangent n b ⬝ᵥ b = 0 := by rw [dotProduct_comm, dot_faceTangent_right]
  have htt : faceTangent n b ⬝ᵥ faceTangent n b = 1 := faceTangent_dot_self hn hb hnb
  have hnt : n ⬝ᵥ faceTangent n b = 0 := dot_faceTangent_left n b
  have hbt : b ⬝ᵥ faceTangent n b = 0 := dot_faceTangent_right n b
  fin_cases i <;> fin_cases j <;>
    simp [star_trivial, hn, hb, hnb, hbn, htn, htb, htt, hnt, hbt]

/-- Orthogonal rotation matrix whose columns are `(n, b, n × b)`. -/
def faceRotationMatrix (n b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ ![n, b, faceTangent n b] j i

/-- Definitional unfolding of `faceRotationMatrix`. -/
theorem faceRotationMatrix_def :
    faceRotationMatrix =
      fun n b : Fin 3 → ℝ ↦ Matrix.of fun i j : Fin 3 ↦ ![n, b, faceTangent n b] j i := by
  rfl

/-- Entrywise evaluation of `faceRotationMatrix`. -/
@[simp]
theorem faceRotationMatrix_apply (n b : Fin 3 → ℝ) (i j : Fin 3) :
    faceRotationMatrix n b i j = ![n, b, faceTangent n b] j i := by
  rfl

/-- The columns of `faceRotationMatrix n b` are orthonormal: `Qᵀ * Q = 1`. -/
theorem faceRotationMatrix_transpose_mul_self {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hb : b ⬝ᵥ b = 1) (hnb : n ⬝ᵥ b = 0) :
    (faceRotationMatrix n b)ᵀ * faceRotationMatrix n b = 1 := by
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  have htn : faceTangent n b ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_faceTangent_left]
  have htb : faceTangent n b ⬝ᵥ b = 0 := by rw [dotProduct_comm, dot_faceTangent_right]
  have htt : faceTangent n b ⬝ᵥ faceTangent n b = 1 := faceTangent_dot_self hn hb hnb
  have hnt : n ⬝ᵥ faceTangent n b = 0 := dot_faceTangent_left n b
  have hbt : b ⬝ᵥ faceTangent n b = 0 := dot_faceTangent_right n b
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hent :
      (∑ k : Fin 3, (faceRotationMatrix n b)ᵀ i k * faceRotationMatrix n b k j) =
        ![n, b, faceTangent n b] i ⬝ᵥ ![n, b, faceTangent n b] j := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hent]
  fin_cases i <;> fin_cases j <;>
    simp [hn, hb, hnb, hbn, htn, htb, htt, hnt, hbt]

/-- The right-handed face rotation matrix has determinant `1`. -/
theorem faceRotationMatrix_det {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) : (faceRotationMatrix n b).det = 1 := by
  have htr : (faceRotationMatrix n b)ᵀ = ![n, b, faceTangent n b] := by
    ext i j
    fin_cases i <;> simp
  rw [← Matrix.det_transpose, htr, ← triple_product_eq_det]
  rw [triple_product_permutation, triple_product_permutation]
  exact faceTangent_dot_self hn hb hnb

/-- The face rotation matrix belongs to `SO(3)`. -/
theorem faceRotationMatrix_mem_specialOrthogonalGroup {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hb : b ⬝ᵥ b = 1) (hnb : n ⬝ᵥ b = 0) :
    faceRotationMatrix n b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨faceRotationMatrix_transpose_mul_self hn hb hnb, faceRotationMatrix_det hn hb hnb⟩

/-- Right orthogonality `Q * Qᵀ = 1` of the face rotation matrix. -/
theorem faceRotationMatrix_mul_transpose {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) :
    faceRotationMatrix n b * (faceRotationMatrix n b)ᵀ = 1 := by
  have hSO := faceRotationMatrix_mem_specialOrthogonalGroup hn hb hnb
  simpa [Matrix.star_eq_conjTranspose] using hSO.1.2

/-- Rotate a global vector `v` into the local face frame `(n, b, n × b)`: `Qᵀ v`. -/
def toFaceCoords (n b v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (faceRotationMatrix n b)ᵀ *ᵥ v

/-- Definitional unfolding of `toFaceCoords`. -/
theorem toFaceCoords_def :
    toFaceCoords = fun n b v : Fin 3 → ℝ ↦ (faceRotationMatrix n b)ᵀ *ᵥ v := by
  rfl

/-- Explicit three-component formula `[n · v, b · v, (n × b) · v]` for `toFaceCoords`. -/
theorem toFaceCoords_eq_vec3 (n b v : Fin 3 → ℝ) :
    toFaceCoords n b v = ![n ⬝ᵥ v, b ⬝ᵥ v, faceTangent n b ⬝ᵥ v] := by
  ext i
  fin_cases i <;> simp [toFaceCoords, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Componentwise evaluation of `toFaceCoords`. -/
@[simp]
theorem toFaceCoords_apply (n b v : Fin 3 → ℝ) (i : Fin 3) :
    toFaceCoords n b v i = ![n, b, faceTangent n b] i ⬝ᵥ v := by
  rw [toFaceCoords_eq_vec3]
  fin_cases i <;> rfl

/-- Rotating from face coordinates back to global coordinates recovers `v`: `Q (Qᵀ v) = v`. -/
theorem fromFaceCoords_toFaceCoords {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) (v : Fin 3 → ℝ) :
    faceRotationMatrix n b *ᵥ toFaceCoords n b v = v := by
  rw [toFaceCoords_def]
  dsimp only
  rw [Matrix.mulVec_mulVec, faceRotationMatrix_mul_transpose hn hb hnb, Matrix.one_mulVec]

/-- Mapping face coordinates to global coordinates and back recovers `w`: `Qᵀ (Q w) = w`. -/
theorem toFaceCoords_fromFaceCoords {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) (w : Fin 3 → ℝ) :
    toFaceCoords n b (faceRotationMatrix n b *ᵥ w) = w := by
  rw [toFaceCoords_def]
  dsimp only
  rw [Matrix.mulVec_mulVec, faceRotationMatrix_transpose_mul_self hn hb hnb, Matrix.one_mulVec]

/-- Face-frame rotation preserves the Euclidean dot product. -/
theorem toFaceCoords_dotProduct {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) (u v : Fin 3 → ℝ) :
    toFaceCoords n b u ⬝ᵥ toFaceCoords n b v = u ⬝ᵥ v := by
  rw [toFaceCoords_def]
  dsimp only
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    faceRotationMatrix_mul_transpose hn hb hnb, Matrix.one_mulVec]

/-- Face-frame rotation preserves the cross product since `Qᵀ ∈ SO(3)`. -/
theorem toFaceCoords_cross {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) (u v : Fin 3 → ℝ) :
    toFaceCoords n b u ⨯₃ toFaceCoords n b v = toFaceCoords n b (u ⨯₃ v) := by
  have hSO := faceRotationMatrix_mem_specialOrthogonalGroup hn hb hnb
  have hQT : (faceRotationMatrix n b)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hSO.1, by
      rw [Matrix.det_transpose]; exact hSO.2⟩
  simpa only [toFaceCoords_def] using
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hQT u v

/-- Adjacent-face orientation with both `n` and `b` negated preserves `t = n × b`. -/
theorem faceTangent_neg_neg (n b : Fin 3 → ℝ) :
    faceTangent (-n) (-b) = faceTangent n b := by
  simp [faceTangent]

/-- Adjacent-face orientation with `n` negated and `b` fixed negates `t = n × b`. -/
theorem faceTangent_neg_left (n b : Fin 3 → ℝ) :
    faceTangent (-n) b = -faceTangent n b := by
  simp [faceTangent]

/-- Coordinate transform under `(-n, -b)`: normal and binormal flip sign, tangent is fixed. -/
theorem toFaceCoords_neg_neg (n b v : Fin 3 → ℝ) :
    toFaceCoords (-n) (-b) v = ![-(n ⬝ᵥ v), -(b ⬝ᵥ v), faceTangent n b ⬝ᵥ v] := by
  rw [toFaceCoords_eq_vec3, faceTangent_neg_neg]
  simp [neg_dotProduct]

/-- Coordinate transform under `(-n, b)`: normal and tangent flip sign, binormal is fixed. -/
theorem toFaceCoords_neg_left (n b v : Fin 3 → ℝ) :
    toFaceCoords (-n) b v = ![-(n ⬝ᵥ v), b ⬝ᵥ v, -(faceTangent n b ⬝ᵥ v)] := by
  rw [toFaceCoords_eq_vec3, faceTangent_neg_left]
  simp [neg_dotProduct]

/-- Non-axis-aligned tilted orthonormal face frame `n = (3/5, 4/5, 0)`, `b = (-4/5, 3/5, 0)`
lies in `SO(3)` (non-vacuity witness). -/
theorem tiltedFaceFrame_mem_SO3 :
    let n : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
    let b : Fin 3 → ℝ := ![-4 / 5, 3 / 5, 0]
    n ⬝ᵥ n = 1 ∧ b ⬝ᵥ b = 1 ∧ n ⬝ᵥ b = 0 ∧
      faceRotationMatrix n b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro n b
  have hn : n ⬝ᵥ n = 1 := by simp [n, dotProduct, Fin.sum_univ_three]; norm_num
  have hb : b ⬝ᵥ b = 1 := by simp [b, dotProduct, Fin.sum_univ_three]; norm_num
  have hnb : n ⬝ᵥ b = 0 := by simp [n, b, dotProduct, Fin.sum_univ_three]; norm_num
  exact ⟨hn, hb, hnb, faceRotationMatrix_mem_specialOrthogonalGroup hn hb hnb⟩

/-! ### Linear Diffusion Central Flux, Line 628–629 Erratum, and DOF Reduction -/

/-- Scalar equation numerical flux `λ_γ · n⁻ + τ (q⁻_φ - λ_φ)` for linear diffusion
(eq. 612). -/
def diffusionCentralFluxScalar (n : Fin 3 → ℝ) (τ qPhiMinus lamPhi : ℝ)
    (lamGamma : Fin 3 → ℝ) : ℝ :=
  lamGamma ⬝ᵥ n + τ * (qPhiMinus - lamPhi)

/-- Definitional unfolding of `diffusionCentralFluxScalar`. -/
theorem diffusionCentralFluxScalar_def :
    diffusionCentralFluxScalar =
      fun n τ qPhiMinus lamPhi lamGamma ↦ lamGamma ⬝ᵥ n + τ * (qPhiMinus - lamPhi) := by
  rfl

/-- Vector equation numerical flux `-λ_φ n⁻ + τ (q⁻_γ - λ_γ)` with literal isotropic scalar
stabilization `τ > 0` (eqs. 604, 613–617). -/
def diffusionCentralFluxVec (n : Fin 3 → ℝ) (τ lamPhi : ℝ)
    (qGammaMinus lamGamma : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(lamPhi • n) + τ • (qGammaMinus - lamGamma)

/-- Definitional unfolding of `diffusionCentralFluxVec`. -/
theorem diffusionCentralFluxVec_def :
    diffusionCentralFluxVec =
      fun n τ lamPhi qGammaMinus lamGamma ↦ -(lamPhi • n) + τ • (qGammaMinus - lamGamma) := by
  rfl

/-- Componentwise evaluation of `diffusionCentralFluxVec`. -/
@[simp]
theorem diffusionCentralFluxVec_apply (n : Fin 3 → ℝ) (τ lamPhi : ℝ)
    (qGammaMinus lamGamma : Fin 3 → ℝ) (i : Fin 3) :
    diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma i =
      -(lamPhi * n i) + τ * (qGammaMinus i - lamGamma i) := by
  rfl

/-- Normal-stabilized vector equation numerical flux `(-λ_φ + τ (n · (q⁻_γ - λ_γ))) n`
obtained by projecting stabilization onto the face normal direction. -/
def diffusionNormalStabFluxVec (n : Fin 3 → ℝ) (τ lamPhi : ℝ)
    (qGammaMinus lamGamma : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-lamPhi + τ * (n ⬝ᵥ (qGammaMinus - lamGamma))) • n

/-- Definitional unfolding of `diffusionNormalStabFluxVec`. -/
theorem diffusionNormalStabFluxVec_def :
    diffusionNormalStabFluxVec =
      fun n τ lamPhi qGammaMinus lamGamma ↦
        (-lamPhi + τ * (n ⬝ᵥ (qGammaMinus - lamGamma))) • n := by
  rfl

/-- Componentwise evaluation of `diffusionNormalStabFluxVec`. -/
@[simp]
theorem diffusionNormalStabFluxVec_apply (n : Fin 3 → ℝ) (τ lamPhi : ℝ)
    (qGammaMinus lamGamma : Fin 3 → ℝ) (i : Fin 3) :
    diffusionNormalStabFluxVec n τ lamPhi qGammaMinus lamGamma i =
      (-lamPhi + τ * (n ⬝ᵥ (qGammaMinus - lamGamma))) * n i := by
  rfl

/-- Rotating the literal isotropic central vector flux (eq. 604) into the face frame `(n, b, t)`
retains nonzero tangential penalty terms `τ (q⁻_{γ_b} - λ_{γ_b})` and
`τ (q⁻_{γ_t} - λ_{γ_t})`. -/
theorem toFaceCoords_diffusionCentralFluxVec {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hnb : n ⬝ᵥ b = 0) (τ lamPhi : ℝ)
    (qGammaMinus lamGamma : Fin 3 → ℝ) :
    toFaceCoords n b (diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma) =
      ![-lamPhi + τ * (qGammaMinus ⬝ᵥ n - lamGamma ⬝ᵥ n),
        τ * (qGammaMinus ⬝ᵥ b - lamGamma ⬝ᵥ b),
        τ * (qGammaMinus ⬝ᵥ faceTangent n b - lamGamma ⬝ᵥ faceTangent n b)] := by
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  have htn : faceTangent n b ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_faceTangent_left]
  rw [toFaceCoords_eq_vec3, diffusionCentralFluxVec_def]
  dsimp only
  simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    hn, hbn, htn, mul_one, mul_zero, neg_zero, zero_add]
  ext i
  fin_cases i <;> simp [dotProduct_comm]

/-- Adjacent-face flux rotation with outward/inward normal `n⁻ = sgn • n` (`sgn = ±1`),
matching the `±` and `∓` signs of eqs. (625) and (627) while retaining tangential penalty terms
under literal isotropic `τ`. -/
theorem toFaceCoords_diffusionCentralFlux_signed {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hnb : n ⬝ᵥ b = 0) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (τ qPhiMinus lamPhi : ℝ) (qGammaMinus lamGamma : Fin 3 → ℝ) :
    diffusionCentralFluxScalar (sgn • n) τ qPhiMinus lamPhi lamGamma =
        sgn * (lamGamma ⬝ᵥ n) + τ * (qPhiMinus - lamPhi) ∧
      toFaceCoords n b (diffusionCentralFluxVec (sgn • n) τ lamPhi qGammaMinus lamGamma) =
        ![-(sgn * lamPhi) + τ * (qGammaMinus ⬝ᵥ n - lamGamma ⬝ᵥ n),
          τ * (qGammaMinus ⬝ᵥ b - lamGamma ⬝ᵥ b),
          τ * (qGammaMinus ⬝ᵥ faceTangent n b - lamGamma ⬝ᵥ faceTangent n b)] := by
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  have htn : faceTangent n b ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_faceTangent_left]
  constructor
  · rw [diffusionCentralFluxScalar_def]
    dsimp only
    rw [dotProduct_smul, smul_eq_mul, mul_comm sgn]
  · rw [toFaceCoords_eq_vec3, diffusionCentralFluxVec_def]
    dsimp only
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      hn, hbn, htn, mul_one, mul_zero, neg_zero, zero_add]
    rcases hsgn with rfl | rfl <;> ext i <;> fin_cases i <;>
      simp [dotProduct_comm]

/-- **Erratum (lines 628–629)**: under the literal isotropic stabilization `τ = 1 > 0` of
eq. (604), a tangential jump `q⁻_γ - λ_γ = (0, 1, 0)` produces binormal flux component `1 ≠ 0`,
disproving the literal zero tangential entries stated in eqs. (628)–(629). -/
theorem erratum_line628_tangential_flux_nonzero :
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    let τ : ℝ := 1
    let lamPhi : ℝ := 0
    let qGammaMinus : Fin 3 → ℝ := ![0, 1, 0]
    let lamGamma : Fin 3 → ℝ := 0
    n ⬝ᵥ n = 1 ∧ b ⬝ᵥ b = 1 ∧ n ⬝ᵥ b = 0 ∧ 0 < τ ∧
      toFaceCoords n b (diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma) 1 ≠ 0 := by
  intro n b τ lamPhi qGammaMinus lamGamma
  have hn : n ⬝ᵥ n = 1 := by simp [n, dotProduct, Fin.sum_univ_three]
  have hb : b ⬝ᵥ b = 1 := by simp [b, dotProduct, Fin.sum_univ_three]
  have hnb : n ⬝ᵥ b = 0 := by simp [n, b, dotProduct, Fin.sum_univ_three]
  have hτ : (0 : ℝ) < τ := by norm_num [τ]
  have hrot := toFaceCoords_diffusionCentralFluxVec hn hnb τ lamPhi qGammaMinus lamGamma
  refine ⟨hn, hb, hnb, hτ, ?_⟩
  rw [hrot]
  simp [b, qGammaMinus, lamGamma, τ, dotProduct, Fin.sum_univ_three]

/-- **Erratum (line 629)**: under literal isotropic stabilization `τ = 1 > 0`, a tangent-direction
jump `q⁻_γ - λ_γ = (0, 0, 1)` produces tangent flux component `1 ≠ 0`. -/
theorem erratum_line629_tangent_flux_nonzero :
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    let τ : ℝ := 1
    let lamPhi : ℝ := 0
    let qGammaMinus : Fin 3 → ℝ := ![0, 0, 1]
    let lamGamma : Fin 3 → ℝ := 0
    n ⬝ᵥ n = 1 ∧ b ⬝ᵥ b = 1 ∧ n ⬝ᵥ b = 0 ∧ 0 < τ ∧
      toFaceCoords n b (diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma) 2 ≠ 0 := by
  intro n b τ lamPhi qGammaMinus lamGamma
  have hn : n ⬝ᵥ n = 1 := by simp [n, dotProduct, Fin.sum_univ_three]
  have hb : b ⬝ᵥ b = 1 := by simp [b, dotProduct, Fin.sum_univ_three]
  have hnb : n ⬝ᵥ b = 0 := by simp [n, b, dotProduct, Fin.sum_univ_three]
  have hτ : (0 : ℝ) < τ := by norm_num [τ]
  have hrot := toFaceCoords_diffusionCentralFluxVec hn hnb τ lamPhi qGammaMinus lamGamma
  refine ⟨hn, hb, hnb, hτ, ?_⟩
  rw [hrot]
  simp [n, b, faceTangent, cross_apply, qGammaMinus, lamGamma, τ, dotProduct, Fin.sum_univ_three]

/-- Under isotropic `τ > 0`, both tangential components of the rotated literal central flux vanish
if and only if the tangential trace `λ_γ` matches `q⁻_γ` along `b` and `t`. -/
theorem toFaceCoords_diffusionCentralFluxVec_tangential_zero_iff {n b : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hnb : n ⬝ᵥ b = 0) {τ : ℝ} (hτ : 0 < τ)
    (lamPhi : ℝ) (qGammaMinus lamGamma : Fin 3 → ℝ) :
    (toFaceCoords n b (diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma) 1 = 0 ∧
      toFaceCoords n b (diffusionCentralFluxVec n τ lamPhi qGammaMinus lamGamma) 2 = 0) ↔
      (qGammaMinus ⬝ᵥ b = lamGamma ⬝ᵥ b ∧
        qGammaMinus ⬝ᵥ faceTangent n b = lamGamma ⬝ᵥ faceTangent n b) := by
  rw [toFaceCoords_diffusionCentralFluxVec hn hnb]
  simp [hτ.ne', sub_eq_zero]

/-- With normal-only stabilization (`τ (n · (q⁻_γ - λ_γ)) n`), rotating into the face frame
produces exact zero tangential components `![∓λ_φ + τ(q⁻_{γ_n} - λ_{γ_n}), 0, 0]`, repairing
eqs. (625)–(632). -/
theorem toFaceCoords_diffusionNormalStabFluxVec {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hnb : n ⬝ᵥ b = 0) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (τ lamPhi : ℝ) (qGammaMinus lamGamma : Fin 3 → ℝ) :
    toFaceCoords n b (diffusionNormalStabFluxVec (sgn • n) τ lamPhi qGammaMinus lamGamma) =
      ![-(sgn * lamPhi) + τ * (qGammaMinus ⬝ᵥ n - lamGamma ⬝ᵥ n), 0, 0] := by
  have hbn : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
  have htn : faceTangent n b ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_faceTangent_left]
  rw [toFaceCoords_eq_vec3, diffusionNormalStabFluxVec_def]
  dsimp only
  simp only [dotProduct_smul, smul_eq_mul, hn, hbn, htn, mul_one, mul_zero]
  rw [dotProduct_sub]
  rcases hsgn with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [dotProduct_comm]; ring

/-- Both scalar and normal-stabilized vector diffusion fluxes are invariant under changing the
tangential components of `λ_γ`, eliminating two face scalar DOFs. -/
theorem diffusionNormalStabFlux_indep_tangential (n : Fin 3 → ℝ) (τ qPhiMinus lamPhi : ℝ)
    (qGammaMinus lamGamma₁ lamGamma₂ : Fin 3 → ℝ) (h : lamGamma₁ ⬝ᵥ n = lamGamma₂ ⬝ᵥ n) :
    diffusionCentralFluxScalar n τ qPhiMinus lamPhi lamGamma₁ =
        diffusionCentralFluxScalar n τ qPhiMinus lamPhi lamGamma₂ ∧
      diffusionNormalStabFluxVec n τ lamPhi qGammaMinus lamGamma₁ =
        diffusionNormalStabFluxVec n τ lamPhi qGammaMinus lamGamma₂ := by
  rw [diffusionCentralFluxScalar_def, diffusionNormalStabFluxVec_def]
  dsimp only
  rw [h, dotProduct_sub, dotProduct_sub, dotProduct_comm n lamGamma₁,
    dotProduct_comm n lamGamma₂, h]
  exact ⟨rfl, rfl⟩

/-! ### Viscous Stress Rotation and Two-Fluid Scalar Field Reduction (`42 → 34`) -/

/-- Rotating a velocity gradient's `viscousStressTensor` into face coordinates preserves symmetry
and tracelessness (proved via `ModelDefs.isSymm_and_trace_viscousStressTensor`). -/
theorem faceRotation_viscousStressTensor_isSymm_and_trace {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hb : b ⬝ᵥ b = 1) (hnb : n ⬝ᵥ b = 0) (gradU : Matrix (Fin 3) (Fin 3) ℝ) :
    let WFace := (faceRotationMatrix n b)ᵀ * viscousStressTensor gradU * faceRotationMatrix n b
    WFace.IsSymm ∧ WFace.trace = 0 := by
  intro WFace
  set Q := faceRotationMatrix n b
  have hQQT : Q * Qᵀ = 1 := faceRotationMatrix_mul_transpose hn hb hnb
  obtain ⟨hsym, htr⟩ := isSymm_and_trace_viscousStressTensor gradU
  refine ⟨?_, ?_⟩
  · change WFaceᵀ = WFace
    simp only [WFace, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hsym.eq]
  · simp only [WFace]
    rw [Matrix.trace_mul_cycle, hQQT, Matrix.one_mul, htr]

/-- Normal viscous flux `W(∇u) n` rotated to the face frame `(n, b, t)` equals the first column
of `WFace = Qᵀ W(∇u) Q`, and by symmetry and tracelessness reduces to
`[-(WFace 1 1 + WFace 2 2), WFace 1 0, WFace 2 0]` — independent of the purely tangential
off-diagonal entry `WFace 1 2 = WFace 2 1`. -/
theorem toFaceCoords_viscousStressTensor_mulVec_normal {n b : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hb : b ⬝ᵥ b = 1) (hnb : n ⬝ᵥ b = 0) (gradU : Matrix (Fin 3) (Fin 3) ℝ) :
    let WFace := (faceRotationMatrix n b)ᵀ * viscousStressTensor gradU * faceRotationMatrix n b
    toFaceCoords n b (viscousStressTensor gradU *ᵥ n) =
      ![-(WFace 1 1 + WFace 2 2), WFace 1 0, WFace 2 0] := by
  intro WFace
  set Q := faceRotationMatrix n b
  have hsym_tr := faceRotation_viscousStressTensor_isSymm_and_trace hn hb hnb gradU
  have h00 : WFace 0 0 = -(WFace 1 1 + WFace 2 2) := by
    have htr : WFace.trace = 0 := hsym_tr.2
    rw [Matrix.trace_fin_three] at htr
    linarith
  have hn_col : n = Q *ᵥ ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [toFaceCoords_def]
  dsimp only
  have hmul :
      Qᵀ *ᵥ (viscousStressTensor gradU *ᵥ n) = WFace *ᵥ ![1, 0, 0] := by
    calc
      Qᵀ *ᵥ (viscousStressTensor gradU *ᵥ n)
        = Qᵀ *ᵥ (viscousStressTensor gradU *ᵥ (Q *ᵥ ![1, 0, 0])) := by rw [hn_col]
      _ = (Qᵀ * viscousStressTensor gradU * Q) *ᵥ ![1, 0, 0] := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = WFace *ᵥ ![1, 0, 0] := rfl
  change Qᵀ *ᵥ (viscousStressTensor gradU *ᵥ n) = _
  rw [hmul]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00]

/-- The normal flux `WFace *ᵥ e₀` of any symmetric traceless stress tensor in face coordinates
is independent of the purely tangential off-diagonal entries `WFace 1 2` and `WFace 2 1`. -/
theorem viscousStressTensor_normal_indep_offDiagTangential (W₁ W₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (h00 : W₁ 0 0 = W₂ 0 0) (h10 : W₁ 1 0 = W₂ 1 0) (h20 : W₁ 2 0 = W₂ 2 0) :
    W₁ *ᵥ ![1, 0, 0] = W₂ *ᵥ ![1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h10, h20]

/-- Two-fluid 3D HDG element and face scalar field accounting (line 634):
`6` primary scalars (`ρ_i, U_i, ρ_e, U_e, ψ, θ`) + `4` primary vectors (`p_i, p_e, E, B`) give
`18` primary fields; `2` species × (`9` velocity-gradient + `3` heat-flux) give `24` parabolic
auxiliary fields (`18 + 24 = 42` element scalar fields). Eliminating `2` tangential heat-flux
and `2` purely tangential off-diagonal velocity-gradient DOFs per species eliminates `8` face
scalar fields, leaving `42 - 8 = 34` face scalar fields. -/
theorem twoFluid_scalar_field_counts :
    let primaryFields : ℕ := 6 * 1 + 4 * 3
    let parabolicAuxFields : ℕ := 2 * (3 * 3 + 3)
    let elementFields : ℕ := primaryFields + parabolicAuxFields
    let eliminatedFaceFields : ℕ := 2 * (2 + 2)
    let faceFields : ℕ := elementFields - eliminatedFaceFields
    primaryFields = 18 ∧ parabolicAuxFields = 24 ∧ elementFields = 42 ∧
      eliminatedFaceFields = 8 ∧ faceFields = 34 := by
  decide

end

end

end Papers.arxiv_2405_02182
