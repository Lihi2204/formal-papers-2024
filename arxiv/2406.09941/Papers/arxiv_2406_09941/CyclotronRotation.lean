module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Cross Product and Cyclotron Rotation Isometries (`arXiv:2406.09941`)

Develops the three-dimensional Euclidean coordinate API, cross product `euclidCross`, and axial
cyclotron `SO(3)` rotation family `cyclotronRotMatrix` / `cyclotronRotEquiv` on
`EuclideanSpace ℝ (Fin 3)`, including group addition, Lebesgue volume preservation, time
derivatives, and Lipschitz trajectory bounds.

## Main declarations

- `euclidVec3`, `zAxisVec`, `euclidCross`, `norm_euclidCross_le`, `contDiff_euclidCross`,
  `continuous_euclidCross`.
- `cyclotronRotMatrix`, `det_cyclotronRotMatrix`, `cyclotronRotEquiv`, `cyclotronRotEquiv_add`,
  `measurePreserving_cyclotronRotEquiv`, `hasDerivAt_cyclotronRotEquiv`,
  `hasDerivAt_cyclotronRotEquiv_symm`, `hasDerivAt_cyclotronRotEquiv_comp`,
  `hasDerivAt_cyclotronRotEquiv_symm_comp`, `norm_cyclotronRotEquiv_sub_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 2.1,
  `\label{num:equ:PhysicalDomainToRotatingFrame}` (lines 358–366).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private noncomputable def euclidCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i

/-! ### 1. Three-dimensional Euclidean vectors and cross product -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three Cartesian coordinates. -/
noncomputable def euclidVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
theorem euclidVec3_def (x y z : ℝ) : euclidVec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp, grind =] theorem euclidVec3_apply_zero (x y z : ℝ) : euclidVec3 x y z 0 = x := rfl
@[simp, grind =] theorem euclidVec3_apply_one (x y z : ℝ) : euclidVec3 x y z 1 = y := rfl
@[simp, grind =] theorem euclidVec3_apply_two (x y z : ℝ) : euclidVec3 x y z 2 = z := rfl
@[simp, grind =] theorem euclidVec3_eta (v : EuclideanSpace ℝ (Fin 3)) :
    euclidVec3 (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem euclidVec3_zero : euclidVec3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
/-- Coordinatewise addition of three-dimensional Euclidean vectors. -/
theorem euclidVec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euclidVec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = euclidVec3 x₁ y₁ z₁ + euclidVec3 x₂ y₂ z₂ := by
  ext i; fin_cases i <;> rfl
/-- Coordinatewise subtraction of three-dimensional Euclidean vectors. -/
theorem euclidVec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euclidVec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) = euclidVec3 x₁ y₁ z₁ - euclidVec3 x₂ y₂ z₂ := by
  ext i; fin_cases i <;> rfl
/-- Coordinatewise negation of a three-dimensional Euclidean vector. -/
theorem euclidVec3_neg (x y z : ℝ) : euclidVec3 (-x) (-y) (-z) = -euclidVec3 x y z := by
  ext i; fin_cases i <;> rfl
/-- Coordinatewise scalar multiplication of a three-dimensional Euclidean vector. -/
theorem euclidVec3_smul (c x y z : ℝ) :
    euclidVec3 (c * x) (c * y) (c * z) = c • euclidVec3 x y z := by ext i; fin_cases i <;> rfl

private lemma euclidVec3_eq_sum_single (x y z : ℝ) :
    euclidVec3 x y z = x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
      y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) + z • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Euclidean inner product of two `euclidVec3` vectors in Cartesian coordinates. -/
theorem inner_euclidVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪euclidVec3 x₁ y₁ z₁, euclidVec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
/-- Squared Euclidean norm of `euclidVec3 x y z`. -/
theorem norm_sq_euclidVec3 (x y z : ℝ) : ‖euclidVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp

private lemma hasDerivAt_euclidVec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ euclidVec3 (f s) (g s) (h s)) (euclidVec3 f' g' h') t := by
  simp_rw [euclidVec3_eq_sum_single]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private lemma contDiff_euclidVec3_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g h : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) : ContDiff ℝ n (fun u ↦ euclidVec3 (f u) (g u) (h u)) := by
  simp_rw [euclidVec3_eq_sum_single]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

/-- Vector `(0, 0, ω)` aligned with the `z`-axis in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def zAxisVec (ω : ℝ) : EuclideanSpace ℝ (Fin 3) := euclidVec3 0 0 ω
theorem zAxisVec_def (ω : ℝ) : zAxisVec ω = euclidVec3 0 0 ω := rfl
@[simp, grind =] theorem zAxisVec_apply_zero (ω : ℝ) : zAxisVec ω 0 = 0 := rfl
@[simp, grind =] theorem zAxisVec_apply_one (ω : ℝ) : zAxisVec ω 1 = 0 := rfl
@[simp, grind =] theorem zAxisVec_apply_two (ω : ℝ) : zAxisVec ω 2 = ω := rfl
@[simp, grind =] theorem zAxisVec_zero : zAxisVec 0 = 0 := euclidVec3_zero
/-- Scalar multiplication of an axial vector scales its `z`-component. -/
theorem zAxisVec_smul (c ω : ℝ) : c • zAxisVec ω = zAxisVec (c * ω) := by
  rw [zAxisVec_def, zAxisVec_def, ← euclidVec3_smul, mul_zero]
/-- Negation of an axial vector negates its `z`-component. -/
theorem zAxisVec_neg (ω : ℝ) : zAxisVec (-ω) = -zAxisVec ω := by
  rw [← neg_one_mul, ← zAxisVec_smul, neg_one_smul]
@[simp] theorem norm_zAxisVec (ω : ℝ) : ‖zAxisVec ω‖ = |ω| := by
  have hsq : ‖zAxisVec ω‖ ^ 2 = |ω| ^ 2 := by rw [zAxisVec_def, norm_sq_euclidVec3, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, transported from `crossProduct`. -/
noncomputable def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := rfl
@[simp, grind =] theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
/-- Cartesian representation of `euclidCross u v` via `euclidVec3`. -/
theorem euclidCross_eq_euclidVec3 (u v : EuclideanSpace ℝ (Fin 3)) : euclidCross u v =
    euclidVec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := by
  ext i; fin_cases i <;> rfl
/-- Cross product of any vector with `zAxisVec ω` lies in the `(x, y)`-plane. -/
@[simp, grind =] theorem euclidCross_zAxisVec (v : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    euclidCross v (zAxisVec ω) = euclidVec3 (ω * v 1) (-ω * v 0) 0 := by
  ext i; fin_cases i <;> simp [mul_comm]
/-- Left additivity of `euclidCross`. -/
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring
/-- Right additivity of `euclidCross`. -/
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring
/-- Left scalar homogeneity of `euclidCross`. -/
theorem euclidCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring
/-- Right scalar homogeneity of `euclidCross`. -/
theorem euclidCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring
/-- Left subtraction linearity of `euclidCross`. -/
theorem euclidCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ - u₂) v = euclidCross u₁ v - euclidCross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring
/-- Right subtraction linearity of `euclidCross`. -/
theorem euclidCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ - v₂) = euclidCross u v₁ - euclidCross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem euclidCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross 0 v = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclidCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u 0 = 0 := by ext i; fin_cases i <;> simp
/-- Skew-symmetry of `euclidCross`. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    -euclidCross u v = euclidCross v u := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem euclidCross_self (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v v = 0 := by ext i; fin_cases i <;> simp <;> ring
/-- `euclidCross u v` is orthogonal to its first factor `u`. -/
@[simp] theorem inner_self_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
/-- `euclidCross u v` is orthogonal to its second factor `v`. -/
@[simp] theorem inner_euclidCross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
/-- Lagrange's identity for the squared Euclidean norm of `euclidCross u v`. -/
theorem norm_sq_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [euclidCross_eq_euclidVec3, norm_sq_euclidVec3, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
/-- Submultiplicativity of the Euclidean cross product norm: `‖u × v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_euclidCross_le (u v : EuclideanSpace ℝ (Fin 3)) : ‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖euclidCross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_euclidCross, mul_pow]; linarith [sq_nonneg (⟪u, v⟫_ℝ)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hsq
/-- Norm bound for the cross product with an axial vector `zAxisVec ω`. -/
theorem norm_euclidCross_zAxisVec_le (v : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    ‖euclidCross v (zAxisVec ω)‖ ≤ |ω| * ‖v‖ := by
  simpa [norm_zAxisVec, mul_comm] using norm_euclidCross_le v (zAxisVec ω)
/-- Smoothness (`ContDiff ℝ n`) of `euclidCross` as a map on the product space. -/
theorem contDiff_euclidCross {n : WithTop ℕ∞} : ContDiff ℝ n
    (fun uv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ euclidCross uv.1 uv.2) := by
  simp_rw [euclidCross_eq_euclidVec3]
  have p1 (i : Fin 3) : ContDiff ℝ n (fun uv : EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ uv.1 i) := (euclidCoord i).contDiff.comp contDiff_fst
  have p2 (i : Fin 3) : ContDiff ℝ n (fun uv : EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ uv.2 i) := (euclidCoord i).contDiff.comp contDiff_snd
  exact contDiff_euclidVec3_comp (((p1 1).mul (p2 2)).sub ((p1 2).mul (p2 1)))
    (((p1 2).mul (p2 0)).sub ((p1 0).mul (p2 2))) (((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0)))
/-- Joint continuity of the three-dimensional Euclidean cross product `euclidCross`. -/
theorem continuous_euclidCross : Continuous
    (fun uv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ euclidCross uv.1 uv.2) :=
  (contDiff_euclidCross (n := 0)).continuous

/-! ### 2. Axial cyclotron rotation matrix and `LinearIsometryEquiv` -/

/-- Axial cyclotron rotation matrix `D_ω(t)` about the `z`-axis at angular frequency `ω`. -/
noncomputable def cyclotronRotMatrix (ω t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![Real.cos (ω * t), -Real.sin (ω * t), 0],
    ![Real.sin (ω * t), Real.cos (ω * t), 0], ![0, 0, 1]]
theorem cyclotronRotMatrix_def (ω t : ℝ) : cyclotronRotMatrix ω t = Matrix.of
    ![![Real.cos (ω * t), -Real.sin (ω * t), 0],
      ![Real.sin (ω * t), Real.cos (ω * t), 0], ![0, 0, 1]] := rfl
@[simp] theorem cyclotronRotMatrix_zero (ω : ℝ) : cyclotronRotMatrix ω 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cyclotronRotMatrix_def]
/-- Angle-addition group law `D_ω(t₁ + t₂) = D_ω(t₁) D_ω(t₂)` for `cyclotronRotMatrix`. -/
theorem cyclotronRotMatrix_add (ω t₁ t₂ : ℝ) :
    cyclotronRotMatrix ω (t₁ + t₂) = cyclotronRotMatrix ω t₁ * cyclotronRotMatrix ω t₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cyclotronRotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, mul_add, Real.cos_add,
      Real.sin_add] <;> ring
/-- Orthogonality relation `D_ω(t)ᵀ = D_ω(-t)` for `cyclotronRotMatrix`. -/
theorem cyclotronRotMatrix_transpose (ω t : ℝ) :
    (cyclotronRotMatrix ω t).transpose = cyclotronRotMatrix ω (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cyclotronRotMatrix_def]
/-- Inverse relation `D_ω(t) D_ω(-t) = I` for `cyclotronRotMatrix`. -/
theorem cyclotronRotMatrix_mul_neg (ω t : ℝ) :
    cyclotronRotMatrix ω t * cyclotronRotMatrix ω (-t) = 1 := by
  rw [← cyclotronRotMatrix_add, add_neg_cancel, cyclotronRotMatrix_zero]
/-- Determinant `det D_ω(t) = 1`, showing `cyclotronRotMatrix ω t ∈ SO(3)`. -/
@[simp] theorem det_cyclotronRotMatrix (ω t : ℝ) : (cyclotronRotMatrix ω t).det = 1 := by
  rw [Matrix.det_fin_three]; simp [cyclotronRotMatrix_def]
  linear_combination Real.cos_sq_add_sin_sq (ω * t)

private lemma rot2d_inv_cancel (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    euclidVec3 (Real.cos (-θ) * (Real.cos θ * v 0 - Real.sin θ * v 1) -
        Real.sin (-θ) * (Real.sin θ * v 0 + Real.cos θ * v 1))
      (Real.sin (-θ) * (Real.cos θ * v 0 - Real.sin θ * v 1) +
        Real.cos (-θ) * (Real.sin θ * v 0 + Real.cos θ * v 1)) (v 2) = v := by
  ext i; fin_cases i
  · simp [Real.cos_neg, Real.sin_neg]; linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  · simp [Real.cos_neg, Real.sin_neg]; linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  · rfl

/-- Axial cyclotron rotation `D_ω(t)` bundled as a linear isometric equivalence on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cyclotronRotEquiv (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := euclidVec3 (Real.cos (ω * t) * v 0 - Real.sin (ω * t) * v 1)
    (Real.sin (ω * t) * v 0 + Real.cos (ω * t) * v 1) (v 2)
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  invFun v := euclidVec3 (Real.cos (ω * (-t)) * v 0 - Real.sin (ω * (-t)) * v 1)
    (Real.sin (ω * (-t)) * v 0 + Real.cos (ω * (-t)) * v 1) (v 2)
  left_inv v := by simpa [mul_neg] using rot2d_inv_cancel (ω * t) v
  right_inv v := by simpa [mul_neg] using rot2d_inv_cancel (-(ω * t)) v
  norm_map' v := by
    have hsq : ‖euclidVec3 (Real.cos (ω * t) * v 0 - Real.sin (ω * t) * v 1)
        (Real.sin (ω * t) * v 0 + Real.cos (ω * t) * v 1) (v 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_euclidVec3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq (ω * t)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem cyclotronRotEquiv_apply (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω t v = euclidVec3 (Real.cos (ω * t) * v 0 - Real.sin (ω * t) * v 1)
      (Real.sin (ω * t) * v 0 + Real.cos (ω * t) * v 1) (v 2) := rfl
@[simp, grind =] theorem cyclotronRotEquiv_apply_zero (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω t v 0 = Real.cos (ω * t) * v 0 - Real.sin (ω * t) * v 1 := rfl
@[simp, grind =] theorem cyclotronRotEquiv_apply_one (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω t v 1 = Real.sin (ω * t) * v 0 + Real.cos (ω * t) * v 1 := rfl
@[simp, grind =] theorem cyclotronRotEquiv_apply_two (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω t v 2 = v 2 := rfl
/-- Bridge between `cyclotronRotEquiv` and matrix-vector multiplication by `cyclotronRotMatrix`. -/
theorem ofLp_cyclotronRotEquiv (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (cyclotronRotEquiv ω t v).ofLp = (cyclotronRotMatrix ω t).mulVec v.ofLp := by
  ext i; fin_cases i
  · simp [cyclotronRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  · simp [cyclotronRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [cyclotronRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem cyclotronRotEquiv_zero (ω : ℝ) :
    cyclotronRotEquiv ω 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v i; fin_cases i <;> simp
@[simp] theorem cyclotronRotEquiv_zero_freq (t : ℝ) :
    cyclotronRotEquiv 0 t = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v i; fin_cases i <;> simp
/-- The inverse of `cyclotronRotEquiv ω t` is rotation by `-t`. -/
theorem cyclotronRotEquiv_symm (ω t : ℝ) :
    (cyclotronRotEquiv ω t).symm = cyclotronRotEquiv ω (-t) := by ext v i; fin_cases i <;> rfl
/-- Negating the angular frequency `ω` equals negating the time argument `t`. -/
theorem cyclotronRotEquiv_neg_freq (ω t : ℝ) :
    cyclotronRotEquiv (-ω) t = cyclotronRotEquiv ω (-t) := by ext v i; fin_cases i <;> simp
/-- One-parameter group law `D_ω(t₁ + t₂) v = D_ω(t₁) (D_ω(t₂) v)`. -/
theorem cyclotronRotEquiv_add (ω t₁ t₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω (t₁ + t₂) v = cyclotronRotEquiv ω t₁ (cyclotronRotEquiv ω t₂ v) := by
  ext i; fin_cases i
  · simp [mul_add, Real.cos_add, Real.sin_add]; ring
  · simp [mul_add, Real.cos_add, Real.sin_add]; ring
  · simp
/-- Time-difference law `D_ω(t₁ - t₂) v = D_ω(t₁) (D_ω(t₂)⁻¹ v)`. -/
theorem cyclotronRotEquiv_sub (ω t₁ t₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω (t₁ - t₂) v =
      cyclotronRotEquiv ω t₁ ((cyclotronRotEquiv ω t₂).symm v) := by
  rw [sub_eq_add_neg, cyclotronRotEquiv_add, cyclotronRotEquiv_symm]
@[simp, grind =] theorem cyclotronRotEquiv_zAxisVec (ω t c : ℝ) :
    cyclotronRotEquiv ω t (zAxisVec c) = zAxisVec c := by ext i; fin_cases i <;> simp
/-- `cyclotronRotEquiv` preserves the Euclidean norm. -/
theorem norm_cyclotronRotEquiv (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclotronRotEquiv ω t v‖ = ‖v‖ := (cyclotronRotEquiv ω t).norm_map v
/-- Axial rotation commutes with taking the cross product against `zAxisVec c`. -/
theorem euclidCross_cyclotronRotEquiv_zAxisVec (ω t c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (cyclotronRotEquiv ω t v) (zAxisVec c) =
      cyclotronRotEquiv ω t (euclidCross v (zAxisVec c)) := by
  ext i; fin_cases i <;> simp <;> ring
/-- Axial cyclotron rotation preserves 3D Lebesgue measure `volume`. -/
theorem measurePreserving_cyclotronRotEquiv (ω t : ℝ) :
    MeasurePreserving (cyclotronRotEquiv ω t) volume volume :=
  (cyclotronRotEquiv ω t).measurePreserving
/-- Joint `C^n` smoothness of `(s, v) ↦ cyclotronRotEquiv ω s v`. -/
theorem contDiff_cyclotronRotEquiv {n : WithTop ℕ∞} (ω : ℝ) :
    ContDiff ℝ n (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω sv.1 sv.2) := by
  simp_rw [cyclotronRotEquiv_apply]
  have hθ : ContDiff ℝ n (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ω * sv.1) :=
    contDiff_const.mul contDiff_fst
  have hv (i : Fin 3) : ContDiff ℝ n (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sv.2 i) :=
    (euclidCoord i).contDiff.comp contDiff_snd
  exact contDiff_euclidVec3_comp
    (((Real.contDiff_cos.comp hθ).mul (hv 0)).sub ((Real.contDiff_sin.comp hθ).mul (hv 1)))
    (((Real.contDiff_sin.comp hθ).mul (hv 0)).add ((Real.contDiff_cos.comp hθ).mul (hv 1))) (hv 2)

private lemma continuous_cyclotronRotEquiv (ω : ℝ) :
    Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω sv.1 sv.2) :=
  (contDiff_cyclotronRotEquiv (n := 0) ω).continuous

private lemma continuous_cyclotronRotEquiv_symm (ω : ℝ) : Continuous
    (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (cyclotronRotEquiv ω sv.1).symm sv.2) := by
  have heq : (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (cyclotronRotEquiv ω sv.1).symm sv.2) =
      (fun sv ↦ cyclotronRotEquiv (-ω) sv.1 sv.2) := by
    funext sv; rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
  rw [heq]; exact continuous_cyclotronRotEquiv (-ω)

/-- Continuity on a set `s` of `t ↦ cyclotronRotEquiv ω t (g t)` for continuous `g`. -/
theorem continuousOn_cyclotronRotEquiv_comp (ω : ℝ) (s : Set ℝ)
    {V : ℝ → EuclideanSpace ℝ (Fin 3)} (hV : ContinuousOn V s) :
    ContinuousOn (fun t ↦ cyclotronRotEquiv ω t (V t)) s :=
  Continuous.comp_continuousOn (g := fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    cyclotronRotEquiv ω sv.1 sv.2) (f := fun t ↦ (t, V t))
    (continuous_cyclotronRotEquiv ω) (continuousOn_id.prodMk hV)

/-- Continuity on a set `s` of `t ↦ (cyclotronRotEquiv ω t).symm (g t)` for continuous `g`. -/
theorem continuousOn_cyclotronRotEquiv_symm_comp (ω : ℝ) (s : Set ℝ)
    {V : ℝ → EuclideanSpace ℝ (Fin 3)} (hV : ContinuousOn V s) :
    ContinuousOn (fun t ↦ (cyclotronRotEquiv ω t).symm (V t)) s :=
  Continuous.comp_continuousOn (g := fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    (cyclotronRotEquiv ω sv.1).symm sv.2) (f := fun t ↦ (t, V t))
    (continuous_cyclotronRotEquiv_symm ω) (continuousOn_id.prodMk hV)

/-- Exact time derivative `d/dt (D_ω(t) v) = -D_ω(t) (v × (ω e_z))`. -/
theorem hasDerivAt_cyclotronRotEquiv (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ cyclotronRotEquiv ω s v)
      (-cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) t := by
  simp_rw [cyclotronRotEquiv_apply]
  have hθ : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hcos := (Real.hasDerivAt_cos (ω * t)).comp t hθ
  have hsin := (Real.hasDerivAt_sin (ω * t)).comp t hθ
  refine (hasDerivAt_euclidVec3 ((hcos.mul_const (v 0)).sub (hsin.mul_const (v 1)))
    ((hsin.mul_const (v 0)).add (hcos.mul_const (v 1))) (hasDerivAt_const t (v 2))).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

/-- Exact time derivative `d/dt (D_ω(t)⁻¹ v) = (D_ω(t)⁻¹ v) × (ω e_z)`. -/
theorem hasDerivAt_cyclotronRotEquiv_symm (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ (cyclotronRotEquiv ω s).symm v)
      (euclidCross ((cyclotronRotEquiv ω t).symm v) (zAxisVec ω)) t := by
  have heq : (fun s ↦ (cyclotronRotEquiv ω s).symm v) = (fun s ↦ cyclotronRotEquiv (-ω) s v) := by
    funext s; rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
  rw [heq]; refine (hasDerivAt_cyclotronRotEquiv (-ω) t v).congr_deriv ?_
  rw [← euclidCross_cyclotronRotEquiv_zAxisVec, cyclotronRotEquiv_neg_freq,
    ← cyclotronRotEquiv_symm]
  ext i; fin_cases i <;> simp

/-- Product rule for applying `cyclotronRotEquiv ω s` along a differentiable curve `V`. -/
theorem hasDerivAt_cyclotronRotEquiv_comp {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {V' : EuclideanSpace ℝ (Fin 3)} (ω t : ℝ) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ cyclotronRotEquiv ω s (V s))
      (-cyclotronRotEquiv ω t (euclidCross (V t) (zAxisVec ω)) + cyclotronRotEquiv ω t V') t := by
  simp_rw [cyclotronRotEquiv_apply]
  have hθ : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hcos := (Real.hasDerivAt_cos (ω * t)).comp t hθ
  have hsin := (Real.hasDerivAt_sin (ω * t)).comp t hθ
  have hv (i : Fin 3) : HasDerivAt (fun s ↦ V s i) (V' i) t :=
    (euclidCoord i).hasFDerivAt.comp_hasDerivAt t hV
  refine (hasDerivAt_euclidVec3 ((hcos.mul (hv 0)).sub (hsin.mul (hv 1)))
    ((hsin.mul (hv 0)).add (hcos.mul (hv 1))) (hv 2)).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

/-- Time derivative of `(cyclotronRotEquiv ω t).symm (V t)` along a differentiable curve `V`. -/
theorem hasDerivAt_cyclotronRotEquiv_symm_comp {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {V' : EuclideanSpace ℝ (Fin 3)} (ω t : ℝ) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ (cyclotronRotEquiv ω s).symm (V s))
      (euclidCross ((cyclotronRotEquiv ω t).symm (V t)) (zAxisVec ω) +
        (cyclotronRotEquiv ω t).symm V') t := by
  have heq : (fun s ↦ (cyclotronRotEquiv ω s).symm (V s)) =
      (fun s ↦ cyclotronRotEquiv (-ω) s (V s)) := by
    funext s; rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
  rw [heq]; refine (hasDerivAt_cyclotronRotEquiv_comp (-ω) t hV).congr_deriv ?_
  rw [← euclidCross_cyclotronRotEquiv_zAxisVec, cyclotronRotEquiv_neg_freq,
    ← cyclotronRotEquiv_symm, zAxisVec_neg, ← neg_one_smul ℝ (zAxisVec ω),
    euclidCross_smul_right, neg_one_smul, neg_neg]

/-- Lipschitz time-increment bound `‖D_ω(t₂) v - D_ω(t₁) v‖ ≤ |ω| * |t₂ - t₁| * ‖v‖`. -/
theorem norm_cyclotronRotEquiv_sub_le (ω t₁ t₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclotronRotEquiv ω t₂ v - cyclotronRotEquiv ω t₁ v‖ ≤ |ω| * |t₂ - t₁| * ‖v‖ := by
  have hderiv : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt (fun r ↦ cyclotronRotEquiv ω r v)
      (-cyclotronRotEquiv ω s (euclidCross v (zAxisVec ω))) univ s :=
    fun s _ ↦ (hasDerivAt_cyclotronRotEquiv ω s v).hasDerivWithinAt
  have hbound : ∀ s ∈ (univ : Set ℝ),
      ‖-cyclotronRotEquiv ω s (euclidCross v (zAxisVec ω))‖ ≤ |ω| * ‖v‖ := fun s _ ↦ by
    rw [norm_neg, norm_cyclotronRotEquiv]; exact norm_euclidCross_zAxisVec_le v ω
  simpa only [Real.norm_eq_abs, mul_right_comm (|ω|) (‖v‖) (|t₂ - t₁|)] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (mem_univ t₁) (mem_univ t₂)

/-- Deviation from the identity bound `‖D_ω(t) v - v‖ ≤ |ω| * |t| * ‖v‖`. -/
theorem norm_cyclotronRotEquiv_sub_self_le (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclotronRotEquiv ω t v - v‖ ≤ |ω| * |t| * ‖v‖ := by
  simpa using norm_cyclotronRotEquiv_sub_le ω 0 t v

end Papers.arxiv_2406_09941
