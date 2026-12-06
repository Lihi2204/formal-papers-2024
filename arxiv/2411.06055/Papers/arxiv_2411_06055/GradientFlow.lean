module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelTangent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_06055.CircularMetric
public import Papers.arxiv_2411_06055.Defs
public import Papers.arxiv_2411_06055.RadonS2Coords
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stiefel and Spherical Gradient Flow for Linear Spherical Sliced Optimal Transport

Formalization of Algorithm 1 (`alg:lssot`, `L314–335`) and Appendix I (`L1574–1684`) of
`arXiv:2411.06055v1` under standard Lean axioms.

## Source correspondence & formalization notes

Covers Stiefel defining equation `mem_stiefelMatrixSet_iff_transpose_mul`, Frobenius
tangent projection `stiefelTangentProj_eq_starProjection`, polar retraction (`App I.1`), `k = 1`
sphere RGD (`App I.2`), Algorithm 1 redistribution (`alg:lssot`), MC-LSSOT gradients, spherical
coordinates on `𝕊²`, and disproofs of `eq:tangent_V`, `L1619`, `alg:lssot` (`L332`/`L334`),
`eq:C(X)_2`, `L1653`, and `eq:GD_LSSOT`.
-/

public section
namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal Matrix Matrix.Norms.Frobenius

/-! ## 1. Stiefel Manifold Riemannian Structure -/

/-- Dimension `d * k - (k + k.choose 2)` of the real Stiefel manifold `V_k(ℝᵈ)` (`L1582`). -/
def stiefelDim (d k : ℕ) : ℕ := d * k - (k + k.choose 2)
theorem stiefelDim_def : stiefelDim = fun d k ↦ d * k - (k + k.choose 2) := by rfl
@[simp, grind =]
theorem stiefelDim_apply (d k : ℕ) : stiefelDim d k = d * k - (k + k.choose 2) := by rfl
/-- Compatibility `stiefelDim d k = d * k - (k + 1).choose 2` with Stiefel chart dimension. -/
theorem stiefelDim_eq_choose_succ (d k : ℕ) : stiefelDim d k = d * k - (k + 1).choose 2 := by
  rw [stiefelDim_apply, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
/-- Specialization `stiefelDim d 1 = d - 1` for `𝕊^{d-1}` (`L1611`). -/
theorem stiefelDim_fin_one (d : ℕ) : stiefelDim d 1 = d - 1 := by simp
/-- Matrix equation `Xᵀ * X = 1` characterizing `Matrix.stiefelMatrixSet n p` (`L1581`). -/
theorem mem_stiefelMatrixSet_iff_transpose_mul {n p : Type*} [Fintype n] [DecidableEq p]
    {X : Matrix n p ℝ} : X ∈ Matrix.stiefelMatrixSet n p ↔ Xᵀ * X = 1 :=
  Matrix.mem_stiefelMatrixSet_iff.trans Matrix.isOrthonormalCols_iff

section StiefelProj
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
/-- Symmetric-part formula `G - X * ((1 / 2) • (Gᵀ * X + (Gᵀ * X)ᵀ))` (`eq:project_V`). -/
theorem stiefelTangentProj_eq_symm_formula (X G : Matrix n p ℝ) :
    Matrix.stiefelTangentProj X G = G - X * ((1 / 2 : ℝ) • ((Gᵀ * X) + (Gᵀ * X)ᵀ)) := by
  rw [Matrix.stiefelTangentProj_eq_sub_symm X G, Matrix.transpose_mul, Matrix.transpose_transpose,
    add_comm]
/-- On `stiefelMatrixSet`, `stiefelTangentProj X` equals Frobenius `starProjection`. -/
theorem stiefelTangentProj_eq_starProjection [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet n p) (G : Matrix n p ℝ) :
    (Matrix.stiefelTangentSubspace X).starProjection G = Matrix.stiefelTangentProj X G :=
  Matrix.starProjection_stiefelTangentSubspace_apply hX G
/-- Riemannian Stiefel gradient `∇_S F(X) = P_{T_X V_{d,k}}(∇_E F(X))` (`eq:Gradient_S`). -/
noncomputable def stiefelRiemannianGrad (X G : Matrix n p ℝ) : Matrix n p ℝ :=
  Matrix.stiefelTangentProj X G
theorem stiefelRiemannianGrad_def :
    (stiefelRiemannianGrad (n := n) (p := p)) = Matrix.stiefelTangentProj := by rfl
@[simp, grind =] theorem stiefelRiemannianGrad_apply (X G : Matrix n p ℝ) :
    stiefelRiemannianGrad X G = Matrix.stiefelTangentProj X G := by rfl
/-- For `X ∈ stiefelMatrixSet n p`, `stiefelRiemannianGrad X G ∈ stiefelTangentSubspace X`. -/
theorem stiefelRiemannianGrad_mem_stiefelTangentSubspace [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet n p) (G : Matrix n p ℝ) :
    stiefelRiemannianGrad X G ∈ Matrix.stiefelTangentSubspace X :=
  Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hX G
/-- Repaired Stiefel tangent-space Euler descent step `X - η • ∇_S G` (`L1607`). -/
noncomputable def stiefelEulerStep (η : ℝ) (X G : Matrix n p ℝ) : Matrix n p ℝ :=
  X - η • stiefelRiemannianGrad X G
theorem stiefelEulerStep_def : (stiefelEulerStep (n := n) (p := p)) =
    fun η X G ↦ X - η • stiefelRiemannianGrad X G := by rfl
@[simp, grind =] theorem stiefelEulerStep_apply (η : ℝ) (X G : Matrix n p ℝ) :
    stiefelEulerStep η X G = X - η • stiefelRiemannianGrad X G := by rfl
/-- Polar-retracted Stiefel gradient descent step `stiefelPolarFactor (stiefelEulerStep)`. -/
noncomputable def stiefelPolarStep [DecidableEq p] (η : ℝ) (X G : Matrix n p ℝ) :
    Matrix n p ℝ := Matrix.stiefelPolarFactor (stiefelEulerStep η X G)
theorem stiefelPolarStep_def [DecidableEq p] : (stiefelPolarStep (n := n) (p := p)) =
    fun η X G ↦ Matrix.stiefelPolarFactor (stiefelEulerStep η X G) := by rfl
@[simp, grind =] theorem stiefelPolarStep_apply [DecidableEq p] (η : ℝ) (X G : Matrix n p ℝ) :
    stiefelPolarStep η X G = Matrix.stiefelPolarFactor (stiefelEulerStep η X G) := by rfl

private lemma neg_smul_stiefelRiemannianGrad_mem [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet n p) (η : ℝ) (G : Matrix n p ℝ) :
    -(η • stiefelRiemannianGrad X G) ∈ Matrix.stiefelTangentSubspace X := by
  rw [Matrix.mem_stiefelTangentSubspace_iff, Matrix.transpose_neg, Matrix.transpose_smul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, ← neg_add, ← smul_add,
    Matrix.mem_stiefelTangentSubspace_iff.mp
      (stiefelRiemannianGrad_mem_stiefelTangentSubspace hX G), smul_zero, neg_zero]
/-- For `X ∈ stiefelMatrixSet n p`, `stiefelPolarStep η X G` stays in `stiefelMatrixSet`. -/
theorem stiefelPolarStep_mem_stiefelMatrixSet [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet n p) (η : ℝ) (G : Matrix n p ℝ) :
    stiefelPolarStep η X G ∈ Matrix.stiefelMatrixSet n p := by
  rw [stiefelPolarStep_apply, stiefelEulerStep_apply, sub_eq_add_neg]
  exact Matrix.stiefelPolarFactor_add_mem_stiefelMatrixSet hX
    (neg_smul_stiefelRiemannianGrad_mem hX η G)
/-- Quadratic polar retraction error bound `≤ (1 / 2) * η ^ 2 * ‖∇_S G‖ ^ 2`. -/
theorem norm_stiefelPolarStep_sub_stiefelEulerStep_le [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet n p) (η : ℝ) (G : Matrix n p ℝ) :
    ‖stiefelPolarStep η X G - stiefelEulerStep η X G‖ ≤
      (1 / 2 : ℝ) * η ^ 2 * ‖stiefelRiemannianGrad X G‖ ^ 2 := by
  have hle := Matrix.norm_stiefelPolarFactor_add_sub_add_le hX
    (neg_smul_stiefelRiemannianGrad_mem hX η G)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc] at hle
  simpa only [stiefelPolarStep_apply, stiefelEulerStep_apply, sub_eq_add_neg] using hle
end StiefelProj

/-- Disproof of `eq:tangent_V` (`L1586`): `X = 1`, skew-symmetric `Z` give `Z * X + X * Z ≠ 0`. -/
theorem stiefelTangent_literal_ZX_add_XZ_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    X ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧ Z ∈ Matrix.stiefelTangentSubspace X ∧
      Z ≠ 0 ∧ Z * X + X * Z ≠ 0 := by
  intro X Z; refine ⟨by rw [mem_stiefelMatrixSet_iff_transpose_mul]; simp [X],
    by rw [Matrix.mem_stiefelTangentSubspace_iff]; ext i j; fin_cases i <;> fin_cases j
      <;> simp [X, Z], fun h ↦ by simpa [Z] using congrFun (congrFun h 0) 1,
    fun h ↦ by simpa [X, Z] using congrFun (congrFun h 0) 1⟩

/-! ## 2. Sphere (`k = 1`) Specialization and Riemannian Gradient Descent -/

section Sphere
variable {d : ℕ}
/-- Embed `x ∈ ℝᵈ` as a `d × 1` column matrix (`k = 1` Stiefel representation). -/
def toSingleColMatrix (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ x i
theorem toSingleColMatrix_def :
    (toSingleColMatrix (d := d)) = fun x ↦ Matrix.of fun i _ ↦ x i := by rfl
@[simp, grind =] theorem toSingleColMatrix_apply (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin 1) : toSingleColMatrix x i j = x i := by rfl
/-- Extract a vector in `ℝᵈ` from a `d × 1` column matrix. -/
def ofSingleColMatrix (A : Matrix (Fin d) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ A i 0
theorem ofSingleColMatrix_def :
    (ofSingleColMatrix (d := d)) = fun A ↦ WithLp.toLp 2 fun i ↦ A i 0 := by rfl
@[simp, grind =] theorem ofSingleColMatrix_apply (A : Matrix (Fin d) (Fin 1) ℝ) (i : Fin d) :
    ofSingleColMatrix A i = A i 0 := by rfl
@[simp, grind =] theorem ofSingleColMatrix_toSingleColMatrix (x : EuclideanSpace ℝ (Fin d)) :
    ofSingleColMatrix (toSingleColMatrix x) = x := by ext i; rfl
@[simp, grind =] theorem toSingleColMatrix_ofSingleColMatrix (A : Matrix (Fin d) (Fin 1) ℝ) :
    toSingleColMatrix (ofSingleColMatrix A) = A := by ext i j; fin_cases j; rfl
private lemma toSingleColMatrix_transpose_mul (x y : EuclideanSpace ℝ (Fin d)) :
    (toSingleColMatrix x)ᵀ * toSingleColMatrix y = Matrix.of fun _ _ ↦ ⟪x, y⟫_ℝ := by
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
/-- A vector `x ∈ ℝᵈ` lies on `𝕊^{d-1}` iff `toSingleColMatrix x ∈ stiefelMatrixSet`. -/
theorem mem_stiefelMatrixSet_fin_one_iff {x : EuclideanSpace ℝ (Fin d)} :
    toSingleColMatrix x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin 1) ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_stiefelMatrixSet_iff_transpose_mul, toSingleColMatrix_transpose_mul,
    mem_sphere_zero_iff_norm, real_inner_self_eq_norm_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i j; fin_cases i; fin_cases j; simp [h]⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.of_apply, Matrix.one_apply_eq] at h00; nlinarith [norm_nonneg x]
/-- `toSingleColMatrix z ∈ stiefelTangentSubspace (toSingleColMatrix x)` iff `⟪z, x⟫_ℝ = 0`. -/
theorem mem_stiefelTangentSubspace_fin_one_iff {x z : EuclideanSpace ℝ (Fin d)} :
    toSingleColMatrix z ∈ Matrix.stiefelTangentSubspace (toSingleColMatrix x) ↔ ⟪z, x⟫_ℝ = 0 := by
  rw [Matrix.mem_stiefelTangentSubspace_iff, toSingleColMatrix_transpose_mul,
    toSingleColMatrix_transpose_mul, real_inner_comm x z]
  refine ⟨fun h ↦ by simpa using congrFun (congrFun h 0) 0,
    fun h ↦ by ext i j; fin_cases i; fin_cases j; simp [h]⟩
/-- Characterization of `mem_stiefelTangentSubspace_fin_one_iff` via `(ℝ ∙ x)ᗮ`. -/
theorem mem_stiefelTangentSubspace_fin_one_iff_mem_orthogonal {x z : EuclideanSpace ℝ (Fin d)} :
    toSingleColMatrix z ∈ Matrix.stiefelTangentSubspace (toSingleColMatrix x) ↔ z ∈ (ℝ ∙ x)ᗮ := by
  rw [mem_stiefelTangentSubspace_fin_one_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
/-- Spherical tangent projection `P_{T_x 𝕊^{d-1}}(g) = g - ⟪g, x⟫ x` (`eq:proj_Sph`, `L1617`). -/
noncomputable def sphereTangentProj (x g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := g - ⟪g, x⟫_ℝ • x
theorem sphereTangentProj_def :
    (sphereTangentProj (d := d)) = fun x g ↦ g - ⟪g, x⟫_ℝ • x := by rfl
@[simp, grind =] theorem sphereTangentProj_apply (x g : EuclideanSpace ℝ (Fin d)) :
    sphereTangentProj x g = g - ⟪g, x⟫_ℝ • x := by rfl
/-- Exact `k = 1` specialization of `Matrix.stiefelTangentProj` to `sphereTangentProj`. -/
theorem stiefelTangentProj_toSingleColMatrix (x g : EuclideanSpace ℝ (Fin d)) :
    Matrix.stiefelTangentProj (toSingleColMatrix x) (toSingleColMatrix g) =
      toSingleColMatrix (sphereTangentProj x g) := by
  rw [Matrix.stiefelTangentProj_eq_sub_symm]; simp_rw [toSingleColMatrix_transpose_mul]
  ext i j; fin_cases j; simp [sphereTangentProj_apply, Matrix.mul_apply, real_inner_comm]; ring
/-- On `𝕊^{d-1}`, `Submodule.starProjection` onto `(ℝ ∙ x)ᗮ` equals `sphereTangentProj x`. -/
theorem starProjection_orthogonal_span_singleton {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (g : EuclideanSpace ℝ (Fin d)) :
    (ℝ ∙ x)ᗮ.starProjection g = sphereTangentProj x g := by
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (mem_sphere_zero_iff_norm.mp hx) g,
    real_inner_comm, sphereTangentProj_apply]
/-- For `x ∈ 𝕊^{d-1}`, `sphereTangentProj x g` is orthogonal to `x`. -/
theorem inner_sphereTangentProj_self {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (g : EuclideanSpace ℝ (Fin d)) :
    ⟪sphereTangentProj x g, x⟫_ℝ = 0 := by
  rw [sphereTangentProj_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hx, one_pow, mul_one, sub_self]
/-- For `x ∈ 𝕊^{d-1}`, `sphereTangentProj x x = 0` (`L1619` prose correction). -/
theorem sphereTangentProj_self_eq_zero {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : sphereTangentProj x x = 0 := by
  rw [sphereTangentProj_apply, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx]; simp
/-- Spherical exponential map `cos ‖v‖ • x + (sin ‖v‖ / ‖v‖) • v`, totalized at `v = 0`. -/
noncomputable def sphereExp (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  by classical exact Real.cos ‖v‖ • x + if v = 0 then 0 else (Real.sin ‖v‖ / ‖v‖) • v
theorem sphereExp_def (x v : EuclideanSpace ℝ (Fin d)) : sphereExp x v = (by
    classical exact Real.cos ‖v‖ • x + if v = 0 then 0 else (Real.sin ‖v‖ / ‖v‖) • v) := by rfl
@[simp, grind =] theorem sphereExp_zero (x : EuclideanSpace ℝ (Fin d)) : sphereExp x 0 = x := by
  classical simp [sphereExp_def]
/-- Formula for `sphereExp x v` when `v ≠ 0`. -/
theorem sphereExp_of_ne_zero {x v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    sphereExp x v = Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  classical simp [sphereExp_def, hv]
/-- Whenever `‖x‖ = 1` and `⟪v, x⟫_ℝ = 0`, `‖sphereExp x v‖ = 1`. -/
theorem norm_sphereExp_eq_one {x v : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (hvx : ⟪v, x⟫_ℝ = 0) : ‖sphereExp x v‖ = 1 := by
  by_cases hv : v = 0
  · subst hv; simpa using hx
  · rw [sphereExp_of_ne_zero hv, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_add_sq_real, show ⟪Real.cos ‖v‖ • x, (Real.sin ‖v‖ / ‖v‖) • v⟫_ℝ = 0 by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hvx]; simp,
      norm_smul, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow,
      sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
    linarith [Real.cos_sq_add_sin_sq ‖v‖]
/-- Whenever `x ∈ 𝕊^{d-1}` and `⟪v, x⟫_ℝ = 0`, `sphereExp x v ∈ 𝕊^{d-1}`. -/
theorem sphereExp_mem_sphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {v : EuclideanSpace ℝ (Fin d)} (hvx : ⟪v, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0) :
    sphereExp (x : EuclideanSpace ℝ (Fin d)) v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_sphereExp_eq_one (mem_sphere_zero_iff_norm.mp x.2) hvx)
/-- Riemannian gradient descent step `exp_x(-η • P_{T_x 𝕊^{d-1}}(g))` (`L1669`). -/
noncomputable def sphereRiemannianGDStep (x g : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    EuclideanSpace ℝ (Fin d) := sphereExp x (-(η • sphereTangentProj x g))
theorem sphereRiemannianGDStep_def : (sphereRiemannianGDStep (d := d)) =
    fun x g η ↦ sphereExp x (-(η • sphereTangentProj x g)) := by rfl
@[simp, grind =] theorem sphereRiemannianGDStep_apply (x g : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    sphereRiemannianGDStep x g η = sphereExp x (-(η • sphereTangentProj x g)) := by rfl
/-- `sphereRiemannianGDStep` preserves `Metric.sphere 0 1`. -/
theorem sphereRiemannianGDStep_mem_sphere {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (g : EuclideanSpace ℝ (Fin d))
    (η : ℝ) : sphereRiemannianGDStep x g η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [sphereRiemannianGDStep_apply, mem_sphere_zero_iff_norm]
  refine norm_sphereExp_eq_one (mem_sphere_zero_iff_norm.mp hx) (by
    rw [inner_neg_left, real_inner_smul_left, inner_sphereTangentProj_self hx g]; ring)
end Sphere

/-- Disproof of `L1619`: `sphereTangentProj e₀ e₀ = 0`, `sphereTangentProj e₀ e₁ = e₁ ≠ 0`. -/
theorem sphereTangentProj_literal_prose_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      e₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ sphereTangentProj e₀ e₀ = 0 ∧
      sphereTangentProj e₀ e₁ = e₁ ∧ sphereTangentProj e₀ e₁ ≠ 0 := by
  intro e₀ e₁; have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀]
  have hp : sphereTangentProj e₀ e₁ = e₁ := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  exact ⟨he₀, by simp [e₁], sphereTangentProj_self_eq_zero he₀, hp, fun h ↦ by
    simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hp.symm.trans h)⟩

/-! ## 3. Algorithm 1, Empirical MC-LSSOT Loss, Gradient, and Counterexamples -/

section AlgLssot
variable {d : ℕ} {ι : Type*} [Fintype ι]
/-- Weighted empirical measure `∑ i, max 0 (a i) • δ_{x i}` on `𝕊^{d-1}` (`L317`, `L1622`). -/
noncomputable def empiricalSphereMeasure (a : ι → ℝ)
    (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ∑ i : ι, ENNReal.ofReal (max 0 (a i)) • Measure.dirac (x i)
theorem empiricalSphereMeasure_def (a : ι → ℝ)
    (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : empiricalSphereMeasure a x =
    ∑ i : ι, ENNReal.ofReal (max 0 (a i)) • Measure.dirac (x i) := by rfl
theorem empiricalSphereMeasure_apply (a : ι → ℝ)
    (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hs : MeasurableSet s) :
    empiricalSphereMeasure a x s =
      ∑ i : ι, ENNReal.ofReal (max 0 (a i)) * s.indicator 1 (x i) := by
  simp [empiricalSphereMeasure_def, hs]
/-- `empiricalSphereMeasure a x` is a finite measure. -/
instance instIsFiniteMeasureEmpiricalSphereMeasure (a : ι → ℝ)
    (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsFiniteMeasure (empiricalSphereMeasure a x) := ⟨by
  rw [empiricalSphereMeasure_apply a x MeasurableSet.univ]; simp [ENNReal.sum_lt_top]⟩
/-- When `0 ≤ a` and `∑ i, a i = 1`, `empiricalSphereMeasure a x` is a probability measure. -/
theorem isProbabilityMeasure_empiricalSphereMeasure {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsProbabilityMeasure (empiricalSphereMeasure a x) := ⟨by
  rw [empiricalSphereMeasure_apply a x MeasurableSet.univ]
  simp_rw [Set.indicator_univ, Pi.one_apply, mul_one, fun i ↦ max_eq_right (ha i)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha i), hsum, ENNReal.ofReal_one]⟩

section Params
variable (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (ε : ℝ) (a : ι → ℝ)
  (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
/-- Surviving index set `{i | ε < ‖Uᵀ x_i‖}` outside the `ε`-cap around `U^⊥` (`L323`). -/
noncomputable def algLssotSurvivingIdx : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ ε < ‖sliceTransposeApply U (x i).1‖
theorem algLssotSurvivingIdx_def : algLssotSurvivingIdx U ε x = (by
    classical exact Finset.univ.filter fun i ↦ ε < ‖sliceTransposeApply U (x i).1‖) := by rfl
/-- Total mass `a^*_l` of points falling inside `{i | ‖Uᵀ x_i‖ ≤ ε}` (`L329`). -/
noncomputable def algLssotDroppedMass : ℝ := by
  classical exact ∑ i ∈ Finset.univ.filter (fun i ↦ ‖sliceTransposeApply U (x i).1‖ ≤ ε), a i
theorem algLssotDroppedMass_def : algLssotDroppedMass U ε a x = (by classical
    exact ∑ i ∈ Finset.univ.filter (fun i ↦ ‖sliceTransposeApply U (x i).1‖ ≤ ε), a i) := by rfl
/-- Redistributed weight `a_i + a^*_l / |S_l|` for surviving points (`L330`). -/
noncomputable def algLssotRedistWeight (i : ι) : ℝ :=
  a i + algLssotDroppedMass U ε a x / ((algLssotSurvivingIdx U ε x).card : ℝ)
theorem algLssotRedistWeight_def : algLssotRedistWeight U ε a x = fun i ↦
    a i + algLssotDroppedMass U ε a x / ((algLssotSurvivingIdx U ε x).card : ℝ) := by rfl
@[simp, grind =] theorem algLssotRedistWeight_apply (i : ι) : algLssotRedistWeight U ε a x i =
    a i + algLssotDroppedMass U ε a x / ((algLssotSurvivingIdx U ε x).card : ℝ) := by rfl
/-- Projected and mass-redistributed circular measure `μ̃_l^{proj}` (`alg:lssot`, `L332`). -/
noncomputable def algLssotProjMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ∑ i ∈ algLssotSurvivingIdx U ε x, ENNReal.ofReal (max 0 (algLssotRedistWeight U ε a x i)) •
    Measure.dirac (sliceCoordProj U (x i))
theorem algLssotProjMeasure_def : algLssotProjMeasure U ε a x = ∑ i ∈ algLssotSurvivingIdx U ε x,
    ENNReal.ofReal (max 0 (algLssotRedistWeight U ε a x i)) •
      Measure.dirac (sliceCoordProj U (x i)) := by rfl
end Params

@[simp, grind =] theorem mem_algLssotSurvivingIdx_iff
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2} {ε : ℝ}
    {x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {i : ι} :
    i ∈ algLssotSurvivingIdx U ε x ↔ ε < ‖sliceTransposeApply U (x i).1‖ := by
  classical simp [algLssotSurvivingIdx_def]
/-- Nonnegativity of `algLssotRedistWeight` whenever `0 ≤ a`. -/
theorem algLssotRedistWeight_nonneg (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (ε : ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (i : ι) : 0 ≤ algLssotRedistWeight U ε a x i := by
  classical rw [algLssotRedistWeight_apply, algLssotDroppedMass_def]
  exact add_nonneg (ha i) (div_nonneg (Finset.sum_nonneg fun j _ ↦ ha j) (Nat.cast_nonneg _))
/-- Sum of redistributed weights over surviving indices equals `∑ i, a i` when nonempty. -/
theorem sum_algLssotRedistWeight_eq {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2} {ε : ℝ}
    {x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hS : (algLssotSurvivingIdx U ε x).Nonempty) (a : ι → ℝ) :
    ∑ i ∈ algLssotSurvivingIdx U ε x, algLssotRedistWeight U ε a x i = ∑ i, a i := by
  classical
  simp_rw [algLssotRedistWeight_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr (Finset.card_pos.mpr hS).ne'),
    algLssotDroppedMass_def, algLssotSurvivingIdx_def, not_le.symm]
  rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not _ _ a
/-- `algLssotProjMeasure` is a probability measure when `0 ≤ a`, `∑ a = 1`, `S ≠ ∅`. -/
theorem isProbabilityMeasure_algLssotProjMeasure
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2} {ε : ℝ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) {x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hS : (algLssotSurvivingIdx U ε x).Nonempty) :
    IsProbabilityMeasure (algLssotProjMeasure U ε a x) := ⟨by
  simp only [algLssotProjMeasure_def, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le,
    sup_of_le_right, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ algLssotRedistWeight_nonneg U ε ha x i),
    sum_algLssotRedistWeight_eq hS a, hsum, ENNReal.ofReal_one]⟩
/-- When `ε < 0`, `algLssotProjMeasure` agrees with `slicePushforward U`. -/
theorem algLssotProjMeasure_eq_slicePushforward_of_lt_zero
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) {ε : ℝ} (hε : ε < 0) (a : ι → ℝ)
    (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    algLssotProjMeasure U ε a x = slicePushforward U (empiricalSphereMeasure a x) := by
  classical
  have hs : algLssotSurvivingIdx U ε x = Finset.univ := by
    ext i; simp [hε.trans_le (norm_nonneg _)]
  have hd : algLssotDroppedMass U ε a x = 0 := Finset.sum_eq_zero fun i hi ↦
    (not_le.mpr (hε.trans_le (norm_nonneg _)) (Finset.mem_filter.mp hi).2).elim
  have hm := measurable_sliceCoordProj U
  rw [algLssotProjMeasure_def, hs, slicePushforward_def, empiricalSphereMeasure_def,
    Measure.map_finset_sum hm.aemeasurable]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [algLssotRedistWeight_apply, hd, zero_div, add_zero,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
end AlgLssot

section AlgEstimate
variable {d L : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (U : Fin L → TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (ε : ℝ) (a : ι → ℝ)
  (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (b : κ → ℝ)
  (y : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
/-- Repaired Algorithm 1 Monte-Carlo `LSSOT₂` estimator (`L334`). -/
noncomputable def algLssotEstimate : ℝ := Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L,
  lcot2 (algLssotProjMeasure (U l) ε a x) (algLssotProjMeasure (U l) ε b y) ^ 2)
theorem algLssotEstimate_def : algLssotEstimate U ε a x b y = Real.sqrt ((L : ℝ)⁻¹ *
  ∑ l : Fin L, lcot2 (algLssotProjMeasure (U l) ε a x)
    (algLssotProjMeasure (U l) ε b y) ^ 2) := by rfl
end AlgEstimate

private lemma algLssotProj_id_dirac {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hp : sliceTransposeApply stiefelTwoId (p : EuclideanSpace ℝ (Fin 2)) = p.1) :
    algLssotProjMeasure stiefelTwoId 0 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ p) =
      Measure.dirac p := by
  classical
  have hn : ‖sliceTransposeApply stiefelTwoId p.1‖ = 1 := by
    rw [hp, mem_sphere_zero_iff_norm.mp p.2]
  have hpj : sliceCoordProj stiefelTwoId p = p := by
    ext j; rw [coe_sliceCoordProj_of_ne_zero (fun h ↦ by simp [h] at hn), hp,
      mem_sphere_zero_iff_norm.mp p.2]; simp
  simp [algLssotProjMeasure_def, algLssotRedistWeight_apply, algLssotDroppedMass_def,
    algLssotSurvivingIdx_def, hn, hpj, show ¬ (1 : ℝ) ≤ 0 by norm_num]

/-- Disproof of `L332`/`L334` duplicate-argument typo on `d = 2` Dirac measures. -/
theorem algLssot_literal_duplicate_zero :
    let U : Fin 1 → TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2 := fun _ ↦ stiefelTwoId
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩
    let y : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun _ ↦ ⟨-EuclideanSpace.single 0 1, by simp⟩
    Real.sqrt ((1 : ℝ)⁻¹ * ∑ l : Fin 1,
        lcot2 (algLssotProjMeasure (U l) 0 a x) (algLssotProjMeasure (U l) 0 a x) ^ 2) = 0 ∧
      0 < algLssotEstimate U 0 a x b y ∧ algLssotEstimate U 0 a x b y ≠ 0 := by
  intro U a b x y
  have hxy : x 0 ≠ y 0 := fun h ↦ by have h0 := congrArg (fun z ↦ z.1 0) h; norm_num [x, y] at h0
  have hpos : 0 < algLssotEstimate U 0 a x b y := by
    rw [algLssotEstimate_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
      algLssotProj_id_dirac (p := x 0) (by
        ext j; fin_cases j <;> simp [EuclideanSpace.inner_single_left]),
      algLssotProj_id_dirac (p := y 0) (by
        ext j; fin_cases j <;> simp [EuclideanSpace.inner_single_left]),
      Real.sqrt_sq (lcot2_nonneg _ _)]
    exact lt_of_le_of_ne (lcot2_nonneg _ _) (Ne.symm (mt (lcot2_eq_zero_iff _ _).mp fun h ↦ by
      simpa [hxy.symm] using congrArg (fun m : Measure _ ↦ m {x 0}) h))
  exact ⟨by simp, hpos, hpos.ne'⟩

section McLssot
variable {d T : ℕ} (U : Fin T → TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
  (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
/-- Repaired squared Monte-Carlo LSSOT loss `(1 / T) ∑ t, lcot2(P^{U_t}_# μ, P^{U_t}_# ν)^2`. -/
noncomputable def mcLssotLoss : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, lcot2 (slicePushforward (U t) μ) (slicePushforward (U t) ν) ^ 2
theorem mcLssotLoss_def : mcLssotLoss U μ ν = (T : ℝ)⁻¹ *
    ∑ t : Fin T, lcot2 (slicePushforward (U t) μ) (slicePushforward (U t) ν) ^ 2 := by rfl
/-- Nonnegativity of `mcLssotLoss`. -/
theorem mcLssotLoss_nonneg : 0 ≤ mcLssotLoss U μ ν :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Reflexivity `mcLssotLoss U μ μ = 0`. -/
@[simp, grind =] theorem mcLssotLoss_self : mcLssotLoss U μ μ = 0 := by simp [mcLssotLoss_def]
end McLssot

/-- For `ε < 0`, `algLssotEstimate` equals `Real.sqrt (mcLssotLoss U μ ν)`. -/
theorem algLssotEstimate_eq_sqrt_mcLssotLoss_of_lt_zero {d L : ℕ} {ι κ : Type*} [Fintype ι]
    [Fintype κ] (U : Fin L → TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) {ε : ℝ} (hε : ε < 0)
    (a : ι → ℝ) (x : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (b : κ → ℝ)
    (y : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : algLssotEstimate U ε a x b y =
      Real.sqrt (mcLssotLoss U (empiricalSphereMeasure a x) (empiricalSphereMeasure b y)) := by
  rw [algLssotEstimate_def, mcLssotLoss_def]
  simp_rw [algLssotProjMeasure_eq_slicePushforward_of_lt_zero _ hε]

/-- Derivative coefficient of `r ↦ circleDist r 0 ^ 2` away from `±1 / 2` and `±1`. -/
noncomputable def circleModGradCoeff (r : ℝ) : ℝ :=
  if |r| < 1 / 2 then 2 * r else 2 * (r - Real.sign r)
theorem circleModGradCoeff_def (r : ℝ) :
    circleModGradCoeff r = if |r| < 1 / 2 then 2 * r else 2 * (r - Real.sign r) := by rfl
/-- Evaluation of `circleModGradCoeff` on `|r| < 1 / 2`. -/
theorem circleModGradCoeff_of_abs_lt_half {r : ℝ} (hr : |r| < 1 / 2) :
    circleModGradCoeff r = 2 * r := by simp only [circleModGradCoeff_def, hr, ↓reduceIte]
/-- Evaluation of `circleModGradCoeff` on `1 / 2 < |r|`. -/
theorem circleModGradCoeff_of_half_lt_abs {r : ℝ} (hr : 1 / 2 < |r|) :
    circleModGradCoeff r = 2 * (r - Real.sign r) := by
  simp only [circleModGradCoeff_def, not_lt_of_gt hr, ↓reduceIte]
/-- Evaluation of `circleModGradCoeff` on `1 / 2 < r`. -/
theorem circleModGradCoeff_of_half_lt {r : ℝ} (hr : 1 / 2 < r) :
    circleModGradCoeff r = 2 * (r - 1) := by
  rw [circleModGradCoeff_of_half_lt_abs (hr.trans_le (le_abs_self r)),
    Real.sign_of_pos (by linarith)]

/-- Scalar derivative of `s ↦ circleDist s 0 ^ 2` for `|r| < 1 / 2`. -/
theorem hasDerivAt_circleDist_sq_of_abs_lt_half {r : ℝ} (hr : |r| < 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ circleDist s 0 ^ 2) (2 * r) r := by
  refine ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (abs_lt.mp hr)) fun s hs ↦ by
      rw [circleDist_apply, sub_zero, min_eq_left (by linarith [abs_lt.mpr hs]), sq_abs])
/-- Scalar derivative of `s ↦ circleDist s 0 ^ 2` for `1 / 2 < r < 1`. -/
theorem hasDerivAt_circleDist_sq_of_half_lt_lt_one {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 1) :
    HasDerivAt (fun s : ℝ ↦ circleDist s 0 ^ 2) (2 * (r - 1)) r := by
  have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (↑2 * (1 - r) ^ (2 - 1) * (-1)) r :=
    (hasDerivAt_pow 2 (1 - r)).comp r ((hasDerivAt_id r).const_sub (1 : ℝ))
  refine (hp.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 1)).mem_nhds ⟨hr1, hr2⟩) fun s hs ↦ by
      rw [circleDist_apply, sub_zero, abs_of_pos (by linarith [hs.1]),
        min_eq_right (by linarith [hs.1])])
/-- Scalar derivative of `s ↦ circleDist s 0 ^ 2` for `1 / 2 < |r| < 1`. -/
theorem hasDerivAt_circleDist_sq_of_half_lt_abs_lt_one {r : ℝ} (hr1 : 1 / 2 < |r|)
    (hr2 : |r| < 1) :
    HasDerivAt (fun s : ℝ ↦ circleDist s 0 ^ 2) (2 * (r - Real.sign r)) r := by
  rcases lt_or_gt_of_ne (show r ≠ 0 from fun h0 ↦ by simp [h0] at hr1; linarith) with hn | hp
  · have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (↑2 * (1 + r) ^ (2 - 1) * 1) r :=
      (hasDerivAt_pow 2 (1 + r)).comp r ((hasDerivAt_id r).const_add (1 : ℝ))
    refine (hpow.congr_deriv (by rw [Real.sign_of_neg hn]; ring)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_Ioo (a := (-1 : ℝ)) (b := -(1 / 2))).mem_nhds
        ⟨by linarith [(abs_of_neg hn) ▸ hr2], by linarith [(abs_of_neg hn) ▸ hr1]⟩)
        fun s hs ↦ by rw [circleDist_apply, sub_zero, abs_of_neg (by linarith [hs.2]),
          min_eq_right (by linarith [hs.2])]; ring_nf)
  · rw [Real.sign_of_pos hp]; exact hasDerivAt_circleDist_sq_of_half_lt_lt_one
      (by linarith [(abs_of_pos hp) ▸ hr1]) (by linarith [(abs_of_pos hp) ▸ hr2])
/-- Scalar derivative of `s ↦ circleDist s 0 ^ 2` on `|r| ≠ 1 / 2` and `|r| < 1`. -/
theorem hasDerivAt_circleDist_sq {r : ℝ} (hne : |r| ≠ 1 / 2) (hlt : |r| < 1) :
    HasDerivAt (fun s : ℝ ↦ circleDist s 0 ^ 2) (circleModGradCoeff r) r := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [circleModGradCoeff_of_abs_lt_half h1]; exact hasDerivAt_circleDist_sq_of_abs_lt_half h1
  · rw [circleModGradCoeff_of_half_lt_abs h1]
    exact hasDerivAt_circleDist_sq_of_half_lt_abs_lt_one h1 hlt

section CircleDistGrad
variable {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (c : ℝ)
private lemma hasGradientAt_circleDist_sq_inner (r' : ℝ)
    (hd : HasDerivAt (fun s : ℝ ↦ circleDist s 0 ^ 2) r' (⟪θ, u⟫_ℝ - c)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin d) ↦ circleDist (⟪θ, v⟫_ℝ - c) 0 ^ 2)
      (r' • θ) u :=
  hd.comp_hasGradientAt (g := fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, v⟫_ℝ - c)
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).hasFDerivAt.sub_const c))
/-- Euclidean gradient of `v ↦ circleDist (⟪θ, v⟫ - c) 0 ^ 2` on `|⟪θ, u⟫ - c| < 1 / 2`. -/
theorem hasGradientAt_circleDist_sq_inner_of_abs_lt_half (hr : |⟪θ, u⟫_ℝ - c| < 1 / 2) :
    HasGradientAt (fun v ↦ circleDist (⟪θ, v⟫_ℝ - c) 0 ^ 2) ((2 * (⟪θ, u⟫_ℝ - c)) • θ) u :=
  hasGradientAt_circleDist_sq_inner θ u c _ (hasDerivAt_circleDist_sq_of_abs_lt_half hr)
/-- Euclidean gradient of `v ↦ circleDist (⟪θ, v⟫ - c) 0 ^ 2` on `1/2 < |⟪θ, u⟫ - c| < 1`. -/
theorem hasGradientAt_circleDist_sq_inner_of_half_lt_abs_lt_one
    (hr1 : 1 / 2 < |⟪θ, u⟫_ℝ - c|) (hr2 : |⟪θ, u⟫_ℝ - c| < 1) :
    HasGradientAt (fun v ↦ circleDist (⟪θ, v⟫_ℝ - c) 0 ^ 2)
      ((2 * ((⟪θ, u⟫_ℝ - c) - Real.sign (⟪θ, u⟫_ℝ - c))) • θ) u :=
  hasGradientAt_circleDist_sq_inner θ u c _
    (hasDerivAt_circleDist_sq_of_half_lt_abs_lt_one hr1 hr2)
/-- Euclidean gradient of `v ↦ circleDist (⟪θ, v⟫ - c) 0 ^ 2` on `1 / 2 < ⟪θ, u⟫ - c < 1`. -/
theorem hasGradientAt_circleDist_sq_inner_of_half_lt_lt_one (hr1 : 1 / 2 < ⟪θ, u⟫_ℝ - c)
    (hr2 : ⟪θ, u⟫_ℝ - c < 1) : HasGradientAt (fun v ↦ circleDist (⟪θ, v⟫_ℝ - c) 0 ^ 2)
      ((2 * ((⟪θ, u⟫_ℝ - c) - 1)) • θ) u :=
  hasGradientAt_circleDist_sq_inner θ u c _ (hasDerivAt_circleDist_sq_of_half_lt_lt_one hr1 hr2)
end CircleDistGrad

section CircleMod
variable {d T n m : ℕ} (θ : Fin T → EuclideanSpace ℝ (Fin d))
  (γ : Fin T → Fin n → Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
  (y : Fin m → EuclideanSpace ℝ (Fin d))
/-- Repaired 1D circle-modulo-`1` pairwise transport loss (`L1646` repaired). -/
noncomputable def circleModTransportLoss : ℝ := (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : Fin n,
  ∑ j : Fin m, γ t i j * circleDist (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ) 0 ^ 2
theorem circleModTransportLoss_def : circleModTransportLoss θ γ x y = (T : ℝ)⁻¹ *
    ∑ t : Fin T, ∑ i : Fin n, ∑ j : Fin m,
      γ t i j * circleDist (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ) 0 ^ 2 := by rfl
/-- Euclidean gradient of `circleModTransportLoss` at `x i` (`eq:Gradient_C(X)` repaired). -/
noncomputable def circleModTransportGrad (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, (∑ j : Fin m,
    γ t i j * circleModGradCoeff (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ)) • θ t
theorem circleModTransportGrad_def (i : Fin n) : circleModTransportGrad θ γ x y i =
    (T : ℝ)⁻¹ • ∑ t : Fin T, (∑ j : Fin m,
      γ t i j * circleModGradCoeff (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ)) • θ t := by rfl
/-- Coordinatewise Euclidean gradient of `circleModTransportLoss` at `x i₀` on smooth locus. -/
theorem hasGradientAt_circleModTransportLoss_update (i₀ : Fin n)
    (hsmooth : ∀ t : Fin T, ∀ j : Fin m,
      |⟪θ t, x i₀⟫_ℝ - ⟪θ t, y j⟫_ℝ| ≠ 1 / 2 ∧ |⟪θ t, x i₀⟫_ℝ - ⟪θ t, y j⟫_ℝ| < 1) :
    HasGradientAt (fun u ↦ circleModTransportLoss θ γ (Function.update x i₀ u) y)
      (circleModTransportGrad θ γ x y i₀) (x i₀) := by
  rw [show (fun u ↦ circleModTransportLoss θ γ (Function.update x i₀ u) y) = fun u ↦ (T : ℝ)⁻¹ *
      ∑ t : Fin T, ((∑ j : Fin m, γ t i₀ j * circleDist (⟪θ t, u⟫_ℝ - ⟪θ t, y j⟫_ℝ) 0 ^ 2) +
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin m,
          γ t i j * circleDist (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ) 0 ^ 2) from funext fun u ↦ by
    rw [circleModTransportLoss_def]; refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi])]
  rw [circleModTransportGrad_def, hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  refine (HasFDerivAt.fun_sum fun t _ ↦ ?_).const_mul (T : ℝ)⁻¹
  rw [Finset.sum_smul, map_sum]; refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).add_const _
  rw [mul_smul, map_smul]
  exact ((hasGradientAt_circleDist_sq_inner (θ t) (x i₀) ⟪θ t, y j⟫_ℝ _
    (hasDerivAt_circleDist_sq (hsmooth t j).1 (hsmooth t j).2)).hasFDerivAt).const_mul _
/-- Full Fréchet derivative of `x' ↦ circleModTransportLoss θ γ x' y` on the smooth locus. -/
theorem hasFDerivAt_circleModTransportLoss
    (hsmooth : ∀ t : Fin T, ∀ i : Fin n, ∀ j : Fin m,
      |⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ| ≠ 1 / 2 ∧ |⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ| < 1) :
    HasFDerivAt (fun x' ↦ circleModTransportLoss θ γ x' y) (∑ i : Fin n,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (circleModTransportGrad θ γ x y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) x := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hs : HasFDerivAt (fun x' ↦ circleModTransportLoss θ γ x' y) ((T : ℝ)⁻¹ • ∑ t, ∑ i, ∑ j,
      (γ t i j • D (circleModGradCoeff (⟪θ t, x i⟫_ℝ - ⟪θ t, y j⟫_ℝ) • θ t)).comp
        (ContinuousLinearMap.proj (R := ℝ) i)) x := by
    simp_rw [circleModTransportLoss_def]
    refine (HasFDerivAt.fun_sum fun t _ ↦ HasFDerivAt.fun_sum fun i _ ↦
      HasFDerivAt.fun_sum fun j _ ↦ ?_).const_mul (T : ℝ)⁻¹
    exact (((hasGradientAt_circleDist_sq_inner (θ t) (x i) ⟪θ t, y j⟫_ℝ _
      (hasDerivAt_circleDist_sq (hsmooth t i j).1 (hsmooth t i j).2)).hasFDerivAt).const_mul
      (γ t i j)).comp x (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  refine hs.congr_fderiv ?_; ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, D, smul_eq_mul,
    circleModTransportGrad_def, real_inner_smul_left, sum_inner, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
end CircleMod

/-- Disproof of literal `eq:C(X)_2` (`L1646`): on `𝕊¹`, literal integrand gives `-1 < 0`. -/
theorem literal_L1646_negative :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      min (⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ) (1 - (⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ)) = -1 ∧
      min (⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ) (1 - (⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ)) < 0 := by
  intro θ₀ x₀ y₀
  rw [show ⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ = 2 by simp [θ₀, x₀, y₀, inner_neg_right]; norm_num]
  exact ⟨by simp [θ₀], by simp [x₀], by simp [y₀], by norm_num, by norm_num⟩

/-- Disproof of `L1651–1653` (`eq:Gradient_C(X)`): at `r = 3 / 4`, deriv is `-1 / 2 ≠ -3 / 2`. -/
theorem literal_L1653_deriv_ne :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, Real.sqrt 7 / 4]
    let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let r : ℝ := ⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ
    θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ r = 3 / 4 ∧ 1 / 2 < r ∧ r < 1 ∧
      deriv (fun t : ℝ ↦ min t (1 - t) ^ 2) r = -1 / 2 ∧
      HasGradientAt (fun u ↦ circleDist (⟪θ₀, u⟫_ℝ - ⟪θ₀, y₀⟫_ℝ) 0 ^ 2) ((-1 / 2 : ℝ) • θ₀)
        x₀ ∧ -2 * r = -3 / 2 ∧ (-2 * r : ℝ) ≠ -1 / 2 := by
  intro θ₀ x₀ y₀ r
  have hx : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg x₀) two_ne_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  have hr : ⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ = 3 / 4 := by
    simp [θ₀, x₀, y₀, EuclideanSpace.inner_single_left]
  have hd : HasDerivAt (fun t : ℝ ↦ min t (1 - t) ^ 2) (-1 / 2) r := by
    have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (↑2 * (1 - r) ^ (2 - 1) * (-1)) r :=
      (hasDerivAt_pow 2 (1 - r)).comp r ((hasDerivAt_id r).const_sub (1 : ℝ))
    refine (hp.congr_deriv (by linarith)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 1)).mem_nhds ⟨by linarith, by linarith⟩)
      fun t ht ↦ by rw [min_eq_right (by linarith [ht.1])])
  have hg := hasGradientAt_circleDist_sq_inner_of_half_lt_lt_one θ₀ x₀ ⟪θ₀, y₀⟫_ℝ
    (by linarith) (by linarith)
  rw [show 2 * (⟪θ₀, x₀⟫_ℝ - ⟪θ₀, y₀⟫_ℝ - 1) = -1 / 2 by linarith] at hg
  exact ⟨by simp [θ₀], hx, by simp [y₀], hr, by linarith, by linarith, hd.deriv, hg,
    by linarith, by linarith⟩

/-- Disproof of `eq:GD_LSSOT` (`L1660`): `stiefelEulerStep ≠ X - (X - X * (Gᵀ * X))`. -/
theorem literal_L1660_gd_step_ne :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X : Matrix (Fin 2) (Fin 1) ℝ := toSingleColMatrix e₀
    let G : Matrix (Fin 2) (Fin 1) ℝ := toSingleColMatrix e₁
    X ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      stiefelEulerStep 1 X G = toSingleColMatrix (e₀ - e₁) ∧
      X - (X - X * (Gᵀ * X)) = 0 ∧ stiefelEulerStep 1 X G ≠ X - (X - X * (Gᵀ * X)) := by
  intro e₀ e₁ X G
  have horth : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hGtX : Gᵀ * X = 0 := by
    dsimp only [G, X]; rw [toSingleColMatrix_transpose_mul, horth]; ext; simp
  have hstep : stiefelEulerStep 1 X G = toSingleColMatrix (e₀ - e₁) := by
    rw [stiefelEulerStep_apply, one_smul, stiefelRiemannianGrad_apply,
      stiefelTangentProj_toSingleColMatrix, sphereTangentProj_apply, horth, zero_smul, sub_zero]
    ext i j; fin_cases j; rfl
  have hlit : X - (X - X * (Gᵀ * X)) = 0 := by simp [hGtX]
  refine ⟨mem_stiefelMatrixSet_fin_one_iff.mpr (by simp [e₀]), hstep, hlit, fun h ↦ ?_⟩
  rw [hstep, hlit] at h; simpa [e₀, e₁] using congrFun (congrFun h 0) 0

/-! ## 4. Spherical Coordinates Gradient Descent on `𝕊²` -/

/-- Partial derivative `∂_θ sphParam θ φ = (-sin θ sin φ, cos θ sin φ, 0)` on `ℝ³`. -/
noncomputable def dSphTheta (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(Real.sin θ * Real.sin φ), Real.cos θ * Real.sin φ, 0]
theorem dSphTheta_def (θ φ : ℝ) : dSphTheta θ φ =
    WithLp.toLp 2 ![-(Real.sin θ * Real.sin φ), Real.cos θ * Real.sin φ, 0] := by rfl
@[simp, grind =] theorem ofLp_dSphTheta (θ φ : ℝ) :
    (dSphTheta θ φ).ofLp = ![-(Real.sin θ * Real.sin φ), Real.cos θ * Real.sin φ, 0] := by rfl
/-- Partial derivative `∂_φ sphParam θ φ = (cos θ cos φ, sin θ cos φ, -sin φ)` on `ℝ³`. -/
noncomputable def dSphPhi (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, -Real.sin φ]
theorem dSphPhi_def (θ φ : ℝ) : dSphPhi θ φ =
    WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, -Real.sin φ] := by rfl
@[simp, grind =] theorem ofLp_dSphPhi (θ φ : ℝ) : (dSphPhi θ φ).ofLp =
    ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, -Real.sin φ] := by rfl

private lemma hasDerivAt_vec3_toLp {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) x := by
  have hpi : HasFDerivAt (fun t (i : Fin 3) ↦ ![f₀ t, f₁ t, f₂ t] i) (ContinuousLinearMap.pi
      fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (![d₀, d₁, d₂] i)) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    exacts [h₀.hasFDerivAt, h₁.hasFDerivAt, h₂.hasFDerivAt]
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  simpa [Function.comp_def, e] using (e.hasFDerivAt.comp x hpi).hasDerivAt
/-- Exact `θ`-derivative of `t ↦ sphParam t φ` at `θ`. -/
theorem hasDerivAt_sphParam_theta (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sphParam t φ) (dSphTheta θ φ) θ := by
  simpa [sphParam_def, dSphTheta_def] using hasDerivAt_vec3_toLp
    (by simpa [neg_mul] using (Real.hasDerivAt_cos θ).mul_const (Real.sin φ))
    ((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)) (hasDerivAt_const θ (Real.cos φ))
/-- Exact `φ`-derivative of `p ↦ sphParam θ p` at `φ`. -/
theorem hasDerivAt_sphParam_phi (θ φ : ℝ) :
    HasDerivAt (fun p : ℝ ↦ sphParam θ p) (dSphPhi θ φ) φ := by
  simpa [sphParam_def, dSphPhi_def] using hasDerivAt_vec3_toLp
    ((Real.hasDerivAt_sin φ).const_mul (Real.cos θ))
    ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)) (Real.hasDerivAt_cos φ)

/-- Orthogonality `⟪sphParam θ φ, dSphTheta θ φ⟫ = 0`. -/
@[simp, grind =] theorem inner_sphParam_dSphTheta (θ φ : ℝ) :
    ⟪sphParam θ φ, dSphTheta θ φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sphParam, ofLp_dSphTheta,
    Matrix.vec3_dotProduct]; dsimp; ring
/-- Orthogonality `⟪sphParam θ φ, dSphPhi θ φ⟫ = 0`. -/
@[simp, grind =] theorem inner_sphParam_dSphPhi (θ φ : ℝ) :
    ⟪sphParam θ φ, dSphPhi θ φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sphParam, ofLp_dSphPhi,
    Matrix.vec3_dotProduct]; dsimp
  linear_combination Real.cos φ * Real.sin φ * Real.cos_sq_add_sin_sq θ
/-- Orthogonality `⟪dSphTheta θ φ, dSphPhi θ φ⟫ = 0`. -/
@[simp, grind =] theorem inner_dSphTheta_dSphPhi (θ φ : ℝ) :
    ⟪dSphTheta θ φ, dSphPhi θ φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_dSphTheta, ofLp_dSphPhi,
    Matrix.vec3_dotProduct]; dsimp; ring
/-- Norm `‖dSphTheta θ φ‖ = |Real.sin φ|`. -/
@[simp, grind =] theorem norm_dSphTheta (θ φ : ℝ) : ‖dSphTheta θ φ‖ = |Real.sin φ| := by
  rw [← pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_dSphTheta, Matrix.vec3_dotProduct,
    sq_abs]; dsimp; linear_combination Real.sin φ ^ 2 * Real.cos_sq_add_sin_sq θ
/-- Unit norm `‖dSphPhi θ φ‖ = 1`. -/
@[simp, grind =] theorem norm_dSphPhi (θ φ : ℝ) : ‖dSphPhi θ φ‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_dSphPhi, Matrix.vec3_dotProduct]
  dsimp; linear_combination Real.cos φ ^ 2 * Real.cos_sq_add_sin_sq θ + Real.sin_sq_add_cos_sq φ

section SphCoord
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {g : EuclideanSpace ℝ (Fin 3)} {θ φ : ℝ}
/-- Chain-rule `HasDerivAt` with respect to azimuth `θ` along `sphParam`. -/
theorem hasDerivAt_comp_sphParam_theta (hf : HasGradientAt f g (sphParam θ φ)) :
    HasDerivAt (fun t : ℝ ↦ f (sphParam t φ)) ⟪g, dSphTheta θ φ⟫_ℝ θ := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp θ (hasDerivAt_sphParam_theta θ φ).hasFDerivAt).hasDerivAt
/-- Chain-rule `deriv` with respect to azimuth `θ` along `sphParam`. -/
theorem deriv_comp_sphParam_theta (hf : HasGradientAt f g (sphParam θ φ)) :
    deriv (fun t : ℝ ↦ f (sphParam t φ)) θ = ⟪g, dSphTheta θ φ⟫_ℝ :=
  (hasDerivAt_comp_sphParam_theta hf).deriv
/-- Chain-rule `HasDerivAt` with respect to zenith `φ` along `sphParam`. -/
theorem hasDerivAt_comp_sphParam_phi (hf : HasGradientAt f g (sphParam θ φ)) :
    HasDerivAt (fun p : ℝ ↦ f (sphParam θ p)) ⟪g, dSphPhi θ φ⟫_ℝ φ := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp φ (hasDerivAt_sphParam_phi θ φ).hasFDerivAt).hasDerivAt
/-- Chain-rule `deriv` with respect to zenith `φ` along `sphParam`. -/
theorem deriv_comp_sphParam_phi (hf : HasGradientAt f g (sphParam θ φ)) :
    deriv (fun p : ℝ ↦ f (sphParam θ p)) φ = ⟪g, dSphPhi θ φ⟫_ℝ :=
  (hasDerivAt_comp_sphParam_phi hf).deriv

/-- Away from poles (`sin φ ≠ 0`), `sphereTangentProj` expands in `{dSphTheta, dSphPhi}`. -/
theorem sphereTangentProj_eq_sphCoord_expansion {θ φ : ℝ} (hsin : Real.sin φ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 3)) : sphereTangentProj (sphParam θ φ) g =
      (⟪g, dSphTheta θ φ⟫_ℝ / Real.sin φ ^ 2) • dSphTheta θ φ +
        ⟪g, dSphPhi θ φ⟫_ℝ • dSphPhi θ φ := by
  ext i; simp only [sphereTangentProj_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct,
    ofLp_sphParam, ofLp_dSphTheta, ofLp_dSphPhi]
  fin_cases i <;> dsimp
  · field_simp [hsin]; linear_combination (-g.ofLp 0 * Real.cos_sq_add_sin_sq θ -
      (g.ofLp 0 * Real.cos θ ^ 2 + g.ofLp 1 * Real.cos θ * Real.sin θ) *
        Real.sin_sq_add_cos_sq φ) * Real.sin φ
  · field_simp [hsin]; linear_combination (-g.ofLp 1 * Real.cos_sq_add_sin_sq θ -
      (g.ofLp 1 * Real.sin θ ^ 2 + g.ofLp 0 * Real.cos θ * Real.sin θ) *
        Real.sin_sq_add_cos_sq φ) * Real.sin φ
  · linear_combination -g.ofLp 2 * Real.sin_sq_add_cos_sq φ
/-- Expressing `sphereTangentProj (sphParam θ φ) g` via coordinate derivatives (`sin φ ≠ 0`). -/
theorem sphereTangentProj_hasGradientAt_eq_sphCoord_expansion (hsin : Real.sin φ ≠ 0)
    (hf : HasGradientAt f g (sphParam θ φ)) : sphereTangentProj (sphParam θ φ) g =
      (deriv (fun t : ℝ ↦ f (sphParam t φ)) θ / Real.sin φ ^ 2) • dSphTheta θ φ +
        deriv (fun p : ℝ ↦ f (sphParam θ p)) φ • dSphPhi θ φ := by
  rw [deriv_comp_sphParam_theta hf, deriv_comp_sphParam_phi hf,
    sphereTangentProj_eq_sphCoord_expansion hsin g]
end SphCoord

end Papers.arxiv_2411_06055
