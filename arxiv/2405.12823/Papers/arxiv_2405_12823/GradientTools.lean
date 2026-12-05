module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Andersen Ang, "Chordal-NMF
   with Riemannian Multiplicative Update", arXiv:2405.12823, https://arxiv.org/abs/2405.12823.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Outer-Product Identity and Euclidean Gradient Formulas

This module formalizes the rank-one outer-product action identity and the Euclidean gradient
formulas used throughout Chordal-NMF, including Proposition 1 (`prop:grad_f`) for the ratio of an
affine functional to the Euclidean norm of an affine map, as well as its specializations to the
$h$-subproblem objective and the Frobenius ray terms of the $W$-subproblem.

## Main declarations

* `Papers.«arxiv-2405.12823».vecMulVec_mulVec_eq_inner_smul`: rank-one outer-product identity
  $(\mathbf{w} \otimes \mathbf{v})\mathbf{x} = \langle \mathbf{v}, \mathbf{x} \rangle \mathbf{w}$
  (`formula:tensor`).
* `Papers.«arxiv-2405.12823».hasGradientAt_affine_div_norm`,
  `Papers.«arxiv-2405.12823».gradient_affine_div_norm`: Proposition 1 (`prop:grad_f`) giving the
  Euclidean gradient of $f(\mathbf{x}) = \langle \mathbf{A}\mathbf{x} + \mathbf{b}, \mathbf{c}
  \rangle / \|\mathbf{D}\mathbf{x} + \mathbf{e}\|_2$ whenever $\mathbf{D}\mathbf{x} + \mathbf{e}
  \neq \mathbf{0}$.
* `Papers.«arxiv-2405.12823».hasGradientAt_one_sub_inner_mulVec`: Euclidean gradient of
  $\phi(\mathbf{h}) = 1 - \langle \mathbf{m}, \mathbf{W}\mathbf{h} \rangle$.
* `Papers.«arxiv-2405.12823».hasDerivAt_frobenius_ray_term`: directional Frobenius derivative of
  $\mathbf{W} \mapsto \langle \mathbf{B}, \mathbf{W} \rangle_{\mathrm{F}} /
  \sqrt{\langle \mathbf{W}, \mathbf{W}\mathbf{A} \rangle_{\mathrm{F}}}$ for symmetric $\mathbf{A}$.

## Source correspondence

* Proposition 1 (`prop:grad_f`, `main_final.tex`, lines 177–190;
  Appendix A, lines 1306–1388)
* Equation `(formula:tensor)` (`main_final.tex`, lines 192–197)
-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_12823

section OuterProduct

variable {m n : Type*} [Fintype n]

/-- Equation `(formula:tensor)`: for vectors $\mathbf{w} \in \mathbb{R}^m$,
$\mathbf{v} \in \mathbb{R}^n$, and $\mathbf{x} \in \mathbb{R}^n$, the rank-one outer product
$\mathbf{w} \otimes \mathbf{v} = \mathbf{w}\mathbf{v}^\top$ satisfies
$(\mathbf{w} \otimes \mathbf{v})\mathbf{x} = \langle \mathbf{v}, \mathbf{x} \rangle \mathbf{w}$. -/
theorem vecMulVec_mulVec_eq_inner_smul (w : EuclideanSpace ℝ m) (v x : EuclideanSpace ℝ n) :
    WithLp.toLp 2 (Matrix.vecMulVec w.ofLp v.ofLp *ᵥ x.ofLp) = ⟪v, x⟫ • w := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ j : n, w.ofLp i * v.ofLp j * x.ofLp j
        = ∑ j : n, (x.ofLp j * v.ofLp j) * w.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ j : n, x.ofLp j * v.ofLp j) * w.ofLp i := (Finset.sum_mul _ _ _).symm

end OuterProduct

section AffineDivNormGradient

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

private def mulVecLin (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
     map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
     map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m).toContinuousLinearMap

@[simp]
private theorem mulVecLin_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecLin A x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  rfl

private theorem inner_mulVecLin_eq (A : Matrix m n ℝ) (c : EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ n) :
    ⟪c, mulVecLin A v⟫ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ c.ofLp), v⟫ := by
  simp only [mulVecLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i : m, (∑ j : n, A i j * v.ofLp j) * c.ofLp i
        = ∑ i : m, ∑ j : n, v.ofLp j * (A i j * c.ofLp i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ j : n, ∑ i : m, v.ofLp j * (A i j * c.ofLp i) := Finset.sum_comm
    _ = ∑ j : n, v.ofLp j * ∑ i : m, A i j * c.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Proposition 1 (`prop:grad_f`): for $f(\mathbf{x}) = \langle \mathbf{A}\mathbf{x} + \mathbf{b},
\mathbf{c} \rangle / \|\mathbf{D}\mathbf{x} + \mathbf{e}\|_2$ with
$\mathbf{D}\mathbf{x} + \mathbf{e} \neq \mathbf{0}$, the function $f$ has Euclidean gradient
$$\nabla f(\mathbf{x}) = \frac{\|\mathbf{D}\mathbf{x} + \mathbf{e}\|_2^2 \mathbf{A}^\top \mathbf{c}
- \langle \mathbf{A}\mathbf{x} + \mathbf{b}, \mathbf{c} \rangle
\mathbf{D}^\top (\mathbf{D}\mathbf{x} + \mathbf{e})}{\|\mathbf{D}\mathbf{x} + \mathbf{e}\|_2^3}.$$
-/
theorem hasGradientAt_affine_div_norm (A : Matrix m n ℝ) (b c : EuclideanSpace ℝ m)
    (D : Matrix p n ℝ) (e : EuclideanSpace ℝ p) {x : EuclideanSpace ℝ n}
    (hx : WithLp.toLp 2 (D *ᵥ x.ofLp) + e ≠ 0) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ n ↦
        ⟪WithLp.toLp 2 (A *ᵥ y.ofLp) + b, c⟫ / ‖WithLp.toLp 2 (D *ᵥ y.ofLp) + e‖)
      ((1 / ‖WithLp.toLp 2 (D *ᵥ x.ofLp) + e‖ ^ 3) •
        ((‖WithLp.toLp 2 (D *ᵥ x.ofLp) + e‖ ^ 2) • WithLp.toLp 2 (Aᵀ *ᵥ c.ofLp) -
          ⟪WithLp.toLp 2 (A *ᵥ x.ofLp) + b, c⟫ •
            WithLp.toLp 2 (Dᵀ *ᵥ (WithLp.toLp 2 (D *ᵥ x.ofLp) + e).ofLp)))
      x := by
  let u : EuclideanSpace ℝ n → ℝ := fun y ↦ ⟪c, mulVecLin A y⟫ + ⟪b, c⟫
  let g : EuclideanSpace ℝ n → EuclideanSpace ℝ p := fun y ↦ mulVecLin D y + e
  let v : EuclideanSpace ℝ n → ℝ := fun y ↦ ‖g y‖
  have hu : HasFDerivAt u ((innerSL ℝ c).comp (mulVecLin A)) x :=
    (((innerSL ℝ c).comp (mulVecLin A)).hasFDerivAt).add_const ⟪b, c⟫
  have hg : HasFDerivAt g (mulVecLin D) x :=
    (mulVecLin D).hasFDerivAt.add_const e
  have hgx : g x ≠ 0 := hx
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
  have hv_sq : HasFDerivAt (fun y ↦ ‖g y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (g x)).comp (mulVecLin D))) x := by
    convert hg.norm_sq using 1
    ext w
    simp [two_smul]
  have hv : HasFDerivAt v
      ((1 / (2 * ‖g x‖)) • ((2 : ℝ) • ((innerSL ℝ (g x)).comp (mulVecLin D)))) x := by
    have hsqrt : HasFDerivAt (fun y ↦ Real.sqrt (‖g y‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖g x‖ ^ 2))) •
          ((2 : ℝ) • ((innerSL ℝ (g x)).comp (mulVecLin D)))) x :=
      hv_sq.sqrt (ne_of_gt (sq_pos_of_pos hnorm_pos))
    simpa [v, Real.sqrt_sq (norm_nonneg (g x))] using hsqrt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ (v y)⁻¹)
      ((-((v x) ^ 2)⁻¹) •
        ((1 / (2 * ‖g x‖)) • ((2 : ℝ) • ((innerSL ℝ (g x)).comp (mulVecLin D))))) x :=
    (hasDerivAt_inv (ne_of_gt hnorm_pos)).comp_hasFDerivAt x hv
  have hdiv := hu.mul hinv
  have hfun : (fun y : EuclideanSpace ℝ n ↦
      ⟪WithLp.toLp 2 (A *ᵥ y.ofLp) + b, c⟫ / ‖WithLp.toLp 2 (D *ᵥ y.ofLp) + e‖) =
      fun y ↦ u y * (v y)⁻¹ := by
    ext y
    simp only [u, v, g, mulVecLin_apply, real_inner_comm c, inner_add_right, div_eq_mul_inv]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine hdiv.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_smul_left, inner_sub_left, inner_mulVecLin_eq]
  have hvn : ‖g x‖ ≠ 0 := ne_of_gt hnorm_pos
  have hu_eq : u x = ⟪WithLp.toLp 2 (A *ᵥ x.ofLp) + b, c⟫ := by
    simp only [u, mulVecLin_apply, real_inner_comm c, inner_add_right]
  have hv_eq : v x = ‖g x‖ := rfl
  rw [hu_eq, hv_eq]
  dsimp only [g, mulVecLin_apply]
  field_simp [hvn]
  ring

/-- `gradient` form of Proposition 1 (`prop:grad_f`). -/
theorem gradient_affine_div_norm (A : Matrix m n ℝ) (b c : EuclideanSpace ℝ m)
    (D : Matrix p n ℝ) (e : EuclideanSpace ℝ p) {x : EuclideanSpace ℝ n}
    (hx : WithLp.toLp 2 (D *ᵥ x.ofLp) + e ≠ 0) :
    gradient
      (fun y : EuclideanSpace ℝ n ↦
        ⟪WithLp.toLp 2 (A *ᵥ y.ofLp) + b, c⟫ / ‖WithLp.toLp 2 (D *ᵥ y.ofLp) + e‖) x =
      (1 / ‖WithLp.toLp 2 (D *ᵥ x.ofLp) + e‖ ^ 3) •
        ((‖WithLp.toLp 2 (D *ᵥ x.ofLp) + e‖ ^ 2) • WithLp.toLp 2 (Aᵀ *ᵥ c.ofLp) -
          ⟪WithLp.toLp 2 (A *ᵥ x.ofLp) + b, c⟫ •
            WithLp.toLp 2 (Dᵀ *ᵥ (WithLp.toLp 2 (D *ᵥ x.ofLp) + e).ofLp)) :=
  (hasGradientAt_affine_div_norm A b c D e hx).gradient

/-- Euclidean gradient of the $h$-subproblem linear objective
$\phi(\mathbf{h}) = 1 - \langle \mathbf{m}, \mathbf{W}\mathbf{h} \rangle$ is
$-\mathbf{W}^\top \mathbf{m}$. -/
theorem hasGradientAt_one_sub_inner_mulVec (W : Matrix m n ℝ) (mVec : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦ 1 - ⟪mVec, WithLp.toLp 2 (W *ᵥ y.ofLp)⟫)
      (-WithLp.toLp 2 (Wᵀ *ᵥ mVec.ofLp)) h := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ⟪mVec, mulVecLin W y⟫)
      ((innerSL ℝ mVec).comp (mulVecLin W)) h :=
    ((innerSL ℝ mVec).comp (mulVecLin W)).hasFDerivAt
  have hsub := hlin.const_sub (1 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsub.congr_fderiv ?_
  ext v
  simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_mulVecLin_eq]

end AffineDivNormGradient

section FrobeniusRayGradient

open scoped Matrix.Norms.Frobenius

variable {m r : Type*} [Fintype m] [Fintype r]

private theorem frobenius_inner_smul_mat_left (c : ℝ) (X Y : Matrix m r ℝ) :
    ⟪c • X, Y⟫ = c * ⟪X, Y⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private theorem frobenius_inner_smul_mat_right (c : ℝ) (X Y : Matrix m r ℝ) :
    ⟪X, c • Y⟫ = c * ⟪X, Y⟫ := by
  rw [real_inner_comm, frobenius_inner_smul_mat_left, real_inner_comm]

private theorem frobenius_inner_rightMul_symm {A : Matrix r r ℝ} (hA : A.IsSymm)
    (X Y : Matrix m r ℝ) :
    ⟪X, Y * A⟫ = ⟪X * A, Y⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
  calc
    ∑ i : m, ∑ j : r, X i j * ∑ k : r, Y i k * A k j
        = ∑ i : m, ∑ j : r, ∑ k : r, X i j * (Y i k * A k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ i : m, ∑ k : r, ∑ j : r, X i j * (Y i k * A k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : m, ∑ k : r, (∑ j : r, X i j * A j k) * Y i k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjk : A k j = A j k := by
            have := congr_fun (congr_fun hA j) k
            simpa using this
          rw [hjk]
          ring

/-- Directional (Gâteaux) Frobenius derivative of a single ray term
$\psi(\mathbf{W}) = \langle \mathbf{B}, \mathbf{W} \rangle_{\mathrm{F}} /
\sqrt{\langle \mathbf{W}, \mathbf{W}\mathbf{A} \rangle_{\mathrm{F}}}$ along any direction
$\mathbf{V} \in \mathbb{R}^{m \times r}$, establishing that its Frobenius gradient is
$$\nabla \psi(\mathbf{W}) = \frac{\mathbf{B}}{\langle \mathbf{W}, \mathbf{W}\mathbf{A}
\rangle_{\mathrm{F}}^{1/2}} - \frac{\langle \mathbf{B}, \mathbf{W} \rangle_{\mathrm{F}}
\mathbf{W}\mathbf{A}}{\langle \mathbf{W}, \mathbf{W}\mathbf{A} \rangle_{\mathrm{F}}^{3/2}}$$
(used in Proposition 6, `prop:gradient_W`). -/
theorem hasDerivAt_frobenius_ray_term (B : Matrix m r ℝ) {A : Matrix r r ℝ} (hA : A.IsSymm)
    {W : Matrix m r ℝ} (hpos : 0 < ⟪W, W * A⟫) (V : Matrix m r ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪B, W + t • V⟫ / Real.sqrt ⟪W + t • V, (W + t • V) * A⟫)
      ⟪(1 / Real.sqrt ⟪W, W * A⟫) • B -
        (⟪B, W⟫ / (⟪W, W * A⟫ * Real.sqrt ⟪W, W * A⟫)) • (W * A), V⟫ 0 := by
  have hu_eq : ∀ t : ℝ, ⟪B, W + t • V⟫ = ⟪B, W⟫ + t * ⟪B, V⟫ := by
    intro t
    rw [inner_add_right, frobenius_inner_smul_mat_right]
  have hq_eq : ∀ t : ℝ, ⟪W + t • V, (W + t • V) * A⟫ =
      ⟪W, W * A⟫ + 2 * ⟪W * A, V⟫ * t + ⟪V, V * A⟫ * t ^ 2 := by
    intro t
    have hsmul : (t • V) * A = t • (V * A) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Matrix.add_mul, hsmul, inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_smul_mat_left, frobenius_inner_smul_mat_right,
      frobenius_inner_smul_mat_left, frobenius_inner_smul_mat_right,
      frobenius_inner_rightMul_symm hA W V, real_inner_comm V (W * A)]
    ring
  have hu : HasDerivAt (fun t : ℝ ↦ ⟪B, W + t • V⟫) ⟪B, V⟫ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ⟪B, W⟫ + t * ⟪B, V⟫) (1 * ⟪B, V⟫) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪B, V⟫).const_add ⟪B, W⟫
    simpa [hu_eq] using h1
  have hq : HasDerivAt (fun t : ℝ ↦ ⟪W + t • V, (W + t • V) * A⟫)
      (2 * ⟪W * A, V⟫) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ⟪W, W * A⟫ + 2 * ⟪W * A, V⟫ * t)
        (2 * ⟪W * A, V⟫ * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪W * A, V⟫)).const_add ⟪W, W * A⟫
    have hquad : HasDerivAt (fun t : ℝ ↦ ⟪V, V * A⟫ * t ^ 2)
        (⟪V, V * A⟫ * (2 * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul ⟪V, V * A⟫
    have hsum := hlin.add hquad
    have hfun : (fun t : ℝ ↦ ⟪W + t • V, (W + t • V) * A⟫) =
        fun t : ℝ ↦ ⟪W, W * A⟫ + 2 * ⟪W * A, V⟫ * t + ⟪V, V * A⟫ * t ^ 2 :=
      funext hq_eq
    rw [hfun]
    convert hsum using 1
    ring
  have hv : HasDerivAt (fun t : ℝ ↦ Real.sqrt ⟪W + t • V, (W + t • V) * A⟫)
      ((2 * ⟪W * A, V⟫) / (2 * Real.sqrt ⟪W + (0 : ℝ) • V, (W + (0 : ℝ) • V) * A⟫)) 0 :=
    hq.sqrt (by simpa using ne_of_gt hpos)
  have hsqrt_pos : 0 < Real.sqrt ⟪W, W * A⟫ := Real.sqrt_pos.mpr hpos
  have hdiv := hu.div hv (by simpa using ne_of_gt hsqrt_pos)
  convert hdiv using 1
  simp only [zero_smul, add_zero, inner_sub_left, frobenius_inner_smul_mat_left]
  have hs0 : Real.sqrt ⟪W, W * A⟫ ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : Real.sqrt ⟪W, W * A⟫ ^ 2 = ⟪W, W * A⟫ := Real.sq_sqrt (le_of_lt hpos)
  rw [hsq]
  field_simp [hs0]
  rw [hsq]
  ring

end FrobeniusRayGradient

end Papers.arxiv_2405_12823
