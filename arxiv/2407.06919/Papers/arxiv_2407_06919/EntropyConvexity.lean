module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Entropy
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity and Hessian Structure of the Barotropic Mathematical Entropies

Formalizes Theorem 4.1 (, lines 1883–2031) and its isentropic
counterpart (lines 2434–2447) from Section 4 of Hantke, Müller, Sikstel, and Thein
(`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations

* `phasicEntropyHessian`, `phasicEntropyHessian_isSymm`, `phasicEntropyHessian_quadForm_eq`,
  `phasicEntropyHessian_posDef`: the single-phase entropy Hessian matrix (`\eqref{eq:Hessian-u-k}`),
  its exact sum-of-squares quadratic form, and positive definiteness for $\rho > 0, c > 0$.
* `phasicMathEntropy`, `phasicEntropyHessianBilin`, `phasicEntropyHessianBilin_eq_matrix`,
  `hasFDerivAt_phasicMathEntropy`, `hasFDerivAt_fderiv_phasicMathEntropy`,
  `deriv2_rho_mul_specificEnergy_eq`: second Fréchet derivative identification of the phasic
  Hessian.
* `consVecPhasic`, `consVecPhasicProj`, `consVecShiftedFDeriv`, `coupledEntropyHessianBilin`,
  `coupledEntropyHessianBilin_block_eq`, `hasFDerivAt_fderiv_barotropicMathEntropy`,
  `hasFDerivAt_fderiv_isothermalMathEntropy`, `hasFDerivAt_fderiv_isentropicMathEntropy`:
  the coupled block Hessian (`\eqref{eq:convexity-Hessian-1}`–`\eqref{eq:convexity-positivity}`)
  and its identification as the exact second Fréchet derivative of $U(\mathbf{u})$.
* `coupledEntropyHessian_quadForm_eq`, `coupledEntropyHessian_posSemidef`,
  `exists_nonzero_coupledEntropyHessian_quadForm_eq_zero`,
  `coupledEntropyHessian_minus_sign_ne`: quadratic form identity with the corrected
  $\mathbf{b}_K + a \mathbf{u}_K$ sign, positive semidefiniteness, nontrivial nullspace witness,
  and sign-erratum counterexample.
* `convexOn_perspective`, `convexOn_mul_of_convexOn_inv`, `convexOn_barotropicMathEntropy`,
  `convexOn_isothermalMathEntropy`, `convexOn_isentropicMathEntropy`,
  `not_strictConvexOn_barotropicMathEntropy`, `not_strictConvexOn_isothermalMathEntropy`,
  `not_strictConvexOn_isentropicMathEntropy`: convexity and non-strict convexity of the
  barotropic, isothermal, and isentropic mathematical entropies on `physicalConservativeDomain`.
* `table3LeftPrim_entropy_witness`: concrete verification on the four-component Table 3 Riemann
  benchmark state.

## Formalization Notes

* In Theorem 4.1 (`\eqref{eq:convexity-positivity}`, line 1992 of
  `baer-nunziato-barotrop-arXiv-v1.tex`, `arXiv:2407.06919v1`), the $K$-th quadratic term is
  written $(\mathbf{b}_K - a \mathbf{u}_K)^T \mathbf{U}_K'' (\mathbf{b}_K - a \mathbf{u}_K)$
  instead of $(\mathbf{b}_K + a \mathbf{u}_K)^T \mathbf{U}_K'' (\mathbf{b}_K + a \mathbf{u}_K)$
  following from $\partial \alpha_K / \partial \alpha_l = -1$ and the cross-term on line 1983.
  `coupledEntropyHessian_quadForm_eq` proves the identity with $+ a \mathbf{u}_K$ and
  `coupledEntropyHessian_minus_sign_ne` witnesses that replacing $+ a \mathbf{u}_K$ with
  $- a \mathbf{u}_K$ disagrees with the true Hessian quadratic form on every nullspace vector.
-/

public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2407_06919

/-! ### Phasic entropy Hessian matrix and second Fréchet derivative -/

section PhasicHessian

private def realInnerCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ inner ℝ x y
          map_add' := inner_add_right x
          map_smul' := fun r y ↦ by simp [real_inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [real_inner_smul_left] }
    1 (fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y)

private theorem realInnerCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : realInnerCLM H x y = inner ℝ x y := rfl

private theorem realInnerCLM_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : realInnerCLM H x = innerSL ℝ x :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Single-phase entropy Hessian matrix
$\frac{1}{\rho}\begin{pmatrix} c^2 + \|\mathbf{v}\|^2 & -\mathbf{v}^T \\
-\mathbf{v} & \mathbf{I}_d \end{pmatrix}$ in conservative phasic coordinates
$(\rho, \rho \mathbf{v}) \in \mathbb{R} \times \mathbb{R}^d$. -/
def phasicEntropyHessian (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl _, Sum.inl _ => (c ^ 2 + ‖v‖ ^ 2) / ρ
    | Sum.inl _, Sum.inr j => -v j / ρ
    | Sum.inr i, Sum.inl _ => -v i / ρ
    | Sum.inr i, Sum.inr j => (if i = j then 1 else 0) / ρ

theorem phasicEntropyHessian_def (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    phasicEntropyHessian d ρ c v =
      Matrix.of fun a b ↦
        match a, b with
        | Sum.inl _, Sum.inl _ => (c ^ 2 + ‖v‖ ^ 2) / ρ
        | Sum.inl _, Sum.inr j => -v j / ρ
        | Sum.inr i, Sum.inl _ => -v i / ρ
        | Sum.inr i, Sum.inr j => (if i = j then 1 else 0) / ρ := by
  ext a b; rcases a with u | i <;> rcases b with w | j <;> rfl

@[simp, grind =]
theorem phasicEntropyHessian_inl_inl (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (u₁ u₂ : Unit) :
    phasicEntropyHessian d ρ c v (Sum.inl u₁) (Sum.inl u₂) = (c ^ 2 + ‖v‖ ^ 2) / ρ := by
  rw [phasicEntropyHessian_def]; rfl

@[simp, grind =]
theorem phasicEntropyHessian_inl_inr (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (u : Unit) (j : Fin d) :
    phasicEntropyHessian d ρ c v (Sum.inl u) (Sum.inr j) = -v j / ρ := by
  rw [phasicEntropyHessian_def]; rfl

@[simp, grind =]
theorem phasicEntropyHessian_inr_inl (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (u : Unit) :
    phasicEntropyHessian d ρ c v (Sum.inr i) (Sum.inl u) = -v i / ρ := by
  rw [phasicEntropyHessian_def]; rfl

@[simp, grind =]
theorem phasicEntropyHessian_inr_inr (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    phasicEntropyHessian d ρ c v (Sum.inr i) (Sum.inr j) = (if i = j then 1 else 0) / ρ := by
  rw [phasicEntropyHessian_def]; rfl

/-- The single-phase entropy Hessian matrix is symmetric. -/
theorem phasicEntropyHessian_isSymm (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (phasicEntropyHessian d ρ c v).IsSymm := by
  ext a b
  rcases a with u | i <;> rcases b with w | j <;> simp [eq_comm]

/-- The single-phase entropy Hessian matrix is Hermitian over $\mathbb{R}$. -/
theorem phasicEntropyHessian_isHermitian (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (phasicEntropyHessian d ρ c v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact phasicEntropyHessian_isSymm d ρ c v

/-- Conversion of a phasic state pair $(\rho, \mathbf{m}) \in \mathbb{R} \times \mathbb{R}^d$ to
a block vector indexed by `Unit ⊕ Fin d`. -/
def phasicPairToSumVec {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) : Unit ⊕ Fin d → ℝ :=
  Sum.elim (fun _ ↦ z.1) (fun i ↦ z.2 i)

theorem phasicPairToSumVec_def {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicPairToSumVec z = Sum.elim (fun _ ↦ z.1) (fun i ↦ z.2 i) := by
  rw [phasicPairToSumVec]

@[simp, grind =]
theorem phasicPairToSumVec_inl {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) (u : Unit) :
    phasicPairToSumVec z (Sum.inl u) = z.1 := by
  rw [phasicPairToSumVec_def]; rfl

@[simp, grind =]
theorem phasicPairToSumVec_inr {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phasicPairToSumVec z (Sum.inr i) = z.2 i := by
  rw [phasicPairToSumVec_def]; rfl

/-- Continuous bilinear form of the single-phase entropy Hessian
$B(\mathbf{x}, \mathbf{y}) = \frac{1}{\rho}(c^2 x_0 y_0 +
\langle \mathbf{x}_v - x_0 \mathbf{v}, \mathbf{y}_v - y_0 \mathbf{v} \rangle)$. -/
def phasicEntropyHessianBilin {d : ℕ} (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  let fstL : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let φ : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)) - fstL.smulRight v
  (c ^ 2 / ρ) • fstL.smulRight fstL +
    ρ⁻¹ • ((ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ℝ).flip φ).comp ((realInnerCLM (EuclideanSpace ℝ (Fin d))).comp φ)

@[simp, grind =]
theorem phasicEntropyHessianBilin_apply {d : ℕ} (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x y : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicEntropyHessianBilin ρ c v x y =
      (c ^ 2 * (x.1 * y.1) + inner ℝ (x.2 - x.1 • v) (y.2 - y.1 • v)) / ρ := by
  rw [phasicEntropyHessianBilin]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', realInnerCLM_apply, smul_eq_mul]
  ring

/-- Symmetry of the single-phase entropy Hessian bilinear form. -/
theorem phasicEntropyHessianBilin_symm {d : ℕ} (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x y : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicEntropyHessianBilin ρ c v x y = phasicEntropyHessianBilin ρ c v y x := by
  rw [phasicEntropyHessianBilin_apply, phasicEntropyHessianBilin_apply,
    mul_comm x.1 y.1, real_inner_comm]

/-- Matrix representation identity linking `phasicEntropyHessianBilin` to `phasicEntropyHessian`. -/
theorem phasicEntropyHessianBilin_eq_matrix {d : ℕ} (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x y : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicEntropyHessianBilin ρ c v x y =
      phasicPairToSumVec x ⬝ᵥ (phasicEntropyHessian d ρ c v *ᵥ phasicPairToSumVec y) := by
  rw [phasicEntropyHessianBilin_apply]
  have hinner : inner ℝ (x.2 - x.1 • v) (y.2 - y.1 • v) =
      ∑ i : Fin d, (x.2 i - x.1 * v i) * (y.2 i - y.1 * v i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, phasicPairToSumVec_inl, phasicPairToSumVec_inr,
    phasicEntropyHessian_inl_inl, phasicEntropyHessian_inl_inr,
    phasicEntropyHessian_inr_inl, phasicEntropyHessian_inr_inr, hinner, hnorm_v]
  have hdiag : ∀ i : Fin d,
      ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) / ρ * y.2 j = y.2 i / ρ := by
    intro i
    have : ∀ j : Fin d, (if i = j then (1 : ℝ) else 0) / ρ * y.2 j =
        if j = i then y.2 j / ρ else 0 := fun j ↦ by
      by_cases h : j = i
      · subst h; simp [div_eq_inv_mul]
      · have h' : i ≠ j := Ne.symm h; simp [h, h']
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hdiag]
  have h1 : x.1 * ∑ j : Fin d, -v j / ρ * y.2 j = -(x.1 * (∑ j : Fin d, v j * y.2 j) / ρ) := by
    have : ∀ j : Fin d, -v j / ρ * y.2 j = -(v j * y.2 j) / ρ := fun j ↦ by ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_neg_distrib]; ring
  have h2 : ∑ i : Fin d, x.2 i * (-v i / ρ * y.1 + y.2 i / ρ) =
      -(y.1 * (∑ i : Fin d, x.2 i * v i) / ρ) + (∑ i : Fin d, x.2 i * y.2 i) / ρ := by
    have : ∀ i : Fin d, x.2 i * (-v i / ρ * y.1 + y.2 i / ρ) =
        (-(y.1 * (x.2 i * v i)) + x.2 i * y.2 i) / ρ := fun i ↦ by ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring
  have h3 : ∑ i : Fin d, (x.2 i - x.1 * v i) * (y.2 i - y.1 * v i) =
      (∑ i : Fin d, x.2 i * y.2 i) - y.1 * (∑ i : Fin d, x.2 i * v i) -
        x.1 * (∑ i : Fin d, v i * y.2 i) + x.1 * y.1 * ∑ i : Fin d, v i ^ 2 := by
    have ht : ∀ i : Fin d, (x.2 i - x.1 * v i) * (y.2 i - y.1 * v i) =
        x.2 i * y.2 i - y.1 * (x.2 i * v i) - x.1 * (v i * y.2 i) + x.1 * y.1 * v i ^ 2 :=
      fun i ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_add, h1, h2, h3]; ring

/-- Exact sum-of-squares quadratic form of the single-phase entropy Hessian:
$\mathbf{x}^T \mathbf{U}_k'' \mathbf{x} = \frac{1}{\rho}(c^2 x_0^2 +
\|\mathbf{x}_v - x_0 \mathbf{v}\|^2)$. -/
theorem phasicEntropyHessian_quadForm_eq (d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x : Unit ⊕ Fin d → ℝ) :
    star x ⬝ᵥ (phasicEntropyHessian d ρ c v *ᵥ x) =
      (c ^ 2 * x (Sum.inl ()) ^ 2 +
        ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ x (Sum.inr i)) - x (Sum.inl ()) • v‖ ^ 2) /
          ρ := by
  let z : ℝ × EuclideanSpace ℝ (Fin d) :=
    (x (Sum.inl ()), (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ x (Sum.inr i)))
  have hz : phasicPairToSumVec z = x := by
    funext a; rcases a with u | i
    · cases u; simp [z]
    · simp [z]
  have h := phasicEntropyHessianBilin_eq_matrix ρ c v z z
  rw [hz, phasicEntropyHessianBilin_apply, real_inner_self_eq_norm_sq, ← sq (z.1)] at h
  simpa only [star_trivial, z] using h.symm

/-- The single-phase entropy Hessian matrix is positive definite whenever $\rho > 0$ and $c > 0$.
-/
theorem phasicEntropyHessian_posDef (d : ℕ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin d)) :
    (phasicEntropyHessian d ρ c v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (phasicEntropyHessian_isHermitian d ρ c v) ?_
  intro x hx
  rw [phasicEntropyHessian_quadForm_eq]
  apply div_pos _ hρ
  by_cases hx0 : x (Sum.inl ()) = 0
  · have hxv_ne : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ x (Sum.inr i)) ≠ 0 := by
      intro h0
      apply hx
      funext a
      cases a with
      | inl u => cases u; exact hx0
      | inr i =>
        have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) h0
        simpa using hi
    rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add, zero_smul, sub_zero]
    exact sq_pos_of_pos (norm_pos_iff.2 hxv_ne)
  · have h1 : 0 < c ^ 2 * x (Sum.inl ()) ^ 2 := mul_pos (sq_pos_of_pos hc) (sq_pos_of_ne_zero hx0)
    have h2 : 0 ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ x (Sum.inr i)) -
        x (Sum.inl ()) • v‖ ^ 2 := sq_nonneg _
    linarith

/-- Nonnegativity of the single-phase entropy Hessian quadratic form for $\rho > 0$. -/
theorem phasicEntropyHessianBilin_quadForm_nonneg {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (x : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ phasicEntropyHessianBilin ρ c v x x := by
  rw [phasicEntropyHessianBilin_apply, real_inner_self_eq_norm_sq]
  apply div_nonneg _ hρ.le
  nlinarith [sq_nonneg c, sq_nonneg x.1, sq_nonneg ‖x.2 - x.1 • v‖]

/-- Strict positivity of the single-phase entropy Hessian quadratic form on nonzero tangent
vectors whenever $\rho > 0$ and $c > 0$. -/
theorem phasicEntropyHessianBilin_quadForm_pos {d : ℕ} {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin d)) {x : ℝ × EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < phasicEntropyHessianBilin ρ c v x x := by
  rw [phasicEntropyHessianBilin_apply, real_inner_self_eq_norm_sq]
  apply div_pos _ hρ
  by_cases hx1 : x.1 = 0
  · have hx2 : x.2 ≠ 0 := fun h0 ↦ hx (Prod.ext hx1 h0)
    rw [hx1, mul_zero, mul_zero, zero_add, zero_smul, sub_zero]
    exact sq_pos_of_pos (norm_pos_iff.2 hx2)
  · have h1 : 0 < c ^ 2 * (x.1 * x.1) := by nlinarith [sq_pos_of_pos hc, sq_pos_of_ne_zero hx1]
    linarith [sq_nonneg ‖x.2 - x.1 • v‖]

/-- First derivative $\frac{d}{d\rho}(\rho h(\rho)) = h(\rho) + p(\rho)/\rho$ for a specific
thermodynamic potential $h$ satisfying $h'(\rho) = p(\rho)/\rho^2$. -/
theorem hasDerivAt_rho_mul_specificEnergy {h p : ℝ → ℝ} {ρ : ℝ}
    (hh : HasDerivAt h (p ρ / ρ ^ 2) ρ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun r ↦ r * h r) (h ρ + p ρ / ρ) ρ := by
  refine ((hasDerivAt_id ρ).mul hh).congr_deriv ?_
  simp only [id_eq, one_mul]
  field_simp [hρ]

/-- First derivative $\frac{d}{d\rho}(h(\rho) + p(\rho)/\rho) = p'(\rho)/\rho$ for a specific
thermodynamic potential $h$ satisfying $h'(\rho) = p(\rho)/\rho^2$. -/
theorem hasDerivAt_specificEnthalpy {h p : ℝ → ℝ} {ρ p' : ℝ}
    (hh : HasDerivAt h (p ρ / ρ ^ 2) ρ) (hp : HasDerivAt p p' ρ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun r ↦ h r + p r / r) (p' / ρ) ρ := by
  refine (hh.add (hp.div (hasDerivAt_id ρ) hρ)).congr_deriv ?_
  simp only [id_eq, mul_one]
  field_simp [hρ]; ring

/-- Exact second density derivative $\frac{d^2}{d\rho^2}(\rho h(\rho)) = p'(\rho)/\rho$ on
$(0, \infty)$. -/
theorem deriv2_rho_mul_specificEnergy_eq {h p : ℝ → ℝ} {ρ p' : ℝ}
    (hh : ∀ r > 0, HasDerivAt h (p r / r ^ 2) r) (hp : HasDerivAt p p' ρ) (hρ : 0 < ρ) :
    deriv (deriv (fun r ↦ r * h r)) ρ = p' / ρ := by
  have hev : deriv (fun r ↦ r * h r) =ᶠ[𝓝 ρ] fun r ↦ h r + p r / r := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact (hasDerivAt_rho_mul_specificEnergy (hh r hr) hr.ne').deriv
  rw [hev.deriv_eq]
  exact (hasDerivAt_specificEnthalpy (hh ρ hρ) hp hρ.ne').deriv

/-- Single-phase mathematical entropy $U_k(\rho, \mathbf{m}) = \rho h(\rho) +
\frac{\|\mathbf{m}\|^2}{2\rho}$ in conservative phasic coordinates. -/
def phasicMathEntropy {d : ℕ} (h : ℝ → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  z.1 * h z.1 + ‖z.2‖ ^ 2 / (2 * z.1)

theorem phasicMathEntropy_def {d : ℕ} (h : ℝ → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicMathEntropy h z = z.1 * h z.1 + ‖z.2‖ ^ 2 / (2 * z.1) := by
  rw [phasicMathEntropy]

private theorem hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    ((hasFDerivAt_inv hg0).comp x hg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  refine (hf.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

/-- Exact first Fréchet derivative of the single-phase mathematical entropy
$U_k(\rho, \mathbf{m}) = \rho h(\rho) + \|\mathbf{m}\|^2 / (2\rho)$ for $\rho > 0$. -/
theorem hasFDerivAt_phasicMathEntropy {d : ℕ} {h p : ℝ → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1)
    (hh : HasDerivAt h (p z.1 / z.1 ^ 2) z.1) :
    HasFDerivAt (phasicMathEntropy h)
      ((h z.1 + p z.1 / z.1 - ‖z.2‖ ^ 2 / (2 * z.1 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (innerSL ℝ (z.1⁻¹ • z.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z := by
  have h1 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ y.1 * h y.1)
      ((h z.1 + p z.1 / z.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z :=
    (hasDerivAt_rho_mul_specificEnergy hh hz.ne').comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖y.2‖ ^ 2 / (2 * y.1))
      ((-(‖z.2‖ ^ 2 / (2 * z.1 ^ 2))) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (innerSL ℝ (z.1⁻¹ • z.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z := by
    refine (hasFDerivAt_div_real hasFDerivAt_snd.norm_sq (hasFDerivAt_fst.const_mul 2)
      (by positivity)).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
    field_simp [hz.ne']; ring
  have hfun : phasicMathEntropy (d := d) h = fun y ↦ y.1 * h y.1 + ‖y.2‖ ^ 2 / (2 * y.1) :=
    funext (phasicMathEntropy_def h)
  rw [hfun]
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Exact second Fréchet derivative of the single-phase mathematical entropy
$U_k(\rho, \mathbf{m})$ at $(\rho, \mathbf{m})$ with $\rho > 0$ and $p'(\rho) = c^2$. -/
theorem hasFDerivAt_fderiv_phasicMathEntropy {d : ℕ} {h p : ℝ → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1) {c : ℝ}
    (hh : ∀ r > 0, HasDerivAt h (p r / r ^ 2) r) (hp : HasDerivAt p (c ^ 2) z.1) :
    HasFDerivAt (fderiv ℝ (phasicMathEntropy h))
      (phasicEntropyHessianBilin z.1 c (z.1⁻¹ • z.2)) z := by
  let fstL : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hev : fderiv ℝ (phasicMathEntropy h) =ᶠ[𝓝 z]
      fun y ↦ (h y.1 + p y.1 / y.1 - ‖y.2‖ ^ 2 / (2 * y.1 ^ 2)) • fstL +
        (realInnerCLM (EuclideanSpace ℝ (Fin d)) (y.1⁻¹ • y.2)).comp sndL := by
    have hopen : IsOpen {y : ℝ × EuclideanSpace ℝ (Fin d) | 0 < y.1} :=
      isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds hz] with y hy
    rw [(hasFDerivAt_phasicMathEntropy hy (hh y.1 hy)).fderiv, realInnerCLM_eq_innerSL]
  have h1 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ h y.1 + p y.1 / y.1)
      ((c ^ 2 / z.1) • fstL) z :=
    (hasDerivAt_specificEnthalpy (hh z.1 hz) hp hz.ne').comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖y.2‖ ^ 2 / (2 * y.1 ^ 2))
      ((-(‖z.2‖ ^ 2 / z.1 ^ 3)) • fstL + (z.1 ^ 2)⁻¹ • (innerSL ℝ z.2).comp sndL) z := by
    refine (hasFDerivAt_div_real hasFDerivAt_snd.norm_sq
      ((hasFDerivAt_fst.pow 2).const_mul 2) (by positivity)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, fstL, sndL]
    field_simp [hz.ne']; ring
  have hvel : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ y.1⁻¹ • y.2)
      (z.1⁻¹ • sndL - (z.1 ^ 2)⁻¹ • fstL.smulRight z.2) z := by
    have hinv : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ y.1⁻¹)
        ((-(z.1 ^ 2)⁻¹) • fstL) z :=
      ((hasFDerivAt_inv hz.ne').comp z hasFDerivAt_fst).congr_fderiv
        (ContinuousLinearMap.ext fun dx ↦ by simp [fstL, smul_eq_mul, mul_comm])
    refine (hinv.smul hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fstL, sndL, smul_eq_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [neg_mul, neg_smul, smul_smul]
  have hcompL : HasFDerivAt
      (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (realInnerCLM (EuclideanSpace ℝ (Fin d)) (y.1⁻¹ • y.2)).comp sndL)
      ((((ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) ℝ).flip sndL).comp
        (realInnerCLM (EuclideanSpace ℝ (Fin d)))).comp
        (z.1⁻¹ • sndL - (z.1 ^ 2)⁻¹ • fstL.smulRight z.2)) z :=
    ((((ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ℝ).flip sndL).comp
      (realInnerCLM (EuclideanSpace ℝ (Fin d)))).hasFDerivAt).comp z hvel
  have htot := ((h1.sub h2).smul_const fstL).add hcompL
  refine (htot.congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ContinuousLinearMap.ext fun dy ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, realInnerCLM_apply, smul_eq_mul, fstL, sndL,
    phasicEntropyHessianBilin_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm dx.2 z.2]
  field_simp [hz.ne']; ring

end PhasicHessian

/-! ### Coupled block Hessian, quadratic form identity, and degeneracy -/

section CoupledHessian

/-- Phasic conservative state $\mathbf{u}_k = (\rho_k, \rho_k \mathbf{v}_k)$ of component $k$
recovered from a mixture conservative state vector. -/
def consVecPhasic {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (consVecRho hK u k, consVecRho hK u k • consVecVel u k)

theorem consVecPhasic_def {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    consVecPhasic hK u k = (consVecRho hK u k, consVecRho hK u k • consVecVel u k) := by
  rw [consVecPhasic]

theorem consVecPhasic_eq_inv_alpha_smul {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    consVecPhasic hK u k = (consVecAlpha hK u k)⁻¹ • u.2 k := by
  have hα := (consVecAlpha_pos_of_mem hu k).ne'
  have hm := (consVecMass_pos_of_mem hu k).ne'
  rw [consVecPhasic_def]
  apply Prod.ext
  · rw [consVecRho_def, Prod.smul_fst, smul_eq_mul, consVecMass_def, div_eq_inv_mul]
  · rw [consVecRho_def, consVecVel_def, Prod.smul_snd, consVecMomentum_def, smul_smul]
    field_simp [hα, hm]

/-- Coordinate projection onto the $k$-th phasic conservative block
$(\alpha_k \rho_k, \alpha_k \rho_k \mathbf{v}_k)$. -/
def consVecPhasicProj {K d : ℕ} (k : Fin K) :
    ConservativeVec K d →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.proj (R := ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (Fin (K - 1) → ℝ) (Fin K → ℝ × EuclideanSpace ℝ (Fin d)))

theorem consVecPhasicProj_def {K d : ℕ} (k : Fin K) :
    consVecPhasicProj (K := K) (d := d) k =
      (ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin (K - 1) → ℝ) (Fin K → ℝ × EuclideanSpace ℝ (Fin d))) := by
  rw [consVecPhasicProj]

@[simp, grind =]
theorem consVecPhasicProj_apply {K d : ℕ} (k : Fin K) (du : ConservativeVec K d) :
    consVecPhasicProj k du = du.2 k := by
  rw [consVecPhasicProj_def]; rfl

/-- Shifted phasic differential $T_k(\mathbf{u})(d\mathbf{u}) = d(\alpha_k \mathbf{u}_k) -
(d\alpha_k) \mathbf{u}_k = \alpha_k \, d\mathbf{u}_k$. -/
def consVecShiftedFDeriv {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    ConservativeVec K d →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  consVecPhasicProj k - (consVecAlphaFDeriv k).smulRight (consVecPhasic hK u k)

theorem consVecShiftedFDeriv_def {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    consVecShiftedFDeriv hK u k =
      consVecPhasicProj k - (consVecAlphaFDeriv k).smulRight (consVecPhasic hK u k) := by
  rw [consVecShiftedFDeriv]

@[simp, grind =]
theorem consVecShiftedFDeriv_apply {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K)
    (dx : ConservativeVec K d) :
    consVecShiftedFDeriv hK u k dx = dx.2 k - consVecAlphaFDeriv k dx • consVecPhasic hK u k := by
  rw [consVecShiftedFDeriv_def]; rfl

/-- Fréchet derivative of the recovered phasic conservative block $\mathbf{u}_k(\mathbf{u}) =
\alpha_k^{-1} (\alpha_k \mathbf{u}_k)$ on the physical conservative domain. -/
theorem hasFDerivAt_consVecPhasic {K d : ℕ} (hK : 2 ≤ K) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecPhasic hK x k)
      ((consVecAlpha hK u k)⁻¹ • consVecShiftedFDeriv hK u k) u := by
  have hα := (consVecAlpha_pos_of_mem hu k).ne'
  have hev : (fun x ↦ consVecPhasic hK x k) =ᶠ[𝓝 u]
      fun x ↦ (consVecAlpha hK x k)⁻¹ • x.2 k := by
    filter_upwards [(isOpen_physicalConservativeDomain hK).mem_nhds hu] with x hx
    exact consVecPhasic_eq_inv_alpha_smul hx k
  have hinv : HasFDerivAt (fun x ↦ (consVecAlpha hK x k)⁻¹)
      ((-(consVecAlpha hK u k ^ 2)⁻¹) • consVecAlphaFDeriv k) u :=
    ((hasFDerivAt_inv hα).comp u (hasFDerivAt_consVecAlpha hK u k)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        ring)
  have hproj : HasFDerivAt (fun x : ConservativeVec K d ↦ x.2 k) (consVecPhasicProj k) u :=
    (consVecPhasicProj k).hasFDerivAt
  refine ((hinv.smul hproj).congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    consVecPhasicProj_apply, consVecShiftedFDeriv_apply,
    consVecPhasic_eq_inv_alpha_smul hu k, smul_sub, smul_smul, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1; congr 1
  field_simp [hα]

/-- Coupled entropy Hessian bilinear form on `ConservativeVec K d`:
$\mathbf{x}^T \mathbf{U}''(\mathbf{u}) \mathbf{y} = \sum_{k=1}^K \frac{1}{\alpha_k}
\mathbf{U}_k''(T_k(\mathbf{u})\mathbf{x},\, T_k(\mathbf{u})\mathbf{y})$. -/
def coupledEntropyHessianBilin {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u : ConservativeVec K d) :
    ConservativeVec K d →L[ℝ] ConservativeVec K d →L[ℝ] ℝ :=
  ∑ k : Fin K, (consVecAlpha hK u k)⁻¹ •
    (((ContinuousLinearMap.compL ℝ (ConservativeVec K d)
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip (consVecShiftedFDeriv hK u k)).comp
      ((phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)).comp
        (consVecShiftedFDeriv hK u k)))

theorem coupledEntropyHessianBilin_def {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u : ConservativeVec K d) :
    coupledEntropyHessianBilin hK c u =
      ∑ k : Fin K, (consVecAlpha hK u k)⁻¹ •
        (((ContinuousLinearMap.compL ℝ (ConservativeVec K d)
            (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip (consVecShiftedFDeriv hK u k)).comp
          ((phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)).comp
            (consVecShiftedFDeriv hK u k))) := by
  rw [coupledEntropyHessianBilin]

@[simp, grind =]
theorem coupledEntropyHessianBilin_apply {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u x y : ConservativeVec K d) :
    coupledEntropyHessianBilin hK c u x y =
      ∑ k : Fin K, (consVecAlpha hK u k)⁻¹ *
        phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)
          (x.2 k - consVecAlphaFDeriv k x • consVecPhasic hK u k)
          (y.2 k - consVecAlphaFDeriv k y • consVecPhasic hK u k) := by
  rw [coupledEntropyHessianBilin_def]
  simp [smul_eq_mul]

/-- Symmetry of the coupled entropy Hessian bilinear form. -/
theorem coupledEntropyHessianBilin_symm {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u x y : ConservativeVec K d) :
    coupledEntropyHessianBilin hK c u x y = coupledEntropyHessianBilin hK c u y x := by
  rw [coupledEntropyHessianBilin_apply, coupledEntropyHessianBilin_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phasicEntropyHessianBilin_symm]

private theorem sum_fin_split_last {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) :
    (∑ k : Fin K, f k) = (∑ l : Fin (K - 1), f ⟨l.val, by omega⟩) + f ⟨K - 1, by omega⟩ := by
  have heq : (∑ k : Fin K, f k) =
      ∑ j : Fin ((K - 1) + 1), f (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) j) :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm) _ _ (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_castSucc]
  rfl

/-- Explicit block decomposition of the coupled entropy Hessian into the $(\boldsymbol{\alpha},
\boldsymbol{\alpha})$, $(\boldsymbol{\alpha}, \alpha_k \mathbf{u}_k)$,
$(\alpha_k \mathbf{u}_k, \boldsymbol{\alpha})$, and
$(\alpha_k \mathbf{u}_k, \alpha_k \mathbf{u}_k)$ blocks. -/
theorem coupledEntropyHessianBilin_block_eq {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u x y : ConservativeVec K d) :
    let B : Fin K → (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      fun k ↦ phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)
    let ax := ∑ l : Fin (K - 1), x.1 l
    let ay := ∑ l : Fin (K - 1), y.1 l
    coupledEntropyHessianBilin hK c u x y =
      ((∑ l : Fin (K - 1), (consVecAlpha hK u ⟨l.val, by omega⟩)⁻¹ * (x.1 l * y.1 l) *
          B ⟨l.val, by omega⟩ (consVecPhasic hK u ⟨l.val, by omega⟩)
            (consVecPhasic hK u ⟨l.val, by omega⟩)) +
        (consVecAlpha hK u ⟨K - 1, by omega⟩)⁻¹ * (ax * ay) *
          B ⟨K - 1, by omega⟩ (consVecPhasic hK u ⟨K - 1, by omega⟩)
            (consVecPhasic hK u ⟨K - 1, by omega⟩)) +
      (∑ k : Fin K, (consVecAlpha hK u k)⁻¹ *
        (-(consVecAlphaFDeriv k x) * B k (consVecPhasic hK u k) (y.2 k))) +
      (∑ k : Fin K, (consVecAlpha hK u k)⁻¹ *
        (-(consVecAlphaFDeriv k y) * B k (x.2 k) (consVecPhasic hK u k) +
          B k (x.2 k) (y.2 k))) := by
  intro B ax ay
  rw [coupledEntropyHessianBilin_apply]
  have hsplit : ∀ k : Fin K,
      (consVecAlpha hK u k)⁻¹ *
        B k (x.2 k - consVecAlphaFDeriv k x • consVecPhasic hK u k)
          (y.2 k - consVecAlphaFDeriv k y • consVecPhasic hK u k) =
      (consVecAlpha hK u k)⁻¹ * (consVecAlphaFDeriv k x * consVecAlphaFDeriv k y) *
          B k (consVecPhasic hK u k) (consVecPhasic hK u k) +
        (consVecAlpha hK u k)⁻¹ *
          (-(consVecAlphaFDeriv k x) * B k (consVecPhasic hK u k) (y.2 k)) +
        (consVecAlpha hK u k)⁻¹ *
          (-(consVecAlphaFDeriv k y) * B k (x.2 k) (consVecPhasic hK u k) +
            B k (x.2 k) (y.2 k)) := by
    intro k
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 2
  rw [sum_fin_split_last hK]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply, l.isLt]
  · simp [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply, ax, ay]

private theorem phasicEntropyHessianBilin_self_apply {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    phasicEntropyHessianBilin ρ c v (ρ, ρ • v) w = c ^ 2 * w.1 := by
  rw [phasicEntropyHessianBilin_apply, sub_self, inner_zero_left, add_zero]
  field_simp [hρ]

private theorem fderiv_sum_phasic_eq {K d : ℕ} (hK : 2 ≤ K) {h p : Fin K → ℝ → ℝ}
    (hh : ∀ k, ∀ ρ > 0, HasDerivAt (h k) (p k ρ / ρ ^ 2) ρ)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    {L : ConservativeVec K d →L[ℝ] ℝ}
    (hL : L = (∑ l : Fin (K - 1),
        (-p ⟨l.val, by omega⟩ (consVecRho hK u ⟨l.val, by omega⟩) +
          p ⟨K - 1, by omega⟩ (consVecRho hK u ⟨K - 1, by omega⟩)) •
          consVecAlphaInitFDeriv l) +
       ∑ k : Fin K,
        ((h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
          (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))) :
    L = ∑ k : Fin K, ((-p k (consVecRho hK u k)) • consVecAlphaFDeriv k +
      (fderiv ℝ (phasicMathEntropy (h k)) (consVecPhasic hK u k)).comp (consVecPhasicProj k)) := by
  rw [hL]
  refine ContinuousLinearMap.ext fun du ↦ ?_
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    consVecAlphaInitFDeriv_apply, consVecMassFDeriv_apply, consVecMomentumFDeriv_apply,
    consVecPhasicProj_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hαsum : (∑ k : Fin K, -p k (consVecRho hK u k) * consVecAlphaFDeriv k du) =
      ∑ l : Fin (K - 1), (-p ⟨l.val, by omega⟩ (consVecRho hK u ⟨l.val, by omega⟩) +
        p ⟨K - 1, by omega⟩ (consVecRho hK u ⟨K - 1, by omega⟩)) * du.1 l := by
    simpa [neg_add_eq_sub] using sum_alphaFDeriv_mul hK (fun k ↦ -p k (consVecRho hK u k)) du
  rw [hαsum]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hρ := consVecRho_pos_of_mem hu k
  have hph_z : (consVecPhasic hK u k).1 = consVecRho hK u k := by rw [consVecPhasic_def]
  have hph_v : (consVecPhasic hK u k).1⁻¹ • (consVecPhasic hK u k).2 = consVecVel u k := by
    rw [consVecPhasic_def, inv_smul_smul₀ hρ.ne']
  have hph_norm : ‖(consVecPhasic hK u k).2‖ ^ 2 / (2 * (consVecPhasic hK u k).1 ^ 2) =
      ‖consVecVel u k‖ ^ 2 / 2 := by
    rw [consVecPhasic_def, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]
    field_simp [hρ.ne']
  rw [(hasFDerivAt_phasicMathEntropy (hph_z.symm ▸ hρ)
    (hph_z.symm ▸ hh k (consVecRho hK u k) hρ)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, hph_v, hph_norm]
  rw [hph_z]

private theorem hasFDerivAt_fderiv_entropy_aux {K d : ℕ} (hK : 2 ≤ K)
    {h p : Fin K → ℝ → ℝ} (c : Fin K → ℝ)
    (hh : ∀ k, ∀ ρ > 0, HasDerivAt (h k) (p k ρ / ρ ^ 2) ρ)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (hp : ∀ k, HasDerivAt (p k) (c k ^ 2) (consVecRho hK u k))
    {U : ConservativeVec K d → ℝ}
    (hU_deriv : ∀ x ∈ physicalConservativeDomain hK,
      fderiv ℝ U x =
        ∑ k : Fin K, ((-p k (consVecRho hK x k)) • consVecAlphaFDeriv k +
          (fderiv ℝ (phasicMathEntropy (h k)) (consVecPhasic hK x k)).comp
            (consVecPhasicProj k))) :
    HasFDerivAt (fderiv ℝ U) (coupledEntropyHessianBilin hK c u) u := by
  have hev : fderiv ℝ U =ᶠ[𝓝 u]
      ∑ k : Fin K, fun x ↦ (-p k (consVecRho hK x k)) • consVecAlphaFDeriv k +
        (fderiv ℝ (phasicMathEntropy (h k)) (consVecPhasic hK x k)).comp
          (consVecPhasicProj k) := by
    filter_upwards [(isOpen_physicalConservativeDomain hK).mem_nhds hu] with x hx
    rw [Finset.sum_apply]
    exact hU_deriv x hx
  have hterm : ∀ k : Fin K, HasFDerivAt
      (fun x ↦ (-p k (consVecRho hK x k)) • consVecAlphaFDeriv k +
        (fderiv ℝ (phasicMathEntropy (h k)) (consVecPhasic hK x k)).comp (consVecPhasicProj k))
      ((consVecAlpha hK u k)⁻¹ •
        (((ContinuousLinearMap.compL ℝ (ConservativeVec K d)
            (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip (consVecShiftedFDeriv hK u k)).comp
          ((phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)).comp
            (consVecShiftedFDeriv hK u k)))) u := by
    intro k
    have hρ := consVecRho_pos_of_mem hu k
    have hα := consVecAlpha_pos_of_mem hu k
    have hp_fderiv : HasFDerivAt (fun x ↦ -p k (consVecRho hK x k))
        (-((c k ^ 2) • ((consVecAlpha hK u k)⁻¹ • consVecMassFDeriv k -
          (consVecRho hK u k / consVecAlpha hK u k) • consVecAlphaFDeriv k))) u :=
      ((hp k).comp_hasFDerivAt u (hasFDerivAt_consVecRho hK hu k)).neg
    have hpart1 := hp_fderiv.smul_const (consVecAlphaFDeriv (d := d) k)
    have hph_z : (consVecPhasic hK u k).1 = consVecRho hK u k := by rw [consVecPhasic_def]
    have hph_v : (consVecPhasic hK u k).1⁻¹ • (consVecPhasic hK u k).2 = consVecVel u k := by
      rw [consVecPhasic_def, inv_smul_smul₀ hρ.ne']
    have hUk2 : HasFDerivAt (fderiv ℝ (phasicMathEntropy (h k)))
        (phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k))
        (consVecPhasic hK u k) := by
      have h0 := hasFDerivAt_fderiv_phasicMathEntropy
        (z := consVecPhasic hK u k) (hph_z.symm ▸ hρ) (c := c k)
        (hh k) (hph_z.symm ▸ hp k)
      rw [hph_v, hph_z] at h0
      exact h0
    let compProj := (ContinuousLinearMap.compL ℝ (ConservativeVec K d)
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip (consVecPhasicProj k)
    have hpart2a : HasFDerivAt
        (fun z ↦ (fderiv ℝ (phasicMathEntropy (h k)) z).comp (consVecPhasicProj k))
        (compProj.comp (phasicEntropyHessianBilin (consVecRho hK u k) (c k) (consVecVel u k)))
        (consVecPhasic hK u k) :=
      compProj.hasFDerivAt.comp (consVecPhasic hK u k) hUk2
    have hpart2 := hpart2a.comp u (hasFDerivAt_consVecPhasic hK hu k)
    refine (hpart1.add hpart2).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ContinuousLinearMap.ext fun dy ↦ ?_)
    simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, consVecPhasicProj_apply, consVecShiftedFDeriv_apply,
      consVecMassFDeriv_apply, map_smul, map_sub, smul_eq_mul, compProj]
    rw [phasicEntropyHessianBilin_symm _ _ _ (dx.2 k) (consVecPhasic hK u k), consVecPhasic_def]
    simp_rw [phasicEntropyHessianBilin_self_apply hρ.ne']
    field_simp [hα.ne']; ring
  refine ((HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k).congr_of_eventuallyEq hev)
    |>.congr_fderiv ?_
  rw [coupledEntropyHessianBilin_def]

/-- The coupled block Hessian is the exact second Fréchet derivative of the general barotropic
mathematical entropy at every point of `physicalConservativeDomain hK`. -/
theorem hasFDerivAt_fderiv_barotropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (fderiv ℝ (barotropicMathEntropy hK eos))
      (coupledEntropyHessianBilin hK (fun k ↦ (eos k).soundSpeed (consVecRho hK u k)) u) u := by
  refine hasFDerivAt_fderiv_entropy_aux hK
    (h := fun k ↦ (eos k).internalEnergy) (p := fun k ↦ (eos k).pressure)
    (fun k ↦ (eos k).soundSpeed (consVecRho hK u k))
    (fun k ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ) hu ?_ ?_
  · intro k
    have hρ := consVecRho_pos_of_mem hu k
    rw [(eos k).sq_soundSpeed hρ]
    exact (eos k).hasDerivAt_pressure (consVecRho hK u k) hρ
  · intro x hx
    exact fderiv_sum_phasic_eq hK (fun k ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ) hx
      (hasFDerivAt_barotropicMathEntropy hK eos hx).fderiv

/-- The coupled block Hessian is the exact second Fréchet derivative of the isothermal
mathematical entropy at every point of `physicalConservativeDomain hK`. -/
theorem hasFDerivAt_fderiv_isothermalMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (fderiv ℝ (isothermalMathEntropy hK sg))
      (coupledEntropyHessianBilin hK (fun k ↦ isothermalSoundSpeed (sg k)) u) u := by
  refine hasFDerivAt_fderiv_entropy_aux hK
    (h := fun k ↦ isothermalSpecificFreeEnergy (sg k))
    (p := fun k ↦ isothermalPressure (sg k))
    (fun k ↦ isothermalSoundSpeed (sg k))
    (fun k _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) hu ?_ ?_
  · intro k
    have hfun : isothermalPressure (sg k) =
        fun r ↦ isothermalSoundSpeed (sg k) ^ 2 * r - (sg k).pi :=
      funext (isothermalPressure_def (sg k))
    rw [hfun]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (consVecRho hK u k)).const_mul
        (isothermalSoundSpeed (sg k) ^ 2)).sub_const (sg k).pi
  · intro x hx
    exact fderiv_sum_phasic_eq hK
      (fun k _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) hx
      (hasFDerivAt_isothermalMathEntropy hK sg hx).fderiv

/-- The coupled block Hessian is the exact second Fréchet derivative of the isentropic
stiffened-gas mathematical entropy at every point of `physicalConservativeDomain hK`. -/
theorem hasFDerivAt_fderiv_isentropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (fderiv ℝ (isentropicMathEntropy hK sg p0 T0))
      (coupledEntropyHessianBilin hK
        (fun k ↦ (isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)).soundSpeed
          (consVecRho hK u k)) u) u := by
  have hfun : isentropicMathEntropy (d := d) hK sg p0 T0 =
      barotropicMathEntropy hK
        (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) := by
    ext x; rw [isentropicMathEntropy_def, barotropicMathEntropy_def]; rfl
  rw [hfun]
  exact hasFDerivAt_fderiv_barotropicMathEntropy hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) hu

/-- Exact quadratic form identity for the coupled entropy Hessian:
$\mathbf{x}^T \mathbf{U}'' \mathbf{x} = \sum_{l=1}^{K-1} \frac{1}{\alpha_l}
(\mathbf{b}_l - a_l \mathbf{u}_l)^T \mathbf{U}_l'' (\mathbf{b}_l - a_l \mathbf{u}_l) +
\frac{1}{\alpha_K} (\mathbf{b}_K + a \mathbf{u}_K)^T \mathbf{U}_K''
(\mathbf{b}_K + a \mathbf{u}_K)$ with $a = \sum_{l=1}^{K-1} a_l$. -/
theorem coupledEntropyHessian_quadForm_eq {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    (u x : ConservativeVec K d) :
    coupledEntropyHessianBilin hK c u x x =
      (∑ l : Fin (K - 1),
        (consVecAlpha hK u ⟨l.val, by omega⟩)⁻¹ *
          phasicEntropyHessianBilin (consVecRho hK u ⟨l.val, by omega⟩)
            (c ⟨l.val, by omega⟩) (consVecVel u ⟨l.val, by omega⟩)
            (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩)
            (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩)) +
      (consVecAlpha hK u ⟨K - 1, by omega⟩)⁻¹ *
        phasicEntropyHessianBilin (consVecRho hK u ⟨K - 1, by omega⟩)
          (c ⟨K - 1, by omega⟩) (consVecVel u ⟨K - 1, by omega⟩)
          (x.2 ⟨K - 1, by omega⟩ + (∑ l : Fin (K - 1), x.1 l) •
            consVecPhasic hK u ⟨K - 1, by omega⟩)
          (x.2 ⟨K - 1, by omega⟩ + (∑ l : Fin (K - 1), x.1 l) •
            consVecPhasic hK u ⟨K - 1, by omega⟩) := by
  rw [coupledEntropyHessianBilin_apply, sum_fin_split_last hK]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply, l.isLt]
  · simp [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply, neg_smul, sub_neg_eq_add]

/-- The coupled entropy Hessian is positive semidefinite at every point of
`physicalConservativeDomain hK`. -/
theorem coupledEntropyHessian_posSemidef {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (x : ConservativeVec K d) :
    0 ≤ coupledEntropyHessianBilin hK c u x x := by
  rw [coupledEntropyHessianBilin_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.2 (consVecAlpha_pos_of_mem hu k).le) ?_
  exact phasicEntropyHessianBilin_quadForm_nonneg (consVecRho_pos_of_mem hu k) (c k)
    (consVecVel u k) _

/-- The coupled entropy Hessian is never positive definite: at every physical state there exists
a nonzero tangent vector in its nullspace (keeping phasic densities and velocities fixed while
varying volume fractions). -/
theorem exists_nonzero_coupledEntropyHessian_quadForm_eq_zero {K d : ℕ} (hK : 2 ≤ K)
    (c : Fin K → ℝ) (u : ConservativeVec K d) :
    ∃ x : ConservativeVec K d, x ≠ 0 ∧ coupledEntropyHessianBilin hK c u x x = 0 := by
  let x : ConservativeVec K d :=
    (fun _ ↦ 1, fun k ↦ extendAlphaFDeriv k (fun _ ↦ 1) • consVecPhasic hK u k)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have h0 := congr_arg (fun v : ConservativeVec K d ↦ v.1 ⟨0, by omega⟩) hx0
    simp [x] at h0
  · rw [coupledEntropyHessianBilin_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdiff : x.2 k - consVecAlphaFDeriv k x • consVecPhasic hK u k = 0 := by simp [x]
    rw [hdiff, map_zero, mul_zero]

/-- Sign-erratum witness: replacing the $K$-th term $\mathbf{b}_K + a \mathbf{u}_K$ by
$\mathbf{b}_K - a \mathbf{u}_K$ fails to equal $\mathbf{x}^T \mathbf{U}'' \mathbf{x}$ whenever
$c_K \ne 0$, producing a strictly positive value on a nullspace vector of the true Hessian. -/
theorem coupledEntropyHessian_minus_sign_ne {K d : ℕ} (hK : 2 ≤ K) (c : Fin K → ℝ)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (hcK : c ⟨K - 1, by omega⟩ ≠ 0) :
    ∃ x : ConservativeVec K d,
      coupledEntropyHessianBilin hK c u x x = 0 ∧
      (∑ l : Fin (K - 1),
        (consVecAlpha hK u ⟨l.val, by omega⟩)⁻¹ *
          phasicEntropyHessianBilin (consVecRho hK u ⟨l.val, by omega⟩)
            (c ⟨l.val, by omega⟩) (consVecVel u ⟨l.val, by omega⟩)
            (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩)
            (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩)) +
      (consVecAlpha hK u ⟨K - 1, by omega⟩)⁻¹ *
        phasicEntropyHessianBilin (consVecRho hK u ⟨K - 1, by omega⟩)
          (c ⟨K - 1, by omega⟩) (consVecVel u ⟨K - 1, by omega⟩)
          (x.2 ⟨K - 1, by omega⟩ - (∑ l : Fin (K - 1), x.1 l) •
            consVecPhasic hK u ⟨K - 1, by omega⟩)
          (x.2 ⟨K - 1, by omega⟩ - (∑ l : Fin (K - 1), x.1 l) •
            consVecPhasic hK u ⟨K - 1, by omega⟩) ≠
      coupledEntropyHessianBilin hK c u x x := by
  let x : ConservativeVec K d :=
    (fun _ ↦ 1, fun k ↦ extendAlphaFDeriv k (fun _ ↦ 1) • consVecPhasic hK u k)
  have hzero : coupledEntropyHessianBilin hK c u x x = 0 := by
    rw [coupledEntropyHessianBilin_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdiff : x.2 k - consVecAlphaFDeriv k x • consVecPhasic hK u k = 0 := by simp [x]
    rw [hdiff, map_zero, mul_zero]
  refine ⟨x, hzero, ?_⟩
  rw [hzero]
  have hinit : ∑ l : Fin (K - 1),
      (consVecAlpha hK u ⟨l.val, by omega⟩)⁻¹ *
        phasicEntropyHessianBilin (consVecRho hK u ⟨l.val, by omega⟩)
          (c ⟨l.val, by omega⟩) (consVecVel u ⟨l.val, by omega⟩)
          (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩)
          (x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hdiff : x.2 ⟨l.val, by omega⟩ - x.1 l • consVecPhasic hK u ⟨l.val, by omega⟩ = 0 := by
      simp [x, l.isLt]
    rw [hdiff, map_zero, mul_zero]
  rw [hinit, zero_add]
  have hsum1 : (∑ _l : Fin (K - 1), x.1 _l) = ((K - 1 : ℕ) : ℝ) := by simp [x]
  have hxK : x.2 ⟨K - 1, by omega⟩ =
      -((K - 1 : ℕ) : ℝ) • consVecPhasic hK u ⟨K - 1, by omega⟩ := by
    simp [x]
  have hdiffK : x.2 ⟨K - 1, by omega⟩ - (∑ l : Fin (K - 1), x.1 l) •
      consVecPhasic hK u ⟨K - 1, by omega⟩ =
      (-2 * ((K - 1 : ℕ) : ℝ)) • consVecPhasic hK u ⟨K - 1, by omega⟩ := by
    rw [hxK, hsum1, ← sub_smul]; congr 1; ring
  rw [hdiffK]
  have hρK := consVecRho_pos_of_mem hu ⟨K - 1, by omega⟩
  have hαK := consVecAlpha_pos_of_mem hu ⟨K - 1, by omega⟩
  have hB : phasicEntropyHessianBilin (consVecRho hK u ⟨K - 1, by omega⟩)
      (c ⟨K - 1, by omega⟩) (consVecVel u ⟨K - 1, by omega⟩)
      ((-2 * ((K - 1 : ℕ) : ℝ)) • consVecPhasic hK u ⟨K - 1, by omega⟩)
      ((-2 * ((K - 1 : ℕ) : ℝ)) • consVecPhasic hK u ⟨K - 1, by omega⟩) =
      (4 * ((K - 1 : ℕ) : ℝ) ^ 2) * c ⟨K - 1, by omega⟩ ^ 2 *
        consVecRho hK u ⟨K - 1, by omega⟩ := by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      consVecPhasic_def, phasicEntropyHessianBilin_self_apply hρK.ne']
    ring
  rw [hB]
  have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hpos : 0 < (consVecAlpha hK u ⟨K - 1, by omega⟩)⁻¹ *
      (4 * ((K - 1 : ℕ) : ℝ) ^ 2 * c ⟨K - 1, by omega⟩ ^ 2 *
        consVecRho hK u ⟨K - 1, by omega⟩) := by
    have hc2 : 0 < c ⟨K - 1, by omega⟩ ^ 2 := sq_pos_of_ne_zero hcK
    positivity
  exact hpos.ne'

end CoupledHessian

/-! ### Convexity and non-strict convexity of the mathematical entropies -/

section EntropyConvexity

/-- The perspective function $(\alpha, \mathbf{y}) \mapsto \alpha \, f(\alpha^{-1} \mathbf{y})$
of a convex function $f$ on a convex set $S$ is convex on the cone
$\{(\alpha, \mathbf{y}) \mid \alpha > 0,\, \alpha^{-1} \mathbf{y} \in S\}$. -/
theorem convexOn_perspective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ {p : ℝ × E | 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ S} (fun p ↦ p.1 * f (p.1⁻¹ • p.2)) := by
  have hpos : ∀ {p1 q1 a b : ℝ}, 0 < p1 → 0 < q1 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < a * p1 + b * q1 := by
    intro p1 q1 a b hp1 hq1 ha hb hab
    rcases lt_or_eq_of_le ha with ha' | rfl
    · linarith [mul_pos ha' hp1, mul_nonneg hb hq1.le]
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hq1
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    have hα := hpos hp.1 hq.1 ha hb hab
    refine ⟨hα, ?_⟩
    have hcombo : (a * p.1 + b * q.1)⁻¹ • (a • p.2 + b • q.2) =
        ((a * p.1) / (a * p.1 + b * q.1)) • (p.1⁻¹ • p.2) +
          ((b * q.1) / (a * p.1 + b * q.1)) • (q.1⁻¹ • q.2) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1
      · field_simp [hp.1.ne', hα.ne']
      · field_simp [hq.1.ne', hα.ne']
    rw [show (a • p + b • q).1 = a * p.1 + b * q.1 from rfl,
      show (a • p + b • q).2 = a • p.2 + b • q.2 from rfl, hcombo]
    exact hf.1 hp.2 hq.2 (div_nonneg (mul_nonneg ha hp.1.le) hα.le)
      (div_nonneg (mul_nonneg hb hq.1.le) hα.le) (by field_simp [hα.ne'])
  · intro p hp q hq a b ha hb hab
    have hα := hpos hp.1 hq.1 ha hb hab
    have hcombo : (a * p.1 + b * q.1)⁻¹ • (a • p.2 + b • q.2) =
        ((a * p.1) / (a * p.1 + b * q.1)) • (p.1⁻¹ • p.2) +
          ((b * q.1) / (a * p.1 + b * q.1)) • (q.1⁻¹ • q.2) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1
      · field_simp [hp.1.ne', hα.ne']
      · field_simp [hq.1.ne', hα.ne']
    change (a * p.1 + b * q.1) * f ((a * p.1 + b * q.1)⁻¹ • (a • p.2 + b • q.2)) ≤
      a * (p.1 * f (p.1⁻¹ • p.2)) + b * (q.1 * f (q.1⁻¹ • q.2))
    rw [hcombo]
    have hj := hf.2 hp.2 hq.2 (div_nonneg (mul_nonneg ha hp.1.le) hα.le)
      (div_nonneg (mul_nonneg hb hq.1.le) hα.le) (by field_simp [hα.ne'])
    simp only [smul_eq_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hα.le
    calc (a * p.1 + b * q.1) * f (((a * p.1) / (a * p.1 + b * q.1)) • (p.1⁻¹ • p.2) +
          ((b * q.1) / (a * p.1 + b * q.1)) • (q.1⁻¹ • q.2))
      _ ≤ (a * p.1 + b * q.1) *
          (a * p.1 / (a * p.1 + b * q.1) * f (p.1⁻¹ • p.2) +
            b * q.1 / (a * p.1 + b * q.1) * f (q.1⁻¹ • q.2)) := hmul
      _ = a * (p.1 * f (p.1⁻¹ • p.2)) + b * (q.1 * f (q.1⁻¹ • q.2)) := by
          field_simp [hα.ne']

/-- If a specific energy $h$ is convex as a function of specific volume $\tau = \rho^{-1} > 0$,
then the volume-specific energy $\rho \mapsto \rho h(\rho)$ is convex on $(0, \infty)$. -/
theorem convexOn_mul_of_convexOn_inv {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Ioi (0 : ℝ)) (fun τ ↦ h τ⁻¹)) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun ρ ↦ ρ * h ρ) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro r1 hr1 r2 hr2 a b ha hb hab
  have hr : 0 < a * r1 + b * r2 := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · linarith [mul_pos ha' hr1, mul_nonneg hb hr2.le]
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hr2
  have hinv_eq : (a * r1 + b * r2)⁻¹ =
      (a * r1 / (a * r1 + b * r2)) * r1⁻¹ + (b * r2 / (a * r1 + b * r2)) * r2⁻¹ := by
    field_simp [hr1.ne', hr2.ne', hr.ne']; linarith
  have hj := hh.2 (inv_pos.2 hr1) (inv_pos.2 hr2)
    (div_nonneg (mul_nonneg ha hr1.le) hr.le)
    (div_nonneg (mul_nonneg hb hr2.le) hr.le) (by field_simp [hr.ne'])
  simp only [smul_eq_mul, inv_inv] at hj
  rw [← hinv_eq, inv_inv] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hr.le
  simp only [smul_eq_mul]
  calc (a * r1 + b * r2) * h (a * r1 + b * r2)
    _ ≤ (a * r1 + b * r2) *
        (a * r1 / (a * r1 + b * r2) * h r1 + b * r2 / (a * r1 + b * r2) * h r2) := hmul
    _ = a * (r1 * h r1) + b * (r2 * h r2) := by field_simp [hr.ne']

/-- Joint convexity of the phasic kinetic energy $(\rho, \mathbf{m}) \mapsto
\|\mathbf{m}\|^2 / (2\rho)$ on $(0, \infty) \times \mathbb{R}^d$. -/
theorem convexOn_kinetic_quotient (d : ℕ) :
    ConvexOn ℝ {z : ℝ × EuclideanSpace ℝ (Fin d) | 0 < z.1}
      (fun z ↦ ‖z.2‖ ^ 2 / (2 * z.1)) := by
  refine ⟨?_, ?_⟩
  · intro z1 hz1 z2 hz2 a b ha hb hab
    rcases lt_or_eq_of_le ha with ha' | rfl
    · change 0 < a * z1.1 + b * z2.1
      linarith [mul_pos ha' hz1, mul_nonneg hb hz2.le]
    · have hb' : b = 1 := by linarith
      change 0 < 0 * z1.1 + b * z2.1
      simpa [hb'] using hz2
  · intro z1 hz1 z2 hz2 a b ha hb hab
    have hρ1 : 0 < z1.1 := hz1
    have hρ2 : 0 < z2.1 := hz2
    have hρ : 0 < a * z1.1 + b * z2.1 := by
      rcases lt_or_eq_of_le ha with ha' | rfl
      · linarith [mul_pos ha' hρ1, mul_nonneg hb hρ2.le]
      · have hb' : b = 1 := by linarith
        simpa [hb'] using hρ2
    change ‖a • z1.2 + b • z2.2‖ ^ 2 / (2 * (a * z1.1 + b * z2.1)) ≤
      a * (‖z1.2‖ ^ 2 / (2 * z1.1)) + b * (‖z2.2‖ ^ 2 / (2 * z2.1))
    rw [← sub_nonneg]
    have hnorm_sum : ‖a • z1.2 + b • z2.2‖ ^ 2 =
        a ^ 2 * ‖z1.2‖ ^ 2 + 2 * a * b * inner ℝ z1.2 z2.2 + b ^ 2 * ‖z2.2‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hnorm_diff : ‖z2.1 • z1.2 - z1.1 • z2.2‖ ^ 2 =
        z2.1 ^ 2 * ‖z1.2‖ ^ 2 - 2 * z1.1 * z2.1 * inner ℝ z1.2 z2.2 + z1.1 ^ 2 * ‖z2.2‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hρ2, abs_of_pos hρ1, mul_pow, mul_pow, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hid : a * (‖z1.2‖ ^ 2 / (2 * z1.1)) + b * (‖z2.2‖ ^ 2 / (2 * z2.1)) -
        ‖a • z1.2 + b • z2.2‖ ^ 2 / (2 * (a * z1.1 + b * z2.1)) =
        a * b * ‖z2.1 • z1.2 - z1.1 • z2.2‖ ^ 2 /
          (2 * z1.1 * z2.1 * (a * z1.1 + b * z2.1)) := by
      rw [hnorm_sum, hnorm_diff]
      field_simp [hρ1.ne', hρ2.ne', hρ.ne']; ring
    rw [hid]
    positivity

/-- Joint convexity of the single-phase mathematical entropy $U_k(\rho, \mathbf{m})$ on
$(0, \infty) \times \mathbb{R}^d$ whenever $h$ is convex in specific volume $\tau = \rho^{-1}$. -/
theorem convexOn_phasicMathEntropy {d : ℕ} {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Ioi (0 : ℝ)) (fun τ ↦ h τ⁻¹)) :
    ConvexOn ℝ {z : ℝ × EuclideanSpace ℝ (Fin d) | 0 < z.1} (phasicMathEntropy h) := by
  have h1 : ConvexOn ℝ {z : ℝ × EuclideanSpace ℝ (Fin d) | 0 < z.1} (fun z ↦ z.1 * h z.1) := by
    have hmul := convexOn_mul_of_convexOn_inv hh
    refine ⟨(convexOn_kinetic_quotient d).1, ?_⟩
    intro z1 hz1 z2 hz2 a b ha hb hab
    exact hmul.2 hz1 hz2 ha hb hab
  have hfun : phasicMathEntropy (d := d) h =
      (fun z ↦ z.1 * h z.1) + (fun z ↦ ‖z.2‖ ^ 2 / (2 * z.1)) :=
    funext (phasicMathEntropy_def h)
  rw [hfun]
  exact h1.add (convexOn_kinetic_quotient d)

/-- Convexity of the coupled mixture mathematical entropy on `physicalConservativeDomain hK`
under convexity of every specific energy $h_k$ with respect to specific volume
$\tau_k = \rho_k^{-1}$. -/
theorem convexOn_mathEntropy_of_convexOn_inv {K d : ℕ} (hK : 2 ≤ K) {h : Fin K → ℝ → ℝ}
    (hh : ∀ k, ConvexOn ℝ (Ioi (0 : ℝ)) (fun τ ↦ h k τ⁻¹)) :
    ConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (fun u ↦ ∑ k : Fin K, consVecMass u k *
        (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) := by
  have hterm : ∀ k : Fin K, ConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (fun u ↦ consVecMass u k * (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) := by
    intro k
    have hpers := convexOn_perspective (convexOn_phasicMathEntropy (d := d) (hh k))
    have hterm_eq : ∀ u ∈ physicalConservativeDomain (d := d) hK,
        consVecMass u k * (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) =
          consVecAlpha hK u k *
            phasicMathEntropy (h k) ((consVecAlpha hK u k)⁻¹ • u.2 k) := by
      intro u hu
      have hα := (consVecAlpha_pos_of_mem hu k).ne'
      have hm := (consVecMass_pos_of_mem hu k).ne'
      rw [phasicMathEntropy_def]
      have h1 : ((consVecAlpha hK u k)⁻¹ • u.2 k).1 = consVecRho hK u k := by
        rw [Prod.smul_fst, smul_eq_mul, consVecRho_def, consVecMass_def, div_eq_inv_mul]
      have h2 : ‖((consVecAlpha hK u k)⁻¹ • u.2 k).2‖ ^ 2 =
          ‖consVecMomentum u k‖ ^ 2 / consVecAlpha hK u k ^ 2 := by
        rw [Prod.smul_snd, consVecMomentum_def, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (consVecAlpha_pos_of_mem hu k)), mul_pow, inv_pow]
        ring
      have h3 : ‖consVecVel u k‖ ^ 2 = ‖consVecMomentum u k‖ ^ 2 / consVecMass u k ^ 2 := by
        rw [consVecVel_def, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (consVecMass_pos_of_mem hu k)), mul_pow, inv_pow]
        ring
      rw [h1, h2, h3, ← consVecAlpha_mul_rho hu k]
      field_simp [hα, (consVecRho_pos_of_mem hu k).ne', hm]
    refine ⟨convex_physicalConservativeDomain hK, ?_⟩
    intro u hu v hv a b ha hb hab
    have huv : a • u + b • v ∈ physicalConservativeDomain hK :=
      convex_physicalConservativeDomain hK hu hv ha hb hab
    dsimp only
    rw [hterm_eq (a • u + b • v) huv, hterm_eq u hu, hterm_eq v hv]
    have hpu : (consVecAlpha hK u k, u.2 k) ∈
        {p : ℝ × (ℝ × EuclideanSpace ℝ (Fin d)) | 0 < p.1 ∧ 0 < (p.1⁻¹ • p.2).1} := by
      refine ⟨consVecAlpha_pos_of_mem hu k, ?_⟩
      change 0 < (consVecAlpha hK u k)⁻¹ * consVecMass u k
      exact mul_pos (inv_pos.2 (consVecAlpha_pos_of_mem hu k)) (consVecMass_pos_of_mem hu k)
    have hpv : (consVecAlpha hK v k, v.2 k) ∈
        {p : ℝ × (ℝ × EuclideanSpace ℝ (Fin d)) | 0 < p.1 ∧ 0 < (p.1⁻¹ • p.2).1} := by
      refine ⟨consVecAlpha_pos_of_mem hv k, ?_⟩
      change 0 < (consVecAlpha hK v k)⁻¹ * consVecMass v k
      exact mul_pos (inv_pos.2 (consVecAlpha_pos_of_mem hv k)) (consVecMass_pos_of_mem hv k)
    have hcombo_p : (consVecAlpha hK (a • u + b • v) k, (a • u + b • v).2 k) =
        a • (consVecAlpha hK u k, u.2 k) + b • (consVecAlpha hK v k, v.2 k) :=
      Prod.ext (consVecAlpha_combo hK u v hab k) rfl
    have hstep := hpers.2 hpu hpv ha hb hab
    rw [← hcombo_p] at hstep
    exact hstep
  refine ⟨convex_physicalConservativeDomain hK, ?_⟩
  intro u hu v hv a b ha hb hab
  calc ∑ k : Fin K, consVecMass (a • u + b • v) k *
        (h k (consVecRho hK (a • u + b • v) k) + ‖consVecVel (a • u + b • v) k‖ ^ 2 / 2)
    _ ≤ ∑ k : Fin K,
        (a • (consVecMass u k * (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) +
          b • (consVecMass v k * (h k (consVecRho hK v k) + ‖consVecVel v k‖ ^ 2 / 2))) :=
        Finset.sum_le_sum fun k _ ↦ (hterm k).2 hu hv ha hb hab
    _ = a • (∑ k : Fin K, consVecMass u k *
          (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) +
        b • (∑ k : Fin K, consVecMass v k *
          (h k (consVecRho hK v k) + ‖consVecVel v k‖ ^ 2 / 2)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.smul_sum]

private theorem convexOn_comp_inv_of_hasDeriv {h p p' : ℝ → ℝ}
    (hh : ∀ ρ > 0, HasDerivAt h (p ρ / ρ ^ 2) ρ)
    (hp : ∀ ρ > 0, HasDerivAt p (p' ρ) ρ)
    (hp'_nonneg : ∀ ρ > 0, 0 ≤ p' ρ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun τ ↦ h τ⁻¹) := by
  have hd1 : ∀ τ ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun t ↦ h t⁻¹) (-p τ⁻¹) (interior (Ioi (0 : ℝ))) τ := by
    intro τ hτ
    rw [interior_Ioi] at hτ
    refine (((hh τ⁻¹ (inv_pos.2 hτ)).comp τ (hasDerivAt_inv hτ.ne')).congr_deriv ?_)
      |>.hasDerivWithinAt
    field_simp [hτ.ne']
  have hd2 : ∀ τ ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun t ↦ -p t⁻¹) (p' τ⁻¹ / τ ^ 2) (interior (Ioi (0 : ℝ))) τ := by
    intro τ hτ
    rw [interior_Ioi] at hτ
    refine (((hp τ⁻¹ (inv_pos.2 hτ)).neg.comp τ (hasDerivAt_inv hτ.ne')).congr_deriv ?_)
      |>.hasDerivWithinAt
    field_simp [hτ.ne']
  have hcont : ContinuousOn (fun τ ↦ h τ⁻¹) (Ioi (0 : ℝ)) := fun τ hτ ↦
    ((hh τ⁻¹ (inv_pos.2 hτ)).comp τ (hasDerivAt_inv hτ.ne')).continuousAt.continuousWithinAt
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) hcont hd1 hd2 fun τ hτ ↦ by
    rw [interior_Ioi] at hτ
    exact div_nonneg (hp'_nonneg τ⁻¹ (inv_pos.2 hτ)) (sq_nonneg τ)

/-- Convexity of the general barotropic mathematical entropy on `physicalConservativeDomain hK`. -/
theorem convexOn_barotropicMathEntropy {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos) :
    ConvexOn ℝ (physicalConservativeDomain (d := d) hK) (barotropicMathEntropy hK eos) := by
  have hfun : barotropicMathEntropy (d := d) hK eos =
      fun u ↦ ∑ k : Fin K, consVecMass u k *
        ((eos k).internalEnergy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) :=
    funext (barotropicMathEntropy_def hK eos)
  rw [hfun]
  exact convexOn_mathEntropy_of_convexOn_inv hK fun k ↦
    convexOn_comp_inv_of_hasDeriv (fun ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ)
      (fun ρ hρ ↦ (eos k).hasDerivAt_pressure ρ hρ)
      (fun ρ hρ ↦ ((eos k).pressureDeriv_pos ρ hρ).le)

/-- Convexity of the isothermal stiffened-gas mathematical entropy on
`physicalConservativeDomain hK`. -/
theorem convexOn_isothermalMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) :
    ConvexOn ℝ (physicalConservativeDomain (d := d) hK) (isothermalMathEntropy hK sg) := by
  have hfun : isothermalMathEntropy (d := d) hK sg =
      fun u ↦ ∑ k : Fin K, consVecMass u k *
        (isothermalSpecificFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) :=
    funext (isothermalMathEntropy_def hK sg)
  rw [hfun]
  refine convexOn_mathEntropy_of_convexOn_inv hK fun k ↦
    convexOn_comp_inv_of_hasDeriv
      (fun _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) ?_
      (fun _ _ ↦ sq_nonneg (isothermalSoundSpeed (sg k)))
  intro ρ _
  have hp_eq : isothermalPressure (sg k) =
      fun r ↦ isothermalSoundSpeed (sg k) ^ 2 * r - (sg k).pi :=
    funext (isothermalPressure_def (sg k))
  rw [hp_eq]
  simpa only [id_eq, mul_one] using
    ((hasDerivAt_id ρ).const_mul (isothermalSoundSpeed (sg k) ^ 2)).sub_const (sg k).pi

/-- Convexity of the isentropic stiffened-gas mathematical entropy on
`physicalConservativeDomain hK`. -/
theorem convexOn_isentropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k) :
    ConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (isentropicMathEntropy hK sg p0 T0) := by
  have hfun : isentropicMathEntropy (d := d) hK sg p0 T0 =
      barotropicMathEntropy hK
        (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) := by
    ext x; rw [isentropicMathEntropy_def, barotropicMathEntropy_def]; rfl
  rw [hfun]
  exact convexOn_barotropicMathEntropy hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k))

private theorem not_strictConvexOn_mathEntropy_gen {K d : ℕ} (hK : 2 ≤ K)
    (h : Fin K → ℝ → ℝ) :
    ¬ StrictConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (fun u ↦ ∑ k : Fin K, consVecMass u k *
        (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) := by
  intro hsc
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  let α1 : Fin (K - 1) → ℝ := fun _ ↦ (2 * (K : ℝ))⁻¹
  let α2 : Fin (K - 1) → ℝ := fun _ ↦ (3 * (K : ℝ))⁻¹
  let u1 : ConservativeVec K d := (α1, fun k ↦ (extendAlpha hK α1 k, 0))
  let u2 : ConservativeVec K d := (α2, fun k ↦ (extendAlpha hK α2 k, 0))
  have hsat1 : IsSaturated (extendAlpha hK α1) := by
    rw [isSaturated_extendAlpha_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [α1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK1 : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (show K - 1 < K by omega)
    have : ((K - 1 : ℕ) : ℝ) * (2 * (K : ℝ))⁻¹ < (K : ℝ) * (2 * (K : ℝ))⁻¹ :=
      mul_lt_mul_of_pos_right hK1 (by positivity)
    have hhalf : (K : ℝ) * (2 * (K : ℝ))⁻¹ = 1 / 2 := by field_simp [hKpos.ne']
    linarith
  have hsat2 : IsSaturated (extendAlpha hK α2) := by
    rw [isSaturated_extendAlpha_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [α2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK1 : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (show K - 1 < K by omega)
    have : ((K - 1 : ℕ) : ℝ) * (3 * (K : ℝ))⁻¹ < (K : ℝ) * (3 * (K : ℝ))⁻¹ :=
      mul_lt_mul_of_pos_right hK1 (by positivity)
    have hthird : (K : ℝ) * (3 * (K : ℝ))⁻¹ = 1 / 3 := by field_simp [hKpos.ne']
    linarith
  have hu1 : u1 ∈ physicalConservativeDomain hK := by
    rw [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha]
    exact ⟨hsat1, fun k ↦ (hsat1.2 k).1⟩
  have hu2 : u2 ∈ physicalConservativeDomain hK := by
    rw [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha]
    exact ⟨hsat2, fun k ↦ (hsat2.2 k).1⟩
  have hne : u1 ≠ u2 := by
    intro heq
    have h0 := congr_arg (fun v : ConservativeVec K d ↦ v.1 ⟨0, by omega⟩) heq
    change (2 * (K : ℝ))⁻¹ = (3 * (K : ℝ))⁻¹ at h0
    have h23 := inv_injective h0
    linarith
  have hlt := hsc.2 hu1 hu2 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let u : ConservativeVec K d := (1 / 2 : ℝ) • u1 + (1 / 2 : ℝ) • u2
  have hu_mem : u ∈ physicalConservativeDomain hK :=
    convex_physicalConservativeDomain hK hu1 hu2 (by norm_num) (by norm_num) (by norm_num)
  have hρ_u1 : ∀ k, consVecRho hK u1 k = 1 := fun k ↦ by
    rw [consVecRho_def, consVecAlpha_def, consVecMass_def]
    exact div_self (hsat1.2 k).1.ne'
  have hρ_u2 : ∀ k, consVecRho hK u2 k = 1 := fun k ↦ by
    rw [consVecRho_def, consVecAlpha_def, consVecMass_def]
    exact div_self (hsat2.2 k).1.ne'
  have hρ_u : ∀ k, consVecRho hK u k = 1 := fun k ↦ by
    have hα_pos : 0 < consVecAlpha hK u k := consVecAlpha_pos_of_mem hu_mem k
    rw [consVecRho_def]
    have hmass : consVecMass u k = consVecAlpha hK u k := by
      rw [consVecAlpha_combo hK u1 u2 (by norm_num) k]
      simp [u, u1, u2, consVecMass_def, consVecAlpha_def]
    rw [hmass]
    exact div_self hα_pos.ne'
  have hv_u1 : ∀ k, consVecVel u1 k = 0 := fun k ↦ by simp [consVecVel_def, u1, consVecMomentum_def]
  have hv_u2 : ∀ k, consVecVel u2 k = 0 := fun k ↦ by simp [consVecVel_def, u2, consVecMomentum_def]
  have hv_u : ∀ k, consVecVel u k = 0 := fun k ↦ by
    simp [consVecVel_def, u, u1, u2, consVecMomentum_def]
  have heq_val : (∑ k : Fin K, consVecMass u k *
        (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)) =
      (1 / 2 : ℝ) • (∑ k : Fin K, consVecMass u1 k *
          (h k (consVecRho hK u1 k) + ‖consVecVel u1 k‖ ^ 2 / 2)) +
        (1 / 2 : ℝ) • (∑ k : Fin K, consVecMass u2 k *
          (h k (consVecRho hK u2 k) + ‖consVecVel u2 k‖ ^ 2 / 2)) := by
    simp_rw [hρ_u, hρ_u1, hρ_u2, hv_u, hv_u1, hv_u2, norm_zero, zero_pow two_ne_zero, zero_div,
      add_zero, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, u1, u2, consVecMass_def, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  exact lt_irrefl _ (heq_val ▸ hlt)

/-- The general barotropic mathematical entropy is not strictly convex on
`physicalConservativeDomain hK` for any $K \ge 2$. -/
theorem not_strictConvexOn_barotropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) :
    ¬ StrictConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (barotropicMathEntropy hK eos) := by
  have hfun : barotropicMathEntropy (d := d) hK eos =
      fun u ↦ ∑ k : Fin K, consVecMass u k *
        ((eos k).internalEnergy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) :=
    funext (barotropicMathEntropy_def hK eos)
  rw [hfun]
  exact not_strictConvexOn_mathEntropy_gen hK (fun k ↦ (eos k).internalEnergy)

/-- The isothermal stiffened-gas mathematical entropy is not strictly convex on
`physicalConservativeDomain hK` for any $K \ge 2$. -/
theorem not_strictConvexOn_isothermalMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) :
    ¬ StrictConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (isothermalMathEntropy hK sg) := by
  have hfun : isothermalMathEntropy (d := d) hK sg =
      fun u ↦ ∑ k : Fin K, consVecMass u k *
        (isothermalSpecificFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) :=
    funext (isothermalMathEntropy_def hK sg)
  rw [hfun]
  exact not_strictConvexOn_mathEntropy_gen hK (fun k ↦ isothermalSpecificFreeEnergy (sg k))

/-- The isentropic stiffened-gas mathematical entropy is not strictly convex on
`physicalConservativeDomain hK` for any $K \ge 2$. -/
theorem not_strictConvexOn_isentropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ) :
    ¬ StrictConvexOn ℝ (physicalConservativeDomain (d := d) hK)
      (isentropicMathEntropy hK sg p0 T0) := by
  have hfun : isentropicMathEntropy (d := d) hK sg p0 T0 =
      fun u ↦ ∑ k : Fin K, consVecMass u k *
        (isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
          ‖consVecVel u k‖ ^ 2 / 2) :=
    funext (isentropicMathEntropy_def hK sg p0 T0)
  rw [hfun]
  exact not_strictConvexOn_mathEntropy_gen hK
    (fun k ↦ isentropicInternalEnergy (sg k) (p0 k) (T0 k))

end EntropyConvexity

/-! ### Concrete benchmark witness -/

section BenchmarkWitness

/-- Verification of phasic Hessian positive definiteness, coupled Hessian positive
semidefiniteness and degeneracy, and non-strict entropy convexity on the four-component
isothermal Riemann benchmark left state. -/
theorem table3LeftPrim_entropy_witness :
    let u := (primToCons table3LeftPrim).toVec
    let hK : 2 ≤ 4 := by decide
    u ∈ physicalConservativeDomain hK ∧
      (∀ k : Fin 4, (phasicEntropyHessian 1 (consVecRho hK u k)
        (isothermalSoundSpeed (table3Params k)) (consVecVel u k)).PosDef) ∧
      (∀ x : ConservativeVec 4 1,
        0 ≤ coupledEntropyHessianBilin hK (fun k ↦ isothermalSoundSpeed (table3Params k)) u x x) ∧
      (∃ x : ConservativeVec 4 1, x ≠ 0 ∧
        coupledEntropyHessianBilin hK (fun k ↦ isothermalSoundSpeed (table3Params k)) u x x = 0) ∧
      ConvexOn ℝ (physicalConservativeDomain (d := 1) hK)
        (isothermalMathEntropy hK table3Params) ∧
      ¬ StrictConvexOn ℝ (physicalConservativeDomain (d := 1) hK)
        (isothermalMathEntropy hK table3Params) := by
  intro u hK
  have hα_eq : consVecAlpha hK u = table3LeftPrim.alpha := by
    ext k
    rw [consVecAlpha_def, table3LeftPrim_alpha]
    have hu1 : u.1 = ![0.2, 0.3, 0.1] := by
      funext l
      simp [u, ConservativeState.toVec_def, primToCons_alphaRed, table3LeftPrim_alpha]
    rw [hu1]
  have hu_mem : u ∈ physicalConservativeDomain hK := by
    rw [mem_physicalConservativeDomain_iff, hα_eq]
    refine ⟨isSaturated_table3LeftPrim, fun k ↦ ?_⟩
    have hm : consVecMass u k = table3LeftPrim.alpha k * table3LeftPrim.rho k := by
      simp [u, consVecMass_def, ConservativeState.toVec_def, primToCons_mass]
    rw [hm]
    exact mul_pos (isSaturated_table3LeftPrim.2 k).1 (table3LeftPrim_rho_pos k)
  exact ⟨hu_mem,
    fun k ↦ phasicEntropyHessian_posDef 1 (consVecRho_pos_of_mem hu_mem k)
      (isothermalSoundSpeed_pos (table3Params k)) (consVecVel u k),
    fun x ↦ coupledEntropyHessian_posSemidef hK _ hu_mem x,
    exists_nonzero_coupledEntropyHessian_quadForm_eq_zero hK _ u,
    convexOn_isothermalMathEntropy hK table3Params,
    not_strictConvexOn_isothermalMathEntropy hK table3Params⟩

end BenchmarkWitness

end Papers.arxiv_2407_06919
