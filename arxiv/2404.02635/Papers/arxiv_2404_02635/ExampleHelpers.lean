module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02635.LocalConvergenceRate

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Shared Euclidean and Identity-Problem Helpers for Concrete Examples

Low-dimensional Euclidean vector constructors, gradient/Hessian computation lemmas, `2 × 2`
spectral/operator-norm bounds, and identity-operator composite problem (`A = I`, `b = 0`)
reductions used by the non-vacuity witnesses and source-discrepancy counterexamples for
vom Dahl–Kanzow (`arXiv:2404.02635`).

## Main declarations

- `mkR2`, `mkR1`, `extR2`, `extR1`, `inner_R2`, `inner_R1`, `norm_sq_R2`, `norm_mkR2_sq`,
  `norm_mkR2_zero`, `norm_mkR1`, `diag2_toEuclideanLin`, `diag1_toEuclideanLin`,
  `l2_opNorm_fin2_le`, `minEigenvalue_diag2`, `minEigenvalue_diag1`, `hasGradientAt_R2`,
  `hasGradientAt_R1`, `hasFDerivAt_gradR2`, `hasFDerivAt_gradR1`.
- `mkProblemId`, `assumptionGeneral_mkProblemId`, `assumptionGeneral_mkProblemId_zero`, and
  evaluation/reduction lemmas `mkProblemId_*`.
- `pred_safeguard_nonneg`.

## Source correspondence

Supports concrete witness and counterexample modules in `Papers/arxiv_2404_02635/` for
`RegProxNewton_PP.tex` (`arXiv:2404.02635`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02635

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section EuclideanHelpers

/-- Explicit 2D Euclidean vector constructor `(a, b) ∈ ℝ²`. -/
@[expose] noncomputable def mkR2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

/-- Explicit 1D Euclidean vector constructor `(a) ∈ ℝ¹`. -/
@[expose] noncomputable def mkR1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![a]

lemma mkR2_apply_0 (a b : ℝ) : mkR2 a b 0 = a := rfl

lemma mkR2_apply_1 (a b : ℝ) : mkR2 a b 1 = b := rfl

lemma mkR1_apply_0 (a : ℝ) : mkR1 a 0 = a := rfl

lemma extR2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma extR1 {x y : EuclideanSpace ℝ (Fin 1)} (h0 : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h0

lemma inner_R2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_R1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

lemma norm_sq_R2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R2]; ring

private lemma norm_sq_R1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R1]; ring

private lemma norm_R1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_R1, Real.sqrt_sq_eq_abs]

lemma norm_mkR2_sq (a b : ℝ) : ‖mkR2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_R2, mkR2_apply_0, mkR2_apply_1]

lemma norm_mkR2_zero {a : ℝ} (ha : 0 ≤ a) : ‖mkR2 a 0‖ = a := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq ha]

lemma norm_mkR1 (a : ℝ) : ‖mkR1 a‖ = |a| := by
  rw [norm_R1, mkR1_apply_0]

lemma abs_coord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma diag2_toEuclideanLin (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.diagonal ![a, b]).toEuclideanLin x = mkR2 (a * x 0) (b * x 1) := by
  apply extR2 <;>
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  · simp [mkR2_apply_0]
  · simp [mkR2_apply_1]

lemma diag1_toEuclideanLin (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (Matrix.diagonal ![a]).toEuclideanLin x = mkR1 (a * x 0) := by
  apply extR1
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [mkR1_apply_0]

lemma l2_opNorm_fin2_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let r0 := |M 0 0| + |M 0 1|
  let r1 := |M 1 0| + |M 1 1|
  have hx0 := abs_coord_le_norm x 0
  have hx1 := abs_coord_le_norm x 1
  let y := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x
  have hy0 : |y 0| ≤ r0 * ‖x‖ := by
    change |(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x) 0| ≤ r0 * ‖x‖
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    calc |M 0 0 * x 0 + M 0 1 * x 1| ≤ |M 0 0| * |x 0| + |M 0 1| * |x 1| := by
          simpa only [abs_mul] using abs_add_le (M 0 0 * x 0) (M 0 1 * x 1)
      _ ≤ |M 0 0| * ‖x‖ + |M 0 1| * ‖x‖ := by gcongr
      _ = r0 * ‖x‖ := by dsimp [r0]; ring
  have hy1 : |y 1| ≤ r1 * ‖x‖ := by
    change |(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x) 1| ≤ r1 * ‖x‖
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    calc |M 1 0 * x 0 + M 1 1 * x 1| ≤ |M 1 0| * |x 0| + |M 1 1| * |x 1| := by
          simpa only [abs_mul] using abs_add_le (M 1 0 * x 0) (M 1 1 * x 1)
      _ ≤ |M 1 0| * ‖x‖ + |M 1 1| * ‖x‖ := by gcongr
      _ = r1 * ‖x‖ := by dsimp [r1]; ring
  have hr0_nn : 0 ≤ r0 := by positivity
  have hr1_nn : 0 ≤ r1 := by positivity
  have hy0_sq : (y 0) ^ 2 ≤ (r0 * ‖x‖) ^ 2 := by
    rw [← sq_abs (y 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (y 0), mul_nonneg hr0_nn (norm_nonneg x)]) hy0
  have hy1_sq : (y 1) ^ 2 ≤ (r1 * ‖x‖) ^ 2 := by
    rw [← sq_abs (y 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (y 1), mul_nonneg hr1_nn (norm_nonneg x)]) hy1
  have hsq : ‖y‖ ^ 2 ≤ ((r0 + r1) * ‖x‖) ^ 2 := by
    rw [norm_sq_R2]
    have : 0 ≤ 2 * (r0 * ‖x‖) * (r1 * ‖x‖) := by positivity
    nlinarith
  have hy_le : ‖y‖ ≤ (r0 + r1) * ‖x‖ := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  dsimp only [y, r0, r1] at hy_le
  linarith

/-- Minimum eigenvalue of a `2 × 2` real diagonal matrix. -/
lemma minEigenvalue_diag2 (a b : ℝ) :
    Matrix.minEigenvalue (Matrix.diagonal ![a, b]) = min a b := by
  rw [Matrix.minEigenvalue_diagonal]
  refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.inf'_le _ (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Minimum eigenvalue of a `1 × 1` real diagonal matrix. -/
lemma minEigenvalue_diag1 (a : ℝ) :
    Matrix.minEigenvalue (Matrix.diagonal ![a]) = a := by
  rw [Matrix.minEigenvalue_diagonal]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i; exact le_rfl

lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt

/-- Evaluates `gradient f y` on `ℝ²` from a Fréchet derivative coordinate formula. -/
lemma hasGradientAt_R2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hdf : HasFDerivAt f df y)
    {g0 g1 : ℝ} (happly : ∀ v : EuclideanSpace ℝ (Fin 2), df v = g0 * v 0 + g1 * v 1) :
    gradient f y = mkR2 g0 g1 := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hdf.congr_fderiv ?_)).gradient
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_R2, happly v, mkR2_apply_0, mkR2_apply_1]

/-- Evaluates `gradient f y` on `ℝ¹` from a Fréchet derivative coordinate formula. -/
lemma hasGradientAt_R1 {f : EuclideanSpace ℝ (Fin 1) → ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    {df : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} (hdf : HasFDerivAt f df y)
    {g0 : ℝ} (happly : ∀ v : EuclideanSpace ℝ (Fin 1), df v = g0 * v 0) :
    gradient f y = mkR1 g0 := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hdf.congr_fderiv ?_)).gradient
  ext v; simp only [InnerProductSpace.toDual_apply_apply, inner_R1, happly v, mkR1_apply_0]

/-- Fréchet derivative of a `ℝ² → ℝ²` map in matrix form from component derivatives. -/
lemma hasFDerivAt_gradR2 {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g0 g1 : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ∀ z, g z = mkR2 (g0 z) (g1 z))
    {y : EuclideanSpace ℝ (Fin 2)} {dg0 dg1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h0 : HasFDerivAt g0 dg0 y) (h1 : HasFDerivAt g1 dg1 y) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM0 : ∀ v : EuclideanSpace ℝ (Fin 2), dg0 v = M 0 0 * v 0 + M 0 1 * v 1)
    (hM1 : ∀ v : EuclideanSpace ℝ (Fin 2), dg1 v = M 1 0 * v 0 + M 1 1 * v 1) :
    HasFDerivAt g (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M) y := by
  have heq : g = fun z ↦ g0 z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g1 z • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i; rw [hg z]; fin_cases i <;> simp [mkR2]
  rw [heq]
  refine ((h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_fderiv ?_
  ext v i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [hM0 v]
  · simp [hM1 v]

/-- Fréchet derivative of a `ℝ¹ → ℝ¹` map in `1 × 1` diagonal matrix form. -/
lemma hasFDerivAt_gradR1 {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {g0 : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : ∀ z, g z = mkR1 (g0 z))
    {y : EuclideanSpace ℝ (Fin 1)} {dg0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ}
    (h0 : HasFDerivAt g0 dg0 y) (a : ℝ)
    (hM0 : ∀ v : EuclideanSpace ℝ (Fin 1), dg0 v = a * v 0) :
    HasFDerivAt g (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (Matrix.diagonal ![a])) y := by
  have heq : g = fun z ↦ g0 z • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; rw [hg z]; fin_cases i; simp [mkR1]
  rw [heq]
  refine (h0.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
  ext v i; fin_cases i
  simp [ContinuousLinearMap.smulRight_apply, Matrix.mulVec_diagonal, hM0 v]

end EuclideanHelpers

section IdentityProblemHelpers

/-- Identity-matrix composite problem `min_{x ∈ ℝᵐ} ψ₀(x) + φ₀(x)` with `A = I`, `b = 0`. -/
@[expose] noncomputable def mkProblemId {m : ℕ}
    (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) : CompositeProblem m m where
  A := 1
  b := 0
  ψ := fun y ↦ (ψ₀ y : EReal)
  φ := fun x ↦ (φ₀ x : EReal)

lemma mkProblemId_A {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (mkProblemId ψ₀ φ₀).A = 1 := rfl

lemma mkProblemId_b {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (mkProblemId ψ₀ φ₀).b = 0 := rfl

lemma mkProblemId_psi {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).ψ y = (ψ₀ y : EReal) := rfl

lemma mkProblemId_phi {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).φ x = (φ₀ x : EReal) := rfl

lemma mkProblemId_affineMap {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).affineMap x = x := by
  rw [CompositeProblem.affineMap_def, mkProblemId_A, mkProblemId_b]
  simp

lemma mkProblemId_psiReal {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).psiReal y = ψ₀ y := by
  rw [CompositeProblem.psiReal_def, mkProblemId_psi, EReal.toReal_coe]

lemma mkProblemId_fReal {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).fReal x = ψ₀ x := by
  rw [CompositeProblem.fReal_def, mkProblemId_psiReal, mkProblemId_affineMap]

lemma mkProblemId_domPhi {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (mkProblemId ψ₀ φ₀).domPhi = Set.univ := by
  rw [CompositeProblem.domPhi_def]; ext x; simp [mkProblemId_phi]

lemma mkProblemId_obj {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ φ₀).obj x = ((ψ₀ x + φ₀ x : ℝ) : EReal) := by
  rw [CompositeProblem.obj_def, CompositeProblem.f_def, mkProblemId_affineMap,
    mkProblemId_psi, mkProblemId_phi, EReal.coe_add]

lemma mkProblemId_gradF {m : ℕ} {ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ φ₀) Set.univ) (x : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ φ₀).gradF x = (mkProblemId ψ₀ φ₀).gradPsi x := by
  rw [(mkProblemId ψ₀ φ₀).gradF_eq_transpose_mulVec_gradPsi hAss (Set.mem_univ x),
    mkProblemId_affineMap, mkProblemId_A]
  simp

lemma mkProblemId_hessFMat {m : ℕ} {ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ φ₀) Set.univ) (x : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ φ₀).hessFMat x = (mkProblemId ψ₀ φ₀).hessPsiMat x := by
  rw [(mkProblemId ψ₀ φ₀).hessFMat_eq_transpose_mul_hessPsiMat_mul hAss (Set.mem_univ x),
    mkProblemId_affineMap, mkProblemId_A]
  simp

lemma mkProblemId_hessPsiMat_of_hasFDerivAt {m : ℕ}
    (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) {y : EuclideanSpace ℝ (Fin m)}
    {M : Matrix (Fin m) (Fin m) ℝ}
    (h : HasFDerivAt (gradient ψ₀) (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) y) :
    (mkProblemId ψ₀ φ₀).hessPsiMat y = M := by
  have hpsi : (mkProblemId ψ₀ φ₀).psiReal = ψ₀ := funext (mkProblemId_psiReal ψ₀ φ₀)
  rw [CompositeProblem.hessPsiMat_def, hpsi, Optimization.gradHessian_eq_of_hasFDerivAt h,
    Matrix.toEuclideanCLM.symm_apply_apply]

lemma mkProblemId_gradPsi_eq {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ φ₀).gradPsi y = gradient ψ₀ y := by
  rw [CompositeProblem.gradPsi_def, funext (mkProblemId_psiReal ψ₀ φ₀)]

private lemma convex_epigraph_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {u : E → ℝ}
    (hu : ConvexOn ℝ Set.univ u) : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  calc u (a • x₁ + b • x₂) ≤ a • u x₁ + b • u x₂ := hu.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = a * u x₁ + b * u x₂ := by simp [smul_eq_mul]
    _ ≤ a * t₁ + b * t₂ := by gcongr

/-- Standing assumption verification for `mkProblemId ψ₀ φ₀` with smooth `ψ₀` and convex `φ₀`. -/
lemma assumptionGeneral_mkProblemId {m : ℕ} (ψ₀ φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hψ_cd : ContDiff ℝ 2 ψ₀) (hψ_cont : Continuous ψ₀)
    (hφ_conv : ConvexOn ℝ Set.univ φ₀) (hφ_cont : Continuous φ₀)
    (M : ℝ) (hbd : ∀ x, M ≤ ψ₀ x + φ₀ x) :
    AssumptionGeneral (mkProblemId ψ₀ φ₀) Set.univ where
  psi_proper := ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  psi_lsc := (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous
  phi_proper := ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  phi_lsc := (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  omega_closed := isClosed_univ
  domPhi_subset_omega := Set.subset_univ _
  exists_open_contDiff := ⟨Set.univ, isOpen_univ, fun _ _ ↦ Set.mem_univ _,
    fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, by
      rw [funext (mkProblemId_psiReal ψ₀ φ₀)]; exact hψ_cd.contDiffOn⟩
  phi_convex := by simpa [mkProblemId] using convex_epigraph_of_convexOn hφ_conv
  phi_continuousOn := by
    rw [mkProblemId_domPhi]; exact (continuous_coe_real_ereal.comp hφ_cont).continuousOn
  bddBelow_obj := ⟨M, fun x ↦ by rw [mkProblemId_obj, EReal.coe_le_coe_iff]; exact hbd x⟩

/-- Standing assumption verification for smooth unconstrained `mkProblemId ψ₀ (fun _ ↦ 0)`. -/
lemma assumptionGeneral_mkProblemId_zero {m : ℕ} (ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hψ_cd : ContDiff ℝ 2 ψ₀) (hψ_cont : Continuous ψ₀) (M : ℝ) (hbd : ∀ x, M ≤ ψ₀ x) :
    AssumptionGeneral (mkProblemId ψ₀ (fun _ ↦ 0)) Set.univ :=
  assumptionGeneral_mkProblemId ψ₀ (fun _ ↦ 0) hψ_cd hψ_cont (convexOn_const 0 convex_univ)
    continuous_const M fun x ↦ by simpa using hbd x

lemma mkProblemId_prox_zero {m : ℕ} {ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ (fun _ ↦ 0)) Set.univ)
    (z : EuclideanSpace ℝ (Fin m)) : (mkProblemId ψ₀ (fun _ ↦ 0)).prox z = z := by
  symm
  rw [(mkProblemId ψ₀ (fun _ ↦ 0)).eq_prox_iff_mem_subdifferential hAss]
  simp [mkProblemId_phi, TauCeti.mem_subdifferential_iff]

lemma mkProblemId_proxRes_zero {m : ℕ} {ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ (fun _ ↦ 0)) Set.univ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ (fun _ ↦ 0)).proxRes x = (mkProblemId ψ₀ (fun _ ↦ 0)).gradF x := by
  rw [CompositeProblem.proxRes_def, mkProblemId_prox_zero hAss]; abel

lemma mkProblemId_subproblemRes_zero {m : ℕ} {ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ (fun _ ↦ 0)) Set.univ)
    (a μ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ (fun _ ↦ 0)).subproblemRes a μ x y =
      (mkProblemId ψ₀ (fun _ ↦ 0)).gradF x +
        ((mkProblemId ψ₀ (fun _ ↦ 0)).regG a μ x).toEuclideanLin (y - x) := by
  rw [CompositeProblem.subproblemRes_def, mkProblemId_prox_zero hAss]; abel

lemma mkProblemId_inexactCriterion_zero_iff {m : ℕ} {ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss : AssumptionGeneral (mkProblemId ψ₀ (fun _ ↦ 0)) Set.univ)
    (α θ a τ μ : ℝ) (x xHat : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ (fun _ ↦ 0)).InexactCriterion α θ a τ μ x xHat ↔
      ‖(mkProblemId ψ₀ (fun _ ↦ 0)).gradF x +
          ((mkProblemId ψ₀ (fun _ ↦ 0)).regG a μ x).toEuclideanLin (xHat - x)‖ ≤
        θ * min ‖(mkProblemId ψ₀ (fun _ ↦ 0)).gradF x‖
          (‖(mkProblemId ψ₀ (fun _ ↦ 0)).gradF x‖ ^ (1 + τ)) ∧
      ⟪(mkProblemId ψ₀ (fun _ ↦ 0)).gradF x, xHat - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xHat - x,
          ((mkProblemId ψ₀ (fun _ ↦ 0)).regG a μ x).toEuclideanLin (xHat - x)⟫_ℝ +
        (α * μ / 2) * ‖xHat - x‖ ^ 2 ≤ 0 := by
  let P := mkProblemId ψ₀ (fun _ ↦ 0)
  rw [P.inexactCriterion_iff, mkProblemId_subproblemRes_zero hAss, mkProblemId_proxRes_zero hAss]
  refine and_congr_right fun _ ↦ ?_
  have hobj : P.obj x = (ψ₀ x : EReal) := by simpa using mkProblemId_obj ψ₀ (fun _ ↦ 0) x
  have hq : P.regSubproblemObj a μ x xHat = ((ψ₀ x + (⟪P.gradF x, xHat - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪xHat - x, (P.regG a μ x).toEuclideanLin (xHat - x)⟫_ℝ) : ℝ) : EReal) := by
    rw [P.regSubproblemObj_def, CompositeProblem.f_def, mkProblemId_affineMap,
      mkProblemId_psi, mkProblemId_phi, EReal.coe_zero, add_zero, ← EReal.coe_add]
  rw [hq, hobj, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

lemma mkProblemId_ared_zero {m : ℕ} (ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ (fun _ ↦ 0)).ared x y = ψ₀ x - ψ₀ y := by
  rw [CompositeProblem.ared_def, mkProblemId_obj, mkProblemId_obj]
  simp [← EReal.coe_sub]

lemma mkProblemId_pred_zero {m : ℕ} (ψ₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (mkProblemId ψ₀ (fun _ ↦ 0)).pred x y =
      -(⟪(mkProblemId ψ₀ (fun _ ↦ 0)).gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x,
          ((mkProblemId ψ₀ (fun _ ↦ 0)).hessFMat x).toEuclideanLin (y - x)⟫_ℝ) := by
  let P := mkProblemId ψ₀ (fun _ ↦ 0)
  rw [P.pred_def, mkProblemId_obj, P.quadSubproblemObj_def, P.f_def, mkProblemId_affineMap,
    mkProblemId_psi, mkProblemId_phi]
  change ((((ψ₀ x + 0 : ℝ) : EReal) - ((ψ₀ x : EReal) + _ + ((0 : ℝ) : EReal)))).toReal = _
  rw [add_zero, EReal.coe_zero, add_zero, ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
  ring

/-- Nonnegativity of the predicted-reduction safeguard threshold. -/
lemma pred_safeguard_nonneg {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (hpar : p.Admissible) (run : AlgorithmRun m n) (k : ℕ) :
    0 ≤ p.pMin * (1 - p.theta) * ‖run.d k‖ *
      min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) :=
  mul_nonneg (mul_nonneg (mul_nonneg hpar.pMin_pos.le (sub_nonneg.mpr hpar.theta_lt_one.le))
    (norm_nonneg _)) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

end IdentityProblemHelpers

end Papers.arxiv_2404_02635

end
