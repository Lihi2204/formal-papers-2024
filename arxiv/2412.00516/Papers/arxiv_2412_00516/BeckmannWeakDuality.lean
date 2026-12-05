module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00516.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Normalized Bounded-Hessian Attainment and Weak Second-Order Beckmann Duality

Primal attainment and weak second-order Kantorovich–Rubinstein / Beckmann duality under general
symmetric matrix norms for *Kantorovich-Rubinstein duality theory for the Hessian*
(`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Normalized bounded-Hessian potentials and primal attainment**: `MemNormalizedBoundedHessian`,
   uniform gradient Lipschitz regularity and quadratic/linear growth across $K_0(\varrho)$
   (`exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm`), mollification convergence, and
   Arzelà–Ascoli attainment of a primal maximizer (`exists_maximizer_hessianDualValueNorm`).
2. **Weak second-order Beckmann duality**: mollified global integration-by-parts weak duality
   (`eval_le_goffmanSerrinIntegral`, `hessianDualValueNorm_le_beckmannValueNorm`).

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 2.1 `\label{dualclassic}` (lines 744–844), Proposition 2.1 `\label{nogap-classic}`:
  `MemNormalizedBoundedHessian`, `exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm`,
  `exists_maximizer_hessianDualValueNorm`, `eval_le_goffmanSerrinIntegral`,
  `hessianDualValueNorm_le_beckmannValueNorm`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal Matrix
  Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Normalized Bounded-Hessian Potentials and Primal Attainment -/

section PrimalAttainment

/-- Normalized bounded-Hessian class
$K_0(\varrho) = \{ u \in C^{1,1}(\mathbb{R}^d) : \varrho(\nabla^2 u) \le 1\text{ a.e.},\;
u(0) = 0,\; \nabla u(0) = 0 \}$. -/
def MemNormalizedBoundedHessian {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HasBoundedHessianNorm ϱ u ∧ u 0 = 0 ∧ gradient u 0 = 0

/-- Definitional unfolding of `MemNormalizedBoundedHessian`. -/
lemma memNormalizedBoundedHessian_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemNormalizedBoundedHessian ϱ u =
      (HasBoundedHessianNorm ϱ u ∧ u 0 = 0 ∧ gradient u 0 = 0) := by rfl

/-- Logical characterization of `MemNormalizedBoundedHessian`. -/
@[simp, grind =] lemma memNormalizedBoundedHessian_iff {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemNormalizedBoundedHessian ϱ u ↔
      HasBoundedHessianNorm ϱ u ∧ u 0 = 0 ∧ gradient u 0 = 0 := by rfl

/-- Frobenius-norm bound on the unit ball of a symmetric matrix norm `ϱ`. -/
lemma frobenius_norm_le_inv {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hbd : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → c₁ * ‖A‖ ≤ ϱ A)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hA1 : ϱ A ≤ 1) : ‖A‖ ≤ c₁⁻¹ := by
  have h1 : c₁ * ‖A‖ ≤ 1 := (hbd A hA).trans hA1
  calc ‖A‖ = c₁⁻¹ * (c₁ * ‖A‖) := by field_simp [hc₁.ne']
    _ ≤ c₁⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)
    _ = c₁⁻¹ := mul_one _

/-- A $C^2$ scalar potential on $\mathbb{R}^d$ has differentiable gradient. -/
lemma differentiable_gradient_of_contDiff_two {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (gradient u) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : gradient u = (toDual ℝ E).symm ∘ fderiv ℝ u :=
    funext fun _ ↦ (toDual ℝ E).symm_apply_eq.mpr toDual_gradient.symm
  rw [heq]
  exact (toDual ℝ E).symm.differentiable.comp
    ((hu.fderiv_right (by norm_num)).differentiable one_ne_zero)

private lemma exists_spectralSymmNorm_le_mul {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) :
    ∃ C : ℝ≥0, 0 < (C : ℝ) ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
      spectralSymmNorm A ≤ (C : ℝ) * ϱ A := by
  obtain ⟨c₁, hc₁, _, _, hbd₁⟩ := hϱ.equiv_frobenius
  obtain ⟨_, _, c₂, hc₂, hbd₂⟩ := (isSymmMatrixNorm_spectralSymmNorm d).equiv_frobenius
  have hpos : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  refine ⟨Real.toNNReal (c₂ / c₁), by simpa [Real.coe_toNNReal _ hpos.le] using hpos,
    fun A hA ↦ ?_⟩
  rw [Real.coe_toNNReal _ hpos.le]
  calc spectralSymmNorm A ≤ c₂ * ‖A‖ := (hbd₂ A hA).2
    _ = (c₂ / c₁) * (c₁ * ‖A‖) := by field_simp [hc₁.ne']
    _ ≤ (c₂ / c₁) * ϱ A := mul_le_mul_of_nonneg_left (hbd₁ A hA).1 hpos.le

/-- Scalar-multiplication rule for the Euclidean gradient of a differentiable potential. -/
lemma gradient_const_mul {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ c * u y) x = c • gradient u x :=
  HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact (hu x).hasFDerivAt.const_mul c

/-- Scalar-multiplication rule for `hessianMatrix` at a differentiability point of `gradient u`. -/
lemma hessianMatrix_const_mul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) {x : EuclideanSpace ℝ (Fin d)}
    (hx : DifferentiableAt ℝ (gradient u) x) :
    hessianMatrix (fun y ↦ c * u y) x = c • hessianMatrix u x := by
  ext i j; rw [hessianMatrix_apply, Matrix.smul_apply, hessianMatrix_apply, smul_eq_mul]
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single i 1)) =
      fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single i 1) := funext fun y ↦ by
    rw [((hu y).hasFDerivAt.const_mul c).fderiv]; simp
  let pr := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i
  have heq : (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) = fun y ↦ pr (gradient u y) :=
    funext fun y ↦ by rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp [pr]
  have hpr : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x := by
    rw [heq]; exact pr.hasFDerivAt.differentiableAt.comp x hx
  rw [h1, (hpr.hasFDerivAt.const_mul c).fderiv]; simp

/-- Linearity of `FirstOrderLoad.eval` on $C_c^\infty(\mathbb{R}^d)$ test functions. -/
lemma eval_linear_of_contDiff_compactSupport {d : ℕ} {f : FirstOrderLoad d}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₁ : ContDiff ℝ ∞ u₁) (hcs₁ : HasCompactSupport u₁)
    (hu₂ : ContDiff ℝ ∞ u₂) (hcs₂ : HasCompactSupport u₂) (a b : ℝ) :
    f.eval (fun x ↦ a * u₁ x + b * u₂ x) = a * f.eval u₁ + b * f.eval u₂ := by
  have hint_s : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} {s : SignedMeasure (EuclideanSpace ℝ (Fin d))},
      Continuous v → HasCompactSupport v → Integrable v s.totalVariation := fun hc hcs ↦ by
    obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc
    exact (integrable_const (max B 0)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hB x).trans (le_max_left B 0))
  have hc₁ : ContDiff ℝ 1 u₁ := hu₁.of_le (by simp)
  have hc₂ : ContDiff ℝ 1 u₂ := hu₂.of_le (by simp)
  have hcs_g : ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ), HasCompactSupport v →
      HasCompactSupport (gradient v) := fun v hcs ↦ by
    have heq : gradient v = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ v :=
      funext fun _ ↦ (toDual ℝ _).symm_apply_eq.mpr toDual_gradient.symm
    rw [heq]; exact (hcs.fderiv ℝ).comp_left (map_zero _)
  have hgrad : ∀ x, gradient (fun y ↦ a * u₁ y + b * u₂ y) x =
      a • gradient u₁ x + b • gradient u₂ x := fun x ↦
    HasGradientAt.gradient <| by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, toDual_gradient,
        toDual_gradient]
      exact ((hc₁.differentiable one_ne_zero x).hasFDerivAt.const_mul a).add
        ((hc₂.differentiable one_ne_zero x).hasFDerivAt.const_mul b)
  have h0 : pairSigned (fun x ↦ a * u₁ x + b * u₂ x) f.f₀ =
      a * pairSigned u₁ f.f₀ + b * pairSigned u₂ f.f₀ := by
    have hadd := pairSigned_add_left (f₀ := f.f₀)
      (hint_s (continuous_const.mul hc₁.continuous) (hcs₁.comp_left (mul_zero a)))
      (hint_s (continuous_const.mul hc₂.continuous) (hcs₂.comp_left (mul_zero b)))
    change pairSigned (fun x ↦ a * u₁ x + b * u₂ x) f.f₀ =
      pairSigned (fun x ↦ a * u₁ x) f.f₀ + pairSigned (fun x ↦ b * u₂ x) f.f₀ at hadd
    rw [hadd, pairSigned_smul_left, pairSigned_smul_left]
  rw [FirstOrderLoad.eval_apply, FirstOrderLoad.eval_apply, FirstOrderLoad.eval_apply, h0,
    pairVector_def, pairVector_def, pairVector_def]
  have hvec : ∀ i : Fin d, pairSigned (fun x ↦ (gradient (fun y ↦ a * u₁ y + b * u₂ y) x).ofLp i)
      (vectorEntry f.F i) = a * pairSigned (fun x ↦ (gradient u₁ x).ofLp i) (vectorEntry f.F i) +
      b * pairSigned (fun x ↦ (gradient u₂ x).ofLp i) (vectorEntry f.F i) := fun i ↦ by
    have hpt : (fun x ↦ (gradient (fun y ↦ a * u₁ y + b * u₂ y) x).ofLp i) =
        fun x ↦ a * (gradient u₁ x).ofLp i + b * (gradient u₂ x).ofLp i := funext fun x ↦ by
      rw [hgrad]; rfl
    rw [hpt]
    have hadd := pairSigned_add_left (f₀ := vectorEntry f.F i)
      (hint_s (continuous_const.mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
          (continuous_gradient_of_contDiff hc₁)))
        (((hcs_g u₁ hcs₁).comp_left (by simp : (0 : EuclideanSpace ℝ (Fin d)) i = 0)).comp_left
          (mul_zero a)))
      (hint_s (continuous_const.mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
          (continuous_gradient_of_contDiff hc₂)))
        (((hcs_g u₂ hcs₂).comp_left (by simp : (0 : EuclideanSpace ℝ (Fin d)) i = 0)).comp_left
          (mul_zero b)))
    change pairSigned (fun x ↦ a * (gradient u₁ x).ofLp i + b * (gradient u₂ x).ofLp i)
      (vectorEntry f.F i) = pairSigned (fun x ↦ a * (gradient u₁ x).ofLp i) (vectorEntry f.F i) +
      pairSigned (fun x ↦ b * (gradient u₂ x).ofLp i) (vectorEntry f.F i) at hadd
    rw [hadd, pairSigned_smul_left, pairSigned_smul_left]
  simp only [hvec, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Linearity of `hessianMatrix` on $C^\infty$ scalar potentials. -/
lemma hessianMatrix_linear {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs₁ : ContDiff ℝ ∞ u₁) (hs₂ : ContDiff ℝ ∞ u₂) (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun z ↦ a * u₁ z + b * u₂ z) x =
      a • hessianMatrix u₁ x + b • hessianMatrix u₂ x := by
  ext i j; simp only [hessianMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hd1 : (fun y ↦ fderiv ℝ (fun z ↦ a * u₁ z + b * u₂ z) y (EuclideanSpace.single i 1)) =
      fun y ↦ a * fderiv ℝ u₁ y (EuclideanSpace.single i 1) +
        b * fderiv ℝ u₂ y (EuclideanSpace.single i 1) := funext fun y ↦ by
    have hfun : (fun z ↦ a * u₁ z + b * u₂ z) = (fun z ↦ a * u₁ z) + fun z ↦ b * u₂ z := rfl
    have hfd := (((hs₁.of_le (by simp)).differentiable one_ne_zero y).hasFDerivAt.const_mul a).add
      (((hs₂.of_le (by simp)).differentiable one_ne_zero y).hasFDerivAt.const_mul b)
    rw [hfun, hfd.fderiv]; simp
  rw [hd1]
  have hdi₁ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u₁ y (EuclideanSpace.single i 1)) x :=
    (((hs₁.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x).clm_apply
      (differentiableAt_const _)
  have hdi₂ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u₂ y (EuclideanSpace.single i 1)) x :=
    (((hs₂.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x).clm_apply
      (differentiableAt_const _)
  have hfun2 :
      (fun y ↦ a * fderiv ℝ u₁ y (EuclideanSpace.single i 1) +
          b * fderiv ℝ u₂ y (EuclideanSpace.single i 1)) =
        (fun y ↦ a * fderiv ℝ u₁ y (EuclideanSpace.single i 1)) +
          fun y ↦ b * fderiv ℝ u₂ y (EuclideanSpace.single i 1) := rfl
  rw [hfun2, ((hdi₁.hasFDerivAt.const_mul a).add (hdi₂.hasFDerivAt.const_mul b)).fderiv]; simp

private lemma hasOneLipGrad_inv_mul_of_hasBoundedHessianNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} {C : ℝ≥0} (hC_pos : 0 < (C : ℝ))
    (hC_le : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → spectralSymmNorm A ≤ (C : ℝ) * ϱ A)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedHessianNorm ϱ u) :
    MeasureTheory.HasOneLipGrad (fun x ↦ (C : ℝ)⁻¹ * u x) := by
  rw [← hasBoundedHessianNorm_spectralSymmNorm_iff, hasBoundedHessianNorm_iff]
  obtain ⟨hu_c1, ⟨L, hL⟩, hae⟩ := hasBoundedHessianNorm_iff.mp hu
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hsymm := (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL)).2.2.2
  refine ⟨contDiff_const.mul hu_c1, ⟨(Real.toNNReal (C : ℝ)⁻¹) * L, ?_⟩, ?_⟩
  · rw [funext (gradient_const_mul hu_diff (C : ℝ)⁻¹)]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hC_pos.le), dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le), ← dist_eq_norm,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (inv_nonneg.mpr hC_pos.le)
  · filter_upwards [hae, hsymm, hL.ae_differentiableAt] with x hx hxs hxd
    rw [hessianMatrix_const_mul (C : ℝ)⁻¹ hu_diff hxd,
      (isSymmMatrixNorm_spectralSymmNorm d).map_smul (C : ℝ)⁻¹ hxs, abs_of_pos (inv_pos.mpr hC_pos)]
    exact (inv_mul_le_iff₀ hC_pos).mpr
      ((hC_le _ hxs).trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hx hC_pos.le))

/-- Uniform gradient Lipschitz regularity and quadratic/linear growth across
`MemNormalizedBoundedHessian ϱ` for any symmetric matrix norm `ϱ`. -/
theorem exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ) :
    ∃ C : ℝ≥0, 0 < (C : ℝ) ∧
      (∀ u, HasBoundedHessianNorm ϱ u → LipschitzWith C (gradient u)) ∧
      (∀ u, MemNormalizedBoundedHessian ϱ u →
        (∀ x, ‖gradient u x‖ ≤ (C : ℝ) * ‖x‖) ∧ ∀ x, |u x| ≤ (C : ℝ) / 2 * ‖x‖ ^ 2) := by
  obtain ⟨C, hC_pos, hC_le⟩ := exists_spectralSymmNorm_le_mul hϱ
  refine ⟨C, hC_pos, fun u hu ↦ ?_, fun u hu0 ↦ ?_⟩
  · have hv := hasOneLipGrad_inv_mul_of_hasBoundedHessianNorm hC_pos hC_le hu
    have hu_diff : Differentiable ℝ u :=
      (hasBoundedHessianNorm_iff.mp hu).1.differentiable one_ne_zero
    have hgu : gradient u = fun x ↦ (C : ℝ) • gradient (fun y ↦ (C : ℝ)⁻¹ * u y) x :=
      funext fun x ↦ by
        rw [gradient_const_mul hu_diff, smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul]
    rw [hgu]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hC_pos.le, ← dist_eq_norm]
    simpa using mul_le_mul_of_nonneg_left ((MeasureTheory.hasOneLipGrad_iff.mp hv).2.dist_le_mul
      x y) hC_pos.le
  · obtain ⟨hu, hu_zero, hgu_zero⟩ := memNormalizedBoundedHessian_iff.mp hu0
    have hv := hasOneLipGrad_inv_mul_of_hasBoundedHessianNorm hC_pos hC_le hu
    have hu_diff : Differentiable ℝ u :=
      (hasBoundedHessianNorm_iff.mp hu).1.differentiable one_ne_zero
    have hgv : ∀ x, gradient (fun y ↦ (C : ℝ)⁻¹ * u y) x = (C : ℝ)⁻¹ • gradient u x :=
      gradient_const_mul hu_diff (C : ℝ)⁻¹
    have hgv0 : gradient (fun y ↦ (C : ℝ)⁻¹ * u y) 0 = 0 := by rw [hgv, hgu_zero, smul_zero]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 := hv.norm_gradient_sub_le x 0
      rw [hgv0, sub_zero, sub_zero, hgv x, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)] at h1
      exact (inv_mul_le_iff₀ hC_pos).mp h1
    · have h2 := hv.abs_sub_taylor_le x
      simp only [hu_zero, mul_zero, hgv0, sub_zero, inner_zero_left, abs_mul,
        abs_of_pos (inv_pos.mpr hC_pos)] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 hC_pos.le
      have hlhs : (C : ℝ) * ((C : ℝ)⁻¹ * |u x|) = |u x| := by field_simp [hC_pos.ne']
      linarith

private noncomputable def normalizePotential {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x + (⟪-gradient u 0, x⟫ + -u 0)

private lemma hessianMatrix_normalizePotential {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (normalizePotential u) x = hessianMatrix u x := by
  ext i j; rw [hessianMatrix_apply, hessianMatrix_apply]
  have h1 : (fun y ↦ fderiv ℝ (normalizePotential u) y (EuclideanSpace.single i 1)) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) +
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) (-gradient u 0)) (EuclideanSpace.single i 1) :=
    funext fun y ↦ by
      have hfun : normalizePotential u =
          u + fun z ↦ (toDual ℝ (EuclideanSpace ℝ (Fin d)) (-gradient u 0)) z + -u 0 := by
        ext z; simp [normalizePotential]
      have hfd := (hu y).hasFDerivAt.add
        (((toDual ℝ (EuclideanSpace ℝ (Fin d)) (-gradient u 0)).hasFDerivAt (x := y)).add_const
          (-u 0))
      rw [hfun, hfd.fderiv]; simp
  rw [h1, fderiv_add_const]

private lemma memNormalizedBoundedHessian_normalizePotential {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedHessianNorm ϱ u) :
    MemNormalizedBoundedHessian ϱ (normalizePotential u) ∧
      (∀ x, gradient (normalizePotential u) x = gradient u x - gradient u 0) := by
  obtain ⟨hu_c1, ⟨L, hL⟩, hae⟩ := hasBoundedHessianNorm_iff.mp hu
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hgrad : ∀ x, gradient (normalizePotential u) x = gradient u x - gradient u 0 := fun x ↦ by
    refine (HasGradientAt.gradient ?_).trans (sub_eq_add_neg _ _).symm
    rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_gradient]
    exact (hu_diff x).hasFDerivAt.add
      (((toDual ℝ (EuclideanSpace ℝ (Fin d)) (-gradient u 0)).hasFDerivAt (x := x)).add_const
        (-u 0))
  refine ⟨memNormalizedBoundedHessian_iff.mpr ⟨hasBoundedHessianNorm_iff.mpr ⟨?_, ⟨L, ?_⟩, ?_⟩,
    by simp [normalizePotential], by rw [hgrad, sub_self]⟩, hgrad⟩
  · exact hu_c1.add
      (((toDual ℝ (EuclideanSpace ℝ (Fin d)) (-gradient u 0)).contDiff).add contDiff_const)
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad, hgrad, dist_sub_right]; exact hL.dist_le_mul x y
  · filter_upwards [hae] with x hx; rwa [hessianMatrix_normalizePotential hu_diff x]

private lemma memXp_and_eval_normalizePotential {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {f : FirstOrderLoad d} (hadm : f.IsAdmissible) (hbal : f.IsBalanced)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedHessianNorm ϱ u) :
    MemXp 2 u ∧ MemXp 1 (gradient u) ∧ f.eval (normalizePotential u) = f.eval u := by
  obtain ⟨C, _, hC_lip, hgro⟩ := exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm hϱ
  have hu_c1 := (hasBoundedHessianNorm_iff.mp hu).1
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  obtain ⟨hu0_mem, hgrad_eq⟩ := memNormalizedBoundedHessian_normalizePotential hu
  obtain ⟨hg_bd, hu_bd⟩ := hgro _ hu0_mem
  have hg_xp : MemXp 1 (gradient u) := memXp_iff.mpr ⟨(hC_lip u hu).continuous,
    (C : ℝ) + ‖gradient u 0‖, fun x ↦ by
      have h1 : ‖gradient u x‖ ≤ ‖gradient (normalizePotential u) x‖ + ‖gradient u 0‖ := by
        simpa [hgrad_eq x] using norm_add_le (gradient (normalizePotential u) x) (gradient u 0)
      have h2 := hg_bd x; rw [Real.rpow_one]
      nlinarith [norm_nonneg x, NNReal.coe_nonneg C, norm_nonneg (gradient u 0)]⟩
  have hu_xp : MemXp 2 u := memXp_iff.mpr ⟨hu_c1.continuous,
    (C : ℝ) + ‖gradient u 0‖ + |u 0|, fun x ↦ by
      have hux : u x = normalizePotential u x + ⟪gradient u 0, x⟫ + u 0 := by
        simp [normalizePotential]; ring
      have h1 : |u x| ≤ |normalizePotential u x| + ‖gradient u 0‖ * ‖x‖ + |u 0| := by
        rw [hux]; exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add le_rfl (abs_real_inner_le_norm _ _))) le_rfl)
      have h2 := hu_bd x; rw [Real.norm_eq_abs, Real.rpow_two]
      nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖, NNReal.coe_nonneg C,
        norm_nonneg (gradient u 0), abs_nonneg (u 0)]⟩
  exact ⟨hu_xp, hg_xp,
    f.eval_add_affine hadm hbal hu_diff hu_xp hg_xp (-gradient u 0) (-u 0)⟩

private lemma exists_eval_abs_bound_of_isSymmMatrixNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {f : FirstOrderLoad d} (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ u, HasBoundedHessianNorm ϱ u → |f.eval u| ≤ M_f := by
  obtain ⟨C, _, hC_lip, hgro⟩ := exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm hϱ
  obtain ⟨hf₀, hF⟩ := FirstOrderLoad.isAdmissible_iff.mp hadm
  rw [memSignedMeasureP_iff] at hf₀; rw [memVectorMeasureP_iff] at hF
  let M₀ : ℝ := (C : ℝ) * ∫ x, (1 + ‖x‖ ^ (2 : ℝ)) ∂f.f₀.totalVariation
  let M₁ : ℝ :=
    ∑ i : Fin d, (C : ℝ) * ∫ x, (1 + ‖x‖ ^ (1 : ℝ)) ∂(vectorEntry f.F i).totalVariation
  refine ⟨M₀ + M₁,
    add_nonneg (mul_nonneg (NNReal.coe_nonneg C) (integral_nonneg fun _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg C)
        (integral_nonneg fun _ ↦ by positivity)), fun u hu ↦ ?_⟩
  obtain ⟨_, _, heval⟩ := memXp_and_eval_normalizePotential hϱ hadm hbal hu
  obtain ⟨hu0, _⟩ := memNormalizedBoundedHessian_normalizePotential hu
  obtain ⟨hg_bd, hu_bd⟩ := hgro _ hu0
  have hu0_xp : MemXp 2 (normalizePotential u) := memXp_iff.mpr
    ⟨(hasBoundedHessianNorm_iff.mp (memNormalizedBoundedHessian_iff.mp hu0).1).1.continuous, C,
      fun x ↦ by rw [Real.norm_eq_abs, Real.rpow_two]; nlinarith [hu_bd x, sq_nonneg ‖x‖,
        NNReal.coe_nonneg C]⟩
  rw [← heval, FirstOrderLoad.eval_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_pairSigned_le_integral_abs (hu0_xp.integrable_totalVariation
      (memSignedMeasureP_iff.mpr hf₀))).trans ?_
    dsimp [M₀]; rw [← integral_const_mul]
    refine integral_mono (hu0_xp.integrable_totalVariation (memSignedMeasureP_iff.mpr hf₀)).norm
      (hf₀.const_mul C) fun x ↦ ?_
    dsimp only; rw [Real.rpow_two]; nlinarith [hu_bd x, sq_nonneg ‖x‖, NNReal.coe_nonneg C]
  · rw [pairVector_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hgi_xp : MemXp 1 (fun x ↦ gradient (normalizePotential u) x i) := memXp_iff.mpr
      ⟨(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
          (hC_lip _ (memNormalizedBoundedHessian_iff.mp hu0).1).continuous, C, fun x ↦ by
        rw [Real.rpow_one]
        exact (PiLp.norm_apply_le _ i).trans ((hg_bd x).trans (by nlinarith [NNReal.coe_nonneg C]))⟩
    refine (abs_pairSigned_le_integral_abs (hgi_xp.integrable_totalVariation
      (memSignedMeasureP_iff.mpr (hF i)))).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hgi_xp.integrable_totalVariation (memSignedMeasureP_iff.mpr (hF i))).norm
      ((hF i).const_mul C) fun x ↦ ?_
    dsimp only; rw [← Real.norm_eq_abs, Real.rpow_one]
    exact (PiLp.norm_apply_le _ i).trans ((hg_bd x).trans (by nlinarith [NNReal.coe_nonneg C]))

/-- The identically zero function belongs to `HasBoundedHessianNorm ϱ`. -/
lemma hasBoundedHessianNorm_zero {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) :
    HasBoundedHessianNorm ϱ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := by
  have hz : ∀ x : EuclideanSpace ℝ (Fin d),
      hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    ext i j; simp [hessianMatrix_apply]
  exact hasBoundedHessianNorm_iff.mpr ⟨contDiff_const,
    ⟨0, by rw [gradient_fun_const']; exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩,
    Eventually.of_forall fun x ↦ by rw [hz x, hϱ.map_zero]; norm_num⟩

/-- Pairing the identically zero function with a first-order load yields `0`. -/
lemma eval_zero_load {d : ℕ} (f : FirstOrderLoad d) :
    f.eval (fun _ ↦ 0) = 0 := by
  rw [FirstOrderLoad.eval_apply, pairSigned_zero_left, gradient_fun_const', pairVector_def]; simp

private lemma hessianDualValueNorm_nonneg {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) (f : FirstOrderLoad d) :
    0 ≤ hessianDualValueNorm ϱ f := by
  rw [hessianDualValueNorm_def]
  by_cases hbdd : BddAbove { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u }
  · exact le_csSup hbdd ⟨fun _ ↦ 0, hasBoundedHessianNorm_zero hϱ, (eval_zero_load f).symm⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- For an admissible balanced load `f` and symmetric matrix norm `ϱ`, the feasible values
`{ f.eval u | HasBoundedHessianNorm ϱ u }` are bounded above. -/
lemma bddAbove_hessianDualValueNorm_set {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    BddAbove { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u } := by
  obtain ⟨M_f, _, hM⟩ := exists_eval_abs_bound_of_isSymmMatrixNorm hϱ hadm hbal
  exact ⟨M_f, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ (le_abs_self _).trans (hM u hu)⟩

private lemma eval_le_hessianDualValueNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedHessianNorm ϱ u) :
    f.eval u ≤ hessianDualValueNorm ϱ f := by
  rw [hessianDualValueNorm_def]
  exact le_csSup (bddAbove_hessianDualValueNorm_set hϱ hadm hbal) ⟨u, hu, rfl⟩

private lemma convexOn_symmProj_norm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) :
    ConvexOn ℝ Set.univ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ϱ (symmProj A)) ∧
      Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ϱ (symmProj A)) := by
  have hlin : ∀ (a b : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      symmProj (a • A + b • B) = a • symmProj A + b • symmProj B := fun a b A B ↦ by
    ext i j; simp [symmProj_apply]; ring
  refine ⟨⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩,
    hϱ.continuousOn.comp_continuous (continuous_symmProj d) fun A ↦ isSymm_symmProj A⟩
  dsimp only; rw [hlin]
  calc ϱ (a • symmProj A + b • symmProj B)
      ≤ ϱ (a • symmProj A) + ϱ (b • symmProj B) :=
        hϱ.add_le ((isSymm_symmProj A).smul a) ((isSymm_symmProj B).smul b)
    _ = a * ϱ (symmProj A) + b * ϱ (symmProj B) := by
        rw [hϱ.map_smul a (isSymm_symmProj A), hϱ.map_smul b (isSymm_symmProj B),
          abs_of_nonneg ha, abs_of_nonneg hb]

private noncomputable def toEuclideanCLM_clm (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      map_add' := map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) }
    1 fun A ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
      intro v; rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A v) i‖ ^ 2 ≤
          (‖A‖ * ‖v‖) ^ 2 := by
        have hrow : ∀ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A v) i‖ ^ 2 ≤
            (∑ j : Fin d, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := fun i ↦ by
          change ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ _
          rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
          simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset (Fin d)) (fun j ↦ A i j) (fun j ↦ v.ofLp j)
        calc ∑ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A v) i‖ ^ 2
            ≤ ∑ i : Fin d, (∑ j : Fin d, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hrow i
          _ = (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
              rw [Matrix.frobenius_norm_def]; simp_rw [Real.rpow_two]
              rw [← Real.sqrt_eq_rpow,
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                  positivity)]
          _ = (‖A‖ * ‖v‖) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg v)))

private lemma locallyIntegrable_hessianMatrix {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {L : ℝ≥0} (hL : LipschitzWith L (gradient u)) :
    LocallyIntegrable (hessianMatrix u) volume := by
  have hweak := (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL)).1
  intro x; refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  have : Fact (volume (Metric.closedBall x 1) < ⊤) := ⟨hK.measure_lt_top⟩
  exact ((hweak (Metric.closedBall x 1) hK).2.2.integrable le_top).mono_measure
    (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)

private lemma conv_bump_grad_hessian_aux {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {L : ℝ≥0} (hL : LipschitzWith L (gradient u))
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    let k := ρ.normed volume
    let un := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    ContDiff ℝ ∞ un ∧ LipschitzWith L (gradient un) ∧
      (∀ x, gradient un x = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u) x) ∧
      (∀ x, hessianMatrix un x =
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hessianMatrix u) x) := by
  intro k un; let E := EuclideanSpace ℝ (Fin d)
  have hk_smooth : ContDiff ℝ ∞ k := contDiff_infty.mpr fun m ↦ ρ.contDiff_normed (n := m)
  have hk_cs : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hun_smooth : ContDiff ℝ ∞ un := contDiff_infty.mpr fun m ↦
    hk_cs.contDiff_convolution_left _ (ρ.contDiff_normed (n := m))
      hu_c1.continuous.locallyIntegrable
  have hun_c2 : ContDiff ℝ 2 un := hun_smooth.of_le (by simp)
  have hu_loc : LocallyIntegrable u volume := hu_c1.continuous.locallyIntegrable
  have hgu_loc : LocallyIntegrable (gradient u) volume := hL.continuous.locallyIntegrable
  have hweak_u : TauCeti.HasWeakFDerivOn (volume : Measure E) (⊤ : TopologicalSpace.Opens E)
      u (fun x ↦ toDual ℝ E (gradient u x)) :=
    (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL)).2.1
  have hweak_g : TauCeti.HasWeakFDerivOn (volume : Measure E) (⊤ : TopologicalSpace.Opens E)
      (gradient u) (fderiv ℝ (gradient u)) :=
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv
      (u := gradient u) (Ω := ⊤) (LocallyLipschitz.locallyLipschitzOn hL.locallyLipschitz)
  have hfd_loc : LocallyIntegrable (fderiv ℝ (gradient u)) volume :=
    locallyIntegrableOn_univ.mp hweak_g.locallyIntegrableOn_deriv
  have hgrad_un : ∀ x : E,
      gradient un x = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u) x := fun x ↦ by
    have hfd : HasFDerivAt un
        (((fun y ↦ toDual ℝ E (gradient u y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] k)
          x) x := by
      have hdual_loc : LocallyIntegrable (fun y ↦ toDual ℝ E (gradient u y)) volume :=
        ((toDual ℝ E).continuous.comp hL.continuous).locallyIntegrable
      simpa [un, convolution_flip] using hweak_u.hasFDerivAt_convolution_right hu_loc hdual_loc k
        hk_smooth hk_cs x fun _ _ ↦ trivial
    apply (toDual ℝ E).injective
    rw [toDual_gradient, hfd.fderiv, convolution_flip, convolution_def, convolution_def]
    have hInt : Integrable (fun t ↦ k t • gradient u (x - t)) volume :=
      (hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_smooth.continuous hgu_loc
        x).integrable
    simpa [ContinuousLinearMap.lsmul_apply] using
      (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hInt
  have hhess_un : ∀ x : E,
      hessianMatrix un x = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hessianMatrix u) x :=
    fun x ↦ by
      have hae_clm :
          (fun y ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix u y)) =ᵐ[volume]
            fderiv ℝ (gradient u) :=
        hL.ae_differentiableAt.mono fun y hy ↦ toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hy
      have hconv_g : fderiv ℝ (gradient un) x =
          (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ (gradient u)) x := by
        rw [funext hgrad_un]
        simpa [convolution_flip] using (hweak_g.hasFDerivAt_convolution_right hgu_loc hfd_loc k
          hk_smooth hk_cs x fun _ _ ↦ trivial).fderiv
      apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
      change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix un x) =
        toEuclideanCLM_clm d ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hessianMatrix u) x)
      rw [toEuclideanCLM_hessianMatrix_eq_fderiv_gradient
        (differentiable_gradient_of_contDiff_two hun_c2 x), hconv_g, convolution_def,
        convolution_def]
      have hIntH : Integrable (fun t ↦ k t • hessianMatrix u (x - t)) volume :=
        (hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_smooth.continuous
          (locallyIntegrable_hessianMatrix hu_c1 hL) x).integrable
      simp_rw [ContinuousLinearMap.lsmul_apply]
      refine (integral_congr_ae ?_).trans ((toEuclideanCLM_clm d).integral_comp_comm hIntH)
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        hae_clm] with t ht
      change k t • fderiv ℝ (gradient u) (x - t) =
        toEuclideanCLM_clm d (k t • hessianMatrix u (x - t))
      rw [ContinuousLinearMap.map_smul, ← ht]; rfl
  have hun_lip : LipschitzWith L (gradient un) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hgrad_un x, hgrad_un y, convolution_def, convolution_def, dist_eq_norm]
    have hInt1 : Integrable (fun t ↦ k t • gradient u (x - t)) volume :=
      (hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_smooth.continuous hgu_loc
        x).integrable
    have hInt2 : Integrable (fun t ↦ k t • gradient u (y - t)) volume :=
      (hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_smooth.continuous hgu_loc
        y).integrable
    simp_rw [ContinuousLinearMap.lsmul_apply]; rw [← integral_sub hInt1 hInt2]
    calc ‖∫ t, k t • gradient u (x - t) - k t • gradient u (y - t) ∂volume‖
        ≤ ∫ t, ‖k t • (gradient u (x - t) - gradient u (y - t))‖ ∂volume := by
          simpa [smul_sub] using norm_integral_le_integral_norm
            (fun t ↦ k t • gradient u (x - t) - k t • gradient u (y - t))
      _ ≤ ∫ t, k t * ((L : ℝ) * dist x y) ∂volume := by
          refine integral_mono ((hInt1.sub hInt2).congr (ae_of_all _ fun t ↦ by
            simp [smul_sub])).norm
            ((hk_smooth.continuous.integrable_of_hasCompactSupport hk_cs).mul_const _) fun t ↦ ?_
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
          simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hL.dist_le_mul (x - t) (y - t)
      _ = (L : ℝ) * dist x y := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  exact ⟨hun_smooth, hun_lip, hgrad_un, hhess_un⟩

private lemma conv_bump_grad_hessian {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedHessianNorm ϱ u) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    let k := ρ.normed volume
    let un := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    ContDiff ℝ ∞ un ∧ HasBoundedHessianNorm ϱ un ∧ (∀ x, ϱ (hessianMatrix un x) ≤ 1) ∧
      (∀ x, gradient un x = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u) x) ∧
      (∀ x, hessianMatrix un x =
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hessianMatrix u) x) := by
  intro k un; let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hu_c1, ⟨L, hL⟩, hae⟩ := hasBoundedHessianNorm_iff.mp hu
  obtain ⟨hun_smooth, hun_lip, hgrad_un, hhess_un⟩ := conv_bump_grad_hessian_aux hu_c1 hL ρ
  have hun_c2 : ContDiff ℝ 2 un := hun_smooth.of_le (by simp)
  have hk_smooth : ContDiff ℝ ∞ k := contDiff_infty.mpr fun m ↦ ρ.contDiff_normed (n := m)
  have hk_cs : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hbound : ∀ x : E, ϱ (hessianMatrix un x) ≤ 1 := fun x ↦ by
    obtain ⟨hconv, hcont⟩ := convexOn_symmProj_norm hϱ
    rw [← symmProj_of_isSymm (isSymm_hessianMatrix hun_c2 x), hhess_un x, convolution_def]
    let μx : Measure E := volume.withDensity (ENNReal.ofReal ∘ k)
    have hμx_prob : IsProbabilityMeasure μx := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change ∫⁻ t : E, ENNReal.ofReal (k t) ∂volume = 1
      rw [← ofReal_integral_eq_lintegral_ofReal
          (hk_smooth.continuous.integrable_of_hasCompactSupport hk_cs)
          (ae_of_all _ fun t ↦ ρ.nonneg_normed t), ρ.integral_normed, ENNReal.ofReal_one]⟩
    have hIntH : Integrable (fun t ↦ k t • hessianMatrix u (x - t)) volume :=
      (hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_smooth.continuous
        (locallyIntegrable_hessianMatrix hu_c1 hL) x).integrable
    have hInt_μx : Integrable (fun t ↦ hessianMatrix u (x - t)) μx :=
      (integrable_withDensity_iff_integrable_smul₀'
        (Continuous.aemeasurable (ENNReal.continuous_ofReal.comp hk_smooth.continuous))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
        (hIntH.congr (ae_of_all _ fun t ↦ by
          dsimp only; change k t • hessianMatrix u (x - t) = (ENNReal.ofReal (k t)).toReal • _
          rw [ENNReal.toReal_ofReal (ρ.nonneg_normed t)]))
    have hconv_eq : ∫ t, k t • hessianMatrix u (x - t) ∂volume =
        ∫ t, hessianMatrix u (x - t) ∂μx := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.continuous_ofReal.comp hk_smooth.continuous).measurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun t ↦ hessianMatrix u (x - t))]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change k t • hessianMatrix u (x - t) = (ENNReal.ofReal (k t)).toReal • hessianMatrix u (x - t)
      rw [ENNReal.toReal_ofReal (ρ.nonneg_normed t)]
    have hae_sub : ∀ᵐ t ∂μx, ϱ (symmProj (hessianMatrix u (x - t))) ≤ 1 := by
      have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      filter_upwards [(withDensity_absolutelyContinuous _ _) (hqmp.ae hae),
        (withDensity_absolutelyContinuous _ _) (hqmp.ae (hasWeakHessian_iff.mp
          (hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL)).2.2.2)] with t ht1 hts
      rwa [symmProj_of_isSymm hts]
    have hcomp_int : Integrable (fun t ↦ ϱ (symmProj (hessianMatrix u (x - t)))) μx :=
      (integrable_const (1 : ℝ)).mono'
        (hcont.comp_aestronglyMeasurable hInt_μx.aestronglyMeasurable)
        (hae_sub.mono fun _ ht ↦ by
          rw [Real.norm_of_nonneg (hϱ.nonneg (isSymm_symmProj _))]; exact ht)
    simp_rw [ContinuousLinearMap.lsmul_apply]
    change ϱ (symmProj (∫ t, k t • hessianMatrix u (x - t) ∂volume)) ≤ 1
    rw [hconv_eq]
    calc ϱ (symmProj (∫ t, hessianMatrix u (x - t) ∂μx))
        ≤ ∫ t, ϱ (symmProj (hessianMatrix u (x - t))) ∂μx :=
          hconv.map_integral_le hcont.continuousOn isClosed_univ
            (ae_of_all μx fun _ ↦ mem_univ _) hInt_μx hcomp_int
      _ ≤ ∫ _, (1 : ℝ) ∂μx := integral_mono_ae hcomp_int (integrable_const 1) hae_sub
      _ = 1 := by simp
  exact ⟨hun_smooth, hasBoundedHessianNorm_iff.mpr ⟨hun_c2.of_le one_le_two, ⟨L, hun_lip⟩,
    Eventually.of_forall hbound⟩, hbound, hgrad_un, hhess_un⟩

private lemma hessianMatrix_bump_conv_eq_kernel_deriv {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : Continuous v)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    let E := EuclideanSpace ℝ (Fin d)
    let k := ρ.normed volume
    hessianMatrix (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x i j =
      ∫ t : E, (fderiv ℝ (fun z ↦ fderiv ℝ k z (EuclideanSpace.single i 1)) (x - t)
        (EuclideanSpace.single j 1)) * v t ∂volume := by
  intro E k
  have hk_smooth : ContDiff ℝ ∞ k := contDiff_infty.mpr fun m ↦ ρ.contDiff_normed (n := m)
  have hk_c1 : ContDiff ℝ 1 k := hk_smooth.of_le (by simp)
  have hk_cs : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hv_loc : LocallyIntegrable v volume := hv_cont.locallyIntegrable
  have h1 : ∀ y : E, fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y
      (EuclideanSpace.single i 1) =
      ((fun z ↦ fderiv ℝ k z (EuclideanSpace.single i 1)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] v) y := fun y ↦ by
    rw [← convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ),
      (hk_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hv_loc
        hk_c1 y).fderiv,
      convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hv_loc (hk_cs.fderiv ℝ)
        (hk_c1.continuous_fderiv one_ne_zero) y (EuclideanSpace.single i 1)]
    exact congrFun (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (f := fun z ↦ fderiv ℝ k z (EuclideanSpace.single i 1)) (g := v)) y
  let ki : E → ℝ := fun z ↦ fderiv ℝ k z (EuclideanSpace.single i 1)
  have hki_c1 : ContDiff ℝ 1 ki :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
      (hk_smooth.fderiv_right (by simp))
  have hki_cs : HasCompactSupport ki :=
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) hk_cs (EuclideanSpace.single i 1)
  rw [hessianMatrix_apply, funext h1, ← convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ),
    (hki_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hv_loc
      hki_c1 x).fderiv,
    convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hv_loc (hki_cs.fderiv ℝ)
      (hki_c1.continuous_fderiv one_ne_zero) x (EuclideanSpace.single j 1), convolution_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)

private lemma tendsto_eval_of_norm_bound {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) {C : ℝ≥0}
    (hgro : ∀ u, MemNormalizedBoundedHessian ϱ u →
      (∀ x, ‖gradient u x‖ ≤ (C : ℝ) * ‖x‖) ∧ ∀ x, |u x| ≤ (C : ℝ) / 2 * ‖x‖ ^ 2)
    {uₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (huₙ : ∀ n, MemNormalizedBoundedHessian ϱ (uₙ n)) (hu : MemNormalizedBoundedHessian ϱ u)
    (hu_pt : ∀ x, Tendsto (fun n ↦ uₙ n x) atTop (𝓝 (u x)))
    (hg_pt : ∀ x, Tendsto (fun n ↦ gradient (uₙ n) x) atTop (𝓝 (gradient u x))) :
    Tendsto (fun n ↦ f.eval (uₙ n)) atTop (𝓝 (f.eval u)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let v : ℕ → E → ℝ := fun n x ↦ uₙ n x - u x
  let V : ℕ → E → E := fun n x ↦ gradient (uₙ n) x - gradient u x
  have hv_bd : ∀ n x, ‖v n x‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) := fun n x ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two]
    calc |uₙ n x - u x| ≤ |uₙ n x| + |u x| := abs_sub _ _
      _ ≤ (C : ℝ) / 2 * ‖x‖ ^ 2 + (C : ℝ) / 2 * ‖x‖ ^ 2 :=
        add_le_add ((hgro _ (huₙ n)).2 x) ((hgro _ hu).2 x)
      _ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2) := by nlinarith [NNReal.coe_nonneg C]
  have hV_bd : ∀ n x, ‖V n x‖ ≤ (2 * (C : ℝ)) * (1 + ‖x‖ ^ (1 : ℝ)) := fun n x ↦ by
    rw [Real.rpow_one]
    calc ‖gradient (uₙ n) x - gradient u x‖ ≤ ‖gradient (uₙ n) x‖ + ‖gradient u x‖ :=
          norm_sub_le _ _
      _ ≤ (C : ℝ) * ‖x‖ + (C : ℝ) * ‖x‖ := add_le_add ((hgro _ (huₙ n)).1 x) ((hgro _ hu).1 x)
      _ ≤ (2 * (C : ℝ)) * (1 + ‖x‖) := by nlinarith [NNReal.coe_nonneg C]
  have hu_c1 := (hasBoundedHessianNorm_iff.mp (memNormalizedBoundedHessian_iff.mp hu).1).1
  have hu_xp := (memXp_and_eval_normalizePotential hϱ hadm hbal
    (memNormalizedBoundedHessian_iff.mp hu).1).1
  have hgu_xp := (memXp_and_eval_normalizePotential hϱ hadm hbal
    (memNormalizedBoundedHessian_iff.mp hu).1).2.1
  have hv_xp : ∀ n, MemXp 2 (v n) := fun n ↦ memXp_iff.mpr
    ⟨((hasBoundedHessianNorm_iff.mp (memNormalizedBoundedHessian_iff.mp
        (huₙ n)).1).1.continuous).sub hu_c1.continuous, C, hv_bd n⟩
  have hV_xp : ∀ n, MemXp 1 (V n) := fun n ↦ memXp_iff.mpr
    ⟨(memXp_iff.mp (memXp_and_eval_normalizePotential hϱ hadm hbal
        (memNormalizedBoundedHessian_iff.mp (huₙ n)).1).2.1).1.sub (memXp_iff.mp hgu_xp).1,
      2 * C, hV_bd n⟩
  obtain ⟨hadm₀, hadm₁⟩ := FirstOrderLoad.isAdmissible_iff.mp hadm
  have hp0 := tendsto_pairSigned_zero_of_bddAbove_xpNorm hv_xp
    ⟨C, by rintro _ ⟨n, rfl⟩; exact xpNorm_le_of_forall_le (NNReal.coe_nonneg C) (hv_bd n)⟩
    (fun x ↦ by simpa [v] using (hu_pt x).sub_const (u x)) hadm₀
  have hp1 := tendsto_pairVector_zero_of_bddAbove_xpNorm hV_xp
    ⟨2 * C, by rintro _ ⟨n, rfl⟩; exact xpNorm_le_of_forall_le (by positivity) (hV_bd n)⟩
    (fun x ↦ by simpa [V] using (hg_pt x).sub_const (gradient u x)) hadm₁
  have heq : ∀ n, f.eval (uₙ n) = pairSigned (v n) f.f₀ + pairVector (V n) f.F + f.eval u :=
    fun n ↦ by
      have hn_xp := (memXp_and_eval_normalizePotential hϱ hadm hbal
        (memNormalizedBoundedHessian_iff.mp (huₙ n)).1).1
      have hgn_xp := (memXp_and_eval_normalizePotential hϱ hadm hbal
        (memNormalizedBoundedHessian_iff.mp (huₙ n)).1).2.1
      have hs0 := pairSigned_sub_left (hn_xp.integrable_totalVariation hadm₀)
        (hu_xp.integrable_totalVariation hadm₀)
      have hs1 : pairVector (V n) f.F =
          pairVector (gradient (uₙ n)) f.F - pairVector (gradient u) f.F := by
        rw [pairVector_def, pairVector_def, pairVector_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hg1 : MemXp 1 (fun x ↦ gradient (uₙ n) x i) := memXp_iff.mpr
          ⟨(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
              (memXp_iff.mp hgn_xp).1,
            xpNorm 1 (gradient (uₙ n)),
            fun x ↦ (PiLp.norm_apply_le _ i).trans (hgn_xp.norm_le_xpNorm x)⟩
        have hg2 : MemXp 1 (fun x ↦ gradient u x i) := memXp_iff.mpr
          ⟨(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
              (memXp_iff.mp hgu_xp).1,
            xpNorm 1 (gradient u),
            fun x ↦ (PiLp.norm_apply_le _ i).trans (hgu_xp.norm_le_xpNorm x)⟩
        exact pairSigned_sub_left
          (hg1.integrable_totalVariation
            (memSignedMeasureP_iff.mpr (memVectorMeasureP_iff.mp hadm₁ i)))
          (hg2.integrable_totalVariation
            (memSignedMeasureP_iff.mpr (memVectorMeasureP_iff.mp hadm₁ i)))
      rw [FirstOrderLoad.eval_apply, FirstOrderLoad.eval_apply, hs0, hs1]; ring
  simp_rw [heq]; simpa using (hp0.add hp1).add_const (f.eval u)

/-- **Primal attainment for general symmetric matrix norms**: if `f` is admissible and balanced,
some `u ∈ K₀(ϱ)` (`HasBoundedHessianNorm ϱ u ∧ u 0 = 0 ∧ gradient u 0 = 0`) attains
`hessianDualValueNorm ϱ f`. -/
theorem exists_maximizer_hessianDualValueNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {f : FirstOrderLoad d} (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemNormalizedBoundedHessian ϱ u ∧ f.eval u = hessianDualValueNorm ϱ f := by
  let E := EuclideanSpace ℝ (Fin d)
  let I : ℝ := hessianDualValueNorm ϱ f
  by_cases hI0 : I = 0
  · exact ⟨fun _ ↦ 0, memNormalizedBoundedHessian_iff.mpr
      ⟨hasBoundedHessianNorm_zero hϱ, rfl, gradient_fun_const 0 0⟩,
      by rw [eval_zero_load]; exact hI0.symm⟩
  have hI_pos : 0 < I := lt_of_le_of_ne (hessianDualValueNorm_nonneg hϱ f) (Ne.symm hI0)
  obtain ⟨C, _, hC_lip, hgro⟩ := exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm hϱ
  have hex_seq : ∀ n : ℕ, ∃ u : E → ℝ, MemNormalizedBoundedHessian ϱ u ∧
      I - min (I / 2) (((n : ℝ) + 1)⁻¹) < f.eval u := fun n ↦ by
    have hlt : I - min (I / 2) (((n : ℝ) + 1)⁻¹) <
        sSup { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u } := by
      rw [← hessianDualValueNorm_def]
      exact sub_lt_self I (lt_min (half_pos hI_pos) (by positivity))
    obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
      (s := { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u })
      ⟨(0 : ℝ), ⟨fun _ ↦ 0, hasBoundedHessianNorm_zero hϱ, (eval_zero_load f).symm⟩⟩ hlt
    exact ⟨normalizePotential v, (memNormalizedBoundedHessian_normalizePotential hv).1,
      (memXp_and_eval_normalizePotential hϱ hadm hbal hv).2.2 ▸ hr⟩
  choose u hu_mem hu_lt using hex_seq
  have hu : ∀ n, HasBoundedHessianNorm ϱ (u n) := fun n ↦
    (memNormalizedBoundedHessian_iff.mp (hu_mem n)).1
  have hu_abs : ∀ n x, |u n x| ≤ (C : ℝ) / 2 * ‖x‖ ^ 2 := fun n x ↦ (hgro (u n) (hu_mem n)).2 x
  have hgu_norm : ∀ n x, ‖gradient (u n) x‖ ≤ (C : ℝ) * ‖x‖ := fun n x ↦ (hgro (u n) (hu_mem n)).1 x
  let K : ℕ → Set E := fun k ↦ Metric.closedBall (0 : E) ((k : ℝ) + 1)
  have : ∀ k, CompactSpace (K k) := fun k ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) ((k : ℝ) + 1))
  let fu : ∀ k : ℕ, ℕ → (K k →ᵇ ℝ) := fun k n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K k ↦ u n x.1, (hasBoundedHessianNorm_iff.mp (hu n)).1.continuous.comp
      continuous_subtype_val⟩
  let fg : ∀ k : ℕ, ℕ → (K k →ᵇ E) := fun k n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K k ↦ gradient (u n) x.1, (hC_lip _ (hu n)).continuous.comp continuous_subtype_val⟩
  have hmem_K : ∀ {k : ℕ} (x : K k), ‖x.1‖ ≤ (k : ℝ) + 1 := fun x ↦ by
    have hx := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hAu_comp : ∀ k, IsCompact (closure (Set.range (fu k))) := fun k ↦ by
    let R : ℝ := (k : ℝ) + 1
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℝ) ((C : ℝ) / 2 * R ^ 2))
      (isCompact_closedBall (0 : ℝ) ((C : ℝ) / 2 * R ^ 2)) _ ?_ ?_
    · rintro _ x ⟨n, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hu_abs n x.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hmem_K x) 2) (by positivity))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ 2 * (C : ℝ) * R * t)
        (by simpa using (by fun_prop : Continuous fun t : ℝ ↦ 2 * (C : ℝ) * R * t).tendsto 0) _
        fun x y ⟨_, n, hf⟩ ↦ ?_
      subst hf; change dist (u n x.1) (u n y.1) ≤ 2 * (C : ℝ) * R * dist x y
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hu_diff := (hasBoundedHessianNorm_iff.mp (hu n)).1.differentiable one_ne_zero
      have hbd_seg : ∀ z ∈ segment ℝ y.1 x.1, ‖fderiv ℝ (u n) z‖ ≤ (C : ℝ) * R := fun z hz ↦ by
        obtain ⟨a, b, ha, hb, _, rfl⟩ := hz
        have hzn : ‖a • y.1 + b • x.1‖ ≤ R := (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          nlinarith [hmem_K y, hmem_K x]
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
        exact (hgu_norm n _).trans (mul_le_mul_of_nonneg_left hzn (NNReal.coe_nonneg C))
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hu_diff z) hbd_seg
        (convex_segment y.1 x.1) (left_mem_segment ℝ y.1 x.1) (right_mem_segment ℝ y.1 x.1)
      rw [Real.norm_eq_abs] at hmvt
      have hR_nn : 0 ≤ R := by dsimp [R]; positivity
      exact hmvt.trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_nonneg (NNReal.coe_nonneg C) hR_nn]) (norm_nonneg _))
  have hAg_comp : ∀ k, IsCompact (closure (Set.range (fg k))) := fun k ↦ by
    let R : ℝ := (k : ℝ) + 1
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) ((C : ℝ) * R))
      (isCompact_closedBall (0 : E) ((C : ℝ) * R)) _
      (by rintro _ x ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
          exact (hgu_norm n x.1).trans (mul_le_mul_of_nonneg_left (hmem_K x) (NNReal.coe_nonneg C)))
      (Metric.equicontinuous_of_continuity_modulus (fun t ↦ (C : ℝ) * t)
        (by simpa using (by fun_prop : Continuous fun t : ℝ ↦ (C : ℝ) * t).tendsto 0) _
        fun x y ⟨_, n, hf⟩ ↦ ?_)
    subst hf; change dist (gradient (u n) x.1) (gradient (u n) y.1) ≤ (C : ℝ) * dist x y
    rw [Subtype.dist_eq]; exact (hC_lip _ (hu n)).dist_le_mul x.1 y.1
  let CU : ℕ → Type _ := fun k ↦ ↥(closure (Set.range (fu k)))
  let CG : ℕ → Type _ := fun k ↦ ↥(closure (Set.range (fg k)))
  have : ∀ k, CompactSpace (CU k) := fun k ↦ isCompact_iff_compactSpace.mp (hAu_comp k)
  have : ∀ k, CompactSpace (CG k) := fun k ↦ isCompact_iff_compactSpace.mp (hAg_comp k)
  obtain ⟨⟨U_lim, G_lim⟩, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ (fun k ↦ (⟨fu k n, subset_closure ⟨n, rfl⟩⟩ : CU k),
      fun k ↦ (⟨fg k n, subset_closure ⟨n, rfl⟩⟩ : CG k)))
  have hfu_tend : ∀ k, Tendsto (fun m ↦ fu k (φ m)) atTop (𝓝 (U_lim k).1) := fun k ↦
    (((continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst) :
      Continuous fun p : (∀ j, CU j) × (∀ j, CG j) ↦ (p.1 k).1).tendsto
        (U_lim, G_lim)).comp hφ_tend).congr fun _ ↦ rfl
  have hfg_tend : ∀ k, Tendsto (fun m ↦ fg k (φ m)) atTop (𝓝 (G_lim k).1) := fun k ↦
    (((continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd) :
      Continuous fun p : (∀ j, CU j) × (∀ j, CG j) ↦ (p.2 k).1).tendsto
        (U_lim, G_lim)).comp hφ_tend).congr fun _ ↦ rfl
  have hmem_floor : ∀ x : E, x ∈ K ⌊‖x‖⌋₊ := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le
  let u_bar : E → ℝ := fun x ↦ (U_lim ⌊‖x‖⌋₊).1 ⟨x, hmem_floor x⟩
  let g_bar : E → E := fun x ↦ (G_lim ⌊‖x‖⌋₊).1 ⟨x, hmem_floor x⟩
  have hg_pt : ∀ k (x : K k),
      Tendsto (fun m ↦ gradient (u (φ m)) x.1) atTop (𝓝 ((G_lim k).1 x)) := fun k x ↦
    (((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto (G_lim k).1).comp
      (hfg_tend k)).congr fun _ ↦ rfl
  have hu_bar_pt : ∀ x : E, Tendsto (fun m ↦ u (φ m) x) atTop (𝓝 (u_bar x)) := fun x ↦
    (((BoundedContinuousFunction.evalCLM ℝ (⟨x, hmem_floor x⟩ : K ⌊‖x‖⌋₊)).continuous.tendsto
      (U_lim ⌊‖x‖⌋₊).1).comp (hfu_tend ⌊‖x‖⌋₊)).congr fun _ ↦ rfl
  have hg_bar_pt : ∀ x : E, Tendsto (fun m ↦ gradient (u (φ m)) x) atTop (𝓝 (g_bar x)) :=
    fun x ↦ hg_pt ⌊‖x‖⌋₊ ⟨x, hmem_floor x⟩
  have hfderiv_loc : TendstoLocallyUniformlyOn (fun m x ↦ fderiv ℝ (u (φ m)) x)
      (fun x ↦ toDual ℝ E (g_bar x)) atTop Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε x₀ _
    let k : ℕ := ⌊‖x₀‖⌋₊
    have hnhds : Metric.ball (0 : E) ((k : ℝ) + 1) ∈ 𝓝[Set.univ] x₀ := by
      rw [nhdsWithin_univ]
      exact Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x₀‖)
    refine ⟨Metric.ball (0 : E) ((k : ℝ) + 1), hnhds, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (hfg_tend k)) ε hε] with m hm x hx
    let xK : K k := ⟨x, Metric.ball_subset_closedBall hx⟩
    rw [← toDual_gradient, (toDual ℝ E).isometry.dist_eq,
      ← tendsto_nhds_unique (hg_pt k xK) (hg_bar_pt x), dist_comm]
    exact lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (f := fg k (φ m)) (g := (G_lim k).1) xK) hm
  have hhas_fd : ∀ x : E, HasFDerivAt u_bar (toDual ℝ E (g_bar x)) x := fun x ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hfderiv_loc
      (fun m z _ ↦ ((hasBoundedHessianNorm_iff.mp (hu (φ m))).1.differentiable
        one_ne_zero z).hasFDerivAt)
      (fun z _ ↦ hu_bar_pt z) (mem_univ x)
  have hgrad_bar : gradient u_bar = g_bar :=
    gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr (hhas_fd x)
  have hu_bar_lip : LipschitzWith C (gradient u_bar) := by
    rw [hgrad_bar]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [dist_eq_norm]
    exact le_of_tendsto (((hg_bar_pt x).sub (hg_bar_pt y)).norm) (Eventually.of_forall fun m ↦ by
      rw [← dist_eq_norm]; exact (hC_lip _ (hu (φ m))).dist_le_mul x y)
  have hu_bar_c1 : ContDiff ℝ 1 u_bar := contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hhas_fd x).differentiableAt, by
      have heq : fderiv ℝ u_bar = (toDual ℝ E) ∘ gradient u_bar :=
        funext fun _ ↦ toDual_gradient.symm
      rw [heq]; exact (toDual ℝ E).continuous.comp hu_bar_lip.continuous⟩
  have hu_bar_zero : u_bar 0 = 0 := tendsto_nhds_unique (hu_bar_pt 0)
    (tendsto_const_nhds.congr fun m ↦
      ((memNormalizedBoundedHessian_iff.mp (hu_mem (φ m))).2.1).symm)
  have hgu_bar_zero : gradient u_bar 0 = 0 := by
    rw [hgrad_bar]
    exact tendsto_nhds_unique (hg_bar_pt 0)
      (tendsto_const_nhds.congr fun m ↦
        ((memNormalizedBoundedHessian_iff.mp (hu_mem (φ m))).2.2).symm)
  have hae_hess : ∀ᵐ x ∂(volume : Measure E), ϱ (hessianMatrix u_bar x) ≤ 1 := by
    let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let ψ : ℕ → ContDiffBump (0 : E) := fun k ↦
      ⟨r k / 2, r k, half_pos (by dsimp [r]; positivity), half_lt_self (by dsimp [r]; positivity)⟩
    have hr_tend : Tendsto (fun k ↦ (ψ k).rOut) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hconv_le : ∀ (k : ℕ) (x : E),
        ϱ (symmProj (((ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          hessianMatrix u_bar) x)) ≤ 1 := fun k x ↦ by
      let ρ := ψ k; let κ := ρ.normed volume
      have hκ_smooth : ContDiff ℝ ∞ κ := contDiff_infty.mpr fun m ↦ ρ.contDiff_normed (n := m)
      have hκ_cs : HasCompactSupport κ := ρ.hasCompactSupport_normed
      let g_k : ℕ → E → ℝ := fun m ↦ κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u (φ m)
      let g_bar : E → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_bar
      have hg_k_le : ∀ m, ϱ (symmProj (hessianMatrix (g_k m) x)) ≤ 1 := fun m ↦ by
        have hg_sm := (conv_bump_grad_hessian hϱ (hu (φ m)) ρ).1
        rw [symmProj_of_isSymm (isSymm_hessianMatrix (hg_sm.of_le (by simp)) x)]
        exact (conv_bump_grad_hessian hϱ (hu (φ m)) ρ).2.2.1 x
      have hhess_tend : ∀ i j : Fin d,
          Tendsto (fun m ↦ hessianMatrix (g_k m) x i j) atTop
            (𝓝 (hessianMatrix g_bar x i j)) := fun i j ↦ by
        rw [hessianMatrix_bump_conv_eq_kernel_deriv ρ hu_bar_c1.continuous x i j]
        have heq_m : (fun m ↦ hessianMatrix (g_k m) x i j) = fun m ↦
            ∫ t : E, (fderiv ℝ (fun z ↦ fderiv ℝ κ z (EuclideanSpace.single i 1)) (x - t)
              (EuclideanSpace.single j 1)) * u (φ m) t ∂volume := funext fun m ↦
          hessianMatrix_bump_conv_eq_kernel_deriv ρ
            (hasBoundedHessianNorm_iff.mp (hu (φ m))).1.continuous x i j
        rw [heq_m]
        let ki : E → ℝ := fun z ↦ fderiv ℝ κ z (EuclideanSpace.single i 1)
        have hki_c1 : ContDiff ℝ 1 ki :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
            (hκ_smooth.fderiv_right (by simp))
        have hki_cs : HasCompactSupport ki :=
          HasCompactSupport.fderiv_apply (𝕜 := ℝ) hκ_cs (EuclideanSpace.single i 1)
        let kij : E → ℝ := fun z ↦ fderiv ℝ ki z (EuclideanSpace.single j 1)
        have hkij_cont : Continuous kij :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
            (hki_c1.continuous_fderiv one_ne_zero)
        have hkij_cs : HasCompactSupport kij :=
          HasCompactSupport.fderiv_apply (𝕜 := ℝ) hki_cs (EuclideanSpace.single j 1)
        let K₀ : Set E := (fun t : E ↦ x - t) ⁻¹' tsupport kij
        have hK₀_comp : IsCompact K₀ := (Homeomorph.subLeft x).isCompact_preimage.mpr hkij_cs
        obtain ⟨M₀, hM₀⟩ := hkij_cs.exists_bound_of_continuous hkij_cont
        refine tendsto_integral_of_dominated_convergence
          (K₀.indicator (fun t ↦ max M₀ 0 * ((C : ℝ) / 2 * ‖t‖ ^ 2)))
          (fun m ↦ ((hkij_cont.comp (continuous_const.sub continuous_id)).mul
            (hasBoundedHessianNorm_iff.mp (hu (φ m))).1.continuous).aestronglyMeasurable)
          (((continuous_const.mul (continuous_const.mul (continuous_norm.pow 2))).continuousOn
            ).integrableOn_compact hK₀_comp |>.integrable_indicator hK₀_comp.measurableSet)
          (fun m ↦ ae_of_all _ fun t ↦ by
            by_cases ht : t ∈ K₀
            · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul ((hM₀ (x - t)).trans (le_max_left M₀ 0)) (hu_abs (φ m) t)
                (abs_nonneg _) (by positivity)
            · change ‖kij (x - t) * u (φ m) t‖ ≤ _
              rw [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, zero_mul,
                norm_zero])
          (ae_of_all _ fun t ↦ tendsto_const_nhds.mul (hu_bar_pt t))
      have hmat_tend : Tendsto (fun m ↦ hessianMatrix (g_k m) x) atTop
          (𝓝 (hessianMatrix g_bar x)) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hhess_tend i j
      rw [← (conv_bump_grad_hessian_aux hu_bar_c1 hu_bar_lip ρ).2.2.2 x]
      exact le_of_tendsto (((convexOn_symmProj_norm hϱ).2.tendsto _).comp hmat_tend)
        (Eventually.of_forall hg_k_le)
    have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) (K := 2) hr_tend
      (Eventually.of_forall fun k ↦ by dsimp [ψ]; linarith)
      (locallyIntegrable_hessianMatrix hu_bar_c1 hu_bar_lip)
    have hae_symm :=
      (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hu_bar_c1 hu_bar_lip)).2.2.2
    filter_upwards [hae_conv, hae_symm] with x htx hxs
    rw [← symmProj_of_isSymm hxs]
    exact le_of_tendsto (((convexOn_symmProj_norm hϱ).2.tendsto _).comp htx)
      (Eventually.of_forall fun k ↦ hconv_le k x)
  have hu_bar_mem : MemNormalizedBoundedHessian ϱ u_bar :=
    memNormalizedBoundedHessian_iff.mpr
      ⟨hasBoundedHessianNorm_iff.mpr ⟨hu_bar_c1, ⟨C, hu_bar_lip⟩, hae_hess⟩,
        hu_bar_zero, hgu_bar_zero⟩
  have heval_tend : Tendsto (fun m ↦ f.eval (u (φ m))) atTop (𝓝 (f.eval u_bar)) :=
    tendsto_eval_of_norm_bound hϱ hadm hbal hgro (fun m ↦ hu_mem (φ m)) hu_bar_mem hu_bar_pt
      (fun x ↦ hgrad_bar ▸ hg_bar_pt x)
  have hI_tend : Tendsto (fun m ↦ f.eval (u (φ m))) atTop (𝓝 I) := by
    have hlow : Tendsto (fun m ↦ I - min (I / 2) (((φ m : ℝ) + 1)⁻¹)) atTop (𝓝 I) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      have hsub := (tendsto_const_nhds (x := I)).sub
        (by simpa [min_eq_right (half_pos hI_pos).le] using
          (tendsto_const_nhds (x := I / 2)).min hinv)
      rwa [sub_zero] at hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun m ↦ (hu_lt (φ m)).le) (fun m ↦ eval_le_hessianDualValueNorm hϱ hadm hbal (hu (φ m)))
  exact ⟨u_bar, hu_bar_mem, tendsto_nhds_unique heval_tend hI_tend⟩

end PrimalAttainment

/-! ### 2. Weak Second-Order Beckmann Duality -/

section WeakDuality

private lemma eval_mollified_tendsto {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedHessianNorm ϱ u) :
    let E := EuclideanSpace ℝ (Fin d)
    let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
      ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, half_lt_self (by positivity)⟩
    let uₙ : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    Tendsto (fun n ↦ f.eval (uₙ n)) atTop (𝓝 (f.eval u)) := by
  intro E ρ uₙ
  have hrm := memNormalizedBoundedHessian_normalizePotential hu
  obtain ⟨_, _, heval⟩ := memXp_and_eval_normalizePotential hϱ hadm hbal hu
  obtain ⟨C, _, hC_lip, hgro⟩ := exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm hϱ
  have hu_c1 := (hasBoundedHessianNorm_iff.mp hu).1
  have hr_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hgrad_un : ∀ n x, gradient (uₙ n) x =
      ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u) x :=
    fun n x ↦ (conv_bump_grad_hessian hϱ hu (ρ n)).2.2.2.1 x
  have hun_norm_mem : ∀ n, MemNormalizedBoundedHessian ϱ (normalizePotential (uₙ n)) := fun n ↦
    (memNormalizedBoundedHessian_normalizePotential (conv_bump_grad_hessian hϱ hu (ρ n)).2.1).1
  have h_eval_n : ∀ n, f.eval (uₙ n) = f.eval (normalizePotential (uₙ n)) := fun n ↦
    (memXp_and_eval_normalizePotential hϱ hadm hbal
      (conv_bump_grad_hessian hϱ hu (ρ n)).2.1).2.2.symm
  have hun_pt : ∀ x, Tendsto (fun n ↦ uₙ n x) atTop (𝓝 (u x)) := fun x ↦
    ContDiffBump.convolution_tendsto_right_of_continuous hr_lim hu_c1.continuous x
  have hgun_pt : ∀ x, Tendsto (fun n ↦ gradient (uₙ n) x) atTop (𝓝 (gradient u x)) := fun x ↦ by
    simp_rw [hgrad_un]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr_lim (hC_lip u hu).continuous x
  let w : E → ℝ := normalizePotential u
  let wₙ : ℕ → E → ℝ := fun n ↦ normalizePotential (uₙ n)
  have hw_pt : ∀ x, Tendsto (fun n ↦ wₙ n x) atTop (𝓝 (w x)) := fun x ↦ by
    dsimp [wₙ, w, normalizePotential]
    have hg0 : Tendsto (fun n ↦ ⟪-gradient (uₙ n) 0, x⟫) atTop (𝓝 ⟪-gradient u 0, x⟫) := by
      have hcomm : ∀ y : E, ⟪y, x⟫ = innerSL ℝ x y := fun y ↦ real_inner_comm x y
      simp_rw [hcomm]
      exact ((innerSL ℝ x).continuous.tendsto (-gradient u 0)).comp (hgun_pt 0).neg
    exact (hun_pt x).add (hg0.add (hun_pt 0).neg)
  have hgw_pt : ∀ x, Tendsto (fun n ↦ gradient (wₙ n) x) atTop (𝓝 (gradient w x)) := fun x ↦ by
    have heq : ∀ n, gradient (wₙ n) x = gradient (uₙ n) x - gradient (uₙ n) 0 := fun n ↦
      (memNormalizedBoundedHessian_normalizePotential
        (conv_bump_grad_hessian hϱ hu (ρ n)).2.1).2 x
    rw [funext heq]; simpa [w, hrm.2 x] using (hgun_pt x).sub (hgun_pt 0)
  have ht := tendsto_eval_of_norm_bound hϱ hadm hbal hgro hun_norm_mem hrm.1 hw_pt hgw_pt
  exact Filter.Tendsto.congr' (Eventually.of_forall fun n ↦ (h_eval_n n).symm) (heval ▸ ht)

private lemma pairMatrix_hessianMatrix_le_goffmanSerrinIntegral {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_c2 : ContDiff ℝ 2 v)
    (hv_bd : ∀ x, ϱ (hessianMatrix v x) ≤ 1) :
    pairMatrix (hessianMatrix v) σ ≤ goffmanSerrinIntegral (symmPolarNorm ϱ) σ := by
  let θ := matrixControlMeasure σ
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := hϱ.equiv_frobenius
  have hH_le : ∀ x, ‖hessianMatrix v x‖ ≤ c₁⁻¹ := fun x ↦
    frobenius_norm_le_inv hc₁ (fun A hA ↦ (hbd A hA).1) (isSymm_hessianMatrix hv_c2 x) (hv_bd x)
  have hζ_int : ∀ i j : Fin d,
      Integrable (fun x ↦ hessianMatrix v x i j) (σ.matrixEntry i j).totalVariation :=
    fun i j ↦ (integrable_const c₁⁻¹).mono'
      (continuous_hessianMatrix_apply hv_c2 i j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_frobenius_norm _ i j).trans (hH_le x))
  have hζ_mul : ∀ i j : Fin d,
      Integrable (fun x ↦ hessianMatrix v x i j * matrixRNDeriv σ θ x i j) θ := fun i j ↦
    ((integrable_matrixRNDeriv_apply σ θ i j).norm.const_mul c₁⁻¹).mono'
      ((continuous_hessianMatrix_apply hv_c2 i j).aestronglyMeasurable.mul
        (integrable_matrixRNDeriv_apply σ θ i j).aestronglyMeasurable)
      (ae_of_all θ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (hessianMatrix v x i j)]
        calc ‖hessianMatrix v x i j‖ * |matrixRNDeriv σ θ x i j|
            ≤ c₁⁻¹ * |matrixRNDeriv σ θ x i j| := mul_le_mul_of_nonneg_right
              ((Matrix.norm_apply_le_frobenius_norm _ i j).trans (hH_le x)) (abs_nonneg _)
          _ = c₁⁻¹ * ‖matrixRNDeriv σ θ x i j‖ := by rw [Real.norm_eq_abs])
  rw [pairMatrix_eq_integral_matrixInner hσ
      (matrixEntry_absolutelyContinuous_matrixControlMeasure σ) hζ_int hζ_mul,
    goffmanSerrinIntegral_def]
  have hInt_inn :
      Integrable (fun x ↦ matrixInner (hessianMatrix v x) (matrixRNDeriv σ θ x)) θ := by
    have heq : (fun x ↦ matrixInner (hessianMatrix v x) (matrixRNDeriv σ θ x)) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, hessianMatrix v x i j * matrixRNDeriv σ θ x i j :=
      funext fun x ↦ by
        simp only [matrixInner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.transpose_apply]; exact Finset.sum_comm
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hζ_mul i j
  have hInt_gs : Integrable (fun x ↦ symmPolarNorm ϱ (matrixRNDeriv σ θ x)) θ :=
    integrable_comp_matrixRNDeriv hϱ.symmPolarNorm.continuousOn
      (fun c hc A hA ↦ by rw [hϱ.symmPolarNorm.map_smul c hA, abs_of_nonneg hc]) σ θ
  refine integral_mono hInt_inn hInt_gs fun x ↦ ?_
  rw [matrixInner_of_isSymm (isSymm_hessianMatrix hv_c2 x)]
  calc (hessianMatrix v x * matrixRNDeriv σ θ x).trace
      ≤ ϱ (hessianMatrix v x) * symmPolarNorm ϱ (matrixRNDeriv σ θ x) :=
        hϱ.trace_mul_le_mul_symmPolarNorm (isSymm_hessianMatrix hv_c2 x) _
    _ ≤ 1 * symmPolarNorm ϱ (matrixRNDeriv σ θ x) :=
        mul_le_mul_of_nonneg_right (hv_bd x)
          (hϱ.symmPolarNorm.nonneg (isSymm_matrixRNDeriv σ θ x))
    _ = symmPolarNorm ϱ (matrixRNDeriv σ θ x) := one_mul _

/-- **Weak second-order Beckmann duality (pointwise inequality)**: for any admissible balanced load
`f`, any $u$ with `HasBoundedHessianNorm ϱ u`, and any `σ` with `HasDiv2 σ f`,
$\langle u, f \rangle \le \int \varrho^0(\sigma)$. -/
theorem eval_le_goffmanSerrinIntegral {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedHessianNorm ϱ u)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hdiv : HasDiv2 σ f) :
    f.eval u ≤ goffmanSerrinIntegral (symmPolarNorm ϱ) σ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C, _, hC_lip, _⟩ := exists_uniform_lipschitz_and_growth_of_isSymmMatrixNorm hϱ
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, half_lt_self (by positivity)⟩
  let uₙ : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  refine le_of_tendsto (eval_mollified_tendsto hϱ hadm hbal hu) (Eventually.of_forall fun n ↦ ?_)
  have hcb := conv_bump_grad_hessian hϱ hu (ρ n)
  have huc2 : ContDiff ℝ 2 (uₙ n) := hcb.1.of_le (by simp)
  rw [← integration_by_parts_Rd hadm hbal hdiv huc2 (hC_lip (uₙ n) hcb.2.1)]
  exact pairMatrix_hessianMatrix_le_goffmanSerrinIntegral hϱ
    (hasDiv2_iff.mp hdiv).1 huc2 hcb.2.2.1

/-- **Weak second-order Beckmann duality**: for any admissible balanced load `f` and symmetric
matrix norm `ϱ`, $\mathcal{I}_\varrho(f) \le \mathcal{I}'_\varrho(f)$ provided at least one
matrix measure satisfies $\mathrm{div}^2 \sigma = f$. -/
theorem hessianDualValueNorm_le_beckmannValueNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) (hex : ∃ σ, HasDiv2 σ f) :
    hessianDualValueNorm ϱ f ≤ beckmannValueNorm ϱ f := by
  obtain ⟨σ₀, hσ₀⟩ := hex
  rw [hessianDualValueNorm_def, beckmannValueNorm_def]
  refine csSup_le ⟨(0 : ℝ), ⟨fun _ ↦ 0, hasBoundedHessianNorm_zero hϱ, (eval_zero_load f).symm⟩⟩
    fun r ⟨u, hu, hr⟩ ↦ le_csInf ⟨_, σ₀, hσ₀, rfl⟩ fun s ⟨σ, hdiv, hs⟩ ↦ ?_
  rw [hr, hs]; exact eval_le_goffmanSerrinIntegral hϱ hadm hbal hu hdiv

end WeakDuality

end Papers.arxiv_2412_00516
