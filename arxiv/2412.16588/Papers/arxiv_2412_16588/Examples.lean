module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Galerkin
public import PaperLib.LinearAlgebra.Eigenspace.Defective
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2412_16588.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_16588.Koopman

/-!
# Section 5: Analytical Koopman Eigenfunctions and Numerical Examples

Formalizes Section 5 (§§5.1–5.4, `main_122024.tex:787-1051`) of `arXiv:2412.16588` under
standard Lean axioms:

* §5.1 First Analytical Example (`L811-869`): planar system with equilibrium `0`, eigenvalues
  `-1` and `3`, closed-form Koopman eigenfunctions, linear-nonlinear PDE decompositions, and strict
  positive definiteness of the 2D anisotropic Gaussian kernels.
* §5.2 Second Analytical Example (`L873-925`): globally smooth rational-trigonometric planar system
  with denominator `≥ 1`, eigenvalues `-1` and `5/2`, closed-form eigenfunctions, linear-nonlinear
  decompositions, and anisotropic Gaussian kernels.
* §5.3 Duffing Oscillator (`L929-957`): unforced damped Duffing oscillator (`δ = 1/2, β = -1,
  α = 1`), classification of all three equilibria `0, (±1, 0)`, exact eigenvalues at `0`, stability
  (`Re(z) = -1/4 < 0`) at `(±1, 0)`, and 2D Gaussian kernel.
* §5.4 Three-Dimensional Gradient System (`L1005-1051`): positive definiteness of `P`, coercivity
  and antipodal symmetry of `V`, hyperbolicity of `0` via intermediate-value root isolation of the
  cubic characteristic polynomial, 3D Gaussian kernel, and formal proofs of the §5.4 numerical
  discrepancies.

## Main declarations

* `Papers.arxiv_2412_16588.ex1Field`, `Papers.arxiv_2412_16588.ex1Phi1`,
  `Papers.arxiv_2412_16588.ex1Phi2`, `Papers.arxiv_2412_16588.ex1Field_hyperbolic`
* `Papers.arxiv_2412_16588.ex2Field`, `Papers.arxiv_2412_16588.ex2Phi1`,
  `Papers.arxiv_2412_16588.ex2Phi2`, `Papers.arxiv_2412_16588.ex2Field_hyperbolic`
* `Papers.arxiv_2412_16588.duffingField`, `Papers.arxiv_2412_16588.duffingField_eq_zero_iff`,
  `Papers.arxiv_2412_16588.duffingField_hyperbolic_zero`,
  `Papers.arxiv_2412_16588.duffingField_stable_pm_one`
* `Papers.arxiv_2412_16588.grad3DP`, `Papers.arxiv_2412_16588.grad3DV`,
  `Papers.arxiv_2412_16588.grad3DField`,
  `Papers.arxiv_2412_16588.grad3DField_hyperbolic_zero`,
  `Papers.arxiv_2412_16588.grad3D_claimed_neg_eigs_not_roots`,
  `Papers.arxiv_2412_16588.grad3D_claimed_minima_discrepancy`

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §5.1 First Analytical Example, `L811-869`
  * §5.2 Second Analytical Example, `L873-925`
  * §5.3 The Duffing Oscillator, `L929-957`
  * §5.4 A Three Dimensional Gradient System, `L1005-1051`

## Formalization Notes

Two numerical discrepancies in §5.4 (`main_122024.tex:1034`) are proved formally:
1. The claimed negative eigenvalues `-0.29` and `-0.81` of `Df(0)` are not roots of its exact
   characteristic polynomial `X^3 - (13/5) X^2 - (191/50) X - 483/500`, whose true negative roots
   lie in `(-0.76, -0.75)` and `(-0.35, -0.34)` (with positive root in `(3.70, 3.71)`).
2. The second claimed minimum `(-0.90, 0.73, 0.14)` is not `-(0.90, -0.73, 0.14)`, has strictly
   smaller potential at `(0.90, -0.73, -0.14)` than at `(0.90, -0.73, 0.14)`, and `∇V` is
   nonzero at both claimed points.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open InnerProductSpace PaperLib Polynomial
open scoped ContDiff RealInnerProductSpace

section PrivateHelpers

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev p₂ (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
private abbrev p₃ (i : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i

private def lin2 (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![a₀₀ • p₂ 0 + a₀₁ • p₂ 1, a₁₀ • p₂ 0 + a₁₁ • p₂ 1])

private lemma lin2_apply (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) (v : Plane) :
    lin2 a₀₀ a₀₁ a₁₀ a₁₁ v =
      WithLp.toLp 2 ![a₀₀ * v 0 + a₀₁ * v 1, a₁₀ * v 0 + a₁₁ * v 1] := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [lin2, smul_eq_mul]

private lemma X_sub_C_mul_X_sub_C (r₁ r₂ : ℝ) :
    (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
  simp only [map_add, map_mul]; ring

private lemma charpoly_lin2 (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) :
    ((lin2 a₀₀ a₀₁ a₁₀ a₁₁ : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly =
      X ^ 2 - C (a₀₀ + a₁₁) * X + C (a₀₀ * a₁₁ - a₀₁ * a₁₀) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hchar : ((lin2 a₀₀ a₀₁ a₁₀ a₁₁ : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly =
      (LinearMap.toMatrix b b
        ((lin2 a₀₀ a₀₁ a₁₀ a₁₁ : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane)).charpoly :=
    (LinearMap.charpoly_toMatrix _ b).symm
  have hmat : LinearMap.toMatrix b b
      ((lin2 a₀₀ a₀₁ a₁₀ a₁₁ : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane) =
      Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] := by
    ext i j; rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [b, lin2_apply]
  rw [hchar, hmat, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub, map_add, map_mul,
    map_sub]
  ring

private lemma toLp_fin2_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    WithLp.toLp 2 ![a, b] ≠ 0 := by
  intro hz; rcases h with ha | hb
  · exact ha (by simpa using congrArg (fun v : Plane ↦ v 0) hz)
  · exact hb (by simpa using congrArg (fun v : Plane ↦ v 1) hz)

private lemma isLeftEigenvector_lin2 {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ} {w : Plane} {lam : ℝ}
    (hw : w ≠ 0) (h₀ : w 0 * a₀₀ + w 1 * a₁₀ = lam * w 0)
    (h₁ : w 0 * a₀₁ + w 1 * a₁₁ = lam * w 1) :
    IsLeftEigenvector (lin2 a₀₀ a₀₁ a₁₀ a₁₁) w lam := by
  rw [isLeftEigenvector_iff]; refine ⟨hw, fun v ↦ ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, lin2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [congrArg (· * v 0) h₀, congrArg (· * v 1) h₁]

private def lin3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Space3 →L[ℝ] Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ M i 0 • p₃ 0 + M i 1 • p₃ 1 + M i 2 • p₃ 2)

private lemma lin3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Space3) (i : Fin 3) :
    lin3 M v i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  simp [lin3, smul_eq_mul]

private lemma charpoly_lin3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ((lin3 M : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3).charpoly = M.charpoly := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hchar : ((lin3 M : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3).charpoly =
      (LinearMap.toMatrix b b
        ((lin3 M : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3)).charpoly :=
    (LinearMap.charpoly_toMatrix _ b).symm
  have hmat : LinearMap.toMatrix b b
      ((lin3 M : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3) = M := by
    ext i j; rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [b, lin3_apply]
  rw [hchar, hmat]

private lemma charpoly_mat3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
        C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  have hdiag : ∀ i j : Fin 3,
      M.charmatrix i j = if i = j then X - C (M i j) else -C (M i j) := fun i j ↦ by
    by_cases h : i = j <;> simp [h]
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [hdiag, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_add, map_sub, map_mul]
  ring

private lemma rootMultiplicity_quad_left {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
    ((X - C r₁) * (X - C r₂)).rootMultiplicity r₁ = 1 := by
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
  simp [hne]

private lemma rootMultiplicity_quad_right {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
    ((X - C r₁) * (X - C r₂)).rootMultiplicity r₂ = 1 := by
  rw [mul_comm]; exact rootMultiplicity_quad_left hne.symm

private lemma isHyperbolic_of_charpoly_quad_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module.Finite ℝ E] {f : E → E} {xₑ : E}
    (hf0 : f xₑ = 0) (hdiff : DifferentiableAt ℝ f xₑ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hchar : ((linearPart f xₑ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly =
      (X - C r₁) * (X - C r₂)) :
    IsHyperbolicEquilibrium f xₑ := by
  rw [isHyperbolicEquilibrium_iff]; refine ⟨hf0, hdiff, fun z hz ↦ ?_⟩
  rw [← linearPart_def, hchar] at hz
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero,
    sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> simp [hr₁, hr₂]

private lemma ivt_root_Ioo (p : ℝ[X]) (a b : ℝ) (hab : a ≤ b)
    (hsign : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have hcont : ContinuousOn (fun x ↦ p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hmem, hr⟩ := intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
    dsimp only at hr
    refine ⟨r, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hr⟩
    · intro h; rw [h] at ha; exact lt_irrefl 0 (hr ▸ ha)
    · intro h; rw [← h] at hb; exact lt_irrefl 0 (hr ▸ hb)
  · obtain ⟨r, hmem, hr⟩ := intermediate_value_Icc' hab hcont ⟨hb.le, ha.le⟩
    dsimp only at hr
    refine ⟨r, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hr⟩
    · intro h; rw [h] at ha; exact lt_irrefl 0 (hr ▸ ha)
    · intro h; rw [← h] at hb; exact lt_irrefl 0 (hr ▸ hb)

private lemma contDiff_plane_of_coords {f₀ f₁ : Plane → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) :
    ContDiff ℝ ⊤ (fun x : Plane ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> assumption

private lemma contDiff_space3_of_coords {f₀ f₁ f₂ : Space3 → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun x : Space3 ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> assumption

private lemma hasFDerivAt_lin2_plane {f₀ f₁ : Plane → ℝ} {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ} {x : Plane}
    (h₀ : HasFDerivAt f₀ (a₀₀ • p₂ 0 + a₀₁ • p₂ 1) x)
    (h₁ : HasFDerivAt f₁ (a₁₀ • p₂ 0 + a₁₁ • p₂ 1) x) :
    HasFDerivAt (fun y : Plane ↦ WithLp.toLp 2 ![f₀ y, f₁ y]) (lin2 a₀₀ a₀₁ a₁₀ a₁₁) x := by
  have hpi : HasFDerivAt (fun y : Plane ↦ ![f₀ y, f₁ y])
      (ContinuousLinearMap.pi ![a₀₀ • p₂ 0 + a₀₁ • p₂ 1, a₁₀ • p₂ 0 + a₁₁ • p₂ 1]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi

private lemma hasFDerivAt_lin3_space3 {f₀ f₁ f₂ : Space3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    {x : Space3}
    (h₀ : HasFDerivAt f₀ (M 0 0 • p₃ 0 + M 0 1 • p₃ 1 + M 0 2 • p₃ 2) x)
    (h₁ : HasFDerivAt f₁ (M 1 0 • p₃ 0 + M 1 1 • p₃ 1 + M 1 2 • p₃ 2) x)
    (h₂ : HasFDerivAt f₂ (M 2 0 • p₃ 0 + M 2 1 • p₃ 1 + M 2 2 • p₃ 2) x) :
    HasFDerivAt (fun y : Space3 ↦ WithLp.toLp 2 ![f₀ y, f₁ y, f₂ y]) (lin3 M) x := by
  have hpi : HasFDerivAt (fun y : Space3 ↦ ![f₀ y, f₁ y, f₂ y])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ M i 0 • p₃ 0 + M i 1 • p₃ 1 + M i 2 • p₃ 2) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp x hpi

private lemma hfd_mul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    HasFDerivAt (fun x ↦ u x * v x) (0 : E →L[ℝ] ℝ) 0 := by
  refine (hu.hasFDerivAt.mul hv.hasFDerivAt).congr_fderiv ?_; ext w; simp [hu0, hv0]

private lemma hfd_pow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : DifferentiableAt ℝ u 0) (hu0 : u 0 = 0) {k : ℕ} (hk : 2 ≤ k) :
    HasFDerivAt (fun x ↦ u x ^ k) (0 : E →L[ℝ] ℝ) 0 := by
  have heq : (fun x ↦ u x ^ k) = fun x ↦ u x * u x ^ (k - 1) := by
    funext x; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [heq]; exact hfd_mul_zero hu (hu.pow (k - 1)) hu0 (by rw [hu0, zero_pow (by omega)])

private lemma hfd_add_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) 0)
    (hv : HasFDerivAt v (0 : E →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun x ↦ u x + v x) (0 : E →L[ℝ] ℝ) 0 := by
  refine (hu.add hv).congr_fderiv ?_; ext w; simp

private lemma hfd_sub_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) 0)
    (hv : HasFDerivAt v (0 : E →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun x ↦ u x - v x) (0 : E →L[ℝ] ℝ) 0 := by
  refine (hu.sub hv).congr_fderiv ?_; ext w; simp

private lemma hfd_cmul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {u : E → ℝ} (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun x ↦ c * u x) (0 : E →L[ℝ] ℝ) 0 := by
  refine (hu.const_mul c).congr_fderiv ?_; ext w; simp

private lemma hfd_plane_lin_add (f : Plane → ℝ) {r : Plane → ℝ} (a b : ℝ)
    (hr : HasFDerivAt r (0 : Plane →L[ℝ] ℝ) 0) (heq : ∀ x, f x = a * x 0 + b * x 1 + r x) :
    HasFDerivAt f (a • p₂ 0 + b • p₂ 1) 0 := by
  refine ((((p₂ 0).hasFDerivAt.const_mul a).add ((p₂ 1).hasFDerivAt.const_mul b)).add
    hr).congr_fderiv (by ext v; simp) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [heq])

private lemma hfd_space3_lin_add (f : Space3 → ℝ) {r : Space3 → ℝ} (a b c : ℝ)
    (hr : HasFDerivAt r (0 : Space3 →L[ℝ] ℝ) 0)
    (heq : ∀ x, f x = a * x 0 + b * x 1 + c * x 2 + r x) :
    HasFDerivAt f (a • p₃ 0 + b • p₃ 1 + c • p₃ 2) 0 := by
  refine (((((p₃ 0).hasFDerivAt.const_mul a).add ((p₃ 1).hasFDerivAt.const_mul b)).add
    ((p₃ 2).hasFDerivAt.const_mul c)).add hr).congr_fderiv (by ext v; simp)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [heq])

private lemma hfd_div_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : E → ℝ} {Ln : E →L[ℝ] ℝ} (hn : HasFDerivAt n Ln 0)
    (hd : DifferentiableAt ℝ d 0) (hn0 : n 0 = 0) (d0 : ℝ) (hd0_eq : d 0 = d0)
    (hd0_ne : d0 ≠ 0) :
    HasFDerivAt (fun x ↦ n x / d x) (d0⁻¹ • Ln) 0 := by
  have hd0 : d 0 ≠ 0 := hd0_eq ▸ hd0_ne
  have hinv := (hasFDerivAt_inv' hd0).comp (0 : E) hd.hasFDerivAt
  refine ((hn.mul hinv).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
  ext v; simp [hn0, hd0_eq]

private lemma hasFDerivAt_sin_proj1 (x : Plane) :
    HasFDerivAt (fun y : Plane ↦ Real.sin (y 1)) (Real.cos (x 1) • p₂ 1) x :=
  ((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (p₂ 1).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasGradientAt_fin2 {f : Plane → ℝ} {x : Plane} {c₀ c₁ : ℝ}
    (hf : HasFDerivAt f (c₀ • p₂ 0 + c₁ • p₂ 1) x) :
    HasGradientAt f (WithLp.toLp 2 ![c₀, c₁]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (by
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)

private lemma hasGradientAt_fin3 {f : Space3 → ℝ} {x : Space3} {c₀ c₁ c₂ : ℝ}
    (hf : HasFDerivAt f (c₀ • p₃ 0 + c₁ • p₃ 1 + c₂ • p₃ 2) x) :
    HasGradientAt f (WithLp.toLp 2 ![c₀, c₁, c₂]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (by
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring)

private lemma eigenDecomp_of_pde_plane {f : Plane → Plane} {φ h d₀ d₁ : Plane → ℝ}
    {w : Plane} {lam : ℝ} (hw : IsLeftEigenvector (linearPart f 0) w lam)
    (hh0 : h 0 = 0) (hd : ∀ x : Plane, HasFDerivAt h (d₀ x • p₂ 0 + d₁ x • p₂ 1) x)
    (hd0₀ : d₀ 0 = 0) (hd1₀ : d₁ 0 = 0) (hsplit : ∀ x, φ x = ⟪w, x⟫_ℝ + h x)
    (hpde : ∀ x, Dynamics.koopmanLieDeriv f φ x = lam * φ x) :
    h 0 = 0 ∧ gradient h 0 = 0 ∧ (∀ x, φ x = ⟪w, x⟫_ℝ + h x) ∧
      ∀ x, koopmanDiffOp f lam h x = -⟪w, nonlinearPart f 0 x⟫_ℝ := by
  have hg0 : gradient h 0 = 0 := by
    rw [(hasGradientAt_fin2 (hd 0)).gradient]
    apply PiLp.ext; intro i; fin_cases i <;> simp [hd0₀, hd1₀]
  refine ⟨hh0, hg0, hsplit, fun x ↦ ?_⟩
  have hiff := eigenDecomp_pde_iff_zero hw (hd x).differentiableAt (x := x)
  have hfun : (fun y ↦ ⟪w, y⟫_ℝ + h y) = φ := funext fun y ↦ (hsplit y).symm
  rw [hfun, ← hsplit x] at hiff
  exact hiff.mp (hpde x)

private lemma isStrictlyPosDef_aniso2D {lam beta₁ beta₂ : ℝ}
    (hlam : 0 < lam) (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    Matrix.IsStrictlyPosDef (fun x y : Plane ↦
      ProbabilityTheory.anisoSquaredExpKernel lam beta₁ beta₂ (x 0, x 1) (y 0, y 1)) := by
  have hinj : Function.Injective (fun x : Plane ↦ (x 0, x 1)) := by
    intro x y hxy; apply PiLp.ext; intro i; fin_cases i
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  exact (ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel
    (V₁ := ℝ) (V₂ := ℝ) hlam hβ₁ hβ₂).comp_injective hinj

end PrivateHelpers

/-! ### Section 5.1: First Analytical Example (`main_122024.tex:811-869`) -/

section Section5_1

/-- Vector field of §5.1 (`main_122024.tex:816-820`) with eigenvalues `λ₁ = -1` and `λ₂ = 3`. -/
def ex1Field (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-2 * 3 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
        (-1) * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5),
      2 * (-1) * (x 0 - x 1 ^ 2) ^ 2 -
        3 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)]

/-- Unfolding lemma for `ex1Field`. -/
theorem ex1Field_def :
    ex1Field = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2
        ![-2 * 3 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
            (-1) * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5),
          2 * (-1) * (x 0 - x 1 ^ 2) ^ 2 -
            3 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)] := by rfl

/-- First analytical Koopman eigenfunction `φ_{λ₁}(x) = x₁ - x₂²` (`λ₁ = -1`). -/
def ex1Phi1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 - x 1 ^ 2

/-- Unfolding lemma for `ex1Phi1`. -/
theorem ex1Phi1_def : ex1Phi1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1 ^ 2 := by rfl

/-- Evaluation formula for `ex1Phi1`. -/
@[simp, grind =]
theorem ex1Phi1_apply (x : EuclideanSpace ℝ (Fin 2)) : ex1Phi1 x = x 0 - x 1 ^ 2 := by rfl

/-- Second analytical Koopman eigenfunction `φ_{λ₂}(x) = -x₁² + x₂ + 2 x₁ x₂² - x₂⁴`
(`λ₂ = 3`). -/
def ex1Phi2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x 0 ^ 2 + x 1 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4

/-- Unfolding lemma for `ex1Phi2`. -/
theorem ex1Phi2_def :
    ex1Phi2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -x 0 ^ 2 + x 1 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4 := by rfl

/-- Evaluation formula for `ex1Phi2`. -/
@[simp, grind =]
theorem ex1Phi2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Phi2 x = -x 0 ^ 2 + x 1 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4 := by rfl

/-- Nonlinear remainder `h₁(x) = -x₂²` in `φ_{λ₁}(x) = x₁ + h₁(x)`. -/
def ex1H1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 1 ^ 2

/-- Unfolding lemma for `ex1H1`. -/
theorem ex1H1_def : ex1H1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1 ^ 2 := by rfl

/-- Evaluation formula for `ex1H1`. -/
@[simp, grind =]
theorem ex1H1_apply (x : EuclideanSpace ℝ (Fin 2)) : ex1H1 x = -x 1 ^ 2 := by rfl

/-- Nonlinear remainder `h₂(x) = -x₁² + 2 x₁ x₂² - x₂⁴` in `φ_{λ₂}(x) = x₂ + h₂(x)`. -/
def ex1H2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 0 ^ 2 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4

/-- Unfolding lemma for `ex1H2`. -/
theorem ex1H2_def :
    ex1H2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 ^ 2 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4 := by rfl

/-- Evaluation formula for `ex1H2`. -/
@[simp, grind =]
theorem ex1H2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1H2 x = -x 0 ^ 2 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4 := by rfl

/-- Smoothness (`C^∞`) of `ex1Field` on `ℝ²`. -/
theorem ex1Field_contDiff : ContDiff ℝ ⊤ ex1Field := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 0) := (p₂ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 1) := (p₂ 1).contDiff
  rw [ex1Field_def]; refine contDiff_plane_of_coords ?_ ?_ <;> fun_prop

/-- The origin is an equilibrium of `ex1Field`. -/
theorem ex1Field_zero : ex1Field 0 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [ex1Field]

private lemma ex1Field_hasFDerivAt_zero : HasFDerivAt ex1Field (lin2 (-1) 0 0 3) 0 := by
  have hp0 : DifferentiableAt ℝ (fun x : Plane ↦ x 0) 0 := (p₂ 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun x : Plane ↦ x 1) 0 := (p₂ 1).differentiableAt
  have hr0 : HasFDerivAt (fun x : Plane ↦
      x 1 * (-6 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) -
        (4 * x 0 ^ 2 - x 1 - 8 * x 0 * x 1 ^ 2 + 4 * x 1 ^ 4))) (0 : Plane →L[ℝ] ℝ) 0 :=
    hfd_mul_zero hp1 (by fun_prop) rfl (by simp)
  have hc0 := hfd_plane_lin_add (fun x : Plane ↦ ex1Field x 0) (-1) 0 hr0 fun x ↦ by
    simp only [ex1Field, Matrix.cons_val_zero]; ring
  have hr1 : HasFDerivAt (fun x : Plane ↦ -5 * (x 0 - x 1 ^ 2) ^ 2) (0 : Plane →L[ℝ] ℝ) 0 :=
    hfd_cmul_zero (-5) (hfd_pow_zero (by fun_prop) (by simp) (by decide))
  have hc1 := hfd_plane_lin_add (fun x : Plane ↦ ex1Field x 1) 0 3 hr1 fun x ↦ by
    simp only [ex1Field, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  exact (hasFDerivAt_lin2_plane hc0 hc1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by apply PiLp.ext; intro i; fin_cases i <;> rfl)

/-- Explicit diagonal Jacobian `linearPart ex1Field 0 = diag (-1, 3)` (`main_122024.tex:823`). -/
theorem ex1Field_linearPart_zero (v : EuclideanSpace ℝ (Fin 2)) :
    linearPart ex1Field 0 v = WithLp.toLp 2 ![-v 0, 3 * v 1] := by
  rw [linearPart_apply, ex1Field_hasFDerivAt_zero.fderiv, lin2_apply]
  apply PiLp.ext; intro i; fin_cases i <;> simp

/-- Characteristic polynomial of `linearPart ex1Field 0` is `(X + 1)(X - 3)`. -/
theorem ex1Field_charpoly_zero :
    ((linearPart ex1Field 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (X - C (-1 : ℝ)) * (X - C (3 : ℝ)) := by
  rw [linearPart_def, ex1Field_hasFDerivAt_zero.fderiv, charpoly_lin2, X_sub_C_mul_X_sub_C]
  norm_num

/-- The origin is a hyperbolic equilibrium of `ex1Field`. -/
theorem ex1Field_hyperbolic : IsHyperbolicEquilibrium ex1Field 0 :=
  isHyperbolic_of_charpoly_quad_real ex1Field_zero ex1Field_hasFDerivAt_zero.differentiableAt
    (by norm_num) (by norm_num) ex1Field_charpoly_zero

/-- `-1` is a simple real eigenvalue of `linearPart ex1Field 0`. -/
theorem ex1Field_simpleEig_neg_one :
    Module.End.IsSimpleEigenvalue (linearPart ex1Field 0).toLinearMap (-1) := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart ex1Field 0 : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity
    (-1) = 1
  rw [ex1Field_charpoly_zero]
  exact rootMultiplicity_quad_left (by norm_num)

/-- `3` is a simple real eigenvalue of `linearPart ex1Field 0`. -/
theorem ex1Field_simpleEig_three :
    Module.End.IsSimpleEigenvalue (linearPart ex1Field 0).toLinearMap 3 := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart ex1Field 0 : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity
    3 = 1
  rw [ex1Field_charpoly_zero]
  exact rootMultiplicity_quad_right (by norm_num)

/-- `(1, 0)` is a left eigenvector of `linearPart ex1Field 0` for eigenvalue `-1`. -/
theorem ex1Field_leftEig_one :
    IsLeftEigenvector (linearPart ex1Field 0) (WithLp.toLp 2 ![1, 0]) (-1) := by
  rw [linearPart_def, ex1Field_hasFDerivAt_zero.fderiv]
  exact isLeftEigenvector_lin2 (toLp_fin2_ne_zero (Or.inl one_ne_zero)) (by simp) (by simp)

/-- `(0, 1)` is a left eigenvector of `linearPart ex1Field 0` for eigenvalue `3`. -/
theorem ex1Field_leftEig_two :
    IsLeftEigenvector (linearPart ex1Field 0) (WithLp.toLp 2 ![0, 1]) 3 := by
  rw [linearPart_def, ex1Field_hasFDerivAt_zero.fderiv]
  exact isLeftEigenvector_lin2 (toLp_fin2_ne_zero (Or.inr one_ne_zero)) (by simp) (by simp)

private lemma ex1Phi1_hasFDerivAt (x : Plane) :
    HasFDerivAt ex1Phi1 ((1 : ℝ) • p₂ 0 + (-2 * x 1) • p₂ 1) x := by
  refine ((p₂ 0).hasFDerivAt.sub ((p₂ 1).hasFDerivAt.pow 2)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma ex1Phi2_hasFDerivAt (x : Plane) :
    HasFDerivAt ex1Phi2
      ((-2 * x 0 + 2 * x 1 ^ 2) • p₂ 0 + (1 + 4 * x 0 * x 1 - 4 * x 1 ^ 3) • p₂ 1) x := by
  have hp0 := (p₂ 0).hasFDerivAt (x := x)
  have hp1 := (p₂ 1).hasFDerivAt (x := x)
  refine (((((hp0.pow 2).neg).add hp1).add ((hp0.const_mul 2).mul (hp1.pow 2))).sub
    (hp1.pow 4)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

/-- `ex1Phi1` satisfies the Koopman generator eigenfunction PDE with eigenvalue `-1` globally. -/
theorem ex1Phi1_koopmanLieDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.koopmanLieDeriv ex1Field ex1Phi1 x = (-1) * ex1Phi1 x := by
  rw [Dynamics.koopmanLieDeriv_apply, (ex1Phi1_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, ex1Field,
    Matrix.cons_val_zero, Matrix.cons_val_one, ex1Phi1_apply]
  ring

/-- `ex1Phi2` satisfies the Koopman generator eigenfunction PDE with eigenvalue `3` globally. -/
theorem ex1Phi2_koopmanLieDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.koopmanLieDeriv ex1Field ex1Phi2 x = 3 * ex1Phi2 x := by
  rw [Dynamics.koopmanLieDeriv_apply, (ex1Phi2_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, ex1Field,
    Matrix.cons_val_zero, Matrix.cons_val_one, ex1Phi2_apply]
  ring

/-- Linear-nonlinear decomposition of `ex1H1` (`h₁(0) = 0`, `∇h₁(0) = 0`, `φ₁ = ⟪(1, 0), ·⟫ + h₁`,
and `koopmanDiffOp ex1Field (-1) ex1H1 x = -⟪(1, 0), G(x)⟫`). -/
theorem ex1H1_decomp :
    ex1H1 0 = 0 ∧ gradient ex1H1 0 = 0 ∧
      (∀ x, ex1Phi1 x = ⟪WithLp.toLp 2 ![1, 0], x⟫_ℝ + ex1H1 x) ∧
      (∀ x, koopmanDiffOp ex1Field (-1) ex1H1 x =
        -⟪WithLp.toLp 2 ![1, 0], nonlinearPart ex1Field 0 x⟫_ℝ) := by
  have hd : ∀ x : Plane, HasFDerivAt ex1H1 ((0 : ℝ) • p₂ 0 + (-2 * x 1) • p₂ 1) x := fun x ↦ by
    refine (((p₂ 1).hasFDerivAt (x := x)).pow 2).neg.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  refine eigenDecomp_of_pde_plane ex1Field_leftEig_one (by simp) hd rfl (by simp) (fun x ↦ ?_)
    ex1Phi1_koopmanLieDeriv
  simp [PiLp.inner_apply, Fin.sum_univ_two, ex1Phi1_apply, ex1H1_apply]; ring

/-- Linear-nonlinear decomposition of `ex1H2` (`h₂(0) = 0`, `∇h₂(0) = 0`, `φ₂ = ⟪(0, 1), ·⟫ + h₂`,
and `koopmanDiffOp ex1Field 3 ex1H2 x = -⟪(0, 1), G(x)⟫`). -/
theorem ex1H2_decomp :
    ex1H2 0 = 0 ∧ gradient ex1H2 0 = 0 ∧
      (∀ x, ex1Phi2 x = ⟪WithLp.toLp 2 ![0, 1], x⟫_ℝ + ex1H2 x) ∧
      (∀ x, koopmanDiffOp ex1Field 3 ex1H2 x =
        -⟪WithLp.toLp 2 ![0, 1], nonlinearPart ex1Field 0 x⟫_ℝ) := by
  have hd : ∀ x : Plane, HasFDerivAt ex1H2
      ((-2 * x 0 + 2 * x 1 ^ 2) • p₂ 0 + (4 * x 0 * x 1 - 4 * x 1 ^ 3) • p₂ 1) x := fun x ↦ by
    have hp0 := (p₂ 0).hasFDerivAt (x := x)
    have hp1 := (p₂ 1).hasFDerivAt (x := x)
    refine (((hp0.pow 2).neg.add ((hp0.const_mul 2).mul (hp1.pow 2))).sub
      (hp1.pow 4)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  refine eigenDecomp_of_pde_plane ex1Field_leftEig_two (by simp) hd (by simp) (by simp)
    (fun x ↦ ?_) ex1Phi2_koopmanLieDeriv
  simp [PiLp.inner_apply, Fin.sum_univ_two, ex1Phi2_apply, ex1H2_apply]; ring

/-- Strict positive definiteness of the §5.1 2D anisotropic Gaussian kernels on `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)` for `(σ₁, σ₂) = (2, 2)` and `(2, 3)` (`main_122024.tex:832-834`). -/
theorem ex1Kernels_strictlyPosDef :
    Matrix.IsStrictlyPosDef (ProbabilityTheory.anisoSquaredExpKernel (V₁ := ℝ) (V₂ := ℝ) 1 2 2) ∧
    Matrix.IsStrictlyPosDef (ProbabilityTheory.anisoSquaredExpKernel (V₁ := ℝ) (V₂ := ℝ) 1 2 3) ∧
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.anisoSquaredExpKernel 1 2 2 (x 0, x 1) (y 0, y 1)) ∧
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.anisoSquaredExpKernel 1 2 3 (x 0, x 1) (y 0, y 1)) :=
  ⟨ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel one_pos (by norm_num) (by norm_num),
    ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel one_pos (by norm_num) (by norm_num),
    isStrictlyPosDef_aniso2D one_pos (by norm_num) (by norm_num),
    isStrictlyPosDef_aniso2D one_pos (by norm_num) (by norm_num)⟩

end Section5_1

/-! ### Section 5.2: Second Analytical Example (`main_122024.tex:873-925`) -/

section Section5_2

/-- Denominator of the §5.2 rational-trigonometric vector field (`main_122024.tex:877-879`). -/
def ex2Denom (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9 * x 0 ^ 2 * x 1 ^ 2 + 6 * x 0 ^ 2 + 3 * x 1 ^ 2 + Real.cos (x 1) + 2

/-- Unfolding lemma for `ex2Denom`. -/
theorem ex2Denom_def :
    ex2Denom = fun x : EuclideanSpace ℝ (Fin 2) ↦
      9 * x 0 ^ 2 * x 1 ^ 2 + 6 * x 0 ^ 2 + 3 * x 1 ^ 2 + Real.cos (x 1) + 2 := by rfl

/-- Evaluation formula for `ex2Denom`. -/
@[simp, grind =]
theorem ex2Denom_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Denom x = 9 * x 0 ^ 2 * x 1 ^ 2 + 6 * x 0 ^ 2 + 3 * x 1 ^ 2 + Real.cos (x 1) + 2 := by
  rfl

/-- Uniform positive lower bound `1 ≤ ex2Denom x` for all `x ∈ ℝ²`. -/
theorem ex2Denom_ge_one (x : EuclideanSpace ℝ (Fin 2)) : 1 ≤ ex2Denom x := by
  rw [ex2Denom_apply]
  have h1 : 0 ≤ 9 * x 0 ^ 2 * x 1 ^ 2 := by positivity
  have h2 : 0 ≤ 6 * x 0 ^ 2 := by positivity
  have h3 : 0 ≤ 3 * x 1 ^ 2 := by positivity
  linarith [Real.neg_one_le_cos (x 1)]

/-- `ex2Denom x` is everywhere nonzero on `ℝ²`. -/
theorem ex2Denom_ne_zero (x : EuclideanSpace ℝ (Fin 2)) : ex2Denom x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (ex2Denom_ge_one x))

private def ex2Num1 (x : Plane) : ℝ :=
  (15 / 2 * x 1 ^ 2 + 5) * (x 0 ^ 3 + x 0 + Real.sin (x 1)) +
    (-x 0 + x 1 ^ 3 + 2 * x 1) * Real.cos (x 1)

private def ex2Num2 (x : Plane) : ℝ :=
  (5 / 2 : ℝ) * x 0 ^ 3 + (5 / 2 : ℝ) * x 0 -
    (3 * x 0 ^ 2 + 1) * (-x 0 + x 1 ^ 3 + 2 * x 1) + (5 / 2 : ℝ) * Real.sin (x 1)

/-- Vector field of §5.2 (`main_122024.tex:875-880`). -/
def ex2Field (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ex2Num1 x / ex2Denom x, ex2Num2 x / ex2Denom x]

/-- Unfolding lemma for `ex2Field`. -/
theorem ex2Field_def :
    ex2Field = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![
        ((15 / 2 * x 1 ^ 2 + 5) * (x 0 ^ 3 + x 0 + Real.sin (x 1)) +
          (-x 0 + x 1 ^ 3 + 2 * x 1) * Real.cos (x 1)) / ex2Denom x,
        ((5 / 2 : ℝ) * x 0 ^ 3 + (5 / 2 : ℝ) * x 0 -
          (3 * x 0 ^ 2 + 1) * (-x 0 + x 1 ^ 3 + 2 * x 1) +
          (5 / 2 : ℝ) * Real.sin (x 1)) / ex2Denom x] := by rfl

/-- First analytical Koopman eigenfunction `φ_{λ₁}(x) = x₁ - 2 x₂ - x₂³` (`λ₁ = -1`). -/
def ex2Phi1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 - 2 * x 1 - x 1 ^ 3

/-- Unfolding lemma for `ex2Phi1`. -/
theorem ex2Phi1_def : ex2Phi1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - 2 * x 1 - x 1 ^ 3 := by
  rfl

/-- Evaluation formula for `ex2Phi1`. -/
@[simp, grind =]
theorem ex2Phi1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Phi1 x = x 0 - 2 * x 1 - x 1 ^ 3 := by rfl

/-- Second analytical Koopman eigenfunction `φ_{λ₂}(x) = x₁ + sin(x₂) + x₁³` (`λ₂ = 2.5`). -/
def ex2Phi2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + Real.sin (x 1) + x 0 ^ 3

/-- Unfolding lemma for `ex2Phi2`. -/
theorem ex2Phi2_def :
    ex2Phi2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + Real.sin (x 1) + x 0 ^ 3 := by rfl

/-- Evaluation formula for `ex2Phi2`. -/
@[simp, grind =]
theorem ex2Phi2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Phi2 x = x 0 + Real.sin (x 1) + x 0 ^ 3 := by rfl

/-- Nonlinear remainder `h₁(x) = -x₂³` in `φ_{λ₁}(x) = ⟪(1, -2), x⟫ + h₁(x)`. -/
def ex2H1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 1 ^ 3

/-- Unfolding lemma for `ex2H1`. -/
theorem ex2H1_def : ex2H1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1 ^ 3 := by rfl

/-- Evaluation formula for `ex2H1`. -/
@[simp, grind =]
theorem ex2H1_apply (x : EuclideanSpace ℝ (Fin 2)) : ex2H1 x = -x 1 ^ 3 := by rfl

/-- Nonlinear remainder `h₂(x) = sin(x₂) - x₂ + x₁³` in `φ_{λ₂}(x) = ⟪(1, 1), x⟫ + h₂(x)`. -/
def ex2H2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 1) - x 1 + x 0 ^ 3

/-- Unfolding lemma for `ex2H2`. -/
theorem ex2H2_def :
    ex2H2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1) - x 1 + x 0 ^ 3 := by rfl

/-- Evaluation formula for `ex2H2`. -/
@[simp, grind =]
theorem ex2H2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2H2 x = Real.sin (x 1) - x 1 + x 0 ^ 3 := by rfl

private lemma ex2Denom_contDiff : ContDiff ℝ ⊤ ex2Denom := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 0) := (p₂ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 1) := (p₂ 1).contDiff
  rw [ex2Denom_def]; fun_prop

/-- Global `C^∞` smoothness of `ex2Field` on `ℝ²` (`main_122024.tex:882`). -/
theorem ex2Field_contDiff : ContDiff ℝ ⊤ ex2Field := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 0) := (p₂ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 1) := (p₂ 1).contDiff
  have hn1 : ContDiff ℝ ⊤ ex2Num1 := by unfold ex2Num1; fun_prop
  have hn2 : ContDiff ℝ ⊤ ex2Num2 := by unfold ex2Num2; fun_prop
  rw [ex2Field_def]
  exact contDiff_plane_of_coords (hn1.div ex2Denom_contDiff ex2Denom_ne_zero)
    (hn2.div ex2Denom_contDiff ex2Denom_ne_zero)

/-- The origin is an equilibrium of `ex2Field`. -/
theorem ex2Field_zero : ex2Field 0 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [ex2Field, ex2Num1, ex2Num2, ex2Denom]

private lemma ex2Field_hasFDerivAt_zero :
    HasFDerivAt ex2Field (lin2 (4 / 3) (7 / 3) (7 / 6) (1 / 6)) 0 := by
  have hp0 : DifferentiableAt ℝ (fun x : Plane ↦ x 0) 0 := (p₂ 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun x : Plane ↦ x 1) 0 := (p₂ 1).differentiableAt
  have hsin_sub : HasFDerivAt (fun x : Plane ↦ Real.sin (x 1) - x 1) (0 : Plane →L[ℝ] ℝ) 0 := by
    refine ((hasFDerivAt_sin_proj1 0).sub (p₂ 1).hasFDerivAt).congr_fderiv ?_; ext v; simp
  have hr1 : HasFDerivAt (fun x : Plane ↦
      15 / 2 * x 1 ^ 2 * (x 0 ^ 3 + x 0 + Real.sin (x 1)) +
      5 * x 0 ^ 3 + 5 * (Real.sin (x 1) - x 1) +
      (-x 0 + x 1 ^ 3 + 2 * x 1) * (Real.cos (x 1) - 1) + x 1 * x 1 ^ 2)
      (0 : Plane →L[ℝ] ℝ) 0 :=
    hfd_add_zero (hfd_add_zero (hfd_add_zero (hfd_add_zero
      (hfd_mul_zero (by fun_prop) (by fun_prop) (by simp) (by simp))
      (hfd_cmul_zero 5 (hfd_pow_zero hp0 rfl (by decide)))) (hfd_cmul_zero 5 hsin_sub))
      (hfd_mul_zero (by fun_prop) ((hp1.cos).sub_const 1) (by simp) (by simp)))
      (hfd_mul_zero hp1 (by fun_prop) rfl (by simp))
  have hnum1 : HasFDerivAt ex2Num1 ((4 : ℝ) • p₂ 0 + (7 : ℝ) • p₂ 1) 0 :=
    hfd_plane_lin_add ex2Num1 4 7 hr1 fun x ↦ by simp only [ex2Num1]; ring
  have hr2 : HasFDerivAt (fun x : Plane ↦
      5 / 2 * x 0 ^ 3 - 3 * x 0 ^ 2 * (-x 0 + x 1 ^ 3 + 2 * x 1) - x 1 ^ 3 +
      5 / 2 * (Real.sin (x 1) - x 1)) (0 : Plane →L[ℝ] ℝ) 0 :=
    hfd_add_zero (hfd_sub_zero (hfd_sub_zero
      (hfd_cmul_zero (5 / 2) (hfd_pow_zero hp0 rfl (by decide)))
      (hfd_mul_zero (by fun_prop) (by fun_prop) (by simp) (by simp)))
      (hfd_pow_zero hp1 rfl (by decide))) (hfd_cmul_zero (5 / 2) hsin_sub)
  have hnum2 : HasFDerivAt ex2Num2 ((7 / 2 : ℝ) • p₂ 0 + (1 / 2 : ℝ) • p₂ 1) 0 :=
    hfd_plane_lin_add ex2Num2 (7 / 2) (1 / 2) hr2 fun x ↦ by simp only [ex2Num2]; ring
  have hden_diff : DifferentiableAt ℝ ex2Denom 0 :=
    ex2Denom_contDiff.differentiable (by simp) 0
  have hden0 : ex2Denom 0 = 3 := by simp [ex2Denom]; norm_num
  have hq1 : HasFDerivAt (fun x : Plane ↦ ex2Num1 x / ex2Denom x)
      ((4 / 3 : ℝ) • p₂ 0 + (7 / 3 : ℝ) • p₂ 1) 0 := by
    refine (hfd_div_at_zero hnum1 hden_diff (by simp [ex2Num1]) 3 hden0
      (by norm_num)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hq2 : HasFDerivAt (fun x : Plane ↦ ex2Num2 x / ex2Denom x)
      ((7 / 6 : ℝ) • p₂ 0 + (1 / 6 : ℝ) • p₂ 1) 0 := by
    refine (hfd_div_at_zero hnum2 hden_diff (by simp [ex2Num2]) 3 hden0
      (by norm_num)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  exact hasFDerivAt_lin2_plane hq1 hq2

/-- Explicit Jacobian `linearPart ex2Field 0 = (1/3) [[4, 7], [7/2, 1/2]]`. -/
theorem ex2Field_linearPart_zero (v : EuclideanSpace ℝ (Fin 2)) :
    linearPart ex2Field 0 v =
      WithLp.toLp 2 ![(4 / 3 : ℝ) * v 0 + (7 / 3 : ℝ) * v 1,
        (7 / 6 : ℝ) * v 0 + (1 / 6 : ℝ) * v 1] := by
  rw [linearPart_apply, ex2Field_hasFDerivAt_zero.fderiv, lin2_apply]

/-- Characteristic polynomial of `linearPart ex2Field 0` is `(X + 1)(X - 5/2)`. -/
theorem ex2Field_charpoly_zero :
    ((linearPart ex2Field 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (X - C (-1 : ℝ)) * (X - C (5 / 2 : ℝ)) := by
  rw [linearPart_def, ex2Field_hasFDerivAt_zero.fderiv, charpoly_lin2, X_sub_C_mul_X_sub_C]
  norm_num

/-- The origin is a hyperbolic saddle equilibrium of `ex2Field`. -/
theorem ex2Field_hyperbolic : IsHyperbolicEquilibrium ex2Field 0 :=
  isHyperbolic_of_charpoly_quad_real ex2Field_zero ex2Field_hasFDerivAt_zero.differentiableAt
    (by norm_num) (by norm_num) ex2Field_charpoly_zero

/-- `-1` is a simple real eigenvalue of `linearPart ex2Field 0`. -/
theorem ex2Field_simpleEig_neg_one :
    Module.End.IsSimpleEigenvalue (linearPart ex2Field 0).toLinearMap (-1) := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart ex2Field 0 : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity
    (-1) = 1
  rw [ex2Field_charpoly_zero]
  exact rootMultiplicity_quad_left (by norm_num)

/-- `5/2` is a simple real eigenvalue of `linearPart ex2Field 0`. -/
theorem ex2Field_simpleEig_five_halves :
    Module.End.IsSimpleEigenvalue (linearPart ex2Field 0).toLinearMap (5 / 2) := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart ex2Field 0 : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity
    (5 / 2) = 1
  rw [ex2Field_charpoly_zero]
  exact rootMultiplicity_quad_right (by norm_num)

/-- `(1, -2)` is a left eigenvector of `linearPart ex2Field 0` for eigenvalue `-1`. -/
theorem ex2Field_leftEig_one :
    IsLeftEigenvector (linearPart ex2Field 0) (WithLp.toLp 2 ![1, -2]) (-1) := by
  rw [linearPart_def, ex2Field_hasFDerivAt_zero.fderiv]
  exact isLeftEigenvector_lin2 (toLp_fin2_ne_zero (Or.inl one_ne_zero)) (by norm_num) (by norm_num)

/-- `(1, 1)` is a left eigenvector of `linearPart ex2Field 0` for eigenvalue `5/2`. -/
theorem ex2Field_leftEig_two :
    IsLeftEigenvector (linearPart ex2Field 0) (WithLp.toLp 2 ![1, 1]) (5 / 2) := by
  rw [linearPart_def, ex2Field_hasFDerivAt_zero.fderiv]
  exact isLeftEigenvector_lin2 (toLp_fin2_ne_zero (Or.inl one_ne_zero)) (by norm_num) (by norm_num)

private lemma ex2Phi1_hasFDerivAt (x : Plane) :
    HasFDerivAt ex2Phi1 ((1 : ℝ) • p₂ 0 + (-2 - 3 * x 1 ^ 2) • p₂ 1) x := by
  have hp0 := (p₂ 0).hasFDerivAt (x := x)
  have hp1 := (p₂ 1).hasFDerivAt (x := x)
  refine ((hp0.sub (hp1.const_mul 2)).sub (hp1.pow 3)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma ex2Phi2_hasFDerivAt (x : Plane) :
    HasFDerivAt ex2Phi2 ((1 + 3 * x 0 ^ 2) • p₂ 0 + (Real.cos (x 1)) • p₂ 1) x := by
  have hp0 := (p₂ 0).hasFDerivAt (x := x)
  refine ((hp0.add (hasFDerivAt_sin_proj1 x)).add (hp0.pow 3)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

/-- `ex2Phi1` satisfies the Koopman generator eigenfunction PDE with eigenvalue `-1` on `ℝ²`. -/
theorem ex2Phi1_koopmanLieDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.koopmanLieDeriv ex2Field ex2Phi1 x = (-1) * ex2Phi1 x := by
  have hden := ex2Denom_ne_zero x
  rw [Dynamics.koopmanLieDeriv_apply, (ex2Phi1_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, ex2Field,
    Matrix.cons_val_zero, Matrix.cons_val_one, ex2Phi1_apply]
  field_simp [hden]; simp only [ex2Num1, ex2Num2, ex2Denom_apply]; ring

/-- `ex2Phi2` satisfies the Koopman generator eigenfunction PDE with eigenvalue `5/2` on `ℝ²`. -/
theorem ex2Phi2_koopmanLieDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.koopmanLieDeriv ex2Field ex2Phi2 x = (5 / 2 : ℝ) * ex2Phi2 x := by
  have hden := ex2Denom_ne_zero x
  rw [Dynamics.koopmanLieDeriv_apply, (ex2Phi2_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, ex2Field,
    Matrix.cons_val_zero, Matrix.cons_val_one, ex2Phi2_apply]
  field_simp [hden]; simp only [ex2Num1, ex2Num2, ex2Denom_apply]; ring

/-- Linear-nonlinear decomposition of `ex2H1` (`h₁(0) = 0`, `∇h₁(0) = 0`,
`φ₁ = ⟪(1, -2), ·⟫ + h₁`, and `koopmanDiffOp ex2Field (-1) ex2H1 x = -⟪(1, -2), G(x)⟫`). -/
theorem ex2H1_decomp :
    ex2H1 0 = 0 ∧ gradient ex2H1 0 = 0 ∧
      (∀ x, ex2Phi1 x = ⟪WithLp.toLp 2 ![1, -2], x⟫_ℝ + ex2H1 x) ∧
      (∀ x, koopmanDiffOp ex2Field (-1) ex2H1 x =
        -⟪WithLp.toLp 2 ![1, -2], nonlinearPart ex2Field 0 x⟫_ℝ) := by
  have hd : ∀ x : Plane, HasFDerivAt ex2H1 ((0 : ℝ) • p₂ 0 + (-3 * x 1 ^ 2) • p₂ 1) x :=
    fun x ↦ by
      refine (((p₂ 1).hasFDerivAt (x := x)).pow 3).neg.congr_fderiv ?_
      ext v; simp [smul_eq_mul]
  refine eigenDecomp_of_pde_plane ex2Field_leftEig_one (by simp) hd rfl (by simp) (fun x ↦ ?_)
    ex2Phi1_koopmanLieDeriv
  simp [PiLp.inner_apply, Fin.sum_univ_two, ex2Phi1_apply, ex2H1_apply]; ring

/-- Linear-nonlinear decomposition of `ex2H2` (`h₂(0) = 0`, `∇h₂(0) = 0`,
`φ₂ = ⟪(1, 1), ·⟫ + h₂`, and `koopmanDiffOp ex2Field (5/2) ex2H2 x = -⟪(1, 1), G(x)⟫`). -/
theorem ex2H2_decomp :
    ex2H2 0 = 0 ∧ gradient ex2H2 0 = 0 ∧
      (∀ x, ex2Phi2 x = ⟪WithLp.toLp 2 ![1, 1], x⟫_ℝ + ex2H2 x) ∧
      (∀ x, koopmanDiffOp ex2Field (5 / 2) ex2H2 x =
        -⟪WithLp.toLp 2 ![1, 1], nonlinearPart ex2Field 0 x⟫_ℝ) := by
  have hd : ∀ x : Plane,
      HasFDerivAt ex2H2 ((3 * x 0 ^ 2) • p₂ 0 + (Real.cos (x 1) - 1) • p₂ 1) x := fun x ↦ by
    have hp0 := (p₂ 0).hasFDerivAt (x := x)
    have hp1 := (p₂ 1).hasFDerivAt (x := x)
    refine (((hasFDerivAt_sin_proj1 x).sub hp1).add (hp0.pow 3)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  refine eigenDecomp_of_pde_plane ex2Field_leftEig_two (by simp) hd (by simp) (by simp)
    (fun x ↦ ?_) ex2Phi2_koopmanLieDeriv
  simp [PiLp.inner_apply, Fin.sum_univ_two, ex2Phi2_apply, ex2H2_apply]; ring

/-- Strict positive definiteness of the §5.2 2D Gaussian kernels (`σ₁ = σ₂ = 3` and
`σ₁ = σ₂ = 7`, `main_122024.tex:888-890`). -/
theorem ex2Kernels_strictlyPosDef :
    Matrix.IsStrictlyPosDef (ProbabilityTheory.anisoSquaredExpKernel (V₁ := ℝ) (V₂ := ℝ) 1 3 3) ∧
    Matrix.IsStrictlyPosDef (ProbabilityTheory.anisoSquaredExpKernel (V₁ := ℝ) (V₂ := ℝ) 1 7 7) ∧
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.anisoSquaredExpKernel 1 3 3 (x 0, x 1) (y 0, y 1)) ∧
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.anisoSquaredExpKernel 1 7 7 (x 0, x 1) (y 0, y 1)) :=
  ⟨ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel one_pos (by norm_num) (by norm_num),
    ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel one_pos (by norm_num) (by norm_num),
    isStrictlyPosDef_aniso2D one_pos (by norm_num) (by norm_num),
    isStrictlyPosDef_aniso2D one_pos (by norm_num) (by norm_num)⟩

end Section5_2

/-! ### Section 5.3: The Duffing Oscillator (`main_122024.tex:929-957`) -/

section Section5_3

/-- Vector field of the unforced damped Duffing oscillator with `δ = 1/2`, `β = -1`, `α = 1`
(`main_122024.tex:938-945`). -/
def duffingField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -(1 / 2 : ℝ) * x 1 - x 0 * (-1 + x 0 ^ 2)]

/-- Unfolding lemma for `duffingField`. -/
theorem duffingField_def :
    duffingField = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 1, -(1 / 2 : ℝ) * x 1 - x 0 * (-1 + x 0 ^ 2)] := by rfl

/-- Smoothness (`C^∞`) of `duffingField` on `ℝ²`. -/
theorem duffingField_contDiff : ContDiff ℝ ⊤ duffingField := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 0) := (p₂ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Plane ↦ x 1) := (p₂ 1).contDiff
  rw [duffingField_def]; exact contDiff_plane_of_coords hp1 (by fun_prop)

/-- Classification of all equilibria of the Duffing oscillator: `0`, `(-1, 0)`, and `(1, 0)`
(`main_122024.tex:947`). -/
theorem duffingField_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    duffingField x = 0 ↔
      x = 0 ∨ x = WithLp.toLp 2 ![-1, 0] ∨ x = WithLp.toLp 2 ![1, 0] := by
  constructor
  · intro h
    have h0 : duffingField x 0 = 0 := by rw [h]; rfl
    have h1 : duffingField x 1 = 0 := by rw [h]; rfl
    simp only [duffingField, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hfac : x 0 * (x 0 - 1) * (x 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with hx0 | hx1
      · left; apply PiLp.ext; intro i; fin_cases i <;> simp [hx0, h0]
      · right; right; apply PiLp.ext; intro i; fin_cases i <;> simp [sub_eq_zero.mp hx1, h0]
    · right; left; apply PiLp.ext; intro i; fin_cases i <;> simp [add_eq_zero_iff_eq_neg.mp h2, h0]
  · rintro (rfl | rfl | rfl) <;> apply PiLp.ext <;> intro i <;>
      fin_cases i <;> simp [duffingField]

private lemma duffingField_hasFDerivAt (x : Plane) :
    HasFDerivAt duffingField (lin2 0 1 (1 - 3 * x 0 ^ 2) (-(1 / 2))) x := by
  have hp0 := (p₂ 0).hasFDerivAt (x := x)
  have hp1 := (p₂ 1).hasFDerivAt (x := x)
  have hc0 : HasFDerivAt (fun y : Plane ↦ duffingField y 0)
      ((0 : ℝ) • p₂ 0 + (1 : ℝ) • p₂ 1) x := by
    refine hp1.congr_fderiv ?_; ext v; simp
  have hc1 : HasFDerivAt (fun y : Plane ↦ duffingField y 1)
      ((1 - 3 * x 0 ^ 2) • p₂ 0 + (-(1 / 2 : ℝ)) • p₂ 1) x := by
    have hraw := ((hp1.const_mul (-(1 / 2 : ℝ))).add hp0).sub (hp0.pow 3)
    refine (hraw.congr_fderiv (by ext v; simp; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [duffingField]; simp; ring
  exact (hasFDerivAt_lin2_plane hc0 hc1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by apply PiLp.ext; intro i; fin_cases i <;> rfl)

/-- Explicit Jacobian `linearPart duffingField 0 = [[0, 1], [1, -1/2]]`. -/
theorem duffingField_linearPart_zero (v : EuclideanSpace ℝ (Fin 2)) :
    linearPart duffingField 0 v = WithLp.toLp 2 ![v 1, v 0 - (1 / 2 : ℝ) * v 1] := by
  rw [linearPart_apply, (duffingField_hasFDerivAt 0).fderiv, lin2_apply]
  apply PiLp.ext; intro i; fin_cases i <;> simp; ring

/-- Characteristic polynomial of `linearPart duffingField 0` is `X^2 + (1/2) X - 1`. -/
theorem duffingField_charpoly_zero :
    ((linearPart duffingField 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      X ^ 2 + C (1 / 2 : ℝ) * X - 1 := by
  rw [linearPart_def, (duffingField_hasFDerivAt 0).fderiv, charpoly_lin2]
  have h1 : (0 : ℝ) + -(1 / 2) = -(1 / 2) := by norm_num
  have h2 : (0 : ℝ) * -(1 / 2) - 1 * (1 - 3 * (0 : Plane) 0 ^ 2) = -1 := by simp
  rw [h1, h2]; simp only [map_neg, map_one]; ring

/-- Factorization of the Jacobian characteristic polynomial at `0` over `ℝ` in terms of its
exact eigenvalues `(-1 ± √17) / 4`. -/
theorem duffingField_charpoly_zero_factor :
    ((linearPart duffingField 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (X - C ((-1 + Real.sqrt 17) / 4)) * (X - C ((-1 - Real.sqrt 17) / 4)) := by
  rw [duffingField_charpoly_zero, X_sub_C_mul_X_sub_C]
  have hmul : ((-1 + Real.sqrt 17) / 4) * ((-1 - Real.sqrt 17) / 4) = (-1 : ℝ) := by
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    linarith [show ((-1 + Real.sqrt 17) / 4) * ((-1 - Real.sqrt 17) / 4) =
      (1 - Real.sqrt 17 ^ 2) / 16 by ring]
  have hsum : (-1 + Real.sqrt 17) / 4 + (-1 - Real.sqrt 17) / 4 = -(1 / 2 : ℝ) := by ring
  rw [hmul, hsum]; simp only [map_neg, map_one]; ring

/-- The unstable Duffing eigenvalue `(-1 + √17) / 4` (`main_122024.tex:947`) is strictly
positive. -/
theorem duffingField_zero_eig₁_pos : 0 < (-1 + Real.sqrt 17) / 4 := by
  have h1 : (1 : ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- The negative Duffing eigenvalue `(-1 - √17) / 4` is strictly negative. -/
theorem duffingField_zero_eig₂_neg : (-1 - Real.sqrt 17) / 4 < 0 := by
  have h1 : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma duffing_eigs_ne : (-1 + Real.sqrt 17) / 4 ≠ (-1 - Real.sqrt 17) / 4 :=
  ne_of_gt (lt_trans duffingField_zero_eig₂_neg duffingField_zero_eig₁_pos)

/-- `(-1 + √17) / 4` is a simple real eigenvalue of `linearPart duffingField 0`. -/
theorem duffingField_zero_simpleEig₁ :
    Module.End.IsSimpleEigenvalue (linearPart duffingField 0).toLinearMap
      ((-1 + Real.sqrt 17) / 4) := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart duffingField 0 : Plane →L[ℝ] Plane) :
    Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity ((-1 + Real.sqrt 17) / 4) = 1
  rw [duffingField_charpoly_zero_factor]
  exact rootMultiplicity_quad_left duffing_eigs_ne

/-- `(-1 - √17) / 4` is a simple real eigenvalue of `linearPart duffingField 0`. -/
theorem duffingField_zero_simpleEig₂ :
    Module.End.IsSimpleEigenvalue (linearPart duffingField 0).toLinearMap
      ((-1 - Real.sqrt 17) / 4) := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart duffingField 0 : Plane →L[ℝ] Plane) :
    Plane →ₗ[ℝ] Plane).charpoly.rootMultiplicity ((-1 - Real.sqrt 17) / 4) = 1
  rw [duffingField_charpoly_zero_factor]
  exact rootMultiplicity_quad_right duffing_eigs_ne

/-- The origin is a hyperbolic unstable (saddle) equilibrium of `duffingField`. -/
theorem duffingField_hyperbolic_zero : IsHyperbolicEquilibrium duffingField 0 :=
  isHyperbolic_of_charpoly_quad_real ((duffingField_eq_zero_iff 0).mpr (Or.inl rfl))
    (duffingField_hasFDerivAt 0).differentiableAt (ne_of_gt duffingField_zero_eig₁_pos)
    (ne_of_lt duffingField_zero_eig₂_neg) duffingField_charpoly_zero_factor

/-- Explicit Jacobian `linearPart duffingField (±1, 0) = [[0, 1], [-2, -1/2]]`. -/
theorem duffingField_linearPart_pm_one {c : ℝ} (hc : c ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    linearPart duffingField (WithLp.toLp 2 ![c, 0]) v =
      WithLp.toLp 2 ![v 1, -2 * v 0 - (1 / 2 : ℝ) * v 1] := by
  rw [linearPart_apply, (duffingField_hasFDerivAt (WithLp.toLp 2 ![c, 0])).fderiv, lin2_apply]
  apply PiLp.ext; intro i; fin_cases i <;> simp [hc]; ring

/-- Characteristic polynomial of `linearPart duffingField (±1, 0)` is `X^2 + (1/2) X + 2`. -/
theorem duffingField_charpoly_pm_one {c : ℝ} (hc : c ^ 2 = 1) :
    ((linearPart duffingField (WithLp.toLp 2 ![c, 0]) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      X ^ 2 + C (1 / 2 : ℝ) * X + C 2 := by
  rw [linearPart_def, (duffingField_hasFDerivAt (WithLp.toLp 2 ![c, 0])).fderiv, charpoly_lin2]
  simp only [Matrix.cons_val_zero, hc]
  have h1 : (0 : ℝ) + -(1 / 2) = -(1 / 2) := by norm_num
  have h2 : (0 : ℝ) * -(1 / 2) - 1 * (1 - 3 * 1) = 2 := by norm_num
  rw [h1, h2, map_neg]; ring

/-- Both equilibria `(±1, 0)` of `duffingField` are hyperbolic and linearly stable: every
eigenvalue `z : ℂ` of `linearPart duffingField (±1, 0)` has `z.re = -1 / 4 < 0`. -/
theorem duffingField_stable_pm_one {c : ℝ} (hc : c ^ 2 = 1) :
    IsHyperbolicEquilibrium duffingField (WithLp.toLp 2 ![c, 0]) ∧
      ∀ z : ℂ, Polynomial.aeval z
        ((linearPart duffingField (WithLp.toLp 2 ![c, 0]) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 →
        z.re = -(1 / 4 : ℝ) ∧ z.re < 0 := by
  have heq0 : duffingField (WithLp.toLp 2 ![c, 0]) = 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [duffingField, hc]
  have heig : ∀ z : ℂ, Polynomial.aeval z
      ((linearPart duffingField (WithLp.toLp 2 ![c, 0]) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 →
      z.re = -(1 / 4 : ℝ) ∧ z.re < 0 := by
    intro z hz
    rw [duffingField_charpoly_pm_one hc] at hz
    have ha : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, ha] at hz
    have hre : z.re ^ 2 - z.im ^ 2 + (1 / 2 : ℝ) * z.re + 2 = 0 := by
      have h := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at h
      linarith
    have him : (2 * z.re + 1 / 2) * z.im = 0 := by
      have h := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h
      linarith
    rcases mul_eq_zero.mp him with hre_eq | him_zero
    · exact ⟨by linarith, by linarith⟩
    · exfalso; rw [him_zero] at hre; nlinarith [sq_nonneg (z.re + 1 / 4)]
  refine ⟨?_, heig⟩
  rw [isHyperbolicEquilibrium_iff]
  refine ⟨heq0, (duffingField_hasFDerivAt (WithLp.toLp 2 ![c, 0])).differentiableAt, fun z hz ↦ ?_⟩
  rw [← linearPart_def] at hz
  exact ne_of_lt (heig z hz).2

/-- Strict positive definiteness of the §5.3 2D Gaussian kernel (`σ₁ = σ₂ = 15`,
`main_122024.tex:947`). -/
theorem duffingKernel_strictlyPosDef :
    Matrix.IsStrictlyPosDef (ProbabilityTheory.anisoSquaredExpKernel (V₁ := ℝ) (V₂ := ℝ) 1 15 15) ∧
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.anisoSquaredExpKernel 1 15 15 (x 0, x 1) (y 0, y 1)) :=
  ⟨ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel one_pos (by norm_num) (by norm_num),
    isStrictlyPosDef_aniso2D one_pos (by norm_num) (by norm_num)⟩

end Section5_3

/-! ### Section 5.4: Three-Dimensional Gradient System (`main_122024.tex:1005-1051`) -/

section Section5_4

/-- Quadratic potential matrix `P` of §5.4 (`main_122024.tex:1030-1034`). -/
def grad3DP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 5, 1 / 10, 1 / 20], ![1 / 10, 3 / 10, 1 / 20], ![1 / 20, 1 / 20, 1 / 5]]

/-- Unfolding lemma for `grad3DP`. -/
theorem grad3DP_def :
    grad3DP = Matrix.of
      ![![1 / 5, 1 / 10, 1 / 20], ![1 / 10, 3 / 10, 1 / 20], ![1 / 20, 1 / 20, 1 / 5]] := by rfl

/-- Symmetry of `grad3DP`. -/
theorem grad3DP_isSymm : grad3DP.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [grad3DP]

/-- Exact sum-of-squares expansion of the quadratic form `x ⬝ᵥ grad3DP.mulVec x`. -/
theorem grad3DP_quad_sos (x : Fin 3 → ℝ) :
    x ⬝ᵥ grad3DP.mulVec x =
      (1 / 10 : ℝ) * (x 0 + x 1 + x 2 / 2) ^ 2 +
        (1 / 10 : ℝ) * x 0 ^ 2 + (1 / 5 : ℝ) * x 1 ^ 2 + (7 / 40 : ℝ) * x 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, grad3DP, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Coercive lower bound `(1/10) (x₀² + x₁² + x₂²) ≤ x ⬝ᵥ grad3DP.mulVec x`. -/
theorem grad3DP_quad_ge (x : Fin 3 → ℝ) :
    (1 / 10 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ x ⬝ᵥ grad3DP.mulVec x := by
  rw [grad3DP_quad_sos]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2 / 2), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- `grad3DP` is symmetric positive definite (`main_122024.tex:1034`). -/
theorem grad3DP_posDef : grad3DP.PosDef := by
  have hh : grad3DP.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [grad3DP]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hh fun x hx ↦ ?_
  have hnorm : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle
    have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  have hge := grad3DP_quad_ge x
  simp only [star_trivial]
  linarith

/-- Potential function `V(x) = xᵀ P x + exp(-(x₀ - x₁)²)` of §5.4 (`main_122024.tex:1026`). -/
def grad3DV (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x.ofLp ⬝ᵥ grad3DP.mulVec x.ofLp) + Real.exp (-(x 0 - x 1) ^ 2)

/-- Unfolding lemma for `grad3DV`. -/
theorem grad3DV_def :
    grad3DV = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x.ofLp ⬝ᵥ grad3DP.mulVec x.ofLp) + Real.exp (-(x 0 - x 1) ^ 2) := by rfl

/-- Explicit polynomial-exponential evaluation formula for `grad3DV`. -/
@[simp, grind =]
theorem grad3DV_apply (x : EuclideanSpace ℝ (Fin 3)) :
    grad3DV x =
      (1 / 5 : ℝ) * x 0 ^ 2 + (3 / 10 : ℝ) * x 1 ^ 2 + (1 / 5 : ℝ) * x 2 ^ 2 +
        (1 / 5 : ℝ) * x 0 * x 1 + (1 / 10 : ℝ) * x 0 * x 2 + (1 / 10 : ℝ) * x 1 * x 2 +
        Real.exp (-(x 0 - x 1) ^ 2) := by
  simp only [grad3DV, dotProduct, Matrix.mulVec, grad3DP, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Smoothness (`C^∞`) of `grad3DV` on `ℝ³`. -/
theorem grad3DV_contDiff : ContDiff ℝ ⊤ grad3DV := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 0) := (p₃ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 1) := (p₃ 1).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 2) := (p₃ 2).contDiff
  rw [show grad3DV = _ from funext grad3DV_apply]; fun_prop

/-- Antipodal symmetry `V(-x) = V(x)` of the §5.4 potential `grad3DV`. -/
theorem grad3DV_even (x : EuclideanSpace ℝ (Fin 3)) : grad3DV (-x) = grad3DV x := by
  simp only [grad3DV_apply, PiLp.neg_apply]; ring_nf

/-- Global quadratic coercivity `(1/10) ‖x‖² ≤ grad3DV x`. -/
theorem grad3DV_coercive (x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 10 : ℝ) * ‖x‖ ^ 2 ≤ grad3DV x := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have hquad := grad3DP_quad_ge x.ofLp
  have hexp : 0 ≤ Real.exp (-(x 0 - x 1) ^ 2) := (Real.exp_pos _).le
  rw [grad3DV_def]; dsimp only; linarith

/-- Negative-gradient vector field `grad3DField x = -∇V(x)` of §5.4 (`main_122024.tex:1008`). -/
def grad3DField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -gradient grad3DV x

/-- Unfolding lemma for `grad3DField`. -/
theorem grad3DField_def :
    grad3DField = fun x : EuclideanSpace ℝ (Fin 3) ↦ -gradient grad3DV x := by rfl

private lemma grad3DV_hasFDerivAt (x : Space3) :
    HasFDerivAt grad3DV
      (((2 / 5 : ℝ) * x 0 + (1 / 5 : ℝ) * x 1 + (1 / 10 : ℝ) * x 2 -
          2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2)) • p₃ 0 +
        ((1 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 + (1 / 10 : ℝ) * x 2 +
          2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2)) • p₃ 1 +
        ((1 / 10 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (2 / 5 : ℝ) * x 2) • p₃ 2) x := by
  have hp0 := (p₃ 0).hasFDerivAt (x := x)
  have hp1 := (p₃ 1).hasFDerivAt (x := x)
  have hp2 := (p₃ 2).hasFDerivAt (x := x)
  have hexp := ((Real.hasDerivAt_exp (-(x 0 - x 1) ^ 2)).comp_hasFDerivAt x
    (((hp0.sub hp1).pow 2).neg)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hquad := (((((((hp0.pow 2).const_mul (1 / 5 : ℝ)).add
    ((hp1.pow 2).const_mul (3 / 10 : ℝ))).add ((hp2.pow 2).const_mul (1 / 5 : ℝ))).add
    ((hp0.const_mul (1 / 5 : ℝ)).mul hp1)).add ((hp0.const_mul (1 / 10 : ℝ)).mul hp2)).add
    ((hp1.const_mul (1 / 10 : ℝ)).mul hp2))
  refine ((hquad.add hexp).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [grad3DV_apply]; simp

/-- Explicit coordinate formula for `gradient grad3DV x`. -/
theorem grad3DV_gradient (x : EuclideanSpace ℝ (Fin 3)) :
    gradient grad3DV x =
      WithLp.toLp 2
        ![(2 / 5 : ℝ) * x 0 + (1 / 5 : ℝ) * x 1 + (1 / 10 : ℝ) * x 2 -
            2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2),
          (1 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 + (1 / 10 : ℝ) * x 2 +
            2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2),
          (1 / 10 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (2 / 5 : ℝ) * x 2] :=
  (hasGradientAt_fin3 (grad3DV_hasFDerivAt x)).gradient

/-- Explicit coordinate formula for `grad3DField x = -gradient grad3DV x`. -/
theorem grad3DField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    grad3DField x =
      WithLp.toLp 2
        ![-(2 / 5 : ℝ) * x 0 - (1 / 5 : ℝ) * x 1 - (1 / 10 : ℝ) * x 2 +
            2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2),
          -(1 / 5 : ℝ) * x 0 - (3 / 5 : ℝ) * x 1 - (1 / 10 : ℝ) * x 2 -
            2 * (x 0 - x 1) * Real.exp (-(x 0 - x 1) ^ 2),
          -(1 / 10 : ℝ) * x 0 - (1 / 10 : ℝ) * x 1 - (2 / 5 : ℝ) * x 2] := by
  rw [grad3DField_def]; dsimp only; rw [grad3DV_gradient]
  apply PiLp.ext; intro i; fin_cases i <;> simp <;> ring

/-- Smoothness (`C^∞`) of `grad3DField` on `ℝ³`. -/
theorem grad3DField_contDiff : ContDiff ℝ ⊤ grad3DField := by
  have hp0 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 0) := (p₃ 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 1) := (p₃ 1).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun x : Space3 ↦ x 2) := (p₃ 2).contDiff
  rw [funext grad3DField_apply]
  exact contDiff_space3_of_coords (by fun_prop) (by fun_prop) (by fun_prop)

/-- The origin is an equilibrium of `grad3DField`. -/
theorem grad3DField_zero : grad3DField 0 = 0 := by
  rw [grad3DField_apply]; apply PiLp.ext; intro i; fin_cases i <;> simp

private def grad3DJacMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![8 / 5, -(11 / 5), -(1 / 10)], ![-(11 / 5), 7 / 5, -(1 / 10)],
    ![-(1 / 10), -(1 / 10), -(2 / 5)]]

private lemma grad3DField_hasFDerivAt_zero : HasFDerivAt grad3DField (lin3 grad3DJacMat) 0 := by
  have hp0 : DifferentiableAt ℝ (fun x : Space3 ↦ x 0) 0 := (p₃ 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun x : Space3 ↦ x 1) 0 := (p₃ 1).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun x : Space3 ↦ x 2) 0 := (p₃ 2).differentiableAt
  have hexp_rem : HasFDerivAt (fun x : Space3 ↦
      2 * (x 0 - x 1) * (Real.exp (-(x 0 - x 1) ^ 2) - 1)) (0 : Space3 →L[ℝ] ℝ) 0 :=
    hfd_mul_zero (by fun_prop) (by fun_prop) (by simp) (by simp)
  have hc0 : HasFDerivAt (fun x : Space3 ↦ grad3DField x 0)
      (grad3DJacMat 0 0 • p₃ 0 + grad3DJacMat 0 1 • p₃ 1 + grad3DJacMat 0 2 • p₃ 2) 0 := by
    have h := hfd_space3_lin_add (fun x : Space3 ↦ grad3DField x 0)
      (8 / 5) (-(11 / 5)) (-(1 / 10)) hexp_rem fun x ↦ by
        simp only [grad3DField_apply, Matrix.cons_val_zero]; ring
    exact h.congr_fderiv (by simp [grad3DJacMat])
  have hc1 : HasFDerivAt (fun x : Space3 ↦ grad3DField x 1)
      (grad3DJacMat 1 0 • p₃ 0 + grad3DJacMat 1 1 • p₃ 1 + grad3DJacMat 1 2 • p₃ 2) 0 := by
    have h := hfd_space3_lin_add (fun x : Space3 ↦ grad3DField x 1)
      (-(11 / 5)) (7 / 5) (-(1 / 10)) (hfd_cmul_zero (-1) hexp_rem) fun x ↦ by
        simp [grad3DField_apply]; ring
    exact h.congr_fderiv (by simp [grad3DJacMat])
  have hc2 : HasFDerivAt (fun x : Space3 ↦ grad3DField x 2)
      (grad3DJacMat 2 0 • p₃ 0 + grad3DJacMat 2 1 • p₃ 1 + grad3DJacMat 2 2 • p₃ 2) 0 := by
    have h := hfd_space3_lin_add (fun x : Space3 ↦ grad3DField x 2)
      (-(1 / 10)) (-(1 / 10)) (-(2 / 5)) (hasFDerivAt_const (0 : ℝ) (0 : Space3)) fun x ↦ by
        simp [grad3DField_apply]; ring
    exact h.congr_fderiv (by simp [grad3DJacMat])
  exact (hasFDerivAt_lin3_space3 hc0 hc1 hc2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by apply PiLp.ext; intro i; fin_cases i <;> rfl)

/-- Explicit Jacobian `linearPart grad3DField 0` (`main_122024.tex:1034`). -/
theorem grad3DField_linearPart_zero (v : EuclideanSpace ℝ (Fin 3)) :
    linearPart grad3DField 0 v =
      WithLp.toLp 2
        ![(8 / 5 : ℝ) * v 0 - (11 / 5 : ℝ) * v 1 - (1 / 10 : ℝ) * v 2,
          -(11 / 5 : ℝ) * v 0 + (7 / 5 : ℝ) * v 1 - (1 / 10 : ℝ) * v 2,
          -(1 / 10 : ℝ) * v 0 - (1 / 10 : ℝ) * v 1 - (2 / 5 : ℝ) * v 2] := by
  rw [linearPart_apply, grad3DField_hasFDerivAt_zero.fderiv]
  apply PiLp.ext; intro i; fin_cases i <;> simp [lin3_apply, grad3DJacMat] <;> ring

/-- Exact characteristic polynomial of `linearPart grad3DField 0` is
`X^3 - (13/5) X^2 - (191/50) X - 483/500`. -/
theorem grad3DField_charpoly_zero :
    ((linearPart grad3DField 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      X ^ 3 - C (13 / 5 : ℝ) * X ^ 2 - C (191 / 50 : ℝ) * X - C (483 / 500 : ℝ) := by
  rw [linearPart_def, grad3DField_hasFDerivAt_zero.fderiv, charpoly_lin3, charpoly_mat3]
  have htr : grad3DJacMat 0 0 + grad3DJacMat 1 1 + grad3DJacMat 2 2 = 13 / 5 := by
    norm_num [grad3DJacMat]
  have hm2 : (grad3DJacMat 0 0 * grad3DJacMat 1 1 - grad3DJacMat 0 1 * grad3DJacMat 1 0) +
      (grad3DJacMat 0 0 * grad3DJacMat 2 2 - grad3DJacMat 0 2 * grad3DJacMat 2 0) +
      (grad3DJacMat 1 1 * grad3DJacMat 2 2 - grad3DJacMat 1 2 * grad3DJacMat 2 1) =
      -(191 / 50) := by norm_num [grad3DJacMat]
  have hdet : grad3DJacMat.det = 483 / 500 := by
    rw [Matrix.det_fin_three]; norm_num [grad3DJacMat]
  rw [htr, hm2, hdet, map_neg]; ring

private lemma grad3D_roots_isolation_aux :
    let p : ℝ[X] := X ^ 3 - C (13 / 5 : ℝ) * X ^ 2 - C (191 / 50 : ℝ) * X - C (483 / 500 : ℝ)
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Set.Ioo (-(76 / 100 : ℝ)) (-(75 / 100)) ∧
      r₂ ∈ Set.Ioo (-(35 / 100 : ℝ)) (-(34 / 100)) ∧
      r₃ ∈ Set.Ioo (370 / 100 : ℝ) (371 / 100) ∧
      p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  intro p
  obtain ⟨r₁, hr₁_oo, hr₁_eq⟩ := ivt_root_Ioo p (-(76 / 100)) (-(75 / 100)) (by norm_num)
    (Or.inl ⟨by norm_num [p], by norm_num [p]⟩)
  obtain ⟨r₂, hr₂_oo, hr₂_eq⟩ := ivt_root_Ioo p (-(35 / 100)) (-(34 / 100)) (by norm_num)
    (Or.inr ⟨by norm_num [p], by norm_num [p]⟩)
  obtain ⟨r₃, hr₃_oo, hr₃_eq⟩ := ivt_root_Ioo p (370 / 100) (371 / 100) (by norm_num)
    (Or.inl ⟨by norm_num [p], by norm_num [p]⟩)
  have h12 : r₁ ≠ r₂ := by linarith [hr₁_oo.2, hr₂_oo.1]
  have h13 : r₁ ≠ r₃ := by linarith [hr₁_oo.2, hr₃_oo.1]
  have h23 : r₂ ≠ r₃ := by linarith [hr₂_oo.2, hr₃_oo.1]
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁_eq
  have hq₁_r₂ : q₁.IsRoot r₂ := by
    have hev := congrArg (Polynomial.eval r₂) hq₁
    rw [hr₂_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_r₂
  have hq₂_r₃ : q₂.IsRoot r₃ := by
    have hev := congrArg (Polynomial.eval r₃)
      (by rw [hq₁, hq₂, ← mul_assoc] : p = (X - C r₁) * (X - C r₂) * q₂)
    rw [hr₃_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm))
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_r₃
  have hfac : p = (X - C r₁) * (X - C r₂) * (X - C r₃) * q₃ := by rw [hq₁, hq₂, hq₃]; ring
  have hp_deg : p.natDegree = 3 := by dsimp only [p]; compute_degree!
  have hp_monic : p.Monic := by dsimp only [p]; monicity!
  have hlin3_monic : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)
  have hlin3_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by compute_degree!
  have hq₃_ne : q₃ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfac
    have := congrArg Polynomial.natDegree hfac; rw [hp_deg, Polynomial.natDegree_zero] at this
    omega
  have hq₃_deg : q₃.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hfac
    rw [hp_deg, Polynomial.natDegree_mul hlin3_monic.ne_zero hq₃_ne, hlin3_deg] at h; omega
  have hq₃_lead : q₃.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hlin3_monic.leadingCoeff, one_mul]
      at hlc
    exact hlc.symm
  have hq₃_one : q₃ = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq₃_deg]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq₃_deg, Polynomial.leadingCoeff_C] at hq₃_lead
    rw [hq₃_lead, map_one]
  rw [hq₃_one, mul_one] at hfac
  exact ⟨r₁, r₂, r₃, hr₁_oo, hr₂_oo, hr₃_oo, hfac⟩

/-- Exact real root isolation and simplicity of all three eigenvalues of `linearPart grad3DField 0`:
roots lie in `(-0.76, -0.75)`, `(-0.35, -0.34)`, and `(3.70, 3.71)`. -/
theorem grad3DField_zero_roots_isolated :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Set.Ioo (-(76 / 100 : ℝ)) (-(75 / 100)) ∧
      r₂ ∈ Set.Ioo (-(35 / 100 : ℝ)) (-(34 / 100)) ∧
      r₃ ∈ Set.Ioo (370 / 100 : ℝ) (371 / 100) ∧
      ((linearPart grad3DField 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
        (X - C r₁) * (X - C r₂) * (X - C r₃) ∧
      Module.End.IsSimpleEigenvalue (linearPart grad3DField 0).toLinearMap r₁ ∧
      Module.End.IsSimpleEigenvalue (linearPart grad3DField 0).toLinearMap r₂ ∧
      Module.End.IsSimpleEigenvalue (linearPart grad3DField 0).toLinearMap r₃ := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hfac⟩ := grad3D_roots_isolation_aux
  have hchar : ((linearPart grad3DField 0 : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3).charpoly =
      (X - C r₁) * (X - C r₂) * (X - C r₃) := by rw [grad3DField_charpoly_zero]; exact hfac
  have h12 : r₁ ≠ r₂ := by linarith [hr₁.2, hr₂.1]
  have h13 : r₁ ≠ r₃ := by linarith [hr₁.2, hr₃.1]
  have h23 : r₂ ≠ r₃ := by linarith [hr₂.2, hr₃.1]
  have hne : (X - C r₁) * (X - C r₂) * (X - C r₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)
  refine ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hchar, ?_, ?_, ?_⟩ <;>
    rw [Module.End.isSimpleEigenvalue_iff] <;>
    change ((linearPart grad3DField 0 : Space3 →L[ℝ] Space3) :
      Space3 →ₗ[ℝ] Space3).charpoly.rootMultiplicity _ = 1 <;>
    rw [hchar, Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C]
  · simp [h12, h13]
  · simp [h12.symm, h23]
  · simp [h13.symm, h23.symm]

/-- The origin is a hyperbolic unstable equilibrium of `grad3DField` (with one positive unstable
eigenvalue in `(3.70, 3.71)` and two negative eigenvalues). -/
theorem grad3DField_hyperbolic_zero : IsHyperbolicEquilibrium grad3DField 0 := by
  rw [isHyperbolicEquilibrium_iff]
  refine ⟨grad3DField_zero, grad3DField_hasFDerivAt_zero.differentiableAt, fun z hz ↦ ?_⟩
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hchar, _, _, _⟩ := grad3DField_zero_roots_isolated
  rw [← linearPart_def, hchar] at hz
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero,
    sub_eq_zero] at hz
  rcases hz with (rfl | rfl) | rfl
  · simp; linarith [hr₁.2]
  · simp; linarith [hr₂.2]
  · simp; linarith [hr₃.1]

/-- **§5.4 Numerical Discrepancy (Eigenvalues, `main_122024.tex:1034`)**: the claimed negative
eigenvalues `-0.29` and `-0.81` of `Df(0)` are NOT roots of its exact characteristic polynomial. -/
theorem grad3D_claimed_neg_eigs_not_roots :
    ((linearPart grad3DField 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly.eval (-(29 / 100 : ℝ)) ≠
      0 ∧
    ((linearPart grad3DField 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly.eval (-(81 / 100 : ℝ)) ≠
      0 := by
  rw [grad3DField_charpoly_zero]; constructor <;> norm_num

/-- **§5.4 Numerical Discrepancy (Claimed Minima, `main_122024.tex:1034`)**: the paper's second
claimed minimum `(-0.90, 0.73, 0.14)` is not `-(0.90, -0.73, 0.14)`, has strictly larger potential
than `(0.90, -0.73, -0.14)`, and `∇V` is nonzero at both claimed points `(0.90, -0.73, 0.14)` and
`(-0.90, 0.73, 0.14)`. -/
theorem grad3D_claimed_minima_discrepancy :
    let pPlus : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![9 / 10, -(73 / 100), 7 / 50]
    let pMinus : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(9 / 10), 73 / 100, 7 / 50]
    let pSym : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![9 / 10, -(73 / 100), -(7 / 50)]
    pMinus ≠ -pPlus ∧
      grad3DV pSym < grad3DV pPlus ∧
      grad3DV pMinus < grad3DV pPlus ∧
      gradient grad3DV pPlus ≠ 0 ∧
      gradient grad3DV pMinus ≠ 0 := by
  intro pPlus pMinus pSym
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h2 := congrArg (fun v : Space3 ↦ v 2) h
    simp [pMinus, pPlus] at h2; norm_num at h2
  · simp only [grad3DV_apply, pSym, pPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  · have hneg : pMinus = -pSym := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [pMinus, pSym]
    rw [hneg, grad3DV_even]
    simp only [grad3DV_apply, pSym, pPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  · intro h; have h2 := congrArg (fun v : Space3 ↦ v 2) h
    rw [grad3DV_gradient] at h2; simp [pPlus] at h2; norm_num at h2
  · intro h; have h2 := congrArg (fun v : Space3 ↦ v 2) h
    rw [grad3DV_gradient] at h2; simp [pMinus] at h2; norm_num at h2

/-- Strict positive definiteness of the §5.4 3D Gaussian kernel (`β = 1.1`,
`main_122024.tex:1036`). -/
theorem grad3DKernel_strictlyPosDef :
    Matrix.IsStrictlyPosDef
      (ProbabilityTheory.squaredExpKernel 1 (11 / 10 : ℝ) :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :=
  ProbabilityTheory.isStrictlyPosDef_squaredExpKernel one_pos (by norm_num)

end Section5_4

end Papers.arxiv_2412_16588
