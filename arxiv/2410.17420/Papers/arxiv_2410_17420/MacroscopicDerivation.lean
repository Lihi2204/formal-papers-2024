module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v3), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2410_17420.KineticModel

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Macroscopic Reaction--Diffusion Derivation (Section 3 of Conte--Travaglini)

Section 3 (`Manuscript.tex:303-581`, `arXiv:2410.17420v3`) of Conte--Travaglini (2024).

- **Main declarations:** `matrixDiv`, `doubleDiv`, `diffusionTensor`, `firstMoment_closure_general`,
  `firstMoment_closure`, `erratum_fv_firstorder_counterexample`, `IsMacroLin1Sol`, `IsMacroLin2Sol`,
  `IsMacroCrossSol`, `IsMacroNonlinSol`, and their Chapman--Enskog derivations.
- **Source correspondence:** `\eqref{Di_def}`--`\eqref{NonLin_macro}`.
- **Formalization notes:** Documents the varying-`λ` closure discrepancy (`Manuscript.tex:352-366`)
  and preserves the un-strengthened `-d₂₁` term in `IsMacroNonlinSol` (`Manuscript.tex:509, 576`);
  positive witnesses and the `d₁₂ ≠ d₂₁` counterexample live in `MacroscopicWitnesses.lean`.
  All proofs depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_17420

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Laplacian Topology

/-! ### 1. Matrix Divergence and Myopic Diffusion (`Manuscript.tex:365-375`) -/
section MatrixDivergence
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Matrix-vector product `M v` on `EuclideanSpace ℝ (Fin n)`. -/
def matMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec v.ofLp)
theorem matMulVec_def {n : ℕ} : (matMulVec : Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
    fun M v ↦ WithLp.toLp 2 (M.mulVec v.ofLp) := by funext M v; rw [matMulVec]
@[simp] theorem matMulVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matMulVec M v = WithLp.toLp 2 (M.mulVec v.ofLp) := by
  rw [matMulVec_def]
private lemma matMulVec_coord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : matMulVec M v i = ∑ j : Fin n, M i j * v j := by
  simp [matMulVec_apply, Matrix.mulVec, dotProduct]

/-- Row-wise coordinate divergence `∇_x · M(x)` of a matrix field `M : ℝⁿ → ℝ^{n×n}`. -/
def matrixDiv {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ fderivDivergence (fun y ↦ WithLp.toLp 2 (fun j ↦ M y i j)) x)
theorem matrixDiv_def {n : ℕ} : (matrixDiv : (EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun M x ↦
    WithLp.toLp 2 (fun i ↦ fderivDivergence (fun y ↦ WithLp.toLp 2 (fun j ↦ M y i j)) x) := by
  funext M x; rw [matrixDiv]
@[simp] theorem matrixDiv_apply {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matrixDiv M x = WithLp.toLp 2 (fun i ↦
      fderivDivergence (fun y ↦ WithLp.toLp 2 (fun j ↦ M y i j)) x) := by rw [matrixDiv_def]
private lemma matrixDiv_coord {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixDiv M x i = ∑ j : Fin n, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.single j 1) := by
  simp [matrixDiv_apply, fderivDivergence_apply]

/-- Double divergence `∇_x ∇_x : M(x) = ∇_x · (∇_x · M(x))` of a matrix field. -/
def doubleDiv {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := fderivDivergence (matrixDiv M) x
theorem doubleDiv_def {n : ℕ} : (doubleDiv : (EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) →
    EuclideanSpace ℝ (Fin n) → ℝ) = fun M x ↦ fderivDivergence (matrixDiv M) x := by
  funext M x; rw [doubleDiv]
@[simp] theorem doubleDiv_apply {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : doubleDiv M x = fderivDivergence (matrixDiv M) x := by
  rw [doubleDiv_def]

private def matrixLinearEquivPi (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun M := M; invFun M := Matrix.of M; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma finiteDimensional_matrix (n : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := (matrixLinearEquivPi n).symm.finiteDimensional

private def matrixEntryCLM (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  have := finiteDimensional_matrix n
  ⟨{ toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

private lemma gradient_coord {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma fderivDivergence_congr_eventuallyEq {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hFG : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    ((hFG.fun_comp (fun v : EuclideanSpace ℝ (Fin n) ↦ v j)).fderiv_eq)

private lemma fderivDivergence_add {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj := EuclideanSpace.proj (𝕜 := ℝ) j
  have hFp := pj.hasFDerivAt.comp x hF.hasFDerivAt; have hGp := pj.hasFDerivAt.comp x hG.hasFDerivAt
  change fderiv ℝ (⇑pj ∘ F + ⇑pj ∘ G) x _ = fderiv ℝ (⇑pj ∘ F) x _ + fderiv ℝ (⇑pj ∘ G) x _
  rw [(hFp.add hGp).fderiv, hFp.fderiv, hGp.fderiv, add_apply]

private lemma fderivDivergence_neg {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ -F y) x = -fderivDivergence F x := by
  simp only [fderivDivergence_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (-(fun y ↦ F y j)) x _ = -fderiv ℝ (fun y ↦ F y j) x _
  rw [fderiv_neg, neg_apply]

private lemma fderivDivergence_const_smul {n : ℕ} (c : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ c • F y) x = c * fderivDivergence F x := by
  simp only [fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj := EuclideanSpace.proj (𝕜 := ℝ) j
  have hFp := pj.hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ (fun y ↦ c * (⇑pj ∘ F) y) x _ = c * fderiv ℝ (⇑pj ∘ F) x _
  rw [(hFp.const_mul c).fderiv, smul_apply, smul_eq_mul, hFp.fderiv]

private lemma fderivDivergence_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) x = 0 := by
  simp [fderivDivergence_apply]

/-- Myopic first-order product rule `∇ · (p D) = D (∇p) + p (∇ · D)` (`Manuscript.tex:373`). -/
theorem matrixDiv_smul {n : ℕ} {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hD : DifferentiableAt ℝ D x) (hp : DifferentiableAt ℝ p x) :
    matrixDiv (fun y ↦ p y • D y) x = matMulVec (D x) (gradient p x) + p x • matrixDiv D x := by
  ext i; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matrixDiv_coord, matMulVec_coord,
    matrixDiv_coord, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hDij : DifferentiableAt ℝ (fun y ↦ D y i j) x :=
    (matrixEntryCLM n i j).differentiableAt.comp x hD
  have hmul : (fun y ↦ (p y • D y) i j) = fun y ↦ p y * D y i j := rfl
  rw [hmul, (hp.hasFDerivAt.fun_mul hDij.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, gradient_coord]; ring

private lemma contDiffAt_gradient {n : ℕ} {k : WithTop ℕ∞}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hp : ContDiffAt ℝ (k + 1) p x) : ContDiffAt ℝ k (gradient p) x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (hp.fderiv_right le_rfl)

private lemma contDiffAt_matrixDiv {n : ℕ} {k : WithTop ℕ∞}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hD : ContDiffAt ℝ (k + 1) D x) :
    ContDiffAt ℝ k (matrixDiv D) x := by
  have hfun : matrixDiv D = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun y i ↦ ∑ j : Fin n, fderiv ℝ (fun z ↦ D z i j) y (EuclideanSpace.single j 1) := by
    ext y i; exact matrixDiv_coord D y i
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ContDiffAt.sum fun j _ ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
    (((matrixEntryCLM n i j).contDiff.contDiffAt.comp x hD).fderiv_right le_rfl)

private def matMulVecCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨{ toFun := matMulVec M
     map_add' := fun u v ↦ by
       ext i; rw [PiLp.add_apply, matMulVec_coord, matMulVec_coord, matMulVec_coord]
       simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := fun c u ↦ by
       ext i; rw [PiLp.smul_apply, smul_eq_mul, matMulVec_coord, matMulVec_coord, Finset.mul_sum]
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
    LinearMap.continuous_of_finiteDimensional _⟩

/-- Myopic diffusion splitting `∇∇ : (p D) = ∇ · (D ∇p) + ∇ · (p ∇ · D)`
(`Manuscript.tex:373`). -/
theorem doubleDiv_smul {n : ℕ} {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hD : ContDiffAt ℝ 2 D x) (hp : ContDiffAt ℝ 2 p x) :
    doubleDiv (fun y ↦ p y • D y) x =
      fderivDivergence (fun y ↦ matMulVec (D y) (gradient p y)) x +
        fderivDivergence (fun y ↦ p y • matrixDiv D y) x := by
  have hcongr : matrixDiv (fun y ↦ p y • D y) =ᶠ[𝓝 x]
      fun y ↦ matMulVec (D y) (gradient p y) + p y • matrixDiv D y :=
    (((hD.eventually (by norm_num) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 D y)).and
      (hp.eventually (by norm_num) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 p y)).mono fun _ ⟨hDy, hpy⟩ ↦
        matrixDiv_smul (hDy.differentiableAt (by norm_num)) (hpy.differentiableAt (by norm_num))
  have h1 : DifferentiableAt ℝ (fun y ↦ matMulVec (D y) (gradient p y)) x := by
    have hpi : DifferentiableAt ℝ (fun y i ↦ ∑ j : Fin n, D y i j * gradient p y j) x :=
      differentiableAt_pi.mpr fun i ↦ DifferentiableAt.fun_sum fun j _ ↦
        ((matrixEntryCLM n i j).differentiableAt.comp x (hD.differentiableAt (by norm_num))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
            ((contDiffAt_gradient (k := 1) hp).differentiableAt one_ne_zero))
    have heq : (fun y ↦ matMulVec (D y) (gradient p y)) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun y i ↦ ∑ j : Fin n, D y i j * gradient p y j := by
      ext y i; exact matMulVec_coord (D y) (gradient p y) i
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x hpi
  have h2 : DifferentiableAt ℝ (fun y ↦ p y • matrixDiv D y) x :=
    (hp.differentiableAt (by norm_num)).smul
      ((contDiffAt_matrixDiv (k := 1) hD).differentiableAt one_ne_zero)
  rw [doubleDiv_apply, fderivDivergence_congr_eventuallyEq hcongr, fderivDivergence_add h1 h2]

/-- Matrix divergence of a scalar multiple of the identity matrix equals the gradient. -/
theorem matrixDiv_smul_one {n : ℕ} {α : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hα : DifferentiableAt ℝ α x) :
    matrixDiv (fun y ↦ α y • (1 : Matrix (Fin n) (Fin n) ℝ)) x = gradient α x := by
  rw [matrixDiv_smul (differentiableAt_const (1 : Matrix (Fin n) (Fin n) ℝ)) hα]
  have h1 : matMulVec (1 : Matrix (Fin n) (Fin n) ℝ) (gradient α x) = gradient α x := by
    ext i; simp [matMulVec_apply]
  have h0 : matrixDiv (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      0 := by
    ext i; rw [matrixDiv_coord]
    simp_rw [show ∀ j, (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j) =
      Function.const _ ((1 : Matrix (Fin n) (Fin n) ℝ) i j) from fun _ ↦ rfl, fderiv_const]; simp
  rw [h1, h0, smul_zero, add_zero]

/-- Scalar product double divergence `∇∇ : (α p I) = ∇ · (α ∇p) + ∇ · (p ∇α)`. -/
theorem doubleDiv_scalar_smul_one {n : ℕ} {α p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ContDiff ℝ 2 α) (hp : ContDiff ℝ 2 p) (x : EuclideanSpace ℝ (Fin n)) :
    doubleDiv (fun y ↦ (α y * p y) • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      fderivDivergence (fun y ↦ α y • gradient p y) x +
        fderivDivergence (fun y ↦ p y • gradient α y) x := by
  let D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ α y • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hsmul : (fun y ↦ (α y * p y) • (1 : Matrix (Fin n) (Fin n) ℝ)) = fun y ↦ p y • D y := by
    ext y i j; simp [D]; ring
  have hD : ContDiff ℝ 2 D := hα.smul contDiff_const
  rw [hsmul, doubleDiv_smul hD.contDiffAt hp.contDiffAt]
  have h1 : (fun y ↦ matMulVec (D y) (gradient p y)) = fun y ↦ α y • gradient p y := by
    ext y i; simp [D, matMulVec_apply, Matrix.smul_mulVec]
  have h2 : (fun y ↦ p y • matrixDiv D y) = fun y ↦ p y • gradient α y := by
    ext y i; rw [matrixDiv_smul_one (hα.differentiable (by norm_num) y)]
  rw [h1, h2]

/-- Homogeneous scalar diffusion reduction `∇∇ : (p d I) = d Δp` (`Manuscript.tex:375`). -/
theorem doubleDiv_const_smul_one {n : ℕ} (d : ℝ) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ContDiff ℝ 2 p) (x : EuclideanSpace ℝ (Fin n)) :
    doubleDiv (fun y ↦ p y • (d • (1 : Matrix (Fin n) (Fin n) ℝ))) x = d * Δ p x := by
  have hsmul : (fun y ↦ p y • (d • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      fun y ↦ (d * p y) • (1 : Matrix (Fin n) (Fin n) ℝ) := by ext y i j; simp; ring
  rw [hsmul, doubleDiv_scalar_smul_one (contDiff_const (c := d)) hp x]
  have hgrad0 : (fun y ↦ p y • gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ d) y) = fun _ ↦ 0 := by
    ext y i; rw [PiLp.smul_apply, smul_eq_mul, gradient_coord]; simp
  have hlap : fderivDivergence (gradient p) x = Δ p x := by
    have hdiff := (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [fderivDivergence_apply,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : (fun y ↦ gradient p y j) =
        fun y ↦ fderiv ℝ p y (EuclideanSpace.basisFun (Fin n) ℝ j) := by
      funext y; rw [EuclideanSpace.basisFun_apply, gradient_coord]
    rw [hcoord, EuclideanSpace.basisFun_apply]
  rw [hgrad0, fderivDivergence_zero, add_zero, fderivDivergence_const_smul d
    ((contDiffAt_gradient (k := 1) hp.contDiffAt).differentiableAt one_ne_zero), hlap]

end MatrixDivergence

/-! ### 2. Diffusion Tensor `𝔻_i(x)` and Pearson-Walk Tensor (`Manuscript.tex:344-346, 365`) -/
section DiffusionTensor

/-- Macroscopic diffusion tensor `𝔻(x) = λ(x)⁻¹ ∫_V T₀(x, v) v ⊗ v dμV(v)`
(`Manuscript.tex:365`, `\eqref{Di_def}`). -/
def diffusionTensor {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (lam x)⁻¹ * ∫ v, T0 x v * vel v i * vel v j ∂μV
theorem diffusionTensor_def {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) : diffusionTensor μV vel lam T0 =
      fun x ↦ Matrix.of fun i j ↦ (lam x)⁻¹ * ∫ v, T0 x v * vel v i * vel v j ∂μV := by
  funext x; rw [diffusionTensor]
@[simp] theorem diffusionTensor_apply {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffusionTensor μV vel lam T0 x =
      Matrix.of fun i j ↦ (lam x)⁻¹ * ∫ v, T0 x v * vel v i * vel v j ∂μV := by
  rw [diffusionTensor_def]

/-- Symmetry of the diffusion tensor `𝔻(x)ᵀ = 𝔻(x)`. -/
theorem diffusionTensor_isSymm {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (diffusionTensor μV vel lam T0 x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, diffusionTensor_apply, Matrix.of_apply]
  exact congrArg ((lam x)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- Positive semidefiniteness of the diffusion tensor quadratic form under `0 < λ(x)` and
`0 ≤ T₀(x, v)`. -/
theorem diffusionTensor_quadForm_nonneg {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hlam : 0 < lam x) (hT0 : ∀ v, 0 ≤ T0 x v)
    (hint : ∀ i j, Integrable (fun v ↦ T0 x v * vel v i * vel v j) μV) (ξ : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, ξ i * diffusionTensor μV vel lam T0 x i j * ξ j := by
  have ht : ∀ i j, Integrable (fun v ↦ ξ i * (T0 x v * vel v i * vel v j) * ξ j) μV :=
    fun i j ↦ ((hint i j).const_mul (ξ i)).mul_const (ξ j)
  have hsum : (∑ i, ∑ j, ξ i * diffusionTensor μV vel lam T0 x i j * ξ j) =
      (lam x)⁻¹ * ∫ v, T0 x v * (∑ i, ξ i * vel v i) ^ 2 ∂μV := by
    have h1 : (∑ i, ∑ j, ξ i * diffusionTensor μV vel lam T0 x i j * ξ j) =
        (lam x)⁻¹ * ∑ i, ∑ j, ∫ v, ξ i * (T0 x v * vel v i * vel v j) * ξ j ∂μV := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diffusionTensor_apply, Matrix.of_apply, mul_left_comm (ξ i) (lam x)⁻¹,
        ← integral_const_mul (ξ i), mul_assoc, ← integral_mul_const (ξ j),
        ← integral_const_mul (lam x)⁻¹]
    rw [h1]; congr 1
    simp_rw [← integral_finsetSum _ fun j _ ↦ ht _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht i j]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr hlam.le)
    (integral_nonneg fun v ↦ mul_nonneg (hT0 v) (sq_nonneg _))

/-- Explicit Pearson-walk diffusion tensor `𝔻(x) = (s² / (n λ(x))) I_n` on `UnitSphere n`
(`1 ≤ n`, `Manuscript.tex:344-346, 365`). -/
theorem diffusionTensor_pearsonWalk {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffusionTensor (KineticTransport.sphereMeasure n) (fun v ↦ s • v.1) lam
        (fun _ ↦ pearsonWalkKernel n) x =
      (s ^ 2 / ((n : ℝ) * lam x)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [diffusionTensor_apply, Matrix.of_apply, pearsonWalkKernel_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
  have hconst : (fun v : KineticTransport.UnitSphere n ↦
      (KineticTransport.sphereArea n)⁻¹ * (s * v.1 i) * (s * v.1 j)) =
      fun v ↦ ((KineticTransport.sphereArea n)⁻¹ * s ^ 2) * (v.1.ofLp i * v.1.ofLp j) := by
    ext v; ring
  rw [hconst, integral_const_mul, KineticTransport.integral_sphere_coord_mul_coord hn i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have harea : KineticTransport.sphereArea n ≠ 0 := (KineticTransport.sphereArea_pos hn).ne'
    by_cases hlam : lam x = 0
    · simp [hlam]
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [harea, hlam, hn0]
  · simp [hij]

end DiffusionTensor

/-! ### 3. Linear Diffusion Chapman--Enskog Derivation (`Manuscript.tex:307-395`) -/
section LinearDiffusionDerivation
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private lemma integral_euclid_coord {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) {g : V → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin n, Integrable (fun v ↦ g v i) μV) (i : Fin n) :
    (∫ v, g v ∂μV) i = ∫ v, g v i ∂μV := by
  have hint : Integrable g μV := by
    have hsum : g = fun v ↦ ∑ j : Fin n, g v j • EuclideanSpace.single j (1 : ℝ) := by
      ext v j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]; exact integrable_finsetSum _ fun j _ ↦ (hg j).smul_const _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm

/-- Leading-order `O(1)` flux vanishes under symmetric turning kernel `\eqref{T_sim}`. -/
theorem zerothOrder_flux_eq_zero {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) (hT0_symm : ∫ v, T0 x v • vel v ∂μV = 0) :
    ∫ v, (T0 x v * p x u) • vel v ∂μV = 0 := by
  simp_rw [mul_comm (T0 x _) (p x u), ← smul_smul, integral_smul, hT0_symm, smul_zero]

private lemma hasFDerivAt_tensorMoment {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (hint : Integrable (fun v ↦ T0 x v * vel v i * vel v j) μV)
    (hderiv : ∃ r > 0, ∃ B : V → ℝ, Integrable B μV ∧
      (∀ y ∈ ball x r, AEStronglyMeasurable (fun v ↦ T0 y v * vel v i * vel v j) μV) ∧
      AEStronglyMeasurable (fun v ↦ (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x) μV ∧
      ∀ᵐ v ∂μV, ∀ y ∈ ball x r, DifferentiableAt ℝ (fun z ↦ T0 z v) y ∧
        ‖fderiv ℝ (fun z ↦ T0 z v) y‖ * ‖vel v i * vel v j‖ ≤ B v) :
    Integrable (fun v ↦ (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x) μV ∧
    HasFDerivAt (fun y ↦ ∫ v, T0 y v * vel v i * vel v j ∂μV)
      (∫ v, (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x ∂μV) x := by
  obtain ⟨r, hr, B, hB_int, hmeas, haesm, hbound⟩ := hderiv
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (H := EuclideanSpace ℝ (Fin n)) (μ := μV) (F := fun y v ↦ T0 y v * vel v i * vel v j)
    (F' := fun v ↦ (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x) (ball_mem_nhds x hr)
    (eventually_of_mem (ball_mem_nhds x hr) fun y hy ↦ hmeas y hy) hint haesm
    (hbound.mono fun v hv ↦ (convex_ball x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦ (((hv y hy).1.hasFDerivAt.mul_const (vel v i)).mul_const (vel v j) |>.congr_fderiv
        ((smul_smul (vel v j) (vel v i) _).trans (by rw [mul_comm]))).hasFDerivWithinAt)
      (C := Real.nnabs (B v)) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, norm_smul, mul_comm]
        exact (hv y hy).2.trans (le_abs_self _))
    hB_int (hbound.mono fun v hv ↦
      ((hv x (mem_ball_self hr)).1.hasFDerivAt.mul_const (vel v i)).mul_const (vel v j)
        |>.congr_fderiv ((smul_smul (vel v j) (vel v i) _).trans (by rw [mul_comm])))

private lemma transportDeriv_mul_expand {V : Type*} {n : ℕ}
    (vel : V → EuclideanSpace ℝ (Fin n)) (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : V) (u : ℝ)
    (hvT : DifferentiableAt ℝ (fun z ↦ T0 z v) x) (hp : DifferentiableAt ℝ (fun y ↦ p y u) x) :
    transportDeriv vel (fun y v u ↦ T0 y v * p y u) x v u =
      ∑ j : Fin n, vel v j * (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
        T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) := by
  have hv_sum : vel v = ∑ j : Fin n, vel v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [transportDeriv_apply]; conv_lhs => rw [hv_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, (hvT.hasFDerivAt.fun_mul hp.hasFDerivAt).fderiv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- General first-moment Chapman--Enskog closure for spatially varying turning frequency `λ(x)`:
`-(∫ v, h(x, v, u) v dμV) = ∇ · (p(x, u) 𝔻(x)) + (p(x, u) / λ(x)) 𝔻(x) ∇λ(x)`. -/
theorem firstMoment_closure_general {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (hlam_ne : lam x ≠ 0) (hlam_diff : DifferentiableAt ℝ lam x)
    (hp_diff : DifferentiableAt ℝ (fun y ↦ p y u) x)
    (hT0_int : ∀ i j, Integrable (fun v ↦ T0 x v * vel v i * vel v j) μV)
    (hT0_deriv : ∀ i j, ∃ r > 0, ∃ B : V → ℝ, Integrable B μV ∧
      (∀ y ∈ ball x r, AEStronglyMeasurable (fun v ↦ T0 y v * vel v i * vel v j) μV) ∧
      AEStronglyMeasurable (fun v ↦ (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x) μV ∧
      ∀ᵐ v ∂μV, ∀ y ∈ ball x r, DifferentiableAt ℝ (fun z ↦ T0 z v) y ∧
        ‖fderiv ℝ (fun z ↦ T0 z v) y‖ * ‖vel v i * vel v j‖ ≤ B v)
    (hbal : ∀ᵐ v ∂μV, transportDeriv vel (fun y v u ↦ T0 y v * p y u) x v u = -lam x * h x v u) :
    -(∫ v, h x v u • vel v ∂μV) =
      matrixDiv (fun y ↦ p y u • diffusionTensor μV vel lam T0 y) x +
        (p x u / lam x) • matMulVec (diffusionTensor μV vel lam T0 x) (gradient lam x) := by
  have hm := fun i j ↦ hasFDerivAt_tensorMoment μV vel T0 x i j (hT0_int i j) (hT0_deriv i j)
  have hT0_ae : ∀ᵐ v ∂μV, DifferentiableAt ℝ (fun z ↦ T0 z v) x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_of_all _ fun v ↦ by
        rw [show (fun z : EuclideanSpace ℝ (Fin 0) ↦ T0 z v) = Function.const _ (T0 x v) from
          funext fun z ↦ congrArg (fun w ↦ T0 w v) (Subsingleton.elim z x)]
        exact differentiableAt_const _
    · obtain ⟨r, hr, _, _, _, _, hb⟩ := hT0_deriv ⟨0, hn⟩ ⟨0, hn⟩
      exact hb.mono fun v hv ↦ (hv x (mem_ball_self hr)).1
  have hint_df : ∀ i j : Fin n, Integrable
      (fun v ↦ fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * vel v i * vel v j) μV :=
    fun i j ↦ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp
      (hm i j).1).congr (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]; ring)
  have hint_comb : ∀ i j : Fin n, Integrable (fun v ↦
      (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
        T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) *
        vel v i * vel v j) μV := fun i j ↦
    (((hint_df i j).mul_const (p x u)).add ((hT0_int i j).mul_const
      (fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)))).congr
      (ae_of_all _ fun _ ↦ by simp; ring)
  have hint_h : ∀ i : Fin n, Integrable (fun v ↦ h x v u * vel v i) μV := fun i ↦ by
    refine ((integrable_finsetSum Finset.univ fun j _ ↦ hint_comb i j).const_mul
      (-(lam x)⁻¹)).congr ((hbal.and hT0_ae).mono fun v ⟨hvb, hvT⟩ ↦ ?_)
    have hhv : h x v u = -(lam x)⁻¹ * transportDeriv vel (fun y v u ↦ T0 y v * p y u) x v u := by
      rw [hvb]; field_simp [hlam_ne]
    simp only [hhv, transportDeriv_mul_expand vel T0 p x v u hvT hp_diff,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  ext i
  rw [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    integral_euclid_coord μV (fun i' ↦ by simpa [PiLp.smul_apply, smul_eq_mul] using hint_h i'),
    matrixDiv_coord, matMulVec_coord]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ (p y u • diffusionTensor μV vel lam T0 y) i j) x
        (EuclideanSpace.single j 1) =
        (lam x)⁻¹ * ∫ v, (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
          T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) *
          vel v i * vel v j ∂μV -
          (p x u / lam x) * (diffusionTensor μV vel lam T0 x i j * gradient lam x j) := fun j ↦ by
    have hfun : (fun y ↦ (p y u • diffusionTensor μV vel lam T0 y) i j) =
        fun y ↦ p y u * ((lam y)⁻¹ * ∫ v, T0 y v * vel v i * vel v j ∂μV) := by
      ext y; simp [diffusionTensor_apply]
    rw [hfun]
    have hinv : HasFDerivAt (fun y ↦ (lam y)⁻¹) (-(lam x ^ 2)⁻¹ • fderiv ℝ lam x) x :=
      (hasDerivAt_inv hlam_ne).comp_hasFDerivAt x hlam_diff.hasFDerivAt
    rw [(hp_diff.hasFDerivAt.fun_mul (hinv.fun_mul (hm i j).2)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hM' : (∫ v, (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x ∂μV)
        (EuclideanSpace.single j 1) =
        ∫ v, fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * vel v i * vel v j ∂μV :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integral_comp_comm
        (hm i j).1).symm.trans (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]; ring))
    have hsum_int :
        (∫ v, (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
          T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) *
          vel v i * vel v j ∂μV) =
        p x u * (∫ v, fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) *
          vel v i * vel v j ∂μV) +
        fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1) *
          (∫ v, T0 x v * vel v i * vel v j ∂μV) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_df i j).const_mul _) ((hT0_int i j).const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hM', gradient_coord, diffusionTensor_apply, Matrix.of_apply, hsum_int]
    field_simp [hlam_ne]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_v : (∑ j : Fin n, ∫ v,
      (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
        T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) *
        vel v i * vel v j ∂μV) = -lam x * ∫ v, h x v u * vel v i ∂μV := by
    rw [← integral_finsetSum _ fun j _ ↦ hint_comb i j, ← integral_const_mul]
    refine integral_congr_ae ((hbal.and hT0_ae).mono fun v ⟨hvb, hvT⟩ ↦ ?_)
    have hlhs : (∑ j : Fin n, (fderiv ℝ (fun z ↦ T0 z v) x (EuclideanSpace.single j 1) * p x u +
        T0 x v * fderiv ℝ (fun y ↦ p y u) x (EuclideanSpace.single j 1)) * vel v i * vel v j) =
        transportDeriv vel (fun y v u ↦ T0 y v * p y u) x v u * vel v i := by
      rw [transportDeriv_mul_expand vel T0 p x v u hvT hp_diff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    dsimp only; rw [hlhs, hvb]; ring
  rw [hsum_v]; field_simp [hlam_ne]; ring

/-- Leading-order Fick closure `\eqref{fv_firstorder}` (`Manuscript.tex:361`) under spatially
constant turning frequency (`gradient lam x = 0`). -/
theorem firstMoment_closure {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (hlam_ne : lam x ≠ 0) (hlam_diff : DifferentiableAt ℝ lam x) (hlam_grad : gradient lam x = 0)
    (hp_diff : DifferentiableAt ℝ (fun y ↦ p y u) x)
    (hT0_int : ∀ i j, Integrable (fun v ↦ T0 x v * vel v i * vel v j) μV)
    (hT0_deriv : ∀ i j, ∃ r > 0, ∃ B : V → ℝ, Integrable B μV ∧
      (∀ y ∈ ball x r, AEStronglyMeasurable (fun v ↦ T0 y v * vel v i * vel v j) μV) ∧
      AEStronglyMeasurable (fun v ↦ (vel v i * vel v j) • fderiv ℝ (fun z ↦ T0 z v) x) μV ∧
      ∀ᵐ v ∂μV, ∀ y ∈ ball x r, DifferentiableAt ℝ (fun z ↦ T0 z v) y ∧
        ‖fderiv ℝ (fun z ↦ T0 z v) y‖ * ‖vel v i * vel v j‖ ≤ B v)
    (hbal : ∀ᵐ v ∂μV, transportDeriv vel (fun y v u ↦ T0 y v * p y u) x v u = -lam x * h x v u) :
    -(∫ v, h x v u • vel v ∂μV) =
      matrixDiv (fun y ↦ p y u • diffusionTensor μV vel lam T0 y) x := by
  rw [firstMoment_closure_general μV vel lam T0 p h x u hlam_ne hlam_diff hp_diff hT0_int
    hT0_deriv hbal, hlam_grad]
  have hzero : matMulVec (diffusionTensor μV vel lam T0 x) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i; simp
  rw [hzero, smul_zero, add_zero]

/-- Integrating the leading-order Fick closure `\eqref{fv_firstorder}` over `u ∈ [-1, 1]`. -/
theorem integrated_firstMoment_closure {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (h : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hD : DifferentiableAt ℝ D y)
    (hp_diff : ∀ u ∈ activitySet, DifferentiableAt ℝ (fun z ↦ p z u) y)
    (hn_deriv : HasFDerivAt (fun z ↦ ∫ u in activitySet, p z u)
      (∫ u in activitySet, fderiv ℝ (fun z ↦ p z u) y) y)
    (hp_int : IntegrableOn (fun u ↦ p y u) activitySet)
    (hdp_int : IntegrableOn (fun u ↦ fderiv ℝ (fun z ↦ p z u) y) activitySet)
    (hclosure : ∀ u ∈ activitySet,
      -(∫ v, h y v u • vel v ∂μV) = matrixDiv (fun z ↦ p z u • D z) y) :
    -(∫ u in activitySet, ∫ v, h y v u • vel v ∂μV) =
      matrixDiv (fun z ↦ (∫ u in activitySet, p z u) • D z) y := by
  let toDualSymm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad_int : IntegrableOn (fun u ↦ gradient (fun z ↦ p z u) y) activitySet :=
    toDualSymm.integrable_comp hdp_int
  have hgrad_eq : gradient (fun z ↦ ∫ u in activitySet, p z u) y =
      ∫ u in activitySet, gradient (fun z ↦ p z u) y := by
    change toDualSymm (fderiv ℝ (fun z ↦ ∫ u in activitySet, p z u) y) = _
    rw [hn_deriv.fderiv, ← toDualSymm.integral_comp_comm hdp_int]; rfl
  have hmv_int : IntegrableOn (fun u ↦ matMulVec (D y) (gradient (fun z ↦ p z u) y)) activitySet :=
    (matMulVecCLM n (D y)).integrable_comp hgrad_int
  have hmv_eq : matMulVec (D y) (∫ u in activitySet, gradient (fun z ↦ p z u) y) =
      ∫ u in activitySet, matMulVec (D y) (gradient (fun z ↦ p z u) y) :=
    ((matMulVecCLM n (D y)).integral_comp_comm hgrad_int).symm
  have hsm_eq : (∫ u in activitySet, p y u) • matrixDiv D y =
      ∫ u in activitySet, p y u • matrixDiv D y :=
    (integral_smul_const (fun u ↦ p y u) (matrixDiv D y)).symm
  rw [matrixDiv_smul hD hn_deriv.differentiableAt, hgrad_eq, hmv_eq, hsm_eq,
    ← integral_add hmv_int (hp_int.smul_const (matrixDiv D y)), ← integral_neg]
  refine setIntegral_congr_fun measurableSet_activitySet fun u hu ↦ ?_
  rw [hclosure u hu, matrixDiv_smul hD (hp_diff u hu)]

/-- Counterexample showing `\eqref{fv_firstorder}` fails when `λ(x)` varies spatially
(`∇λ(x) ≠ 0`): for `λ(x) = x₀ + 2` on `UnitSphere 1` with `T₀ = pearsonWalkKernel 1` and `p ≡ 1`,
`h ≡ 0` satisfies the `O(1)` balance everywhere, yet `∇ · (p 𝔻) = -1/4 ≠ 0`. -/
theorem erratum_fv_firstorder_counterexample :
    let μV := KineticTransport.sphereMeasure 1
    let vel : KineticTransport.UnitSphere 1 → EuclideanSpace ℝ (Fin 1) := fun v ↦ v.1
    let lam : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 + 2
    let T0 : EuclideanSpace ℝ (Fin 1) → KineticTransport.UnitSphere 1 → ℝ :=
      fun _ ↦ pearsonWalkKernel 1
    let p : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 1) → KineticTransport.UnitSphere 1 → ℝ → ℝ := fun _ _ _ ↦ 0
    (∀ y v, 0 ≤ T0 y v) ∧ (∀ y, ∫ v, T0 y v ∂μV = 1) ∧ (∀ y, ∫ v, T0 y v • vel v ∂μV = 0) ∧
    0 < lam 0 ∧
    (∀ y v u, transportDeriv vel (fun z v' u' ↦ T0 z v' * p z u') y v u = -lam y * h y v u) ∧
    -(∫ v, h 0 v 0 • vel v ∂μV) ≠
      matrixDiv (fun y ↦ p y 0 • diffusionTensor μV vel lam T0 y) 0 := by
  intro μV vel lam T0 p h
  refine ⟨fun _ v ↦ pearsonWalkKernel_nonneg (by norm_num) v,
    fun _ ↦ integral_pearsonWalkKernel (by norm_num),
    fun _ ↦ integral_pearsonWalkKernel_smul_eq_zero 1,
    by dsimp [lam]; norm_num, fun y v u ↦ ?_, fun heq ↦ ?_⟩
  · have hconst : (fun z : EuclideanSpace ℝ (Fin 1) ↦ T0 z v * p z u) =
        Function.const _ ((KineticTransport.sphereArea 1)⁻¹ * 1) := by
      ext z; simp [T0, p, pearsonWalkKernel_apply]
    rw [transportDeriv_apply, hconst, fderiv_const]; simp [h]
  · have hdt : (fun y ↦ p y 0 • diffusionTensor μV vel lam T0 y) =
        fun y ↦ (lam y)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext y i j
      have hp1 : vel = fun v : KineticTransport.UnitSphere 1 ↦ (1 : ℝ) • v.1 := by
        ext v k; simp [vel]
      have hpw := diffusionTensor_pearsonWalk (n := 1) (by norm_num) 1 lam y
      rw [← hp1] at hpw; rw [Matrix.smul_apply, hpw, Matrix.smul_apply]; simp [p]
    have hlam_diff : DifferentiableAt ℝ lam 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.add (differentiableAt_const 2)
    have hinv : HasFDerivAt (fun y ↦ (lam y)⁻¹) (-(lam 0 ^ 2)⁻¹ • fderiv ℝ lam 0) 0 :=
      (hasDerivAt_inv (by simp [lam] : lam 0 ≠ 0)).comp_hasFDerivAt 0 hlam_diff.hasFDerivAt
    rw [hdt, matrixDiv_smul_one hinv.differentiableAt] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (lam y)⁻¹) 0 0 = -1 / 4 := by
      rw [gradient_coord, hinv.fderiv, smul_apply, smul_eq_mul]
      have hdl : fderiv ℝ lam 0 (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by
        change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →
            ℝ) + fun _ ↦ (2 : ℝ)) 0 (EuclideanSpace.single (0 : Fin 1) 1) = 1
        rw [fderiv_add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
          (differentiableAt_const (2 : ℝ)), fderiv_const_apply (2 : ℝ), add_zero,
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv]
        change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
        simp
      rw [hdl]; simp [lam]; norm_num
    have h0' : (0 : ℝ) = -1 / 4 := by simpa [h, hgrad] using h0
    norm_num at h0'

private lemma integrable_collOp_const {V X : Type*} [MeasurableSpace V] (μV : Measure V)
    (μ₀ d₀ : ℝ) (ε₀ : V → ℝ → ℝ) (fᵢ fⱼ : X → V → ℝ → ℝ) (x : X)
    (hε : Integrable (Function.uncurry ε₀) (velActMeasure μV))
    (hfᵢ : Integrable (Function.uncurry (fᵢ x)) (velActMeasure μV)) :
    Integrable (Function.uncurry (collOp μV (fun _ _ _ _ ↦ μ₀) (fun _ _ _ _ ↦ d₀)
      (fun _ _ _ _ ↦ ε₀) fᵢ fⱼ x)) (velActMeasure μV) := by
  have heq : Function.uncurry (collOp μV (fun _ _ _ _ ↦ μ₀) (fun _ _ _ _ ↦ d₀)
      (fun _ _ _ _ ↦ ε₀) fᵢ fⱼ x) =
      fun p ↦ (μ₀ * macroDensity μV fᵢ x * macroDensity μV fⱼ x) * Function.uncurry ε₀ p -
        (d₀ * macroDensity μV fⱼ x) * Function.uncurry (fᵢ x) p := by
    ext ⟨v, u⟩; exact collOp_const_eq μV μ₀ d₀ ε₀ fᵢ fⱼ x v u
  rw [heq]; exact (hε.const_mul _).sub (hfᵢ.const_mul _)

private lemma integrable_interOp_const {V X : Type*} [MeasurableSpace V] (μV : Measure V)
    (α₀ : ℝ) (ν₀ : V → ℝ → ℝ) (fⱼ fₖ : X → V → ℝ → ℝ) (x : X)
    (hν : Integrable (Function.uncurry ν₀) (velActMeasure μV)) :
    Integrable (Function.uncurry (interOp μV (fun _ _ _ _ ↦ α₀) (fun _ _ _ _ ↦ ν₀)
      fⱼ fₖ x)) (velActMeasure μV) := by
  have heq : Function.uncurry (interOp μV (fun _ _ _ _ ↦ α₀) (fun _ _ _ _ ↦ ν₀) fⱼ fₖ x) =
      fun p ↦ (α₀ * macroDensity μV fⱼ x * macroDensity μV fₖ x) * Function.uncurry ν₀ p := by
    ext ⟨v, u⟩; exact interOp_const_eq μV α₀ ν₀ fⱼ fₖ x v u
  rw [heq]; exact hν.const_mul _

private lemma integrable_selfRegOp {V X : Type*} [MeasurableSpace V] (μV : Measure V)
    (kappa2 : ℝ) (f2Star f2 : X → V → ℝ → ℝ) (x : X)
    (hf2 : Integrable (Function.uncurry (f2 x)) (velActMeasure μV))
    (hf2Star : Integrable (Function.uncurry (f2Star x)) (velActMeasure μV)) :
    Integrable (Function.uncurry (selfRegOp kappa2 f2Star f2 x)) (velActMeasure μV) := by
  have heq : Function.uncurry (selfRegOp kappa2 f2Star f2 x) =
      fun p ↦ -kappa2 * (Function.uncurry (f2 x) p - Function.uncurry (f2Star x) p) := by
    ext ⟨v, u⟩; exact selfRegOp_apply kappa2 f2Star f2 x v u
  rw [heq]; exact (hf2.sub hf2Star).const_mul _

private lemma integral_velAct_add {V : Type*} [MeasurableSpace V] (μV : Measure V) [SFinite μV]
    {A B : V → ℝ → ℝ} (hA : Integrable (Function.uncurry A) (velActMeasure μV))
    (hB : Integrable (Function.uncurry B) (velActMeasure μV)) :
    (∫ v, (∫ u in activitySet, (A v u + B v u)) ∂μV) =
      (∫ v, (∫ u in activitySet, A v u) ∂μV) + (∫ v, (∫ u in activitySet, B v u) ∂μV) := by
  rw [velActMeasure_def] at hA hB
  have hpt : (fun v ↦ ∫ u in activitySet, (A v u + B v u)) =ᵐ[μV]
      fun v ↦ (∫ u in activitySet, A v u) + (∫ u in activitySet, B v u) := by
    filter_upwards [hA.prod_right_ae, hB.prod_right_ae] with v hvA hvB
    exact integral_add hvA hvB
  have hA1 : Integrable (fun v ↦ ∫ u in activitySet, A v u) μV := hA.integral_prod_left
  have hB1 : Integrable (fun v ↦ ∫ u in activitySet, B v u) μV := hB.integral_prod_left
  rw [integral_congr_ae hpt, integral_add hA1 hB1]

private lemma integral_velAct_add3 {V : Type*} [MeasurableSpace V] (μV : Measure V) [SFinite μV]
    {A B C : V → ℝ → ℝ} (hA : Integrable (Function.uncurry A) (velActMeasure μV))
    (hB : Integrable (Function.uncurry B) (velActMeasure μV))
    (hC : Integrable (Function.uncurry C) (velActMeasure μV)) :
    (∫ v, (∫ u in activitySet, (A v u + B v u + C v u)) ∂μV) =
      (∫ v, (∫ u in activitySet, A v u) ∂μV) + (∫ v, (∫ u in activitySet, B v u) ∂μV) +
        (∫ v, (∫ u in activitySet, C v u) ∂μV) := by
  have hAB : Integrable (Function.uncurry (fun v u ↦ A v u + B v u)) (velActMeasure μV) :=
    (hA.add hB).congr (ae_of_all _ fun ⟨_, _⟩ ↦ rfl)
  rw [integral_velAct_add μV hAB hC, integral_velAct_add μV hA hB]

private lemma neg_fderivDivergence_eq_doubleDiv {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (h : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (nDens : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hfick : ∀ y ∈ Ω, -(∫ u in activitySet, ∫ v, h y v u • vel v ∂μV) =
      matrixDiv (fun z ↦ nDens z • D z) y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    -(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h y v u • vel v ∂μV) x) =
      doubleDiv (fun z ↦ nDens z • D z) x := by
  rw [← fderivDivergence_neg, doubleDiv_apply]
  exact fderivDivergence_congr_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx) hfick)

/-- Macroscopic linear-diffusion reaction system for the conservative immune scenario
(`\eqref{S1_Lin}`, `Manuscript.tex:380-386`). -/
structure IsMacroLin1Sol {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : ConservativeKineticParams μV) (n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ)
    (n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
      -P.d12 * n1 t x * n2 t x + P.mu13 * avgCreatedColl μV P.eps13 * n1 t x * n3 t x +
        P.mu14 * avgCreatedColl μV P.eps14 * n1 t x * n4 x
  eq2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n2 s x) t - doubleDiv (fun y ↦ n2 t y • D2 y) x =
      -P.d21 * n1 t x * n2 t x + P.alpha235 * avgCreatedInter μV P.nu235 * n3 t x * n5 x
  eq3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n3 s x) t - doubleDiv (fun y ↦ n3 t y • D3 y) x =
      -P.d35 * n3 t x * n5 x + P.alpha312 * avgCreatedInter μV P.nu312 * n1 t x * n2 t x

/-- Macroscopic linear-diffusion reaction system for the proliferative immune scenario
(`\eqref{S2_Lin}`, `Manuscript.tex:388-394`). -/
structure IsMacroLin2Sol {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n)))
    (n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ) (n2Star : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
      -P.d12 * n1 t x * n2 t x + P.mu13 * avgCreatedColl μV P.eps13 * n1 t x * n3 t x +
        P.mu14 * avgCreatedColl μV P.eps14 * n1 t x * n4 x
  eq2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n2 s x) t - doubleDiv (fun y ↦ n2 t y • D2 y) x =
      -P.d21 * n1 t x * n2 t x + P.alpha235 * avgCreatedInter μV P.nu235 * n3 t x * n5 x -
        P.kappa2 * (n2 t x - n2Star t x)
  eq3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n3 s x) t - doubleDiv (fun y ↦ n3 t y • D3 y) x =
      -P.d35 * n3 t x * n5 x + n2 t x * (avgCreatedColl μV P.eps32 * P.mu32 * n3 t x +
        P.alpha322 * avgCreatedInter μV P.nu322 * n2 t x)

private lemma macro_tumor_eq1_of_mom {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) [SFinite μV] (vel : V → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (D1 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d12 mu13 mu14 : ℝ) (eps13 eps14 : V → ℝ → ℝ)
    (he13 : Integrable (Function.uncurry eps13) (velActMeasure μV))
    (he14 : Integrable (Function.uncurry eps14) (velActMeasure μV))
    (g4 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ)
    (g1 g2 g3 h1 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ)
    (n4 : EuclideanSpace ℝ (Fin n) → ℝ) (n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg1_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g1 t x)) (velActMeasure μV))
    (hn1_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g1 t) x = n1 t x)
    (hn2_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g2 t) x = n2 t x)
    (hn3_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g3 t) x = n3 t x)
    (hn4_eq : ∀ x ∈ Ω, macroDensity μV g4 x = n4 x)
    (hmom1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n1 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ d12) (fun _ _ _ _ ↦ 0) (g1 t) (g2 t) x v u +
          collOp μV (fun _ _ _ _ ↦ mu13) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ eps13)
            (g1 t) (g3 t) x v u +
          collOp μV (fun _ _ _ _ ↦ mu14) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ eps14)
            (g1 t) g4 x v u) ∂μV) t)
    (hfick1 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n1 t z • D1 z) y) :
    ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
        -d12 * n1 t x * n2 t x + mu13 * avgCreatedColl μV eps13 * n1 t x * n3 t x +
          mu14 * avgCreatedColl μV eps14 * n1 t x * n4 x := fun t ht x hx ↦ by
  have hg1 := hg1_int t ht x hx
  have h12 := integrable_collOp_const μV 0 d12 0 (g1 t) (g2 t) x (integrable_zero _ _ _) hg1
  have h13 := integrable_collOp_const μV mu13 0 eps13 (g1 t) (g3 t) x he13 hg1
  have h14 := integrable_collOp_const μV mu14 0 eps14 (g1 t) g4 x he14 hg1
  rw [(hmom1 t ht x hx).deriv,
    neg_fderivDivergence_eq_doubleDiv μV vel hΩ (h1 t) (n1 t) D1 (hfick1 t ht) hx,
    integral_velAct_add3 μV h12 h13 h14,
    integral_collOp_eq μV 0 d12 0 (g1 t) (g2 t) x (integrable_zero _ _ _) hg1,
    integral_collOp_eq μV mu13 0 eps13 (g1 t) (g3 t) x he13 hg1,
    integral_collOp_eq μV mu14 0 eps14 (g1 t) g4 x he14 hg1,
    hn1_eq t ht x hx, hn2_eq t ht x hx, hn3_eq t ht x hx, hn4_eq x hx]; ring

/-- Chapman--Enskog derivation of `IsMacroLin1Sol` (`\eqref{S1_Lin}`) from the `u`-integrated
moment balances and leading-order Fick closures. -/
theorem isMacroLin1Sol_of_chapmanEnskog {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) [SFinite μV] (vel : V → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : ConservativeKineticParams μV} {g4 g5 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
    {g1 g2 g3 h1 h2 h3 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
    {n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ} {n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg1_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g1 t x)) (velActMeasure μV))
    (hg2_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g2 t x)) (velActMeasure μV))
    (hg3_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g3 t x)) (velActMeasure μV))
    (hn1_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g1 t) x = n1 t x)
    (hn2_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g2 t) x = n2 t x)
    (hn3_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g3 t) x = n3 t x)
    (hn4_eq : ∀ x ∈ Ω, macroDensity μV g4 x = n4 x)
    (hn5_eq : ∀ x ∈ Ω, macroDensity μV g5 x = n5 x)
    (hmom1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n1 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d12) (fun _ _ _ _ ↦ 0)
            (g1 t) (g2 t) x v u +
          collOp μV (fun _ _ _ _ ↦ P.mu13) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps13)
            (g1 t) (g3 t) x v u +
          collOp μV (fun _ _ _ _ ↦ P.mu14) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps14)
            (g1 t) g4 x v u) ∂μV) t)
    (hmom2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n2 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h2 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d21) (fun _ _ _ _ ↦ 0)
            (g2 t) (g1 t) x v u +
          interOp μV (fun _ _ _ _ ↦ P.alpha235) (fun _ _ _ _ ↦ P.nu235)
            (g3 t) g5 x v u) ∂μV) t)
    (hmom3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n3 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h3 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d35) (fun _ _ _ _ ↦ 0)
            (g3 t) g5 x v u +
          interOp μV (fun _ _ _ _ ↦ P.alpha312) (fun _ _ _ _ ↦ P.nu312)
            (g1 t) (g2 t) x v u) ∂μV) t)
    (hfick1 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n1 t z • D1 z) y)
    (hfick2 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h2 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n2 t z • D2 z) y)
    (hfick3 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h3 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n3 t z • D3 z) y) :
    IsMacroLin1Sol μV Ω D1 D2 D3 P n4 n5 n1 n2 n3 := by
  refine ⟨macro_tumor_eq1_of_mom μV vel hΩ D1 P.d12 P.mu13 P.mu14 P.eps13 P.eps14
    P.kernels_integrable.1 P.kernels_integrable.2.1 g4 g1 g2 g3 h1 n4 n1 n2 n3 hg1_int
    hn1_eq hn2_eq hn3_eq hn4_eq hmom1 hfick1, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have hq21 := integrable_collOp_const μV 0 P.d21 0 (g2 t) (g1 t) x
      (integrable_zero _ _ _) (hg2_int t ht x hx)
    have hj235 := integrable_interOp_const μV P.alpha235 P.nu235 (g3 t) g5 x
      P.kernels_integrable.2.2.1
    rw [(hmom2 t ht x hx).deriv,
      neg_fderivDivergence_eq_doubleDiv μV vel hΩ (h2 t) (n2 t) D2 (hfick2 t ht) hx,
      integral_velAct_add μV hq21 hj235,
      integral_collOp_eq μV 0 P.d21 0 (g2 t) (g1 t) x (integrable_zero _ _ _)
        (hg2_int t ht x hx),
      integral_interOp_eq μV P.alpha235 P.nu235 (g3 t) g5 x P.kernels_integrable.2.2.1,
      hn1_eq t ht x hx, hn2_eq t ht x hx, hn3_eq t ht x hx, hn5_eq x hx]; ring
  · have hq35 := integrable_collOp_const μV 0 P.d35 0 (g3 t) g5 x
      (integrable_zero _ _ _) (hg3_int t ht x hx)
    have hj312 := integrable_interOp_const μV P.alpha312 P.nu312 (g1 t) (g2 t) x
      P.kernels_integrable.2.2.2
    rw [(hmom3 t ht x hx).deriv,
      neg_fderivDivergence_eq_doubleDiv μV vel hΩ (h3 t) (n3 t) D3 (hfick3 t ht) hx,
      integral_velAct_add μV hq35 hj312,
      integral_collOp_eq μV 0 P.d35 0 (g3 t) g5 x (integrable_zero _ _ _)
        (hg3_int t ht x hx),
      integral_interOp_eq μV P.alpha312 P.nu312 (g1 t) (g2 t) x P.kernels_integrable.2.2.2,
      hn1_eq t ht x hx, hn2_eq t ht x hx, hn3_eq t ht x hx, hn5_eq x hx]; ring

/-- Chapman--Enskog derivation of `IsMacroLin2Sol` (`\eqref{S2_Lin}`) from the `u`-integrated
moment balances and leading-order Fick closures. -/
theorem isMacroLin2Sol_of_chapmanEnskog {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) [SFinite μV] (vel : V → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n))}
    {g4 g5 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
    {g1 g2 g3 h1 h2 h3 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
    {n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ} {n2Star n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg1_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g1 t x)) (velActMeasure μV))
    (hg2_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g2 t x)) (velActMeasure μV))
    (hg3_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (g3 t x)) (velActMeasure μV))
    (hf2s_int : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      Integrable (Function.uncurry (P.f2Star t x)) (velActMeasure μV))
    (hn1_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g1 t) x = n1 t x)
    (hn2_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g2 t) x = n2 t x)
    (hn3_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (g3 t) x = n3 t x)
    (hn4_eq : ∀ x ∈ Ω, macroDensity μV g4 x = n4 x)
    (hn5_eq : ∀ x ∈ Ω, macroDensity μV g5 x = n5 x)
    (hn2s_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, macroDensity μV (P.f2Star t) x = n2Star t x)
    (hmom1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n1 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d12) (fun _ _ _ _ ↦ 0)
            (g1 t) (g2 t) x v u +
          collOp μV (fun _ _ _ _ ↦ P.mu13) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps13)
            (g1 t) (g3 t) x v u +
          collOp μV (fun _ _ _ _ ↦ P.mu14) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps14)
            (g1 t) g4 x v u) ∂μV) t)
    (hmom2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n2 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h2 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d21) (fun _ _ _ _ ↦ 0)
            (g2 t) (g1 t) x v u +
          interOp μV (fun _ _ _ _ ↦ P.alpha235) (fun _ _ _ _ ↦ P.nu235)
            (g3 t) g5 x v u +
          selfRegOp P.kappa2 (P.f2Star t) (g2 t) x v u) ∂μV) t)
    (hmom3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ n3 s x)
      (-(fderivDivergence (fun y ↦ ∫ u in activitySet, ∫ v, h3 t y v u • vel v ∂μV) x) +
        ∫ v, (∫ u in activitySet,
          collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d35) (fun _ _ _ _ ↦ 0)
            (g3 t) g5 x v u +
          collOp μV (fun _ _ _ _ ↦ P.mu32) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps32)
            (g3 t) (g2 t) x v u +
          interOp μV (fun _ _ _ _ ↦ P.alpha322) (fun _ _ _ _ ↦ P.nu322)
            (g2 t) (g2 t) x v u) ∂μV) t)
    (hfick1 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h1 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n1 t z • D1 z) y)
    (hfick2 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h2 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n2 t z • D2 z) y)
    (hfick3 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ω,
      -(∫ u in activitySet, ∫ v, h3 t y v u • vel v ∂μV) = matrixDiv (fun z ↦ n3 t z • D3 z) y) :
    IsMacroLin2Sol μV Ω D1 D2 D3 P n4 n5 n2Star n1 n2 n3 := by
  refine ⟨macro_tumor_eq1_of_mom μV vel hΩ D1 P.d12 P.mu13 P.mu14 P.eps13 P.eps14
    P.kernels_integrable.1 P.kernels_integrable.2.1 g4 g1 g2 g3 h1 n4 n1 n2 n3 hg1_int
    hn1_eq hn2_eq hn3_eq hn4_eq hmom1 hfick1, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have hq21 := integrable_collOp_const μV 0 P.d21 0 (g2 t) (g1 t) x
      (integrable_zero _ _ _) (hg2_int t ht x hx)
    have hj235 := integrable_interOp_const μV P.alpha235 P.nu235 (g3 t) g5 x
      P.kernels_integrable.2.2.2.1
    have hk2 := integrable_selfRegOp μV P.kappa2 (P.f2Star t) (g2 t) x
      (hg2_int t ht x hx) (hf2s_int t ht x hx)
    rw [(hmom2 t ht x hx).deriv,
      neg_fderivDivergence_eq_doubleDiv μV vel hΩ (h2 t) (n2 t) D2 (hfick2 t ht) hx,
      integral_velAct_add3 μV hq21 hj235 hk2,
      integral_collOp_eq μV 0 P.d21 0 (g2 t) (g1 t) x (integrable_zero _ _ _)
        (hg2_int t ht x hx),
      integral_interOp_eq μV P.alpha235 P.nu235 (g3 t) g5 x P.kernels_integrable.2.2.2.1,
      integral_selfRegOp_eq μV P.kappa2 (P.f2Star t) (g2 t) x
        (hg2_int t ht x hx) (hf2s_int t ht x hx),
      hn1_eq t ht x hx, hn2_eq t ht x hx, hn3_eq t ht x hx, hn5_eq x hx, hn2s_eq t ht x hx]; ring
  · have hq35 := integrable_collOp_const μV 0 P.d35 0 (g3 t) g5 x
      (integrable_zero _ _ _) (hg3_int t ht x hx)
    have hq32 := integrable_collOp_const μV P.mu32 0 P.eps32 (g3 t) (g2 t) x
      P.kernels_integrable.2.2.1 (hg3_int t ht x hx)
    have hj322 := integrable_interOp_const μV P.alpha322 P.nu322 (g2 t) (g2 t) x
      P.kernels_integrable.2.2.2.2
    rw [(hmom3 t ht x hx).deriv,
      neg_fderivDivergence_eq_doubleDiv μV vel hΩ (h3 t) (n3 t) D3 (hfick3 t ht) hx,
      integral_velAct_add3 μV hq35 hq32 hj322,
      integral_collOp_eq μV 0 P.d35 0 (g3 t) g5 x (integrable_zero _ _ _)
        (hg3_int t ht x hx),
      integral_collOp_eq μV P.mu32 0 P.eps32 (g3 t) (g2 t) x P.kernels_integrable.2.2.1
        (hg3_int t ht x hx),
      integral_interOp_eq μV P.alpha322 P.nu322 (g2 t) (g2 t) x P.kernels_integrable.2.2.2.2,
      hn2_eq t ht x hx, hn3_eq t ht x hx, hn5_eq x hx]; ring

end LinearDiffusionDerivation

/-! ### 4. Nonlinear Cross-Diffusion Derivation (`Manuscript.tex:397-492`) -/
section CrossDiffusionDerivation
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Quasi-steady `O(ε)` immune activation/deactivation balance (`\eqref{0order_rel}` and
`\eqref{rel_crosdiff}`, `Manuscript.tex:447-456`). -/
theorem crossDiff_quasiSteady_iff {d21 d35 alpha235 beta235 alpha312 beta312 n1 n2 n3 n5 N : ℝ}
    (hcons235 : alpha235 * beta235 = d35) (hcons312 : alpha312 * beta312 = d21)
    (hd35 : d35 * n5 ≠ 0) (hden : d35 * n5 + d21 * n1 ≠ 0) (hN : N = n2 + n3) :
    ((-d21 * n1 * n2 + alpha235 * beta235 * n3 * n5 = 0 ∧
        -d35 * n3 * n5 + alpha312 * beta312 * n1 * n2 = 0) ↔
      n3 = d21 * n1 * n2 / (d35 * n5)) ∧
    (n3 = d21 * n1 * n2 / (d35 * n5) ↔
      n2 = (d35 * n5 / (d35 * n5 + d21 * n1)) * N ∧
        n3 = (d21 * n1 / (d35 * n5 + d21 * n1)) * N) := by
  have hd35' : d35 ≠ 0 := left_ne_zero_of_mul hd35
  have hn5' : n5 ≠ 0 := right_ne_zero_of_mul hd35
  have hcons1 : alpha235 * beta235 * n3 * n5 = (d35 * n5) * n3 := by
    calc alpha235 * beta235 * n3 * n5 = (alpha235 * beta235) * (n3 * n5) := by ring
      _ = d35 * (n3 * n5) := by rw [hcons235]
      _ = (d35 * n5) * n3 := by ring
  have hcons2 : alpha312 * beta312 * n1 * n2 = (d21 * n1) * n2 := by
    calc alpha312 * beta312 * n1 * n2 = (alpha312 * beta312) * (n1 * n2) := by ring
      _ = d21 * (n1 * n2) := by rw [hcons312]
      _ = (d21 * n1) * n2 := by ring
  refine ⟨⟨fun ⟨h1, _⟩ ↦ ?_, fun h3 ↦ ⟨?_, ?_⟩⟩, ⟨fun h3 ↦ ⟨?_, ?_⟩, fun ⟨h2, h3⟩ ↦ ?_⟩⟩
  · rw [hcons1] at h1; rw [eq_div_iff hd35]; linear_combination h1
  · rw [hcons1, h3]; field_simp [hd35', hn5']; ring
  · rw [hcons2, h3]; field_simp [hd35', hn5']; ring
  · rw [hN, h3]; field_simp [hd35', hn5', hden]
  · rw [hN, h3]; field_simp [hd35', hn5', hden]
  · rw [h2, h3]; field_simp [hd35', hn5', hden]

/-- Nonlinear cross-diffusion tensor for the total immune population (`Manuscript.tex:489`). -/
def crossEffectiveDiff {n : ℕ} (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d21 d35 : ℝ) (n1 n5 : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (d35 * n5 x + d21 * n1 x)⁻¹ • ((d35 * n5 x) • D2 x + (d21 * n1 x) • D3 x)
theorem crossEffectiveDiff_def {n : ℕ}
    (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d21 d35 : ℝ) (n1 n5 : EuclideanSpace ℝ (Fin n) → ℝ) :
    crossEffectiveDiff D2 D3 d21 d35 n1 n5 = fun x ↦
      (d35 * n5 x + d21 * n1 x)⁻¹ • ((d35 * n5 x) • D2 x + (d21 * n1 x) • D3 x) := by
  funext x; rw [crossEffectiveDiff]
@[simp] theorem crossEffectiveDiff_apply {n : ℕ}
    (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d21 d35 : ℝ) (n1 n5 : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    crossEffectiveDiff D2 D3 d21 d35 n1 n5 x =
      (d35 * n5 x + d21 * n1 x)⁻¹ • ((d35 * n5 x) • D2 x + (d21 * n1 x) • D3 x) := by
  rw [crossEffectiveDiff_def]

/-- Reduction of `crossEffectiveDiff` to linear diffusion when `𝔻₂(x) = 𝔻₃(x)`
(`Manuscript.tex:492`). -/
theorem crossEffectiveDiff_eq_of_D2_eq_D3 {n : ℕ}
    {D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {d21 d35 : ℝ} {n1 n5 : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hD : D2 x = D3 x) (hden : d35 * n5 x + d21 * n1 x ≠ 0) :
    crossEffectiveDiff D2 D3 d21 d35 n1 n5 x = D2 x := by
  rw [crossEffectiveDiff_apply, hD, ← add_smul, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Macroscopic two-component tumor--immune system with nonlinear cross-diffusion
(`\eqref{CrosDif_macro}`, `Manuscript.tex:481-490`). -/
structure IsMacroCrossSol {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : ConservativeKineticParams μV) (n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ)
    (n1 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
      (n1 t x * N t x / (P.d35 * n5 x + P.d21 * n1 t x)) *
        (P.d21 * avgCreatedColl μV P.eps13 * P.mu13 * n1 t x - P.d12 * P.d35 * n5 x) +
        avgCreatedColl μV P.eps14 * P.mu14 * n1 t x * n4 x
  eqN : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ N s x) t -
      doubleDiv (fun y ↦ N t y • crossEffectiveDiff D2 D3 P.d21 P.d35 (n1 t) n5 y) x = 0

private lemma doubleDiv_congr_eventuallyEq {n : ℕ}
    {H K : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hHK : H =ᶠ[𝓝 x] K) : doubleDiv H x = doubleDiv K x := by
  rw [doubleDiv_apply, doubleDiv_apply]
  refine fderivDivergence_congr_eventuallyEq
    ((eventually_eventually_nhds.mpr hHK).mono fun y hy ↦ ?_)
  have hy' : H =ᶠ[𝓝 y] K := hy
  ext i; rw [matrixDiv_coord, matrixDiv_coord]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    ((hy'.fun_comp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)).fderiv_eq)

private lemma doubleDiv_add {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    doubleDiv (fun y ↦ F y + G y) x = doubleDiv F x + doubleDiv G x := by
  have hcongr : matrixDiv (fun y ↦ F y + G y) =ᶠ[𝓝 x] fun y ↦ matrixDiv F y + matrixDiv G y := by
    refine (((hF.eventually (by norm_num) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 F y)).and
      (hG.eventually (by norm_num) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G y)).mono
        fun y ⟨hFy, hGy⟩ ↦ ?_
    ext i; rw [PiLp.add_apply, matrixDiv_coord, matrixDiv_coord, matrixDiv_coord,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hFij := (matrixEntryCLM n i j).differentiableAt.comp y (hFy.differentiableAt (by norm_num))
    have hGij := (matrixEntryCLM n i j).differentiableAt.comp y (hGy.differentiableAt (by norm_num))
    change fderiv ℝ ((matrixEntryCLM n i j) ∘ F + (matrixEntryCLM n i j) ∘ G) y _ =
      fderiv ℝ ((matrixEntryCLM n i j) ∘ F) y _ + fderiv ℝ ((matrixEntryCLM n i j) ∘ G) y _
    rw [(hFij.hasFDerivAt.add hGij.hasFDerivAt).fderiv, add_apply]
  rw [doubleDiv_apply, fderivDivergence_congr_eventuallyEq hcongr, fderivDivergence_add
    ((contDiffAt_matrixDiv (k := 1) hF).differentiableAt one_ne_zero)
    ((contDiffAt_matrixDiv (k := 1) hG).differentiableAt one_ne_zero),
    doubleDiv_apply, doubleDiv_apply]

/-- Chapman--Enskog derivation of `IsMacroCrossSol` (`\eqref{CrosDif_macro}`) from
`\eqref{cross_Tumor}`, `\eqref{cross_pi_equa_4}`, and `\eqref{rel_crosdiff}`. -/
theorem isMacroCrossSol_of_chapmanEnskog {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : ConservativeKineticParams μV} {n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ}
    {n1 n2 n3 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hN_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, N t x = n2 t x + n3 t x)
    (hrel : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      n2 t x = (P.d35 * n5 x / (P.d35 * n5 x + P.d21 * n1 t x)) * N t x ∧
        n3 t x = (P.d21 * n1 t x / (P.d35 * n5 x + P.d21 * n1 t x)) * N t x)
    (htumor : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
        -P.d12 * n1 t x * n2 t x + P.mu13 * avgCreatedColl μV P.eps13 * n1 t x * n3 t x +
          P.mu14 * avgCreatedColl μV P.eps14 * n1 t x * n4 x)
    (himm2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ n2 s x) (doubleDiv (fun y ↦ n2 t y • D2 y) x) t)
    (himm3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ n3 s x) (doubleDiv (fun y ↦ n3 t y • D3 y) x) t)
    (hn2_reg : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ContDiffAt ℝ 2 (n2 t) x)
    (hn3_reg : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ContDiffAt ℝ 2 (n3 t) x)
    (hD2_reg : ∀ x ∈ Ω, ContDiffAt ℝ 2 D2 x) (hD3_reg : ∀ x ∈ Ω, ContDiffAt ℝ 2 D3 x) :
    IsMacroCrossSol μV Ω D1 D2 D3 P n4 n5 n1 N := by
  refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · obtain ⟨h2, h3⟩ := hrel t ht x hx
    rw [htumor t ht x hx, h2, h3]; ring
  · have hdN : HasDerivAt (fun s ↦ N s x)
        (doubleDiv (fun y ↦ n2 t y • D2 y) x + doubleDiv (fun y ↦ n3 t y • D3 y) x) t :=
      ((himm2 t ht x hx).add (himm3 t ht x hx)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hN_eq s hs x hx)
    have hcongr : (fun y ↦ N t y • crossEffectiveDiff D2 D3 P.d21 P.d35 (n1 t) n5 y) =ᶠ[𝓝 x]
        fun y ↦ n2 t y • D2 y + n3 t y • D3 y := by
      refine eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_
      dsimp only; obtain ⟨h2, h3⟩ := hrel t ht y hy
      rw [h2, h3, crossEffectiveDiff_apply]; simp only [smul_add, smul_smul]
      congr 1 <;> apply congrArg (· • _) <;> ring
    have hdd : doubleDiv (fun y ↦ N t y • crossEffectiveDiff D2 D3 P.d21 P.d35 (n1 t) n5 y) x =
        doubleDiv (fun y ↦ n2 t y • D2 y) x + doubleDiv (fun y ↦ n3 t y • D3 y) x := by
      rw [doubleDiv_congr_eventuallyEq hcongr]
      exact doubleDiv_add ((hn2_reg t ht x hx).smul (hD2_reg x hx))
        ((hn3_reg t ht x hx).smul (hD3_reg x hx))
    rw [hdN.deriv, hdd, sub_self]

end CrossDiffusionDerivation

/-! ### 5. Nonlinear Self-Diffusion Derivation (`Manuscript.tex:494-580`) -/
section SelfDiffusionDerivation
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Quasi-steady `O(ε)` passive immune proliferation balance (`\eqref{n3_nonlin}` and
`\eqref{rel_selfdiff}`, `Manuscript.tex:534-544`). -/
theorem selfDiff_quasiSteady_iff {d35 mu32 m32 alpha322 beta322 n2 n3 n5 N : ℝ}
    (hprol : mu32 * m32 = alpha322 * beta322)
    (hd35 : d35 * n5 ≠ 0) (hden : d35 * n5 + mu32 * m32 * N ≠ 0) (hN : N = n2 + n3) :
    (-d35 * n3 * n5 + alpha322 * beta322 * n2 ^ 2 + mu32 * m32 * n2 * n3 = 0 ↔
      n3 = mu32 * m32 * n2 * N / (d35 * n5)) ∧
    (n3 = mu32 * m32 * n2 * N / (d35 * n5) ↔
      n2 = (d35 * n5 / (d35 * n5 + mu32 * m32 * N)) * N ∧
        n3 = (mu32 * m32 / (d35 * n5 + mu32 * m32 * N)) * N ^ 2) := by
  have hd35' : d35 ≠ 0 := left_ne_zero_of_mul hd35
  have hn5' : n5 ≠ 0 := right_ne_zero_of_mul hd35
  have hbal : -d35 * n3 * n5 + alpha322 * beta322 * n2 ^ 2 + mu32 * m32 * n2 * n3 =
      -(d35 * n5) * n3 + mu32 * m32 * n2 * N := by rw [← hprol, hN]; ring
  have hmul_of : n3 = mu32 * m32 * n2 * N / (d35 * n5) →
      (d35 * n5 + mu32 * m32 * N) * n2 = d35 * n5 * N := fun h3 ↦ by
    calc (d35 * n5 + mu32 * m32 * N) * n2 = d35 * n5 * n2 + mu32 * m32 * n2 * N := by ring
      _ = d35 * n5 * n2 + (mu32 * m32 * n2 * N / (d35 * n5)) * (d35 * n5) := by
          field_simp [hd35', hn5']
      _ = d35 * n5 * (n2 + n3) := by rw [← h3]; ring
      _ = d35 * n5 * N := by rw [← hN]
  refine ⟨⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩, ⟨fun h3 ↦ ⟨?_, ?_⟩, fun ⟨h2, h3⟩ ↦ ?_⟩⟩
  · rw [hbal] at h1; rw [eq_div_iff hd35]; linear_combination -h1
  · rw [hbal, h3]; field_simp [hd35', hn5']; ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden]; linear_combination hmul_of h3
  · have h2 : n2 = (d35 * n5 / (d35 * n5 + mu32 * m32 * N)) * N := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]; linear_combination hmul_of h3
    rw [h3, h2]; field_simp [hd35', hn5', hden]
  · rw [h3, h2]; field_simp [hd35', hn5', hden]

/-- Nonlinear self-diffusion tensor for the total immune population (`Manuscript.tex:576`). -/
def selfEffectiveDiff {n : ℕ} (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d35 mu32 m32 : ℝ) (N n5 : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (d35 * n5 x + mu32 * m32 * N x)⁻¹ • ((d35 * n5 x) • D2 x + (mu32 * m32 * N x) • D3 x)
theorem selfEffectiveDiff_def {n : ℕ}
    (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d35 mu32 m32 : ℝ) (N n5 : EuclideanSpace ℝ (Fin n) → ℝ) :
    selfEffectiveDiff D2 D3 d35 mu32 m32 N n5 = fun x ↦
      (d35 * n5 x + mu32 * m32 * N x)⁻¹ • ((d35 * n5 x) • D2 x + (mu32 * m32 * N x) • D3 x) := by
  funext x; rw [selfEffectiveDiff]
@[simp] theorem selfEffectiveDiff_apply {n : ℕ}
    (D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (d35 mu32 m32 : ℝ) (N n5 : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    selfEffectiveDiff D2 D3 d35 mu32 m32 N n5 x =
      (d35 * n5 x + mu32 * m32 * N x)⁻¹ • ((d35 * n5 x) • D2 x + (mu32 * m32 * N x) • D3 x) := by
  rw [selfEffectiveDiff_def]

/-- Reduction of `selfEffectiveDiff` to linear diffusion when `𝔻₂(x) = 𝔻₃(x)`
(`Manuscript.tex:580`). -/
theorem selfEffectiveDiff_eq_of_D2_eq_D3 {n : ℕ}
    {D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {d35 mu32 m32 : ℝ} {N n5 : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hD : D2 x = D3 x) (hden : d35 * n5 x + mu32 * m32 * N x ≠ 0) :
    selfEffectiveDiff D2 D3 d35 mu32 m32 N n5 x = D2 x := by
  rw [selfEffectiveDiff_apply, hD, ← add_smul, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Macroscopic two-component tumor--immune system with nonlinear self-diffusion
(`\eqref{NonLin_macro}`, `Manuscript.tex:570-578`, with exact `-d₂₁` from `\eqref{self_TumorActive}`
at `Manuscript.tex:509`; coincides with printed `-d₁₂` at `Manuscript.tex:576` when `d₁₂ = d₂₁`). -/
structure IsMacroNonlinSol {V : Type*} [MeasurableSpace V] {n : ℕ} (μV : Measure V)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n)))
    (n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ) (n2Star : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (n1 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
      (n1 t x * N t x / (P.d35 * n5 x + P.mu32 * avgCreatedColl μV P.eps32 * N t x)) *
        (avgCreatedColl μV P.eps13 * avgCreatedColl μV P.eps32 * P.mu13 * P.mu32 * N t x -
          P.d12 * P.d35 * n5 x) +
        P.mu14 * avgCreatedColl μV P.eps14 * n1 t x * n4 x
  eqN : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ N s x) t - doubleDiv (fun y ↦ N t y • selfEffectiveDiff D2 D3 P.d35
      P.mu32 (avgCreatedColl μV P.eps32) (N t) n5 y) x =
      (N t x / (P.d35 * n5 x + N t x * (P.mu32 * avgCreatedColl μV P.eps32))) *
        (-P.d21 * P.d35 * n5 x * n1 t x + P.mu32 * avgCreatedColl μV P.eps32 * P.alpha235 *
          avgCreatedInter μV P.nu235 * n5 x * N t x - P.kappa2 * P.d35 * n5 x) +
        P.kappa2 * n2Star t x

/-- Chapman--Enskog derivation of `IsMacroNonlinSol` (`\eqref{NonLin_macro}`) from
`\eqref{self_TumorActive}`, `\eqref{self_pi_equa_4}`, and `\eqref{rel_selfdiff}`
without assuming `d₁₂ = d₂₁`. -/
theorem isMacroNonlinSol_of_chapmanEnskog {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n))}
    {n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ} {n2Star n1 n2 n3 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hN_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, N t x = n2 t x + n3 t x)
    (hrel : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      n2 t x = (P.d35 * n5 x / (P.d35 * n5 x + P.mu32 * avgCreatedColl μV P.eps32 * N t x)) *
          N t x ∧
        n3 t x = (P.mu32 * avgCreatedColl μV P.eps32 /
          (P.d35 * n5 x + P.mu32 * avgCreatedColl μV P.eps32 * N t x)) * N t x ^ 2)
    (htumor : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      deriv (fun s ↦ n1 s x) t - doubleDiv (fun y ↦ n1 t y • D1 y) x =
        -P.d12 * n1 t x * n2 t x + P.mu13 * avgCreatedColl μV P.eps13 * n1 t x * n3 t x +
          P.mu14 * avgCreatedColl μV P.eps14 * n1 t x * n4 x)
    (himm2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ n2 s x) (doubleDiv (fun y ↦ n2 t y • D2 y) x +
        (-P.d21 * n1 t x * n2 t x + P.alpha235 * avgCreatedInter μV P.nu235 * n3 t x * n5 x -
          P.kappa2 * (n2 t x - n2Star t x))) t)
    (himm3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ n3 s x) (doubleDiv (fun y ↦ n3 t y • D3 y) x) t)
    (hn2_reg : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ContDiffAt ℝ 2 (n2 t) x)
    (hn3_reg : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ContDiffAt ℝ 2 (n3 t) x)
    (hD2_reg : ∀ x ∈ Ω, ContDiffAt ℝ 2 D2 x) (hD3_reg : ∀ x ∈ Ω, ContDiffAt ℝ 2 D3 x) :
    IsMacroNonlinSol μV Ω D1 D2 D3 P n4 n5 n2Star n1 N := by
  refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · obtain ⟨h2, h3⟩ := hrel t ht x hx
    rw [htumor t ht x hx, h2, h3]; ring
  · have hdN : HasDerivAt (fun s ↦ N s x)
        ((doubleDiv (fun y ↦ n2 t y • D2 y) x + doubleDiv (fun y ↦ n3 t y • D3 y) x) +
          (-P.d21 * n1 t x * n2 t x + P.alpha235 * avgCreatedInter μV P.nu235 * n3 t x * n5 x -
            P.kappa2 * (n2 t x - n2Star t x))) t :=
      (((himm2 t ht x hx).add (himm3 t ht x hx)).congr_deriv (by ring)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hN_eq s hs x hx)
    have hcongr : (fun y ↦ N t y • selfEffectiveDiff D2 D3 P.d35
        P.mu32 (avgCreatedColl μV P.eps32) (N t) n5 y) =ᶠ[𝓝 x]
        fun y ↦ n2 t y • D2 y + n3 t y • D3 y := by
      refine eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_
      dsimp only; obtain ⟨h2, h3⟩ := hrel t ht y hy
      rw [h2, h3, selfEffectiveDiff_apply]; simp only [smul_add, smul_smul]
      congr 1 <;> apply congrArg (· • _) <;> ring
    have hdd : doubleDiv (fun y ↦ N t y • selfEffectiveDiff D2 D3 P.d35
        P.mu32 (avgCreatedColl μV P.eps32) (N t) n5 y) x =
        doubleDiv (fun y ↦ n2 t y • D2 y) x + doubleDiv (fun y ↦ n3 t y • D3 y) x := by
      rw [doubleDiv_congr_eventuallyEq hcongr]
      exact doubleDiv_add ((hn2_reg t ht x hx).smul (hD2_reg x hx))
        ((hn3_reg t ht x hx).smul (hD3_reg x hx))
    obtain ⟨h2, h3⟩ := hrel t ht x hx
    rw [hdN.deriv, hdd, add_sub_cancel_left, h2, h3]
    rw [show P.d35 * n5 x + N t x * (P.mu32 * avgCreatedColl μV P.eps32) =
      P.d35 * n5 x + P.mu32 * avgCreatedColl μV P.eps32 * N t x by ring]
    ring

/-- Under `P.d12 = P.d21` (`Manuscript.tex:610`), `IsMacroNonlinSol.eqN` matches the printed
`-\bar{d}_{12}\bar{d}_{35} n_5 n_1` term in `\eqref{NonLin_macro}` (`Manuscript.tex:576`). -/
theorem isMacroNonlinSol_eqN_printed_of_d12_eq_d21 {V : Type*} [MeasurableSpace V] {n : ℕ}
    {μV : Measure V} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D1 D2 D3 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n))}
    {n4 n5 : EuclideanSpace ℝ (Fin n) → ℝ} {n2Star n1 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsMacroNonlinSol μV Ω D1 D2 D3 P n4 n5 n2Star n1 N) (hd12 : P.d12 = P.d21)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    deriv (fun s ↦ N s x) t - doubleDiv (fun y ↦ N t y • selfEffectiveDiff D2 D3 P.d35
      P.mu32 (avgCreatedColl μV P.eps32) (N t) n5 y) x =
      (N t x / (P.d35 * n5 x + N t x * (P.mu32 * avgCreatedColl μV P.eps32))) *
        (-P.d12 * P.d35 * n5 x * n1 t x + P.mu32 * avgCreatedColl μV P.eps32 * P.alpha235 *
          avgCreatedInter μV P.nu235 * n5 x * N t x - P.kappa2 * P.d35 * n5 x) +
        P.kappa2 * n2Star t x := by
  rw [hd12]; exact hsol.eqN t ht x hx

end SelfDiffusionDerivation

end Papers.arxiv_2410_17420
