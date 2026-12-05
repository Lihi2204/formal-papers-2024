module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Papers.arxiv_2410_12994.FredholmOperators

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# RKHS Evaluation Functionals, Fredholm Eigensolutions, and Continuous Separable Shape Tensors

Formalizes Section 2.1 (`\label{sec:e_solns}`, lines 388–468) and Section 2.1.1 (lines 469–481) of
Zachary Grey, Nicholas Fisher, and Andrew Glaws, *Explainable Binary Classification of Separable
Shape Ensembles* (`arXiv:2410.12994v1`).

## Main declarations

* `dirEvalFunctional`, `rkhsDirEvalCLM`, `rkhsDirEvalBilinear`, `rkhsDirEval_eq_inner`,
  `rkhsOfContinuousDirEval`: Definition 1.
* `dualCoeffVec`, `unnormalizedEigenfunc`, `normalizedEigenfunc`, `eigenfunc_iff_dual_eigenvector`,
  `orthonormal_normalizedEigenfunc`, `exists_orthonormal_cloEigenfuncs`,
  `clo_eigensolutions_of_mem_lipschitzCurveSpace`: Theorem 1.
* `continuousSeparableShapeTensor`, `landmarkMatrix_continuousSeparableShapeTensor`,
  `evalPolynomialCurve`, `exists_polynomialCurve_near_continuousOn`: Section 2.1.1.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2410_12994

open Matrix MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace MatrixOrder

/-! ### Definition 1: Vector-Valued RKHS Directional Evaluation Functionals -/

section DirEval
variable {α : Type*} {d : ℕ}

/-- Directional evaluation functional $f_s^{\boldsymbol{\alpha}}(\boldsymbol{\tau}) \coloneqq
\boldsymbol{\alpha} \cdot \boldsymbol{\tau}(s)$. -/
def dirEvalFunctional (s : α) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) : ℝ := ⟪α_vec, τ s⟫_ℝ
theorem dirEvalFunctional_def (s : α) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) : dirEvalFunctional s α_vec τ = ⟪α_vec, τ s⟫_ℝ := rfl
@[simp, grind =]
theorem dirEvalFunctional_apply (s : α) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) :
    dirEvalFunctional s α_vec τ = ∑ j : Fin d, α_vec j * τ s j := by
  rw [dirEvalFunctional, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
theorem dirEvalFunctional_add_vec (s : α) (α₁ α₂ : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) :
    dirEvalFunctional s (α₁ + α₂) τ = dirEvalFunctional s α₁ τ + dirEvalFunctional s α₂ τ :=
  inner_add_left _ _ _
theorem dirEvalFunctional_smul_vec (s : α) (r : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) :
    dirEvalFunctional s (r • α_vec) τ = r * dirEvalFunctional s α_vec τ :=
  real_inner_smul_left _ _ _
end DirEval

section RKHSEval
variable (H : Type*) {α : Type*} {d : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linear directional evaluation functional $f_s^{\boldsymbol{\alpha}} \in
\mathcal{H}_d^*$ on an $\mathbb{R}^d$-valued RKHS. -/
def rkhsDirEvalCLM [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) : H →L[ℝ] ℝ :=
  (innerSL ℝ α_vec).comp (RKHS.eval H s)
theorem rkhsDirEvalCLM_def [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) :
    rkhsDirEvalCLM H s α_vec = (innerSL ℝ α_vec).comp (RKHS.eval H s) := rfl
@[simp, grind =]
theorem rkhsDirEvalCLM_apply [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) (τ : H) :
    rkhsDirEvalCLM H s α_vec τ = dirEvalFunctional s α_vec τ := by
  simp [rkhsDirEvalCLM, dirEvalFunctional]

/-- Continuous bilinear directional evaluation $(\boldsymbol{\alpha}, \boldsymbol{\tau}) \mapsto
\boldsymbol{\alpha} \cdot \boldsymbol{\tau}(s)$ at $s \in \alpha$. -/
def rkhsDirEvalBilinear [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) : EuclideanSpace ℝ (Fin d) →L[ℝ] H →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H (EuclideanSpace ℝ (Fin d)) ℝ).flip (RKHS.eval H s)).comp
    (innerSL ℝ)
theorem rkhsDirEvalBilinear_def [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) :
    rkhsDirEvalBilinear H s α_vec = rkhsDirEvalCLM H s α_vec := rfl
@[simp, grind =]
theorem rkhsDirEvalBilinear_apply [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) (τ : H) :
    rkhsDirEvalBilinear H s α_vec τ = dirEvalFunctional s α_vec τ :=
  rkhsDirEvalCLM_apply H s α_vec τ

/-- Riesz reproducing representation $f_s^{\boldsymbol{\alpha}}(\boldsymbol{\tau}) =
\langle K_s \boldsymbol{\alpha}, \boldsymbol{\tau} \rangle_{\mathcal{H}_d}$. -/
theorem rkhsDirEval_eq_inner [CompleteSpace H] [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))]
    (s : α) (α_vec : EuclideanSpace ℝ (Fin d)) (τ : H) :
    rkhsDirEvalCLM H s α_vec τ = ⟪RKHS.kerFun H s α_vec, τ⟫_ℝ := by
  rw [rkhsDirEvalCLM_apply, dirEvalFunctional, RKHS.kerFun_inner]

theorem continuous_rkhsDirEvalCLM_vec [RKHS ℝ H α (EuclideanSpace ℝ (Fin d))] (s : α) (τ : H) :
    Continuous fun α_vec : EuclideanSpace ℝ (Fin d) ↦ rkhsDirEvalCLM H s α_vec τ := by
  simp_rw [rkhsDirEvalCLM_apply, dirEvalFunctional]; exact continuous_id.inner continuous_const
end RKHSEval

/-- Converse construction of an $\mathbb{R}^d$-valued RKHS from continuity of all directional
evaluation functionals. -/
@[instance_reducible]
def rkhsOfContinuousDirEval {H α : Type*} {d : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeLin : H →ₗ[ℝ] (α → EuclideanSpace ℝ (Fin d))) (h_inj : Function.Injective coeLin)
    (h_cont : ∀ (s : α) (α_vec : EuclideanSpace ℝ (Fin d)),
      Continuous fun τ : H ↦ ⟪α_vec, coeLin τ s⟫_ℝ) :
    RKHS ℝ H α (EuclideanSpace ℝ (Fin d)) where
  coeCLM :=
    { toLinearMap := coeLin
      cont := continuous_pi fun s ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <|
        continuous_pi fun j ↦ by
          simpa [PiLp.inner_apply] using h_cont s (WithLp.toLp 2 (Pi.single j (1 : ℝ))) }
  coeCLM_injective := h_inj

/-! ### Curve Gram Matrix Properties and Dual Eigenproblem Reduction -/

section DualEigenproblem
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Symmetry of $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle$. -/
theorem isSymm_curveGramMatrix {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) :
    (curveGramMatrix μ τ).IsSymm := by
  ext i j; simp only [transpose_apply, curveGramMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Bilinear form identity for $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle$. -/
theorem dotProduct_curveGramMatrix_mulVec {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ) (x y : Fin d → ℝ) :
    x ⬝ᵥ (curveGramMatrix μ τ *ᵥ y) =
      ∫ u, (∑ i : Fin d, x i * τ u i) * (∑ j : Fin d, y j * τ u j) ∂μ := by
  have h_exp (u : α) : (∑ i : Fin d, x i * τ u i) * (∑ j : Fin d, y j * τ u j) =
      ∑ i : Fin d, ∑ j : Fin d, (x i * y j) * (τ u i * τ u j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h_exp]; rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (h_int i j).const_mul (x i * y j)]
  simp only [dotProduct, mulVec, curveGramMatrix_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, integral_finsetSum _ fun j _ ↦ (h_int i j).const_mul (x i * y j)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]; ring

/-- $L^2(\mu)$ inner product of directional evaluation functionals as a Gram quadratic form. -/
theorem integral_dirEvalFunctional_mul {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (α_vec β_vec : EuclideanSpace ℝ (Fin d)) :
    (∫ u, dirEvalFunctional u α_vec τ * dirEvalFunctional u β_vec τ ∂μ) =
      α_vec.ofLp ⬝ᵥ (curveGramMatrix μ τ *ᵥ β_vec.ofLp) := by
  rw [dotProduct_curveGramMatrix_mulVec μ τ h_int]; simp only [dirEvalFunctional_apply]

/-- Positive semidefiniteness of $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle$. -/
theorem posSemidef_curveGramMatrix {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ) :
    (curveGramMatrix μ τ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [isHermitian_iff_isSymm] using isSymm_curveGramMatrix μ τ, fun x ↦ ?_⟩
  change 0 ≤ x ⬝ᵥ (curveGramMatrix μ τ *ᵥ x); rw [dotProduct_curveGramMatrix_mulVec μ τ h_int x x]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Positive definiteness criterion for $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau}
\rangle$. -/
theorem posDef_curveGramMatrix_iff {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ) :
    (curveGramMatrix μ τ).PosDef ↔
      ∀ α_vec : Fin d → ℝ, α_vec ≠ 0 → 0 < ∫ u, (∑ j : Fin d, α_vec j * τ u j) ^ 2 ∂μ := by
  rw [posDef_iff_dotProduct_mulVec]
  have hHerm : (curveGramMatrix μ τ).IsHermitian := by
    simpa [isHermitian_iff_isSymm] using isSymm_curveGramMatrix μ τ
  simp only [hHerm, true_and]; refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  change 0 < x ⬝ᵥ (curveGramMatrix μ τ *ᵥ x) ↔ _
  rw [dotProduct_curveGramMatrix_mulVec μ τ h_int x x]; simp only [sq]

/-- Dual coefficient vector $\boldsymbol{\alpha}_j = \int \tau_j(u) v(u) \, d\mu(u)$. -/
def dualCoeffVec {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ ∫ u, τ u j * v u ∂μ
theorem dualCoeffVec_def {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) :
    dualCoeffVec μ τ v = WithLp.toLp 2 fun j : Fin d ↦ ∫ u, τ u j * v u ∂μ := rfl
@[simp, grind =]
theorem dualCoeffVec_apply {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) (j : Fin d) :
    dualCoeffVec μ τ v j = ∫ u, τ u j * v u ∂μ := rfl

/-- Factorization $(\mathcal{K}_{\mathcal{T}} v)[\boldsymbol{c}](s) =
\boldsymbol{\alpha}(v) \cdot \mathcal{T}[\boldsymbol{c}](s)$. -/
theorem cloIntegralOp_eq_dirEvalFunctional {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ)
    (hv : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * v u) μ) (s : α) :
    cloIntegralOp μ c v s =
      dirEvalFunctional s (dualCoeffVec μ (translateCurve μ c) v) (translateCurve μ c) := by
  rw [cloIntegralOp_eq_sum μ c v hv s, dirEvalFunctional_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dualCoeffVec_apply, mul_comm]

/-- Every eigenfunction $v$ of $\mathcal{K}_{\mathcal{T}}[\boldsymbol{c}]$ with $\sigma \ne 0$ is a
scaled directional evaluation functional. -/
theorem eigenfunc_eq_scaled_dirEvalFunctional {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d))
    (v : α → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hv : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * v u) μ)
    (heig : ∀ s, cloIntegralOp μ c v s = σ ^ 2 * v s) (s : α) :
    v s = (1 / σ ^ 2) *
      dirEvalFunctional s (dualCoeffVec μ (translateCurve μ c) v) (translateCurve μ c) := by
  have h1 := heig s; rw [cloIntegralOp_eq_dirEvalFunctional μ c v hv s] at h1
  rw [h1, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hσ), one_mul]
end DualEigenproblem

section EigenfuncDefs
variable {α : Type*} {d : ℕ}

/-- Unnormalized dual evaluation eigenfunction ansatz
$v_j(s) = \frac{1}{\sigma_j^2} \boldsymbol{\alpha}_j \cdot \boldsymbol{\tau}(s)$. -/
def unnormalizedEigenfunc (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) : ℝ := (1 / σ ^ 2) * dirEvalFunctional s α_vec τ
theorem unnormalizedEigenfunc_def (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    unnormalizedEigenfunc σ α_vec τ s = (1 / σ ^ 2) * dirEvalFunctional s α_vec τ := rfl
@[simp, grind =]
theorem unnormalizedEigenfunc_apply (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    unnormalizedEigenfunc σ α_vec τ s = (1 / σ ^ 2) * ∑ j : Fin d, α_vec j * τ s j := by
  rw [unnormalizedEigenfunc_def, dirEvalFunctional_apply]

/-- Normalized orthonormal dual evaluation eigenfunction
$\widetilde{v}_j(s) = \frac{1}{\sigma_j} \boldsymbol{\alpha}_j \cdot \boldsymbol{\tau}(s)$. -/
def normalizedEigenfunc (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) : ℝ := (1 / σ) * dirEvalFunctional s α_vec τ
theorem normalizedEigenfunc_def (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    normalizedEigenfunc σ α_vec τ s = (1 / σ) * dirEvalFunctional s α_vec τ := rfl
@[simp, grind =]
theorem normalizedEigenfunc_apply (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    normalizedEigenfunc σ α_vec τ s = (1 / σ) * ∑ j : Fin d, α_vec j * τ s j := by
  rw [normalizedEigenfunc_def, dirEvalFunctional_apply]
theorem normalizedEigenfunc_eq_dirEvalFunctional (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d))
    (τ : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    normalizedEigenfunc σ α_vec τ s = dirEvalFunctional s ((1 / σ) • α_vec) τ := by
  rw [normalizedEigenfunc_def, dirEvalFunctional_smul_vec]
end EigenfuncDefs

/-- RKHS evaluation reproduction identity for `normalizedEigenfunc` on $\mathcal{H}_d$. -/
theorem normalizedEigenfunc_eq_rkhsDirEvalCLM (H : Type*) {I : Type*} {d : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H I (EuclideanSpace ℝ (Fin d))]
    (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) (τ : H) (s : I) :
    normalizedEigenfunc σ α_vec τ s = rkhsDirEvalCLM H s ((1 / σ) • α_vec) τ := by
  rw [normalizedEigenfunc_eq_dirEvalFunctional, rkhsDirEvalCLM_apply]

theorem normalizedEigenfunc_eq_inner_kerFun (H : Type*) {I : Type*} {d : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H I (EuclideanSpace ℝ (Fin d))]
    (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) (τ : H) (s : I) :
    normalizedEigenfunc σ α_vec τ s = ⟪RKHS.kerFun H s ((1 / σ) • α_vec), τ⟫_ℝ := by
  rw [normalizedEigenfunc_eq_rkhsDirEvalCLM H, rkhsDirEval_eq_inner]

/-- RKHS evaluation reproduction identity for $\mathcal{T}[h]$ with $h \in \mathcal{H}_d$. -/
theorem normalizedEigenfunc_translateCurve_eq_inner_kerFun (H : Type*) {I : Type*}
    [MeasurableSpace I] (μ : Measure I) {d : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H I (EuclideanSpace ℝ (Fin d))]
    (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) (h : H) (s : I) :
    normalizedEigenfunc σ α_vec (translateCurve μ h) s = (1 / σ) * (⟪RKHS.kerFun H s α_vec, h⟫_ℝ -
      ⟪α_vec, ∫ u, (h : I → EuclideanSpace ℝ (Fin d)) u ∂μ⟫_ℝ) := by
  rw [normalizedEigenfunc_def, dirEvalFunctional_def, translateCurve_def, inner_sub_right,
    ← dirEvalFunctional_def, ← rkhsDirEvalCLM_apply H, rkhsDirEval_eq_inner]

section EigenfunctionTheory
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {d : ℕ}

private theorem integrable_coord_mul_dirEvalFunctional (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (α_vec : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun u ↦ τ u i * dirEvalFunctional u α_vec τ) μ := by
  have h_eq : (fun u ↦ τ u i * dirEvalFunctional u α_vec τ) =
      fun u ↦ ∑ j : Fin d, α_vec j * (τ u i * τ u j) := by
    funext u; rw [dirEvalFunctional_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_eq]; exact integrable_finsetSum _ fun j _ ↦ (h_int i j).const_mul (α_vec j)

/-- Substituting $v = \frac{1}{\sigma^2} \boldsymbol{\alpha} \cdot \boldsymbol{\tau}$ into
`dualCoeffVec` yields $\frac{1}{\sigma^2} \langle \boldsymbol{\tau} \otimes \boldsymbol{\tau}
\rangle \boldsymbol{\alpha}$. -/
theorem dualCoeffVec_scaled_dirEvalFunctional (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) :
    dualCoeffVec μ τ (unnormalizedEigenfunc σ α_vec τ) =
      (1 / σ ^ 2) • WithLp.toLp 2 (curveGramMatrix μ τ *ᵥ α_vec.ofLp) := by
  ext i; simp only [dualCoeffVec_apply, unnormalizedEigenfunc_def, PiLp.smul_apply, smul_eq_mul,
    mulVec, dotProduct, curveGramMatrix_apply]
  have h_eq (u : α) : τ u i * (1 / σ ^ 2 * dirEvalFunctional u α_vec τ) =
      (1 / σ ^ 2) * ∑ j : Fin d, α_vec j * (τ u i * τ u j) := by
    rw [dirEvalFunctional_apply, ← mul_assoc, mul_comm (τ u i), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h_eq]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (h_int i j).const_mul (α_vec j)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_comm]

/-- Equivalence between $\boldsymbol{\alpha}(v) = \boldsymbol{\alpha}$ and the $d \times d$ dual
eigenproblem. -/
theorem dualCoeffVec_eq_self_iff_eigenproblem (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (α_vec : EuclideanSpace ℝ (Fin d)) :
    dualCoeffVec μ τ (unnormalizedEigenfunc σ α_vec τ) = α_vec ↔
      (curveGramMatrix μ τ - (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ α_vec.ofLp = 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [dualCoeffVec_scaled_dirEvalFunctional μ τ h_int σ α_vec,
    sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i; have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h; dsimp at hi ⊢
    rw [← hi, ← mul_assoc, mul_one_div_cancel hσ2, one_mul]
  · ext i; have hi := congr_fun h i; dsimp at hi ⊢
    rw [hi, ← mul_assoc, one_div_mul_cancel hσ2, one_mul]

/-- Any dual eigenvector $(\sigma^2, \boldsymbol{\alpha})$ defines an exact Fredholm eigenfunction
$v(s) = \frac{1}{\sigma^2} \boldsymbol{\alpha} \cdot \mathcal{T}[\boldsymbol{c}](s)$. -/
theorem cloIntegralOp_unnormalizedEigenfunc (c : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ translateCurve μ c u i * translateCurve μ c u j) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (α_vec : EuclideanSpace ℝ (Fin d))
    (heig : (curveCovarianceMatrix μ c - (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      α_vec.ofLp = 0) (s : α) :
    cloIntegralOp μ c (unnormalizedEigenfunc σ α_vec (translateCurve μ c)) s =
      σ ^ 2 * unnormalizedEigenfunc σ α_vec (translateCurve μ c) s := by
  have hv_int (i : Fin d) : Integrable (fun u ↦ translateCurve μ c u i *
      unnormalizedEigenfunc σ α_vec (translateCurve μ c) u) μ := by
    have h_eq : (fun u ↦ translateCurve μ c u i *
        unnormalizedEigenfunc σ α_vec (translateCurve μ c) u) = fun u ↦ (1 / σ ^ 2) *
          (translateCurve μ c u i * dirEvalFunctional u α_vec (translateCurve μ c)) := by
      funext u; simp only [unnormalizedEigenfunc_def]; ring
    rw [h_eq]
    exact (integrable_coord_mul_dirEvalFunctional μ (translateCurve μ c) h_int α_vec i).const_mul _
  rw [cloIntegralOp_eq_dirEvalFunctional μ c _ hv_int s,
    (dualCoeffVec_eq_self_iff_eigenproblem μ (translateCurve μ c) h_int hσ α_vec).mpr heig,
    unnormalizedEigenfunc_def, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hσ), one_mul]

/-- Exact equivalence between nonzero-eigenvalue Fredholm eigenfunctions and solutions of the
$d \times d$ dual eigenproblem. -/
theorem eigenfunc_iff_dual_eigenvector (c : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ translateCurve μ c u i * translateCurve μ c u j) μ)
    (v : α → ℝ) (hv : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * v u) μ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    (∀ s, cloIntegralOp μ c v s = σ ^ 2 * v s) ↔
      v = unnormalizedEigenfunc σ (dualCoeffVec μ (translateCurve μ c) v) (translateCurve μ c) ∧
        (curveCovarianceMatrix μ c - (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          (dualCoeffVec μ (translateCurve μ c) v).ofLp = 0 := by
  refine ⟨fun heig ↦ ?_, fun ⟨hv_eq, hdual⟩ s ↦ ?_⟩
  · have hv_eq : v = unnormalizedEigenfunc σ
        (dualCoeffVec μ (translateCurve μ c) v) (translateCurve μ c) :=
      funext fun s ↦ eigenfunc_eq_scaled_dirEvalFunctional μ c v hσ hv heig s
    refine ⟨hv_eq, (dualCoeffVec_eq_self_iff_eigenproblem μ (translateCurve μ c) h_int hσ _).mp ?_⟩
    exact congr_arg (dualCoeffVec μ (translateCurve μ c)) hv_eq.symm
  · rw [hv_eq]; exact cloIntegralOp_unnormalizedEigenfunc μ c h_int hσ _ hdual s
end EigenfunctionTheory

/-- The $j$-th eigenvector column $\boldsymbol{\alpha}_j$ of an orthogonal matrix $A \in O(d)$. -/
def orthoEigenvectorCol {d : ℕ} (A : Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ A.1 i j
@[simp]
theorem orthoEigenvectorCol_apply {d : ℕ} (A : Matrix.orthogonalGroup (Fin d) ℝ) (j i : Fin d) :
    orthoEigenvectorCol A j i = A.1 i j := rfl

private theorem transpose_mulVec_orthoEigenvectorCol {d : ℕ}
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin d) :
    A.1ᵀ *ᵥ (orthoEigenvectorCol A j).ofLp = Pi.single j 1 := by
  have hAtA : A.1ᵀ * A.1 = 1 := by simpa [star_eq_conjTranspose] using A.2.1
  have hcol : (orthoEigenvectorCol A j).ofLp = A.1 *ᵥ Pi.single j 1 := by
    ext i; simp [orthoEigenvectorCol]
  rw [hcol, mulVec_mulVec, hAtA, one_mulVec]

private theorem eigendecomp_mulVec_orthoEigenvectorCol {d : ℕ}
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (j : Fin d) :
    (A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ) *ᵥ (orthoEigenvectorCol A j).ofLp =
      (σ j) ^ 2 • (orthoEigenvectorCol A j).ofLp := by
  rw [← mulVec_mulVec, transpose_mulVec_orthoEigenvectorCol]
  ext i; simp [orthoEigenvectorCol, mulVec, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

private theorem orthoEigenvectorCol_dotProduct_eigendecomp {d : ℕ}
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (j j' : Fin d) :
    (orthoEigenvectorCol A j).ofLp ⬝ᵥ ((A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ) *ᵥ
        (orthoEigenvectorCol A j').ofLp) = if j = j' then (σ j) ^ 2 else 0 := by
  rw [eigendecomp_mulVec_orthoEigenvectorCol, dotProduct_smul, smul_eq_mul]
  have hAtA : A.1ᵀ * A.1 = 1 := by simpa [star_eq_conjTranspose] using A.2.1
  have hortho : (orthoEigenvectorCol A j).ofLp ⬝ᵥ (orthoEigenvectorCol A j').ofLp =
      if j = j' then 1 else 0 := by
    have h1 : (orthoEigenvectorCol A j).ofLp ⬝ᵥ (orthoEigenvectorCol A j').ofLp =
        (A.1ᵀ * A.1) j j' := by simp [orthoEigenvectorCol, dotProduct, Matrix.mul_apply]
    rw [h1, hAtA, Matrix.one_apply]
  rw [hortho]; split_ifs with hjj' <;> simp [hjj']

section OrthonormalEigenfuncs
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {d : ℕ}

/-- Inner product formula $\langle v_j, v_{j'} \rangle = \delta_{jj'} / (\sigma_j \sigma_{j'})$. -/
theorem integral_unnormalizedEigenfunc_mul (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveGramMatrix μ τ = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ)
    (j j' : Fin d) :
    (∫ u, unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u *
        unnormalizedEigenfunc (σ j') (orthoEigenvectorCol A j') τ u ∂μ) =
      if j = j' then 1 / (σ j * σ j') else 0 := by
  have h_pull : (fun u ↦ unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u *
        unnormalizedEigenfunc (σ j') (orthoEigenvectorCol A j') τ u) =
      fun u ↦ (1 / ((σ j) ^ 2 * (σ j') ^ 2)) * (dirEvalFunctional u (orthoEigenvectorCol A j) τ *
        dirEvalFunctional u (orthoEigenvectorCol A j') τ) := by
    funext u; simp only [unnormalizedEigenfunc_def]; ring
  rw [h_pull, integral_const_mul, integral_dirEvalFunctional_mul μ τ h_int, hdecomp,
    orthoEigenvectorCol_dotProduct_eigendecomp]
  split_ifs with hjj'
  · subst hjj'; field_simp [(hσ j).ne']
  · simp

/-- Normalization identity $\widetilde{v}_j(s) = v_j(s) / \sqrt{\langle v_j, v_j \rangle}$. -/
theorem normalizedEigenfunc_eq_div_sqrt (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveGramMatrix μ τ = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ)
    (j : Fin d) (s : α) :
    unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ s /
        Real.sqrt (∫ u, (unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u) ^ 2 ∂μ) =
      normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ s := by
  have hsq : (∫ u, (unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u) ^ 2 ∂μ) =
      (1 / σ j) ^ 2 := by
    simp_rw [sq (unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ _)]
    simp only [integral_unnormalizedEigenfunc_mul μ τ h_int A σ hσ hdecomp j j, ↓reduceIte]; ring
  rw [hsq, Real.sqrt_sq (by have := hσ j; positivity), unnormalizedEigenfunc_def,
    normalizedEigenfunc_def]; field_simp [(hσ j).ne']

/-- Orthonormality $\langle \widetilde{v}_j, \widetilde{v}_{j'} \rangle = \delta_{jj'}$. -/
theorem integral_normalizedEigenfunc_mul (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ)
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveGramMatrix μ τ = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ)
    (j j' : Fin d) :
    (∫ u, normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u *
        normalizedEigenfunc (σ j') (orthoEigenvectorCol A j') τ u ∂μ) =
      if j = j' then 1 else 0 := by
  have h_pull : (fun u ↦ normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) τ u *
        normalizedEigenfunc (σ j') (orthoEigenvectorCol A j') τ u) =
      fun u ↦ (1 / (σ j * σ j')) * (dirEvalFunctional u (orthoEigenvectorCol A j) τ *
        dirEvalFunctional u (orthoEigenvectorCol A j') τ) := by
    funext u; simp only [normalizedEigenfunc_def]; ring
  rw [h_pull, integral_const_mul, integral_dirEvalFunctional_mul μ τ h_int, hdecomp,
    orthoEigenvectorCol_dotProduct_eigendecomp]
  split_ifs with hjj'
  · subst hjj'; field_simp [(hσ j).ne']
  · simp

/-- Eigenfunction identity $(\mathcal{K}_{\mathcal{T}} \widetilde{v}_j)[\boldsymbol{c}](s) =
\sigma_j^2 \widetilde{v}_j(s)$. -/
theorem cloIntegralOp_normalizedEigenfunc (c : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ translateCurve μ c u i * translateCurve μ c u j) μ)
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveCovarianceMatrix μ c = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ)
    (j : Fin d) (s : α) :
    cloIntegralOp μ c (normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c)) s =
      (σ j) ^ 2 * normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) s := by
  have heig : (curveCovarianceMatrix μ c - ((σ j) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      (orthoEigenvectorCol A j).ofLp = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, hdecomp,
      eigendecomp_mulVec_orthoEigenvectorCol]
  have hunnorm :=
    cloIntegralOp_unnormalizedEigenfunc μ c h_int (hσ j).ne' (orthoEigenvectorCol A j) heig s
  have hscale : normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) = fun u ↦
      σ j * unnormalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) u := by
    funext u; simp only [normalizedEigenfunc_def, unnormalizedEigenfunc_def]
    field_simp [(hσ j).ne']
  rw [hscale]; rw [cloIntegralOp_def] at hunnorm ⊢
  simp_rw [← mul_assoc, mul_comm (cloKernel μ c s _) (σ j), mul_assoc]
  rw [integral_const_mul, hunnorm]; ring

/-- PRRTI rigid equivariance of `normalizedEigenfunc`. -/
theorem normalizedEigenfunc_rigidTransformCurve [IsProbabilityMeasure μ]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (c : α → EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ)
    (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) (s : α) :
    normalizedEigenfunc σ (orthogonalMatrixLinearIsometry R α_vec)
        (translateCurve μ (rigidTransformCurve R b c)) s =
      normalizedEigenfunc σ α_vec (translateCurve μ c) s := by
  simp only [normalizedEigenfunc_def, dirEvalFunctional_def,
    translateCurve_rigidTransformCurve μ R b c hc s, LinearIsometry.inner_map_map]
end OrthonormalEigenfuncs

/-! ### Unsmuggled Dual Eigensolutions on `Lp ℝ 2 μ` and `lipschitzCurveSpace` -/

section MasterTheoremOne
variable {I : Type*} [MeasurableSpace I] (μ : Measure I) {d : ℕ}

/-- Packaging of `normalizedEigenfunc` in `Lp ℝ 2 μ` as a linear combination of `cloCoordLp`. -/
def normalizedEigenfuncLp [IsFiniteMeasure μ] (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 μ :=
  (1 / σ) • ∑ i : Fin d, α_vec i • cloCoordLp μ c hc i

theorem coeFn_normalizedEigenfuncLp [IsFiniteMeasure μ] (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (σ : ℝ) (α_vec : EuclideanSpace ℝ (Fin d)) :
    (normalizedEigenfuncLp μ c hc σ α_vec : I → ℝ) =ᵐ[μ]
      normalizedEigenfunc σ α_vec (translateCurve μ c) := by
  have hsum : ∀ s : Finset (Fin d),
      ((∑ i ∈ s, α_vec i • cloCoordLp μ c hc i : Lp ℝ 2 μ) : I → ℝ) =ᵐ[μ]
        fun u ↦ ∑ i ∈ s, α_vec i * translateCurve μ c u i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with u hu; simpa using hu
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (α_vec a • cloCoordLp μ c hc a)
        (∑ i ∈ s, α_vec i • cloCoordLp μ c hc i),
        Lp.coeFn_smul (α_vec a) (cloCoordLp μ c hc a), coeFn_cloCoordLp μ c hc a, ih]
        with u hadd hsmul ha_eq hsum_eq
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
      rw [hadd, hsmul, ha_eq, hsum_eq, Finset.sum_insert ha]
  filter_upwards [Lp.coeFn_smul (1 / σ) (∑ i : Fin d, α_vec i • cloCoordLp μ c hc i),
    hsum Finset.univ] with u hsmul hu
  dsimp only [normalizedEigenfuncLp] at *
  dsimp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hu, normalizedEigenfunc_apply]

/-- Orthonormality of `normalizedEigenfuncLp` in `Lp ℝ 2 μ`. -/
theorem orthonormal_normalizedEigenfunc [IsFiniteMeasure μ] (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ)
    (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveCovarianceMatrix μ c = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ) :
    Orthonormal ℝ (fun j : Fin d ↦
      normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)) := by
  rw [orthonormal_iff_ite]; intro j j'
  rw [L2.inner_def, ← integral_normalizedEigenfunc_mul μ (translateCurve μ c)
    (integrable_translateCurve_coord_mul μ hc) A σ hσ hdecomp j j']
  refine integral_congr_ae ?_
  filter_upwards [coeFn_normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j),
    coeFn_normalizedEigenfuncLp μ c hc (σ j') (orthoEigenvectorCol A j')] with u hj hj'
  simp [hj, hj', mul_comm]

/-- Eigenfunction equation for `cloOperatorL2` on `Lp ℝ 2 μ`. -/
theorem cloOperatorL2_normalizedEigenfuncLp [IsFiniteMeasure μ] (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ)
    (hσ : ∀ k : Fin d, 0 < σ k)
    (hdecomp : curveCovarianceMatrix μ c = A.1 * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * A.1ᵀ)
    (j : Fin d) :
    cloOperatorL2 μ c hc (normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)) =
      (σ j) ^ 2 • normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j) := by
  let vLp := normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)
  have h_v := coeFn_normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)
  have h_op_eq (s : I) : cloIntegralOp μ c vLp s = cloIntegralOp μ c
      (normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c)) s := by
    rw [cloIntegralOp_def, cloIntegralOp_def]
    exact integral_congr_ae (by filter_upwards [h_v] with u hu; rw [hu])
  apply Lp.ext
  filter_upwards [cloOperatorL2_ae_eq_cloIntegralOp μ c hc vLp,
    Lp.coeFn_smul ((σ j) ^ 2) vLp, h_v] with s hs hsmul hv_s
  dsimp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [hs, h_op_eq s, cloIntegralOp_normalizedEigenfunc μ c
    (integrable_translateCurve_coord_mul μ hc) A σ hσ hdecomp j s, hsmul, hv_s]

/-- Linear independence of `cloCoordLp` iff `curveCovarianceMatrix μ c ∈ spdCone d`. -/
theorem curveCovarianceMatrix_mem_spdCone_iff_linearIndependent [IsFiniteMeasure μ]
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    curveCovarianceMatrix μ c ∈ spdCone d ↔ LinearIndependent ℝ (cloCoordLp μ c hc) := by
  rw [mem_spdCone_iff, curveCovarianceMatrix_def,
    posDef_curveGramMatrix_iff μ (translateCurve μ c) (integrable_translateCurve_coord_mul μ hc),
    Fintype.linearIndependent_iff]
  have h_norm (α_vec : Fin d → ℝ) : ‖∑ j : Fin d, α_vec j • cloCoordLp μ c hc j‖ ^ 2 =
      ∫ u, (∑ j : Fin d, α_vec j * translateCurve μ c u j) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_normalizedEigenfuncLp μ c hc 1 (WithLp.toLp 2 α_vec)] with u hu
    have h1 : (∑ j : Fin d, α_vec j • cloCoordLp μ c hc j) =
        normalizedEigenfuncLp μ c hc 1 (WithLp.toLp 2 α_vec) := by simp [normalizedEigenfuncLp]
    rw [h1] at *; simp only [RCLike.inner_apply, conj_trivial]
    rw [hu, normalizedEigenfunc_apply]; simp [sq]
  refine ⟨fun hpos g hg i ↦ ?_, fun hlin α_vec hne ↦ ?_⟩
  · by_contra hgi; have h0 := hpos g (fun h0 ↦ hgi (by simp [h0]))
    rw [← h_norm g, hg, norm_zero, zero_pow two_ne_zero] at h0; exact lt_irrefl 0 h0
  · rw [← h_norm α_vec]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hne (funext fun j ↦ hlin α_vec h0 j))

/-- Unsmuggled existence of an orientation-preserving $SO(d)$ covariance eigendecomposition and
orthonormal PRRTI directional-evaluation eigenfunctions for any $L^2(\mu)$ curve with linearly
independent centered coordinate functions. -/
theorem exists_orthonormal_cloEigenfuncs [IsProbabilityMeasure μ]
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ)
    (hlin : LinearIndependent ℝ (cloCoordLp μ c hc)) :
    curveCovarianceMatrix μ c ∈ spdCone d ∧
      ∃ (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      A.1.det = 1 ∧ (∀ j : Fin d, 0 < σ j) ∧
      curveCovarianceMatrix μ c = A.1 * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * A.1ᵀ ∧
      (∀ j : Fin d, (curveCovarianceMatrix μ c - (σ j) ^ 2 • 1) *ᵥ
        (orthoEigenvectorCol A j).ofLp = 0) ∧
      (∀ (j : Fin d) (s : I), cloIntegralOp μ c
        (normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c)) s =
        (σ j) ^ 2 * normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) s) ∧
      (∀ j : Fin d,
        cloOperatorL2 μ c hc (normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)) =
          (σ j) ^ 2 • normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)) ∧
      Orthonormal ℝ (fun j : Fin d ↦
        normalizedEigenfuncLp μ c hc (σ j) (orthoEigenvectorCol A j)) ∧
      (∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : I),
        normalizedEigenfunc (σ j) (orthogonalMatrixLinearIsometry R (orthoEigenvectorCol A j))
            (translateCurve μ (rigidTransformCurve R b c)) s =
          normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) s) := by
  have hspd := (curveCovarianceMatrix_mem_spdCone_iff_linearIndependent μ c hc).mpr hlin
  obtain ⟨A, σ, hdet, hσ, hdecomp⟩ := exists_specialOrthogonal_eigendecomp_of_mem_spdCone hspd
  refine ⟨hspd, A, σ, hdet, hσ, hdecomp, fun j ↦ ?_,
    cloIntegralOp_normalizedEigenfunc μ c (integrable_translateCurve_coord_mul μ hc) A σ hσ hdecomp,
    cloOperatorL2_normalizedEigenfuncLp μ c hc A σ hσ hdecomp,
    orthonormal_normalizedEigenfunc μ c hc A σ hσ hdecomp, fun R b j s ↦
      normalizedEigenfunc_rigidTransformCurve μ R b c (hc.integrable one_le_two) (σ j) _ s⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, hdecomp,
    eigendecomp_mulVec_orthoEigenvectorCol]
end MasterTheoremOne

/-- Every Lipschitz curve $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$ on $[a, b]$ ($a \le b$)
belongs to `MemLp c 2 μ` for any finite measure $\mu$ supported on $[a, b]$. -/
theorem memLp_of_mem_lipschitzCurveSpace {a b lam_r : ℝ} {d : ℕ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {c : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a ≤ b)
    (hsupp : μ (Set.Icc a b)ᶜ = 0) (hc_lip : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r) :
    MemLp c 2 μ := by
  rw [mem_lipschitzCurveSpace_iff] at hc_lip; have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hcont : ContinuousOn c (Set.Icc a b) := Metric.continuousOn_iff.mpr fun s hs ε hε ↦
    ⟨ε / (|lam_r| + 1), div_pos hε (by positivity), fun u hu hdist ↦ by
      rw [dist_eq_norm]
      have h2 : lam_r * |u - s| ≤ (|lam_r| + 1) * dist u s := by
        rw [Real.dist_eq]
        exact mul_le_mul_of_nonneg_right ((le_abs_self lam_r).trans (by linarith)) (abs_nonneg _)
      exact (hc_lip u hu s hs).trans_lt (h2.trans_lt
        ((lt_div_iff₀' (by positivity : 0 < |lam_r| + 1)).mp hdist))⟩
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Icc a b := ae_iff.mpr hsupp
  have hrest : μ.restrict (Set.Icc a b) = μ := Measure.restrict_eq_self_of_ae_mem hae_mem
  refine MemLp.of_bound (hrest ▸ hcont.aestronglyMeasurable isClosed_Icc.measurableSet)
    (‖c a‖ + |lam_r| * (b - a)) ?_
  filter_upwards [hae_mem] with s hs
  have h1 : ‖c s‖ ≤ ‖c a‖ + ‖c s - c a‖ := by simpa using norm_add_le (c a) (c s - c a)
  have h2 : ‖c s - c a‖ ≤ |lam_r| * (b - a) :=
    (hc_lip s hs a ha_mem).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]) (abs_nonneg _)))
  linarith

/-- Existence of an $SO(d)$ covariance eigendecomposition and orthonormal directional-evaluation
eigenfunctions for any regularized Lipschitz curve $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$ on
$[a, b]$ with linearly independent centered coordinates. -/
theorem clo_eigensolutions_of_mem_lipschitzCurveSpace {a b lam_r : ℝ} {d : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a ≤ b)
    (hsupp : μ (Set.Icc a b)ᶜ = 0) (hc_lip : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r)
    (hlin : LinearIndependent ℝ
      (cloCoordLp μ c (memLp_of_mem_lipschitzCurveSpace hab hsupp hc_lip))) :
    curveCovarianceMatrix μ c ∈ spdCone d ∧
      ∃ (A : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      A.1.det = 1 ∧ (∀ j : Fin d, 0 < σ j) ∧
      curveCovarianceMatrix μ c = A.1 * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * A.1ᵀ ∧
      (∀ (j : Fin d) (s : ℝ), cloIntegralOp μ c
        (normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c)) s =
        (σ j) ^ 2 * normalizedEigenfunc (σ j) (orthoEigenvectorCol A j) (translateCurve μ c) s) ∧
      Orthonormal ℝ (fun j : Fin d ↦
        normalizedEigenfuncLp μ c (memLp_of_mem_lipschitzCurveSpace hab hsupp hc_lip)
          (σ j) (orthoEigenvectorCol A j)) := by
  obtain ⟨hspd, A, σ, hdet, hσ, hdecomp, _, heig, _, hortho, _⟩ :=
    exists_orthonormal_cloEigenfuncs μ c (memLp_of_mem_lipschitzCurveSpace hab hsupp hc_lip) hlin
  exact ⟨hspd, A, σ, hdet, hσ, hdecomp, heig, hortho⟩

/-! ### Continuous Separable Shape Tensors and Weierstrass Approximation -/

section ContinuousSST
variable {I : Type*} {d r k : ℕ} (v_tilde : (Fin r → ℝ) → I → EuclideanSpace ℝ (Fin d))
  (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ) (t : Fin r → ℝ) (l : Fin k → ℝ)

/-- Continuous separable shape tensor $\boldsymbol{c}(s; \boldsymbol{t}, \boldsymbol{\ell}) =
P(\boldsymbol{\ell}) \widetilde{\boldsymbol{v}}(s; \boldsymbol{t})$. -/
def continuousSeparableShapeTensor (s : I) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (P l *ᵥ (v_tilde t s).ofLp)
theorem continuousSeparableShapeTensor_def (s : I) :
    continuousSeparableShapeTensor v_tilde P t l s = WithLp.toLp 2 (P l *ᵥ (v_tilde t s).ofLp) :=
  rfl
@[simp, grind =]
theorem continuousSeparableShapeTensor_apply (s : I) (j : Fin d) :
    continuousSeparableShapeTensor v_tilde P t l s j = (P l *ᵥ (v_tilde t s).ofLp) j := rfl
end ContinuousSST

/-- Landmark sampling compatibility: evaluating `continuousSeparableShapeTensor` at `nodes`
recovers `separableShapeTensor` whenever $P(\boldsymbol{\ell}) \in S^d_{++}$. -/
theorem landmarkMatrix_continuousSeparableShapeTensor {I : Type*} {n d r k : ℕ}
    (v_tilde : (Fin r → ℝ) → I → EuclideanSpace ℝ (Fin d))
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin r → ℝ) (l : Fin k → ℝ) (nodes : Fin n → I) (hP : P l ∈ spdCone d) :
    landmarkMatrix (continuousSeparableShapeTensor v_tilde P t l) nodes =
      separableShapeTensor (fun t' ↦ landmarkMatrix (v_tilde t') nodes) P t l := by
  have hsymm : (P l).IsSymm := by simpa [isHermitian_iff_isSymm] using (mem_spdCone_iff.mp hP).1
  ext i j; rw [landmarkMatrix_apply, separableShapeTensor_apply, Matrix.mul_apply]
  change (P l *ᵥ (v_tilde t (nodes i)).ofLp) j =
    ∑ m : Fin d, landmarkMatrix (v_tilde t) nodes i m * P l m j
  simp only [mulVec, dotProduct, landmarkMatrix_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hjm : P l j m = P l m j := by simpa [transpose_apply] using congr_fun (congr_fun hsymm m) j
  rw [hjm, mul_comm]

/-- Polynomial vector curve $s \mapsto (p_1(s), \dots, p_d(s))^{\top}$ in $\mathbb{R}^d$. -/
def evalPolynomialCurve {d : ℕ} (p : Fin d → Polynomial ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (p j).eval s
theorem evalPolynomialCurve_def {d : ℕ} (p : Fin d → Polynomial ℝ) (s : ℝ) :
    evalPolynomialCurve p s = WithLp.toLp 2 fun j : Fin d ↦ (p j).eval s := rfl
@[simp, grind =]
theorem evalPolynomialCurve_apply {d : ℕ} (p : Fin d → Polynomial ℝ) (s : ℝ) (j : Fin d) :
    evalPolynomialCurve p s j = (p j).eval s := rfl

/-- Every polynomial vector curve on $[a, b]$ belongs to `lipschitzCurveSpace (Set.Icc a b) d lam_r`
for some $\lambda_r \ge 0$. -/
theorem exists_mem_lipschitzCurveSpace_evalPolynomialCurve (a b : ℝ) {d : ℕ}
    (p : Fin d → Polynomial ℝ) : ∃ lam_r : ℝ, 0 ≤ lam_r ∧
      evalPolynomialCurve p ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r := by
  have hbound : ∀ j : Fin d, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Icc a b, ‖(p j).derivative.eval x‖ ≤ M := fun j ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc a b) (p j).derivative.continuous.continuousOn
    exact ⟨max C 0, le_max_right C 0, fun x hx ↦ (hC x hx).trans (le_max_left C 0)⟩
  choose M _ hM using hbound
  refine ⟨Real.sqrt (∑ j : Fin d, (M j) ^ 2), Real.sqrt_nonneg _, ?_⟩
  rw [mem_lipschitzCurveSpace_iff]; intro u hu s hs
  have hcoord (j : Fin d) : |(p j).eval u - (p j).eval s| ≤ M j * |u - s| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ (p j).eval x) (f' := fun x ↦ (p j).derivative.eval x)
      (fun x _ ↦ ((p j).hasDerivAt x).hasDerivWithinAt) (hM j) (convex_Icc a b) hs hu
  have hsq : ‖evalPolynomialCurve p u - evalPolynomialCurve p s‖ ^ 2 ≤
      (Real.sqrt (∑ j : Fin d, (M j) ^ 2) * |u - s|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

/-- Weierstrass uniform polynomial curve approximation (`sn-article.tex` lines 476–480): every
continuous $\mathbb{R}^d$-valued curve on $[a, b]$ is uniformly approximated within any
$\varepsilon > 0$ by a polynomial vector curve in `lipschitzCurveSpace (Set.Icc a b) d lam_r`. -/
theorem exists_polynomialCurve_near_continuousOn (a b : ℝ) {d : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (hc : ContinuousOn c (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Fin d → Polynomial ℝ) (lam_r : ℝ),
      0 ≤ lam_r ∧ evalPolynomialCurve p ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r ∧
        ∀ s ∈ Set.Icc a b, ‖evalPolynomialCurve p s - c s‖ < ε := by
  let δ : ℝ := ε / Real.sqrt ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  have hpoly : ∀ j : Fin d, ∃ p : Polynomial ℝ,
      ∀ s : Set.Icc a b, |(p.eval s.1) - c s.1 j| < δ := fun j ↦ by
    let proj_j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    let fj : C(Set.Icc a b, ℝ) :=
      ⟨fun s : Set.Icc a b ↦ c s.1 j, (proj_j.continuous.comp_continuousOn hc).domRestrict⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap a b fj δ hδ
    exact ⟨p, fun s ↦
      (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc a b) - fj) s).trans_lt hp⟩
  choose p hp using hpoly
  obtain ⟨lam_r, hlam_nonneg, hlip⟩ := exists_mem_lipschitzCurveSpace_evalPolynomialCurve a b p
  refine ⟨p, lam_r, hlam_nonneg, hlip, fun s hs ↦ ?_⟩
  have hsq : ‖evalPolynomialCurve p s - c s‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum_le : (∑ j : Fin d, ‖(evalPolynomialCurve p s - c s).ofLp j‖ ^ 2) ≤
        ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp j ⟨s, hs⟩).le 2
    have hsum_lt : (∑ _j : Fin d, δ ^ 2) < ε ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ, div_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
      nlinarith [sq_pos_of_pos hε]
    exact hsum_le.trans_lt hsum_lt
  exact (abs_lt_of_sq_lt_sq' hsq hε.le).2

end Papers.arxiv_2410_12994
