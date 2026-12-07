module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Real-Analyticity and Derivatives of Simple Singular Values

Formalizes Lemma `lem:sval_der` and Equation `eq:sval_der` (`arXiv:2409.04297`, Section 2.2),
together with real-analyticity and derivative corollaries for `P(ν, s)` and `g(s; ν)`
(`eq:defn_g2`).

## Main declarations

- `Papers.arxiv_2409_04297.IsSimpleSingularValue`, `Papers.arxiv_2409_04297.matrixRealPart`,
  `Papers.arxiv_2409_04297.matrixImagPart`, `Papers.arxiv_2409_04297.partialDeriv`
- `Papers.arxiv_2409_04297.analyticAt_singularValues_of_isSimple`,
  `Papers.arxiv_2409_04297.fderiv_singularValues_of_isSimple`,
  `Papers.arxiv_2409_04297.partialDeriv_singularValues_eq`
- `Papers.arxiv_2409_04297.ParamQuadraticMatrixPoly.paramGap`,
  `Papers.arxiv_2409_04297.analyticAt_paramGap`,
  `Papers.arxiv_2409_04297.partialDeriv_paramGap_param`,
  `Papers.arxiv_2409_04297.partialDeriv_paramGap_s_zero`,
  `Papers.arxiv_2409_04297.partialDeriv_paramGap_s_one`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.2.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### Simple singular values and bridge to `minSingularValue` -/

section SimpleSingularValue

/-- Simplicity of the `j`-th singular value of `A : Matrix (Fin p) (Fin q) ℂ`. -/
def IsSimpleSingularValue {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (j : ℕ) : Prop :=
  ∀ i : ℕ, i ≠ j → A.toEuclideanLin.singularValues i ≠ A.toEuclideanLin.singularValues j

theorem isSimpleSingularValue_iff {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (j : ℕ) :
    IsSimpleSingularValue A j ↔
      ∀ i : ℕ, i ≠ j → A.toEuclideanLin.singularValues i ≠ A.toEuclideanLin.singularValues j :=
  Iff.rfl

/-- A simple singular value is strictly positive (since tail singular values vanish). -/
theorem IsSimpleSingularValue.pos {p q j : ℕ} {A : Matrix (Fin p) (Fin q) ℂ}
    (h : IsSimpleSingularValue A j) : 0 < A.toEuclideanLin.singularValues j := by
  have hz : A.toEuclideanLin.singularValues (max q (j + 1)) = 0 :=
    A.toEuclideanLin.singularValues_of_finrank_le (by rw [finrank_euclideanSpace_fin]; omega)
  have hne := h (max q (j + 1)) (by omega)
  rw [hz] at hne; exact lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg j) hne

private theorem lt_right_of_singularValues_pos {p q j : ℕ} {A : Matrix (Fin p) (Fin q) ℂ}
    (hpos : 0 < A.toEuclideanLin.singularValues j) : j < q := by
  by_contra hle; push Not at hle
  exact hpos.ne' (A.toEuclideanLin.singularValues_of_finrank_le
    (by rw [finrank_euclideanSpace_fin]; exact hle))

/-- `A.minSingularValue` equals the `(q - 1)`-th singular value. -/
theorem minSingularValue_eq_singularValues {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    A.minSingularValue = A.toEuclideanLin.singularValues (q - 1) := by
  simp only [Matrix.minSingularValue_def, Fintype.card_fin]

/-- Simplicity of `A.minSingularValue` (`0 < q`) iff it is positive and below earlier ones. -/
theorem isSimpleSingularValue_sub_one_iff {p q : ℕ} (hq : 0 < q) (A : Matrix (Fin p) (Fin q) ℂ) :
    IsSimpleSingularValue A (q - 1) ↔ 0 < A.minSingularValue ∧
      ∀ i : ℕ, i < q - 1 → A.minSingularValue < A.toEuclideanLin.singularValues i := by
  rw [minSingularValue_eq_singularValues]
  refine ⟨fun h ↦ ⟨h.pos, fun i hi ↦ lt_of_le_of_ne
    (A.toEuclideanLin.singularValues_antitone (by omega)) (h i (by omega)).symm⟩, ?_⟩
  rintro ⟨hpos, hlt⟩ i hij; rcases Nat.lt_or_gt_of_ne hij with hi | hi
  · exact (hlt i hi).ne'
  · rw [A.toEuclideanLin.singularValues_of_finrank_le (i := i)
      (by rw [finrank_euclideanSpace_fin]; omega)]
    exact hpos.ne

/-- Existence of consistent unit left/right singular vectors `(u_j, v_j)` at `σ_j(A) > 0`. -/
theorem exists_unit_singularVectors_of_pos {p q j : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (hpos : 0 < A.toEuclideanLin.singularValues j) :
    ∃ u : EuclideanSpace ℂ (Fin p), ∃ v : EuclideanSpace ℂ (Fin q), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      A.toEuclideanLin v = (A.toEuclideanLin.singularValues j : ℂ) • u ∧
      A.toEuclideanLin.adjoint u = (A.toEuclideanLin.singularValues j : ℂ) • v := by
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin q))) :=
    ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_right_of_singularValues_pos hpos⟩
  exact ⟨A.toEuclideanLin.leftSingularVector i₀, A.toEuclideanLin.rightSingularBasis i₀,
    A.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨i₀, hpos.ne'⟩,
    A.toEuclideanLin.rightSingularBasis.norm_eq_one i₀,
    A.toEuclideanLin.apply_rightSingularBasis i₀,
    by simp [i₀, A.toEuclideanLin.adjoint_leftSingularVector]⟩

/-- Unit norm of `v` forces unit norm of `u` for any singular pair `(u, v)` at `σ > 0`. -/
theorem norm_left_eq_one_of_singularVector_pair {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℂ}
    {σ : ℝ} (hσ : 0 < σ) {u : EuclideanSpace ℂ (Fin p)} {v : EuclideanSpace ℂ (Fin q)}
    (hv : ‖v‖ = 1) (hAv : A.toEuclideanLin v = (σ : ℂ) • u)
    (hAadju : A.toEuclideanLin.adjoint u = (σ : ℂ) • v) : ‖u‖ = 1 := by
  have h1 : ⟪(σ : ℂ) • u, u⟫_ℂ = ⟪v, (σ : ℂ) • v⟫_ℂ := by
    rw [← hAv, ← LinearMap.adjoint_inner_right, hAadju]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    mul_eq_mul_left_iff, Complex.ofReal_eq_zero, hσ.ne', or_false] at h1
  norm_cast at h1; rw [hv, one_pow] at h1; nlinarith [norm_nonneg u]

end SimpleSingularValue

/-! ### Matrix real/imaginary parts and real-analyticity bridge -/

section AnalyticityBridge

/-- Entrywise complex conjugate $\overline{A}$ of a complex matrix `A`. -/
def matrixConj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  A.map (starRingEnd ℂ)

/-- Real part $\frac{1}{2}(A + \overline{A})$ of `A` (`lem:sval_der`). -/
def matrixRealPart {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  (1 / 2 : ℂ) • (A + matrixConj A)

/-- Imaginary part $\frac{-i}{2}(A - \overline{A})$ of `A` (`lem:sval_der`). -/
def matrixImagPart {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  (-(Complex.I / 2)) • (A - matrixConj A)

@[simp] theorem matrixConj_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (i : Fin p)
    (j : Fin q) : matrixConj A i j = starRingEnd ℂ (A i j) := rfl

@[simp] theorem matrixRealPart_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (i : Fin p)
    (j : Fin q) : matrixRealPart A i j = ((A i j).re : ℂ) := by
  simp only [matrixRealPart, Matrix.smul_apply, Matrix.add_apply, matrixConj_apply, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im (A i j)]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

@[simp] theorem matrixImagPart_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (i : Fin p)
    (j : Fin q) : matrixImagPart A i j = ((A i j).im : ℂ) := by
  simp only [matrixImagPart, Matrix.smul_apply, Matrix.sub_apply, matrixConj_apply, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im (A i j)]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -((A i j).im : ℂ) * Complex.I_sq

/-- Decomposition $A = \mathrm{Re}(A) + i\,\mathrm{Im}(A)$. -/
theorem matrixRealPart_add_I_smul_matrixImagPart {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    matrixRealPart A + Complex.I • matrixImagPart A = A := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, matrixRealPart_apply,
    matrixImagPart_apply, smul_eq_mul]; simpa [mul_comm] using Complex.re_add_im (A i j)

private def matrixEntryCLM {p q : ℕ} (i : Fin p) (j : Fin q) : Matrix (Fin p) (Fin q) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j)

@[simp] private theorem matrixEntryCLM_apply {p q : ℕ} (i : Fin p) (j : Fin q)
    (M : Matrix (Fin p) (Fin q) ℂ) : matrixEntryCLM i j M = M i j := rfl

private def matrixConjTransposeCLM {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℂ →L[ℝ] Matrix (Fin q) (Fin p) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] } 1
    (fun M ↦ by change ‖Mᴴ‖ ≤ 1 * ‖M‖; rw [one_mul, Matrix.l2_opNorm_conjTranspose])

@[simp] private theorem matrixConjTransposeCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    matrixConjTransposeCLM M = Mᴴ := rfl

private def matrixMulCLM {p q r : ℕ} :
    Matrix (Fin p) (Fin q) ℂ →L[ℝ] Matrix (Fin q) (Fin r) ℂ →L[ℝ] Matrix (Fin p) (Fin r) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B, map_add' := Matrix.mul_add A,
          map_smul' := fun c B ↦ by
            ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] },
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul],
      map_smul' := fun c A ↦ by
        ext B i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum] } 1
    (fun A B ↦ by change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖; rw [one_mul]; exact Matrix.l2_opNorm_mul A B)

@[simp] private theorem matrixMulCLM_apply {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) : matrixMulCLM A B = A * B := rfl

section AnalyticBridgeEquiv

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- `A : E₁ → Matrix (Fin p) (Fin q) ℂ` is real-analytic at `x₀` iff every entry is. -/
theorem analyticAt_matrix_iff_forall_entry {p q : ℕ}
    {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {x₀ : E₁} :
    AnalyticAt ℝ A x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ A x i j) x₀ := by
  refine ⟨fun hA i j ↦ (matrixEntryCLM i j).analyticAt (A x₀) |>.fun_comp hA, fun hE ↦ ?_⟩
  rw [show A = fun x ↦ ∑ i : Fin p, ∑ j : Fin q,
      ((A x i j).re • Matrix.single i j (1 : ℂ) + (A x i j).im • Matrix.single i j Complex.I) by
    ext x i₀ j₀; simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi), Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [hj]) (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
    simp [Complex.re_add_im]]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℂ))).analyticAt _
    |>.fun_comp ((Complex.reCLM.analyticAt _).fun_comp (f := fun x ↦ A x i j) (hE i j))).add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j Complex.I)).analyticAt _
    |>.fun_comp ((Complex.imCLM.analyticAt _).fun_comp (f := fun x ↦ A x i j) (hE i j)))

/-- Real-analyticity of `A` at `x₀` iff all entrywise real and imaginary parts are real-analytic. -/
theorem analyticAt_matrix_iff_forall_re_im {p q : ℕ}
    {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {x₀ : E₁} :
    AnalyticAt ℝ A x₀ ↔ (∀ i j, AnalyticAt ℝ (fun x ↦ (A x i j).re) x₀) ∧
      (∀ i j, AnalyticAt ℝ (fun x ↦ (A x i j).im) x₀) := by
  rw [analyticAt_matrix_iff_forall_entry]
  refine ⟨fun h ↦ ⟨fun i j ↦ (Complex.reCLM.analyticAt _).fun_comp (f := fun x ↦ A x i j) (h i j),
      fun i j ↦ (Complex.imCLM.analyticAt _).fun_comp (f := fun x ↦ A x i j) (h i j)⟩, ?_⟩
  rintro ⟨hre, him⟩ i j
  rw [show (fun x ↦ A x i j) = fun x ↦ ((A x i j).re : ℂ) + ((A x i j).im : ℂ) * Complex.I
    from funext fun x ↦ (Complex.re_add_im (A x i j)).symm]
  exact ((Complex.ofRealCLM.analyticAt _).fun_comp (hre i j)).add
    (((Complex.ofRealCLM.analyticAt _).fun_comp (him i j)).mul analyticAt_const)

/-- Real-analyticity of `A` at `x₀` iff `matrixRealPart ∘ A` and `matrixImagPart ∘ A` are
real-analytic at `x₀` (`lem:sval_der`). -/
theorem analyticAt_matrix_iff_realPart_imagPart {p q : ℕ}
    {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {x₀ : E₁} :
    AnalyticAt ℝ A x₀ ↔ AnalyticAt ℝ (fun x ↦ matrixRealPart (A x)) x₀ ∧
      AnalyticAt ℝ (fun x ↦ matrixImagPart (A x)) x₀ := by
  constructor
  · intro hA; obtain ⟨hre, him⟩ := analyticAt_matrix_iff_forall_re_im.mp hA
    refine ⟨analyticAt_matrix_iff_forall_entry.mpr fun i j ↦ ?_,
      analyticAt_matrix_iff_forall_entry.mpr fun i j ↦ ?_⟩
    · simp_rw [matrixRealPart_apply]; exact (Complex.ofRealCLM.analyticAt _).fun_comp (hre i j)
    · simp_rw [matrixImagPart_apply]; exact (Complex.ofRealCLM.analyticAt _).fun_comp (him i j)
  · rintro ⟨hR, hI⟩
    rw [show A = fun x ↦ matrixRealPart (A x) + Complex.I • matrixImagPart (A x)
      from funext fun x ↦ (matrixRealPart_add_I_smul_matrixImagPart (A x)).symm]
    exact hR.add (((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).analyticAt _).fun_comp hI)

end AnalyticBridgeEquiv
end AnalyticityBridge

/-! ### Coordinate partial derivatives on `Fin l → ℝ` -/

section PartialDeriv

/-- The `k`-th partial derivative $\partial_k f(\mu) = Df(\mu)(e_k)$ on `Fin l → ℝ`. -/
def partialDeriv {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin l) (f : (Fin l → ℝ) → E) (μ : Fin l → ℝ) : E :=
  fderiv ℝ f μ (Pi.single k 1)

theorem partialDeriv_def {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin l) (f : (Fin l → ℝ) → E) (μ : Fin l → ℝ) :
    partialDeriv k f μ = fderiv ℝ f μ (Pi.single k 1) := rfl

/-- Entrywise coordinate extraction commutes with `partialDeriv`. -/
theorem partialDeriv_matrix_apply {l p q : ℕ} {A : (Fin l → ℝ) → Matrix (Fin p) (Fin q) ℂ}
    {μ : Fin l → ℝ} (hA : DifferentiableAt ℝ A μ) (k : Fin l) (i : Fin p) (j : Fin q) :
    (partialDeriv k A μ) i j = partialDeriv k (fun ν ↦ A ν i j) μ := by
  have hcomp : HasFDerivAt (fun ν ↦ A ν i j) ((matrixEntryCLM i j).comp (fderiv ℝ A μ)) μ :=
    (matrixEntryCLM i j).hasFDerivAt.comp μ hA.hasFDerivAt
  simp [partialDeriv_def, hcomp.fderiv]

/-- Linearity of `partialDeriv` under subtraction. -/
theorem partialDeriv_sub {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin l → ℝ) → E} {μ : Fin l → ℝ} (hf : DifferentiableAt ℝ f μ)
    (hg : DifferentiableAt ℝ g μ) (k : Fin l) :
    partialDeriv k (fun ν ↦ f ν - g ν) μ = partialDeriv k f μ - partialDeriv k g μ := by
  change fderiv ℝ (f - g) μ (Pi.single k 1) = _; rw [fderiv_sub hf hg]; rfl

/-- Homogeneity of `partialDeriv` under scalar multiplication. -/
theorem partialDeriv_const_mul {l : ℕ} {g : (Fin l → ℝ) → ℝ} {μ : Fin l → ℝ}
    (hg : DifferentiableAt ℝ g μ) (c : ℝ) (k : Fin l) :
    partialDeriv k (fun ν ↦ c * g ν) μ = c * partialDeriv k g μ := by
  have h : (fun ν ↦ c * g ν) = c • g := rfl; rw [partialDeriv_def, h, fderiv_const_smul hg]; rfl

private theorem fderiv_conjTranspose_mul_self {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁}
    (hA : DifferentiableAt ℝ A μ₀) (dμ : E₁) :
    fderiv ℝ (fun ν ↦ (A ν)ᴴ * A ν) μ₀ dμ =
      (fderiv ℝ A μ₀ dμ)ᴴ * A μ₀ + (A μ₀)ᴴ * (fderiv ℝ A μ₀ dμ) := by
  have hB : HasFDerivAt (fun ν ↦ (A ν)ᴴ * A ν) _ μ₀ :=
    matrixMulCLM.hasFDerivAt_of_bilinear
      (matrixConjTransposeCLM.hasFDerivAt.comp μ₀ hA.hasFDerivAt) hA.hasFDerivAt
  rw [hB.fderiv]; simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL_apply, add_comm]

end PartialDeriv

/-! ### Simple eigenvalues of real-analytic Hermitian matrix families -/

section HermitianEigenvalueAnalyticity

private def evalMatCLM {q : ℕ} :
    Matrix (Fin q) (Fin q) ℂ →L[ℝ] EuclideanSpace ℂ (Fin q) →L[ℝ] EuclideanSpace ℂ (Fin q) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun x ↦ M.toEuclideanLin x, map_add' := fun x y ↦ M.toEuclideanLin.map_add x y,
          map_smul' := fun r x ↦ (M.toEuclideanLin).map_smul_of_tower r x },
      map_add' := fun M₁ M₂ ↦ by
        ext x i; change ((M₁ + M₂) *ᵥ x.ofLp) i = (M₁ *ᵥ x.ofLp) i + (M₂ *ᵥ x.ofLp) i
        simp [Matrix.add_mulVec],
      map_smul' := fun r M ↦ by
        ext x i; change ((r • M) *ᵥ x.ofLp) i = (r : ℂ) * (M *ᵥ x.ofLp) i
        simp [Matrix.smul_mulVec, Complex.real_smul] }
    1 fun M x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact M.l2_opNorm_mulVec x

private theorem evalMatCLM_apply {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (x : EuclideanSpace ℂ (Fin q)) : evalMatCLM M x = M.toEuclideanLin x := rfl

/-- Simplicity of the `j`-th sorted eigenvalue of a Hermitian matrix `G`. -/
def IsSimpleEigenvalue {q : ℕ} (G : Matrix (Fin q) (Fin q) ℂ) (hG : G.IsHermitian)
    (j : Fin (Fintype.card (Fin q))) : Prop :=
  ∀ i : Fin (Fintype.card (Fin q)), i ≠ j → hG.eigenvalues₀ i ≠ hG.eigenvalues₀ j

private theorem inner_eigenvectorBasis_of_apply {q : ℕ} {G : Matrix (Fin q) (Fin q) ℂ}
    (hG : G.IsHermitian) {x : EuclideanSpace ℂ (Fin q)} {lam : ℝ}
    (heig : G.toEuclideanLin x = (lam : ℂ) • x) (i : Fin q) :
    (lam : ℂ) * ⟪hG.eigenvectorBasis i, x⟫_ℂ =
      (hG.eigenvalues i : ℂ) * ⟪hG.eigenvectorBasis i, x⟫_ℂ := by
  have hbi : G.toEuclideanLin (hG.eigenvectorBasis i) =
      (hG.eigenvalues i : ℂ) • hG.eigenvectorBasis i := by
    ext m; exact congrFun (hG.mulVec_eigenvectorBasis i) m
  rw [← inner_smul_right, ← heig, ← (isSymmetric_toEuclideanLin_iff.mpr hG) _ x, hbi,
    inner_smul_left, Complex.conj_ofReal]

private theorem exists_eigenvalue_of_eigenvector {q : ℕ} {G : Matrix (Fin q) (Fin q) ℂ}
    (hG : G.IsHermitian) {x : EuclideanSpace ℂ (Fin q)} (hx : x ≠ 0) {lam : ℝ}
    (heig : G.toEuclideanLin x = (lam : ℂ) • x) :
    ∃ i : Fin (Fintype.card (Fin q)), lam = hG.eigenvalues₀ i := by
  obtain ⟨i, hi⟩ : ∃ i : Fin q, ⟪hG.eigenvectorBasis i, x⟫_ℂ ≠ 0 := by
    by_contra hz; push Not at hz; apply hx; rw [← hG.eigenvectorBasis.sum_repr' x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hz i, zero_smul]
  have hlam :=
    Complex.ofReal_inj.mp (mul_right_cancel₀ hi (inner_eigenvectorBasis_of_apply hG heig i))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  refine ⟨e.symm i, ?_⟩
  conv_lhs => rw [hlam, ← Equiv.apply_symm_apply e i]
  exact hG.eigenvalues_apply_equivOfCardEq (e.symm i)

private theorem eq_zero_of_mem_eigenspace_orthogonal {q : ℕ} {G : Matrix (Fin q) (Fin q) ℂ}
    (hG : G.IsHermitian) {j : Fin (Fintype.card (Fin q))} (hsimp : IsSimpleEigenvalue G hG j)
    {v₀ : EuclideanSpace ℂ (Fin q)} (hv₀ : ‖v₀‖ = 1)
    (hGv₀ : G.toEuclideanLin v₀ = (hG.eigenvalues₀ j : ℂ) • v₀)
    {dw : EuclideanSpace ℂ (Fin q)} (hdw_orth : dw ∈ (ℂ ∙ v₀)ᗮ)
    (hdw_eig : G.toEuclideanLin dw = (hG.eigenvalues₀ j : ℂ) • dw) : dw = 0 := by
  let b := hG.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q))); let jn : Fin q := e j
  have hcoord : ∀ x, G.toEuclideanLin x = (hG.eigenvalues₀ j : ℂ) • x →
      x = ⟪b jn, x⟫_ℂ • b jn := fun x hx ↦ by
    have h0 : ∀ i : Fin q, i ≠ jn → ⟪b i, x⟫_ℂ = 0 := fun i hij ↦ by
      have hc : ((hG.eigenvalues₀ j : ℂ) - (hG.eigenvalues i : ℂ)) * ⟪b i, x⟫_ℂ = 0 := by
        rw [sub_mul, inner_eigenvectorBasis_of_apply hG hx i, sub_self]
      have hne : hG.eigenvalues i ≠ hG.eigenvalues₀ j := by
        rw [← Equiv.apply_symm_apply e i, hG.eigenvalues_apply_equivOfCardEq]
        exact hsimp (e.symm i) fun h ↦ hij (by simpa [jn] using congrArg e h)
      exact (mul_eq_zero.mp hc).resolve_left fun hd ↦
        hne (Complex.ofReal_inj.mp (sub_eq_zero.mp hd)).symm
    conv_lhs => rw [← b.sum_repr' x]
    exact Finset.sum_eq_single jn (fun i _ h ↦ by rw [h0 i h, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ jn) h)
  have hv₀_eq := hcoord v₀ hGv₀
  have hv₀_ne : ⟪b jn, v₀⟫_ℂ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hv₀_eq; have h0' := hv₀; simp [hv₀_eq] at h0'
  have hdw_span : dw = (⟪b jn, dw⟫_ℂ / ⟪b jn, v₀⟫_ℂ) • v₀ := by
    conv_lhs =>
      rw [hcoord dw hdw_eig, ← div_mul_cancel₀ ⟪b jn, dw⟫_ℂ hv₀_ne, ← smul_smul, ← hv₀_eq]
  have hvv : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have horth0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hdw_orth
  rw [hdw_span, inner_smul_right, hvv, mul_one] at horth0; rw [hdw_span, horth0, zero_smul]

private theorem hermitian_implicit_step {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] {q : ℕ} (G : E₁ → Matrix (Fin q) (Fin q) ℂ)
    (hG : ∀ μ, (G μ).IsHermitian) {μ₀ : E₁} (hG_an : AnalyticAt ℝ G μ₀)
    (j : Fin (Fintype.card (Fin q))) (hsimp : IsSimpleEigenvalue (G μ₀) (hG μ₀) j)
    {v₀ : EuclideanSpace ℂ (Fin q)} (hv₀ : ‖v₀‖ = 1)
    (hGv₀ : (G μ₀).toEuclideanLin v₀ = ((hG μ₀).eigenvalues₀ j : ℂ) • v₀) :
    ∃ ψ : E₁ → ℝ, AnalyticAt ℝ ψ μ₀ ∧ (∀ᶠ μ in 𝓝 μ₀, ∃ w : EuclideanSpace ℂ (Fin q),
        v₀ + w ≠ 0 ∧ (G μ).toEuclideanLin (v₀ + w) = (ψ μ : ℂ) • (v₀ + w)) ∧
      Tendsto ψ (𝓝 μ₀) (𝓝 ((hG μ₀).eigenvalues₀ j)) ∧
      ∀ dμ : E₁, fderiv ℝ ψ μ₀ dμ = Complex.re ⟪v₀, (fderiv ℝ G μ₀ dμ).toEuclideanLin v₀⟫_ℂ := by
  let E := EuclideanSpace ℂ (Fin q); let K : Submodule ℂ E := (ℂ ∙ v₀)ᗮ
  have : CompleteSpace ↥K := FiniteDimensional.completeSpace ℂ K
  let lam0 := (hG μ₀).eigenvalues₀ j
  let projK : E →L[ℝ] ↥K := K.orthogonalProjectionOnto.restrictScalars ℝ
  let incK : ↥K →L[ℝ] E := K.subtypeL.restrictScalars ℝ
  let ℓ₀ : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v₀).restrictScalars ℝ)
  let F : E₁ × (↥K × ℝ) → ↥K × ℝ := fun p ↦
    (projK (evalMatCLM (G p.1) (v₀ + incK p.2.1) - p.2.2 • (v₀ + incK p.2.1)),
     ℓ₀ (evalMatCLM (G p.1) (v₀ + incK p.2.1)) - p.2.2)
  let u₀ : E₁ × (↥K × ℝ) := (μ₀, (0, lam0))
  have hvv : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have hlam0_v₀ : lam0 • v₀ = ((hG μ₀).eigenvalues₀ j : ℂ) • v₀ := by
    ext m; simp [lam0]
  have hF_u₀ : F u₀ = (0, 0) := Prod.ext
    (by
      dsimp [F, u₀]
      rw [map_zero, add_zero, evalMatCLM_apply, hGv₀, hlam0_v₀, sub_self, map_zero])
    (by dsimp [F, u₀, ℓ₀]; rw [map_zero, add_zero, evalMatCLM_apply, hGv₀, inner_smul_right, hvv]
        simp [lam0])
  have hF_an : AnalyticAt ℝ F u₀ := by
    have hp2 : AnalyticAt ℝ (fun p : E₁ × (↥K × ℝ) ↦ v₀ + incK p.2.1) u₀ :=
      analyticAt_const.add ((incK.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))
    have hp3 : AnalyticAt ℝ (fun p : E₁ × (↥K × ℝ) ↦ p.2.2) u₀ :=
      analyticAt_snd.comp analyticAt_snd
    have hmat := (evalMatCLM.analyticAt_bilinear (G μ₀, v₀ + incK 0)).comp₂
      (hG_an.comp analyticAt_fst) hp2
    have hsm := ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).analyticAt_bilinear
      (lam0, v₀ + incK 0)).comp₂ hp3 hp2
    exact ((projK.analyticAt _).comp (hmat.sub hsm)).prod (((ℓ₀.analyticAt _).comp hmat).sub hp3)
  let DG₀ := fderiv ℝ G μ₀
  let TK := projK.comp ((evalMatCLM (G μ₀) - lam0 • ContinuousLinearMap.id ℝ E).comp incK)
  let DF₁ := (projK.comp ((evalMatCLM.flip v₀).comp DG₀)).comp (ContinuousLinearMap.fst ℝ E₁ _) +
    (TK.comp (ContinuousLinearMap.fst ℝ ↥K ℝ)).comp (ContinuousLinearMap.snd ℝ E₁ (↥K × ℝ))
  let DF₂ := (ℓ₀.comp ((evalMatCLM.flip v₀).comp DG₀)).comp (ContinuousLinearMap.fst ℝ E₁ _) -
    (ContinuousLinearMap.snd ℝ ↥K ℝ).comp (ContinuousLinearMap.snd ℝ E₁ (↥K × ℝ))
  let DF₀ : E₁ × (↥K × ℝ) →L[ℝ] ↥K × ℝ := DF₁.prod DF₂
  have hF_deriv : HasFDerivAt F DF₀ u₀ := by
    have hw_fd : HasFDerivAt (fun p : E₁ × (↥K × ℝ) ↦ v₀ + incK p.2.1)
        ((incK.comp (ContinuousLinearMap.fst ℝ ↥K ℝ)).comp (ContinuousLinearMap.snd ℝ E₁ (↥K × ℝ)))
        u₀ := ((hasFDerivAt_const v₀ u₀).add
      (incK.hasFDerivAt.comp u₀ (hasFDerivAt_fst.comp u₀ hasFDerivAt_snd))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hlam_fd := hasFDerivAt_snd.comp u₀ (hasFDerivAt_snd (𝕜 := ℝ) (E := E₁) (F := ↥K × ℝ))
    have hmat_fd := evalMatCLM.hasFDerivAt_of_bilinear
      (hG_an.differentiableAt.hasFDerivAt.comp u₀ (hasFDerivAt_fst (𝕜 := ℝ))) hw_fd
    have hsm_fd := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).hasFDerivAt_of_bilinear
      hlam_fd hw_fd
    have hv₀_orth : projK v₀ = 0 := K.orthogonalProjectionOnto_eq_zero_iff.mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self v₀)
    refine ((projK.hasFDerivAt.comp u₀ (hmat_fd.sub hsm_fd)).prodMk
      ((ℓ₀.hasFDerivAt.comp u₀ hmat_fd).sub hlam_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dμ, dw, dlam⟩ ↦ Prod.ext ?_ ?_)
    · dsimp only [u₀, DF₀, DF₁, TK]; simp [ContinuousLinearMap.precompL_apply, hv₀_orth]; abel
    · have horth : ⟪v₀, (G μ₀).toEuclideanLin (incK dw)⟫_ℂ = 0 := by
        rw [← (isSymmetric_toEuclideanLin_iff.mpr (hG μ₀)) v₀ (incK dw), hGv₀, inner_smul_left,
          Complex.conj_ofReal, show incK dw = (dw : E) from rfl,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp dw.2, mul_zero]
      dsimp only [u₀, DF₀, DF₂, ℓ₀, DG₀]
      simp [ContinuousLinearMap.precompL_apply, evalMatCLM_apply, horth]
  have hF_strict : HasStrictFDerivAt F DF₀ u₀ := hF_deriv.fderiv ▸ hF_an.hasStrictFDerivAt
  have hTK_inj : Function.Injective TK := (injective_iff_map_eq_zero _).mpr fun dw hdw ↦ by
    have hmem : evalMatCLM (G μ₀) (incK dw) - lam0 • incK dw ∈ (ℂ ∙ v₀) := by
      have h1 := K.orthogonalProjectionOnto_eq_zero_iff.mp hdw
      rwa [Submodule.orthogonal_orthogonal] at h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton (R := ℂ)).mp hmem
    change c • v₀ = evalMatCLM (G μ₀) (dw : E) - lam0 • (dw : E) at hc
    have hvw : ⟪v₀, (dw : E)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp dw.2
    have hlam0_dw : lam0 • (dw : E) = ((hG μ₀).eigenvalues₀ j : ℂ) • (dw : E) := by
      ext m; simp [lam0]
    have hc0 : c = 0 := by
      have hc1 : c = ⟪v₀, evalMatCLM (G μ₀) (dw : E) - lam0 • (dw : E)⟫_ℂ := by
        rw [← hc, inner_smul_right, hvv, mul_one]
      rw [hc1, hlam0_dw, inner_sub_right, evalMatCLM_apply,
        ← (isSymmetric_toEuclideanLin_iff.mpr (hG μ₀)) v₀ (dw : E), hGv₀, inner_smul_left,
        Complex.conj_ofReal, inner_smul_right]; simp [hvw]
    rw [hc0, zero_smul, eq_comm, sub_eq_zero, evalMatCLM_apply, hlam0_dw] at hc
    exact Subtype.ext (eq_zero_of_mem_eigenspace_orthogonal (hG μ₀) hsimp hv₀ hGv₀ dw.2 hc)
  have : FiniteDimensional ℝ ↥K := Module.Finite.trans ℂ ↥K
  let eK := (LinearEquiv.ofInjectiveEndo TK.toLinearMap hTK_inj).toContinuousLinearEquiv
  let negR : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  let eProd := eK.prodCongr negR
  have hDF_inr : DF₀ ∘L ContinuousLinearMap.inr ℝ E₁ (↥K × ℝ) = (eProd : ↥K × ℝ →L[ℝ] ↥K × ℝ) :=
    ContinuousLinearMap.ext fun ⟨dw, dlam⟩ ↦ Prod.ext
      (by simp [DF₀, DF₁, eProd, eK]) (by simp [DF₀, DF₂, eProd, negR])
  have if₂u : (DF₀ ∘L ContinuousLinearMap.inr ℝ E₁ (↥K × ℝ)).IsInvertible := ⟨eProd, hDF_inr.symm⟩
  let Φ := hF_strict.implicitFunctionOfProdDomain if₂u
  refine ⟨fun μ ↦ (Φ μ).2, analyticAt_snd.comp (hF_strict.analyticAt_implicitFunctionOfProdDomain
    if₂u hF_an), ?_, continuousAt_snd.tendsto.comp (hF_strict.tendsto_implicitFunctionOfProdDomain
    if₂u), ?_⟩
  · filter_upwards [hF_strict.eventually_apply_implicitFunctionOfProdDomain if₂u] with μ hμ
    rw [hF_u₀] at hμ; let w := (Φ μ).1; let lam := (Φ μ).2; let x := v₀ + (w : E)
    have hmem : evalMatCLM (G μ) x - lam • x ∈ (ℂ ∙ v₀) := by
      have h1 := K.orthogonalProjectionOnto_eq_zero_iff.mp (congrArg Prod.fst hμ)
      rwa [Submodule.orthogonal_orthogonal] at h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton (R := ℂ)).mp hmem
    change c • v₀ = evalMatCLM (G μ) x - lam • x at hc
    have hvw : ⟪v₀, (w : E)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have hvx : ⟪v₀, x⟫_ℂ = 1 := by
      change ⟪v₀, v₀ + (w : E)⟫_ℂ = 1; rw [inner_add_right, hvv, hvw, add_zero]
    have hlam_smul : lam • x = (lam : ℂ) • x := by ext m; simp
    have hc1 : c = ⟪v₀, evalMatCLM (G μ) x - lam • x⟫_ℂ := by
      rw [← hc, inner_smul_right, hvv, mul_one]
    have hre : c.re = 0 := by
      rw [hc1, hlam_smul, inner_sub_right, inner_smul_right, hvx, mul_one, Complex.sub_re,
        Complex.ofReal_re]
      exact congrArg Prod.snd hμ
    have hwc : ⟪(w : E), evalMatCLM (G μ) x - lam • x⟫_ℂ = 0 := by
      rw [← hc, inner_smul_right, ← inner_conj_symm (w : E) v₀, hvw, map_zero, mul_zero]
    have hxc : ⟪x, evalMatCLM (G μ) x - lam • x⟫_ℂ = c := by
      change ⟪v₀ + (w : E), evalMatCLM (G μ) x - lam • x⟫_ℂ = c
      rw [inner_add_left, ← hc1, hwc, add_zero]
    have hrealG : (⟪x, (G μ).toEuclideanLin x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp
      (by rw [inner_conj_symm, (isSymmetric_toEuclideanLin_iff.mpr (hG μ)) x x])
    have him_lam : ((lam : ℂ) * ⟪x, x⟫_ℂ).im = 0 := by
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_im, Complex.mul_im]; simp
    have him : c.im = 0 := by
      rw [← hxc, hlam_smul, inner_sub_right, evalMatCLM_apply, inner_smul_right, Complex.sub_im,
        hrealG, him_lam, sub_zero]
    rw [show c = 0 from Complex.ext hre him, zero_smul, eq_comm, sub_eq_zero, hlam_smul] at hc
    exact ⟨(w : E), fun hx0 ↦ by simp [x, hx0] at hvx, hc⟩
  · intro dμ
    have hcomp_fd : HasFDerivAt (fun μ ↦ (Φ μ).2) _ μ₀ := hasFDerivAt_snd.comp μ₀
      (hF_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).hasFDerivAt
    have hinv_snd : ∀ y : ↥K × ℝ,
        ((DF₀ ∘L ContinuousLinearMap.inr ℝ E₁ (↥K × ℝ)).inverse y).2 = -y.2 := fun y ↦ by
      rw [hDF_inr, ContinuousLinearMap.inverse_equiv]; rfl
    rw [hcomp_fd.fderiv]
    change -(((DF₀ ∘L ContinuousLinearMap.inr ℝ E₁ (↥K × ℝ)).inverse
      (DF₀ (ContinuousLinearMap.inl ℝ E₁ (↥K × ℝ) dμ))).2) = _
    rw [hinv_snd, neg_neg]
    simp [DF₀, DF₂, ℓ₀, evalMatCLM_apply, DG₀]

private theorem eventually_eq_hermitian_eigenvalues₀ {E₁ : Type*} [PseudoMetricSpace E₁]
    {q : ℕ} (G : E₁ → Matrix (Fin q) (Fin q) ℂ)
    (hG : ∀ μ, (G μ).IsHermitian) {μ₀ : E₁} (hG_cont : ContinuousAt G μ₀)
    (j : Fin (Fintype.card (Fin q))) (hsimp : IsSimpleEigenvalue (G μ₀) (hG μ₀) j)
    {ψ : E₁ → ℝ} (hψ_eig : ∀ᶠ μ in 𝓝 μ₀, ∃ w : EuclideanSpace ℂ (Fin q),
      w ≠ 0 ∧ (G μ).toEuclideanLin w = (ψ μ : ℂ) • w)
    (hψ_tend : Tendsto ψ (𝓝 μ₀) (𝓝 ((hG μ₀).eigenvalues₀ j))) :
    ψ =ᶠ[𝓝 μ₀] (fun μ ↦ (hG μ).eigenvalues₀ j) := by
  have hcont : ∀ i, Tendsto (fun μ ↦ (hG μ).eigenvalues₀ i) (𝓝 μ₀)
      (𝓝 ((hG μ₀).eigenvalues₀ i)) := fun i ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hG_cont ε hε
    exact ⟨δ, hδ, fun {μ} hμ ↦ ((hG μ).abs_eigenvalues₀_sub_le_norm (hG μ₀) i).trans_lt
      (by simpa [Real.dist_eq, dist_eq_norm] using hball hμ)⟩
  have hdiff : ∀ᶠ μ in 𝓝 μ₀, ∀ i, i ≠ j → ψ μ ≠ (hG μ).eigenvalues₀ i := by
    rw [Filter.eventually_all]; intro i; by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · exact ((hψ_tend.sub (hcont i)).eventually_ne (sub_ne_zero.mpr (hsimp i hij).symm)).mono
        fun _ h _ ↦ sub_ne_zero.mp h
  filter_upwards [hψ_eig, hdiff] with μ ⟨w, hne, hGw⟩ hne_other
  obtain ⟨i, hi⟩ := exists_eigenvalue_of_eigenvector (hG μ) hne hGw
  by_cases hij : i = j
  · subst hij; exact hi
  · exact absurd hi (hne_other i hij)

/-- Real-analyticity of a simple eigenvalue of a real-analytic Hermitian matrix family. -/
theorem analyticAt_hermitian_eigenvalues₀_of_isSimple {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] {q : ℕ} (G : E₁ → Matrix (Fin q) (Fin q) ℂ)
    (hG : ∀ μ, (G μ).IsHermitian) {μ₀ : E₁} (hG_an : AnalyticAt ℝ G μ₀)
    (j : Fin (Fintype.card (Fin q))) (hsimp : IsSimpleEigenvalue (G μ₀) (hG μ₀) j) :
    AnalyticAt ℝ (fun μ ↦ (hG μ).eigenvalues₀ j) μ₀ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  let v₀ : EuclideanSpace ℂ (Fin q) := (hG μ₀).eigenvectorBasis (e j)
  have hGv₀ : (G μ₀).toEuclideanLin v₀ = ((hG μ₀).eigenvalues₀ j : ℂ) • v₀ := by
    rw [← (hG μ₀).eigenvalues_apply_equivOfCardEq j]
    ext m; exact congrFun ((hG μ₀).mulVec_eigenvectorBasis (e j)) m
  obtain ⟨ψ, hψ_an, hψ_eig, hψ_tend, _⟩ := hermitian_implicit_step G hG hG_an j hsimp
    ((hG μ₀).eigenvectorBasis.norm_eq_one (e j)) hGv₀
  exact hψ_an.congr (eventually_eq_hermitian_eigenvalues₀ G hG hG_an.continuousAt j hsimp
    (hψ_eig.mono fun _ ⟨w, hne, hGw⟩ ↦ ⟨v₀ + w, hne, hGw⟩) hψ_tend)

/-- Derivative of a simple eigenvalue of a real-analytic Hermitian matrix family. -/
theorem fderiv_hermitian_eigenvalues₀_of_isSimple {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] {q : ℕ} (G : E₁ → Matrix (Fin q) (Fin q) ℂ)
    (hG : ∀ μ, (G μ).IsHermitian) {μ₀ : E₁} (hG_an : AnalyticAt ℝ G μ₀)
    (j : Fin (Fintype.card (Fin q))) (hsimp : IsSimpleEigenvalue (G μ₀) (hG μ₀) j)
    {v₀ : EuclideanSpace ℂ (Fin q)} (hv₀ : ‖v₀‖ = 1)
    (hGv₀ : (G μ₀).toEuclideanLin v₀ = ((hG μ₀).eigenvalues₀ j : ℂ) • v₀) (dμ : E₁) :
    fderiv ℝ (fun μ ↦ (hG μ).eigenvalues₀ j) μ₀ dμ =
      Complex.re ⟪v₀, (fderiv ℝ G μ₀ dμ).toEuclideanLin v₀⟫_ℂ := by
  obtain ⟨ψ, _, hψ_eig, hψ_tend, hψ_fd⟩ := hermitian_implicit_step G hG hG_an j hsimp hv₀ hGv₀
  rw [← (eventually_eq_hermitian_eigenvalues₀ G hG hG_an.continuousAt j hsimp
    (hψ_eig.mono fun _ ⟨w, hne, hGw⟩ ↦ ⟨v₀ + w, hne, hGw⟩) hψ_tend).fderiv_eq]; exact hψ_fd dμ

end HermitianEigenvalueAnalyticity

/-! ### Lemma `lem:sval_der` and Equation `eq:sval_der` -/

section SingularValueAnalyticity

private theorem toEuclideanLin_conjTranspose_mul {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℂ)
    (Y : Matrix (Fin p) (Fin r) ℂ) :
    (Xᴴ * Y).toEuclideanLin = X.toEuclideanLin.adjoint ∘ₗ Y.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext v i; change ((Xᴴ * Y) *ᵥ v.ofLp) i = (Xᴴ *ᵥ (Y *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]

private theorem sq_singularValues_eq_gram_eigenvalues₀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (hG : (Aᴴ * A).IsHermitian) (i : Fin (Fintype.card (Fin q))) :
    A.toEuclideanLin.singularValues (i : ℕ) ^ 2 = hG.eigenvalues₀ i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  have he : ∀ k : Fin (Fintype.card (Fin q)),
      (A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin) ((hG.eigenvectorBasis.reindex e.symm) k) =
        (hG.eigenvalues₀ k : ℂ) • (hG.eigenvectorBasis.reindex e.symm) k := fun k ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, ← toEuclideanLin_conjTranspose_mul]
    have hmul : (Aᴴ * A).toEuclideanLin (hG.eigenvectorBasis (e k)) =
        (hG.eigenvalues (e k) : ℂ) • hG.eigenvectorBasis (e k) := by
      ext m; exact congrFun (hG.mulVec_eigenvectorBasis (e k)) m
    rw [hmul, hG.eigenvalues_apply_equivOfCardEq k]
  exact A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (hG.eigenvectorBasis.reindex e.symm) hG.eigenvalues₀_antitone he i

private theorem isSimpleEigenvalue_gram {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℂ}
    (hG : (Aᴴ * A).IsHermitian) {j : ℕ} (hsimp : IsSimpleSingularValue A j)
    (hj : j < Fintype.card (Fin q)) : IsSimpleEigenvalue (Aᴴ * A) hG ⟨j, hj⟩ := fun i hij ↦ by
  rw [← sq_singularValues_eq_gram_eigenvalues₀ A hG i,
    ← sq_singularValues_eq_gram_eigenvalues₀ A hG ⟨j, hj⟩]
  exact fun hsq ↦ hsimp i (Fin.val_ne_of_ne hij) ((sq_eq_sq₀
    (A.toEuclideanLin.singularValues_nonneg i) (A.toEuclideanLin.singularValues_nonneg j)).mp hsq)

/-- Continuity of `μ ↦ (A μ).toEuclideanLin.singularValues j` from Weyl's perturbation bound. -/
theorem continuousAt_singularValues {E₁ : Type*} [PseudoMetricSpace E₁]
    {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁} (hA : ContinuousAt A μ₀) (j : ℕ) :
    ContinuousAt (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ :=
  Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hA ε hε
    exact ⟨δ, hδ, fun {μ} hμ ↦ (abs_singularValues_sub_le (A μ) (A μ₀) j).trans_lt
      (by simpa [Real.dist_eq, dist_eq_norm] using hball hμ)⟩

private theorem gram_sq_analyticAt {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁}
    (hA : AnalyticAt ℝ A μ₀) {j : ℕ} (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j)
    (hsimp : IsSimpleSingularValue (A μ₀) j) :
    AnalyticAt ℝ (fun μ ↦ (A μ).toEuclideanLin.singularValues j ^ 2) μ₀ := by
  have hj : j < Fintype.card (Fin q) := by
    rw [Fintype.card_fin]; exact lt_right_of_singularValues_pos hσ_pos
  let G : E₁ → Matrix (Fin q) (Fin q) ℂ := fun μ ↦ (A μ)ᴴ * A μ
  have hG : ∀ μ, (G μ).IsHermitian := fun μ ↦ Matrix.isHermitian_conjTranspose_mul_self (A μ)
  have hG_an : AnalyticAt ℝ G μ₀ := (matrixMulCLM.analyticAt_bilinear _).comp₂
    ((matrixConjTransposeCLM.analyticAt _).fun_comp hA) hA
  exact (analyticAt_hermitian_eigenvalues₀_of_isSimple G hG hG_an ⟨j, hj⟩
    (isSimpleEigenvalue_gram (hG μ₀) hsimp hj)).congr
    (Eventually.of_forall fun μ ↦ (sq_singularValues_eq_gram_eigenvalues₀ (A μ) (hG μ) _).symm)

/-- **Real-analyticity of a simple nonzero singular value (`lem:sval_der`)**. -/
theorem analyticAt_singularValues_of_isSimple {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁}
    (hA : AnalyticAt ℝ A μ₀) {j : ℕ} (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j)
    (hsimp : IsSimpleSingularValue (A μ₀) j) :
    AnalyticAt ℝ (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ :=
  ((analyticAt_real_sqrt (sq_pos_of_pos hσ_pos)).comp_of_eq
    (gram_sq_analyticAt hA hσ_pos hsimp) rfl).congr
    (Eventually.of_forall fun μ ↦ Real.sqrt_sq ((A μ).toEuclideanLin.singularValues_nonneg j))

/-- Real/imaginary-part variant of `analyticAt_singularValues_of_isSimple` (`lem:sval_der`). -/
theorem analyticAt_singularValues_of_re_im {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁}
    (hRe : AnalyticAt ℝ (fun μ ↦ matrixRealPart (A μ)) μ₀)
    (hIm : AnalyticAt ℝ (fun μ ↦ matrixImagPart (A μ)) μ₀) {j : ℕ}
    (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j)
    (hsimp : IsSimpleSingularValue (A μ₀) j) :
    AnalyticAt ℝ (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ :=
  analyticAt_singularValues_of_isSimple (analyticAt_matrix_iff_realPart_imagPart.mpr ⟨hRe, hIm⟩)
    hσ_pos hsimp

/-- **Fréchet derivative of a simple nonzero singular value (`lem:sval_der`, `eq:sval_der`)**. -/
theorem fderiv_singularValues_of_isSimple {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] {p q : ℕ} {A : E₁ → Matrix (Fin p) (Fin q) ℂ} {μ₀ : E₁}
    (hA : AnalyticAt ℝ A μ₀) {j : ℕ} (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j)
    (hsimp : IsSimpleSingularValue (A μ₀) j) {u_j : EuclideanSpace ℂ (Fin p)}
    {v_j : EuclideanSpace ℂ (Fin q)} (hv : ‖v_j‖ = 1)
    (hAv : (A μ₀).toEuclideanLin v_j = ((A μ₀).toEuclideanLin.singularValues j : ℂ) • u_j)
    (hAadju : (A μ₀).toEuclideanLin.adjoint u_j =
      ((A μ₀).toEuclideanLin.singularValues j : ℂ) • v_j) (dμ : E₁) :
    fderiv ℝ (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ dμ =
      Complex.re ⟪u_j, (fderiv ℝ A μ₀ dμ).toEuclideanLin v_j⟫_ℂ := by
  have hj : j < Fintype.card (Fin q) := by
    rw [Fintype.card_fin]; exact lt_right_of_singularValues_pos hσ_pos
  let jIdx : Fin (Fintype.card (Fin q)) := ⟨j, hj⟩
  let G : E₁ → Matrix (Fin q) (Fin q) ℂ := fun μ ↦ (A μ)ᴴ * A μ
  have hG : ∀ μ, (G μ).IsHermitian := fun μ ↦ Matrix.isHermitian_conjTranspose_mul_self (A μ)
  have hG_an : AnalyticAt ℝ G μ₀ := (matrixMulCLM.analyticAt_bilinear _).comp₂
    ((matrixConjTransposeCLM.analyticAt _).fun_comp hA) hA
  have hGv₀ : (G μ₀).toEuclideanLin v_j = ((hG μ₀).eigenvalues₀ jIdx : ℂ) • v_j := by
    rw [← sq_singularValues_eq_gram_eigenvalues₀ (A μ₀) (hG μ₀) jIdx,
      toEuclideanLin_conjTranspose_mul, LinearMap.comp_apply, hAv, map_smul, hAadju, smul_smul]
    congr 1; push_cast; ring
  have hG_fd := fderiv_hermitian_eigenvalues₀_of_isSimple G hG hG_an jIdx
    (isSimpleEigenvalue_gram (hG μ₀) hsimp hj) hv hGv₀ dμ
  rw [← show (fun μ ↦ (A μ).toEuclideanLin.singularValues j ^ 2) = fun μ ↦ (hG μ).eigenvalues₀ jIdx
    from funext fun μ ↦ sq_singularValues_eq_gram_eigenvalues₀ (A μ) (hG μ) jIdx] at hG_fd
  set σ₀ := (A μ₀).toEuclideanLin.singularValues j; set dA := fderiv ℝ A μ₀ dμ
  have hdG_inner : ⟪v_j, (fderiv ℝ G μ₀ dμ).toEuclideanLin v_j⟫_ℂ =
      (σ₀ : ℂ) * starRingEnd ℂ ⟪u_j, dA.toEuclideanLin v_j⟫_ℂ +
        (σ₀ : ℂ) * ⟪u_j, dA.toEuclideanLin v_j⟫_ℂ := by
    rw [fderiv_conjTranspose_mul_self hA.differentiableAt dμ, map_add, LinearMap.add_apply,
      inner_add_right, toEuclideanLin_conjTranspose_mul, toEuclideanLin_conjTranspose_mul,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, hAv, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm u_j (dA.toEuclideanLin v_j), Complex.conj_conj]
  have hsq_deriv : fderiv ℝ (fun μ ↦ (A μ).toEuclideanLin.singularValues j ^ 2) μ₀ dμ =
      2 * σ₀ * Complex.re ⟪u_j, dA.toEuclideanLin v_j⟫_ℂ := by
    rw [hG_fd, hdG_inner, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]; ring
  have hcomp_fd : HasFDerivAt (fun μ ↦ Real.sqrt ((A μ).toEuclideanLin.singularValues j ^ 2)) _
      μ₀ := (Real.hasDerivAt_sqrt (sq_pos_of_pos hσ_pos).ne').comp_hasFDerivAt μ₀
    (gram_sq_analyticAt hA hσ_pos hsimp).differentiableAt.hasFDerivAt
  rw [show (fun μ ↦ Real.sqrt ((A μ).toEuclideanLin.singularValues j ^ 2)) =
    fun μ ↦ (A μ).toEuclideanLin.singularValues j from
      funext fun μ ↦ Real.sqrt_sq ((A μ).toEuclideanLin.singularValues_nonneg j)] at hcomp_fd
  rw [hcomp_fd.fderiv, smul_apply, smul_eq_mul, hsq_deriv, Real.sqrt_sq hσ_pos.le]
  have hσne : σ₀ ≠ 0 := hσ_pos.ne'; field_simp [hσne]

/-- **Equation `eq:sval_der` (`lem:sval_der`)**. -/
theorem partialDeriv_singularValues_eq {l p q : ℕ} {A : (Fin l → ℝ) → Matrix (Fin p) (Fin q) ℂ}
    {μ₀ : Fin l → ℝ} (hA : AnalyticAt ℝ A μ₀) {j : ℕ}
    (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j) (hsimp : IsSimpleSingularValue (A μ₀) j)
    {u_j : EuclideanSpace ℂ (Fin p)} {v_j : EuclideanSpace ℂ (Fin q)} (hv : ‖v_j‖ = 1)
    (hAv : (A μ₀).toEuclideanLin v_j = ((A μ₀).toEuclideanLin.singularValues j : ℂ) • u_j)
    (hAadju : (A μ₀).toEuclideanLin.adjoint u_j =
      ((A μ₀).toEuclideanLin.singularValues j : ℂ) • v_j) (k : Fin l) :
    partialDeriv k (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ =
      Complex.re ⟪u_j, (partialDeriv k A μ₀).toEuclideanLin v_j⟫_ℂ :=
  fderiv_singularValues_of_isSimple hA hσ_pos hsimp hv hAv hAadju (Pi.single k 1)

/-- Real/imaginary-part variant of `partialDeriv_singularValues_eq` (`eq:sval_der`). -/
theorem partialDeriv_singularValues_eq_of_re_im {l p q : ℕ}
    {A : (Fin l → ℝ) → Matrix (Fin p) (Fin q) ℂ} {μ₀ : Fin l → ℝ}
    (hRe : AnalyticAt ℝ (fun μ ↦ matrixRealPart (A μ)) μ₀)
    (hIm : AnalyticAt ℝ (fun μ ↦ matrixImagPart (A μ)) μ₀) {j : ℕ}
    (hσ_pos : 0 < (A μ₀).toEuclideanLin.singularValues j) (hsimp : IsSimpleSingularValue (A μ₀) j)
    {u_j : EuclideanSpace ℂ (Fin p)} {v_j : EuclideanSpace ℂ (Fin q)} (hv : ‖v_j‖ = 1)
    (hAv : (A μ₀).toEuclideanLin v_j = ((A μ₀).toEuclideanLin.singularValues j : ℂ) • u_j)
    (hAadju : (A μ₀).toEuclideanLin.adjoint u_j =
      ((A μ₀).toEuclideanLin.singularValues j : ℂ) • v_j) (k : Fin l) :
    partialDeriv k (fun μ ↦ (A μ).toEuclideanLin.singularValues j) μ₀ =
      Complex.re ⟪u_j, (partialDeriv k A μ₀).toEuclideanLin v_j⟫_ℂ :=
  partialDeriv_singularValues_eq (analyticAt_matrix_iff_realPart_imagPart.mpr ⟨hRe, hIm⟩)
    hσ_pos hsimp hv hAv hAadju k

end SingularValueAnalyticity

/-! ### Corollaries for `(P.atParam ν).evalReal s` and `g(s; ν)` -/

section QMPAndGapCorollaries

private def evalComplexCLM : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℝ) 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (1 : ℂ)) +
    ((ContinuousLinearMap.proj (R := ℝ) 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight Complex.I)

private theorem hasFDerivAt_evalReal {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (s₀ : Fin 2 → ℝ) : HasFDerivAt P.evalReal
      ((((ContinuousLinearMap.id ℂ ℂ).smulRight P.M).restrictScalars ℝ).comp
          ((2 * evalComplexCLM s₀) • evalComplexCLM) +
        (((ContinuousLinearMap.id ℂ ℂ).smulRight P.C).restrictScalars ℝ).comp evalComplexCLM)
      s₀ := by
  let smM := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.M).restrictScalars ℝ
  let smC := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.C).restrictScalars ℝ
  have hz := evalComplexCLM.hasFDerivAt (x := s₀)
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * evalComplexCLM s₀) (evalComplexCLM s₀) := by
    simpa using hasDerivAt_pow 2 (evalComplexCLM s₀)
  refine ((((smM.hasFDerivAt.comp s₀ (hpow.comp_hasFDerivAt s₀ hz)).add
      (smC.hasFDerivAt.comp s₀ hz)).add (hasFDerivAt_const P.K s₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_fderiv (by ext v i j; simp [smM, smC])
  have hs : evalComplexCLM s = (s 0 : ℂ) + (s 1 : ℂ) * Complex.I := by
    simp [evalComplexCLM, Complex.real_smul]
  rw [RectQuadraticMatrixPoly.evalReal_def, RectQuadraticMatrixPoly.eval_def, ← hs]; rfl

/-- The `s₀`-partial derivative of `P.evalReal` is `P'(s₀ + i s₁)`. -/
theorem partialDeriv_evalReal_zero {m n : ℕ} (P : RectQuadraticMatrixPoly m n) (s₀ : Fin 2 → ℝ) :
    partialDeriv 0 P.evalReal s₀ = P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) := by
  rw [partialDeriv_def, (hasFDerivAt_evalReal P s₀).fderiv]
  simp [evalComplexCLM, RectQuadraticMatrixPoly.derivEval_def, Complex.real_smul]

/-- The `s₁`-partial derivative of `P.evalReal` is `i P'(s₀ + i s₁)`. -/
theorem partialDeriv_evalReal_one {m n : ℕ} (P : RectQuadraticMatrixPoly m n) (s₀ : Fin 2 → ℝ) :
    partialDeriv 1 P.evalReal s₀ =
      Complex.I • P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) := by
  rw [partialDeriv_def, (hasFDerivAt_evalReal P s₀).fderiv]
  simp [evalComplexCLM, RectQuadraticMatrixPoly.derivEval_def, Complex.real_smul, smul_add,
    smul_smul, mul_comm Complex.I]

private theorem analyticAt_evalReal_s {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (s₀ : Fin 2 → ℝ) : AnalyticAt ℝ P.evalReal s₀ := by
  let smM := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.M).restrictScalars ℝ
  let smC := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.C).restrictScalars ℝ
  have hz := evalComplexCLM.analyticAt s₀
  exact ((((smM.analyticAt _).fun_comp (hz.pow 2)).add ((smC.analyticAt _).fun_comp hz)).add
    (analyticAt_const (v := P.K))).congr (Eventually.of_forall fun s ↦ by
      ext i j; simp [smM, smC, evalComplexCLM, RectQuadraticMatrixPoly.evalReal_def,
        RectQuadraticMatrixPoly.eval_def, Complex.real_smul])

section ParamCorollaries

variable {n d sm sc sk : ℕ} (P : ParamQuadraticMatrixPoly n d sm sc sk)

/-- Parameter partial derivative `∂_{ν_k} P(ν, s₀) = z₀^2 ∂_k M + z₀ ∂_k C + ∂_k K`. -/
theorem partialDeriv_paramEvalReal_param {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (k : Fin d) :
    partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ =
      ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2 • partialDeriv k P.M ν₀ +
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • partialDeriv k P.C ν₀ +
        partialDeriv k P.K ν₀ := by
  let z₀ : ℂ := (s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I
  have htot : HasFDerivAt (fun ν ↦ (P.atParam ν).evalReal s₀) _ ν₀ :=
    (((ContinuousLinearMap.lsmul ℝ ℂ (z₀ ^ 2)).hasFDerivAt.comp ν₀
        (P.analyticOnNhd_M ν₀ hν₀).differentiableAt.hasFDerivAt).add
      ((ContinuousLinearMap.lsmul ℝ ℂ z₀).hasFDerivAt.comp ν₀
        (P.analyticOnNhd_C ν₀ hν₀).differentiableAt.hasFDerivAt)).add
      (P.analyticOnNhd_K ν₀ hν₀).differentiableAt.hasFDerivAt
  rw [partialDeriv_def, htot.fderiv]; simp [partialDeriv_def, z₀, add_smul]

private theorem analyticAt_paramEvalReal_param {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) : AnalyticAt ℝ (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ :=
  ((((ContinuousLinearMap.lsmul ℝ ℂ (((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2)).analyticAt
      _).fun_comp (P.analyticOnNhd_M ν₀ hν₀)).add
    (((ContinuousLinearMap.lsmul ℝ ℂ ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).analyticAt
      _).fun_comp (P.analyticOnNhd_C ν₀ hν₀))).add (P.analyticOnNhd_K ν₀ hν₀)

/-- Joint real-analyticity of `(ν, s) ↦ σ_min(P(ν, s))` at simple nonzero singular values. -/
theorem analyticAt_minSingularValue_paramEvalReal {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1)) :
    AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦
      ((P.atParam p.1).evalReal p.2).minSingularValue) (ν₀, s₀) :=
  (analyticAt_singularValues_of_isSimple (P.analyticOnNhd_evalJoint (ν₀, s₀) ⟨hν₀, Set.mem_univ _⟩)
    (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
    (Eventually.of_forall fun p ↦ (minSingularValue_eq_singularValues _).symm)

/-- Partial derivative `∂_{s_0} σ_min(P(ν₀, s₀)) = Re ⟨u, P'(s₀ + i s₁; ν₀) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_s_zero (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ = Complex.re ⟪u,
      ((P.atParam ν₀).derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_s (P.atParam ν₀) s₀) hσ_pos hsimp hv
    hAv hAadju 0, partialDeriv_evalReal_zero]

/-- Partial derivative `∂_{s_1} σ_min(P(ν₀, s₀)) = -Im ⟨u, P'(s₀ + i s₁; ν₀) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_s_one (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ = -Complex.im ⟪u,
      ((P.atParam ν₀).derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_s (P.atParam ν₀) s₀) hσ_pos hsimp hv
    hAv hAadju 1, partialDeriv_evalReal_one]
  have hsm : (Complex.I • (P.atParam ν₀).derivEval
      ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin =
      Complex.I • ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin := by
    ext x i; simp [PiLp.smul_apply]
  rw [hsm]
  simp [inner_smul_right]

/-- Partial derivative `∂_{ν_k} σ_min(P(ν₀, s₀)) = Re ⟨u, (∂_{ν_k} P(ν₀, s₀)) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_param {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) (k : Fin d) :
    partialDeriv k (fun ν ↦ ((P.atParam ν).evalReal s₀).minSingularValue) ν₀ = Complex.re ⟪u,
      (partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  exact partialDeriv_singularValues_eq (analyticAt_paramEvalReal_param P hν₀ s₀) hσ_pos hsimp hv
    hAv hAadju k

/-- Pseudospectrum gap function `g(s; ν) := σ_min(P(ν, s)) - ε p_w(‖s‖)` (`eq:defn_g2`). -/
def ParamQuadraticMatrixPoly.paramGap (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ)
    (s : Fin 2 → ℝ) : ℝ :=
  ((P.atParam ν).evalReal s).minSingularValue - ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2))

theorem ParamQuadraticMatrixPoly.paramGap_def (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ)
    (s : Fin 2 → ℝ) : P.paramGap w ε ν s = ((P.atParam ν).evalReal s).minSingularValue -
      ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) := rfl

/-- Identification of `P.paramGap` with `(P.atParam ν).pseudospectrumGap` on `s₀ + i s₁`. -/
theorem ParamQuadraticMatrixPoly.paramGap_eq_pseudospectrumGap (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s : Fin 2 → ℝ) : P.paramGap w ε ν s =
      (P.atParam ν).pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) := by
  have hnorm : ‖(s 0 : ℂ) + (s 1 : ℂ) * Complex.I‖ = Real.sqrt (s 0 ^ 2 + s 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  simp [ParamQuadraticMatrixPoly.paramGap_def, RectQuadraticMatrixPoly.pseudospectrumGap_def,
    RectQuadraticMatrixPoly.evalReal_def, hnorm]

/-- Joint real-analyticity of `(ν, s) ↦ g(s; ν)` when `σ_min(P(ν₀, s₀))` is simple nonzero and
`p_w(‖s₀‖) ≠ 0`. -/
theorem analyticAt_paramGap (w : PerturbWeights) (ε : ℝ) {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) :
    AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) (ν₀, s₀) := by
  have hsnd : AnalyticAt ℝ (Prod.snd : (Fin d → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) (ν₀, s₀) :=
    analyticAt_snd
  have h2 : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦
      w.scalingFun (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2))) (ν₀, s₀) :=
    (w.analyticAt_scalingFun_norm hpw).comp_of_eq hsnd rfl
  exact (analyticAt_minSingularValue_paramEvalReal P hν₀ s₀ hσ_pos hsimp).sub
    (analyticAt_const.mul h2)

/-- Coordinate partial derivative of `s ↦ p_w(‖s‖)` away from zeros of `p_w`. -/
theorem partialDeriv_scalingFun_norm (w : PerturbWeights) {s₀ : Fin 2 → ℝ}
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) (k : Fin 2) :
    partialDeriv k (fun s : Fin 2 → ℝ ↦ w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2))) s₀ =
      (2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ k /
        w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) := by
  let Q : (Fin 2 → ℝ) → ℝ := fun s ↦
    w.wm ^ 2 * (s 0 ^ 2 + s 1 ^ 2) ^ 2 + w.wc ^ 2 * (s 0 ^ 2 + s 1 ^ 2) + w.wk ^ 2
  have hsq : (fun s : Fin 2 → ℝ ↦ w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2))) =
      fun s ↦ Real.sqrt (Q s) := funext fun s ↦ by
    have hnn : 0 ≤ s 0 ^ 2 + s 1 ^ 2 := by positivity
    simp only [Q, PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def]
    rw [show Real.sqrt (s 0 ^ 2 + s 1 ^ 2) ^ 4 = (Real.sqrt (s 0 ^ 2 + s 1 ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hnn]
  have hQ_pos : 0 < Q s₀ := lt_of_le_of_ne (by dsimp [Q]; positivity) fun h ↦
    (by simpa [← congrFun hsq s₀] using hpw : Real.sqrt (Q s₀) ≠ 0) (by rw [← h, Real.sqrt_zero])
  let c : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ)
  have hn2 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ s 0 ^ 2 + s 1 ^ 2)
      ((2 * s₀ 0) • c 0 + (2 * s₀ 1) • c 1) s₀ :=
    (((c 0).hasFDerivAt.pow 2).add ((c 1).hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp [c])
  have hQ_fd : HasFDerivAt Q ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) •
      ((2 * s₀ 0) • c 0 + (2 * s₀ 1) • c 1)) s₀ := ((((hn2.pow 2).const_mul (w.wm ^ 2)).add
    (hn2.const_mul (w.wc ^ 2))).add (hasFDerivAt_const (w.wk ^ 2) s₀)).congr_fderiv
    (by ext v; simp only [add_apply, smul_apply, smul_eq_mul]; change _ + (0 : ℝ) = _; ring)
  have hrt_fd : HasFDerivAt (fun s : Fin 2 → ℝ ↦ Real.sqrt (Q s)) _ s₀ :=
    (Real.hasDerivAt_sqrt hQ_pos.ne').comp_hasFDerivAt s₀ hQ_fd
  rw [hsq, partialDeriv_def, show fderiv ℝ (fun s ↦ Real.sqrt (Q s)) s₀ = _ from hrt_fd.fderiv,
    (congrFun hsq s₀).symm]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
    c]; fin_cases k <;> norm_num <;> ring

/-- Parameter partial derivative `∂_{ν_k} g(s₀; ν₀) = Re ⟨u, (∂_{ν_k} P(ν₀, s₀)) v⟩`. -/
theorem partialDeriv_paramGap_param (w : PerturbWeights) (ε : ℝ) {ν₀ : Fin d → ℝ}
    (hν₀ : ν₀ ∈ P.domain) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) (k : Fin d) :
    partialDeriv k (fun ν ↦ P.paramGap w ε ν s₀) ν₀ = Complex.re ⟪u,
      (partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  have hσ : AnalyticAt ℝ (fun ν ↦ ((P.atParam ν).evalReal s₀).minSingularValue) ν₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_paramEvalReal_param P hν₀ s₀)
      (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun ν ↦ (minSingularValue_eq_singularValues _).symm)
  rw [show (fun ν ↦ P.paramGap w ε ν s₀) = fun ν ↦ ((P.atParam ν).evalReal s₀).minSingularValue -
      ε * w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) from rfl,
    partialDeriv_sub hσ.differentiableAt (differentiableAt_const _),
    partialDeriv_minSingularValue_paramEvalReal_param P hν₀ s₀ hσ_pos hsimp hv hAv hAadju k]
  simp [partialDeriv_def]

private theorem partialDeriv_paramGap_s (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) (k : Fin 2) :
    partialDeriv k (fun s ↦ P.paramGap w ε ν₀ s) s₀ =
      partialDeriv k (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ - ε * ((2 * w.wm ^ 2
        * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ k / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  have hσ : AnalyticAt ℝ (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_evalReal_s (P.atParam ν₀) s₀)
      (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
  have hpw_an := w.analyticAt_scalingFun_norm hpw
  rw [show (fun s ↦ P.paramGap w ε ν₀ s) = fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue -
      ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) from rfl,
    partialDeriv_sub hσ.differentiableAt (hpw_an.differentiableAt.const_mul ε),
    partialDeriv_const_mul hpw_an.differentiableAt, partialDeriv_scalingFun_norm w hpw k]

/-- Partial derivative `∂_{s_0} g(s₀; ν₀) = Re ⟨u, P'(s₀ + i s₁; ν₀) v⟩ - ε ∂_{s_0} p_w`. -/
theorem partialDeriv_paramGap_s_zero (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0)
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ P.paramGap w ε ν₀ s) s₀ = Complex.re ⟪u, ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ - ε * ((2 * w.wm ^ 2 *
          (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  rw [partialDeriv_paramGap_s P w ε ν₀ s₀ hσ_pos hsimp hpw 0,
    partialDeriv_minSingularValue_paramEvalReal_s_zero P ν₀ s₀ hσ_pos hsimp hv hAv hAadju]

/-- Partial derivative `∂_{s_1} g(s₀; ν₀) = -Im ⟨u, P'(s₀ + i s₁; ν₀) v⟩ - ε ∂_{s_1} p_w`. -/
theorem partialDeriv_paramGap_s_one (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0)
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ P.paramGap w ε ν₀ s) s₀ = -Complex.im ⟪u, ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ - ε * ((2 * w.wm ^ 2 *
          (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 1 / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  rw [partialDeriv_paramGap_s P w ε ν₀ s₀ hσ_pos hsimp hpw 1,
    partialDeriv_minSingularValue_paramEvalReal_s_one P ν₀ s₀ hσ_pos hsimp hv hAv hAadju]

end ParamCorollaries
end QMPAndGapCorollaries
end Papers.arxiv_2409_04297
