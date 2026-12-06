module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Rădulescu, Alexandra Băicoianu, Adela
   Mihai, "Conformal Transformation of Kernels: A Geometric Perspective on Text Classification",
   arXiv:2406.00499 (v1), https://arxiv.org/abs/2406.00499v1, DOI:
   https://doi.org/10.22190/FUMI250126019R. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# SVM Decision Functions, Mercer Kernels, and the Gaussian Cosine Kernel

This module formalizes in Lean with standard axioms the Support Vector Machine (SVM) decision
functions, Mercer kernel characterization and closure properties, feature-map inner-product
kernels, conformal kernel transformations, and the cosine similarity, cosine distance, and
Gaussian Cosine (GC) kernel from Sections 2.1, 2.2, and 3.1 of Rădulescu, Băicoianu, and Mihai,
*Conformal Transformation of Kernels: A Geometric Perspective on Text Classification*
(`arXiv:2406.00499v1`).

## Main declarations

* `Papers.arxiv_2406_00499.IsBinaryLabel`: binary classification label predicate
  $y \in \{-1, 1\}$.
* `Papers.arxiv_2406_00499.linearDecisionFun`, `Papers.arxiv_2406_00499.svLinearDecisionFun`,
  `Papers.arxiv_2406_00499.svWeightVector`: primal linear SVM decision function
  $f(x) = \langle w, x \rangle + b$, its support-vector expansion
  $f(x) = \sum_{i \in SV} \alpha_i y_i \langle x_i, x \rangle + b$, and the reconstructed weight
  vector $w = \sum_{i \in SV} \alpha_i y_i x_i$.
* `Papers.arxiv_2406_00499.featureDecisionFun`, `Papers.arxiv_2406_00499.featureKernel`,
  `Papers.arxiv_2406_00499.kernelDecisionFun`, `Papers.arxiv_2406_00499.IsSoftMarginMultiplier`:
  feature-space decision function $f(x) = \langle w, \phi(x) \rangle + b$, feature inner-product
  kernel $K(x, x') = \langle \phi(x), \phi(x') \rangle$, kernelized decision function
  $f(x) = \sum_{i \in SV} \alpha_i y_i K(x_i, x) + b$, and soft-margin box constraints
  $0 < \alpha_i \le C$.
* `Papers.arxiv_2406_00499.kernelMatrix`, `Papers.arxiv_2406_00499.IsMercerKernelOn`,
  `Papers.arxiv_2406_00499.IsMercerKernel`,
  `Papers.arxiv_2406_00499.isMercerKernel_iff_matrix_posSemidef`,
  `Papers.arxiv_2406_00499.isMercerKernel_iff_exists_featureKernel`,
  `Papers.arxiv_2406_00499.IsMercerKernelOn.exists_featureKernel`:
  finite $m \times m$ Gram matrix $K(i, j) = k(x_i, x_j)$, Mercer kernel characterization via
  symmetry and positive semidefiniteness of all finite kernel matrices, and Hilbert feature-space
  realization $k(x, y) = \langle \phi(x), \phi(y) \rangle$ via Kolmogorov's construction.
* `Papers.arxiv_2406_00499.IsMercerKernelOn.add`,
  `Papers.arxiv_2406_00499.IsMercerKernelOn.const_mul`,
  `Papers.arxiv_2406_00499.IsMercerKernelOn.mul`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_mul_self`,
  `Papers.arxiv_2406_00499.IsMercerKernelOn.exp`: closure of Mercer kernels under sum,
  positive scalar multiplication, pointwise product, rank-one outer product $f(x) f(z)$, and
  pointwise exponential $\exp(k_1(x, z))$.
* `Papers.arxiv_2406_00499.posSemidef_kernelMatrix_featureKernel`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_featureKernel`,
  `Papers.arxiv_2406_00499.isMercerKernel_featureKernel`: positive semidefiniteness and Mercer
  property of any feature-map inner-product kernel.
* `Papers.arxiv_2406_00499.conformalKernel`,
  `Papers.arxiv_2406_00499.IsMercerKernelOn.conformalKernel`,
  `Papers.arxiv_2406_00499.linearKernel`, `RadialBasis.gaussianKernel`:
  conformal transformation $\tilde{k}(x, y) = D(x) D(y) k(x, y)$, preservation of the Mercer
  property, and the linear and Gaussian RBF kernels.
* `Papers.arxiv_2406_00499.cosineSimilarity`, `Papers.arxiv_2406_00499.cosineDistance`,
  `Papers.arxiv_2406_00499.unitNormMap`, `Papers.arxiv_2406_00499.gaussianCosineKernel`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_gaussianCosineKernel`,
  `Papers.arxiv_2406_00499.isMercerKernel_gaussianCosineKernel`:
  cosine similarity $k_{\mathrm{sim}}$, cosine distance $k_{\mathrm{dist}}$, radial projection onto
  the unit sphere, the Gaussian Cosine kernel
  $k_{GC}(x, y) = \exp(-\gamma(1 - \langle x, y \rangle / (\|x\| \|y\|)))$, and its Mercer property.

## Source correspondence

* Section 2.1 (`main.tex`, lines 94–125):
  - Binary class labels $y_i \in \{-1, 1\}$ ↔ `IsBinaryLabel`
  - Eq. (1) ↔ `linearDecisionFun`
  - Eq. (2) ↔ `svLinearDecisionFun`, `svWeightVector`,
    `svLinearDecisionFun_eq_linearDecisionFun`, `svLinearDecisionFun_eq_sum_of_support`
  - Eq. (3) ↔ `featureDecisionFun`
  - Eq. (4) ↔ `featureKernel`
  - Eq. (5) ↔ `kernelDecisionFun`,
    `kernelDecisionFun_featureKernel_eq_featureDecisionFun`
  - Soft-margin multiplier bound $\alpha_i \le C$ (line 124) ↔ `IsSoftMarginMultiplier`
* Section 2.1, Theorem 2.1 (Eq. (6), `main.tex`, lines 127–140):
  - Eq. (6) ↔ `kernelMatrix`
  - Theorem 2.1 ↔ `IsMercerKernelOn`, `IsMercerKernel`,
    `isMercerKernel_iff_matrix_posSemidef`, `isMercerKernel_iff_exists_featureKernel`,
    `IsMercerKernelOn.exists_featureKernel`
* Section 2.1, Proposition 2.2 (`main.tex`, lines 145–155):
  - Property (1) ↔ `IsMercerKernelOn.add`, `IsMercerKernel.add`
  - Property (2) ↔ `IsMercerKernelOn.const_mul`,
    `IsMercerKernelOn.const_mul_of_nonneg`, `IsMercerKernel.const_mul`,
    `IsMercerKernel.const_mul_of_nonneg`
  - Property (3) ↔ `IsMercerKernelOn.mul`, `IsMercerKernel.mul`,
    `IsMercerKernelOn.pow`, `IsMercerKernel.pow`
  - Property (4) ↔ `isMercerKernelOn_mul_self`, `isMercerKernel_mul_self`
  - Property (5) ↔ `IsMercerKernelOn.exp`, `IsMercerKernel.exp`
* Section 2.1, Proposition 2.3 (Eq. (7), `main.tex`, lines 160–170):
  - Proposition 2.3 ↔ `posSemidef_kernelMatrix_featureKernel`, `isMercerKernelOn_featureKernel`,
    `isMercerKernel_featureKernel`
* Section 2.2 (Proposition 2.4, Eqs. (10), (13), (14), `main.tex`, lines 185–215):
  - Eq. (10) ↔ `conformalKernel`
  - Proposition 2.4 (lines 189–194) ↔ `IsMercerKernelOn.conformalKernel`,
    `IsMercerKernel.conformalKernel`
  - Eq. (13) ↔ `linearKernel`, `isMercerKernelOn_linearKernel`,
    `isMercerKernel_linearKernel`
  - Eq. (14) ↔ `RadialBasis.gaussianKernel`,
    `isMercerKernelOn_gaussianKernel`, `isMercerKernel_gaussianKernel`
* Section 3.1 (Definitions 3.1–3.2, Proposition 3.3, Eqs. (24)–(26), (38),
  lines 271–328 and 475–477):
  - Definition 3.1, Eq. (24) ↔ `cosineSimilarity`
  - Definition 3.2, Eq. (25) ↔ `cosineDistance`
  - Eq. (26) ↔ `gaussianCosineKernel`
  - Eq. (38) ↔ `gaussianCosineKernel_self`
  - Proposition 3.3 (lines 292–328) ↔ `cosineSimilarity_eq_inner_unitNormMap`,
    `isMercerKernelOn_cosineSimilarity`, `isMercerKernel_cosineSimilarity`,
    `gaussianCosineKernel_eq_const_mul_exp`, `isMercerKernelOn_gaussianCosineKernel`,
    `isMercerKernel_gaussianCosineKernel`

## Implementation notes

* For cosine similarity $\langle x, y \rangle / (\|x\| \|y\|)$ and radial unit-norm projection
  $\phi(x) = \|x\|^{-1} x$, Lean's totalized division evaluates `0 / 0 = 0` and `0⁻¹ = 0`, so
  `unitNormMap 0 = 0` and the factorization
  `cosineSimilarity x y = ⟪unitNormMap x, unitNormMap y⟫_ℝ` holds for all vectors $x, y$, while
  unit self-similarity identities (`cosineSimilarity x x = 1`, `cosineDistance x x = 0`,
  `gaussianCosineKernel γ x x = 1`) require $x \ne 0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00499

open scoped InnerProductSpace Matrix

/-! ### Section 2.1: Binary Classification Labels and SVM Decision Functions -/

section BinaryLabels

/-- A real number `y` is a binary classification label if $y \in \{-1, 1\}$. -/
@[expose] def IsBinaryLabel (y : ℝ) : Prop := y = -1 ∨ y = 1
theorem isBinaryLabel_iff (y : ℝ) : IsBinaryLabel y ↔ y = -1 ∨ y = 1 := Iff.rfl
@[simp] theorem isBinaryLabel_neg_one : IsBinaryLabel (-1) := Or.inl rfl
@[simp] theorem isBinaryLabel_one : IsBinaryLabel 1 := Or.inr rfl

/-- Negating a binary label in $\{-1, 1\}$ yields a binary label. -/
theorem IsBinaryLabel.neg {y : ℝ} (hy : IsBinaryLabel y) : IsBinaryLabel (-y) := by
  rcases hy with rfl | rfl
  · rw [neg_neg]; exact isBinaryLabel_one
  · exact isBinaryLabel_neg_one

/-- Every binary label $y \in \{-1, 1\}$ has unit absolute value $|y| = 1$. -/
theorem abs_eq_one_of_isBinaryLabel {y : ℝ} (hy : IsBinaryLabel y) : |y| = 1 := by
  rcases hy with rfl | rfl <;> simp

/-- Every binary label $y \in \{-1, 1\}$ satisfies $y^2 = 1$. -/
theorem sq_eq_one_of_isBinaryLabel {y : ℝ} (hy : IsBinaryLabel y) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- A real number belongs to $\{-1, 1\}$ if and only if its square is $1$. -/
theorem isBinaryLabel_iff_sq_eq_one (y : ℝ) : IsBinaryLabel y ↔ y ^ 2 = 1 := by
  refine ⟨sq_eq_one_of_isBinaryLabel, fun h ↦ ?_⟩
  rcases sq_eq_one_iff.mp h with rfl | rfl
  · exact isBinaryLabel_one
  · exact isBinaryLabel_neg_one

/-- Every binary label $y \in \{-1, 1\}$ is nonzero. -/
theorem IsBinaryLabel.ne_zero {y : ℝ} (hy : IsBinaryLabel y) : y ≠ 0 := by
  rcases hy with rfl | rfl <;> norm_num

end BinaryLabels

section SVMDecisionFunctions

variable {ι α E H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal linear SVM decision function $f(x) = \langle w, x \rangle + b$. -/
@[expose] def linearDecisionFun (w : E) (b : ℝ) (x : E) : ℝ := ⟪w, x⟫_ℝ + b

@[simp, grind =]
theorem linearDecisionFun_apply (w : E) (b : ℝ) (x : E) :
    linearDecisionFun w b x = ⟪w, x⟫_ℝ + b := rfl
theorem linearDecisionFun_def (w : E) (b : ℝ) :
    linearDecisionFun w b = fun x ↦ ⟪w, x⟫_ℝ + b := rfl
/-- At the origin, the primal linear SVM decision function evaluates to the bias $b$. -/
theorem linearDecisionFun_zero (w : E) (b : ℝ) : linearDecisionFun w b 0 = b := by
  simp [linearDecisionFun]

/-- The support-vector expansion of the linear SVM decision function
$f(x) = \sum_{i \in SV} \alpha_i y_i \langle x_i, x \rangle + b$. -/
@[expose] def svLinearDecisionFun (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → E) (b : ℝ) (x : E)
    : ℝ :=
  (∑ i ∈ sv, α_coeff i * y i * ⟪x_sv i, x⟫_ℝ) + b

@[simp, grind =]
theorem svLinearDecisionFun_apply (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → E)
    (b : ℝ) (x : E) :
    svLinearDecisionFun sv α_coeff y x_sv b x =
      (∑ i ∈ sv, α_coeff i * y i * ⟪x_sv i, x⟫_ℝ) + b := rfl
theorem svLinearDecisionFun_def (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → E) (b : ℝ) :
    svLinearDecisionFun sv α_coeff y x_sv b =
      fun x ↦ (∑ i ∈ sv, α_coeff i * y i * ⟪x_sv i, x⟫_ℝ) + b := rfl

/-- The primal weight vector $w = \sum_{i \in SV} (\alpha_i y_i) x_i$ reconstructed from the
support vectors. -/
@[expose] def svWeightVector (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → E) : E :=
  ∑ i ∈ sv, (α_coeff i * y i) • x_sv i
theorem svWeightVector_def (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → E) :
    svWeightVector sv α_coeff y x_sv = ∑ i ∈ sv, (α_coeff i * y i) • x_sv i := rfl

/-- The support-vector linear decision function coincides with the primal linear decision function
evaluated at `svWeightVector`. -/
theorem svLinearDecisionFun_eq_linearDecisionFun (sv : Finset ι) (α_coeff y : ι → ℝ)
    (x_sv : ι → E) (b : ℝ) (x : E) :
    svLinearDecisionFun sv α_coeff y x_sv b x =
      linearDecisionFun (svWeightVector sv α_coeff y x_sv) b x := by
  simp [svLinearDecisionFun, linearDecisionFun, svWeightVector, sum_inner, real_inner_smul_left]

/-- Because Lagrange multipliers $\alpha_i$ vanish outside the support-vector set $SV$, the linear
SVM decision function summed over all training samples equals the sum restricted to $SV$. -/
theorem svLinearDecisionFun_eq_sum_of_support {sv allSamples : Finset ι} (hsub : sv ⊆ allSamples)
    {α_coeff : ι → ℝ} (hzero : ∀ i ∈ allSamples, i ∉ sv → α_coeff i = 0)
    (y : ι → ℝ) (x_sv : ι → E) (b : ℝ) (x : E) :
    svLinearDecisionFun allSamples α_coeff y x_sv b x =
      svLinearDecisionFun sv α_coeff y x_sv b x := by
  unfold svLinearDecisionFun; congr 1; symm
  refine Finset.sum_subset hsub fun i hiAll hiNotSV ↦ ?_
  rw [hzero i hiAll hiNotSV, zero_mul, zero_mul]

/-- The feature-space SVM decision function $f(x) = \langle w, \phi(x) \rangle + b$ associated with
a non-linear feature embedding $\phi : \alpha \to H$. -/
@[expose] def featureDecisionFun (φ : α → H) (w : H) (b : ℝ) (x : α) : ℝ := ⟪w, φ x⟫_ℝ + b

@[simp, grind =]
theorem featureDecisionFun_apply (φ : α → H) (w : H) (b : ℝ) (x : α) :
    featureDecisionFun φ w b x = ⟪w, φ x⟫_ℝ + b := rfl
theorem featureDecisionFun_def (φ : α → H) (w : H) (b : ℝ) :
    featureDecisionFun φ w b = fun x ↦ ⟪w, φ x⟫_ℝ + b := rfl

/-- The feature-space decision function is the composition of `linearDecisionFun` with $\phi$. -/
theorem featureDecisionFun_eq_linearDecisionFun_comp (φ : α → H) (w : H) (b : ℝ) (x : α) :
    featureDecisionFun φ w b x = linearDecisionFun w b (φ x) := rfl

/-- The inner-product kernel $K(x, x') = \langle \phi(x), \phi(x') \rangle$ induced by a feature
embedding $\phi : \alpha \to H$ into a real inner product space. -/
@[expose] def featureKernel (φ : α → H) (x x' : α) : ℝ := ⟪φ x, φ x'⟫_ℝ

@[simp, grind =]
theorem featureKernel_apply (φ : α → H) (x x' : α) : featureKernel φ x x' = ⟪φ x, φ x'⟫_ℝ := rfl
theorem featureKernel_def (φ : α → H) : featureKernel φ = fun x x' ↦ ⟪φ x, φ x'⟫_ℝ := rfl

/-- A feature-map inner-product kernel is symmetric. -/
theorem featureKernel_symm (φ : α → H) (x x' : α) :
    featureKernel φ x x' = featureKernel φ x' x := real_inner_comm (φ x') (φ x)

/-- On the diagonal, the feature kernel evaluates to the squared norm $\|\phi(x)\|^2$. -/
theorem featureKernel_self (φ : α → H) (x : α) : featureKernel φ x x = ‖φ x‖ ^ 2 :=
  real_inner_self_eq_norm_sq (φ x)

/-- A feature-map inner-product kernel is nonnegative on the diagonal. -/
theorem featureKernel_self_nonneg (φ : α → H) (x : α) : 0 ≤ featureKernel φ x x :=
  real_inner_self_nonneg

/-- The kernelized SVM decision function
$f(x) = \sum_{i \in SV} \alpha_i y_i K(x_i, x) + b$. -/
@[expose] def kernelDecisionFun (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → α)
    (K : α → α → ℝ) (b : ℝ) (x : α) : ℝ :=
  (∑ i ∈ sv, α_coeff i * y i * K (x_sv i) x) + b

@[simp, grind =]
theorem kernelDecisionFun_apply (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → α)
    (K : α → α → ℝ) (b : ℝ) (x : α) :
    kernelDecisionFun sv α_coeff y x_sv K b x =
      (∑ i ∈ sv, α_coeff i * y i * K (x_sv i) x) + b := rfl
theorem kernelDecisionFun_def (sv : Finset ι) (α_coeff y : ι → ℝ) (x_sv : ι → α)
    (K : α → α → ℝ) (b : ℝ) :
    kernelDecisionFun sv α_coeff y x_sv K b =
      fun x ↦ (∑ i ∈ sv, α_coeff i * y i * K (x_sv i) x) + b := rfl

/-- The kernelized SVM decision function with `K = featureKernel φ` coincides with the
feature-space linear decision function evaluated at the feature weight vector
$w = \sum_{i \in SV} (\alpha_i y_i) \phi(x_i)$. -/
theorem kernelDecisionFun_featureKernel_eq_featureDecisionFun (sv : Finset ι)
    (α_coeff y : ι → ℝ) (x_sv : ι → α) (φ : α → H) (b : ℝ) (x : α) :
    kernelDecisionFun sv α_coeff y x_sv (featureKernel φ) b x =
      featureDecisionFun φ (∑ i ∈ sv, (α_coeff i * y i) • φ (x_sv i)) b x := by
  simp [kernelDecisionFun, featureDecisionFun, featureKernel, sum_inner, real_inner_smul_left]

/-- Because Lagrange multipliers $\alpha_i$ vanish outside $SV$, the kernelized SVM decision
function summed over all training samples equals the sum restricted to $SV$. -/
theorem kernelDecisionFun_eq_sum_of_support {sv allSamples : Finset ι} (hsub : sv ⊆ allSamples)
    {α_coeff : ι → ℝ} (hzero : ∀ i ∈ allSamples, i ∉ sv → α_coeff i = 0)
    (y : ι → ℝ) (x_sv : ι → α) (K : α → α → ℝ) (b : ℝ) (x : α) :
    kernelDecisionFun allSamples α_coeff y x_sv K b x =
      kernelDecisionFun sv α_coeff y x_sv K b x := by
  unfold kernelDecisionFun; congr 1; symm
  refine Finset.sum_subset hsub fun i hiAll hiNotSV ↦ ?_
  rw [hzero i hiAll hiNotSV, zero_mul, zero_mul]

/-- Soft-margin SVM multiplier constraints with soft-margin parameter $C > 0$:
each support vector $i \in SV$ satisfies $0 < \alpha_i \le C$, and every non-support sample
$i \notin SV$ satisfies $\alpha_i = 0$. -/
@[expose] def IsSoftMarginMultiplier (sv : Finset ι) (C : ℝ) (α_coeff : ι → ℝ) : Prop :=
  0 < C ∧ (∀ i ∈ sv, 0 < α_coeff i ∧ α_coeff i ≤ C) ∧ ∀ i ∉ sv, α_coeff i = 0

theorem isSoftMarginMultiplier_iff (sv : Finset ι) (C : ℝ) (α_coeff : ι → ℝ) :
    IsSoftMarginMultiplier sv C α_coeff ↔
      0 < C ∧ (∀ i ∈ sv, 0 < α_coeff i ∧ α_coeff i ≤ C) ∧ ∀ i ∉ sv, α_coeff i = 0 := Iff.rfl
/-- Positivity $0 < C$ of the soft-margin box parameter. -/
theorem IsSoftMarginMultiplier.pos_C {sv : Finset ι} {C : ℝ} {α_coeff : ι → ℝ}
    (h : IsSoftMarginMultiplier sv C α_coeff) : 0 < C := h.1
/-- Strict positivity $0 < \alpha_i$ for every support vector $i \in SV$. -/
theorem IsSoftMarginMultiplier.pos_of_mem {sv : Finset ι} {C : ℝ} {α_coeff : ι → ℝ}
    (h : IsSoftMarginMultiplier sv C α_coeff) {i : ι} (hi : i ∈ sv) : 0 < α_coeff i :=
  (h.2.1 i hi).1
/-- Soft-margin upper bound $\alpha_i \le C$ for every support vector $i \in SV$. -/
theorem IsSoftMarginMultiplier.le_of_mem {sv : Finset ι} {C : ℝ} {α_coeff : ι → ℝ}
    (h : IsSoftMarginMultiplier sv C α_coeff) {i : ι} (hi : i ∈ sv) : α_coeff i ≤ C :=
  (h.2.1 i hi).2
/-- Non-support samples $i \notin SV$ have zero multiplier $\alpha_i = 0$. -/
theorem IsSoftMarginMultiplier.eq_zero_of_notMem {sv : Finset ι} {C : ℝ} {α_coeff : ι → ℝ}
    (h : IsSoftMarginMultiplier sv C α_coeff) {i : ι} (hi : i ∉ sv) : α_coeff i = 0 :=
  h.2.2 i hi

/-- Every soft-margin multiplier $\alpha_i$ satisfies $0 \le \alpha_i \le C$ for all $i$. -/
theorem IsSoftMarginMultiplier.bounds {sv : Finset ι} {C : ℝ} {α_coeff : ι → ℝ}
    (h : IsSoftMarginMultiplier sv C α_coeff) (i : ι) :
    0 ≤ α_coeff i ∧ α_coeff i ≤ C := by
  classical
  by_cases hi : i ∈ sv
  · exact ⟨(h.pos_of_mem hi).le, h.le_of_mem hi⟩
  · rw [h.eq_zero_of_notMem hi]; exact ⟨le_refl 0, h.pos_C.le⟩

/-- Under soft-margin multiplier constraints, summing the kernel decision function over any superset
of $SV$ agrees with summing over $SV$. -/
theorem IsSoftMarginMultiplier.kernelDecisionFun_eq_of_subset {sv allSamples : Finset ι}
    {C : ℝ} {α_coeff : ι → ℝ} (h : IsSoftMarginMultiplier sv C α_coeff)
    (hsub : sv ⊆ allSamples) (y : ι → ℝ) (x_sv : ι → α) (K : α → α → ℝ) (b : ℝ) (x : α) :
    kernelDecisionFun allSamples α_coeff y x_sv K b x =
      kernelDecisionFun sv α_coeff y x_sv K b x :=
  kernelDecisionFun_eq_sum_of_support hsub (fun _ _ hi ↦ h.eq_zero_of_notMem hi) y x_sv K b x

end SVMDecisionFunctions

/-! ### Section 2.1: Kernel Matrices and Mercer Kernel Characterization -/

section MercerKernels

variable {α : Type*}

/-- The $m \times m$ kernel matrix (Gram matrix) $K(i, j) = k(x_i, x_j)$ associated with a kernel
function $k : \alpha \to \alpha \to \mathbb{R}$ and a finite sequence
$x : \mathrm{Fin}\, m \to \alpha$. -/
@[expose] def kernelMatrix (k : α → α → ℝ) {m : ℕ} (x : Fin m → α) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

@[simp, grind =]
theorem kernelMatrix_apply (k : α → α → ℝ) {m : ℕ} (x : Fin m → α) (i j : Fin m) :
    kernelMatrix k x i j = k (x i) (x j) := rfl
theorem kernelMatrix_def (k : α → α → ℝ) {m : ℕ} (x : Fin m → α) :
    kernelMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

/-- The kernel matrix `kernelMatrix k x` is the principal submatrix of `k` indexed by `x`. -/
theorem kernelMatrix_eq_submatrix (k : α → α → ℝ) {m : ℕ} (x : Fin m → α) :
    kernelMatrix k x = Matrix.submatrix k x x := rfl

/-- If $k$ is symmetric on the points $x_i$, then `kernelMatrix k x` is a symmetric matrix. -/
theorem isSymm_kernelMatrix_of_symm {k : α → α → ℝ} {m : ℕ} {x : Fin m → α}
    (hk : ∀ i j, k (x i) (x j) = k (x j) (x i)) : (kernelMatrix k x).IsSymm := by
  ext i j; simp [hk j i]

/-- If $k$ is symmetric on the points $x_i$, then `kernelMatrix k x` is Hermitian. -/
theorem isHermitian_kernelMatrix_of_symm {k : α → α → ℝ} {m : ℕ} {x : Fin m → α}
    (hk : ∀ i j, k (x i) (x j) = k (x j) (x i)) : (kernelMatrix k x).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_kernelMatrix_of_symm hk

/-- A function $k : \alpha \to \alpha \to \mathbb{R}$ is a Mercer kernel on a subset
$S \subseteq \alpha$ if it is symmetric on $S$ and for every finite sequence
$x_1, \dots, x_m \in S$ its kernel matrix $K(i, j) = k(x_i, x_j)$ is positive semidefinite. -/
@[expose] def IsMercerKernelOn (S : Set α) (k : α → α → ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, k x y = k y x) ∧
    ∀ (m : ℕ) (x : Fin m → α), (∀ i, x i ∈ S) → (kernelMatrix k x).PosSemidef

theorem isMercerKernelOn_iff (S : Set α) (k : α → α → ℝ) :
    IsMercerKernelOn S k ↔
      (∀ x ∈ S, ∀ y ∈ S, k x y = k y x) ∧
        ∀ (m : ℕ) (x : Fin m → α), (∀ i, x i ∈ S) → (kernelMatrix k x).PosSemidef := Iff.rfl

/-- A function $k : \alpha \to \alpha \to \mathbb{R}$ is a global Mercer kernel on $\alpha$ if it
is symmetric everywhere and all of its finite kernel matrices are positive semidefinite. -/
@[expose] def IsMercerKernel (k : α → α → ℝ) : Prop :=
  (∀ x y, k x y = k y x) ∧ ∀ (m : ℕ) (x : Fin m → α), (kernelMatrix k x).PosSemidef

theorem isMercerKernel_iff (k : α → α → ℝ) :
    IsMercerKernel k ↔
      (∀ x y, k x y = k y x) ∧ ∀ (m : ℕ) (x : Fin m → α), (kernelMatrix k x).PosSemidef := Iff.rfl

/-- A kernel is a global Mercer kernel on $\alpha$ if and only if it is a Mercer kernel on
`Set.univ`. -/
@[simp]
theorem isMercerKernel_iff_isMercerKernelOn_univ (k : α → α → ℝ) :
    IsMercerKernel k ↔ IsMercerKernelOn Set.univ k := by
  simp [IsMercerKernel, IsMercerKernelOn]

/-- A global Mercer kernel is a Mercer kernel on any subset $S \subseteq \alpha$. -/
theorem IsMercerKernel.isMercerKernelOn {k : α → α → ℝ} (hk : IsMercerKernel k) (S : Set α) :
    IsMercerKernelOn S k :=
  ⟨fun x _ y _ ↦ hk.1 x y, fun m x _ ↦ hk.2 m x⟩

/-- The Mercer kernel property is monotone under subset restriction. -/
theorem IsMercerKernelOn.mono {S T : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn T k) (hST : S ⊆ T) : IsMercerKernelOn S k :=
  ⟨fun x hx y hy ↦ hk.1 x (hST hx) y (hST hy), fun m x hx ↦ hk.2 m x (fun i ↦ hST (hx i))⟩

/-- Symmetry of a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.symm {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : k x y = k y x :=
  hk.1 x hx y hy

/-- Symmetry of a global Mercer kernel. -/
theorem IsMercerKernel.symm {k : α → α → ℝ} (hk : IsMercerKernel k) (x y : α) : k x y = k y x :=
  hk.1 x y

/-- Positive semidefiniteness of the kernel matrix of a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.posSemidef_kernelMatrix {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) {m : ℕ} (x : Fin m → α) (hx : ∀ i, x i ∈ S) :
    (kernelMatrix k x).PosSemidef := hk.2 m x hx

/-- Positive semidefiniteness of the kernel matrix of a global Mercer kernel. -/
theorem IsMercerKernel.posSemidef_kernelMatrix {k : α → α → ℝ}
    (hk : IsMercerKernel k) {m : ℕ} (x : Fin m → α) : (kernelMatrix k x).PosSemidef := hk.2 m x

/-- Every Mercer kernel on $S$ is nonnegative on the diagonal: $0 \le k(x, x)$ for $x \in S$. -/
theorem IsMercerKernelOn.self_nonneg {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) {x : α} (hx : x ∈ S) : 0 ≤ k x x := by
  have hpsd := hk.posSemidef_kernelMatrix (fun _ : Fin 1 ↦ x) (fun _ ↦ hx)
  simpa using hpsd.diag_nonneg (i := 0)

/-- Every global Mercer kernel is nonnegative on the diagonal: $0 \le k(x, x)$. -/
theorem IsMercerKernel.self_nonneg {k : α → α → ℝ} (hk : IsMercerKernel k) (x : α) : 0 ≤ k x x :=
  (hk.isMercerKernelOn Set.univ).self_nonneg (Set.mem_univ x)

/-- Cauchy–Schwarz inequality for a Mercer kernel on $S$:
$k(x, y)^2 \le k(x, x) k(y, y)$ for all $x, y \in S$. -/
theorem IsMercerKernelOn.sq_le_mul_self {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    k x y ^ 2 ≤ k x x * k y y := by
  have hpsd := hk.posSemidef_kernelMatrix ![x, y] (by intro i; fin_cases i <;> assumption)
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * k x x + 2 * a * b * k x y + b ^ 2 * k y y := by
    intro a b
    have h := hpsd.dotProduct_mulVec_nonneg ![a, b]
    have hsymm := hk.symm hx hy
    simp only [Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      dotProduct, Matrix.mulVec, kernelMatrix_apply] at h
    rw [← hsymm] at h; linarith
  have hyy : 0 ≤ k y y := hk.self_nonneg hy
  rcases eq_or_lt_of_le hyy with hy0 | hypos
  · have h1 := hquad (2 * k x y) (-(k x x + 1))
    rw [← hy0] at h1
    have h2 : (2 * k x y) ^ 2 * k x x + 2 * (2 * k x y) * -(k x x + 1) * k x y +
        (-(k x x + 1)) ^ 2 * 0 = -(4 * k x y ^ 2) := by ring
    rw [h2] at h1; rw [← hy0, mul_zero]; linarith
  · have h2 := hquad (k y y) (-k x y)
    have h3 : 0 ≤ k y y * (k x x * k y y - k x y ^ 2) := by linarith
    have h4 : 0 ≤ k x x * k y y - k x y ^ 2 := nonneg_of_mul_nonneg_right h3 hypos
    linarith

/-- Cauchy–Schwarz inequality for a global Mercer kernel:
$k(x, y)^2 \le k(x, x) k(y, y)$ for all $x, y \in \alpha$. -/
theorem IsMercerKernel.sq_le_mul_self {k : α → α → ℝ} (hk : IsMercerKernel k) (x y : α) :
    k x y ^ 2 ≤ k x x * k y y :=
  (hk.isMercerKernelOn Set.univ).sq_le_mul_self (Set.mem_univ x) (Set.mem_univ y)

/-- A kernel $k : \alpha \to \alpha \to \mathbb{R}$ satisfies `IsMercerKernel k` if and only if it
is positive semidefinite as an infinite matrix `Matrix.PosSemidef k`. -/
theorem isMercerKernel_iff_matrix_posSemidef (k : α → α → ℝ) :
    IsMercerKernel k ↔ Matrix.PosSemidef k := by
  constructor
  · rintro ⟨hsymm, hpsd⟩
    refine ⟨Matrix.IsHermitian.ext fun x y ↦ by simp [hsymm y x], fun v ↦ ?_⟩
    classical
    let m := v.support.card
    let e : Fin m ≃ v.support := v.support.equivFin.symm
    let x : Fin m → α := fun i ↦ (e i : α)
    let w : Fin m → ℝ := fun i ↦ v (x i)
    have hw := (hpsd m x).dotProduct_mulVec_nonneg w
    simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply, star_trivial, Finset.mul_sum] at hw
    have hsum :
        (∑ i : Fin m, ∑ j : Fin m, w i * (k (x i) (x j) * w j)) =
          v.sum fun a va ↦ v.sum fun b vb ↦ star va * k a b * vb := by
      simp_rw [Finsupp.sum]
      rw [← Finset.sum_coe_sort v.support, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort v.support, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, x, mul_assoc]
    linarith
  · intro hk
    refine ⟨fun x y ↦ by simpa using hk.1.apply y x, fun m x ↦ ?_⟩
    rw [kernelMatrix_eq_submatrix]; exact hk.submatrix x

end MercerKernels

/-! ### Section 2.1: Closure Properties of Mercer Kernels -/

section MercerKernelProperties

variable {α : Type*}

/-- Sum of Mercer kernels on a subset: if $k_1$ and $k_2$ are Mercer kernels on $S$, then
$k(x, z) = k_1(x, z) + k_2(x, z)$ is a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.add {S : Set α} {k₁ k₂ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) (hk₂ : IsMercerKernelOn S k₂) :
    IsMercerKernelOn S (fun x z ↦ k₁ x z + k₂ x z) := by
  refine ⟨fun x hx z hz ↦ by dsimp only; rw [hk₁.symm hx hz, hk₂.symm hx hz], fun m x hx ↦ ?_⟩
  have hEq : kernelMatrix (fun u v ↦ k₁ u v + k₂ u v) x =
      kernelMatrix k₁ x + kernelMatrix k₂ x := by ext i j; rfl
  rw [hEq]; exact (hk₁.posSemidef_kernelMatrix x hx).add (hk₂.posSemidef_kernelMatrix x hx)

/-- Sum of global Mercer kernels: if $k_1$ and $k_2$ are Mercer kernels, then
$k(x, z) = k_1(x, z) + k_2(x, z)$ is a Mercer kernel. -/
theorem IsMercerKernel.add {k₁ k₂ : α → α → ℝ}
    (hk₁ : IsMercerKernel k₁) (hk₂ : IsMercerKernel k₂) :
    IsMercerKernel (fun x z ↦ k₁ x z + k₂ x z) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ] at hk₁ hk₂ ⊢; exact hk₁.add hk₂

/-- Nonnegative scalar multiple of a Mercer kernel on a subset:
if $k_1$ is a Mercer kernel on $S$ and $0 \le a$, then $k(x, z) = a k_1(x, z)$ is a Mercer kernel on
$S$. -/
theorem IsMercerKernelOn.const_mul_of_nonneg {S : Set α} {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) {a : ℝ} (ha : 0 ≤ a) :
    IsMercerKernelOn S (fun x z ↦ a * k₁ x z) := by
  refine ⟨fun x hx z hz ↦ by dsimp only; rw [hk₁.symm hx hz], fun m x hx ↦ ?_⟩
  have hEq : kernelMatrix (fun u v ↦ a * k₁ u v) x = a • kernelMatrix k₁ x := by ext i j; rfl
  rw [hEq]; exact (hk₁.posSemidef_kernelMatrix x hx).smul ha

/-- Positive scalar multiple of a Mercer kernel on a subset:
if $k_1$ is a Mercer kernel on $S$ and $0 < a$, then $k(x, z) = a k_1(x, z)$ is a Mercer kernel on
$S$. -/
theorem IsMercerKernelOn.const_mul {S : Set α} {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) {a : ℝ} (ha : 0 < a) :
    IsMercerKernelOn S (fun x z ↦ a * k₁ x z) := hk₁.const_mul_of_nonneg ha.le

/-- Nonnegative scalar multiple of a global Mercer kernel:
if $k_1$ is a Mercer kernel and $0 \le a$, then $k(x, z) = a k_1(x, z)$ is a Mercer kernel. -/
theorem IsMercerKernel.const_mul_of_nonneg {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernel k₁) {a : ℝ} (ha : 0 ≤ a) :
    IsMercerKernel (fun x z ↦ a * k₁ x z) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ] at hk₁ ⊢; exact hk₁.const_mul_of_nonneg ha

/-- Positive scalar multiple of a global Mercer kernel:
if $k_1$ is a Mercer kernel and $0 < a$, then $k(x, z) = a k_1(x, z)$ is a Mercer kernel. -/
theorem IsMercerKernel.const_mul {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernel k₁) {a : ℝ} (ha : 0 < a) :
    IsMercerKernel (fun x z ↦ a * k₁ x z) := hk₁.const_mul_of_nonneg ha.le

/-- Pointwise product of Mercer kernels on a subset: if $k_1$ and $k_2$ are Mercer kernels on $S$,
then $k(x, z) = k_1(x, z) k_2(x, z)$ is a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.mul {S : Set α} {k₁ k₂ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) (hk₂ : IsMercerKernelOn S k₂) :
    IsMercerKernelOn S (fun x z ↦ k₁ x z * k₂ x z) := by
  refine ⟨fun x hx z hz ↦ by dsimp only; rw [hk₁.symm hx hz, hk₂.symm hx hz], fun m x hx ↦ ?_⟩
  have hEq : kernelMatrix (fun u v ↦ k₁ u v * k₂ u v) x =
      kernelMatrix k₁ x ⊙ kernelMatrix k₂ x := by ext i j; rfl
  rw [hEq]; exact (hk₁.posSemidef_kernelMatrix x hx).hadamard (hk₂.posSemidef_kernelMatrix x hx)

/-- Pointwise product of global Mercer kernels: if $k_1$ and $k_2$ are Mercer kernels, then
$k(x, z) = k_1(x, z) k_2(x, z)$ is a Mercer kernel. -/
theorem IsMercerKernel.mul {k₁ k₂ : α → α → ℝ}
    (hk₁ : IsMercerKernel k₁) (hk₂ : IsMercerKernel k₂) :
    IsMercerKernel (fun x z ↦ k₁ x z * k₂ x z) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ] at hk₁ hk₂ ⊢; exact hk₁.mul hk₂

/-- Rank-one outer-product Mercer kernel on a subset: for any function $f : \alpha \to \mathbb{R}$,
the kernel $k(x, z) = f(x) f(z)$ is a Mercer kernel on $S$. -/
theorem isMercerKernelOn_mul_self (S : Set α) (f : α → ℝ) :
    IsMercerKernelOn S (fun x z ↦ f x * f z) := by
  refine ⟨fun x _ z _ ↦ mul_comm (f x) (f z), fun m x _ ↦ ?_⟩
  have hEq : kernelMatrix (fun u v ↦ f u * f v) x =
      Matrix.vecMulVec (f ∘ x) (star (f ∘ x)) := by ext i j; simp [Matrix.vecMulVec_apply]
  rw [hEq]; exact Matrix.posSemidef_vecMulVec_self_star (f ∘ x)

/-- Rank-one outer-product global Mercer kernel: for any function $f : \alpha \to \mathbb{R}$, the
kernel $k(x, z) = f(x) f(z)$ is a Mercer kernel. -/
theorem isMercerKernel_mul_self (f : α → ℝ) : IsMercerKernel (fun x z ↦ f x * f z) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ]; exact isMercerKernelOn_mul_self Set.univ f

/-- A nonnegative constant function $k(x, z) = c$ ($c \ge 0$) is a Mercer kernel on any subset
$S \subseteq \alpha$. -/
theorem isMercerKernelOn_const (S : Set α) {c : ℝ} (hc : 0 ≤ c) :
    IsMercerKernelOn S (fun _ _ ↦ c) := by
  have h1 : IsMercerKernelOn S (fun _ _ : α ↦ (1 : ℝ) * 1) :=
    isMercerKernelOn_mul_self S (fun _ ↦ 1)
  simpa using h1.const_mul_of_nonneg hc

/-- A nonnegative constant function $k(x, z) = c$ ($c \ge 0$) is a global Mercer kernel. -/
theorem isMercerKernel_const {c : ℝ} (hc : 0 ≤ c) : IsMercerKernel (fun (_ _ : α) ↦ c) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ]; exact isMercerKernelOn_const Set.univ hc

/-- Every natural power $k(x, z) = k_1(x, z)^p$ ($p \in \mathbb{N}$) of a Mercer kernel on $S$ is a
Mercer kernel on $S$. -/
theorem IsMercerKernelOn.pow {S : Set α} {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) (p : ℕ) :
    IsMercerKernelOn S (fun x z ↦ k₁ x z ^ p) := by
  induction p with
  | zero => simpa [pow_zero] using isMercerKernelOn_const S zero_le_one
  | succ p ih => simpa [pow_succ] using ih.mul hk₁

/-- Every natural power $k(x, z) = k_1(x, z)^p$ ($p \in \mathbb{N}$) of a global Mercer kernel is a
Mercer kernel. -/
theorem IsMercerKernel.pow {k₁ : α → α → ℝ} (hk₁ : IsMercerKernel k₁) (p : ℕ) :
    IsMercerKernel (fun x z ↦ k₁ x z ^ p) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ] at hk₁ ⊢; exact hk₁.pow p

/-- Any finite sum of Mercer kernels on $S$ is a Mercer kernel on $S$. -/
theorem isMercerKernelOn_sum {ι : Type*} (S : Set α) (s : Finset ι) (k : ι → α → α → ℝ)
    (hk : ∀ i ∈ s, IsMercerKernelOn S (k i)) :
    IsMercerKernelOn S (fun x z ↦ ∑ i ∈ s, k i x z) := by
  refine ⟨fun x hx z hz ↦ Finset.sum_congr rfl fun i hi ↦ (hk i hi).symm hx hz, fun m x hx ↦ ?_⟩
  have hEq : kernelMatrix (fun u v ↦ ∑ i ∈ s, k i u v) x =
      ∑ i ∈ s, kernelMatrix (k i) x := by ext a b; simp [Matrix.sum_apply]
  rw [hEq]; exact Matrix.posSemidef_sum s fun i hi ↦ (hk i hi).posSemidef_kernelMatrix x hx

/-- Any finite sum of global Mercer kernels is a global Mercer kernel. -/
theorem isMercerKernel_sum {ι : Type*} (s : Finset ι) (k : ι → α → α → ℝ)
    (hk : ∀ i ∈ s, IsMercerKernel (k i)) :
    IsMercerKernel (fun x z ↦ ∑ i ∈ s, k i x z) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ]
  exact isMercerKernelOn_sum Set.univ s k fun i hi ↦ (hk i hi).isMercerKernelOn Set.univ

/-- Pointwise exponential of a global Mercer kernel: if $k_1$ is a Mercer kernel, then
$k(x, z) = \exp(k_1(x, z))$ is a Mercer kernel. -/
theorem IsMercerKernel.exp {k₁ : α → α → ℝ} (hk₁ : IsMercerKernel k₁) :
    IsMercerKernel (fun x z ↦ Real.exp (k₁ x z)) :=
  (isMercerKernel_iff_matrix_posSemidef _).mpr
    (((isMercerKernel_iff_matrix_posSemidef k₁).mp hk₁).real_exp)

/-- Pointwise exponential of a Mercer kernel on a subset: if $k_1$ is a Mercer kernel on $S$, then
$k(x, z) = \exp(k_1(x, z))$ is a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.exp {S : Set α} {k₁ : α → α → ℝ}
    (hk₁ : IsMercerKernelOn S k₁) :
    IsMercerKernelOn S (fun x z ↦ Real.exp (k₁ x z)) := by
  have hkSub : IsMercerKernel (fun x z : S ↦ k₁ x z) :=
    ⟨fun x z ↦ hk₁.symm x.2 z.2,
      fun m x ↦ hk₁.posSemidef_kernelMatrix (fun i ↦ (x i : α)) (fun i ↦ (x i).2)⟩
  have hexp := hkSub.exp
  exact ⟨fun x hx z hz ↦ hexp.symm ⟨x, hx⟩ ⟨z, hz⟩,
    fun m x hx ↦ hexp.posSemidef_kernelMatrix (fun i ↦ ⟨x i, hx i⟩)⟩

end MercerKernelProperties

/-! ### Section 2.1: Positive Semidefiniteness of Feature-Map Inner-Product Kernels -/

section FeatureKernelMercer

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic form of the kernel matrix of `featureKernel φ` equals the squared norm of the
linear combination $\sum_i z_i \phi(x_i)$ in the feature space $H$. -/
theorem dotProduct_mulVec_kernelMatrix_featureKernel (φ : α → H) {m : ℕ}
    (x : Fin m → α) (z : Fin m → ℝ) :
    star z ⬝ᵥ (kernelMatrix (featureKernel φ) x *ᵥ z) =
      ‖∑ i : Fin m, z i • φ (x i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply, featureKernel_apply, star_trivial,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (φ (x j)) (φ (x i))]; ring

/-- Positive semidefiniteness of a feature-map kernel matrix: for any feature map
$\phi : \alpha \to H$ into a real inner product space and any finite sequence
$x : \mathrm{Fin}\, m \to \alpha$, the kernel matrix
$K(i, j) = \langle \phi(x_i), \phi(x_j) \rangle$ is positive semidefinite. -/
theorem posSemidef_kernelMatrix_featureKernel (φ : α → H) {m : ℕ} (x : Fin m → α) :
    (kernelMatrix (featureKernel φ) x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · exact isHermitian_kernelMatrix_of_symm fun i j ↦ featureKernel_symm φ (x i) (x j)
  · rw [dotProduct_mulVec_kernelMatrix_featureKernel]; exact sq_nonneg _

/-- Any feature-map inner-product kernel $K(x, x') = \langle \phi(x), \phi(x') \rangle$ is a Mercer
kernel on every subset $S \subseteq \alpha$. -/
theorem isMercerKernelOn_featureKernel (φ : α → H) (S : Set α) :
    IsMercerKernelOn S (featureKernel φ) :=
  ⟨fun x _ y _ ↦ featureKernel_symm φ x y, fun _ x _ ↦ posSemidef_kernelMatrix_featureKernel φ x⟩

/-- Any feature-map inner-product kernel $K(x, x') = \langle \phi(x), \phi(x') \rangle$ is a global
Mercer kernel on $\alpha$. -/
theorem isMercerKernel_featureKernel (φ : α → H) : IsMercerKernel (featureKernel φ) :=
  ⟨fun x y ↦ featureKernel_symm φ x y, fun _ x ↦ posSemidef_kernelMatrix_featureKernel φ x⟩

universe u

/-- Every global Mercer kernel $k : \alpha \to \alpha \to \mathbb{R}$ admits a Hilbert feature
space $H$ and a feature map $\phi : \alpha \to H$ such that
$k(x, y) = \langle \phi(x), \phi(y) \rangle$ for all $x, y \in \alpha$. -/
theorem IsMercerKernel.exists_featureKernel {α : Type u} {k : α → α → ℝ}
    (hk : IsMercerKernel k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : α → H), k = featureKernel φ := by
  have hpsd : Matrix.PosSemidef k := (isMercerKernel_iff_matrix_posSemidef k).mp hk
  refine ⟨hpsd.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hpsd.kolmogorovFeature, ?_⟩
  ext x y
  exact (hpsd.inner_kolmogorovFeature x y).symm

/-- Mercer's inner-product characterization: a kernel $k : \alpha \to \alpha \to \mathbb{R}$ is a
Mercer kernel if and only if there exist a real Hilbert space $H$ and a feature map
$\phi : \alpha \to H$ such that $k(x, y) = \langle \phi(x), \phi(y) \rangle$. -/
theorem isMercerKernel_iff_exists_featureKernel {α : Type u} (k : α → α → ℝ) :
    IsMercerKernel k ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : α → H), k = featureKernel φ :=
  ⟨IsMercerKernel.exists_featureKernel,
    fun ⟨_, _, _, _, φ, hφ⟩ ↦ hφ ▸ isMercerKernel_featureKernel φ⟩

/-- Every Mercer kernel $k$ on a subset $S \subseteq \alpha$ admits a Hilbert feature space $H$ and
a feature map $\phi : S \to H$ such that $k(x, y) = \langle \phi(x), \phi(y) \rangle$ for all
$x, y \in S$. -/
theorem IsMercerKernelOn.exists_featureKernel {α : Type u} {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : S → H), ∀ x y : S, k x y = ⟪φ x, φ y⟫_ℝ := by
  have hkSub : IsMercerKernel (fun x y : S ↦ k x y) :=
    ⟨fun x y ↦ hk.symm x.2 y.2, fun m x ↦ hk.posSemidef_kernelMatrix (fun i ↦ (x i : α))
      (fun i ↦ (x i).2)⟩
  obtain ⟨H, inst1, inst2, inst3, φ, hφ⟩ := hkSub.exists_featureKernel
  refine ⟨H, inst1, inst2, inst3, φ, fun x y ↦ ?_⟩
  exact congrFun (congrFun hφ x) y

end FeatureKernelMercer

/-! ### Section 2.2: Conformal Kernel Transformation, Linear Kernel, and Gaussian Kernel -/

section ConformalTransformation

variable {α : Type*}

/-- A conformal transformation of a kernel $k : \alpha \to \alpha \to \mathbb{R}$ by a factor
$D : \alpha \to \mathbb{R}$ is given by $\tilde{k}(x, y) = D(x) D(y) k(x, y)$. -/
@[expose] def conformalKernel (D : α → ℝ) (k : α → α → ℝ) (x y : α) : ℝ := D x * D y * k x y

@[simp, grind =]
theorem conformalKernel_apply (D : α → ℝ) (k : α → α → ℝ) (x y : α) :
    conformalKernel D k x y = D x * D y * k x y := rfl
theorem conformalKernel_def (D : α → ℝ) (k : α → α → ℝ) :
    conformalKernel D k = fun x y ↦ D x * D y * k x y := rfl

/-- On the diagonal, the conformally transformed kernel evaluates to $D(x)^2 k(x, x)$. -/
theorem conformalKernel_self (D : α → ℝ) (k : α → α → ℝ) (x : α) :
    conformalKernel D k x x = D x ^ 2 * k x x := by simp [conformalKernel, sq]

/-- Conformal transformation preserves the Mercer property on a subset: if $k$ is a Mercer kernel
on $S$, then for any scalar function $D : \alpha \to \mathbb{R}$, the conformally transformed
kernel $\tilde{k}(x, y) = D(x) D(y) k(x, y)$ is a Mercer kernel on $S$. -/
theorem IsMercerKernelOn.conformalKernel {S : Set α} {k : α → α → ℝ}
    (hk : IsMercerKernelOn S k) (D : α → ℝ) :
    IsMercerKernelOn S (conformalKernel D k) := (isMercerKernelOn_mul_self S D).mul hk

/-- Conformal transformation preserves the global Mercer property: if $k$ is a Mercer kernel, then
for any scalar function $D : \alpha \to \mathbb{R}$, the conformally transformed kernel
$\tilde{k}(x, y) = D(x) D(y) k(x, y)$ is a Mercer kernel. -/
theorem IsMercerKernel.conformalKernel {k : α → α → ℝ}
    (hk : IsMercerKernel k) (D : α → ℝ) :
    IsMercerKernel (conformalKernel D k) := (isMercerKernel_mul_self D).mul hk

end ConformalTransformation

section StandardKernels

/-- The Gaussian kernel `RadialBasis.gaussianKernel γ` is strictly positive everywhere. -/
theorem gaussianKernel_pos {E : Type*} [SeminormedAddCommGroup E] (γ : ℝ) (x y : E) :
    0 < RadialBasis.gaussianKernel γ x y :=
  Real.exp_pos _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Linear kernel $k_L(x, y) = \langle x, y \rangle$ on a real inner product space. -/
@[expose] def linearKernel (x y : E) : ℝ := ⟪x, y⟫_ℝ

@[simp, grind =]
theorem linearKernel_apply (x y : E) : linearKernel x y = ⟪x, y⟫_ℝ := rfl
theorem linearKernel_def : (linearKernel : E → E → ℝ) = fun x y ↦ ⟪x, y⟫_ℝ := rfl

/-- The linear kernel is the feature kernel associated with the identity feature map. -/
theorem linearKernel_eq_featureKernel_id : (linearKernel : E → E → ℝ) = featureKernel id := rfl

/-- The linear kernel $k_L(x, y) = \langle x, y \rangle$ is a Mercer kernel on every subset
$S \subseteq E$. -/
theorem isMercerKernelOn_linearKernel (S : Set E) :
    IsMercerKernelOn S (linearKernel : E → E → ℝ) := isMercerKernelOn_featureKernel id S

/-- The linear kernel $k_L(x, y) = \langle x, y \rangle$ is a global Mercer kernel on $E$. -/
theorem isMercerKernel_linearKernel : IsMercerKernel (linearKernel : E → E → ℝ) :=
  isMercerKernel_featureKernel id

/-- Algebraic factorization of the Gaussian kernel as a conformal transformation of
$\exp(2 \gamma \langle x, y \rangle)$ by the radial factor $D(x) = \exp(-\gamma \|x\|^2)$. -/
theorem gaussianKernel_eq_conformalKernel (γ : ℝ) (x y : E) :
    RadialBasis.gaussianKernel γ x y =
      conformalKernel (fun u : E ↦ Real.exp (-γ * ‖u‖ ^ 2))
        (fun u v : E ↦ Real.exp (2 * γ * ⟪u, v⟫_ℝ)) x y := by
  simp only [RadialBasis.gaussianKernel_def, conformalKernel_apply, ← Real.exp_add]
  congr 1; rw [norm_sub_sq_real]; ring

/-- The Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ is a global Mercer kernel for
every $\gamma \ge 0$. -/
theorem isMercerKernel_gaussianKernel_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMercerKernel (RadialBasis.gaussianKernel γ : E → E → ℝ) := by
  have hEq : (RadialBasis.gaussianKernel γ : E → E → ℝ) =
      conformalKernel (fun u : E ↦ Real.exp (-γ * ‖u‖ ^ 2))
        (fun u v : E ↦ Real.exp (2 * γ * ⟪u, v⟫_ℝ)) := by
    ext x y; exact gaussianKernel_eq_conformalKernel γ x y
  rw [hEq]
  have h2γ : 0 ≤ 2 * γ := by positivity
  exact ((isMercerKernel_linearKernel.const_mul_of_nonneg h2γ).exp).conformalKernel _

/-- The Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ is a Mercer kernel on any subset
$S \subseteq E$ for $\gamma \ge 0$. -/
theorem isMercerKernelOn_gaussianKernel_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (S : Set E) :
    IsMercerKernelOn S (RadialBasis.gaussianKernel γ : E → E → ℝ) :=
  (isMercerKernel_gaussianKernel_of_nonneg hγ).isMercerKernelOn S

/-- The Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ is a Mercer kernel on any subset
$S \subseteq E$ for $\gamma > 0$. -/
theorem isMercerKernelOn_gaussianKernel {γ : ℝ} (hγ : 0 < γ) (S : Set E) :
    IsMercerKernelOn S (RadialBasis.gaussianKernel γ : E → E → ℝ) :=
  isMercerKernelOn_gaussianKernel_of_nonneg hγ.le S

/-- The Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ is a global Mercer kernel for
$\gamma > 0$. -/
theorem isMercerKernel_gaussianKernel {γ : ℝ} (hγ : 0 < γ) :
    IsMercerKernel (RadialBasis.gaussianKernel γ : E → E → ℝ) :=
  isMercerKernel_gaussianKernel_of_nonneg hγ.le

end StandardKernels

/-! ### Section 3.1: Cosine Similarity, Cosine Distance, and the Gaussian Cosine Kernel -/

section GaussianCosineKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial unit-norm projection $\phi(x) = \|x\|^{-1} x$. -/
@[expose] noncomputable def unitNormMap (x : E) : E := ‖x‖⁻¹ • x

@[simp, grind =]
theorem unitNormMap_apply (x : E) : unitNormMap x = ‖x‖⁻¹ • x := rfl
theorem unitNormMap_def : (unitNormMap : E → E) = fun x ↦ ‖x‖⁻¹ • x := rfl
/-- The radial unit-norm projection maps $0$ to $0$. -/
theorem unitNormMap_zero : unitNormMap (0 : E) = 0 := by simp [unitNormMap]

/-- For any nonzero vector $x \ne 0$, `unitNormMap x` has unit norm $\| \phi(x) \| = 1$. -/
theorem norm_unitNormMap {x : E} (hx : x ≠ 0) : ‖unitNormMap x‖ = 1 := by
  rw [unitNormMap_apply, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- The cosine similarity $k_{\mathrm{sim}}(x, y) = \frac{\langle x, y \rangle}{\|x\| \|y\|}$
between two vectors in a real inner product space. -/
@[expose] noncomputable def cosineSimilarity (x y : E) : ℝ := ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

@[simp, grind =]
theorem cosineSimilarity_apply (x y : E) : cosineSimilarity x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := rfl
theorem cosineSimilarity_def :
    (cosineSimilarity : E → E → ℝ) = fun x y ↦ ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := rfl

/-- The cosine distance $k_{\mathrm{dist}}(x, y) = 1 - \frac{\langle x, y \rangle}{\|x\| \|y\|}$
between two vectors in a real inner product space. -/
@[expose] noncomputable def cosineDistance (x y : E) : ℝ := 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

@[simp, grind =]
theorem cosineDistance_apply (x y : E) : cosineDistance x y = 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := rfl
theorem cosineDistance_def :
    (cosineDistance : E → E → ℝ) = fun x y ↦ 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := rfl

/-- The cosine distance is $1 - k_{\mathrm{sim}}(x, y)$. -/
theorem cosineDistance_eq_one_sub_cosineSimilarity (x y : E) :
    cosineDistance x y = 1 - cosineSimilarity x y := rfl

/-- The cosine similarity factors as the inner product of the unit-norm projections
$\langle \phi(x), \phi(y) \rangle$ with $\phi(x) = \|x\|^{-1} x$. -/
theorem cosineSimilarity_eq_inner_unitNormMap (x y : E) :
    cosineSimilarity x y = ⟪unitNormMap x, unitNormMap y⟫_ℝ := by
  rw [cosineSimilarity_apply, unitNormMap_apply, unitNormMap_apply, real_inner_smul_left,
    real_inner_smul_right, div_eq_inv_mul, mul_inv]
  ring

/-- The cosine similarity function equals `featureKernel unitNormMap`. -/
theorem cosineSimilarity_eq_featureKernel_unitNormMap :
    (cosineSimilarity : E → E → ℝ) = featureKernel unitNormMap := by
  ext x y; exact cosineSimilarity_eq_inner_unitNormMap x y

/-- Cosine similarity is symmetric: $k_{\mathrm{sim}}(x, y) = k_{\mathrm{sim}}(y, x)$. -/
theorem cosineSimilarity_symm (x y : E) : cosineSimilarity x y = cosineSimilarity y x := by
  rw [cosineSimilarity_eq_inner_unitNormMap, cosineSimilarity_eq_inner_unitNormMap, real_inner_comm]

/-- Cosine distance is symmetric: $k_{\mathrm{dist}}(x, y) = k_{\mathrm{dist}}(y, x)$. -/
theorem cosineDistance_symm (x y : E) : cosineDistance x y = cosineDistance y x := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineDistance_eq_one_sub_cosineSimilarity,
    cosineSimilarity_symm x y]

/-- For any nonzero vector $x \ne 0$, the self cosine similarity is $k_{\mathrm{sim}}(x, x) = 1$. -/
theorem cosineSimilarity_self {x : E} (hx : x ≠ 0) : cosineSimilarity x x = 1 := by
  rw [cosineSimilarity_eq_inner_unitNormMap, real_inner_self_eq_norm_sq, norm_unitNormMap hx,
    one_pow]

/-- For any nonzero vector $x \ne 0$, the self cosine distance is $k_{\mathrm{dist}}(x, x) = 0$. -/
theorem cosineDistance_self {x : E} (hx : x ≠ 0) : cosineDistance x x = 0 := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineSimilarity_self hx, sub_self]

/-- By the Cauchy–Schwarz inequality, $|k_{\mathrm{sim}}(x, y)| \le 1$ for all $x, y \in E$. -/
theorem abs_cosineSimilarity_le_one (x y : E) : |cosineSimilarity x y| ≤ 1 := by
  rw [cosineSimilarity_apply, abs_div, abs_mul, abs_norm, abs_norm]
  by_cases h : ‖x‖ * ‖y‖ = 0
  · simp [h]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h)
    rw [div_le_one hpos]; exact abs_real_inner_le_norm x y

/-- Cosine similarity lies in $[-1, 1]$: $-1 \le k_{\mathrm{sim}}(x, y) \le 1$. -/
theorem cosineSimilarity_bounds (x y : E) :
    -1 ≤ cosineSimilarity x y ∧ cosineSimilarity x y ≤ 1 :=
  abs_le.mp (abs_cosineSimilarity_le_one x y)

/-- Cosine distance is always nonnegative: $0 \le k_{\mathrm{dist}}(x, y)$. -/
theorem cosineDistance_nonneg (x y : E) : 0 ≤ cosineDistance x y := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity]; linarith [(cosineSimilarity_bounds x y).2]

/-- Cosine distance is bounded above by $2$: $k_{\mathrm{dist}}(x, y) \le 2$. -/
theorem cosineDistance_le_two (x y : E) : cosineDistance x y ≤ 2 := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity]; linarith [(cosineSimilarity_bounds x y).1]

/-- Cosine similarity is invariant under positive scalar rescaling in its first argument. -/
theorem cosineSimilarity_smul_left {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity (c • x) y = cosineSimilarity x y := by
  rw [cosineSimilarity_apply, cosineSimilarity_apply, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, mul_assoc, mul_div_mul_left _ _ hc.ne']

/-- Cosine similarity is invariant under positive scalar rescaling in its second argument. -/
theorem cosineSimilarity_smul_right {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity x (c • y) = cosineSimilarity x y := by
  rw [cosineSimilarity_symm, cosineSimilarity_smul_left hc, cosineSimilarity_symm]

/-- Any finite kernel matrix of `cosineSimilarity` is positive semidefinite. -/
theorem posSemidef_kernelMatrix_cosineSimilarity {m : ℕ} (x : Fin m → E) :
    (kernelMatrix cosineSimilarity x).PosSemidef := by
  rw [cosineSimilarity_eq_featureKernel_unitNormMap]
  exact posSemidef_kernelMatrix_featureKernel unitNormMap x

/-- The cosine similarity function $k_{\mathrm{sim}}(x, y)$ is a Mercer kernel on any subset
$S \subseteq E$. -/
theorem isMercerKernelOn_cosineSimilarity (S : Set E) :
    IsMercerKernelOn S (cosineSimilarity : E → E → ℝ) := by
  rw [cosineSimilarity_eq_featureKernel_unitNormMap]
  exact isMercerKernelOn_featureKernel unitNormMap S

/-- The cosine similarity function $k_{\mathrm{sim}}(x, y)$ is a global Mercer kernel on $E$. -/
theorem isMercerKernel_cosineSimilarity : IsMercerKernel (cosineSimilarity : E → E → ℝ) := by
  rw [cosineSimilarity_eq_featureKernel_unitNormMap]
  exact isMercerKernel_featureKernel unitNormMap

/-- The Gaussian Cosine (GC) kernel
$k_{GC}(x, y) = \exp\left(-\gamma \left(1 - \frac{\langle x, y \rangle}{\|x\| \|y\|}\right)\right)$
with parameter $\gamma \in \mathbb{R}$. -/
@[expose] noncomputable def gaussianCosineKernel (γ : ℝ) (x y : E) : ℝ :=
  Real.exp (-γ * (1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)))

@[simp, grind =]
theorem gaussianCosineKernel_apply (γ : ℝ) (x y : E) :
    gaussianCosineKernel γ x y = Real.exp (-γ * (1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖))) := rfl
theorem gaussianCosineKernel_def (γ : ℝ) :
    (gaussianCosineKernel γ : E → E → ℝ) =
      fun x y ↦ Real.exp (-γ * (1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖))) := rfl

/-- The Gaussian Cosine kernel expressed in terms of `cosineDistance`:
$k_{GC}(x, y) = \exp(-\gamma k_{\mathrm{dist}}(x, y))$. -/
theorem gaussianCosineKernel_eq_exp_neg_mul_cosineDistance (γ : ℝ) (x y : E) :
    gaussianCosineKernel γ x y = Real.exp (-γ * cosineDistance x y) := rfl

/-- Algebraic factorization of the Gaussian Cosine kernel:
$k_{GC}(x, y) = e^{-\gamma} e^{\gamma k_{\mathrm{sim}}(x, y)}$. -/
theorem gaussianCosineKernel_eq_const_mul_exp (γ : ℝ) (x y : E) :
    gaussianCosineKernel γ x y =
      Real.exp (-γ) * Real.exp (γ * cosineSimilarity x y) := by
  simp only [gaussianCosineKernel_apply, cosineSimilarity_apply, ← Real.exp_add]
  congr 1; ring

/-- The Gaussian Cosine kernel is strictly positive everywhere: $0 < k_{GC}(x, y)$. -/
theorem gaussianCosineKernel_pos (γ : ℝ) (x y : E) : 0 < gaussianCosineKernel γ x y :=
  Real.exp_pos _

/-- The Gaussian Cosine kernel is symmetric: $k_{GC}(x, y) = k_{GC}(y, x)$. -/
theorem gaussianCosineKernel_symm (γ : ℝ) (x y : E) :
    gaussianCosineKernel γ x y = gaussianCosineKernel γ y x := by
  rw [gaussianCosineKernel_eq_exp_neg_mul_cosineDistance,
    gaussianCosineKernel_eq_exp_neg_mul_cosineDistance, cosineDistance_symm x y]

/-- For any nonzero vector $x \ne 0$, the Gaussian Cosine kernel satisfies the diagonal
normalization $k_{GC}(x, x) = 1$. -/
theorem gaussianCosineKernel_self (γ : ℝ) {x : E} (hx : x ≠ 0) :
    gaussianCosineKernel γ x x = 1 := by
  rw [gaussianCosineKernel_eq_exp_neg_mul_cosineDistance, cosineDistance_self hx, mul_zero,
    Real.exp_zero]

/-- For $\gamma \ge 0$, the Gaussian Cosine kernel is bounded above by $1$:
$k_{GC}(x, y) \le 1$. -/
theorem gaussianCosineKernel_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x y : E) :
    gaussianCosineKernel γ x y ≤ 1 := by
  rw [gaussianCosineKernel_eq_exp_neg_mul_cosineDistance, Real.exp_le_one_iff]
  have hd : 0 ≤ cosineDistance x y := cosineDistance_nonneg x y
  nlinarith

/-- The Gaussian Cosine kernel is a Mercer kernel on any subset for $\gamma \ge 0$:
by factoring $k_{GC}(x, y) = e^{-\gamma} \exp(\gamma k_{\mathrm{sim}}(x, y))$ and applying the
Mercer closure properties of scalar multiplication and exponentiation to `cosineSimilarity`,
$k_{GC}$ is a Mercer kernel on $S$. -/
theorem isMercerKernelOn_gaussianCosineKernel_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (S : Set E) :
    IsMercerKernelOn S (gaussianCosineKernel γ : E → E → ℝ) := by
  have hEq : (gaussianCosineKernel γ : E → E → ℝ) =
      fun x y ↦ Real.exp (-γ) * Real.exp (γ * cosineSimilarity x y) := by
    ext x y; exact gaussianCosineKernel_eq_const_mul_exp γ x y
  rw [hEq]
  have h1 : IsMercerKernelOn S (fun x y : E ↦ γ * cosineSimilarity x y) :=
    (isMercerKernelOn_cosineSimilarity S).const_mul_of_nonneg hγ
  exact h1.exp.const_mul (Real.exp_pos (-γ))

/-- The Gaussian Cosine kernel is a Mercer kernel on any subset for $\gamma \in \mathbb{R}_+$:
for $\gamma > 0$, `gaussianCosineKernel γ` is a Mercer kernel on every subset $S \subseteq E$. -/
theorem isMercerKernelOn_gaussianCosineKernel {γ : ℝ} (hγ : 0 < γ) (S : Set E) :
    IsMercerKernelOn S (gaussianCosineKernel γ : E → E → ℝ) :=
  isMercerKernelOn_gaussianCosineKernel_of_nonneg hγ.le S

/-- The Gaussian Cosine kernel is a global Mercer kernel for $\gamma \ge 0$. -/
theorem isMercerKernel_gaussianCosineKernel_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMercerKernel (gaussianCosineKernel γ : E → E → ℝ) := by
  rw [isMercerKernel_iff_isMercerKernelOn_univ]
  exact isMercerKernelOn_gaussianCosineKernel_of_nonneg hγ Set.univ

/-- The Gaussian Cosine kernel is a global Mercer kernel for $\gamma \in \mathbb{R}_+$:
for $\gamma > 0$, `gaussianCosineKernel γ` is a Mercer kernel on $E$. -/
theorem isMercerKernel_gaussianCosineKernel {γ : ℝ} (hγ : 0 < γ) :
    IsMercerKernel (gaussianCosineKernel γ : E → E → ℝ) :=
  isMercerKernel_gaussianCosineKernel_of_nonneg hγ.le

end GaussianCosineKernel

end Papers.arxiv_2406_00499
