module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2407_18831/README.md. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Support Vector Machines, Kernel Duality, Hinge Loss, and Logarithmic Feature Scaling

Formalization of Section 2.3 (`manuscript.tex`, lines 263–312,
`arXiv:2407.18831v1`): feature-map kernels and positive-semidefinite Gram matrices, Cortes–Vapnik
and printed soft-margin duals, Slater/KKT strong duality, Hinge-loss equivalence, and base-10
logarithmic threshold preservation.

## Main declarations

* `featureKernel`, `sq_abs_featureKernel_le`, `gramMatrix`,
  `sum_featureKernel_eq_norm_sq`, `isSymm_gramMatrix`,
  `posSemidef_gramMatrix`, `labelKernelMatrix`,
  `posSemidef_labelKernelMatrix`, `linearKernel`,
  `quadKernel`, `quadFeatureMap`,
  `featureKernel_quadFeatureMap`, `posSemidef_quadKernelMatrix`.
* `svmPrimalObj`, `svmPrimalConstraint`, `svmPrimalFeasible`,
  `hasSlaterCondition_svmPrimalConstraint`, `svmDualFeasible`,
  `svmDualStd`, `svmDualPrinted`, `svmDecisionScore`,
  `svmPrimalObj_sub_svmDualStd_eq`, `svmDualStd_le_svmPrimalObj`,
  `svmPrimal_isMinOn_iff_exists_isKKTPairOn`, `svmPrimal_kkt_duality`,
  `erratum_svm_dual_printed_mismatch`, `svmPrimalRescaledObj`,
  `svmPrimalRescaled_duality`.
* `linearNetworkScore`, `signBinary`, `binaryZeroOne`,
  `binaryLabelEquiv`, `printedHingeLoss`, `hingeLoss`,
  `erratum_printed_hinge_loss`, `hingeLoss_nonneg`,
  `convexOn_hingeLoss`, `hingeLoss_eq_zero_iff`,
  `not_differentiableAt_max_zero`, `not_differentiableAt_hinge`,
  `svmHingeRegObj`, `hingeReg_eq_svmPrimalInf`,
  `log10_order_preserving`.

## Source correspondence

Read against `manuscript.tex` (`arXiv:2407.18831v1`, lines 263–312;
`%`-commented lines 252–261 are uncompiled and excluded):

* `\label{Kernel}` (lines 273–276): `featureKernel`, `gramMatrix`,
  `posSemidef_gramMatrix`, `labelKernelMatrix`,
  `posSemidef_labelKernelMatrix`, `linearKernel`,
  `quadKernel`, `quadFeatureMap`, `lt_quadFeatureDim`,
  `featureKernel_quadFeatureMap`, `posSemidef_quadKernelMatrix`.
* `\label{First_Eq_L_Mul}`, `\label{Second_Eq_L_Mul}` (lines 278–290): `svmPrimalObj`,
  `svmPrimalFeasible`, `hasSlaterCondition_svmPrimalConstraint`,
  `svmDualFeasible`, `svmDualStd`, `svmDualPrinted`,
  `svmDecisionScore`, `svmDualStd_le_svmPrimalObj`,
  `svmPrimal_kkt_duality`, `erratum_svm_dual_printed_mismatch`,
  `svmPrimalRescaledObj`, `svmPrimalRescaled_duality`.
* Single-layer linear network, Hinge loss, and $\log_{10}(S_L^2)$ scaling (lines 292–310):
  `linearNetworkScore`, `signBinary`, `binaryZeroOne`,
  `binaryLabelEquiv`, `printedHingeLoss`, `hingeLoss`,
  `erratum_printed_hinge_loss`, `hingeLoss_nonneg`,
  `convexOn_hingeLoss`, `hingeLoss_eq_zero_iff`,
  `not_differentiableAt_hinge`, `hingeReg_eq_svmPrimalInf`,
  `log10_order_preserving`.

## Formalization Notes

1. **Dual quadratic prefactor (`\label{First_Eq_L_Mul}`, line 281)**: the printed dual writes
   $1 / n$ instead of $1 / 2$ before $\sum_{i,j} \alpha_i \alpha_j y_i y_j \mathcal{K}(x_i, x_j)$
   (`erratum_svm_dual_printed_mismatch`; see `svmPrimal_kkt_duality` and
   `svmPrimalRescaled_duality`).
2. **Hinge loss argument (line 306)**: $\frac{1}{N}\sum_{i=1}^N \max(0, y_i(w^T x_i + b))$ attains
   $0$ at $(0, 0)$ and on misclassifying weights (`erratum_printed_hinge_loss`;
   repaired by `hingeLoss_eq_zero_iff` and `hingeReg_eq_svmPrimalInf`). -/

public section
noncomputable section

open Matrix Set
open scoped RealInnerProductSpace BigOperators
namespace Papers.arxiv_2407_18831

section FeatureKernels
variable {E F H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Kernel $\mathcal{K}(x, x') = \langle \phi(x), \phi(x')\rangle$ induced by $\phi : E \to H$. -/
def featureKernel (φ : E → H) (x x' : E) : ℝ := ⟪φ x, φ x'⟫
/-- Defining formula for `featureKernel`. -/
theorem featureKernel_def (φ : E → H) (x x' : E) : featureKernel φ x x' = ⟪φ x, φ x'⟫ := (rfl)
@[simp, grind =] theorem featureKernel_zero (x x' : E) : featureKernel (0 : E → H) x x' = 0 := by
  simp [featureKernel_def]
@[simp, grind =] theorem featureKernel_id (x x' : H) : featureKernel id x x' = ⟪x, x'⟫ := (rfl)
@[simp, grind =] theorem featureKernel_comp (φ : F → H) (ψ : E → F) (x x' : E) :
    featureKernel (φ ∘ ψ) x x' = featureKernel φ (ψ x) (ψ x') := by rfl
@[simp, grind =] theorem featureKernel_self (φ : E → H) (x : E) :
    featureKernel φ x x = ‖φ x‖ ^ 2 := real_inner_self_eq_norm_sq (φ x)
/-- Symmetry of a feature-map kernel: $\mathcal{K}(x, x') = \mathcal{K}(x', x)$. -/
theorem featureKernel_symm (φ : E → H) (x x' : E) :
    featureKernel φ x x' = featureKernel φ x' x := real_inner_comm (φ x') (φ x)
/-- Diagonal nonnegativity of a feature-map kernel: $0 \le \mathcal{K}(x, x)$. -/
theorem featureKernel_self_nonneg (φ : E → H) (x : E) : 0 ≤ featureKernel φ x x := by
  rw [featureKernel_self]; exact sq_nonneg ‖φ x‖
/-- **Cauchy–Schwarz bound**: $|\mathcal{K}(x, x')|^2 \le \mathcal{K}(x, x)\mathcal{K}(x', x')$. -/
theorem sq_abs_featureKernel_le (φ : E → H) (x x' : E) :
    |featureKernel φ x x'| ^ 2 ≤ featureKernel φ x x * featureKernel φ x' x' := by
  rw [featureKernel_self, featureKernel_self, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (φ x) (φ x')) 2
/-- Finite-sample Gram matrix $G_{ij} = \mathcal{K}(x_i, x_j)$ of `x : Fin n → E` under `φ`. -/
def gramMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ featureKernel φ (x i) (x j)
/-- Defining formula for `gramMatrix`. -/
theorem gramMatrix_def {n : ℕ} (φ : E → H) (x : Fin n → E) :
    gramMatrix φ x = Matrix.of fun i j ↦ featureKernel φ (x i) (x j) := (rfl)
@[simp, grind =] theorem gramMatrix_apply {n : ℕ} (φ : E → H) (x : Fin n → E) (i j : Fin n) :
    gramMatrix φ x i j = featureKernel φ (x i) (x j) := (rfl)
/-- **Gram quadratic-form norm identity**:
$\sum_{i,j} c_i c_j \mathcal{K}(x_i, x_j) = \bigl\|\sum_i c_i \phi(x_i)\bigr\|^2$. -/
theorem sum_featureKernel_eq_norm_sq {n : ℕ} (φ : E → H) (x : Fin n → E) (c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, c i * c j * featureKernel φ (x i) (x j)) =
      ‖∑ i : Fin n, c i • φ (x i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, featureKernel_def, mul_assoc]
/-- The Gram matrix of any feature map is symmetric. -/
theorem isSymm_gramMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) : (gramMatrix φ x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ featureKernel_symm φ (x j) (x i)
/-- The Gram matrix of any feature map is positive semidefinite. -/
theorem posSemidef_gramMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) :
    (gramMatrix φ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, fun c ↦ ?_⟩
  · simpa [gramMatrix_apply] using featureKernel_symm φ (x j) (x i)
  · have hquad : star c ⬝ᵥ gramMatrix φ x *ᵥ c =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * featureKernel φ (x i) (x j) := by
      simp only [dotProduct, mulVec, gramMatrix_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, sum_featureKernel_eq_norm_sq]; exact sq_nonneg _
/-- Label-weighted SVM kernel matrix $Q_{ij} = y_i y_j \mathcal{K}(x_i, x_j)$. -/
def labelKernelMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ y i * y j * featureKernel φ (x i) (x j)
/-- Defining formula for `labelKernelMatrix`. -/
theorem labelKernelMatrix_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    labelKernelMatrix φ x y = Matrix.of fun i j ↦ y i * y j * featureKernel φ (x i) (x j) := (rfl)
@[simp, grind =] theorem labelKernelMatrix_apply {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (i j : Fin n) :
    labelKernelMatrix φ x y i j = y i * y j * featureKernel φ (x i) (x j) := (rfl)
/-- Quadratic-form norm identity: $\sum_{i,j} c_i c_j Q_{ij} = \|\sum_i (c_i y_i)\phi(x_i)\|^2$. -/
theorem sum_labelKernelMatrix_eq_norm_sq {n : ℕ} (φ : E → H) (x : Fin n → E) (y c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, c i * c j * labelKernelMatrix φ x y i j) =
      ‖∑ i : Fin n, (c i * y i) • φ (x i)‖ ^ 2 := by
  rw [← sum_featureKernel_eq_norm_sq φ x (fun i ↦ c i * y i)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [labelKernelMatrix_apply]; ring
/-- Symmetry of the label-weighted kernel matrix $Q_{ij} = y_i y_j \mathcal{K}(x_i, x_j)$. -/
theorem isSymm_labelKernelMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    (labelKernelMatrix φ x y).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  simp only [labelKernelMatrix_apply, featureKernel_symm φ (x j) (x i)]; ring
/-- Positive semidefiniteness of the label-weighted kernel matrix $Q_{ij}$. -/
theorem posSemidef_labelKernelMatrix {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    (labelKernelMatrix φ x y).PosSemidef := by
  have heq : labelKernelMatrix φ x y =
      gramMatrix (fun p : E × ℝ ↦ p.2 • φ p.1) (fun i ↦ (x i, y i)) := by
    ext i j; simp only [labelKernelMatrix_apply, gramMatrix_apply, featureKernel_def,
      real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq]; exact posSemidef_gramMatrix _ _
end FeatureKernels

section ConcreteEuclideanKernels
/-- Standard linear kernel $\mathcal{K}_{\mathrm{lin}}(x, x') = \langle x, x'\rangle$. -/
def linearKernel {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪x, x'⟫
/-- Defining formula for `linearKernel`. -/
theorem linearKernel_def {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) :
    linearKernel x x' = ⟪x, x'⟫ := (rfl)
@[simp, grind =] theorem linearKernel_eq_featureKernel_id {d : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d)) : linearKernel x x' = featureKernel id x x' := by rfl
/-- Positive semidefiniteness of the linear kernel Gram matrix on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_linearKernelMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ linearKernel (x i) (x j)).PosSemidef := posSemidef_gramMatrix id x
/-- Inhomogeneous quadratic kernel $\mathcal{K}_{\mathrm{quad}, c}(x, x') = (\langle x, x'\rangle +
c)^2$ on `EuclideanSpace ℝ (Fin d)`. -/
def quadKernel {d : ℕ} (c : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ := (⟪x, x'⟫ + c) ^ 2
/-- Defining formula for `quadKernel`. -/
theorem quadKernel_def {d : ℕ} (c : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    quadKernel c x x' = (⟪x, x'⟫ + c) ^ 2 := (rfl)
@[simp, grind =] theorem quadKernel_zero_left {d : ℕ} (c : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    quadKernel c 0 x' = c ^ 2 := by simp [quadKernel_def]
/-- Index bijection $((Fin\,d \times Fin\,d) \oplus Fin\,d \oplus Fin\,1) \simeq Fin(d^2+d+1)$. -/
def quadIndexEquiv (d : ℕ) : ((Fin d × Fin d) ⊕ Fin d ⊕ Fin 1) ≃ Fin (d * d + d + 1) :=
  ((finProdFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by ring))
/-- Explicit polynomial feature map $\phi_c : \mathbb{R}^d \to \mathbb{R}^{d^2 + d + 1}$ realizing
$(\langle x, x'\rangle + c)^2$ for $c \ge 0$. -/
def quadFeatureMap {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d * d + d + 1)) :=
  WithLp.toLp 2 ((Sum.elim (fun p : Fin d × Fin d ↦ x.ofLp p.1 * x.ofLp p.2)
    (Sum.elim (fun a : Fin d ↦ Real.sqrt (2 * c) * x.ofLp a) (fun _ : Fin 1 ↦ c))) ∘
      (quadIndexEquiv d).symm)
/-- Defining formula for `quadFeatureMap`. -/
theorem quadFeatureMap_def {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadFeatureMap c x = WithLp.toLp 2 ((Sum.elim (fun p : Fin d × Fin d ↦ x.ofLp p.1 * x.ofLp p.2)
      (Sum.elim (fun a : Fin d ↦ Real.sqrt (2 * c) * x.ofLp a) (fun _ : Fin 1 ↦ c))) ∘
        (quadIndexEquiv d).symm) := (rfl)
/-- Target feature dimension strictly exceeds input dimension: $d < d^2 + d + 1$ for every $d$. -/
theorem lt_quadFeatureDim (d : ℕ) : d < d * d + d + 1 := by omega
/-- For $c \ge 0$, `quadFeatureMap c` realizes `quadKernel c` as a Euclidean inner product. -/
theorem featureKernel_quadFeatureMap {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    featureKernel (quadFeatureMap c) x x' = quadKernel c x x' := by
  let raw (z : EuclideanSpace ℝ (Fin d)) : (Fin d × Fin d) ⊕ Fin d ⊕ Fin 1 → ℝ :=
    Sum.elim (fun p ↦ z.ofLp p.1 * z.ofLp p.2)
      (Sum.elim (fun a ↦ Real.sqrt (2 * c) * z.ofLp a) (fun _ ↦ c))
  rw [featureKernel_def, quadFeatureMap_def, quadFeatureMap_def, PiLp.inner_apply, quadKernel_def]
  have hsum := Equiv.sum_comp (quadIndexEquiv d).symm (fun k ↦ raw x' k * raw x k)
  change (∑ i : Fin (d * d + d + 1),
    raw x' ((quadIndexEquiv d).symm i) * raw x ((quadIndexEquiv d).symm i)) = (⟪x, x'⟫ + c) ^ 2
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinner : ⟪x, x'⟫ = ∑ a : Fin d, x'.ofLp a * x.ofLp a := by rw [PiLp.inner_apply]; rfl
  have hsq_term : (∑ a : Fin d, ∑ b : Fin d,
      (x'.ofLp a * x'.ofLp b) * (x.ofLp a * x.ofLp b)) = ⟪x, x'⟫ ^ 2 := by
    rw [hinner, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hlin_term : (∑ a : Fin d,
      (Real.sqrt (2 * c) * x'.ofLp a) * (Real.sqrt (2 * c) * x.ofLp a)) = 2 * c * ⟪x, x'⟫ := by
    have hsqrt : Real.sqrt (2 * c) * Real.sqrt (2 * c) = 2 * c := Real.mul_self_sqrt (by linarith)
    rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc (Real.sqrt (2 * c) * x'.ofLp a) * (Real.sqrt (2 * c) * x.ofLp a)
        = (Real.sqrt (2 * c) * Real.sqrt (2 * c)) * (x'.ofLp a * x.ofLp a) := by ring
      _ = 2 * c * (x'.ofLp a * x.ofLp a) := by rw [hsqrt]
  simp only [raw, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]; rw [hsq_term, hlin_term]; ring
/-- Positive semidefiniteness of the inhomogeneous quadratic kernel matrix for $c \ge 0$. -/
theorem posSemidef_quadKernelMatrix {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ quadKernel c (x i) (x j)).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ quadKernel c (x i) (x j)) = gramMatrix (quadFeatureMap c) x := by
    ext i j; simp [gramMatrix_apply, featureKernel_quadFeatureMap hc]
  rw [heq]; exact posSemidef_gramMatrix (quadFeatureMap c) x
end ConcreteEuclideanKernels

section PrimalObjs
variable {H : Type*} [NormedAddCommGroup H]
/-- Soft-margin SVM primal objective $\frac{1}{2}\|w\|^2 + \mathcal{C}\sum_i \xi_i$. -/
def svmPrimalObj {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) : ℝ :=
  (1 / 2) * ‖p.1‖ ^ 2 + C * ∑ i : Fin n, p.2.2 i
/-- Defining formula for `svmPrimalObj`. -/
theorem svmPrimalObj_def {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalObj C p = (1 / 2) * ‖p.1‖ ^ 2 + C * ∑ i : Fin n, p.2.2 i := (rfl)
@[simp, grind =] theorem svmPrimalObj_mk {n : ℕ} (C : ℝ) (w : H) (b : ℝ) (ξ : Fin n → ℝ) :
    svmPrimalObj C (w, b, ξ) = (1 / 2) * ‖w‖ ^ 2 + C * ∑ i : Fin n, ξ i := (rfl)
/-- Rescaled soft-margin SVM primal objective $\frac{n}{4}\|w\|^2 + \mathcal{C}\sum_i \xi_i$. -/
def svmPrimalRescaledObj {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) : ℝ :=
  ((n : ℝ) / 4) * ‖p.1‖ ^ 2 + C * ∑ i : Fin n, p.2.2 i
/-- Defining formula for `svmPrimalRescaledObj`. -/
theorem svmPrimalRescaledObj_def {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalRescaledObj C p = ((n : ℝ) / 4) * ‖p.1‖ ^ 2 + C * ∑ i : Fin n, p.2.2 i := (rfl)
@[simp, grind =] theorem svmPrimalRescaledObj_mk {n : ℕ} (C : ℝ) (w : H) (b : ℝ) (ξ : Fin n → ℝ) :
    svmPrimalRescaledObj C (w, b, ξ) = ((n : ℝ) / 4) * ‖w‖ ^ 2 + C * ∑ i : Fin n, ξ i := (rfl)
private lemma svmPrimalRescaledObj_eq_scale {n : ℕ} (hn : 1 ≤ n) (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalRescaledObj C p = ((n : ℝ) / 2) * svmPrimalObj ((2 / (n : ℝ)) * C) p := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [svmPrimalRescaledObj_def, svmPrimalObj_def]; field_simp [hn_ne]; ring
end PrimalObjs

section SoftMarginSVM
variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Soft-margin SVM inequality constraints $g_k(w, b, \xi) \le 0$ (`inl`: margin, `inr`: slack). -/
def svmPrimalConstraint {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    (Fin n ⊕ Fin n) → (H × ℝ × (Fin n → ℝ)) → ℝ
  | Sum.inl i, p => 1 - p.2.2 i - y i * (⟪p.1, φ (x i)⟫ + p.2.1)
  | Sum.inr i, p => -p.2.2 i
/-- Defining formula for `svmPrimalConstraint`. -/
theorem svmPrimalConstraint_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ)
    (k : Fin n ⊕ Fin n) (p : H × ℝ × (Fin n → ℝ)) : svmPrimalConstraint φ x y k p = match k with
      | Sum.inl i => 1 - p.2.2 i - y i * (⟪p.1, φ (x i)⟫ + p.2.1)
      | Sum.inr i => -p.2.2 i := by cases k <;> rfl
@[simp, grind =] theorem svmPrimalConstraint_inl {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (i : Fin n) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalConstraint φ x y (Sum.inl i) p = 1 - p.2.2 i - y i * (⟪p.1, φ (x i)⟫ + p.2.1) := (rfl)
@[simp, grind =] theorem svmPrimalConstraint_inr {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (i : Fin n) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalConstraint φ x y (Sum.inr i) p = -p.2.2 i := (rfl)
/-- Feasible set of the soft-margin SVM primal ($\xi_i \ge 0$ and $1 - \xi_i \le y_i s_i$). -/
def svmPrimalFeasible {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    Set (H × ℝ × (Fin n → ℝ)) :=
  {p | (∀ i, 0 ≤ p.2.2 i) ∧ ∀ i, 1 - p.2.2 i ≤ y i * (⟪p.1, φ (x i)⟫ + p.2.1)}
/-- Defining set-comprehension for `svmPrimalFeasible`. -/
theorem svmPrimalFeasible_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    svmPrimalFeasible φ x y =
      {p | (∀ i, 0 ≤ p.2.2 i) ∧ ∀ i, 1 - p.2.2 i ≤ y i * (⟪p.1, φ (x i)⟫ + p.2.1)} := (rfl)
@[simp, grind =] theorem mem_svmPrimalFeasible_iff {n : ℕ} {φ : E → H} {x : Fin n → E}
    {y : Fin n → ℝ} {p : H × ℝ × (Fin n → ℝ)} : p ∈ svmPrimalFeasible φ x y ↔
      (∀ i, 0 ≤ p.2.2 i) ∧ ∀ i, 1 - p.2.2 i ≤ y i * (⟪p.1, φ (x i)⟫ + p.2.1) := Iff.rfl
/-- `svmPrimalFeasible` equals `TauCeti.ineqFeasibleSet univ (svmPrimalConstraint φ x y)`. -/
theorem svmPrimalFeasible_eq_ineqFeasibleSet {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    svmPrimalFeasible φ x y = TauCeti.ineqFeasibleSet univ (svmPrimalConstraint φ x y) := by
  ext p; rw [mem_svmPrimalFeasible_iff, TauCeti.mem_ineqFeasibleSet_iff]
  refine ⟨fun ⟨hξ, hmargin⟩ ↦ ⟨mem_univ p, fun k ↦ ?_⟩, fun ⟨_, hk⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · cases k with
    | inl i => simp only [svmPrimalConstraint_inl]; linarith [hmargin i]
    | inr i => simp only [svmPrimalConstraint_inr]; linarith [hξ i]
  · have hi := hk (Sum.inr i); simp only [svmPrimalConstraint_inr] at hi; linarith
  · have hi := hk (Sum.inl i); simp only [svmPrimalConstraint_inl] at hi; linarith
/-- Nonnegativity of `svmPrimalObj C` on `svmPrimalFeasible` when $0 \le \mathcal{C}$. -/
theorem svmPrimalObj_nonneg_of_feasible {n : ℕ} {φ : E → H} {x : Fin n → E} {y : Fin n → ℝ}
    {C : ℝ} (hC : 0 ≤ C) {p : H × ℝ × (Fin n → ℝ)} (hp : p ∈ svmPrimalFeasible φ x y) :
    0 ≤ svmPrimalObj C p := by
  rw [svmPrimalObj_def]; have hsum : 0 ≤ ∑ i : Fin n, p.2.2 i := Finset.sum_nonneg fun i _ ↦ hp.1 i
  nlinarith [sq_nonneg ‖p.1‖, mul_nonneg hC hsum]
/-- Convexity of the soft-margin SVM primal objective `svmPrimalObj C` on the primal space. -/
theorem convexOn_svmPrimalObj {n : ℕ} (C : ℝ) :
    ConvexOn ℝ (univ : Set (H × ℝ × (Fin n → ℝ))) (svmPrimalObj C) := by
  refine ⟨convex_univ, ?_⟩; rintro ⟨w₁, b₁, ξ₁⟩ _ ⟨w₂, b₂, ξ₂⟩ _ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, svmPrimalObj_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hnorm_le : ‖a • w₁ + b • w₂‖ ≤ a * ‖w₁‖ + b * ‖w₂‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq₁ : (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := by
    have hdiff : a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 - (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 =
        a * b * (‖w₁‖ - ‖w₂‖) ^ 2 := by
      calc a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 - (a * ‖w₁‖ + b * ‖w₂‖) ^ 2
          = (a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2) * (a + b) - (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 := by
            rw [hab, mul_one]
        _ = a * b * (‖w₁‖ - ‖w₂‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖w₁‖ - ‖w₂‖), mul_nonneg ha hb]
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hsq₁
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
/-- Each affine soft-margin SVM constraint `svmPrimalConstraint φ x y k` is convex on `univ`. -/
theorem convexOn_svmPrimalConstraint {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ)
    (k : Fin n ⊕ Fin n) :
    ConvexOn ℝ (univ : Set (H × ℝ × (Fin n → ℝ))) (svmPrimalConstraint φ x y k) := by
  refine ⟨convex_univ, ?_⟩; rintro ⟨w₁, b₁, ξ₁⟩ _ ⟨w₂, b₂, ξ₂⟩ _ a b ha hb hab; cases k with
  | inl i =>
    simp only [Prod.smul_mk, Prod.mk_add_mk, svmPrimalConstraint_inl, Pi.add_apply, Pi.smul_apply,
      inner_add_left, real_inner_smul_left, smul_eq_mul]; linarith [hab]
  | inr i =>
    simp only [Prod.smul_mk, Prod.mk_add_mk, svmPrimalConstraint_inr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; linarith
/-- Convexity of the soft-margin SVM feasible set `svmPrimalFeasible φ x y`. -/
theorem convex_svmPrimalFeasible {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    Convex ℝ (svmPrimalFeasible φ x y) := by
  rw [svmPrimalFeasible_eq_ineqFeasibleSet]
  exact TauCeti.convex_ineqFeasibleSet convex_univ (convexOn_svmPrimalConstraint φ x y)
/-- **Unconditional Slater strict feasibility** witnessed by $(w, b, \xi) = (0, 0, 2)$. -/
theorem hasSlaterCondition_svmPrimalConstraint {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    TauCeti.HasSlaterCondition univ (svmPrimalConstraint φ x y) :=
  TauCeti.hasSlaterCondition_iff.2 ⟨((0 : H), (0 : ℝ), fun _ : Fin n ↦ (2 : ℝ)), mem_univ _,
    fun k ↦ by cases k <;> simp [svmPrimalConstraint_inl, svmPrimalConstraint_inr]⟩
/-- Dual feasible set: $\sum_{i=1}^n \alpha_i y_i = 0$ and $0 \le \alpha_i \le \mathcal{C}$. -/
def svmDualFeasible {n : ℕ} (y : Fin n → ℝ) (C : ℝ) : Set (Fin n → ℝ) :=
  {α | (∑ i : Fin n, α i * y i = 0) ∧ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C}
/-- Defining set-comprehension for `svmDualFeasible`. -/
theorem svmDualFeasible_def {n : ℕ} (y : Fin n → ℝ) (C : ℝ) : svmDualFeasible y C =
    {α | (∑ i : Fin n, α i * y i = 0) ∧ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C} := (rfl)
@[simp, grind =] theorem mem_svmDualFeasible_iff {n : ℕ} {y : Fin n → ℝ} {C : ℝ} {α : Fin n → ℝ} :
    α ∈ svmDualFeasible y C ↔
      (∑ i : Fin n, α i * y i = 0) ∧ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C := Iff.rfl
/-- Zero multipliers are dual-feasible whenever $0 \le \mathcal{C}$. -/
theorem zero_mem_svmDualFeasible {n : ℕ} (y : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (0 : Fin n → ℝ) ∈ svmDualFeasible y C := ⟨by simp, fun _ ↦ ⟨le_rfl, hC⟩⟩
private lemma smul_mem_svmDualFeasible {n : ℕ} {y : Fin n → ℝ} {C s : ℝ} (hs : 0 ≤ s)
    {α : Fin n → ℝ} (hα : α ∈ svmDualFeasible y C) : s • α ∈ svmDualFeasible y (s * C) := by
  refine ⟨?_, fun i ↦ ⟨mul_nonneg hs (hα.2 i).1, mul_le_mul_of_nonneg_left (hα.2 i).2 hs⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : (∑ i : Fin n, s * α i * y i) = s * ∑ i : Fin n, α i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul, hα.1, mul_zero]
/-- Convexity of the dual feasible set `svmDualFeasible y C`. -/
theorem convex_svmDualFeasible {n : ℕ} (y : Fin n → ℝ) (C : ℝ) :
    Convex ℝ (svmDualFeasible y C) := by
  intro α₁ h₁ α₂ h₂ a b ha hb hab; refine ⟨?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdistrib : (∑ i : Fin n, (a * α₁ i + b * α₂ i) * y i) =
        a * (∑ i : Fin n, α₁ i * y i) + b * (∑ i : Fin n, α₂ i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdistrib, h₁.1, h₂.1]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (h₁.2 i).1) (mul_nonneg hb (h₂.2 i).1), ?_⟩
    calc a * α₁ i + b * α₂ i ≤ a * C + b * C := add_le_add
          (mul_le_mul_of_nonneg_left (h₁.2 i).2 ha) (mul_le_mul_of_nonneg_left (h₂.2 i).2 hb)
      _ = C := by rw [← add_mul, hab, one_mul]
/-- Standard Cortes–Vapnik dual objective
$\sum_{i=1}^n \alpha_i - \frac{1}{2}\sum_{i,j=1}^n \alpha_i \alpha_j y_i y_j
\mathcal{K}(x_i,x_j)$. -/
def svmDualStd {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i) -
    (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j)
/-- Defining formula for `svmDualStd`. -/
theorem svmDualStd_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (α : Fin n → ℝ) :
    svmDualStd φ x y α = (∑ i : Fin n, α i) -
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j) :=
  (rfl)
@[simp, grind =] theorem svmDualStd_zero {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    svmDualStd φ x y 0 = 0 := by simp [svmDualStd_def]
/-- Printed dual objective in `manuscript.tex`, with `1 / n` in place of
`1 / 2`. -/
def svmDualPrinted {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i) -
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j)
/-- Defining formula for `svmDualPrinted`. -/
theorem svmDualPrinted_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (α : Fin n → ℝ) :
    svmDualPrinted φ x y α = (∑ i : Fin n, α i) - (1 / (n : ℝ)) *
      ∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j) := (rfl)
@[simp, grind =] theorem svmDualPrinted_zero {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    svmDualPrinted φ x y 0 = 0 := by simp [svmDualPrinted_def]
/-- At sample size $n = 2$, `svmDualPrinted` coincides with `svmDualStd`. -/
theorem svmDualPrinted_two_eq_svmDualStd (φ : E → H) (x : Fin 2 → E) (y α : Fin 2 → ℝ) :
    svmDualPrinted φ x y α = svmDualStd φ x y α := by simp [svmDualPrinted_def, svmDualStd_def]
/-- Kernelized SVM affine decision score $\sum_{i=1}^n \alpha_i y_i \mathcal{K}(z, x_i) + b$. -/
def svmDecisionScore {n : ℕ} (φ : E → H) (x : Fin n → E) (y α : Fin n → ℝ) (b : ℝ) (z : E) : ℝ :=
  (∑ i : Fin n, α i * y i * featureKernel φ z (x i)) + b
/-- Defining formula for `svmDecisionScore`. -/
theorem svmDecisionScore_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y α : Fin n → ℝ) (b : ℝ) (z : E) :
    svmDecisionScore φ x y α b z = (∑ i : Fin n, α i * y i * featureKernel φ z (x i)) + b := (rfl)
@[simp, grind =] theorem svmDecisionScore_zero_alpha {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (b : ℝ) (z : E) : svmDecisionScore φ x y 0 b z = b := by
  simp [svmDecisionScore_def]
/-- `svmDecisionScore` equals $\langle \sum_i (\alpha_i y_i)\phi(x_i), \phi(z)\rangle + b$. -/
theorem svmDecisionScore_eq_inner {n : ℕ} (φ : E → H) (x : Fin n → E) (y α : Fin n → ℝ) (b : ℝ)
    (z : E) : svmDecisionScore φ x y α b z = ⟪∑ i : Fin n, (α i * y i) • φ (x i), φ z⟫ + b := by
  rw [svmDecisionScore_def, sum_inner]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_left, real_inner_comm, featureKernel_def]
private lemma svmDualQuad_eq_norm_sq {n : ℕ} (φ : E → H) (x : Fin n → E) (y α : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j)) =
      ‖∑ i : Fin n, (α i * y i) • φ (x i)‖ ^ 2 := by
  rw [← sum_featureKernel_eq_norm_sq φ x (fun i ↦ α i * y i)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- **Exact primal–dual gap identity** when $\sum_i \alpha_i y_i = 0$. -/
theorem svmPrimalObj_sub_svmDualStd_eq {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ)
    (C : ℝ) (w : H) (b : ℝ) (ξ α : Fin n → ℝ) (hbal : ∑ i : Fin n, α i * y i = 0) :
    svmPrimalObj C (w, b, ξ) - svmDualStd φ x y α =
      (1 / 2) * ‖w - ∑ i : Fin n, (α i * y i) • φ (x i)‖ ^ 2 + (∑ i : Fin n, (C - α i) * ξ i) +
        ∑ i : Fin n, α i * (y i * (⟪w, φ (x i)⟫ + b) - (1 - ξ i)) := by
  set wA : H := ∑ i : Fin n, (α i * y i) • φ (x i); have hquad := svmDualQuad_eq_norm_sq φ x y α
  have hinner : (∑ i : Fin n, α i * y i * ⟪w, φ (x i)⟫) = ⟪w, wA⟫ := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, mul_assoc]
  have hsub_sq : ‖w - wA‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wA⟫ + ‖wA‖ ^ 2 := norm_sub_sq_real w wA
  have hterm₃ : (∑ i : Fin n, α i * (y i * (⟪w, φ (x i)⟫ + b) - (1 - ξ i))) =
      ⟪w, wA⟫ - (∑ i : Fin n, α i) + ∑ i : Fin n, α i * ξ i := by
    have hexp : (∑ i : Fin n, α i * (y i * (⟪w, φ (x i)⟫ + b) - (1 - ξ i))) =
        (∑ i : Fin n, α i * y i * ⟪w, φ (x i)⟫) + b * (∑ i : Fin n, α i * y i) -
          (∑ i : Fin n, α i) + ∑ i : Fin n, α i * ξ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hinner, hbal, mul_zero, add_zero]
  have hterm₂ : (∑ i : Fin n, (C - α i) * ξ i) = C * (∑ i : Fin n, ξ i) - ∑ i : Fin n, α i * ξ i :=
    by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [svmPrimalObj_mk, svmDualStd_def, hquad, hsub_sq, hterm₂, hterm₃]; ring
/-- **Cortes–Vapnik weak duality**: `svmDualStd φ x y α ≤ svmPrimalObj C p`. -/
theorem svmDualStd_le_svmPrimalObj {n : ℕ} {φ : E → H} {x : Fin n → E} {y : Fin n → ℝ} {C : ℝ}
    {α : Fin n → ℝ} (hα : α ∈ svmDualFeasible y C) {p : H × ℝ × (Fin n → ℝ)}
    (hp : p ∈ svmPrimalFeasible φ x y) : svmDualStd φ x y α ≤ svmPrimalObj C p := by
  rcases p with ⟨w, b, ξ⟩; have hgap := svmPrimalObj_sub_svmDualStd_eq φ x y C w b ξ α hα.1
  have ht₁ : 0 ≤ (1 / 2) * ‖w - ∑ i : Fin n, (α i * y i) • φ (x i)‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have ht₂ : 0 ≤ ∑ i : Fin n, (C - α i) * ξ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.2 (hα.2 i).2) (hp.1 i)
  have ht₃ : 0 ≤ ∑ i : Fin n, α i * (y i * (⟪w, φ (x i)⟫ + b) - (1 - ξ i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα.2 i).1 (sub_nonneg.2 (hp.2 i))
  linarith
private abbrev primalProjW (n : ℕ) : (H × ℝ × (Fin n → ℝ)) →L[ℝ] H :=
  ContinuousLinearMap.fst ℝ H (ℝ × (Fin n → ℝ))
private abbrev primalProjB (n : ℕ) : StrongDual ℝ (H × ℝ × (Fin n → ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ)))
private abbrev primalProjXi {n : ℕ} (i : Fin n) : StrongDual ℝ (H × ℝ × (Fin n → ℝ)) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ))))
/-- Fréchet derivative functional of `svmPrimalObj C` at `p`. -/
def svmPrimalObjDeriv {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    StrongDual ℝ (H × ℝ × (Fin n → ℝ)) :=
  (innerSL ℝ p.1).comp (primalProjW n) + ∑ i : Fin n, C • primalProjXi (H := H) i
/-- Defining formula for `svmPrimalObjDeriv`. -/
theorem svmPrimalObjDeriv_def {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    svmPrimalObjDeriv C p = (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ H (ℝ × (Fin n → ℝ))) +
      ∑ i : Fin n, C • ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ))))) := (rfl)
@[simp, grind =] theorem svmPrimalObjDeriv_apply {n : ℕ} (C : ℝ) (p δ : H × ℝ × (Fin n → ℝ)) :
    svmPrimalObjDeriv C p δ = ⟪p.1, δ.1⟫ + C * ∑ i : Fin n, δ.2.2 i := by
  simp [svmPrimalObjDeriv_def, Finset.mul_sum]
/-- Fréchet derivative functional of `svmPrimalConstraint φ x y k`. -/
def svmPrimalConstraintDeriv {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) :
    (Fin n ⊕ Fin n) → StrongDual ℝ (H × ℝ × (Fin n → ℝ))
  | Sum.inl i => -primalProjXi (H := H) i -
      y i • ((innerSL ℝ (φ (x i))).comp (primalProjW n) + primalProjB (H := H) n)
  | Sum.inr i => -primalProjXi (H := H) i
/-- Defining formula for `svmPrimalConstraintDeriv`. -/
theorem svmPrimalConstraintDeriv_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ)
    (k : Fin n ⊕ Fin n) : svmPrimalConstraintDeriv φ x y k = match k with
      | Sum.inl i => -((ContinuousLinearMap.proj i).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ))))) -
          y i • ((innerSL ℝ (φ (x i))).comp (ContinuousLinearMap.fst ℝ H (ℝ × (Fin n → ℝ))) +
            (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ))))
      | Sum.inr i => -((ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ H (ℝ × (Fin n → ℝ))))) := by cases k <;> rfl
@[simp, grind =] theorem svmPrimalConstraintDeriv_inl_apply {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (i : Fin n) (δ : H × ℝ × (Fin n → ℝ)) :
    svmPrimalConstraintDeriv φ x y (Sum.inl i) δ = -δ.2.2 i - y i * (⟪φ (x i), δ.1⟫ + δ.2.1) := by
  simp [svmPrimalConstraintDeriv_def]; ring
@[simp, grind =] theorem svmPrimalConstraintDeriv_inr_apply {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (i : Fin n) (δ : H × ℝ × (Fin n → ℝ)) :
    svmPrimalConstraintDeriv φ x y (Sum.inr i) δ = -δ.2.2 i := by
  simp [svmPrimalConstraintDeriv_def]
private lemma hasFDerivWithinAt_svmPrimalObj {n : ℕ} (C : ℝ) (p : H × ℝ × (Fin n → ℝ)) :
    HasFDerivWithinAt (svmPrimalObj C) (svmPrimalObjDeriv C p) univ p := by
  have hnsq := (((primalProjW (H := H) n).hasFDerivAt (x := p)).norm_sq).const_smul (1 / 2 : ℝ)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    ((primalProjXi (H := H) i).hasFDerivAt (x := p)).const_smul C
  have htot := hnsq.add hsum
  have hderiv_eq : (1 / 2 : ℝ) • (2 • (innerSL ℝ ((primalProjW n) p)).comp (primalProjW n)) +
      (∑ i : Fin n, C • primalProjXi (H := H) i) = svmPrimalObjDeriv C p :=
    ContinuousLinearMap.ext fun δ ↦ by
      simp [svmPrimalObjDeriv_apply, two_smul, Finset.mul_sum]; ring
  rw [hderiv_eq] at htot
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).hasFDerivWithinAt
  simp [svmPrimalObj_def, Finset.mul_sum]
private lemma hasFDerivWithinAt_svmPrimalConstraint {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (p : H × ℝ × (Fin n → ℝ)) (k : Fin n ⊕ Fin n) :
    HasFDerivWithinAt (svmPrimalConstraint φ x y k) (svmPrimalConstraintDeriv φ x y k) univ p := by
  cases k with
  | inl i =>
    let L := svmPrimalConstraintDeriv φ x y (Sum.inl i)
    have htot := (hasFDerivAt_const (1 : ℝ) p).add (L.hasFDerivAt (x := p)); rw [zero_add] at htot
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).hasFDerivWithinAt
    change 1 - q.2.2 i - y i * (⟪q.1, φ (x i)⟫ + q.2.1) = 1 + L q
    simp only [L, svmPrimalConstraintDeriv_inl_apply, real_inner_comm (φ (x i)) q.1]; ring
  | inr i => exact (svmPrimalConstraintDeriv φ x y (Sum.inr i)).hasFDerivAt.hasFDerivWithinAt
/-- **KKT optimality equivalence** via `TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn`. -/
theorem svmPrimal_isMinOn_iff_exists_isKKTPairOn {n : ℕ} (φ : E → H) (x : Fin n → E)
    (y : Fin n → ℝ) (C : ℝ) (pBar : H × ℝ × (Fin n → ℝ)) :
    (pBar ∈ svmPrimalFeasible φ x y ∧ IsMinOn (svmPrimalObj C) (svmPrimalFeasible φ x y) pBar) ↔
      ∃ lamBar : Fin n ⊕ Fin n → ℝ,
        TauCeti.IsKKTPairOn univ (svmPrimalObj C) (svmPrimalConstraint φ x y)
          (svmPrimalObjDeriv C pBar) (svmPrimalConstraintDeriv φ x y) pBar lamBar := by
  rw [svmPrimalFeasible_eq_ineqFeasibleSet]
  exact TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn convex_univ (convexOn_svmPrimalObj C)
    (convexOn_svmPrimalConstraint φ x y) (hasFDerivWithinAt_svmPrimalObj C pBar)
    (hasFDerivWithinAt_svmPrimalConstraint φ x y pBar)
    (hasSlaterCondition_svmPrimalConstraint φ x y)
/-- **Soft-margin SVM primal–dual KKT and strong duality theorem**: at any optimal primal solution
$(w^*, b^*, \xi^*)$ for $y_i \in \{-1, +1\}$, KKT multipliers $(\alpha^*, \mu^*)$ form a Lagrangian
saddle point, solve `svmDualStd`, recover $w^* = \sum_i \alpha_i^* y_i \phi(x_i)$, satisfy
complementarity and support-vector bias recovery, and achieve zero duality gap. -/
theorem svmPrimal_kkt_duality {n : ℕ} (φ : E → H) (x : Fin n → E) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (C : ℝ) {wStar : H} {bStar : ℝ} {ξStar : Fin n → ℝ}
    (hfeas : (wStar, bStar, ξStar) ∈ svmPrimalFeasible φ x y)
    (hmin : IsMinOn (svmPrimalObj C) (svmPrimalFeasible φ x y) (wStar, bStar, ξStar)) :
    ∃ αStar μStar : Fin n → ℝ,
      TauCeti.IsLagrangianSaddleOn univ (svmPrimalObj C) (svmPrimalConstraint φ x y)
        (wStar, bStar, ξStar) (Sum.elim αStar μStar) ∧ αStar ∈ svmDualFeasible y C ∧
      (∀ i, 0 ≤ μStar i ∧ αStar i + μStar i = C) ∧
      IsMaxOn (svmDualStd φ x y) (svmDualFeasible y C) αStar ∧
      wStar = ∑ i : Fin n, (αStar i * y i) • φ (x i) ∧
      (∀ i, αStar i * (1 - ξStar i - y i * (⟪wStar, φ (x i)⟫ + bStar)) = 0) ∧
      (∀ i, μStar i * ξStar i = 0) ∧ (∀ i, 0 < αStar i → αStar i < C →
        ξStar i = 0 ∧ y i * svmDecisionScore φ x y αStar bStar (x i) = 1 ∧
          bStar = y i - ∑ j : Fin n, αStar j * y j * featureKernel φ (x i) (x j)) ∧
      svmDualStd φ x y αStar = svmPrimalObj C (wStar, bStar, ξStar) := by
  obtain ⟨lamBar, hkkt⟩ :=
    (svmPrimal_isMinOn_iff_exists_isKKTPairOn φ x y C (wStar, bStar, ξStar)).1 ⟨hfeas, hmin⟩
  have hsad := (TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn convex_univ (convexOn_svmPrimalObj C)
    (convexOn_svmPrimalConstraint φ x y) (hasFDerivWithinAt_svmPrimalObj C (wStar, bStar, ξStar))
    (hasFDerivWithinAt_svmPrimalConstraint φ x y (wStar, bStar, ξStar))).2 hkkt
  obtain ⟨_, _, _, hlam_nn, hcompl, hstat_ineq⟩ := TauCeti.isKKTPairOn_iff.1 hkkt
  set αStar : Fin n → ℝ := fun i ↦ lamBar (Sum.inl i)
  set μStar : Fin n → ℝ := fun i ↦ lamBar (Sum.inr i)
  have hlam_eq : Sum.elim αStar μStar = lamBar := by ext k; cases k <;> rfl
  set L : StrongDual ℝ (H × ℝ × (Fin n → ℝ)) := svmPrimalObjDeriv C (wStar, bStar, ξStar) +
    ∑ k : Fin n ⊕ Fin n, lamBar k • svmPrimalConstraintDeriv φ x y k
  have hstat (δ : H × ℝ × (Fin n → ℝ)) : L δ = 0 := by
    have h₁ : 0 ≤ L δ := by simpa using hstat_ineq ((wStar, bStar, ξStar) + δ) (mem_univ _)
    have h₂ : 0 ≤ L (-δ) := by
      have hm := hstat_ineq ((wStar, bStar, ξStar) - δ) (mem_univ _)
      rwa [sub_sub_cancel_left] at hm
    rw [map_neg] at h₂; linarith
  have hL_eval (δ : H × ℝ × (Fin n → ℝ)) : L δ = ⟪wStar, δ.1⟫ + C * (∑ i : Fin n, δ.2.2 i) +
      (∑ i : Fin n, αStar i * (-δ.2.2 i - y i * (⟪φ (x i), δ.1⟫ + δ.2.1))) +
      ∑ i : Fin n, μStar i * (-δ.2.2 i) := by
    simp only [L, add_apply, FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type, smul_apply,
      smul_eq_mul, svmPrimalObjDeriv_apply, svmPrimalConstraintDeriv_inl_apply,
      svmPrimalConstraintDeriv_inr_apply, αStar, μStar, add_assoc]
  have hw_eq : wStar = ∑ i : Fin n, (αStar i * y i) • φ (x i) := by
    set wA : H := ∑ i : Fin n, (αStar i * y i) • φ (x i)
    have hv (v : H) : ⟪wStar - wA, v⟫ = 0 := by
      have h0 := hstat (v, 0, 0); rw [hL_eval] at h0
      simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero, neg_zero, zero_sub] at h0
      have hinner_v : (∑ i : Fin n, αStar i * -(y i * ⟪φ (x i), v⟫)) = -⟪wA, v⟫ := by
        rw [sum_inner, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
      rw [hinner_v] at h0; rw [inner_sub_left]; linarith
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (hv (wStar - wA)))
  have hbal : ∑ i : Fin n, αStar i * y i = 0 := by
    have h0 := hstat (0, 1, 0); rw [hL_eval] at h0
    simp only [inner_zero_right, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero,
      zero_add, neg_zero, zero_sub, mul_one] at h0
    have hsum_eq : (∑ i : Fin n, αStar i * -y i) = -(∑ i : Fin n, αStar i * y i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hbox (i : Fin n) : 0 ≤ μStar i ∧ αStar i + μStar i = C := by
    refine ⟨hlam_nn (Sum.inr i), ?_⟩; let δξ : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
    have h0 := hstat (0, 0, δξ); rw [hL_eval] at h0
    have hs₀ : (∑ j : Fin n, δξ j) = 1 := by simp [δξ]
    have hs₁ : (∑ j : Fin n, αStar j * (-δξ j - y j * (⟪φ (x j), (0 : H)⟫ + 0))) = -αStar i := by
      simp [δξ]
    have hs₂ : (∑ j : Fin n, μStar j * (-δξ j)) = -μStar i := by simp [δξ]
    rw [inner_zero_right, zero_add, hs₀, mul_one, hs₁, hs₂] at h0; linarith
  have hα_feas : αStar ∈ svmDualFeasible y C :=
    ⟨hbal, fun i ↦ ⟨hlam_nn (Sum.inl i), by linarith [(hbox i).1, (hbox i).2]⟩⟩
  have hcompl_α (i : Fin n) :
      αStar i * (1 - ξStar i - y i * (⟪wStar, φ (x i)⟫ + bStar)) = 0 := by
    simpa [αStar, svmPrimalConstraint_inl] using hcompl (Sum.inl i)
  have hcompl_μ (i : Fin n) : μStar i * ξStar i = 0 := by
    have hc := hcompl (Sum.inr i)
    simp only [svmPrimalConstraint_inr, mul_neg, neg_eq_zero] at hc; exact hc
  have hgap0 : svmDualStd φ x y αStar = svmPrimalObj C (wStar, bStar, ξStar) := by
    have hgap := svmPrimalObj_sub_svmDualStd_eq φ x y C wStar bStar ξStar αStar hbal
    have hnorm0 : (1 / 2 : ℝ) * ‖wStar - ∑ i : Fin n, (αStar i * y i) • φ (x i)‖ ^ 2 = 0 := by
      rw [hw_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hs₁ : (∑ i : Fin n, (C - αStar i) * ξStar i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [show C - αStar i = μStar i by linarith [(hbox i).2]]; exact hcompl_μ i
    have hs₂ : (∑ i : Fin n, αStar i * (y i * (⟪wStar, φ (x i)⟫ + bStar) - (1 - ξStar i))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by linarith [hcompl_α i]
    linarith
  have hdual_max : IsMaxOn (svmDualStd φ x y) (svmDualFeasible y C) αStar :=
    isMaxOn_iff.2 fun α hα ↦ by rw [hgap0]; exact svmDualStd_le_svmPrimalObj hα hfeas
  refine ⟨αStar, μStar, hlam_eq.symm ▸ hsad, hα_feas, hbox, hdual_max, hw_eq, hcompl_α, hcompl_μ,
    fun i hα_pos hα_lt ↦ ?_, hgap0⟩
  have hμ_pos : 0 < μStar i := by linarith [(hbox i).2]
  have hξ_zero : ξStar i = 0 := (mul_eq_zero.1 (hcompl_μ i)).resolve_left hμ_pos.ne'
  have hact : 1 - ξStar i - y i * (⟪wStar, φ (x i)⟫ + bStar) = 0 :=
    (mul_eq_zero.1 (hcompl_α i)).resolve_left hα_pos.ne'
  have hscore_eq : ⟪wStar, φ (x i)⟫ + bStar = svmDecisionScore φ x y αStar bStar (x i) := by
    rw [svmDecisionScore_eq_inner, hw_eq]
  rw [hξ_zero, sub_zero, hscore_eq] at hact
  have hunit : y i * svmDecisionScore φ x y αStar bStar (x i) = 1 := by linarith
  refine ⟨hξ_zero, hunit, ?_⟩
  have hy_sq : y i * y i = 1 := by rcases hy i with hyi | hyi <;> simp [hyi]
  have hmul : y i * (y i * svmDecisionScore φ x y αStar bStar (x i)) = y i := by rw [hunit, mul_one]
  rw [← mul_assoc, hy_sq, one_mul, svmDecisionScore_def] at hmul; linarith
/-- **Erratum 1 counterexample**: on `EuclideanSpace ℝ (Fin 1)` with
$n = 3$, $\phi = \mathrm{id}$, $\mathcal{C} = 10 > 0$, $x = (1, 2, -1)$, $y = (1, 1, -1)$,
`svmDualPrinted` attains $3 / 4 > 1 / 2 = \min \mathrm{svmPrimalObj}$ at $\alpha^* = (3/4, 0, 3/4)$
and no bias $b \in \mathbb{R}$ makes both support vectors satisfy $y_i\,\mathrm{score}(x_i) = 1$. -/
theorem erratum_svm_dual_printed_mismatch :
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![e₁, (2 : ℝ) • e₁, -e₁]
    let y : Fin 3 → ℝ := ![1, 1, -1]; let αStar : Fin 3 → ℝ := ![3 / 4, 0, 3 / 4]
    (∀ i, y i = 1 ∨ y i = -1) ∧ (e₁, (0 : ℝ), (0 : Fin 3 → ℝ)) ∈ svmPrimalFeasible id x y ∧
      IsMinOn (svmPrimalObj 10) (svmPrimalFeasible id x y) (e₁, 0, 0) ∧
      svmPrimalObj 10 (e₁, (0 : ℝ), (0 : Fin 3 → ℝ)) = 1 / 2 ∧ αStar ∈ svmDualFeasible y 10 ∧
      svmDualPrinted id x y αStar = 3 / 4 ∧
      svmPrimalObj 10 (e₁, (0 : ℝ), (0 : Fin 3 → ℝ)) < svmDualPrinted id x y αStar ∧
      (∀ α ∈ svmDualFeasible y 10,
        svmDualPrinted id x y α ≤ 3 / 4 ∧ (svmDualPrinted id x y α = 3 / 4 ↔ α = αStar)) ∧
      (0 < αStar 0 ∧ αStar 0 < 10) ∧ (0 < αStar 2 ∧ αStar 2 < 10) ∧
      (∀ b : ℝ, y 0 * svmDecisionScore id x y αStar b (x 0) +
        y 2 * svmDecisionScore id x y αStar b (x 2) = 3) ∧
      ¬ ∃ b : ℝ, y 0 * svmDecisionScore id x y αStar b (x 0) = 1 ∧
        y 2 * svmDecisionScore id x y αStar b (x 2) = 1 := by
  dsimp only; set e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  set x : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![e₁, (2 : ℝ) • e₁, -e₁]
  set y : Fin 3 → ℝ := ![1, 1, -1]; set αStar : Fin 3 → ℝ := ![3 / 4, 0, 3 / 4]
  have he₁_inner : ⟪e₁, e₁⟫ = 1 := by rw [PiLp.inner_apply]; simp [e₁]
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₁_inner]
  have hx_smul (i : Fin 3) : x i = (![1, 2, -1] i : ℝ) • e₁ := by fin_cases i <;> simp [x]
  have hx_inner (i j : Fin 3) :
      featureKernel id (x i) (x j) = (![1, 2, -1] i : ℝ) * (![1, 2, -1] j : ℝ) := by
    rw [featureKernel_def, id_eq, id_eq, hx_smul i, hx_smul j, real_inner_smul_left,
      real_inner_smul_right, he₁_inner, mul_one]
  have hy_bin : ∀ i : Fin 3, y i = 1 ∨ y i = -1 := fun i ↦ by fin_cases i <;> simp [y]
  have hp_feas : (e₁, (0 : ℝ), (0 : Fin 3 → ℝ)) ∈ svmPrimalFeasible id x y := by
    refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_⟩
    simp only [id_eq, Pi.zero_apply, sub_zero, add_zero, hx_smul i, real_inner_smul_right,
      he₁_inner, mul_one]; fin_cases i <;> norm_num [y]
  have hp_val : svmPrimalObj 10 (e₁, (0 : ℝ), (0 : Fin 3 → ℝ)) = 1 / 2 := by
    simp [svmPrimalObj_mk, he₁_norm]
  have hαStd_feas : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ svmDualFeasible y 10 := by
    refine ⟨by simp [Fin.sum_univ_three, y], fun i ↦ ?_⟩; fin_cases i <;> norm_num
  have hαStd_val : svmDualStd id x y ![1 / 2, 0, 1 / 2] = 1 / 2 := by
    simp only [svmDualStd_def, Fin.sum_univ_three, hx_inner]; norm_num [y]
  have hp_min : IsMinOn (svmPrimalObj 10) (svmPrimalFeasible id x y) (e₁, 0, 0) :=
    isMinOn_iff.2 fun p hp ↦ by
      rw [hp_val, ← hαStd_val]; exact svmDualStd_le_svmPrimalObj hαStd_feas hp
  have hprinted_eval (α : Fin 3 → ℝ) :
      svmDualPrinted id x y α = (α 0 + α 1 + α 2) - (1 / 3) * (α 0 + 2 * α 1 + α 2) ^ 2 := by
    simp only [svmDualPrinted_def, Fin.sum_univ_three, hx_inner, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hαStar_feas : αStar ∈ svmDualFeasible y 10 := by
    refine ⟨by simp [Fin.sum_univ_three, αStar, y], fun i ↦ ?_⟩; fin_cases i <;> norm_num [αStar]
  have hαStar_val : svmDualPrinted id x y αStar = 3 / 4 := by rw [hprinted_eval]; norm_num [αStar]
  have hprinted_max : ∀ α ∈ svmDualFeasible y 10,
      svmDualPrinted id x y α ≤ 3 / 4 ∧ (svmDualPrinted id x y α = 3 / 4 ↔ α = αStar) := by
    intro α hα
    have hbal : α 2 = α 0 + α 1 := by
      have hb := hα.1
      simp only [Fin.sum_univ_three, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hb; linarith
    have hα₁_nn : 0 ≤ α 1 := (hα.2 1).1
    have hdecomp : svmDualPrinted id x y α =
        3 / 4 - (1 / 3) * (2 * α 0 + 3 * α 1 - 3 / 2) ^ 2 - α 1 := by
      rw [hprinted_eval, hbal]; ring
    have hsq_nn : 0 ≤ (1 / 3 : ℝ) * (2 * α 0 + 3 * α 1 - 3 / 2) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h_eq ↦ by rw [h_eq, hαStar_val]⟩⟩
    have hα₁_zero : α 1 = 0 := by linarith
    have hlin_zero : 2 * α 0 + 3 * α 1 - 3 / 2 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hα₀ : α 0 = 3 / 4 := by linarith
    have hα₂ : α 2 = 3 / 4 := by linarith
    ext i; fin_cases i <;> simp [αStar, hα₀, hα₁_zero, hα₂]
  have hscore_sum (b : ℝ) : y 0 * svmDecisionScore id x y αStar b (x 0) +
      y 2 * svmDecisionScore id x y αStar b (x 2) = 3 := by
    have hs₀ : svmDecisionScore id x y αStar b (x 0) = 3 / 2 + b := by
      simp only [svmDecisionScore_def, Fin.sum_univ_three, hx_inner, αStar, y]; norm_num
    have hs₂ : svmDecisionScore id x y αStar b (x 2) = -(3 / 2) + b := by
      simp only [svmDecisionScore_def, Fin.sum_univ_three, hx_inner, αStar, y]; norm_num
    rw [hs₀, hs₂]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val]; ring
  refine ⟨hy_bin, hp_feas, hp_min, hp_val, hαStar_feas, hαStar_val, by linarith, hprinted_max,
    by norm_num [αStar], by norm_num [αStar], hscore_sum, ?_⟩
  rintro ⟨b, hb₀, hb₂⟩; linarith [hscore_sum b]
private lemma svmDualPrinted_eq_scale {n : ℕ} (hn : 1 ≤ n) (φ : E → H) (x : Fin n → E)
    (y α : Fin n → ℝ) :
    svmDualPrinted φ x y α = ((n : ℝ) / 2) * svmDualStd φ x y ((2 / (n : ℝ)) • α) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); rw [svmDualPrinted_def, svmDualStd_def]
  have hsum₁ : (∑ i : Fin n, ((2 / (n : ℝ)) • α) i) = (2 / (n : ℝ)) * ∑ i : Fin n, α i := by
    rw [Finset.mul_sum]; rfl
  have hsum₂ : (∑ i : Fin n, ∑ j : Fin n,
      ((2 / (n : ℝ)) • α) i * ((2 / (n : ℝ)) • α) j * y i * y j * featureKernel φ (x i) (x j)) =
      (4 / (n : ℝ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n, α i * α j * y i * y j * featureKernel φ (x i) (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hn_ne]; ring
  rw [hsum₁, hsum₂]; field_simp [hn_ne]; ring
/-- **Rescaled-regularization strong duality theorem** ($n \ge 1$): `svmDualPrinted` is the exact
dual of `svmPrimalRescaledObj C`, with $w^* = \frac{2}{n}\sum_i \alpha_i^* y_i \phi(x_i)$. -/
theorem svmPrimalRescaled_duality {n : ℕ} (hn : 1 ≤ n) (φ : E → H) (x : Fin n → E)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (C : ℝ) {wStar : H} {bStar : ℝ}
    {ξStar : Fin n → ℝ} (hfeas : (wStar, bStar, ξStar) ∈ svmPrimalFeasible φ x y)
    (hmin : IsMinOn (svmPrimalRescaledObj C) (svmPrimalFeasible φ x y) (wStar, bStar, ξStar)) :
    (∀ α ∈ svmDualFeasible y C, ∀ p ∈ svmPrimalFeasible φ x y,
      svmDualPrinted φ x y α ≤ svmPrimalRescaledObj C p) ∧
    ∃ αStar : Fin n → ℝ, αStar ∈ svmDualFeasible y C ∧
      IsMaxOn (svmDualPrinted φ x y) (svmDualFeasible y C) αStar ∧
      wStar = (2 / (n : ℝ)) • ∑ i : Fin n, (αStar i * y i) • φ (x i) ∧
      (∀ i, 0 < αStar i → αStar i < C → ξStar i = 0 ∧ y i * (⟪wStar, φ (x i)⟫ + bStar) = 1 ∧
        bStar = y i - (2 / (n : ℝ)) * ∑ j : Fin n, αStar j * y j * featureKernel φ (x i) (x j)) ∧
      svmDualPrinted φ x y αStar = svmPrimalRescaledObj C (wStar, bStar, ξStar) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hscale_pos : 0 < (n : ℝ) / 2 := by linarith
  have hscale_inv_pos : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
  have hweak : ∀ α ∈ svmDualFeasible y C, ∀ p ∈ svmPrimalFeasible φ x y,
      svmDualPrinted φ x y α ≤ svmPrimalRescaledObj C p := fun α hα p hp ↦ by
    rw [svmDualPrinted_eq_scale hn, svmPrimalRescaledObj_eq_scale hn]
    exact mul_le_mul_of_nonneg_left
      (svmDualStd_le_svmPrimalObj (smul_mem_svmDualFeasible hscale_inv_pos.le hα) hp) hscale_pos.le
  have hmin_std : IsMinOn (svmPrimalObj ((2 / (n : ℝ)) * C)) (svmPrimalFeasible φ x y)
      (wStar, bStar, ξStar) := isMinOn_iff.2 fun p hp ↦ by
    have hle : svmPrimalRescaledObj C (wStar, bStar, ξStar) ≤ svmPrimalRescaledObj C p := hmin hp
    rw [svmPrimalRescaledObj_eq_scale hn, svmPrimalRescaledObj_eq_scale hn] at hle
    exact le_of_mul_le_mul_left hle hscale_pos
  obtain ⟨α', μ', _, hα'_feas, _, _, hw_eq, _, _, hsupp', hgap'⟩ :=
    svmPrimal_kkt_duality φ x hy ((2 / (n : ℝ)) * C) hfeas hmin_std
  set αStar : Fin n → ℝ := ((n : ℝ) / 2) • α'
  have hα'_inv : (2 / (n : ℝ)) • αStar = α' := by
    ext i; simp only [αStar, Pi.smul_apply, smul_eq_mul]; field_simp [hn_ne]
  have hαStar_feas : αStar ∈ svmDualFeasible y C := by
    have hc_eq : ((n : ℝ) / 2) * ((2 / (n : ℝ)) * C) = C := by field_simp [hn_ne]
    exact hc_eq ▸ smul_mem_svmDualFeasible hscale_pos.le hα'_feas
  have hgap : svmDualPrinted φ x y αStar = svmPrimalRescaledObj C (wStar, bStar, ξStar) := by
    rw [svmDualPrinted_eq_scale hn, hα'_inv, hgap', svmPrimalRescaledObj_eq_scale hn]
  have hmax : IsMaxOn (svmDualPrinted φ x y) (svmDualFeasible y C) αStar :=
    isMaxOn_iff.2 fun α hα ↦ by rw [hgap]; exact hweak α hα (wStar, bStar, ξStar) hfeas
  have hw_rescaled : wStar = (2 / (n : ℝ)) • ∑ i : Fin n, (αStar i * y i) • φ (x i) := by
    rw [hw_eq, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; simp only [αStar, Pi.smul_apply, smul_eq_mul]; field_simp [hn_ne]
  refine ⟨hweak, αStar, hαStar_feas, hmax, hw_rescaled, fun i hpos hlt ↦ ?_, hgap⟩
  have hpos' : 0 < α' i := by have h1 : αStar i = ((n : ℝ) / 2) * α' i := rfl; nlinarith
  have hlt' : α' i < (2 / (n : ℝ)) * C := by
    have h1 := mul_lt_mul_of_pos_left hlt hscale_inv_pos
    have h2 : (2 / (n : ℝ)) * αStar i = α' i := congrFun hα'_inv i; linarith
  obtain ⟨hξ₀, hunit', hb'⟩ := hsupp' i hpos' hlt'
  rw [svmDecisionScore_eq_inner, ← hw_eq] at hunit'; refine ⟨hξ₀, hunit', ?_⟩
  rw [hb', Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (2 / (n : ℝ)) * αStar j = α' j := congrFun hα'_inv j
  calc α' j * y j * featureKernel φ (x i) (x j)
      = ((2 / (n : ℝ)) * αStar j) * y j * featureKernel φ (x i) (x j) := by rw [hj]
    _ = 2 / (n : ℝ) * (αStar j * y j * featureKernel φ (x i) (x j)) := by ring
end SoftMarginSVM

section LinearNetworkAndHingeLoss
variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Single-layer linear network affine score $w^T x + b = \langle w, x\rangle + b$. -/
def linearNetworkScore (w : H) (b : ℝ) (x : H) : ℝ := ⟪w, x⟫ + b
/-- Defining formula for `linearNetworkScore`. -/
theorem linearNetworkScore_def (w : H) (b : ℝ) (x : H) : linearNetworkScore w b x = ⟪w, x⟫ + b :=
  (rfl)
@[simp, grind =] theorem linearNetworkScore_zero_left (b : ℝ) (x : H) :
    linearNetworkScore (0 : H) b x = b := by simp [linearNetworkScore_def]
/-- Binary sign classifier taking values in $\{-1, +1\}$. -/
def signBinary (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1
/-- Defining formula for `signBinary`. -/
theorem signBinary_def (s : ℝ) : signBinary s = if 0 ≤ s then 1 else -1 := (rfl)
@[simp, grind =] theorem signBinary_of_nonneg {s : ℝ} (hs : 0 ≤ s) : signBinary s = 1 := by
  simp [signBinary_def, hs]
@[simp, grind =] theorem signBinary_of_neg {s : ℝ} (hs : s < 0) : signBinary s = -1 := by
  simp [signBinary_def, not_le.2 hs]
/-- `signBinary` always takes values in $\{-1, +1\}$. -/
theorem signBinary_eq_one_or_neg_one (s : ℝ) : signBinary s = 1 ∨ signBinary s = -1 := by
  by_cases hs : 0 ≤ s
  · exact Or.inl (signBinary_of_nonneg hs)
  · exact Or.inr (signBinary_of_neg (not_le.1 hs))
/-- Binary `{0, 1}` prediction map sending $(-\infty, 0)$ to $0$ and $[0, \infty)$ to $1$. -/
def binaryZeroOne (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0
/-- Defining formula for `binaryZeroOne`. -/
theorem binaryZeroOne_def (s : ℝ) : binaryZeroOne s = if 0 ≤ s then 1 else 0 := (rfl)
@[simp, grind =] theorem binaryZeroOne_of_nonneg {s : ℝ} (hs : 0 ≤ s) : binaryZeroOne s = 1 := by
  simp [binaryZeroOne_def, hs]
@[simp, grind =] theorem binaryZeroOne_of_neg {s : ℝ} (hs : s < 0) : binaryZeroOne s = 0 := by
  simp [binaryZeroOne_def, not_le.2 hs]
/-- Affine equivalence `u ↦ 2 * u - 1` identifying `{0, 1}` labels with `{-1, +1}` labels. -/
def binaryLabelEquiv : ℝ ≃ ℝ where
  toFun u := 2 * u - 1
  invFun v := (v + 1) / 2
  left_inv u := by ring
  right_inv v := by ring
@[simp, grind =] theorem binaryLabelEquiv_apply (u : ℝ) : binaryLabelEquiv u = 2 * u - 1 := (rfl)
@[simp, grind =] theorem binaryLabelEquiv_symm_apply (v : ℝ) :
    binaryLabelEquiv.symm v = (v + 1) / 2 := (rfl)
/-- `binaryLabelEquiv` intertwines `binaryZeroOne` (`{0, 1}`) with `signBinary` (`{-1, +1}`). -/
theorem binaryLabelEquiv_binaryZeroOne (s : ℝ) :
    binaryLabelEquiv (binaryZeroOne s) = signBinary s := by
  by_cases hs : 0 ≤ s
  · simp [binaryZeroOne_of_nonneg hs, signBinary_of_nonneg hs]; norm_num
  · have hlt : s < 0 := not_le.1 hs; simp [binaryZeroOne_of_neg hlt, signBinary_of_neg hlt]
/-- Strict positive margin implies exact `signBinary` recovery of $y \in \{-1, +1\}$. -/
theorem signBinary_eq_of_pos_margin {y s : ℝ} (hy : y = 1 ∨ y = -1) (hpos : 0 < y * s) :
    signBinary s = y := by
  rcases hy with rfl | rfl
  · exact signBinary_of_nonneg (by linarith)
  · exact signBinary_of_neg (by linarith)
/-- Printed Hinge loss $\frac{1}{N}\sum_{i=1}^N \max(0, y_i(\langle w, x_i\rangle + b))$. -/
def printedHingeLoss {N : ℕ} (w : H) (b : ℝ) (x : Fin N → H) (y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (y i * (⟪w, x i⟫ + b))
/-- Defining formula for `printedHingeLoss`. -/
theorem printedHingeLoss_def {N : ℕ} (w : H) (b : ℝ) (x : Fin N → H) (y : Fin N → ℝ) :
    printedHingeLoss w b x y = (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (y i * (⟪w, x i⟫ + b)) := (rfl)
@[simp, grind =] theorem printedHingeLoss_zero_params {N : ℕ} (x : Fin N → H) (y : Fin N → ℝ) :
    printedHingeLoss (0 : H) 0 x y = 0 := by simp [printedHingeLoss_def]
/-- Standard (repaired) empirical Hinge loss $\frac{1}{N}\sum_{i=1}^N \max(0, 1 - y_i s_i)$. -/
def hingeLoss {N : ℕ} (w : H) (b : ℝ) (x : Fin N → H) (y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (1 - y i * (⟪w, x i⟫ + b))
/-- Defining formula for `hingeLoss`. -/
theorem hingeLoss_def {N : ℕ} (w : H) (b : ℝ) (x : Fin N → H) (y : Fin N → ℝ) :
    hingeLoss w b x y = (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (1 - y i * (⟪w, x i⟫ + b)) := (rfl)
@[simp, grind =] theorem hingeLoss_zero_samples (w : H) (b : ℝ) (x : Fin 0 → H) (y : Fin 0 → ℝ) :
    hingeLoss w b x y = 0 := by simp [hingeLoss_def]
/-- **Erratum 2 counterexample (line 306)**: `printedHingeLoss` attains $0$ at $(0, 0)$ on every
dataset, and on $x = (1, -1), y = (1, -1)$ gives loss $0$ to $(-e_1, 0)$ and $1 > 0$ to $(e_1,
0)$. -/
theorem erratum_printed_hinge_loss :
    (∀ {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
        (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      0 ≤ printedHingeLoss w b x y ∧ printedHingeLoss 0 0 x y = 0) ∧
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₁, -e₁]; let y : Fin 2 → ℝ := ![1, -1]
    (∀ i, y i = 1 ∨ y i = -1) ∧ (∀ i, signBinary (linearNetworkScore (-e₁) 0 (x i)) = -y i ∧
        signBinary (linearNetworkScore (-e₁) 0 (x i)) ≠ y i) ∧
      printedHingeLoss (-e₁) 0 x y = 0 ∧ hingeLoss (-e₁) 0 x y = 2 ∧
      (∀ i, y i * linearNetworkScore e₁ 0 (x i) = 1 ∧
        signBinary (linearNetworkScore e₁ 0 (x i)) = y i) ∧
      hingeLoss e₁ 0 x y = 0 ∧ printedHingeLoss e₁ 0 x y = 1 := by
  refine ⟨fun {N d} x y w b ↦ ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _), printedHingeLoss_zero_params x y⟩, ?_⟩
  dsimp only; set e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  set x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₁, -e₁]; set y : Fin 2 → ℝ := ![1, -1]
  have he₁_inner : ⟪e₁, e₁⟫ = 1 := by rw [PiLp.inner_apply]; simp [e₁]
  have hx_eq (i : Fin 2) : x i = y i • e₁ := by fin_cases i <;> simp [x, y]
  have hs_neg (i : Fin 2) : linearNetworkScore (-e₁) 0 (x i) = -y i := by
    rw [linearNetworkScore_def, hx_eq i, inner_neg_left, real_inner_smul_right, he₁_inner,
      mul_one, add_zero]
  have hs_pos (i : Fin 2) : linearNetworkScore e₁ 0 (x i) = y i := by
    rw [linearNetworkScore_def, hx_eq i, real_inner_smul_right, he₁_inner, mul_one, add_zero]
  refine ⟨fun i ↦ by fin_cases i <;> simp [y],
    fun i ↦ by rw [hs_neg i]; fin_cases i <;> norm_num [y, signBinary_def], by
      simp only [printedHingeLoss_def, Fin.sum_univ_two, hx_eq, inner_neg_left,
        real_inner_smul_right, he₁_inner]; norm_num [y],
    by
      simp only [hingeLoss_def, Fin.sum_univ_two, hx_eq, inner_neg_left,
        real_inner_smul_right, he₁_inner]; norm_num [y],
    fun i ↦ by rw [hs_pos i]; fin_cases i <;> norm_num [y, signBinary_def], by
      simp only [hingeLoss_def, Fin.sum_univ_two, hx_eq, real_inner_smul_right, he₁_inner]
      norm_num [y],
    by
      simp only [printedHingeLoss_def, Fin.sum_univ_two, hx_eq, real_inner_smul_right, he₁_inner]
      norm_num [y]⟩
/-- Nonnegativity of the repaired Hinge loss `hingeLoss`. -/
theorem hingeLoss_nonneg {N : ℕ} (w : H) (b : ℝ) (x : Fin N → H) (y : Fin N → ℝ) :
    0 ≤ hingeLoss w b x y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
/-- Joint convexity of $(w, b) \mapsto \mathrm{hingeLoss}(w, b, x, y)$ on $H \times \mathbb{R}$. -/
theorem convexOn_hingeLoss {N : ℕ} (x : Fin N → H) (y : Fin N → ℝ) :
    ConvexOn ℝ (univ : Set (H × ℝ)) (fun q ↦ hingeLoss q.1 q.2 x y) := by
  refine ⟨convex_univ, ?_⟩; rintro ⟨w₁, b₁⟩ _ ⟨w₂, b₂⟩ _ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, hingeLoss_def, smul_eq_mul]
  have hsum : (∑ i : Fin N, max 0 (1 - y i * (⟪a • w₁ + b • w₂, x i⟫ + (a * b₁ + b * b₂)))) ≤
      a * (∑ i : Fin N, max 0 (1 - y i * (⟪w₁, x i⟫ + b₁))) +
        b * (∑ i : Fin N, max 0 (1 - y i * (⟪w₂, x i⟫ + b₂))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have haff : 1 - y i * (⟪a • w₁ + b • w₂, x i⟫ + (a * b₁ + b * b₂)) =
        a * (1 - y i * (⟪w₁, x i⟫ + b₁)) + b * (1 - y i * (⟪w₂, x i⟫ + b₂)) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc 1 - y i * (a * ⟪w₁, x i⟫ + b * ⟪w₂, x i⟫ + (a * b₁ + b * b₂))
          = (a + b) - y i * (a * ⟪w₁, x i⟫ + b * ⟪w₂, x i⟫ + (a * b₁ + b * b₂)) := by rw [hab]
        _ = a * (1 - y i * (⟪w₁, x i⟫ + b₁)) + b * (1 - y i * (⟪w₂, x i⟫ + b₂)) := by ring
    rw [haff]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg N))).trans_eq (by ring)
/-- For $N \ge 1$, `hingeLoss w b x y = 0` iff $\forall i, 1 \le y_i(\langle w, x_i\rangle + b)$. -/
theorem hingeLoss_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (w : H) (b : ℝ) (x : Fin N → H)
    (y : Fin N → ℝ) : hingeLoss w b x y = 0 ↔ ∀ i : Fin N, 1 ≤ y i * (⟪w, x i⟫ + b) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hingeLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hN_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ le_max_left 0 _]
  refine ⟨fun hall i ↦ ?_, fun hall i _ ↦ max_eq_left (by linarith [hall i])⟩
  have hi := hall i (Finset.mem_univ i)
  have hle : 1 - y i * (⟪w, x i⟫ + b) ≤ 0 := by rw [← hi]; exact le_max_right 0 _
  linarith
/-- The Hinge kink `t ↦ max 0 t` is not differentiable at `0` (matching line 308). -/
theorem not_differentiableAt_max_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max 0 t) 0 := by
  intro hd; have hderiv := hd.hasDerivAt
  have hright : HasDerivWithinAt (fun t : ℝ ↦ max 0 t) 1 (Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr (fun _ ht ↦ max_eq_right ht) (by simp)
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ max 0 t) 0 (Iic 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
      (fun _ ht ↦ max_eq_left ht) (by simp)
  linarith [uniqueDiffWithinAt_Ici (0 : ℝ) |>.eq_deriv _ hderiv.hasDerivWithinAt hright,
    uniqueDiffWithinAt_Iic (0 : ℝ) |>.eq_deriv _ hderiv.hasDerivWithinAt hleft]
/-- The margin Hinge profile `z ↦ max 0 (1 - z)` is not differentiable at unit margin `z = 1`. -/
theorem not_differentiableAt_hinge : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ max 0 (1 - z)) 1 := by
  intro hd
  have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ (1 : ℝ) - t) 0 :=
    (differentiableAt_const (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ max 0 (1 - (1 - t))) 0 :=
    DifferentiableAt.comp (x := (0 : ℝ)) (g := fun z : ℝ ↦ max 0 (1 - z))
      (f := fun t : ℝ ↦ (1 : ℝ) - t) (by simpa using hd) hsub
  have heq : (fun t : ℝ ↦ max 0 (1 - (1 - t))) = fun t : ℝ ↦ max 0 t := by ext t; ring_nf
  rw [heq] at hcomp; exact not_differentiableAt_max_zero hcomp
/-- Unconstrained Hinge-regularized SVM objective
$\frac{1}{2}\|w\|^2 + \mathcal{C}\sum_{i=1}^n \max(0, 1 - y_i(\langle w, \phi(x_i)\rangle + b))$. -/
def svmHingeRegObj {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (C : ℝ) (q : H × ℝ) : ℝ :=
  (1 / 2) * ‖q.1‖ ^ 2 + C * ∑ i : Fin n, max 0 (1 - y i * (⟪q.1, φ (x i)⟫ + q.2))
/-- Defining formula for `svmHingeRegObj`. -/
theorem svmHingeRegObj_def {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) (C : ℝ) (q : H × ℝ) :
    svmHingeRegObj φ x y C q =
      (1 / 2) * ‖q.1‖ ^ 2 + C * ∑ i : Fin n, max 0 (1 - y i * (⟪q.1, φ (x i)⟫ + q.2)) := (rfl)
@[simp, grind =] theorem svmHingeRegObj_mk {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ)
    (C : ℝ) (w : H) (b : ℝ) : svmHingeRegObj φ x y C (w, b) =
      (1 / 2) * ‖w‖ ^ 2 + C * ∑ i : Fin n, max 0 (1 - y i * (⟪w, φ (x i)⟫ + b)) := (rfl)
/-- For $\phi = \mathrm{id}$ and $N \ge 1$, `svmHingeRegObj id x y C (w, b)` equals
$\frac{1}{2}\|w\|^2 + (\mathcal{C} N)\,\mathrm{hingeLoss}(w, b, x, y)$. -/
theorem svmHingeRegObj_id_eq_add_hingeLoss {N : ℕ} (hN : 1 ≤ N) (x : Fin N → H) (y : Fin N → ℝ)
    (C : ℝ) (w : H) (b : ℝ) :
    svmHingeRegObj id x y C (w, b) = (1 / 2) * ‖w‖ ^ 2 + (C * N) * hingeLoss w b x y := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [svmHingeRegObj_mk, hingeLoss_def]; simp only [id_eq]; field_simp [hN_ne]
/-- **Hinge–SVM primal infimum equivalence** ($0 \le \mathcal{C}$): minimizing `svmHingeRegObj` over
$(w, b)$ equals the infimum of `svmPrimalObj C` over `svmPrimalFeasible φ x y`. -/
theorem hingeReg_eq_svmPrimalInf {n : ℕ} (φ : E → H) (x : Fin n → E) (y : Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    sInf (range (svmHingeRegObj φ x y C)) = sInf (svmPrimalObj C '' svmPrimalFeasible φ x y) := by
  let ξMin (q : H × ℝ) : Fin n → ℝ := fun i ↦ max 0 (1 - y i * (⟪q.1, φ (x i)⟫ + q.2))
  have hξ_feas (q : H × ℝ) : (q.1, q.2, ξMin q) ∈ svmPrimalFeasible φ x y :=
    ⟨fun i ↦ le_max_left 0 _, fun i ↦ by
      have hle : 1 - y i * (⟪q.1, φ (x i)⟫ + q.2) ≤ ξMin q i := le_max_right 0 _; linarith⟩
  have hξ_eq (q : H × ℝ) : svmPrimalObj C (q.1, q.2, ξMin q) = svmHingeRegObj φ x y C q := rfl
  have hdom_le {p : H × ℝ × (Fin n → ℝ)} (hp : p ∈ svmPrimalFeasible φ x y) :
      svmHingeRegObj φ x y C (p.1, p.2.1) ≤ svmPrimalObj C p := by
    rw [svmHingeRegObj_mk, svmPrimalObj_def]
    have hsum : (∑ i : Fin n, max 0 (1 - y i * (⟪p.1, φ (x i)⟫ + p.2.1))) ≤ ∑ i : Fin n, p.2.2 i :=
      Finset.sum_le_sum fun i _ ↦ max_le (hp.1 i) (by linarith [hp.2 i])
    linarith [mul_le_mul_of_nonneg_left hsum hC]
  have hrange_bdd : BddBelow (range (svmHingeRegObj φ x y C)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; rw [← hξ_eq q]; exact svmPrimalObj_nonneg_of_feasible hC (hξ_feas q)⟩
  have hfeas_bdd : BddBelow (svmPrimalObj C '' svmPrimalFeasible φ x y) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact svmPrimalObj_nonneg_of_feasible hC hp⟩
  refine le_antisymm (le_csInf ⟨_, ⟨((0 : H), (0 : ℝ), ξMin 0), hξ_feas 0, rfl⟩⟩ ?_)
    (le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_)
  · rintro _ ⟨p, hp, rfl⟩; exact (csInf_le hrange_bdd ⟨(p.1, p.2.1), rfl⟩).trans (hdom_le hp)
  · rintro _ ⟨q, rfl⟩; rw [← hξ_eq q]; exact csInf_le hfeas_bdd ⟨(q.1, q.2, ξMin q), hξ_feas q, rfl⟩
/-- **Base-10 logarithmic monotonicity and 1D linear threshold preservation**: `Real.logb 10` is
strictly increasing on $(0, \infty)$, preserves 1D `signBinary` threshold classification, and maps
any finite strictly threshold-separated positive sample ($n \ge 1$) to a zero-`hingeLoss` linearly
separable dataset on `EuclideanSpace ℝ (Fin 1)`. -/
theorem log10_order_preserving : let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    StrictMonoOn (Real.logb 10) (Ioi 0) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b → (Real.logb 10 a < Real.logb 10 b ↔ a < b)) ∧
      (∀ {s τ : ℝ}, 0 < s → 0 < τ →
        signBinary (linearNetworkScore e₁ (-Real.logb 10 τ) (Real.logb 10 s • e₁)) =
          signBinary (linearNetworkScore e₁ (-τ) (s • e₁))) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {s : Fin n → ℝ} {y : Fin n → ℝ} {τ : ℝ},
        0 < τ → (∀ i, 0 < s i) → (∀ i, y i = 1 ∨ y i = -1) → (∀ i, 0 < y i * (s i - τ)) →
        ∃ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
          hingeLoss w b (fun i ↦ Real.logb 10 (s i) • e₁) y = 0 ∧
            (w, b, (0 : Fin n → ℝ)) ∈
              svmPrimalFeasible id (fun i ↦ Real.logb 10 (s i) • e₁) y := by
  dsimp only; set e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have h10 : (1 : ℝ) < 10 := by norm_num
  have he₁_inner : ⟪e₁, e₁⟫ = 1 := by rw [PiLp.inner_apply]; simp [e₁]
  have hlt_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Real.logb 10 a < Real.logb 10 b ↔ a < b := Real.logb_lt_logb_iff h10 ha hb
  have hle_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Real.logb 10 a ≤ Real.logb 10 b ↔ a ≤ b := Real.logb_le_logb h10 ha hb
  refine ⟨Real.strictMonoOn_logb h10, fun ha hb ↦ hlt_iff ha hb, fun {s τ} hs hτ ↦ ?_,
    fun {n} hn {s y τ} hτ hs hy hsep ↦ ?_⟩
  · have hscore_log : linearNetworkScore e₁ (-Real.logb 10 τ) (Real.logb 10 s • e₁) =
        Real.logb 10 s - Real.logb 10 τ := by
      rw [linearNetworkScore_def, real_inner_smul_right, he₁_inner, mul_one, sub_eq_add_neg]
    have hscore_raw : linearNetworkScore e₁ (-τ) (s • e₁) = s - τ := by
      rw [linearNetworkScore_def, real_inner_smul_right, he₁_inner, mul_one, sub_eq_add_neg]
    rw [hscore_log, hscore_raw]; by_cases hle : τ ≤ s
    · rw [signBinary_of_nonneg (sub_nonneg.2 ((hle_iff hτ hs).2 hle)),
        signBinary_of_nonneg (sub_nonneg.2 hle)]
    · have hlt : s < τ := not_le.1 hle
      rw [signBinary_of_neg (sub_neg.2 ((hlt_iff hs hτ).2 hlt)), signBinary_of_neg (sub_neg.2 hlt)]
  · have hlog_sep (i : Fin n) : 0 < y i * (Real.logb 10 (s i) - Real.logb 10 τ) := by
      have hi := hsep i; rcases hy i with hyi | hyi
      · rw [hyi, one_mul] at hi ⊢; exact sub_pos.2 ((hlt_iff hτ (hs i)).2 (sub_pos.1 hi))
      · rw [hyi, neg_one_mul] at hi ⊢
        exact neg_pos.2 (sub_neg.2 ((hlt_iff (hs i) hτ).2 (sub_neg.1 (neg_pos.1 hi))))
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
    set m : ℝ := Finset.univ.inf' huniv_ne fun i ↦ y i * (Real.logb 10 (s i) - Real.logb 10 τ)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff huniv_ne).2 fun i _ ↦ hlog_sep i
    have hm_le (i : Fin n) : m ≤ y i * (Real.logb 10 (s i) - Real.logb 10 τ) :=
      Finset.inf'_le _ (Finset.mem_univ i)
    set w : EuclideanSpace ℝ (Fin 1) := m⁻¹ • e₁; set b : ℝ := -(m⁻¹ * Real.logb 10 τ)
    have hmargin (i : Fin n) : 1 ≤ y i * (⟪w, Real.logb 10 (s i) • e₁⟫ + b) := by
      have hcalc : y i * (⟪w, Real.logb 10 (s i) • e₁⟫ + b) =
          m⁻¹ * (y i * (Real.logb 10 (s i) - Real.logb 10 τ)) := by
        simp only [w, b, real_inner_smul_left, real_inner_smul_right, he₁_inner, mul_one]; ring
      rw [hcalc]
      calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
        _ ≤ m⁻¹ * (y i * (Real.logb 10 (s i) - Real.logb 10 τ)) :=
          mul_le_mul_of_nonneg_left (hm_le i) (inv_nonneg.2 hm_pos.le)
    exact ⟨w, b, (hingeLoss_eq_zero_iff hn w b _ y).2 hmargin,
      fun _ ↦ le_rfl, fun i ↦ by simpa using hmargin i⟩
end LinearNetworkAndHingeLoss
end Papers.arxiv_2407_18831
end
end
