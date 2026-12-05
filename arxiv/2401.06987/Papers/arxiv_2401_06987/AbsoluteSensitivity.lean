module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Yuki Sughiyama, Tetsuya
   J. Kobayashi, "Cramer-Rao bound and absolute sensitivity in chemical reaction networks",
   arXiv:2401.06987 (v1), https://arxiv.org/abs/2401.06987v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Absolute Sensitivity in Chemical Reaction Networks

This module formalizes the foundational notation, chemical reaction network (CRN) dynamics,
conserved quantities, stoichiometric polytopes, classical and absolute sensitivities, basis
independence, trace and rank identities, orthogonal decomposition of concentration space, and the
core definitions for quasi-thermostatic chemical reaction networks from Sections 1–4 of
Loutchko, Sughiyama, and Kobayashi, *Cramer-Rao bound and absolute sensitivity in chemical
reaction networks* (`arXiv:2401.06987v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06987.vecExp`, `Papers.arxiv_2401_06987.vecLog`,
  `Papers.arxiv_2401_06987.hadamard`: componentwise exponential, logarithm, and Hadamard product
  on $\mathbb{R}^n$.
* `Papers.arxiv_2401_06987.diagX`, `Papers.arxiv_2401_06987.diagInvX`: diagonal matrices
  $\mathrm{diag}(x)$ and $\mathrm{diag}(1/x)$.
* `Papers.arxiv_2401_06987.stdInner`, `Papers.arxiv_2401_06987.weightedInner`,
  `Papers.arxiv_2401_06987.invXInner`, `Papers.arxiv_2401_06987.invXNormSq`: standard
  Euclidean bilinear product $\langle x, y \rangle$, matrix-weighted bilinear product
  $\langle x, y \rangle_g$, and $\mathrm{diag}(1/x)$-weighted product
  $\langle v, w \rangle_{1/x}$ and squared norm $\|v\|_{1/x}^2$.
* `Papers.arxiv_2401_06987.jacobianMatrix`: Jacobian matrix $D_x f$ of a map
  $f : \mathbb{R}^m \to \mathbb{R}^n$.
* `Papers.arxiv_2401_06987.ReactionNetwork`, `Papers.arxiv_2401_06987.concentrationSpace`,
  `Papers.arxiv_2401_06987.crnVectorField`, `Papers.arxiv_2401_06987.steadyStateManifold`:
  stoichiometric coefficients, positive concentration space $X = \mathbb{R}^n_{>0}$, deterministic
  reaction dynamics $S j(x)$, and steady state locus $\mathcal{V}^{ss}$.
* `Papers.arxiv_2401_06987.kerST`, `Papers.arxiv_2401_06987.imS`,
  `Papers.arxiv_2401_06987.IsConservationBasisMatrix`,
  `Papers.arxiv_2401_06987.conservedQuantities`,
  `Papers.arxiv_2401_06987.stoichiometricPolytope`,
  `Papers.arxiv_2401_06987.conservedParameterSpace`,
  `Papers.arxiv_2401_06987.sensitivityMatrix`: conservation subspace $\mathrm{Ker}[S^T]$,
  stoichiometric subspace $\mathrm{Im}[S]$, basis matrix $U$, conserved quantities $\eta = U^T x$,
  stoichiometric polytopes $P(\eta)$, open parameter space $H = U^T X$, and classical sensitivity
  matrix $\chi = D_\eta \beta$.
* `Papers.arxiv_2401_06987.absCrossSensitivity`, `Papers.arxiv_2401_06987.absSensitivity`,
  `Papers.arxiv_2401_06987.absSensitivityMatrix`,
  `Papers.arxiv_2401_06987.absSensitivityVec`: absolute cross-sensitivities
  $\alpha_{i \to j}$, diagonal absolute sensitivities $\alpha_i$, and matrix $A$ of absolute
  sensitivities ($A_{ij} = \alpha_{j \to i}$).
* `Papers.arxiv_2401_06987.absSensitivityMatrix_basis_independent`,
  `Papers.arxiv_2401_06987.absSensitivityMatrixAt_basis_independent`,
  `Papers.arxiv_2401_06987.trace_absSensitivityMatrix_eq_dim`,
  `Papers.arxiv_2401_06987.sum_absSensitivity_eq_finrank_kerST`: basis independence and trace
  identity $\mathrm{Tr}[A] = \sum_{i=1}^n \alpha_i = q = \dim \mathrm{Ker}[S^T]$.
* `Papers.arxiv_2401_06987.quasiThermostaticManifold`,
  `Papers.arxiv_2401_06987.expParam`, `Papers.arxiv_2401_06987.fisherInverseMatrix`,
  `Papers.arxiv_2401_06987.gEta`,
  `Papers.arxiv_2401_06987.quasiThermostaticSensitivityMatrix`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivityMatrix`,
  `Papers.arxiv_2401_06987.covMatrix`, `Papers.arxiv_2401_06987.tangentSubspace`,
  `Papers.arxiv_2401_06987.projTangent`, `Papers.arxiv_2401_06987.optimalCovId`: core objects
  for quasi-thermostatic CRNs and the multivariate Cramer-Rao bound.

## Source correspondence

* Section 1, Mathematical notation (lines 183–195): `vecExp`, `vecLog`, `hadamard`, `diagX`,
  `diagInvX`, `stdInner`, `weightedInner`, `invXInner`, `invXNormSq`, `jacobianMatrix`.
* Section 2.1, General notions (`\label{sec:CRN}`, lines 276–301): `ReactionNetwork`,
  `ReactionNetwork.stoichMatrix`, `concentrationSpace`, `nonnegConcentrationSpace`,
  `crnVectorField`, `steadyStateManifold`.
* Section 2.2, Conserved quantities and sensitivity (`\label{sec:sensitivity}`, lines 302–338):
  `kerST`, `imS`, `stdInner_crnVectorField_eq_zero`,
  `hasDerivAt_stdInner_trajectory_eq_zero`, `IsConservationBasisMatrix`, `conservedQuantities`,
  `stoichiometricPolytope`, `posStoichiometricPolytope`, `conservedParameterSpace`,
  `isOpen_conservedParameterSpace`, `sensitivityMatrix`.
* Section 3, Absolute sensitivity (`\label{sec:abs_sens}`, lines 339–470):
  * Eq.: `hasFDerivAt_section_perturbation`,
    `sensitivityMatrix_mulVec_single_perturbation`.
  * Definition 1: `absCrossSensitivity`, `absCrossSensitivityAt`,
    `absSensitivity`, `absSensitivityAt`, `absSensitivityMatrix`, `absSensitivityMatrixAt`,
    `absSensitivityVec`, `absSensitivityVecAt`.
  * Remark 1: `absSensitivityMatrix_eq_mul_transpose`,
    `absSensitivityMatrixAt_eq_mul_transpose`.
  * Remark 2: `transpose_mul_sensitivityMatrix_eq_one`,
    `mulVec_injective_of_transpose_mul_eq_one`, `absSensitivityMatrix_mul_self`,
    `unique_tangent_vector_of_transpose_mul_eq_one`, `absSensitivityMatrix_mulVec_single`.
  * Theorem 1 and Summary Theorem* (line 218):
    `absSensitivityMatrix_basis_independent`, `absSensitivityMatrixAt_basis_independent`,
    `trace_absSensitivityMatrix_eq_sum`, `trace_absSensitivityMatrix_eq_dim`,
    `sum_absSensitivity_eq_finrank_kerST`.
  * Remark 3: `mem_kerST_iff_forall_imS_stdInner_eq_zero`,
    `mem_imS_iff_forall_kerST_stdInner_eq_zero`, `kerST_inf_imS_eq_bot`, `kerST_sup_imS_eq_top`,
    `ker_transpose_eq_imS`, `tangent_vector_mem_range_and_sub_single_mem_imS_iff`.
* Section 4, Core definitions:
  `quasiThermostaticManifold`, `expParam`, `fisherInverseMatrix`, `gEta`,
  `quasiThermostaticSensitivityMatrix`, `quasiThermostaticAbsSensitivityMatrix`,
  `quasiThermostaticAbsCrossSensitivity`, `quasiThermostaticAbsSensitivity`, `covMatrix`,
  `tangentSubspace`, `projTangent`, `optimalCovId`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06987

open Matrix BigOperators

/-! ### Section 1: Mathematical Notation -/

/-- Componentwise exponential $\exp(x) = (\exp x_1, \dots, \exp x_n)^T$ on $\mathbb{R}^n$. -/
noncomputable def vecExp {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.exp (x i)

theorem vecExp_def {n : ℕ} (x : Fin n → ℝ) : vecExp x = fun i ↦ Real.exp (x i) := by rfl

@[simp] theorem vecExp_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecExp x i = Real.exp (x i) := by rfl

/-- Componentwise natural logarithm $\log(x) = (\log x_1, \dots, \log x_n)^T$ on $\mathbb{R}^n$. -/
noncomputable def vecLog {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.log (x i)

theorem vecLog_def {n : ℕ} (x : Fin n → ℝ) : vecLog x = fun i ↦ Real.log (x i) := by rfl

@[simp] theorem vecLog_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecLog x i = Real.log (x i) := by rfl

@[simp] theorem vecLog_vecExp {n : ℕ} (x : Fin n → ℝ) : vecLog (vecExp x) = x := by
  ext i; simp [Real.log_exp]

theorem vecExp_vecLog {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : vecExp (vecLog x) = x := by
  ext i; exact Real.exp_log (hx i)

@[simp] theorem vecExp_zero {n : ℕ} : vecExp (0 : Fin n → ℝ) = 1 := by ext i; simp
@[simp] theorem vecLog_one {n : ℕ} : vecLog (1 : Fin n → ℝ) = 0 := by ext i; simp
theorem vecExp_pos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : 0 < vecExp x i := Real.exp_pos (x i)

/-- The Hadamard (componentwise) product $x \circ y = (x_1 y_1, \dots, x_n y_n)^T$ on
$\mathbb{R}^n$. -/
def hadamard {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i * y i

theorem hadamard_def {n : ℕ} (x y : Fin n → ℝ) : hadamard x y = fun i ↦ x i * y i := by rfl

@[simp] theorem hadamard_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    hadamard x y i = x i * y i := by rfl

theorem hadamard_eq_mul {n : ℕ} (x y : Fin n → ℝ) : hadamard x y = x * y := by rfl

theorem hadamard_comm {n : ℕ} (x y : Fin n → ℝ) : hadamard x y = hadamard y x := by
  ext i; exact mul_comm (x i) (y i)

theorem hadamard_assoc {n : ℕ} (x y z : Fin n → ℝ) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext i; exact mul_assoc (x i) (y i) (z i)

@[simp] theorem hadamard_one_left {n : ℕ} (x : Fin n → ℝ) : hadamard 1 x = x := by ext i; simp
@[simp] theorem hadamard_one_right {n : ℕ} (x : Fin n → ℝ) : hadamard x 1 = x := by ext i; simp
@[simp] theorem hadamard_zero_left {n : ℕ} (x : Fin n → ℝ) : hadamard 0 x = 0 := by ext i; simp
@[simp] theorem hadamard_zero_right {n : ℕ} (x : Fin n → ℝ) : hadamard x 0 = 0 := by ext i; simp

theorem vecExp_add {n : ℕ} (x y : Fin n → ℝ) :
    vecExp (x + y) = fun i ↦ vecExp x i * vecExp y i := by
  ext i; exact Real.exp_add (x i) (y i)

theorem vecExp_add_eq_hadamard {n : ℕ} (x y : Fin n → ℝ) :
    vecExp (x + y) = hadamard (vecExp x) (vecExp y) := by
  ext i; exact Real.exp_add (x i) (y i)

theorem vecLog_hadamard {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    vecLog (hadamard x y) = vecLog x + vecLog y := by
  ext i; exact Real.log_mul (hx i).ne' (hy i).ne'

/-- The diagonal matrix $\mathrm{diag}(x)$ associated with $x \in \mathbb{R}^n$. -/
def diagX {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal x

theorem diagX_def {n : ℕ} (x : Fin n → ℝ) : diagX x = Matrix.diagonal x := by rfl

@[simp] theorem diagX_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    diagX x i j = if i = j then x i else 0 := by rfl

/-- The diagonal matrix $\mathrm{diag}(1/x)$ with diagonal entries $1 / x_i$. -/
noncomputable def diagInvX {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (x i)⁻¹)

theorem diagInvX_def {n : ℕ} (x : Fin n → ℝ) :
    diagInvX x = Matrix.diagonal (fun i ↦ (x i)⁻¹) := by rfl

@[simp] theorem diagInvX_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    diagInvX x i j = if i = j then (x i)⁻¹ else 0 := by rfl

@[simp] theorem diagX_transpose {n : ℕ} (x : Fin n → ℝ) : (diagX x)ᵀ = diagX x :=
  Matrix.diagonal_transpose x

@[simp] theorem diagInvX_transpose {n : ℕ} (x : Fin n → ℝ) : (diagInvX x)ᵀ = diagInvX x :=
  Matrix.diagonal_transpose (fun i ↦ (x i)⁻¹)

theorem diagX_mul_diagInvX {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0) :
    diagX x * diagInvX x = 1 := by
  rw [diagX_def, diagInvX_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hx i)

theorem diagInvX_mul_diagX {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0) :
    diagInvX x * diagX x = 1 := by
  rw [diagX_def, diagInvX_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (hx i)

@[simp] theorem diagX_mulVec {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    (diagX x).mulVec v i = x i * v i := by simp [diagX_def, Matrix.mulVec_diagonal]

@[simp] theorem diagInvX_mulVec {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    (diagInvX x).mulVec v i = (x i)⁻¹ * v i := by simp [diagInvX_def, Matrix.mulVec_diagonal]

theorem diagX_mulVec_eq_hadamard {n : ℕ} (x v : Fin n → ℝ) :
    (diagX x).mulVec v = hadamard x v := by ext i; simp

/-- The standard Euclidean bilinear product $\langle x, y \rangle = x^T y = \sum_{i=1}^n x_i y_i$
on $\mathbb{R}^n$. -/
def stdInner {n : ℕ} (x y : Fin n → ℝ) : ℝ := dotProduct x y

theorem stdInner_def {n : ℕ} (x y : Fin n → ℝ) : stdInner x y = dotProduct x y := by rfl
theorem stdInner_eq_sum {n : ℕ} (x y : Fin n → ℝ) :
    stdInner x y = ∑ i : Fin n, x i * y i := by rfl
theorem stdInner_comm {n : ℕ} (x y : Fin n → ℝ) : stdInner x y = stdInner y x :=
  dotProduct_comm x y

@[simp] theorem stdInner_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    stdInner (x + y) z = stdInner x z + stdInner y z := add_dotProduct x y z
@[simp] theorem stdInner_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    stdInner x (y + z) = stdInner x y + stdInner x z := dotProduct_add x y z
@[simp] theorem stdInner_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    stdInner (c • x) y = c * stdInner x y := smul_dotProduct c x y
@[simp] theorem stdInner_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    stdInner x (c • y) = c * stdInner x y := dotProduct_smul c x y
@[simp] theorem stdInner_zero_left {n : ℕ} (x : Fin n → ℝ) : stdInner 0 x = 0 := zero_dotProduct x
@[simp] theorem stdInner_zero_right {n : ℕ} (x : Fin n → ℝ) : stdInner x 0 = 0 := dotProduct_zero x
@[simp] theorem stdInner_neg_left {n : ℕ} (x y : Fin n → ℝ) :
    stdInner (-x) y = -stdInner x y := neg_dotProduct x y
@[simp] theorem stdInner_neg_right {n : ℕ} (x y : Fin n → ℝ) :
    stdInner x (-y) = -stdInner x y := dotProduct_neg x y
@[simp] theorem stdInner_sub_left {n : ℕ} (x y z : Fin n → ℝ) :
    stdInner (x - y) z = stdInner x z - stdInner y z := sub_dotProduct x y z
@[simp] theorem stdInner_sub_right {n : ℕ} (x y z : Fin n → ℝ) :
    stdInner x (y - z) = stdInner x y - stdInner x z := dotProduct_sub x y z

theorem stdInner_mulVec {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    stdInner u (A.mulVec v) = stdInner (Aᵀ.mulVec u) v := by
  rw [stdInner_def, stdInner_def, dotProduct_mulVec, ← mulVec_transpose]

theorem stdInner_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ stdInner x x := by
  rw [stdInner_eq_sum]
  exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (x i))

theorem stdInner_self_eq_zero {n : ℕ} {x : Fin n → ℝ} : stdInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    rw [stdInner_eq_sum] at h
    have hsum : ∀ j ∈ Finset.univ, x j * x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp h
    exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
  · rintro rfl; exact stdInner_zero_left 0

/-- The matrix-weighted bilinear product $\langle x, y \rangle_g = x^T g y =
\sum_{i,j=1}^n x_i g_{ij} y_j$ on $\mathbb{R}^n$. -/
def weightedInner {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  dotProduct x (g.mulVec y)

theorem weightedInner_def {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner g x y = dotProduct x (g.mulVec y) := by rfl

theorem weightedInner_eq_sum {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner g x y = ∑ i : Fin n, ∑ j : Fin n, x i * g i j * y j := by
  simp only [weightedInner_def, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem weightedInner_comm {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : gᵀ = g)
    (x y : Fin n → ℝ) :
    weightedInner g x y = weightedInner g y x := by
  rw [weightedInner_def, weightedInner_def, dotProduct_mulVec, dotProduct_comm,
    ← mulVec_transpose, hg]

theorem weightedInner_self_nonneg {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ weightedInner g x x := by
  simpa [weightedInner_def] using hg.dotProduct_mulVec_nonneg x

/-- The $\mathrm{diag}(1/x)$-weighted bilinear product
$\langle v, w \rangle_{1/x} = \sum_{i=1}^n \frac{1}{x_i} v_i w_i$ on $\mathbb{R}^n$. -/
noncomputable def invXInner {n : ℕ} (x v w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i)⁻¹ * v i * w i

theorem invXInner_def {n : ℕ} (x v w : Fin n → ℝ) :
    invXInner x v w = ∑ i : Fin n, (x i)⁻¹ * v i * w i := by rfl

/-- The squared norm $\|v\|_{1/x}^2 = \langle v, v \rangle_{1/x}$ associated with the
$\mathrm{diag}(1/x)$-weighted inner product. -/
noncomputable def invXNormSq {n : ℕ} (x v : Fin n → ℝ) : ℝ := invXInner x v v

theorem invXNormSq_def {n : ℕ} (x v : Fin n → ℝ) : invXNormSq x v = invXInner x v v := by rfl

theorem invXInner_eq_weightedInner_diagInvX {n : ℕ} (x v w : Fin n → ℝ) :
    invXInner x v w = weightedInner (diagInvX x) v w := by
  simp only [invXInner_def, weightedInner_def, dotProduct, diagInvX_mulVec]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); ring

theorem invXInner_comm {n : ℕ} (x v w : Fin n → ℝ) : invXInner x v w = invXInner x w v := by
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); ring

@[simp] theorem invXInner_add_left {n : ℕ} (x u v w : Fin n → ℝ) :
    invXInner x (u + v) w = invXInner x u w + invXInner x v w := by
  simp only [invXInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); ring

@[simp] theorem invXInner_add_right {n : ℕ} (x u v w : Fin n → ℝ) :
    invXInner x u (v + w) = invXInner x u v + invXInner x u w := by
  rw [invXInner_comm x u (v + w), invXInner_add_left, invXInner_comm x v u, invXInner_comm x w u]

@[simp] theorem invXInner_smul_left {n : ℕ} (c : ℝ) (x v w : Fin n → ℝ) :
    invXInner x (c • v) w = c * invXInner x v w := by
  simp only [invXInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); ring

@[simp] theorem invXInner_smul_right {n : ℕ} (c : ℝ) (x v w : Fin n → ℝ) :
    invXInner x v (c • w) = c * invXInner x v w := by
  rw [invXInner_comm x v (c • w), invXInner_smul_left, invXInner_comm x w v]

@[simp] theorem invXInner_zero_left {n : ℕ} (x w : Fin n → ℝ) : invXInner x 0 w = 0 := by
  simp [invXInner_def]

@[simp] theorem invXInner_zero_right {n : ℕ} (x v : Fin n → ℝ) : invXInner x v 0 = 0 := by
  simp [invXInner_def]

@[simp] theorem invXInner_neg_left {n : ℕ} (x v w : Fin n → ℝ) :
    invXInner x (-v) w = -invXInner x v w := by
  have h : (-v : Fin n → ℝ) = (-1 : ℝ) • v := by ext i; simp
  rw [h, invXInner_smul_left, neg_one_mul]

@[simp] theorem invXInner_neg_right {n : ℕ} (x v w : Fin n → ℝ) :
    invXInner x v (-w) = -invXInner x v w := by
  rw [invXInner_comm x v (-w), invXInner_neg_left, invXInner_comm x w v]

@[simp] theorem invXInner_sub_left {n : ℕ} (x u v w : Fin n → ℝ) :
    invXInner x (u - v) w = invXInner x u w - invXInner x v w := by
  rw [sub_eq_add_neg, invXInner_add_left, invXInner_neg_left, sub_eq_add_neg]

@[simp] theorem invXInner_sub_right {n : ℕ} (x u v w : Fin n → ℝ) :
    invXInner x u (v - w) = invXInner x u v - invXInner x u w := by
  rw [sub_eq_add_neg, invXInner_add_right, invXInner_neg_right, sub_eq_add_neg]

theorem invXInner_diagX_left {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0)
    (u w : Fin n → ℝ) :
    invXInner x ((diagX x).mulVec u) w = stdInner u w := by
  simp only [invXInner_def, diagX_mulVec, stdInner_eq_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← mul_assoc, inv_mul_cancel₀ (hx i), one_mul]

theorem invXInner_diagX_right {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0)
    (v u : Fin n → ℝ) :
    invXInner x v ((diagX x).mulVec u) = stdInner v u := by
  rw [invXInner_comm, invXInner_diagX_left hx, stdInner_comm]

theorem invXInner_single_left {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    invXInner x (Pi.single i 1) v = (x i)⁻¹ * v i := by
  rw [invXInner_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem invXInner_single_right {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    invXInner x v (Pi.single i 1) = (x i)⁻¹ * v i := by
  rw [invXInner_comm, invXInner_single_left]

theorem invXNormSq_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    0 ≤ invXNormSq x v := by
  rw [invXNormSq_def, invXInner_def]
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  rw [mul_assoc]
  exact mul_nonneg (inv_nonneg.mpr (hx i).le) (mul_self_nonneg (v i))

theorem invXNormSq_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    invXNormSq x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (x j)⁻¹ * v j * v j := by
      intro j _
      rw [mul_assoc]
      exact mul_nonneg (inv_nonneg.mpr (hx j).le) (mul_self_nonneg (v j))
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    have hinv : (x i)⁻¹ ≠ 0 := inv_ne_zero (hx i).ne'
    rcases mul_eq_zero.mp hsum with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hinv
    · exact h2
  · rintro rfl; exact invXInner_zero_left x 0

/-- Cauchy-Schwarz inequality for the $\mathrm{diag}(1/x)$-weighted inner product on
$\mathbb{R}^n$. -/
theorem sq_invXInner_le_mul_invXNormSq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (v w : Fin n → ℝ) :
    (invXInner x v w) ^ 2 ≤ invXNormSq x v * invXNormSq x w := by
  by_cases hw : invXNormSq x w = 0
  · have hw0 : w = 0 := (invXNormSq_eq_zero_iff hx w).mp hw
    subst hw0; simp [invXNormSq_def]
  · have hw_pos : 0 < invXNormSq x w :=
      lt_of_le_of_ne (invXNormSq_nonneg hx w) (Ne.symm hw)
    have hquad : 0 ≤ invXNormSq x (invXNormSq x w • v - invXInner x v w • w) :=
      invXNormSq_nonneg hx _
    simp only [invXNormSq_def, invXInner_sub_left, invXInner_sub_right,
      invXInner_smul_left, invXInner_smul_right, invXInner_comm x w v] at hquad
    have hfactor :
        invXInner x w w * (invXInner x w w * invXInner x v v -
          invXInner x v w * invXInner x v w) -
          invXInner x v w * (invXInner x w w * invXInner x v w -
            invXInner x v w * invXInner x w w) =
        invXInner x w w * (invXInner x v v * invXInner x w w - (invXInner x v w) ^ 2) := by
      ring
    rw [hfactor] at hquad
    have hsub : 0 ≤ invXInner x v v * invXInner x w w - (invXInner x v w) ^ 2 :=
      nonneg_of_mul_nonneg_right hquad hw_pos
    rw [invXNormSq_def, invXNormSq_def]
    linarith

/-- The Jacobian matrix $D_x f \in \mathbb{R}^{n \times m}$ of a map
$f : \mathbb{R}^m \to \mathbb{R}^n$ at $x \in \mathbb{R}^m$, with entries
$(D_x f)_{ij} = (D_x f(e_j))_i$. -/
noncomputable def jacobianMatrix {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of (fun i j ↦ fderiv ℝ f x (Pi.single j 1) i)

theorem jacobianMatrix_def {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    jacobianMatrix f x = Matrix.of (fun i j ↦ fderiv ℝ f x (Pi.single j 1) i) := by rfl

@[simp] theorem jacobianMatrix_apply {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    jacobianMatrix f x i j = fderiv ℝ f x (Pi.single j 1) i := by rfl

theorem jacobianMatrix_mulVec {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (x v : Fin m → ℝ) :
    (jacobianMatrix f x).mulVec v = fderiv ℝ f x v := by
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, jacobianMatrix_apply, mul_comm]

@[simp] theorem jacobianMatrix_id {n : ℕ} (x : Fin n → ℝ) :
    jacobianMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) x = 1 := by
  ext i j; simp [jacobianMatrix_apply, Matrix.one_apply, Pi.single_apply]

theorem jacobianMatrix_linear {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    jacobianMatrix A.mulVec x = A := by
  have hL : fderiv ℝ A.mulVec x = A.mulVecLin.toContinuousLinearMap :=
    A.mulVecLin.toContinuousLinearMap.hasFDerivAt.fderiv
  ext i j; simp [jacobianMatrix_apply, hL]

theorem jacobianMatrix_comp {m n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ)}
    {g : (Fin m → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f (g x)) :
    jacobianMatrix (f ∘ g) x = jacobianMatrix f (g x) * jacobianMatrix g x := by
  ext i j
  have hcomp : fderiv ℝ (f ∘ g) x = (fderiv ℝ f (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x hf hg
  have hvec :
      fderiv ℝ (f ∘ g) x (Pi.single j 1) =
        (jacobianMatrix f (g x)).mulVec ((jacobianMatrix g x).mulVec (Pi.single j 1)) := by
    rw [jacobianMatrix_mulVec, jacobianMatrix_mulVec, hcomp, ContinuousLinearMap.comp_apply]
  rw [jacobianMatrix_apply, hvec, mulVec_mulVec]
  simp

/-! ### Section 2: Chemical Reaction Networks, Conserved Quantities, and Sensitivity -/

/-- A chemical reaction network (CRN) on $n$ chemical species $X_1, \dots, X_n$ and $r$ reactions
$R_1, \dots, R_r$, specified by nonnegative integer reactant and product stoichiometric coefficient
matrices $S^-, S^+ \in \mathbb{N}^{n \times r}$. -/
structure ReactionNetwork (n r : ℕ) where
  /-- Reactant stoichiometric coefficient matrix $S^-_{ij} \in \mathbb{N}$. -/
  SMinus : Matrix (Fin n) (Fin r) ℕ
  /-- Product stoichiometric coefficient matrix $S^+_{ij} \in \mathbb{N}$. -/
  SPlus : Matrix (Fin n) (Fin r) ℕ

/-- The stoichiometric matrix $S \in \mathbb{R}^{n \times r}$ of a chemical reaction network,
with entries $S_{ij} = S^+_{ij} - S^-_{ij}$. -/
def ReactionNetwork.stoichMatrix {n r : ℕ} (crn : ReactionNetwork n r) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of (fun i j ↦ (crn.SPlus i j : ℝ) - (crn.SMinus i j : ℝ))
theorem ReactionNetwork.stoichMatrix_def {n r : ℕ} (crn : ReactionNetwork n r) :
    crn.stoichMatrix = Matrix.of (fun i j ↦ (crn.SPlus i j : ℝ) - (crn.SMinus i j : ℝ)) := by rfl
@[simp] theorem ReactionNetwork.stoichMatrix_apply {n r : ℕ} (crn : ReactionNetwork n r)
    (i : Fin n) (j : Fin r) :
    crn.stoichMatrix i j = (crn.SPlus i j : ℝ) - (crn.SMinus i j : ℝ) := by rfl

/-- The positive concentration space $X = \mathbb{R}^n_{>0} = \{x \in \mathbb{R}^n \mid
\forall i,\, x_i > 0\}$. -/
def concentrationSpace (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}
theorem concentrationSpace_def (n : ℕ) : concentrationSpace n = {x | ∀ i, 0 < x i} := by rfl
@[simp] theorem mem_concentrationSpace_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ concentrationSpace n ↔ ∀ i, 0 < x i := by rfl
theorem concentrationSpace_nonempty (n : ℕ) : (concentrationSpace n).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- The nonnegative concentration orthant
$\mathbb{R}^n_{\ge 0} = \{x \in \mathbb{R}^n \mid \forall i,\, x_i \ge 0\}$. -/
def nonnegConcentrationSpace (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}
theorem nonnegConcentrationSpace_def (n : ℕ) :
    nonnegConcentrationSpace n = {x | ∀ i, 0 ≤ x i} := by rfl
@[simp] theorem mem_nonnegConcentrationSpace_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegConcentrationSpace n ↔ ∀ i, 0 ≤ x i := by rfl
theorem concentrationSpace_subset_nonnegConcentrationSpace (n : ℕ) :
    concentrationSpace n ⊆ nonnegConcentrationSpace n := fun _ hx i ↦ (hx i).le

theorem isOpen_concentrationSpace (n : ℕ) : IsOpen (concentrationSpace n) := by
  have heq : concentrationSpace n = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [concentrationSpace]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_Ioi.preimage (continuous_apply i))

/-- The deterministic CRN vector field $\frac{\mathrm{d}x}{\mathrm{d}t} = S j(x)$ for
stoichiometric matrix $S$ and reaction flux map $j : \mathbb{R}^n \to \mathbb{R}^r$. -/
def crnVectorField {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (j : (Fin n → ℝ) → (Fin r → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ := S.mulVec (j x)
theorem crnVectorField_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (j : (Fin n → ℝ) → (Fin r → ℝ)) (x : Fin n → ℝ) :
    crnVectorField S j x = S.mulVec (j x) := by rfl

/-- The steady state locus $\mathcal{V}^{ss} = \{x \in X \mid S j(x) = 0\}$ of a chemical reaction
network. -/
def steadyStateManifold {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (j : (Fin n → ℝ) → (Fin r → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ concentrationSpace n | S.mulVec (j x) = 0}
theorem steadyStateManifold_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (j : (Fin n → ℝ) → (Fin r → ℝ)) :
    steadyStateManifold S j = {x ∈ concentrationSpace n | S.mulVec (j x) = 0} := by rfl
@[simp] theorem mem_steadyStateManifold_iff {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {j : (Fin n → ℝ) → (Fin r → ℝ)} {x : Fin n → ℝ} :
    x ∈ steadyStateManifold S j ↔ x ∈ concentrationSpace n ∧ S.mulVec (j x) = 0 := by rfl

/-- The conservation subspace $\mathrm{Ker}[S^T] \subset \mathbb{R}^n$ of left null vectors of the
stoichiometric matrix $S$. -/
def kerST {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker Sᵀ.mulVecLin
theorem kerST_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) :
    kerST S = LinearMap.ker Sᵀ.mulVecLin := by rfl
@[simp] theorem mem_kerST_iff {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ} {u : Fin n → ℝ} :
    u ∈ kerST S ↔ Sᵀ.mulVec u = 0 := by rfl

/-- The stoichiometric subspace $\mathrm{Im}[S] \subset \mathbb{R}^n$ spanned by the columns of the
stoichiometric matrix $S$. -/
def imS {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range S.mulVecLin
theorem imS_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) :
    imS S = LinearMap.range S.mulVecLin := by rfl
@[simp] theorem mem_imS_iff {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ} {v : Fin n → ℝ} :
    v ∈ imS S ↔ ∃ y : Fin r → ℝ, S.mulVec y = v := by rfl

/-- Any vector $u \in \mathrm{Ker}[S^T]$ is orthogonal to the reaction vector field $S j(x)$:
$\langle u, S j(x) \rangle = \langle S^T u, j(x) \rangle = 0$. -/
theorem stdInner_crnVectorField_eq_zero {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {u : Fin n → ℝ} (hu : u ∈ kerST S)
    (j : (Fin n → ℝ) → (Fin r → ℝ)) (x : Fin n → ℝ) :
    stdInner u (crnVectorField S j x) = 0 := by
  rw [crnVectorField_def, stdInner_mulVec, mem_kerST_iff.mp hu, stdInner_zero_left]

/-- For any $u \in \mathrm{Ker}[S^T]$, the linear quantity $\langle u, x(t) \rangle$ has zero time
derivative along any trajectory $x(t)$ satisfying $\frac{\mathrm{d}x}{\mathrm{d}t} = S j(x(t))$. -/
theorem hasDerivAt_stdInner_trajectory_eq_zero {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {u : Fin n → ℝ} (hu : u ∈ kerST S)
    {j : (Fin n → ℝ) → (Fin r → ℝ)} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (crnVectorField S j (x t)) t) :
    HasDerivAt (fun s ↦ stdInner u (x s)) 0 t := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := stdInner u, map_add' := stdInner_add_right u, map_smul' := fun c y ↦ by simp }
  have hF : HasFDerivAt L.toContinuousLinearMap L.toContinuousLinearMap (x t) :=
    L.toContinuousLinearMap.hasFDerivAt
  have hL : HasDerivAt (fun s ↦ L.toContinuousLinearMap (x s))
      (L.toContinuousLinearMap (crnVectorField S j (x t))) t :=
    HasFDerivAt.comp_hasDerivAt t hF hx
  change HasDerivAt (fun s ↦ stdInner u (x s)) (stdInner u (crnVectorField S j (x t))) t at hL
  rwa [stdInner_crnVectorField_eq_zero hu] at hL

/-- Predicate asserting that the columns of $U \in \mathbb{R}^{n \times q}$ form a basis of the
conservation subspace $\mathrm{Ker}[S^T]$. -/
def IsConservationBasisMatrix {n r q : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Prop :=
  LinearMap.ker U.mulVecLin = ⊥ ∧ LinearMap.range U.mulVecLin = kerST S
theorem isConservationBasisMatrix_def {n r q : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    IsConservationBasisMatrix S U ↔
      LinearMap.ker U.mulVecLin = ⊥ ∧ LinearMap.range U.mulVecLin = kerST S := by rfl

theorem isConservationBasisMatrix_iff_cols {n r q : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    IsConservationBasisMatrix S U ↔
      LinearIndependent ℝ U.col ∧ Submodule.span ℝ (Set.range U.col) = kerST S := by
  rw [isConservationBasisMatrix_def, Matrix.range_mulVecLin]
  refine and_congr ?_ Iff.rfl
  rw [LinearMap.ker_eq_bot, linearIndependent_iff_injective_fintypeLinearCombination]
  have hcomb : Fintype.linearCombination ℝ U.col = U.mulVecLin := by
    apply LinearMap.ext; intro v; ext i
    simp [Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm]
  rw [hcomb]

theorem IsConservationBasisMatrix.mulVec_injective {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) : Function.Injective U.mulVec :=
  LinearMap.ker_eq_bot.mp hU.1

theorem IsConservationBasisMatrix.col_mem_kerST {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) (k : Fin q) : (fun i ↦ U i k) ∈ kerST S := by
  rw [← hU.2]; refine ⟨Pi.single k 1, ?_⟩; ext i; simp

theorem IsConservationBasisMatrix.transpose_mul_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) : Sᵀ * U = 0 := by
  ext j k
  have hk : Sᵀ.mulVec (fun i ↦ U i k) = 0 := mem_kerST_iff.mp (hU.col_mem_kerST k)
  exact congr_fun hk j

/-- If $\mathrm{Ker}[U] = \{0\}$, then $U^T U \in \mathbb{R}^{q \times q}$ has trivial kernel. -/
theorem ker_transpose_mul_self_eq_bot {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hker : LinearMap.ker U.mulVecLin = ⊥) :
    LinearMap.ker (Uᵀ * U).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  have hdot : stdInner (U.mulVec w) (U.mulVec w) = 0 := by
    rw [stdInner_mulVec, mulVec_mulVec]
    change stdInner ((Uᵀ * U).mulVecLin w) w = 0
    rw [LinearMap.mem_ker.mp hw, stdInner_zero_left]
  exact (Submodule.eq_bot_iff _).mp hker w (stdInner_self_eq_zero.mp hdot)

/-- If $\mathrm{Ker}[U] = \{0\}$, then $U^T : \mathbb{R}^n \to \mathbb{R}^q$ is surjective. -/
theorem transpose_mulVec_surjective_of_ker_eq_bot {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hker : LinearMap.ker U.mulVecLin = ⊥) : Function.Surjective Uᵀ.mulVec := by
  have hinj : Function.Injective (Uᵀ * U).mulVecLin :=
    LinearMap.ker_eq_bot.mp (ker_transpose_mul_self_eq_bot hker)
  intro η
  rcases (LinearMap.injective_iff_surjective.mp hinj) η with ⟨w, hw⟩
  exact ⟨U.mulVec w, by rw [mulVec_mulVec]; exact hw⟩

theorem IsConservationBasisMatrix.transpose_mulVec_surjective {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) : Function.Surjective Uᵀ.mulVec :=
  transpose_mulVec_surjective_of_ker_eq_bot hU.1

theorem IsConservationBasisMatrix.finrank_kerST {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) : Module.finrank ℝ (kerST S) = q := by
  rw [← hU.2]
  have hequiv := LinearEquiv.ofInjective U.mulVecLin (LinearMap.ker_eq_bot.mp hU.1)
  rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The vector of linear conserved quantities $\eta = U^T x \in \mathbb{R}^q$ associated with a
concentration vector $x \in \mathbb{R}^n$. -/
def conservedQuantities {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) (x : Fin n → ℝ) : Fin q → ℝ :=
  Uᵀ.mulVec x
theorem conservedQuantities_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) (x : Fin n → ℝ) :
    conservedQuantities U x = Uᵀ.mulVec x := by rfl
@[simp] theorem conservedQuantities_apply {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (x : Fin n → ℝ) (k : Fin q) :
    conservedQuantities U x k = ∑ i : Fin n, U i k * x i := by rfl

/-- The vector of conserved quantities $\eta(t) = U^T x(t)$ has zero time derivative along any
reaction trajectory $x(t)$ when $S^T U = 0$. -/
theorem hasDerivAt_conservedQuantities_trajectory_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hSU : Sᵀ * U = 0) {j : (Fin n → ℝ) → (Fin r → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (crnVectorField S j (x t)) t) :
    HasDerivAt (fun s ↦ conservedQuantities U (x s)) 0 t := by
  have hF : HasFDerivAt Uᵀ.mulVecLin.toContinuousLinearMap
      Uᵀ.mulVecLin.toContinuousLinearMap (x t) :=
    Uᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt
  have hL := HasFDerivAt.comp_hasDerivAt t hF hx
  change HasDerivAt (fun s ↦ conservedQuantities U (x s))
    (Uᵀ.mulVec (S.mulVec (j (x t)))) t at hL
  have hzero : Uᵀ * S = 0 := by
    rw [← transpose_transpose (Uᵀ * S), transpose_mul, transpose_transpose, hSU, transpose_zero]
  rwa [mulVec_mulVec, hzero, zero_mulVec] at hL

/-- The stoichiometric polytope $P(\eta) = \{x \in \mathbb{R}^n_{\ge 0} \mid U^T x = \eta\}$. -/
def stoichiometricPolytope {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (η : Fin q → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ nonnegConcentrationSpace n | conservedQuantities U x = η}
theorem stoichiometricPolytope_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) (η : Fin q → ℝ) :
    stoichiometricPolytope U η =
      {x ∈ nonnegConcentrationSpace n | conservedQuantities U x = η} := by rfl
@[simp] theorem mem_stoichiometricPolytope_iff {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} {x : Fin n → ℝ} :
    x ∈ stoichiometricPolytope U η ↔
      x ∈ nonnegConcentrationSpace n ∧ conservedQuantities U x = η := by rfl

/-- The positive interior of the stoichiometric polytope
$P(\eta) \cap X = \{x \in \mathbb{R}^n_{>0} \mid U^T x = \eta\}$. -/
def posStoichiometricPolytope {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (η : Fin q → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ concentrationSpace n | conservedQuantities U x = η}
theorem posStoichiometricPolytope_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) (η : Fin q → ℝ) :
    posStoichiometricPolytope U η =
      {x ∈ concentrationSpace n | conservedQuantities U x = η} := by rfl
@[simp] theorem mem_posStoichiometricPolytope_iff {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} {x : Fin n → ℝ} :
    x ∈ posStoichiometricPolytope U η ↔
      x ∈ concentrationSpace n ∧ conservedQuantities U x = η := by rfl

theorem posStoichiometricPolytope_eq_inter {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (η : Fin q → ℝ) :
    posStoichiometricPolytope U η = stoichiometricPolytope U η ∩ concentrationSpace n := by
  ext x
  simp only [mem_posStoichiometricPolytope_iff, Set.mem_inter_iff, mem_stoichiometricPolytope_iff]
  exact ⟨fun ⟨hx, hη⟩ ↦ ⟨⟨concentrationSpace_subset_nonnegConcentrationSpace n hx, hη⟩, hx⟩,
    fun ⟨⟨_, hη⟩, hx⟩ ↦ ⟨hx, hη⟩⟩

/-- The space of physically meaningful conserved quantity vectors
$H = U^T X \subset \mathbb{R}^q$. -/
def conservedParameterSpace {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) : Set (Fin q → ℝ) :=
  conservedQuantities U '' concentrationSpace n
theorem conservedParameterSpace_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) :
    conservedParameterSpace U = conservedQuantities U '' concentrationSpace n := by rfl
@[simp] theorem mem_conservedParameterSpace_iff {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} :
    η ∈ conservedParameterSpace U ↔
      ∃ x ∈ concentrationSpace n, conservedQuantities U x = η := by rfl

/-- When $\mathrm{Ker}[U] = \{0\}$, the linear map $U^T : \mathbb{R}^n \to \mathbb{R}^q$ is an open
map. -/
theorem isOpenMap_conservedQuantities {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hker : LinearMap.ker U.mulVecLin = ⊥) : IsOpenMap (conservedQuantities U) := by
  have hinj : Function.Injective (Uᵀ * U).mulVecLin :=
    LinearMap.ker_eq_bot.mp (ker_transpose_mul_self_eq_bot hker)
  let e : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ) :=
    LinearEquiv.ofBijective (Uᵀ * U).mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let R : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ) := U.mulVecLin.comp e.symm.toLinearMap
  have hR : ∀ δ : Fin q → ℝ, Uᵀ.mulVecLin (R δ) = δ := by
    intro δ; change Uᵀ.mulVec (U.mulVec (e.symm δ)) = δ
    rw [mulVec_mulVec]; exact e.apply_symm_apply δ
  intro S hS; rw [isOpen_iff_mem_nhds]; rintro η ⟨x₀, hx₀, rfl⟩
  let g : (Fin q → ℝ) → (Fin n → ℝ) := fun η' ↦ x₀ + R (η' - conservedQuantities U x₀)
  have hg_cont : Continuous g :=
    continuous_const.add
      (R.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const))
  have hg_self : g (conservedQuantities U x₀) = x₀ := by simp [g]
  have hg_sec : ∀ η', conservedQuantities U (g η') = η' := by
    intro η'; change Uᵀ.mulVecLin (x₀ + R (η' - Uᵀ.mulVecLin x₀)) = η'
    rw [map_add, hR, add_sub_cancel]
  have hmem_pre : conservedQuantities U x₀ ∈ g ⁻¹' S := by
    change g (conservedQuantities U x₀) ∈ S; rw [hg_self]; exact hx₀
  refine Filter.mem_of_superset ((hS.preimage hg_cont).mem_nhds hmem_pre) ?_
  intro η' hη'; exact ⟨g η', hη', hg_sec η'⟩

/-- When $\mathrm{Ker}[U] = \{0\}$, the conserved parameter space $H = U^T X$ is an open subset of
$\mathbb{R}^q$. -/
theorem isOpen_conservedParameterSpace {n q : ℕ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hker : LinearMap.ker U.mulVecLin = ⊥) : IsOpen (conservedParameterSpace U) :=
  isOpenMap_conservedQuantities hker (concentrationSpace n) (isOpen_concentrationSpace n)

/-- The fibers $P(\eta) \cap X$ are nonempty if and only if $\eta \in H$, are pairwise disjoint,
and cover the concentration space $X$. -/
theorem posStoichiometricPolytope_nonempty_iff {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (η : Fin q → ℝ) :
    (posStoichiometricPolytope U η).Nonempty ↔ η ∈ conservedParameterSpace U := by rfl

theorem posStoichiometricPolytope_disjoint {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    {η₁ η₂ : Fin q → ℝ} (hne : η₁ ≠ η₂) :
    Disjoint (posStoichiometricPolytope U η₁) (posStoichiometricPolytope U η₂) := by
  rw [Set.disjoint_iff]; rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact hne (h1.symm.trans h2)

theorem iUnion_posStoichiometricPolytope_eq_concentrationSpace {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) :
    (⋃ η ∈ conservedParameterSpace U, posStoichiometricPolytope U η) = concentrationSpace n := by
  ext x
  simp only [Set.mem_iUnion, mem_conservedParameterSpace_iff, mem_posStoichiometricPolytope_iff]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨conservedQuantities U x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩

/-- The classical sensitivity matrix $\chi = D_\eta \beta \in \mathbb{R}^{n \times q}$ of a steady
state parametrization $\beta : \mathbb{R}^q \to \mathbb{R}^n$ at $\eta \in \mathbb{R}^q$, with
entries $\chi_{ij} = \frac{\partial x_i}{\partial \eta_j}$. -/
noncomputable def sensitivityMatrix {n q : ℕ} (β : (Fin q → ℝ) → (Fin n → ℝ))
    (η : Fin q → ℝ) : Matrix (Fin n) (Fin q) ℝ := jacobianMatrix β η
theorem sensitivityMatrix_def {n q : ℕ} (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) :
    sensitivityMatrix β η = jacobianMatrix β η := by rfl
@[simp] theorem sensitivityMatrix_apply {n q : ℕ} (β : (Fin q → ℝ) → (Fin n → ℝ))
    (η : Fin q → ℝ) (i : Fin n) (j : Fin q) :
    sensitivityMatrix β η i j = fderiv ℝ β η (Pi.single j 1) i := by rfl

/-! ### Section 3: Absolute Sensitivity -/

/-- First-order linearization of the adjusted steady state
$\Delta x \mapsto \beta(\eta + U^T \Delta x)$ at $\Delta x = 0$: its Fréchet derivative is
$D_\eta \beta \circ U^T$. -/
theorem hasFDerivAt_section_perturbation {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    {β : (Fin q → ℝ) → (Fin n → ℝ)} {η : Fin q → ℝ} (hβ : DifferentiableAt ℝ β η) :
    HasFDerivAt (fun Δx : Fin n → ℝ ↦ β (η + Uᵀ.mulVec Δx))
      ((fderiv ℝ β η).comp Uᵀ.mulVecLin.toContinuousLinearMap) 0 := by
  have h1 : HasFDerivAt (fun Δx : Fin n → ℝ ↦ η + Uᵀ.mulVec Δx)
      Uᵀ.mulVecLin.toContinuousLinearMap 0 :=
    (Uᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := (0 : Fin n → ℝ))).const_add η
  have h0 : η + Uᵀ.mulVec (0 : Fin n → ℝ) = η := by simp
  have h2 : HasFDerivAt β (fderiv ℝ β η) (η + Uᵀ.mulVec (0 : Fin n → ℝ)) := by
    rw [h0]; exact hβ.hasFDerivAt
  exact h2.comp (0 : Fin n → ℝ) h1

/-- Linear response of chemical $X_j$ to a single-chemical concentration perturbation
$\Delta x = \delta x_i e_i$:
$[D_\eta \beta (U^T (\delta x_i e_i))]_j = \sum_{k=1}^q \chi_{jk} u_{ik} \delta x_i$. -/
theorem sensitivityMatrix_mulVec_single_perturbation {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (β : (Fin q → ℝ) → (Fin n → ℝ))
    (η : Fin q → ℝ) (i j : Fin n) (δx : ℝ) :
    ((sensitivityMatrix β η).mulVec (Uᵀ.mulVec (δx • Pi.single i 1))) j =
      (∑ k : Fin q, sensitivityMatrix β η j k * U i k) * δx := by
  rw [mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm δx]
  congr 1; simp [mulVec, dotProduct, Pi.single_apply]

/-- The absolute cross-sensitivity $\alpha_{i \to j} = \sum_{k=1}^q \chi_{jk} u_{ik}$ of chemical
$X_j$ with respect to chemical $X_i$. -/
def absCrossSensitivity {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) : ℝ := ∑ k : Fin q, χ j k * U i k
theorem absCrossSensitivity_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    absCrossSensitivity U χ i j = ∑ k : Fin q, χ j k * U i k := by rfl

/-- The absolute cross-sensitivity $\alpha_{i \to j}$ of a differentiable steady-state section
$\beta$ at conserved parameter $\eta \in \mathbb{R}^q$. -/
noncomputable def absCrossSensitivityAt {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i j : Fin n) : ℝ :=
  absCrossSensitivity U (sensitivityMatrix β η) i j
theorem absCrossSensitivityAt_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i j : Fin n) :
    absCrossSensitivityAt U β η i j = absCrossSensitivity U (sensitivityMatrix β η) i j := by rfl

/-- The absolute sensitivity $\alpha_i := \alpha_{i \to i} = \sum_{k=1}^q \chi_{ik} u_{ik}$ of
chemical $X_i$. -/
def absSensitivity {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) : ℝ := absCrossSensitivity U χ i i
theorem absSensitivity_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    absSensitivity U χ i = absCrossSensitivity U χ i i := by rfl

/-- The absolute sensitivity $\alpha_i$ of chemical $X_i$ for a steady-state section $\beta$ at
$\eta \in \mathbb{R}^q$. -/
noncomputable def absSensitivityAt {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i : Fin n) : ℝ :=
  absSensitivity U (sensitivityMatrix β η) i
theorem absSensitivityAt_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i : Fin n) :
    absSensitivityAt U β η i = absSensitivity U (sensitivityMatrix β η) i := by rfl

/-- The $n \times n$ matrix $A$ of absolute sensitivities, defined by
$A_{ij} = \alpha_{j \to i}$. -/
def absSensitivityMatrix {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ absCrossSensitivity U χ j i)
theorem absSensitivityMatrix_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) :
    absSensitivityMatrix U χ = Matrix.of (fun i j ↦ absCrossSensitivity U χ j i) := by rfl
@[simp] theorem absSensitivityMatrix_apply {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    absSensitivityMatrix U χ i j = absCrossSensitivity U χ j i := by rfl

/-- The $n \times n$ matrix $A$ of absolute sensitivities for a steady-state section $\beta$ at
$\eta \in \mathbb{R}^q$. -/
noncomputable def absSensitivityMatrixAt {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  absSensitivityMatrix U (sensitivityMatrix β η)
theorem absSensitivityMatrixAt_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) :
    absSensitivityMatrixAt U β η = absSensitivityMatrix U (sensitivityMatrix β η) := by rfl
@[simp] theorem absSensitivityMatrixAt_apply {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i j : Fin n) :
    absSensitivityMatrixAt U β η i j = absCrossSensitivityAt U β η j i := by rfl

/-- The vector $\alpha = (\alpha_1, \dots, \alpha_n)^T \in \mathbb{R}^n$ of diagonal absolute
sensitivities. -/
def absSensitivityVec {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) : Fin n → ℝ := fun i ↦ absSensitivity U χ i
theorem absSensitivityVec_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) :
    absSensitivityVec U χ = fun i ↦ absSensitivity U χ i := by rfl
@[simp] theorem absSensitivityVec_apply {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    absSensitivityVec U χ i = absSensitivity U χ i := by rfl
theorem absSensitivityVec_eq_diag {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) :
    absSensitivityVec U χ = Matrix.diag (absSensitivityMatrix U χ) := by rfl

/-- The vector $\alpha = (\alpha_1, \dots, \alpha_n)^T \in \mathbb{R}^n$ of diagonal absolute
sensitivities for a steady-state section $\beta$ at $\eta \in \mathbb{R}^q$. -/
noncomputable def absSensitivityVecAt {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) : Fin n → ℝ :=
  absSensitivityVec U (sensitivityMatrix β η)
theorem absSensitivityVecAt_def {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) :
    absSensitivityVecAt U β η = absSensitivityVec U (sensitivityMatrix β η) := by rfl
@[simp] theorem absSensitivityVecAt_apply {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) (i : Fin n) :
    absSensitivityVecAt U β η i = absSensitivityAt U β η i := by rfl

/-- Matrix factorization of the absolute sensitivity matrix: $A = \chi U^T$. -/
theorem absSensitivityMatrix_eq_mul_transpose {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (χ : Matrix (Fin n) (Fin q) ℝ) : absSensitivityMatrix U χ = χ * Uᵀ := by
  ext i j; rw [absSensitivityMatrix_apply, absCrossSensitivity_def, Matrix.mul_apply]; rfl

theorem absSensitivityMatrixAt_eq_mul_transpose {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ) :
    absSensitivityMatrixAt U β η = sensitivityMatrix β η * Uᵀ :=
  absSensitivityMatrix_eq_mul_transpose U (sensitivityMatrix β η)

/-- If $\beta$ is differentiable at $\eta$ and is a local section of $U^T$ near $\eta$
($U^T \beta(\eta') = \eta'$ eventually near $\eta$), then $U^T D_\eta \beta = I_q$. -/
theorem transpose_mul_sensitivityMatrix_eq_one {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    {β : (Fin q → ℝ) → (Fin n → ℝ)} {η : Fin q → ℝ}
    (hβ : DifferentiableAt ℝ β η)
    (hsec : ∀ᶠ η' in nhds η, Uᵀ.mulVec (β η') = η') :
    Uᵀ * sensitivityMatrix β η = 1 := by
  have hcomp : jacobianMatrix (Uᵀ.mulVec ∘ β) η =
      jacobianMatrix Uᵀ.mulVec (β η) * jacobianMatrix β η :=
    jacobianMatrix_comp hβ Uᵀ.mulVecLin.toContinuousLinearMap.differentiableAt
  have hev : fderiv ℝ (Uᵀ.mulVec ∘ β) η = fderiv ℝ (id : (Fin q → ℝ) → (Fin q → ℝ)) η :=
    Filter.EventuallyEq.fderiv_eq hsec
  have hid : jacobianMatrix (Uᵀ.mulVec ∘ β) η = 1 := by
    ext i j; simp [jacobianMatrix_apply, hev, Matrix.one_apply, Pi.single_apply]
  rw [hid, jacobianMatrix_linear] at hcomp
  exact hcomp.symm

/-- If $U^T \chi = I_q$, then $\chi : \mathbb{R}^q \to \mathbb{R}^n$ is injective. -/
theorem mulVec_injective_of_transpose_mul_eq_one {n q : ℕ}
    {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    (hsec : Uᵀ * χ = 1) : Function.Injective χ.mulVec := by
  intro η₁ η₂ h
  have h2 : (Uᵀ * χ).mulVec η₁ = (Uᵀ * χ).mulVec η₂ := by simp only [← mulVec_mulVec, h]
  simpa [hsec] using h2

/-- If $U^T \chi = I_q$, then the absolute sensitivity matrix $A = \chi U^T$ is idempotent:
$A^2 = A$. -/
theorem absSensitivityMatrix_mul_self {n q : ℕ}
    {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    (hsec : Uᵀ * χ = 1) :
    absSensitivityMatrix U χ * absSensitivityMatrix U χ = absSensitivityMatrix U χ := by
  calc
    absSensitivityMatrix U χ * absSensitivityMatrix U χ = χ * (Uᵀ * χ) * Uᵀ := by
      simp only [absSensitivityMatrix_eq_mul_transpose, Matrix.mul_assoc]
    _ = χ * Uᵀ := by rw [hsec, Matrix.mul_one]
    _ = absSensitivityMatrix U χ := (absSensitivityMatrix_eq_mul_transpose U χ).symm

/-- Geometric uniqueness of the induced steady-state tangent vector: when $U^T \chi = I_q$, for
any perturbation $\Delta x \in \mathbb{R}^n$, $v = A \Delta x = \chi (U^T \Delta x)$ is the unique
vector in $\mathrm{Im}[\chi]$ such that $U^T v = U^T \Delta x$. -/
theorem unique_tangent_vector_of_transpose_mul_eq_one {n q : ℕ}
    {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    (hsec : Uᵀ * χ = 1) (Δx v : Fin n → ℝ) :
    (v ∈ LinearMap.range χ.mulVecLin ∧ Uᵀ.mulVec v = Uᵀ.mulVec Δx) ↔
      v = (absSensitivityMatrix U χ).mulVec Δx := by
  constructor
  · rintro ⟨⟨η, rfl⟩, hUv⟩
    have hη : η = Uᵀ.mulVec Δx := by
      have h1 : (Uᵀ * χ).mulVec η = Uᵀ.mulVec Δx := by simpa [mulVec_mulVec] using hUv
      simpa [hsec] using h1
    rw [absSensitivityMatrix_eq_mul_transpose, ← mulVec_mulVec, ← hη]; rfl
  · rintro rfl
    rw [absSensitivityMatrix_eq_mul_transpose, ← mulVec_mulVec]
    exact ⟨⟨Uᵀ.mulVec Δx, rfl⟩, by rw [mulVec_mulVec, hsec, one_mulVec]⟩

/-- Component identity for the induced tangent vector under a single-chemical perturbation
$\Delta x = \delta x_i e_i$: $[A(\delta x_i e_i)]_j = \alpha_{i \to j} \delta x_i$. -/
theorem absSensitivityMatrix_mulVec_single_smul {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ)
    (i j : Fin n) (δx : ℝ) :
    ((absSensitivityMatrix U χ).mulVec (δx • Pi.single i 1)) j =
      absCrossSensitivity U χ i j * δx := by
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm δx]
  congr 1; simp [mulVec, dotProduct, absSensitivityMatrix_apply, Pi.single_apply]

/-- For a unit perturbation $\delta x_i = 1$ ($\Delta x = e_i$), the $j$th component of
$D_\eta \beta (U^T e_i)$ is $\alpha_{i \to j} = (\chi U^T)_{ji}$. -/
theorem absSensitivityMatrix_mulVec_single {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    ((absSensitivityMatrix U χ).mulVec (Pi.single i 1)) j = absCrossSensitivity U χ i j := by
  simpa only [one_smul, mul_one] using absSensitivityMatrix_mulVec_single_smul U χ i j 1

theorem sensitivityMatrix_mulVec_transpose_single {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (β : (Fin q → ℝ) → (Fin n → ℝ))
    (η : Fin q → ℝ) (i j : Fin n) :
    ((sensitivityMatrix β η).mulVec (Uᵀ.mulVec (Pi.single i 1))) j =
      absCrossSensitivityAt U β η i j ∧
    (sensitivityMatrix β η * Uᵀ) j i = absCrossSensitivityAt U β η i j := by
  refine ⟨?_, by rw [← absSensitivityMatrixAt_eq_mul_transpose, absSensitivityMatrixAt_apply]⟩
  simpa [absCrossSensitivityAt_def, absCrossSensitivity_def] using
    sensitivityMatrix_mulVec_single_perturbation U β η i j 1

/-- Basis independence of the absolute sensitivity matrix (algebraic form): under a change of
basis $U' = U B$ with $B \in \mathrm{GL}_q(\mathbb{R})$ and $\chi' = \chi (B^T)^{-1}$, the
absolute sensitivity matrix is unchanged: $\chi' (U')^T = \chi U^T$. -/
theorem absSensitivityMatrix_basis_independent {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det) :
    absSensitivityMatrix (U * B) (χ * (Bᵀ)⁻¹) = absSensitivityMatrix U χ := by
  have hBt : IsUnit Bᵀ.det := by simpa [det_transpose] using hB
  rw [absSensitivityMatrix_eq_mul_transpose, absSensitivityMatrix_eq_mul_transpose,
    transpose_mul, Matrix.mul_assoc χ (Bᵀ)⁻¹, ← Matrix.mul_assoc (Bᵀ)⁻¹ Bᵀ Uᵀ,
    nonsing_inv_mul Bᵀ hBt, Matrix.one_mul]

/-- Chain-rule transformation of the classical sensitivity matrix under a change of conservation
basis $U' = U B$ ($\eta' = B^T \eta$): $\frac{\partial x}{\partial \eta'} B^T =
\frac{\partial x}{\partial \eta}$. -/
theorem sensitivityMatrix_change_of_basis_mul {n q : ℕ}
    (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det)
    (hβ : DifferentiableAt ℝ β η) :
    sensitivityMatrix (fun η' ↦ β ((Bᵀ)⁻¹.mulVec η')) (Bᵀ.mulVec η) * Bᵀ =
      sensitivityMatrix β η := by
  have hBt : IsUnit Bᵀ.det := by simpa [det_transpose] using hB
  have hinv_eta : (Bᵀ)⁻¹.mulVec (Bᵀ.mulVec η) = η := by
    rw [mulVec_mulVec, nonsing_inv_mul Bᵀ hBt, one_mulVec]
  have hlin : DifferentiableAt ℝ (Bᵀ)⁻¹.mulVec (Bᵀ.mulVec η) :=
    (Bᵀ)⁻¹.mulVecLin.toContinuousLinearMap.differentiableAt
  have hβ' : DifferentiableAt ℝ β ((Bᵀ)⁻¹.mulVec (Bᵀ.mulVec η)) := by rwa [hinv_eta]
  have hcomp : sensitivityMatrix (β ∘ (Bᵀ)⁻¹.mulVec) (Bᵀ.mulVec η) =
      sensitivityMatrix β η * (Bᵀ)⁻¹ := by
    rw [sensitivityMatrix_def, jacobianMatrix_comp hlin hβ', hinv_eta,
      jacobianMatrix_linear, ← sensitivityMatrix_def]
  change sensitivityMatrix (β ∘ (Bᵀ)⁻¹.mulVec) (Bᵀ.mulVec η) * Bᵀ = sensitivityMatrix β η
  rw [hcomp, Matrix.mul_assoc, nonsing_inv_mul Bᵀ hBt, Matrix.mul_one]

/-- Basis independence of the absolute sensitivity matrix (calculus form): replacing the basis
matrix $U$ by $U' = U B$ ($B \in \mathrm{GL}_q(\mathbb{R})$), the parameter $\eta$ by
$\eta' = B^T \eta$, and the section $\beta$ by $\beta'(\eta') = \beta((B^T)^{-1} \eta')$ leaves
the matrix of absolute sensitivities invariant. -/
theorem absSensitivityMatrixAt_basis_independent {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (β : (Fin q → ℝ) → (Fin n → ℝ)) (η : Fin q → ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det)
    (hβ : DifferentiableAt ℝ β η) :
    absSensitivityMatrixAt (U * B) (fun η' ↦ β ((Bᵀ)⁻¹.mulVec η')) (Bᵀ.mulVec η) =
      absSensitivityMatrixAt U β η := by
  rw [absSensitivityMatrixAt_eq_mul_transpose, absSensitivityMatrixAt_eq_mul_transpose,
    transpose_mul, ← Matrix.mul_assoc, sensitivityMatrix_change_of_basis_mul β η B hB hβ]

/-- The trace of the absolute sensitivity matrix equals the sum of the diagonal absolute
sensitivities: $\mathrm{Tr}[A] = \sum_{i=1}^n \alpha_i$. -/
theorem trace_absSensitivityMatrix_eq_sum {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ) :
    (absSensitivityMatrix U χ).trace = ∑ i : Fin n, absSensitivity U χ i := by rfl

/-- When $U^T \chi = I_q$, the trace of the absolute sensitivity matrix equals $q$:
$\mathrm{Tr}[A] = \sum_{i=1}^n \alpha_i = q$. -/
theorem trace_absSensitivityMatrix_eq_dim {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ) (hsec : Uᵀ * χ = 1) :
    (absSensitivityMatrix U χ).trace = (q : ℝ) := by
  rw [absSensitivityMatrix_eq_mul_transpose, Matrix.trace_mul_comm, hsec,
    Matrix.trace_one, Fintype.card_fin]

/-- For any basis matrix $U$ of $\mathrm{Ker}[S^T]$ and sensitivity matrix $\chi$ satisfying
$U^T \chi = I_q$, the sum of the absolute sensitivities equals the dimension of
$\mathrm{Ker}[S^T]$: $\sum_{i=1}^n \alpha_i = \dim \mathrm{Ker}[S^T]$. -/
theorem sum_absSensitivity_eq_finrank_kerST {n r q : ℕ}
    (S : Matrix (Fin n) (Fin r) ℝ) (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ)
    (hU : IsConservationBasisMatrix S U) (hsec : Uᵀ * χ = 1) :
    (∑ i : Fin n, absSensitivity U χ i) = (Module.finrank ℝ (kerST S) : ℝ) := by
  rw [← trace_absSensitivityMatrix_eq_sum, trace_absSensitivityMatrix_eq_dim U χ hsec,
    hU.finrank_kerST]

/-! ### Orthogonal Decomposition and Basis-Free Geometric Characterization -/

/-- A vector $u \in \mathbb{R}^n$ lies in $\mathrm{Ker}[S^T]$ if and only if it is orthogonal to
every vector in $\mathrm{Im}[S]$ with respect to the standard Euclidean inner product. -/
theorem mem_kerST_iff_forall_imS_stdInner_eq_zero {n r : ℕ}
    (S : Matrix (Fin n) (Fin r) ℝ) (u : Fin n → ℝ) :
    u ∈ kerST S ↔ ∀ v ∈ imS S, stdInner u v = 0 := by
  constructor
  · rintro hu _ ⟨y, rfl⟩
    change stdInner u (S.mulVec y) = 0
    rw [stdInner_mulVec, mem_kerST_iff.mp hu, stdInner_zero_left]
  · intro h; rw [mem_kerST_iff]; ext j
    have h0 := h (S.mulVec (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    rw [stdInner_mulVec] at h0
    simpa [stdInner_eq_sum, Pi.single_apply] using h0

/-- The subspaces $\mathrm{Ker}[S^T]$ and $\mathrm{Im}[S]$ have trivial intersection in
$\mathbb{R}^n$. -/
theorem kerST_inf_imS_eq_bot {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) :
    kerST S ⊓ imS S = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro x ⟨hx1, hx2⟩
  exact stdInner_self_eq_zero.mp ((mem_kerST_iff_forall_imS_stdInner_eq_zero S x).mp hx1 x hx2)

private theorem ker_mul_transpose_self_eq_kerST {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) :
    LinearMap.ker (S * Sᵀ).mulVecLin = kerST S := by
  ext u; simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, mem_kerST_iff]
  refine ⟨fun h ↦ stdInner_self_eq_zero.mp ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  rw [← stdInner_mulVec S u (Sᵀ.mulVec u), h, stdInner_zero_right]

/-- Orthogonal direct sum decomposition $\mathbb{R}^n = \mathrm{Ker}[S^T] \oplus \mathrm{Im}[S]$. -/
theorem kerST_sup_imS_eq_top {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) :
    kerST S ⊔ imS S = ⊤ := by
  have hrange : LinearMap.range (S * Sᵀ).mulVecLin ≤ imS S := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Sᵀ.mulVec u, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (S * Sᵀ).mulVecLin
  rw [ker_mul_transpose_self_eq_kerST S] at hrn
  have h1 := Submodule.finrank_mono hrange
  exact Submodule.eq_top_of_disjoint (kerST S) (imS S) (by omega)
    (disjoint_iff.mpr (kerST_inf_imS_eq_bot S))

/-- A vector $v \in \mathbb{R}^n$ lies in $\mathrm{Im}[S]$ if and only if it is orthogonal to
every vector in $\mathrm{Ker}[S^T]$ with respect to the standard Euclidean inner product. -/
theorem mem_imS_iff_forall_kerST_stdInner_eq_zero {n r : ℕ}
    (S : Matrix (Fin n) (Fin r) ℝ) (v : Fin n → ℝ) :
    v ∈ imS S ↔ ∀ u ∈ kerST S, stdInner u v = 0 := by
  refine ⟨fun hv u hu ↦ (mem_kerST_iff_forall_imS_stdInner_eq_zero S u).mp hu v hv, fun h ↦ ?_⟩
  have htop : v ∈ kerST S ⊔ imS S := by rw [kerST_sup_imS_eq_top S]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, rfl⟩
  have huw : stdInner u w = 0 := (mem_kerST_iff_forall_imS_stdInner_eq_zero S u).mp hu w hw
  have huu : stdInner u u = 0 := by
    have h0 := h u hu; rwa [stdInner_add_right, huw, add_zero] at h0
  simpa [stdInner_self_eq_zero.mp huu] using hw

/-- For any basis matrix $U$ of $\mathrm{Ker}[S^T]$, $\mathrm{Ker}[U^T] = \mathrm{Im}[S]$. -/
theorem ker_transpose_eq_imS {n r q : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {U : Matrix (Fin n) (Fin q) ℝ} (hU : IsConservationBasisMatrix S U) :
    LinearMap.ker Uᵀ.mulVecLin = imS S := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, mem_imS_iff_forall_kerST_stdInner_eq_zero, ← hU.2]
  constructor
  · rintro hv _ ⟨w, rfl⟩
    change stdInner (U.mulVec w) v = 0
    rw [stdInner_comm, stdInner_mulVec, hv, stdInner_zero_left]
  · intro h; ext k
    have h0 := h (U.mulVec (Pi.single k 1)) ⟨Pi.single k 1, rfl⟩
    rw [stdInner_comm, stdInner_mulVec] at h0
    simpa [stdInner_eq_sum, Pi.single_apply] using h0

/-- Basis-free geometric characterization of the column $A e_i = D_\eta \beta (U^T e_i)$: for a
basis matrix $U$ of $\mathrm{Ker}[S^T]$ and sensitivity matrix $\chi$ with $U^T \chi = I_q$,
$A e_i$ is the unique vector $v \in \mathrm{Im}[\chi]$ satisfying $v - e_i \in \mathrm{Im}[S]$. -/
theorem tangent_vector_mem_range_and_sub_single_mem_imS_iff {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) (hsec : Uᵀ * χ = 1) (i : Fin n) (v : Fin n → ℝ) :
    (v ∈ LinearMap.range χ.mulVecLin ∧ v - Pi.single i 1 ∈ imS S) ↔
      v = (absSensitivityMatrix U χ).mulVec (Pi.single i 1) := by
  rw [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
  exact unique_tangent_vector_of_transpose_mul_eq_one hsec (Pi.single i 1) v

/-! ### Section 4: Core Quasi-Thermostatic CRN and Cramer-Rao Definitions -/

/-- The quasi-thermostatic steady state manifold
$\mathcal{V}^{ss} = \{x \in X \mid \log x - \log x^{ss} \in \mathrm{Ker}[S^T]\}$ associated with a
reference steady state $x^{ss} \in X$. -/
def quasiThermostaticManifold {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (xss : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ concentrationSpace n | vecLog x - vecLog xss ∈ kerST S}
theorem quasiThermostaticManifold_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) (xss : Fin n → ℝ) :
    quasiThermostaticManifold S xss =
      {x ∈ concentrationSpace n | vecLog x - vecLog xss ∈ kerST S} := by rfl
@[simp] theorem mem_quasiThermostaticManifold_iff {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {xss x : Fin n → ℝ} :
    x ∈ quasiThermostaticManifold S xss ↔
      x ∈ concentrationSpace n ∧ vecLog x - vecLog xss ∈ kerST S := by rfl

/-- The exponential-family parametrization $\gamma(\lambda) = x^{ss} \circ \exp(U \lambda)$ of a
quasi-thermostatic steady state manifold. -/
noncomputable def expParam {n q : ℕ} (xss : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (lam : Fin q → ℝ) : Fin n → ℝ := hadamard xss (vecExp (U.mulVec lam))
theorem expParam_def {n q : ℕ} (xss : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (lam : Fin q → ℝ) : expParam xss U lam = hadamard xss (vecExp (U.mulVec lam)) := by rfl
@[simp] theorem expParam_apply {n q : ℕ} (xss : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (lam : Fin q → ℝ) (i : Fin n) :
    expParam xss U lam i = xss i * Real.exp ((U.mulVec lam) i) := by rfl

/-- The $q \times q$ Fisher-information inverse matrix $U^T \mathrm{diag}(x) U$. -/
def fisherInverseMatrix {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ := Uᵀ * diagX x * U
theorem fisherInverseMatrix_def {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    fisherInverseMatrix x U = Uᵀ * diagX x * U := by rfl
@[simp] theorem fisherInverseMatrix_transpose {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    (fisherInverseMatrix x U)ᵀ = fisherInverseMatrix x U := by
  simp [fisherInverseMatrix_def, Matrix.mul_assoc]

/-- The Fisher metric matrix $g_\eta = [U^T \mathrm{diag}(x) U]^{-1} \in \mathbb{R}^{q \times q}$
representing the Jacobian $D_\eta(\gamma^{-1} \circ \beta)$ of the coordinate change from $\eta$ to
$\lambda$. -/
noncomputable def gEta {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ := (fisherInverseMatrix x U)⁻¹
theorem gEta_def {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    gEta x U = (fisherInverseMatrix x U)⁻¹ := by rfl

/-- The explicit classical sensitivity matrix
$\chi(x) = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1}$ of a quasi-thermostatic CRN at
$x \in X$. -/
noncomputable def quasiThermostaticSensitivityMatrix {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin q) ℝ := diagX x * U * gEta x U
theorem quasiThermostaticSensitivityMatrix_def {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    quasiThermostaticSensitivityMatrix x U = diagX x * U * gEta x U := by rfl

/-- The explicit matrix of absolute sensitivities
$A(x) = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1} U^T$ of a quasi-thermostatic CRN at
$x \in X$. -/
noncomputable def quasiThermostaticAbsSensitivityMatrix {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ := diagX x * U * gEta x U * Uᵀ
theorem quasiThermostaticAbsSensitivityMatrix_def {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    quasiThermostaticAbsSensitivityMatrix x U = diagX x * U * gEta x U * Uᵀ := by rfl
theorem quasiThermostaticAbsSensitivityMatrix_eq {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    quasiThermostaticAbsSensitivityMatrix x U =
      absSensitivityMatrix U (quasiThermostaticSensitivityMatrix x U) := by
  rw [absSensitivityMatrix_eq_mul_transpose, quasiThermostaticAbsSensitivityMatrix_def,
    quasiThermostaticSensitivityMatrix_def]

/-- The explicit absolute cross-sensitivity $\alpha_{i \to j} = A(x)_{ji}$ of a quasi-thermostatic
CRN at $x \in X$. -/
noncomputable def quasiThermostaticAbsCrossSensitivity {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) : ℝ :=
  quasiThermostaticAbsSensitivityMatrix x U j i
theorem quasiThermostaticAbsCrossSensitivity_def {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    quasiThermostaticAbsCrossSensitivity x U i j =
      quasiThermostaticAbsSensitivityMatrix x U j i := by rfl

/-- The explicit diagonal absolute sensitivity $\alpha_i = A(x)_{ii}$ of chemical $X_i$ in a
quasi-thermostatic CRN at $x \in X$. -/
noncomputable def quasiThermostaticAbsSensitivity {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) : ℝ :=
  quasiThermostaticAbsSensitivityMatrix x U i i
theorem quasiThermostaticAbsSensitivity_def {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    quasiThermostaticAbsSensitivity x U i =
      quasiThermostaticAbsSensitivityMatrix x U i i := by rfl

/-- The covariance matrix
$\mathrm{Cov}(V) = (V - \overline{V})^T \mathrm{diag}(1/x) (V - \overline{V})$ with entries
$\mathrm{Cov}(V)_{ij} = \langle V_i - \overline{V}_i, V_j - \overline{V}_j \rangle_{1/x}$. -/
noncomputable def covMatrix {n : ℕ} (x : Fin n → ℝ)
    (V Vbar : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (V - Vbar)ᵀ * diagInvX x * (V - Vbar)
theorem covMatrix_def {n : ℕ} (x : Fin n → ℝ) (V Vbar : Matrix (Fin n) (Fin n) ℝ) :
    covMatrix x V Vbar = (V - Vbar)ᵀ * diagInvX x * (V - Vbar) := by rfl

theorem covMatrix_apply {n : ℕ} (x : Fin n → ℝ)
    (V Vbar : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    covMatrix x V Vbar i j =
      invXInner x (fun k ↦ V k i - Vbar k i) (fun k ↦ V k j - Vbar k j) := by
  rw [covMatrix_def, diagInvX_def, Matrix.mul_apply, invXInner_def]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Matrix.mul_diagonal, transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
  ring

/-- The tangent subspace $T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T] \subset
\mathbb{R}^n$ of a quasi-thermostatic steady state manifold at $x \in X$. -/
def tangentSubspace {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := (kerST S).map (diagX x).mulVecLin
theorem tangentSubspace_def {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) :
    tangentSubspace S x = (kerST S).map (diagX x).mulVecLin := by rfl
@[simp] theorem mem_tangentSubspace_iff {n r : ℕ} {S : Matrix (Fin n) (Fin r) ℝ}
    {x v : Fin n → ℝ} :
    v ∈ tangentSubspace S x ↔ ∃ u ∈ kerST S, (diagX x).mulVec u = v := by rfl

/-- The $\langle \cdot, \cdot \rangle_{1/x}$-orthogonal projection operator
$\pi : \mathbb{R}^n \to \mathrm{diag}(x)\mathrm{Ker}[S^T]$ defined by
$\pi(v) = A(x) v = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1} U^T v$. -/
noncomputable def projTangent {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (quasiThermostaticAbsSensitivityMatrix x U).mulVec v
theorem projTangent_def {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (v : Fin n → ℝ) :
    projTangent x U v = (quasiThermostaticAbsSensitivityMatrix x U).mulVec v := by rfl

/-- The tightened identity covariance matrix $\mathrm{Cov}(I_n)$ with entries
$\mathrm{Cov}(I_n)_{ij} = \langle \pi(e_i), \pi(e_j) \rangle_{1/x}$. -/
noncomputable def optimalCovId {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦
    invXInner x (projTangent x U (Pi.single i 1)) (projTangent x U (Pi.single j 1)))
theorem optimalCovId_def {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    optimalCovId x U =
      Matrix.of (fun i j ↦
        invXInner x (projTangent x U (Pi.single i 1)) (projTangent x U (Pi.single j 1))) := by rfl
@[simp] theorem optimalCovId_apply {n q : ℕ} (x : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    optimalCovId x U i j =
      invXInner x (projTangent x U (Pi.single i 1)) (projTangent x U (Pi.single j 1)) := by rfl

end Papers.arxiv_2401_06987
