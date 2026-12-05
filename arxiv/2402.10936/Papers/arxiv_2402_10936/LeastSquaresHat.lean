module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2402_10936.PolynomialChaos

import Mathlib.Algebra.Order.Star.Real

/-!
# Least-Squares PCE Estimation and Hat Matrix Calculus (`arXiv:2402.10936v1`)

Formalizes empirical least-squares Polynomial Chaos Expansion (PCE) estimation and the OLS hat
(projection) matrix calculus from Section 3.1 of J. C. García-Merino,
C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion for Universal Stochastic
Kriging* (`arXiv:2402.10936v1`, `aa_R_manuscript_clean.tex`, lines
218–240):

1. **PCE information matrix and empirical OLS**: `pceInfoMatrix`, the constant-mode Ordinary
Kriging bridge
   `pceInfoMatrix_singleton_zero` (linking the Section 2 and Section 4 Ordinary Kriging constant
   trend to the $A = \{0\}$ PCE basis, including `legendrePCEBasis` and `hermitePCEBasis`),
   `pceEmpiricalObjective`, and `pceOlsSurrogate`, together with variational optimality
   equivalence to the normal equations and unique recovery of
   `ProbabilityTheory.multipleOlsEstimate`.
2. **Hat matrix and leverage calculus**: `hatMatrix`
   ($H = X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}}$) and `leverage` ($h_i = H_{ii}$), symmetry,
   idempotence, design invariance ($H X = X$), residual annihilation ($H \hat{e} = 0$), positive
   semidefiniteness of $H$ and $I - H$, $0 \le h_i \le 1$, characterization of unit leverage
   $h_i = 1$, and $\mathrm{tr}(H) = |\kappa|$.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **PCE OLS & constant-mode bridge**: `pceInfoMatrix`, `pceInfoMatrix_def`,
  `pceInfoMatrix_apply`, `pceInfoMatrix_mulVec`, `pceInfoMatrix_singleton_zero`,
  `pceInfoMatrix_singleton_zero_apply`, `pceInfoMatrix_singleton_zero_legendre`,
  `pceInfoMatrix_singleton_zero_hermite`, `pceEmpiricalObjective`, `pceEmpiricalObjective_def`,
  `pceEmpiricalObjective_apply`, `pceEmpiricalObjective_nonneg`,
  `pceEmpiricalObjective_pceInfoMatrix`, `isMinOn_pceEmpiricalObjective_iff_normalEq`,
  `isMinOn_pceEmpiricalObjective_iff_eq_multipleOlsEstimate`, `pceOlsSurrogate`,
  `pceOlsSurrogate_def`, `pceOlsSurrogate_eq_pceExpansion`, `pceOlsSurrogate_at_site`.
* **Hat matrix & leverages**: `hatMatrix`, `hatMatrix_def`, `hatMatrix_apply`,
  `hatMatrix_apply_eq_quadForm`, `leverage`, `leverage_def`, `leverage_apply`,
  `leverage_eq_quadForm`, `hatMatrix_isSymm`, `hatMatrix_transpose`, `hatMatrix_mul_self`,
  `hatMatrix_mul_design`, `hatMatrix_mulVec_eq_fitted`, `hatMatrix_mulVec_multipleOlsResidual`,
  `hatMatrix_posSemidef`, `one_sub_hatMatrix_posSemidef`, `leverage_eq_sum_sq_col`,
  `leverage_nonneg`, `leverage_le_one`, `leverage_eq_one_iff_hatMatrix_mulVec`,
  `leverage_eq_one_iff`, `trace_hatMatrix`.

## Source correspondence

* `aa_R_manuscript_clean.tex`, Section 3.1 (`\label{PCE_sec}`,
  lines 218–240):
  - `\label{leastsqdis}`: `pceEmpiricalObjective`, `pceEmpiricalObjective_pceInfoMatrix`,
    `isMinOn_pceEmpiricalObjective_iff_normalEq`.
  - `\label{sol}`: `pceInfoMatrix`, `pceInfoMatrix_mulVec`,
    `isMinOn_pceEmpiricalObjective_iff_eq_multipleOlsEstimate`.
  - `\label{PCE}`: `pceOlsSurrogate`, `pceOlsSurrogate_eq_pceExpansion`,
    `pceOlsSurrogate_at_site`.
  - Section 2 / Section 4 constant-trend Ordinary Kriging reduction:
    `pceInfoMatrix_singleton_zero`, `pceInfoMatrix_singleton_zero_legendre`,
    `pceInfoMatrix_singleton_zero_hermite`.
  - `\label{LOO-eq}` (hat matrix and leverages): `hatMatrix`, `leverage`, `hatMatrix_isSymm`,
    `hatMatrix_mul_self`, `hatMatrix_posSemidef`, `one_sub_hatMatrix_posSemidef`,
    `leverage_nonneg`, `leverage_le_one`, `leverage_eq_one_iff`, `trace_hatMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2402_10936

/-! ### 1. PCE Information Matrix, Empirical OLS Objective, and PCE Surrogate -/

section PCEEmpiricalOLS

/-- Empirical Polynomial Chaos information matrix
$\Psi_{i, \alpha} = \Psi_\alpha(x^{(i)})$ on experimental design sites `pts : Fin k → Fin M → ℝ`
and multi-index truncation set `A : Finset (Fin M → ℕ)`. -/
def pceInfoMatrix {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ) :
    Matrix (Fin k) {α : Fin M → ℕ // α ∈ A} ℝ :=
  Matrix.of fun i α ↦ Ψ α.1 (pts i)

/-- Definitional formula for `pceInfoMatrix`. -/
theorem pceInfoMatrix_def {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ) :
    pceInfoMatrix A Ψ pts = Matrix.of fun i α ↦ Ψ α.1 (pts i) := rfl

/-- Entrywise evaluation of `pceInfoMatrix`. -/
@[simp, grind =]
theorem pceInfoMatrix_apply {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (i : Fin k) (α : {α : Fin M → ℕ // α ∈ A}) :
    pceInfoMatrix A Ψ pts i α = Ψ α.1 (pts i) := rfl

/-- Multiplying `pceInfoMatrix A Ψ pts` by restricted coefficients `α ↦ a α.1` evaluates
`pceExpansion A Ψ a` at each design site `pts i`. -/
theorem pceInfoMatrix_mulVec {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (a : (Fin M → ℕ) → ℝ) (i : Fin k) :
    (pceInfoMatrix A Ψ pts *ᵥ (fun α : {α : Fin M → ℕ // α ∈ A} ↦ a α.1)) i =
      pceExpansion A Ψ a (pts i) := by
  rw [Matrix.mulVec, dotProduct, pceExpansion_def, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [pceInfoMatrix_apply, mul_comm]

/-- Constant-mode Ordinary Kriging bridge: whenever the zero-degree PCE mode satisfies
`Ψ 0 = fun _ ↦ 1`, the single-mode PCE information matrix `pceInfoMatrix {0} Ψ pts` has entries
identically `1` on `{α // α ∈ ({0} : Finset (Fin M → ℕ))}`, identifying the Ordinary Kriging
constant trend design matrix with the `A = {0}` PCE design matrix. -/
theorem pceInfoMatrix_singleton_zero {M k : ℕ}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ} (hΨ0 : Ψ 0 = fun _ ↦ 1)
    (pts : Fin k → Fin M → ℝ) :
    pceInfoMatrix ({0} : Finset (Fin M → ℕ)) Ψ pts = Matrix.of fun _ _ ↦ 1 := by
  ext i α
  rw [pceInfoMatrix_apply, Matrix.of_apply, Finset.mem_singleton.mp α.2, hΨ0]

/-- Entrywise form of `pceInfoMatrix_singleton_zero`: whenever `Ψ 0 = fun _ ↦ 1`, every entry
of `pceInfoMatrix {0} Ψ pts` equals `1`. -/
theorem pceInfoMatrix_singleton_zero_apply {M k : ℕ}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ} (hΨ0 : Ψ 0 = fun _ ↦ 1)
    (pts : Fin k → Fin M → ℝ) (i : Fin k)
    (α : {α : Fin M → ℕ // α ∈ ({0} : Finset (Fin M → ℕ))}) :
    pceInfoMatrix ({0} : Finset (Fin M → ℕ)) Ψ pts i α = 1 := by
  rw [pceInfoMatrix_singleton_zero hΨ0 pts, Matrix.of_apply]

/-- Specialization of `pceInfoMatrix_singleton_zero` to `legendrePCEBasis`:
`pceInfoMatrix {0} legendrePCEBasis pts` is the all-ones design matrix. -/
theorem pceInfoMatrix_singleton_zero_legendre {M k : ℕ} (pts : Fin k → Fin M → ℝ) :
    pceInfoMatrix ({0} : Finset (Fin M → ℕ)) legendrePCEBasis pts = Matrix.of fun _ _ ↦ 1 :=
  pceInfoMatrix_singleton_zero (funext legendrePCEBasis_zero) pts

/-- Specialization of `pceInfoMatrix_singleton_zero` to `hermitePCEBasis`:
`pceInfoMatrix {0} hermitePCEBasis pts` is the all-ones design matrix. -/
theorem pceInfoMatrix_singleton_zero_hermite {M k : ℕ} (pts : Fin k → Fin M → ℝ) :
    pceInfoMatrix ({0} : Finset (Fin M → ℕ)) hermitePCEBasis pts = Matrix.of fun _ _ ↦ 1 :=
  pceInfoMatrix_singleton_zero (funext hermitePCEBasis_zero) pts

/-- Empirical least-squares PCE objective $\frac{1}{k} \sum_{i=1}^k (y_i - (\Psi a)_i)^2$
for design matrix `Ψ : Matrix (Fin k) κ ℝ`, response `y : Fin k → ℝ`, and coefficient vector
`a : κ → ℝ`. -/
noncomputable def pceEmpiricalObjective {k : ℕ} {κ : Type*} [Fintype κ]
    (Ψ : Matrix (Fin k) κ ℝ) (y : Fin k → ℝ) (a : κ → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * olsObjective Ψ y a

/-- Definitional formula for `pceEmpiricalObjective`. -/
theorem pceEmpiricalObjective_def {k : ℕ} {κ : Type*} [Fintype κ]
    (Ψ : Matrix (Fin k) κ ℝ) (y : Fin k → ℝ) (a : κ → ℝ) :
    pceEmpiricalObjective Ψ y a = (k : ℝ)⁻¹ * olsObjective Ψ y a := rfl

/-- Pointwise evaluation of `pceEmpiricalObjective`. -/
@[simp, grind =]
theorem pceEmpiricalObjective_apply {k : ℕ} {κ : Type*} [Fintype κ]
    (Ψ : Matrix (Fin k) κ ℝ) (y : Fin k → ℝ) (a : κ → ℝ) :
    pceEmpiricalObjective Ψ y a = (k : ℝ)⁻¹ * ∑ i : Fin k, (y i - (Ψ *ᵥ a) i) ^ 2 := by
  rw [pceEmpiricalObjective_def, olsObjective_def]

/-- Nonnegativity of `pceEmpiricalObjective`. -/
theorem pceEmpiricalObjective_nonneg {k : ℕ} {κ : Type*} [Fintype κ]
    (Ψ : Matrix (Fin k) κ ℝ) (y : Fin k → ℝ) (a : κ → ℝ) :
    0 ≤ pceEmpiricalObjective Ψ y a :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (olsObjective_nonneg Ψ y a)

/-- Identification of `pceEmpiricalObjective (pceInfoMatrix A Ψ pts)` with the empirical
mean-squared PCE residual $\frac{1}{k} \sum_{i=1}^k (y_i - \sum_{\alpha \in A} a_\alpha
\Psi_\alpha(x^{(i)}))^2$. -/
theorem pceEmpiricalObjective_pceInfoMatrix {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) (a : (Fin M → ℕ) → ℝ) :
    pceEmpiricalObjective (pceInfoMatrix A Ψ pts) y
        (fun α : {α : Fin M → ℕ // α ∈ A} ↦ a α.1) =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (y i - pceExpansion A Ψ a (pts i)) ^ 2 := by
  rw [pceEmpiricalObjective_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pceInfoMatrix_mulVec]

/-- Global minimizers of `pceEmpiricalObjective Ψ y` for `0 < k` coincide with solutions of the
normal equations `gramMatrix Ψ *ᵥ a = Ψᵀ *ᵥ y`. -/
theorem isMinOn_pceEmpiricalObjective_iff_normalEq {k : ℕ} {κ : Type*} [Fintype κ]
    (hk : 0 < k) (Ψ : Matrix (Fin k) κ ℝ) (y : Fin k → ℝ) (a : κ → ℝ) :
    IsMinOn (pceEmpiricalObjective Ψ y) Set.univ a ↔
      gramMatrix Ψ *ᵥ a = Ψᵀ *ᵥ y := by
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
  have hmin : IsMinOn (pceEmpiricalObjective Ψ y) Set.univ a ↔
      IsMinOn (olsObjective Ψ y) Set.univ a := by
    refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
    · have hle : (k : ℝ)⁻¹ * olsObjective Ψ y a ≤ (k : ℝ)⁻¹ * olsObjective Ψ y b := h hb
      exact (mul_le_mul_iff_right₀ hk_pos).mp hle
    · change (k : ℝ)⁻¹ * olsObjective Ψ y a ≤ (k : ℝ)⁻¹ * olsObjective Ψ y b
      exact mul_le_mul_of_nonneg_left (h hb) hk_pos.le
  rw [hmin, isMinOn_olsObjective_iff_normalEq]

/-- Under `0 < k` and invertible Gram matrix `IsUnit (gramMatrix Ψ).det`, the unique global
minimizer of `pceEmpiricalObjective Ψ y` is `ProbabilityTheory.multipleOlsEstimate Ψ y`. -/
theorem isMinOn_pceEmpiricalObjective_iff_eq_multipleOlsEstimate {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (hk : 0 < k) {Ψ : Matrix (Fin k) κ ℝ}
    (hΨ : IsUnit (gramMatrix Ψ).det) (y : Fin k → ℝ) (a : κ → ℝ) :
    IsMinOn (pceEmpiricalObjective Ψ y) Set.univ a ↔ a = multipleOlsEstimate Ψ y := by
  rw [isMinOn_pceEmpiricalObjective_iff_normalEq hk]
  refine ⟨fun hnorm ↦ ?_, fun ha ↦ ha ▸ gramMatrix_mulVec_multipleOlsEstimate hΨ y⟩
  rw [multipleOlsEstimate_def, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ,
    Matrix.one_mulVec]

/-- Empirical OLS PCE surrogate model
$\mathcal{M}^{PC}(x) = \sum_{\alpha \in A} \hat{a}_\alpha \Psi_\alpha(x)$, where
$\hat{a} = \mathrm{multipleOlsEstimate}(\mathrm{pceInfoMatrix}\ A\ \Psi\ \mathrm{pts}, y)$. -/
noncomputable def pceOlsSurrogate {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ α : {α : Fin M → ℕ // α ∈ A},
    multipleOlsEstimate (pceInfoMatrix A Ψ pts) y α * Ψ α.1 x

/-- Definitional formula for `pceOlsSurrogate`. -/
theorem pceOlsSurrogate_def {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) (x : Fin M → ℝ) :
    pceOlsSurrogate A Ψ pts y x =
      ∑ α : {α : Fin M → ℕ // α ∈ A},
        multipleOlsEstimate (pceInfoMatrix A Ψ pts) y α * Ψ α.1 x := rfl

/-- Expression of `pceOlsSurrogate` as a finite `pceExpansion` over `A`. -/
theorem pceOlsSurrogate_eq_pceExpansion {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) (x : Fin M → ℝ) :
    pceOlsSurrogate A Ψ pts y x =
      pceExpansion A Ψ
        (fun α ↦ if h : α ∈ A then multipleOlsEstimate (pceInfoMatrix A Ψ pts) y ⟨α, h⟩ else 0)
        x := by
  rw [pceOlsSurrogate_def, pceExpansion_def, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [α.2]

/-- Evaluating `pceOlsSurrogate` at design site `pts i` coincides with the `i`-th fitted value
`(pceInfoMatrix A Ψ pts *ᵥ multipleOlsEstimate (pceInfoMatrix A Ψ pts) y) i`. -/
theorem pceOlsSurrogate_at_site {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) (i : Fin k) :
    pceOlsSurrogate A Ψ pts y (pts i) =
      (pceInfoMatrix A Ψ pts *ᵥ multipleOlsEstimate (pceInfoMatrix A Ψ pts) y) i := by
  rw [pceOlsSurrogate_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [pceInfoMatrix_apply, mul_comm]

end PCEEmpiricalOLS

/-! ### 2. Hat Matrix, Orthogonal Projection Properties, and Leverages -/

section HatMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- OLS hat (projection) matrix $H = X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}}$. -/
noncomputable def hatMatrix (X : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  X * (gramMatrix X)⁻¹ * Xᵀ

/-- Definitional formula for `hatMatrix`. -/
theorem hatMatrix_def (X : Matrix ι κ ℝ) :
    hatMatrix X = X * (gramMatrix X)⁻¹ * Xᵀ := rfl

/-- Entrywise evaluation of `hatMatrix`. -/
@[simp, grind =]
theorem hatMatrix_apply (X : Matrix ι κ ℝ) (i j : ι) :
    hatMatrix X i j = (X * (gramMatrix X)⁻¹ * Xᵀ) i j := rfl

/-- Quadratic-form formula `hatMatrix X i j = X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ X.row j)`. -/
theorem hatMatrix_apply_eq_quadForm (X : Matrix ι κ ℝ) (i j : ι) :
    hatMatrix X i j = X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ X.row j) := by
  rw [hatMatrix_apply, Matrix.mul_apply, dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.row_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `i`-th OLS leverage $h_i = H_{ii} = (X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}})_{ii}$. -/
noncomputable def leverage (X : Matrix ι κ ℝ) (i : ι) : ℝ :=
  hatMatrix X i i

/-- Definitional formula for `leverage`. -/
theorem leverage_def (X : Matrix ι κ ℝ) (i : ι) :
    leverage X i = hatMatrix X i i := rfl

/-- Pointwise evaluation of `leverage`. -/
@[simp, grind =]
theorem leverage_apply (X : Matrix ι κ ℝ) (i : ι) :
    leverage X i = hatMatrix X i i := rfl

/-- Quadratic-form formula for `leverage X i`:
$h_i = x_i^{\mathsf{T}} (X^{\mathsf{T}} X)^{-1} x_i$. -/
theorem leverage_eq_quadForm (X : Matrix ι κ ℝ) (i : ι) :
    leverage X i = X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ X.row i) :=
  hatMatrix_apply_eq_quadForm X i i

/-- The hat matrix `hatMatrix X` is unconditionally symmetric. -/
theorem hatMatrix_isSymm (X : Matrix ι κ ℝ) :
    (hatMatrix X).IsSymm := by
  rw [Matrix.IsSymm, hatMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    Matrix.mul_assoc]

/-- Transpose invariance of `hatMatrix X`. -/
@[simp, grind =]
theorem hatMatrix_transpose (X : Matrix ι κ ℝ) :
    (hatMatrix X)ᵀ = hatMatrix X :=
  hatMatrix_isSymm X

/-- Idempotence of the hat matrix: when `IsUnit (gramMatrix X).det`, `hatMatrix X * hatMatrix X =
hatMatrix X`. -/
theorem hatMatrix_mul_self {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    hatMatrix X * hatMatrix X = hatMatrix X := by
  rw [hatMatrix_def]
  calc
    X * (gramMatrix X)⁻¹ * Xᵀ * (X * (gramMatrix X)⁻¹ * Xᵀ)
        = X * ((gramMatrix X)⁻¹ * (gramMatrix X * (gramMatrix X)⁻¹)) * Xᵀ := by
          rw [gramMatrix_def]; simp only [Matrix.mul_assoc]
    _ = X * ((gramMatrix X)⁻¹ * (1 : Matrix κ κ ℝ)) * Xᵀ := by
          rw [Matrix.mul_nonsing_inv _ hX]
    _ = X * (gramMatrix X)⁻¹ * Xᵀ := by rw [Matrix.mul_one]

/-- Projection invariance on the column space of `X`: when `IsUnit (gramMatrix X).det`,
`hatMatrix X * X = X`. -/
theorem hatMatrix_mul_design {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    hatMatrix X * X = X := by
  calc
    hatMatrix X * X = X * ((gramMatrix X)⁻¹ * (Xᵀ * X)) := by
      rw [hatMatrix_def]; simp only [Matrix.mul_assoc]
    _ = X * ((gramMatrix X)⁻¹ * gramMatrix X) := by rw [← gramMatrix_def]
    _ = X * (1 : Matrix κ κ ℝ) := by rw [Matrix.nonsing_inv_mul _ hX]
    _ = X := Matrix.mul_one X

/-- Multiplying `hatMatrix X` by `y` yields the fitted OLS vector
`X *ᵥ ProbabilityTheory.multipleOlsEstimate X y`. -/
theorem hatMatrix_mulVec_eq_fitted (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    hatMatrix X *ᵥ y = X *ᵥ multipleOlsEstimate X y := by
  rw [hatMatrix_def, multipleOlsEstimate_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Residual annihilation: when `IsUnit (gramMatrix X).det`, `hatMatrix X` annihilates the
OLS residual vector `ProbabilityTheory.multipleOlsResidual X y`. -/
theorem hatMatrix_mulVec_multipleOlsResidual {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : ι → ℝ) :
    hatMatrix X *ᵥ multipleOlsResidual X y = 0 := by
  rw [hatMatrix_def, ← Matrix.mulVec_mulVec, transpose_mulVec_multipleOlsResidual hX y,
    Matrix.mulVec_zero]

/-- Positive semidefiniteness of `hatMatrix X` when `IsUnit (gramMatrix X).det`. -/
theorem hatMatrix_posSemidef {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    (hatMatrix X).PosSemidef := by
  have hfac : hatMatrix X = (hatMatrix X)ᴴ * hatMatrix X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hatMatrix_transpose, hatMatrix_mul_self hX]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (hatMatrix X)

/-- Positive semidefiniteness of `1 - hatMatrix X` when `IsUnit (gramMatrix X).det`. -/
theorem one_sub_hatMatrix_posSemidef [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    (1 - hatMatrix X).PosSemidef := by
  have hsym : (1 - hatMatrix X)ᴴ = 1 - hatMatrix X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      hatMatrix_transpose]
  have hidem : (1 - hatMatrix X) * (1 - hatMatrix X) = 1 - hatMatrix X := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hatMatrix_mul_self hX]
    abel
  have hfac : 1 - hatMatrix X = (1 - hatMatrix X)ᴴ * (1 - hatMatrix X) := by
    rw [hsym, hidem]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - hatMatrix X)

/-- Column-squared-norm formula for leverage: when `IsUnit (gramMatrix X).det`,
$h_i = \sum_{j \in \iota} H_{ji}^2$. -/
theorem leverage_eq_sum_sq_col {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) (i : ι) :
    leverage X i = ∑ j : ι, hatMatrix X j i ^ 2 := by
  rw [leverage_apply]
  conv_lhs => rw [← hatMatrix_mul_self hX]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : hatMatrix X i j = hatMatrix X j i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hatMatrix_transpose X) j) i
  rw [hsym, sq]

/-- Nonnegativity of OLS leverage: when `IsUnit (gramMatrix X).det`, `0 ≤ leverage X i`. -/
theorem leverage_nonneg {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) (i : ι) :
    0 ≤ leverage X i := by
  rw [leverage_eq_sum_sq_col hX i]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Upper bound `leverage X i ≤ 1` when `IsUnit (gramMatrix X).det`. -/
theorem leverage_le_one {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) (i : ι) :
    leverage X i ≤ 1 := by
  classical
  have hsq : leverage X i ^ 2 ≤ leverage X i := by
    conv_rhs => rw [leverage_eq_sum_sq_col hX i]
    rw [leverage_apply]
    exact Finset.single_le_sum (f := fun j : ι ↦ hatMatrix X j i ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [leverage_nonneg hX i]

/-- Characterization of unit leverage via fixed standard basis vector under `hatMatrix X`:
`leverage X i = 1 ↔ hatMatrix X *ᵥ Pi.single i 1 = Pi.single i 1`. -/
theorem leverage_eq_one_iff_hatMatrix_mulVec [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (i : ι) :
    leverage X i = 1 ↔ hatMatrix X *ᵥ Pi.single i 1 = Pi.single i 1 := by
  constructor
  · intro h1
    have hsum : hatMatrix X i i ^ 2 + ∑ j ∈ Finset.univ.erase i, hatMatrix X j i ^ 2 = 1 := by
      have hcol := leverage_eq_sum_sq_col hX i
      rw [h1, ← Finset.add_sum_erase Finset.univ (fun j : ι ↦ hatMatrix X j i ^ 2)
        (Finset.mem_univ i)] at hcol
      exact hcol.symm
    have hii : hatMatrix X i i = 1 := by rwa [← leverage_apply]
    rw [hii, one_pow, add_eq_left] at hsum
    have hzero : ∀ j ∈ Finset.univ.erase i, hatMatrix X j i = 0 := fun j hj ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum j hj)
    ext j
    rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply]
    by_cases hji : j = i
    · subst hji; rw [hii, Pi.single_eq_same]
    · rw [hzero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), Pi.single_eq_of_ne hji]
  · intro hfix
    have hi := congrFun hfix i
    rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply,
      Pi.single_eq_same] at hi
    exact hi

/-- Characterization of unit leverage via column space membership: when `IsUnit (gramMatrix X).det`,
`leverage X i = 1` if and only if `Pi.single i 1` lies in the column space of `X`. -/
theorem leverage_eq_one_iff [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (i : ι) :
    leverage X i = 1 ↔ ∃ v : κ → ℝ, X *ᵥ v = Pi.single i 1 := by
  rw [leverage_eq_one_iff_hatMatrix_mulVec hX i]
  refine ⟨fun hfix ↦ ⟨multipleOlsEstimate X (Pi.single i 1), ?_⟩, ?_⟩
  · rwa [← hatMatrix_mulVec_eq_fitted]
  · rintro ⟨v, hv⟩
    calc
      hatMatrix X *ᵥ Pi.single i 1 = hatMatrix X *ᵥ (X *ᵥ v) := by rw [hv]
      _ = (hatMatrix X * X) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = X *ᵥ v := by rw [hatMatrix_mul_design hX]
      _ = Pi.single i 1 := hv

/-- Trace of the hat matrix equals the number of predictors: when `IsUnit (gramMatrix X).det`,
`Matrix.trace (hatMatrix X) = Fintype.card κ`. -/
theorem trace_hatMatrix {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    Matrix.trace (hatMatrix X) = Fintype.card κ := by
  rw [hatMatrix_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hX, Matrix.trace_one]

end HatMatrix

end Papers.arxiv_2402_10936
