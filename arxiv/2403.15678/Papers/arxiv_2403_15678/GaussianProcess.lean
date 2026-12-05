module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Papers.arxiv_2403_15678.Defs

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel

/-!
# Gaussian Process Surrogates, Precision Row Sums, Biased GPR, and Active-Subspace Pullback

Gaussian process regression (GPR), precision row-sum nonnegativity, biased GPR surrogates, and
minimum-norm active-subspace pullback constructions from Sections 2.1, 2.2, 3.1, and 4.2 of
`arXiv:2403.15678v1` (in Lean under standard Lean axioms).

## Main declarations

* `ActiveSubspace.squaredExpKernel`, `ActiveSubspace.kernelMatrix`, `ActiveSubspace.ngprPrecision`,
  `ActiveSubspace.gprMean`, `ActiveSubspace.gprPredVar`,
  `ActiveSubspace.gprMean_eq_simpleKrigingMean`,
  `ActiveSubspace.gprPredVar_squaredExpKernel_eq_simpleKrigingVar`.
* `ActiveSubspace.HasNonnegPrecisionRowSums`,
  `ActiveSubspace.hasNonnegPrecisionRowSums_fin_one`,
  `ActiveSubspace.hasNonnegPrecisionRowSums_fin_two_squaredExpKernel`,
  `ActiveSubspace.exists_not_hasNonnegPrecisionRowSums_fin_three_squaredExpKernel`.
* `ActiveSubspace.biasedMcEstimator`, `ActiveSubspace.biasedGprMean`,
  `ActiveSubspace.gprBiasGain`, `ActiveSubspace.biasedGprMean_eq_add_mul_gprBiasGain`,
  `ActiveSubspace.signedMargin`, `ActiveSubspace.conservativenessProb`.
* `ActiveSubspace.pullbackCompat`, `ActiveSubspace.pullbackCompat_eq_zero_iff`,
  `ActiveSubspace.existsUnique_minNorm_pullback`,
  `ActiveSubspace.constraint_le_zero_of_pullbackCompat_eq_zero`,
  `ActiveSubspace.unfeasibilityRatio`,
  `ActiveSubspace.prob_unfeasible_le_one_sub_conservativeness`,
  `ActiveSubspace.unfeasibilityRatio_le`.

## Source correspondence

* Section 2.1 (`\label{eq:mean}`, `\label{thm:possum}`, `draft.tex:183-238`):
  `ActiveSubspace.squaredExpKernel`, `ActiveSubspace.kernelMatrix`,
  `ActiveSubspace.ngprPrecision`, `ActiveSubspace.gprMean`, `ActiveSubspace.gprPredVar`,
  `ActiveSubspace.HasNonnegPrecisionRowSums`.
  (Notation note: in `draft.tex:226`, `ActiveSubspace.gprPredVar` uses the scalar prior variance
  $k(y, y)$ in the leading term.)
* Section 2.2 (`\label{eq:surroptim}`, `\label{eq:pullback}`, `draft.tex:240-257`):
  `ActiveSubspace.pullbackCompat`, `ActiveSubspace.pullbackCompat_eq_zero_iff`,
  `ActiveSubspace.existsUnique_minNorm_pullback`,
  `ActiveSubspace.constraint_le_zero_of_pullbackCompat_eq_zero`.
* Section 3.1 (`\label{eq:predmean}`, `draft.tex:265-271, 304-311`):
  `ActiveSubspace.biasedMcEstimator`, `ActiveSubspace.biasedGprMean`,
  `ActiveSubspace.gprBiasGain`, `ActiveSubspace.biasedGprMean_eq_add_mul_gprBiasGain`,
  `ActiveSubspace.signedMargin`, `ActiveSubspace.conservativenessProb`.
* Section 4.2 (`draft.tex:507-509`): `ActiveSubspace.unfeasibilityRatio`,
  `ActiveSubspace.prob_unfeasible_le_one_sub_conservativeness`,
  `ActiveSubspace.unfeasibilityRatio_le`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678

namespace ActiveSubspace

/-! ### 3. Squared Exponential Kernel, Noisy GPR, Precision Row Sums, and Biased GPR -/

section SquaredExpAndGPR

variable {α : Type*} {d D s N : ℕ}

/-- Squared exponential covariance kernel $k(y_1, y_2) = \exp(-\theta \|y_1 - y_2\|^2)$. -/
noncomputable def squaredExpKernel (θ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(θ * ‖y₁ - y₂‖ ^ 2))

@[grind =] theorem squaredExpKernel_def (θ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    squaredExpKernel θ y₁ y₂ = Real.exp (-(θ * ‖y₁ - y₂‖ ^ 2)) := rfl

/-- `ActiveSubspace.squaredExpKernel` is strictly positive everywhere. -/
theorem squaredExpKernel_pos (θ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    0 < squaredExpKernel θ y₁ y₂ := Real.exp_pos _

@[simp, grind =] theorem squaredExpKernel_self (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    squaredExpKernel θ y y = 1 := by simp [squaredExpKernel_def]

/-- Symmetry of `ActiveSubspace.squaredExpKernel`. -/
theorem squaredExpKernel_symm (θ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    squaredExpKernel θ y₁ y₂ = squaredExpKernel θ y₂ y₁ := by
  simp [squaredExpKernel_def, norm_sub_rev]

/-- For $\theta \ge 0$, `ActiveSubspace.squaredExpKernel θ y₁ y₂ ≤ 1`. -/
theorem squaredExpKernel_le_one {θ : ℝ} (hθ : 0 ≤ θ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    squaredExpKernel θ y₁ y₂ ≤ 1 := by
  rw [squaredExpKernel_def, Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hθ (sq_nonneg _)

/-- For $\theta > 0$ and $y_1 \ne y_2$, `ActiveSubspace.squaredExpKernel θ y₁ y₂ < 1`. -/
theorem squaredExpKernel_lt_one_of_ne {θ : ℝ} (hθ : 0 < θ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hne : y₁ ≠ y₂) : squaredExpKernel θ y₁ y₂ < 1 := by
  rw [squaredExpKernel_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos hθ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))

/-- Kernel Gram matrix $K_{ij} = k(y_{\mathrm{tr}, i}, y_{\mathrm{tr}, j})$ on $s$ points. -/
def kernelMatrix (k : α → α → ℝ) (yTr : Fin s → α) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ k (yTr i) (yTr j)

theorem kernelMatrix_def (k : α → α → ℝ) (yTr : Fin s → α) :
    kernelMatrix k yTr = Matrix.of fun i j ↦ k (yTr i) (yTr j) := rfl

@[simp, grind =] theorem kernelMatrix_apply (k : α → α → ℝ) (yTr : Fin s → α) (i j : Fin s) :
    kernelMatrix k yTr i j = k (yTr i) (yTr j) := rfl

/-- When $k$ is symmetric, `ActiveSubspace.kernelMatrix k yTr` is symmetric. -/
theorem isSymm_kernelMatrix {k : α → α → ℝ} (hk : ∀ a b, k a b = k b a) (yTr : Fin s → α) :
    (kernelMatrix k yTr).IsSymm := by ext i j; simp [hk]

/-- Noisy GPR precision matrix $M = (K + \sigma^2 I)^{-1} \in \mathbb{R}^{s \times s}$. -/
noncomputable def ngprPrecision (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹

@[grind =] theorem ngprPrecision_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) :
    ngprPrecision k yTr σ = (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹ := rfl

/-- When $k$ is symmetric, `ActiveSubspace.ngprPrecision k yTr σ` is symmetric. -/
theorem isSymm_ngprPrecision {k : α → α → ℝ} (hk : ∀ a b, k a b = k b a)
    (yTr : Fin s → α) (σ : ℝ) : (ngprPrecision k yTr σ).IsSymm := by
  have hsymm : (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ)).IsSymm :=
    (isSymm_kernelMatrix hk yTr).add (Matrix.isSymm_one.smul (σ ^ 2))
  rw [ngprPrecision_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

/-- For $\theta \ge 0$, the squared exponential Gram matrix is positive semidefinite. -/
theorem posSemidef_kernelMatrix_squaredExpKernel (yTr : Fin s → EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 ≤ θ) : (kernelMatrix (squaredExpKernel θ) yTr).PosSemidef := by
  have heq : kernelMatrix (squaredExpKernel θ) yTr =
      fun i j : Fin s ↦ Real.exp (-(θ * ‖yTr i - yTr j‖ ^ 2)) := by ext; rfl
  rw [heq]; exact Matrix.posSemidef_rexp_neg_mul_sq_norm_comp yTr hθ

/-- For $\theta \ge 0$ and $\sigma \ne 0$, $K + \sigma^2 I$ is strictly positive definite for
`ActiveSubspace.squaredExpKernel`. -/
theorem posDef_kernelMatrix_squaredExpKernel_add_sq (yTr : Fin s → EuclideanSpace ℝ (Fin d))
    {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0) :
    (kernelMatrix (squaredExpKernel θ) yTr +
      (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ)).PosDef := by
  simpa [kernelMatrix_def, squaredExpKernel_def] using
    Matrix.posDef_rexp_neg_mul_sq_norm_add_smul_one yTr hθ (sq_pos_of_ne_zero hσ)

/-- For $\theta \ge 0$ and $\sigma \ne 0$, $(K + \sigma^2 I)^{-1}$ is strictly positive definite
for `ActiveSubspace.squaredExpKernel`. -/
theorem posDef_ngprPrecision_squaredExpKernel (yTr : Fin s → EuclideanSpace ℝ (Fin d))
    {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0) :
    (ngprPrecision (squaredExpKernel θ) yTr σ).PosDef :=
  (posDef_kernelMatrix_squaredExpKernel_add_sq yTr hθ hσ).inv

/-- Noisy GPR mean $\mu(y) = k(y, y_{\mathrm{tr}}) (K + \sigma^2 I)^{-1} f_{\mathrm{tr}}$. -/
noncomputable def gprMean (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (fTr : Fin s → ℝ) (y : α) : ℝ :=
  dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fTr)

@[grind =] theorem gprMean_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (y : α) :
    gprMean k yTr σ fTr y = dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fTr) := rfl

@[simp, grind =] theorem gprMean_zero (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) :
    gprMean k yTr σ 0 y = 0 := by simp [gprMean_def]

/-- Noisy GPR predictive variance
$\Sigma(y) = k(y, y) - k(y, y_{\mathrm{tr}}) (K + \sigma^2 I)^{-1} k(y_{\mathrm{tr}}, y)$. -/
noncomputable def gprPredVar (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) : ℝ :=
  k y y - dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fun i ↦ k (yTr i) y)

@[grind =] theorem gprPredVar_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) :
    gprPredVar k yTr σ y =
      k y y - dotProduct (fun i ↦ k y (yTr i))
        (ngprPrecision k yTr σ *ᵥ fun i ↦ k (yTr i) y) := rfl

/-- **Bridge from `ActiveSubspace.gprMean` to `ProbabilityTheory.simpleKrigingMean`** at zero prior
mean when $k$ is symmetric. -/
theorem gprMean_eq_simpleKrigingMean {k : α → α → ℝ} (hk : ∀ a b, k a b = k b a)
    (yTr : Fin s → α) (σ : ℝ) (fTr : Fin s → ℝ) (y : α) :
    gprMean k yTr σ fTr y =
      ProbabilityTheory.simpleKrigingMean
        (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))
        (fun i ↦ k y (yTr i)) fTr 0 := by
  rw [gprMean_def, ProbabilityTheory.simpleKrigingMean_def, zero_add, zero_smul, sub_zero,
    ← ngprPrecision_def]
  have hsymm := (isSymm_ngprPrecision hk yTr σ).eq
  calc
    dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fTr)
      = dotProduct (Matrix.vecMul (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ)) fTr :=
        Matrix.dotProduct_mulVec (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ) fTr
    _ = dotProduct ((ngprPrecision k yTr σ)ᵀ *ᵥ fun i ↦ k y (yTr i)) fTr := by
        rw [Matrix.mulVec_transpose]
    _ = dotProduct (ngprPrecision k yTr σ *ᵥ fun i ↦ k y (yTr i)) fTr := by rw [hsymm]
    _ = dotProduct fTr (ngprPrecision k yTr σ *ᵥ fun i ↦ k y (yTr i)) := dotProduct_comm _ _

/-- **Bridge from `ActiveSubspace.gprPredVar` to `ProbabilityTheory.simpleKrigingVar`** when $k$ is
symmetric and $k(y, y) = 1$. -/
theorem gprPredVar_eq_simpleKrigingVar_of_diag_one {k : α → α → ℝ} (hk : ∀ a b, k a b = k b a)
    (yTr : Fin s → α) (σ : ℝ) {y : α} (hy : k y y = 1) :
    gprPredVar k yTr σ y =
      ProbabilityTheory.simpleKrigingVar
        (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))
        (fun i ↦ k y (yTr i)) 1 := by
  rw [gprPredVar_def, ProbabilityTheory.simpleKrigingVar_def, hy, one_mul, ← ngprPrecision_def]
  have hvec : (fun i ↦ k (yTr i) y) = fun i ↦ k y (yTr i) := funext fun i ↦ hk (yTr i) y
  rw [hvec]

/-- Specialization of `ActiveSubspace.gprPredVar_eq_simpleKrigingVar_of_diag_one` to
`ActiveSubspace.squaredExpKernel`. -/
theorem gprPredVar_squaredExpKernel_eq_simpleKrigingVar (θ : ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gprPredVar (squaredExpKernel θ) yTr σ y =
      ProbabilityTheory.simpleKrigingVar
        (kernelMatrix (squaredExpKernel θ) yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))
        (fun i ↦ squaredExpKernel θ y (yTr i)) 1 :=
  gprPredVar_eq_simpleKrigingVar_of_diag_one (squaredExpKernel_symm θ) yTr σ
    (squaredExpKernel_self θ y)

/-- **Precision row-sum nonnegativity condition**: $\sum_{j=1}^s M_{ij} \ge 0$ for every row $i$ of
$M = (K + \sigma^2 I)^{-1}$. -/
def HasNonnegPrecisionRowSums (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) : Prop :=
  ∀ i : Fin s, 0 ≤ ∑ j : Fin s, ngprPrecision k yTr σ i j

theorem hasNonnegPrecisionRowSums_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) :
    HasNonnegPrecisionRowSums k yTr σ =
      (∀ i : Fin s, 0 ≤ ∑ j : Fin s, ngprPrecision k yTr σ i j) := rfl

@[simp, grind =] theorem hasNonnegPrecisionRowSums_iff {k : α → α → ℝ}
    {yTr : Fin s → α} {σ : ℝ} :
    HasNonnegPrecisionRowSums k yTr σ ↔
      ∀ i : Fin s, 0 ≤ ∑ j : Fin s, ngprPrecision k yTr σ i j := Iff.rfl

/-- **Positive instance of `ActiveSubspace.HasNonnegPrecisionRowSums` ($s = 1$)**: holds whenever
$k(y_{\mathrm{tr},0}, y_{\mathrm{tr},0}) + \sigma^2 > 0$. -/
theorem hasNonnegPrecisionRowSums_fin_one {k : α → α → ℝ}
    {yTr : Fin 1 → α} {σ : ℝ} (hpos : 0 < k (yTr 0) (yTr 0) + σ ^ 2) :
    HasNonnegPrecisionRowSums k yTr σ := by
  intro i; fin_cases i
  simp only [Fin.sum_univ_one, ngprPrecision_def]
  let A : Matrix (Fin 1) (Fin 1) ℝ := kernelMatrix k yTr + (σ ^ 2) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (k (yTr 0) (yTr 0) + σ ^ 2)⁻¹
  have hAB : A * B = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [A, B, Matrix.mul_apply, mul_inv_cancel₀ hpos.ne']
  change 0 ≤ A⁻¹ 0 0
  rw [Matrix.inv_eq_right_inv hAB]
  exact inv_nonneg.mpr hpos.le

/-- **Positive instance of `ActiveSubspace.HasNonnegPrecisionRowSums` ($s = 2$, squared exponential
kernel)**: for $\theta \ge 0$ and $\sigma \ne 0 \vee (\theta > 0 \wedge y_{\mathrm{tr},0} \ne
y_{\mathrm{tr},1})$, both row sums of $(K + \sigma^2 I)^{-1}$ are strictly positive. -/
theorem hasNonnegPrecisionRowSums_fin_two_squaredExpKernel
    {yTr : Fin 2 → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ)
    (hreg : σ ≠ 0 ∨ (0 < θ ∧ yTr 0 ≠ yTr 1)) :
    HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ := by
  let a : ℝ := 1 + σ ^ 2
  let r : ℝ := squaredExpKernel θ (yTr 0) (yTr 1)
  have hr_pos : 0 < r := squaredExpKernel_pos θ (yTr 0) (yTr 1)
  have hr_lt_a : r < a := by
    rcases hreg with hσ | ⟨hθ_pos, hne⟩
    · linarith [squaredExpKernel_le_one hθ (yTr 0) (yTr 1), sq_pos_of_ne_zero hσ]
    · linarith [squaredExpKernel_lt_one_of_ne hθ_pos hne, sq_nonneg σ]
  have hdet_pos : 0 < a ^ 2 - r ^ 2 := by nlinarith
  let A : Matrix (Fin 2) (Fin 2) ℝ := kernelMatrix (squaredExpKernel θ) yTr + (σ ^ 2) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then a / (a ^ 2 - r ^ 2) else -r / (a ^ 2 - r ^ 2)
  have hA00 : A 0 0 = a := by simp [A, a]
  have hA11 : A 1 1 = a := by simp [A, a]
  have hA01 : A 0 1 = r := by simp [A, r]
  have hA10 : A 1 0 = r := by simp [A, r, squaredExpKernel_symm]
  have hAB : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, B, hA00, hA11, hA01, hA10] <;>
      field_simp [hdet_pos.ne'] <;> ring
  have hB00 : B 0 0 = a / (a ^ 2 - r ^ 2) := by simp [B]
  have hB01 : B 0 1 = -r / (a ^ 2 - r ^ 2) := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp [B, hne]
  have hB10 : B 1 0 = -r / (a ^ 2 - r ^ 2) := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [B, hne]
  have hB11 : B 1 1 = a / (a ^ 2 - r ^ 2) := by simp [B]
  have hpos_row : 0 ≤ a / (a ^ 2 - r ^ 2) + -r / (a ^ 2 - r ^ 2) := by
    have heq : a / (a ^ 2 - r ^ 2) + -r / (a ^ 2 - r ^ 2) = (a - r) / (a ^ 2 - r ^ 2) := by ring
    rw [heq]; exact div_nonneg (by linarith) hdet_pos.le
  intro i
  change 0 ≤ ∑ j : Fin 2, A⁻¹ i j
  rw [Matrix.inv_eq_right_inv hAB]
  fin_cases i
  · simpa only [Fin.sum_univ_two, Fin.zero_eta, hB00, hB01] using hpos_row
  · simpa only [Fin.sum_univ_two, Fin.mk_one, hB10, hB11, add_comm] using hpos_row

/-- **Negative benchmark for `ActiveSubspace.HasNonnegPrecisionRowSums` ($s = 3$)**: there exist
$\theta > 0$, $\sigma > 0$, and three distinct collinear points in $\mathbb{R}^1$ whose middle row
sum in $(K + \sigma^2 I)^{-1}$ equals $-496 / 1393 < 0$. -/
theorem exists_not_hasNonnegPrecisionRowSums_fin_three_squaredExpKernel :
    ∃ (θ σ : ℝ) (yTr : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      0 < θ ∧ 0 < σ ∧ Function.Injective yTr ∧
        ∑ j : Fin 3, ngprPrecision (squaredExpKernel θ) yTr σ 1 j < 0 ∧
          ¬ HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ := by
  let θ : ℝ := Real.log (4 / 3)
  let σ : ℝ := 1 / 4
  let yTr : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![EuclideanSpace.single 0 (-1), 0, EuclideanSpace.single 0 1]
  have hθ : 0 < θ := Real.log_pos (by norm_num)
  have hσ : 0 < σ := by norm_num [σ]
  have hinj : Function.Injective yTr := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [yTr] at h0 ⊢ <;> norm_num at h0
  have hnorm01 : ‖yTr 0 - yTr 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [yTr]
  have hnorm12 : ‖yTr 1 - yTr 2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [yTr]
  have hnorm02 : ‖yTr 0 - yTr 2‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [yTr]; norm_num
  have hk01 : squaredExpKernel θ (yTr 0) (yTr 1) = 3 / 4 := by
    rw [squaredExpKernel_def, hnorm01, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hk10 : squaredExpKernel θ (yTr 1) (yTr 0) = 3 / 4 := by rw [squaredExpKernel_symm, hk01]
  have hk12 : squaredExpKernel θ (yTr 1) (yTr 2) = 3 / 4 := by
    rw [squaredExpKernel_def, hnorm12, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hk21 : squaredExpKernel θ (yTr 2) (yTr 1) = 3 / 4 := by rw [squaredExpKernel_symm, hk12]
  have hk02 : squaredExpKernel θ (yTr 0) (yTr 2) = 81 / 256 := by
    have hexp : -(θ * 4) = (4 : ℕ) * (-θ) := by push_cast; ring
    rw [squaredExpKernel_def, hnorm02, hexp, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hk20 : squaredExpKernel θ (yTr 2) (yTr 0) = 81 / 256 := by rw [squaredExpKernel_symm, hk02]
  let A : Matrix (Fin 3) (Fin 3) ℝ := kernelMatrix (squaredExpKernel θ) yTr + (σ ^ 2) • 1
  have hA_det : IsUnit A.det :=
    A.isUnit_iff_isUnit_det.mp
      (posDef_kernelMatrix_squaredExpKernel_add_sq yTr hθ.le hσ.ne').isUnit
  let w : Fin 3 → ℝ := ![1280 / 1393, -496 / 1393, 1280 / 1393]
  have hAw : A *ᵥ w = fun _ ↦ 1 := by
    ext i; fin_cases i <;>
      simp [A, w, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        hk01, hk10, hk12, hk21, hk02, hk20] <;> norm_num
  have hinv_w : ngprPrecision (squaredExpKernel θ) yTr σ *ᵥ (fun _ ↦ 1) = w := by
    change A⁻¹ *ᵥ (fun _ ↦ 1) = w
    rw [← hAw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
  have hrow1 : ∑ j : Fin 3, ngprPrecision (squaredExpKernel θ) yTr σ 1 j < 0 := by
    have h1 := congrFun hinv_w 1
    simp only [Matrix.mulVec, dotProduct, mul_one, w, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    rw [h1]; norm_num
  exact ⟨θ, σ, yTr, hθ, hσ, hinj, hrow1, fun hpos ↦ by linarith [hpos 1]⟩

/-- Biased Monte Carlo estimator $f_{\mathrm{MC}}^{(\beta)}(y) = f_{\mathrm{MC}}(y) + \beta$. -/
noncomputable def biasedMcEstimator (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N → EuclideanSpace ℝ (Fin (D - d))) : ℝ :=
  mcEstimator hd W f y zSamples + β

@[grind =] theorem biasedMcEstimator_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N → EuclideanSpace ℝ (Fin (D - d))) :
    biasedMcEstimator hd W f β y zSamples = mcEstimator hd W f y zSamples + β := rfl

@[simp, grind =] theorem biasedMcEstimator_zero (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N → EuclideanSpace ℝ (Fin (D - d))) :
    biasedMcEstimator hd W f 0 y zSamples = mcEstimator hd W f y zSamples := by
  simp [biasedMcEstimator_def]

/-- Biased GPR predictive mean $\mu^{(\beta)}(y)$ trained on $f_{\mathrm{tr}} + \beta\mathbf{1}$. -/
noncomputable def biasedGprMean (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (β : ℝ) (y : α) : ℝ :=
  gprMean k yTr σ (fTr + fun _ ↦ β) y

@[grind =] theorem biasedGprMean_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (β : ℝ) (y : α) :
    biasedGprMean k yTr σ fTr β y = gprMean k yTr σ (fTr + fun _ ↦ β) y := rfl

@[simp, grind =] theorem biasedGprMean_zero (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (y : α) : biasedGprMean k yTr σ fTr 0 y = gprMean k yTr σ fTr y := by
  have h0 : (fTr + fun _ : Fin s ↦ (0 : ℝ)) = fTr := by ext; simp
  rw [biasedGprMean_def, h0]

/-- GPR bias gain factor $V(y) = k(y, y_{\mathrm{tr}}) (K + \sigma^2 I)^{-1} \mathbf{1}$. -/
noncomputable def gprBiasGain (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) : ℝ :=
  dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fun _ ↦ 1)

@[grind =] theorem gprBiasGain_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) :
    gprBiasGain k yTr σ y =
      dotProduct (fun i ↦ k y (yTr i)) (ngprPrecision k yTr σ *ᵥ fun _ ↦ 1) := rfl

/-- Expansion of `ActiveSubspace.gprBiasGain` via precision row sums. -/
theorem gprBiasGain_eq_sum_rowSums (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (y : α) :
    gprBiasGain k yTr σ y =
      ∑ i : Fin s, k y (yTr i) * ∑ j : Fin s, ngprPrecision k yTr σ i j := by
  simp [gprBiasGain_def, dotProduct, Matrix.mulVec]

/-- Nonnegativity of `ActiveSubspace.gprBiasGain` under `ActiveSubspace.HasNonnegPrecisionRowSums`
and nonnegative kernel evaluations. -/
theorem gprBiasGain_nonneg {k : α → α → ℝ} {yTr : Fin s → α} {σ : ℝ}
    (hpos : HasNonnegPrecisionRowSums k yTr σ) {y : α} (hk : ∀ i : Fin s, 0 ≤ k y (yTr i)) :
    0 ≤ gprBiasGain k yTr σ y := by
  rw [gprBiasGain_eq_sum_rowSums]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (hpos i)

/-- **Biased GPR predictive mean decomposition**:
$\mu^{(\beta)}(y) = \mu(y) + \beta\,k(y, y_{\mathrm{tr}}) (K + \sigma^2 I)^{-1} \mathbf{1}$. -/
theorem biasedGprMean_eq_add_mul_gprBiasGain (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (β : ℝ) (y : α) :
    biasedGprMean k yTr σ fTr β y = gprMean k yTr σ fTr y + β * gprBiasGain k yTr σ y := by
  have hconst : (fun _ : Fin s ↦ β) = β • (fun _ : Fin s ↦ (1 : ℝ)) := by ext; simp
  rw [biasedGprMean_def, gprMean_def, gprMean_def, gprBiasGain_def, hconst,
    Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Signed conservativeness margin $S^{(\beta)}(x) = \mu^{(\beta)}(W_1^\top x) - f(x)$. -/
noncomputable def signedMargin (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  biasedGprMean k yTr σ fTr β (activeProj hd W x) - f x

@[grind =] theorem signedMargin_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    signedMargin hd W k yTr σ fTr f β x =
      biasedGprMean k yTr σ fTr β (activeProj hd W x) - f x := rfl

/-- Affine decomposition $S^{(\beta)}(x) = S^{(0)}(x) + \beta\,V(W_1^\top x)$. -/
theorem signedMargin_eq_zero_add_mul_gprBiasGain (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    signedMargin hd W k yTr σ fTr f β x =
      signedMargin hd W k yTr σ fTr f 0 x + β * gprBiasGain k yTr σ (activeProj hd W x) := by
  rw [signedMargin_def, signedMargin_def, biasedGprMean_zero, biasedGprMean_eq_add_mul_gprBiasGain]
  ring

/-- Conservativeness probability $\psi(\beta) = \mu_\rho(\{x \mid S^{(\beta)}(x) > 0\})$. -/
noncomputable def conservativenessProb (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) : ℝ :=
  (rhoMeasure ρ).real {x | 0 < signedMargin hd W k yTr σ fTr f β x}

@[grind =] theorem conservativenessProb_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : ℝ) :
    conservativenessProb hd W ρ k yTr σ fTr f β =
      (rhoMeasure ρ).real {x | 0 < signedMargin hd W k yTr σ fTr f β x} := rfl

end SquaredExpAndGPR

/-! ### 4. Active Subspace Optimization, Pullback, and Unfeasibility Bounds -/

section PullbackAndOptimization

variable {dF dG D : ℕ}

/-- Pullback compatibility residual
$c(y_F, y_G; x^*) = \|y_F - U_1^\top x^*\| + \|y_G - W_1^\top x^*\| + \mathrm{dist}(x^*, X)$. -/
noncomputable def pullbackCompat (X : Set (EuclideanSpace ℝ (Fin D)))
    (projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF))
    (projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG))
    (yF : EuclideanSpace ℝ (Fin dF)) (yG : EuclideanSpace ℝ (Fin dG))
    (xStar : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖yF - projF xStar‖ + ‖yG - projG xStar‖ + Metric.infDist xStar X

@[grind =] theorem pullbackCompat_def (X : Set (EuclideanSpace ℝ (Fin D)))
    (projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF))
    (projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG))
    (yF : EuclideanSpace ℝ (Fin dF)) (yG : EuclideanSpace ℝ (Fin dG))
    (xStar : EuclideanSpace ℝ (Fin D)) :
    pullbackCompat X projF projG yF yG xStar =
      ‖yF - projF xStar‖ + ‖yG - projG xStar‖ + Metric.infDist xStar X := rfl

/-- `ActiveSubspace.pullbackCompat` is nonnegative. -/
theorem pullbackCompat_nonneg (X : Set (EuclideanSpace ℝ (Fin D)))
    (projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF))
    (projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG))
    (yF : EuclideanSpace ℝ (Fin dF)) (yG : EuclideanSpace ℝ (Fin dG))
    (xStar : EuclideanSpace ℝ (Fin D)) : 0 ≤ pullbackCompat X projF projG yF yG xStar :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) Metric.infDist_nonneg

/-- **Characterization of zero pullback compatibility residual** on a nonempty closed domain $X$. -/
theorem pullbackCompat_eq_zero_iff {X : Set (EuclideanSpace ℝ (Fin D))}
    (hClosed : IsClosed X) (hX : X.Nonempty)
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {yF : EuclideanSpace ℝ (Fin dF)} {yG : EuclideanSpace ℝ (Fin dG)}
    {xStar : EuclideanSpace ℝ (Fin D)} :
    pullbackCompat X projF projG yF yG xStar = 0 ↔
      xStar ∈ X ∧ projF xStar = yF ∧ projG xStar = yG := by
  rw [pullbackCompat_def]
  have h1 : 0 ≤ ‖yF - projF xStar‖ := norm_nonneg _
  have h2 : 0 ≤ ‖yG - projG xStar‖ := norm_nonneg _
  have h3 : 0 ≤ Metric.infDist xStar X := Metric.infDist_nonneg
  constructor
  · intro h0
    exact ⟨(hClosed.mem_iff_infDist_zero hX).mpr (by linarith),
      (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))).symm,
      (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))).symm⟩
  · rintro ⟨hx, rfl, rfl⟩
    rw [sub_self, norm_zero, sub_self, norm_zero, (hClosed.mem_iff_infDist_zero hX).mp hx]; ring

/-- Joint pullback fiber $\{x \in X \mid U_1^\top x = y_F \text{ and } W_1^\top x = y_G\}$. -/
def pullbackFiber (X : Set (EuclideanSpace ℝ (Fin D)))
    (projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF))
    (projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG))
    (yF : EuclideanSpace ℝ (Fin dF)) (yG : EuclideanSpace ℝ (Fin dG)) :
    Set (EuclideanSpace ℝ (Fin D)) := {x ∈ X | projF x = yF ∧ projG x = yG}

@[grind =] theorem pullbackFiber_def (X : Set (EuclideanSpace ℝ (Fin D)))
    (projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF))
    (projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG))
    (yF : EuclideanSpace ℝ (Fin dF)) (yG : EuclideanSpace ℝ (Fin dG)) :
    pullbackFiber X projF projG yF yG = {x ∈ X | projF x = yF ∧ projG x = yG} := rfl

@[simp, grind =] theorem mem_pullbackFiber_iff {X : Set (EuclideanSpace ℝ (Fin D))}
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {yF : EuclideanSpace ℝ (Fin dF)} {yG : EuclideanSpace ℝ (Fin dG)}
    {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ pullbackFiber X projF projG yF yG ↔ x ∈ X ∧ projF x = yF ∧ projG x = yG := Iff.rfl

private theorem existsUnique_min_norm_sq_of_closed_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    ∃! xStar : E, xStar ∈ K ∧ ∀ x ∈ K, ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨xStar, hxStar_mem, hxStar_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv 0
  have hxStar_min : ∀ x ∈ K, ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x hx ↦ by
    have hbdd : BddBelow (range fun w : K ↦ ‖(0 : E) - w‖) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    have hsub : ‖(0 : E) - xStar‖ ≤ ‖(0 : E) - (⟨x, hx⟩ : K)‖ :=
      hxStar_inf.trans_le (ciInf_le hbdd ⟨x, hx⟩)
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hsub) 2
  refine ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, ?_⟩
  rintro yStar ⟨hyStar_mem, hyStar_min⟩
  have hsq_eq : ‖yStar‖ ^ 2 = ‖xStar‖ ^ 2 :=
    le_antisymm (hyStar_min xStar hxStar_mem) (hxStar_min yStar hyStar_mem)
  let m : E := (1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • xStar
  have hm_ge : ‖xStar‖ ^ 2 ≤ ‖m‖ ^ 2 :=
    hxStar_min m (hK_conv hyStar_mem hxStar_mem (by norm_num) (by norm_num) (by norm_num))
  have hsum_eq : yStar + xStar = (2 : ℝ) • m := by simp only [m, smul_add, smul_smul]; norm_num
  have hsum_sq : ‖yStar + xStar‖ ^ 2 = 4 * ‖m‖ ^ 2 := by
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hpar := parallelogram_law_with_norm ℝ yStar xStar
  have hdiff_zero : ‖yStar - xStar‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hpar, hsum_sq, hm_ge, hsq_eq]) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- **Existence and uniqueness of the minimum-norm active-subspace pullback** on a closed convex
domain $X \subseteq \mathbb{R}^D$ when the joint fiber is nonempty. -/
theorem existsUnique_minNorm_pullback {X : Set (EuclideanSpace ℝ (Fin D))}
    (hClosed : IsClosed X) (hConv : Convex ℝ X)
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {yF : EuclideanSpace ℝ (Fin dF)} {yG : EuclideanSpace ℝ (Fin dG)}
    (hFiber : (pullbackFiber X projF projG yF yG).Nonempty) :
    ∃! xStar : EuclideanSpace ℝ (Fin D),
      xStar ∈ pullbackFiber X projF projG yF yG ∧
        ∀ x ∈ pullbackFiber X projF projG yF yG, ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hK_eq : pullbackFiber X projF projG yF yG = X ∩ (projF ⁻¹' {yF} ∩ projG ⁻¹' {yG}) := by
    ext; simp
  have hK_closed : IsClosed (pullbackFiber X projF projG yF yG) := by
    rw [hK_eq]
    exact hClosed.inter ((isClosed_singleton.preimage projF.continuous).inter
      (isClosed_singleton.preimage projG.continuous))
  have hK_conv : Convex ℝ (pullbackFiber X projF projG yF yG) := by
    rintro x₁ ⟨hx₁, hF₁, hG₁⟩ x₂ ⟨hx₂, hF₂, hG₂⟩ a b ha hb hab
    refine ⟨hConv hx₁ hx₂ ha hb hab, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hF₁, hF₂, ← add_smul, hab, one_smul]
    · rw [map_add, map_smul, map_smul, hG₁, hG₂, ← add_smul, hab, one_smul]
  exact existsUnique_min_norm_sq_of_closed_convex hFiber hK_closed hK_conv

/-- **Exact constraint satisfaction of compatible conservative active-subspace pullbacks**: if
$x \mapsto \tilde{g}(W_1^\top x)$ is conservative for $G$ on a nonempty closed $X$,
$c(y_F, y_G; x^*) = 0$, and $\tilde{g}(y_G) \le 0$, then $G(x^*) \le 0$. -/
theorem constraint_le_zero_of_pullbackCompat_eq_zero {X : Set (EuclideanSpace ℝ (Fin D))}
    (hClosed : IsClosed X) (hX : X.Nonempty)
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {G : EuclideanSpace ℝ (Fin D) → ℝ} {gSurr : EuclideanSpace ℝ (Fin dG) → ℝ}
    {yF : EuclideanSpace ℝ (Fin dF)} {yG : EuclideanSpace ℝ (Fin dG)}
    {xStar : EuclideanSpace ℝ (Fin D)}
    (hCons : Optimization.IsConservativeSurrogate X G (fun x ↦ gSurr (projG x)))
    (hCompat : pullbackCompat X projF projG yF yG xStar = 0) (hg : gSurr yG ≤ 0) : G xStar ≤ 0 := by
  obtain ⟨hx, _, hG_eq⟩ := (pullbackCompat_eq_zero_iff hClosed hX).mp hCompat
  exact (hCons xStar hx).trans (by simpa only [hG_eq] using hg)

/-- Admissibility form of `ActiveSubspace.constraint_le_zero_of_pullbackCompat_eq_zero`: the
compatible pullback $x^*$ lies in `Optimization.feasibleSet X G`. -/
theorem mem_feasibleSet_of_pullbackCompat_eq_zero {X : Set (EuclideanSpace ℝ (Fin D))}
    (hClosed : IsClosed X) (hX : X.Nonempty)
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {G : EuclideanSpace ℝ (Fin D) → ℝ} {gSurr : EuclideanSpace ℝ (Fin dG) → ℝ}
    {yF : EuclideanSpace ℝ (Fin dF)} {yG : EuclideanSpace ℝ (Fin dG)}
    {xStar : EuclideanSpace ℝ (Fin D)}
    (hCons : Optimization.IsConservativeSurrogate X G (fun x ↦ gSurr (projG x)))
    (hCompat : pullbackCompat X projF projG yF yG xStar = 0) (hg : gSurr yG ≤ 0) :
    xStar ∈ Optimization.feasibleSet X G :=
  ⟨((pullbackCompat_eq_zero_iff hClosed hX).mp hCompat).1,
    constraint_le_zero_of_pullbackCompat_eq_zero hClosed hX hCons hCompat hg⟩

/-- Unfeasibility ratio $P(G(x) \ge 0 \wedge \tilde{G}(x) \le 0) / P(\tilde{G}(x) \le 0)$. -/
noncomputable def unfeasibilityRatio {α : Type*} [MeasurableSpace α] (P : Measure α)
    (G Gsurr : α → ℝ) : ℝ :=
  P.real {x | 0 ≤ G x ∧ Gsurr x ≤ 0} / P.real {x | Gsurr x ≤ 0}

@[grind =] theorem unfeasibilityRatio_def {α : Type*} [MeasurableSpace α] (P : Measure α)
    (G Gsurr : α → ℝ) :
    unfeasibilityRatio P G Gsurr =
      P.real {x | 0 ≤ G x ∧ Gsurr x ≤ 0} / P.real {x | Gsurr x ≤ 0} := rfl

/-- **Unfeasibility probability bound**: for any probability measure $P$,
$P(G(x) \ge 0 \wedge \tilde{G}(x) \le 0) \le 1 - P(\tilde{G}(x) - G(x) > 0)$. -/
theorem prob_unfeasible_le_one_sub_conservativeness {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {G Gsurr : α → ℝ}
    (hMeas : MeasurableSet {x | 0 < Gsurr x - G x}) :
    P.real {x | 0 ≤ G x ∧ Gsurr x ≤ 0} ≤ 1 - P.real {x | 0 < Gsurr x - G x} := by
  let S : Set α := {x | 0 < Gsurr x - G x}
  have hsub : {x | 0 ≤ G x ∧ Gsurr x ≤ 0} ⊆ Sᶜ := by
    rintro x ⟨hG, hGs⟩ hpos; simp only [S, mem_ofPred_eq] at hpos; linarith
  have hmono : P.real {x | 0 ≤ G x ∧ Gsurr x ≤ 0} ≤ P.real Sᶜ :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hcompl : P.real Sᶜ = 1 - P.real S := by
    simp only [Measure.real]
    rw [measure_compl hMeas (measure_ne_top P S),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ S)) (measure_ne_top P univ),
      measure_univ, ENNReal.toReal_one]
  exact hmono.trans_eq hcompl

/-- Conditional `ActiveSubspace.unfeasibilityRatio` bound when $P(\tilde{G}(x) \le 0) > 0$. -/
theorem unfeasibilityRatio_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {G Gsurr : α → ℝ}
    (hMeas : MeasurableSet {x | 0 < Gsurr x - G x}) (hFeasPos : 0 < P.real {x | Gsurr x ≤ 0}) :
    unfeasibilityRatio P G Gsurr ≤
      (1 - P.real {x | 0 < Gsurr x - G x}) / P.real {x | Gsurr x ≤ 0} := by
  rw [unfeasibilityRatio_def]
  exact div_le_div_of_nonneg_right (prob_unfeasible_le_one_sub_conservativeness P hMeas) hFeasPos.le

end PullbackAndOptimization

end ActiveSubspace
end Papers.arxiv_2403_15678
