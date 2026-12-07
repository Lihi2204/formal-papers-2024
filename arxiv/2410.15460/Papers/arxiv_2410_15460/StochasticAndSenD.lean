module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahrad Mohammadzadeh, Juan David Guerra,
   Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi, "Hallucination Detox: Sensitivity
   Dropout (SenD) for Large Language Model Training", arXiv:2410.15460 (v5),
   https://arxiv.org/abs/2410.15460, DOI: https://doi.org/10.18653/v1/2025.acl-long.276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15460.Defs
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Efficient EigenScore (EES) Stochastic Algorithm and Sensitivity Dropout (SenD)

Formalization of Algorithm 1 (`alg:ees`), Appendix B.3 (`section:stochastic`), and Algorithm 2
(`alg:send`) from Mohammadzadeh et al. (`arXiv:2410.15460v5`), proved under standard Lean axioms:

1. **Embedding standardization & spectral scaling**: Row-wise mean/standard-deviation normalization
   (`columnMean`, `columnStd`, `standardizeRows`), singular-value rescaling (`euclideanOpNorm`,
   `scaleByMaxSingular`, `scaledGramMatrix`), positive semidefiniteness, spectral containment in
   `[0, 1] ⊆ [-1, 1]` (`eigenvalues_scaledGramMatrix_mem_Icc`), and proof that unregularized
   `scaledGramMatrix (standardizeRows E) σ` is always singular (`det = 0`, eigenvalue `0`,
   `scaledGramMatrix_standardizeRows_not_posDef`).
2. **Matrix-vector Chebyshev recurrence**: Iterative `O(d K)` matrix-vector Chebyshev evaluation
   (`chebyshevMatVec`), equivalence to `Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m) *ᵥ z`
   (`chebyshevMatVec_eq_aeval_mulVec`), factored Gram step (`chebyshevMatVec_gram_step`), and
   operator/Frobenius norm bounds on `T_m(C)` when the spectrum of `C` lies in `[-1, 1]`.
3. **Stochastic trace estimation**: Gaussian Hutchinson estimator `stochasticDosCoeff` for DOS
   moments `d_m`, equivalence to Chebyshev matvec inner products, unbiasedness
   (`integral_stochasticDosCoeff_eq_inv_card_trace_gaussian`), and finite-sample Hanson-Wright tail
   concentration (`measureReal_abs_stochasticDosCoeff_sub_ge_le_gaussian`).
4. **Sensitivity Dropout (SenD) & joint non-vacuity witness**: Checkpoint-averaged variability
   `avgVariability` (with `avgVariability_off_by_one_counterexample`), top-`k%` drop set
   `sendDropSet`, coordinate masking `dropoutMask` and `applyDropout`, vanishing variability on
   masked coordinates (`variabilityScore_applyDropout_eq_zero_of_mem`), and an explicit
   non-degenerate witness (`exists_ees_and_send_witness`).

## Main declarations

- `Papers.arxiv_2410_15460.columnMean`, `columnStd`, `standardizeRows`, `euclideanOpNorm`,
  `scaleByMaxSingular`, `scaledGramMatrix`.
- `Papers.arxiv_2410_15460.scaledGramMatrix_posSemidef`,
  `Papers.arxiv_2410_15460.eigenvalues_scaledGramMatrix_mem_Icc`,
  `Papers.arxiv_2410_15460.scaledGramMatrix_standardizeRows_not_posDef`,
  `Papers.arxiv_2410_15460.scaledGramMatrix_standardizeRows_det_eq_zero`,
  `Papers.arxiv_2410_15460.exists_eigenvalue_eq_zero_scaledGramMatrix_standardizeRows`.
- `Papers.arxiv_2410_15460.chebyshevMatVec`,
  `Papers.arxiv_2410_15460.chebyshevMatVec_eq_aeval_mulVec`,
  `Papers.arxiv_2410_15460.chebyshevMatVec_gram_step`.
- `Papers.arxiv_2410_15460.stochasticDosCoeff`,
  `Papers.arxiv_2410_15460.stochasticDosCoeff_eq_chebyshevMatVec`,
  `Papers.arxiv_2410_15460.integral_stochasticDosCoeff_eq_inv_card_trace_gaussian`,
  `Papers.arxiv_2410_15460.measureReal_abs_stochasticDosCoeff_sub_ge_le_gaussian`.
- `Papers.arxiv_2410_15460.dropoutMask`, `applyDropout`, `avgVariability`,
  `avgVariability_off_by_one_counterexample`, `sendDropSet`, `applyDropout_idempotent`,
  `applyDropout_zero_of_mem`, `applyDropout_eq_of_not_mem`,
  `variabilityScore_applyDropout_eq_zero_of_mem`, `exists_ees_and_send_witness`.

## Source correspondence

Formalizes Section 3.3 (`alg:ees`, lines 272-307), Section 4 (`alg:send`, lines 423-445), and
Appendix B.3 (`section:stochastic`, lines 706-724) of `main.tex`
(`arXiv:2410.15460v5`).
-/

public section

namespace Papers.arxiv_2410_15460

open scoped Matrix BigOperators ENNReal InnerProductSpace Polynomial ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

section StandardizationAndScaling

/-- Row-wise sample mean `E_mean[r] = K⁻¹ * ∑ j, E r j` across the `K` columns of `E ∈ ℝ^{d ×
K}`. -/
noncomputable def columnMean {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    ℝ :=
  (K : ℝ)⁻¹ * ∑ j : Fin K, E r j

lemma columnMean_def {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    columnMean E = fun r ↦ (K : ℝ)⁻¹ * ∑ j : Fin K, E r j := by
  rfl

@[simp]
lemma columnMean_apply {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    columnMean E r = (K : ℝ)⁻¹ * ∑ j : Fin K, E r j := by
  rfl

/-- Centered entries in each row of `E` sum to zero. -/
theorem sum_sub_columnMean_eq_zero {d K : ℕ} [NeZero K] (E : Matrix (Fin d) (Fin K) ℝ)
    (r : Fin d) :
    ∑ j : Fin K, (E r j - columnMean E r) = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    columnMean_apply, ← mul_assoc, mul_inv_cancel₀ hK, one_mul, sub_self]

/-- Row-wise sample standard deviation `E_std[r] = √(K⁻¹ * ∑ j, (E r j - columnMean E r) ^ 2)`. -/
noncomputable def columnStd {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ j : Fin K, (E r j - columnMean E r) ^ 2)

lemma columnStd_def {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    columnStd E = fun r ↦ Real.sqrt ((K : ℝ)⁻¹ * ∑ j : Fin K, (E r j - columnMean E r) ^ 2) := by
  rfl

@[simp]
lemma columnStd_apply {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    columnStd E r = Real.sqrt ((K : ℝ)⁻¹ * ∑ j : Fin K, (E r j - columnMean E r) ^ 2) := by
  rfl

theorem columnStd_nonneg {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    0 ≤ columnStd E r :=
  Real.sqrt_nonneg _

theorem columnStd_sq {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (r : Fin d) :
    columnStd E r ^ 2 = (K : ℝ)⁻¹ * ∑ j : Fin K, (E r j - columnMean E r) ^ 2 := by
  rw [columnStd_apply, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Row-standardized embedding matrix `E_normalized`, mapping constant rows (`columnStd = 0`)
safely to zero. -/
noncomputable def standardizeRows {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin d) (Fin K) ℝ :=
  Matrix.of fun r j ↦ if columnStd E r = 0 then 0 else (E r j - columnMean E r) / columnStd E r

lemma standardizeRows_def {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    standardizeRows E =
      Matrix.of fun r j ↦
        if columnStd E r = 0 then 0 else (E r j - columnMean E r) / columnStd E r := by
  rfl

@[simp]
lemma standardizeRows_apply {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ)
    (r : Fin d) (j : Fin K) :
    standardizeRows E r j =
      if columnStd E r = 0 then 0 else (E r j - columnMean E r) / columnStd E r := by
  rfl

/-- Every row of `standardizeRows E` has sample mean `0`. -/
theorem columnMean_standardizeRows {d K : ℕ} [NeZero K] (E : Matrix (Fin d) (Fin K) ℝ)
    (r : Fin d) :
    columnMean (standardizeRows E) r = 0 := by
  rw [columnMean_apply]
  by_cases hstd : columnStd E r = 0
  · have hrow : ∀ j : Fin K, standardizeRows E r j = 0 := fun j ↦ by
      rw [standardizeRows_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hstd h)]
    simp_rw [hrow]
    simp
  · have hrow :
        ∀ j : Fin K, standardizeRows E r j = (E r j - columnMean E r) / columnStd E r :=
      fun j ↦ by rw [standardizeRows_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hstd)]
    simp_rw [hrow, ← Finset.sum_div, sum_sub_columnMean_eq_zero E r, zero_div, mul_zero]

/-- Every non-constant row (`columnStd E r ≠ 0`) of `standardizeRows E` has sample standard
deviation `1`. -/
theorem columnStd_standardizeRows_of_ne_zero {d K : ℕ} [NeZero K] (E : Matrix (Fin d) (Fin K) ℝ)
    {r : Fin d} (hstd : columnStd E r ≠ 0) :
    columnStd (standardizeRows E) r = 1 := by
  rw [columnStd_apply, columnMean_standardizeRows E r]
  have hrow :
      ∀ j : Fin K, standardizeRows E r j = (E r j - columnMean E r) / columnStd E r :=
    fun j ↦ by rw [standardizeRows_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hstd)]
  have hsum :
      (K : ℝ)⁻¹ * ∑ j : Fin K, (standardizeRows E r j - 0) ^ 2 = 1 := by
    simp_rw [sub_zero, hrow, div_pow, ← Finset.sum_div, mul_div_assoc', ← columnStd_sq E r]
    exact div_self (pow_ne_zero 2 hstd)
  rw [hsum, Real.sqrt_one]

/-- Euclidean (`ℓ² → ℓ²`) operator norm `σ_max(A)` of a rectangular matrix `A ∈ ℝ^{d × K}`. -/
noncomputable def euclideanOpNorm {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin K) A).toContinuousLinearMap‖

lemma euclideanOpNorm_def {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    euclideanOpNorm A =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin K) A).toContinuousLinearMap‖ := by
  rfl

open scoped Matrix.Norms.L2Operator in
private lemma euclideanOpNorm_eq_l2_opNorm {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    euclideanOpNorm A = ‖A‖ :=
  rfl

theorem euclideanOpNorm_nonneg {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    0 ≤ euclideanOpNorm A :=
  norm_nonneg _

open scoped Matrix.Norms.L2Operator in
theorem euclideanOpNorm_smul {d K : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin K) ℝ) :
    euclideanOpNorm (c • A) = |c| * euclideanOpNorm A := by
  simp only [euclideanOpNorm_eq_l2_opNorm, norm_smul, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
theorem euclideanOpNorm_eq_zero_iff {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    euclideanOpNorm A = 0 ↔ A = 0 := by
  simp only [euclideanOpNorm_eq_l2_opNorm, norm_eq_zero]

open scoped Matrix.Norms.L2Operator in
theorem euclideanOpNorm_pos_of_ne_zero {d K : ℕ} {A : Matrix (Fin d) (Fin K) ℝ} (hA : A ≠ 0) :
    0 < euclideanOpNorm A :=
  lt_of_le_of_ne (euclideanOpNorm_nonneg A) (Ne.symm ((euclideanOpNorm_eq_zero_iff A).not.mpr hA))

/-- Singular-value rescaling `A / σ` (guarded to `0` when `σ ≤ 0`). -/
noncomputable def scaleByMaxSingular {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    Matrix (Fin d) (Fin K) ℝ :=
  if σ ≤ 0 then 0 else σ⁻¹ • A

lemma scaleByMaxSingular_def {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    scaleByMaxSingular A σ = if σ ≤ 0 then 0 else σ⁻¹ • A := by
  rfl

@[simp]
lemma scaleByMaxSingular_apply {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ)
    (r : Fin d) (j : Fin K) :
    scaleByMaxSingular A σ r j = if σ ≤ 0 then 0 else σ⁻¹ * A r j := by
  rw [scaleByMaxSingular_def]
  split_ifs <;> rfl

lemma scaleByMaxSingular_eq_inv_smul {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    scaleByMaxSingular A σ = σ⁻¹ • A := by
  rw [scaleByMaxSingular_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hσ))]

theorem euclideanOpNorm_scaleByMaxSingular_le_one {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hA : euclideanOpNorm A ≤ σ) :
    euclideanOpNorm (scaleByMaxSingular A σ) ≤ 1 := by
  rw [scaleByMaxSingular_eq_inv_smul A hσ, euclideanOpNorm_smul, abs_of_pos (inv_pos.mpr hσ)]
  exact (inv_mul_le_iff₀ hσ).mpr (by simpa using hA)

/-- Scaled Gram matrix `C = (A / σ)ᵀ (A / σ)` used as the Chebyshev operator argument. -/
noncomputable def scaledGramMatrix {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (scaleByMaxSingular A σ)ᵀ * scaleByMaxSingular A σ

lemma scaledGramMatrix_def {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    scaledGramMatrix A σ = (scaleByMaxSingular A σ)ᵀ * scaleByMaxSingular A σ := by
  rfl

theorem scaledGramMatrix_posSemidef {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    (scaledGramMatrix A σ).PosSemidef := by
  rw [scaledGramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem scaledGramMatrix_isHermitian {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    (scaledGramMatrix A σ).IsHermitian :=
  (scaledGramMatrix_posSemidef A σ).1

theorem scaledGramMatrix_isSymm {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    (scaledGramMatrix A σ).IsSymm :=
  scaledGramMatrix_isHermitian A σ

/-- **Spectral Range Theorem**: when `0 < σ` and `euclideanOpNorm A ≤ σ`, every eigenvalue of
`scaledGramMatrix A σ` lies in `[0, 1]`. -/
theorem eigenvalues_scaledGramMatrix_mem_Icc {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hA : euclideanOpNorm A ≤ σ) (i : Fin K) :
    (scaledGramMatrix_isHermitian A σ).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(scaledGramMatrix_posSemidef A σ).eigenvalues_nonneg i, ?_⟩
  set B := scaleByMaxSingular A σ
  set C := scaledGramMatrix A σ
  set hC := scaledGramMatrix_isHermitian A σ
  set v : EuclideanSpace ℝ (Fin K) := hC.eigenvectorBasis i
  have hv_inner : ⟪v, v⟫_ℝ = 1 := hC.eigenvectorBasis.inner_eq_one i
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hv_inner]
    nlinarith [norm_nonneg v]
  have h_eig : ⟪v, C.toEuclideanLin v⟫_ℝ = hC.eigenvalues i := by
    rw [hC.toEuclideanLin_eigenvectorBasis i, inner_smul_right, hv_inner]
    simp
  have h_one : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (B.toEuclideanLin v) =
      B.toEuclideanLin v := by
    ext r
    simp [Matrix.toLpLin_apply]
  have hC_eq : Bᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * B = C := by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  have h_gram : ⟪v, C.toEuclideanLin v⟫_ℝ = ‖B.toEuclideanLin v‖ ^ 2 := by
    rw [← hC_eq, ← Matrix.inner_toEuclideanLin_toEuclideanLin B 1 v, h_one,
      real_inner_self_eq_norm_sq]
  have h_norm_Bv : ‖B.toEuclideanLin v‖ ≤ 1 := by
    have hle :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin K) B).toContinuousLinearMap.le_opNorm
        v
    have hB : euclideanOpNorm B ≤ 1 := euclideanOpNorm_scaleByMaxSingular_le_one A hσ hA
    calc
      ‖B.toEuclideanLin v‖ ≤ euclideanOpNorm B * ‖v‖ := hle
      _ ≤ 1 * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hB zero_le_one
      _ = 1 := one_mul 1
  rw [← h_eig, h_gram]
  nlinarith [norm_nonneg (B.toEuclideanLin v)]

/-- Every eigenvalue of `scaledGramMatrix A σ` lies in the Chebyshev interval `[-1, 1]`. -/
theorem eigenvalues_scaledGramMatrix_mem_Icc_neg_one_one {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hA : euclideanOpNorm A ≤ σ) (i : Fin K) :
    (scaledGramMatrix_isHermitian A σ).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Icc_subset_Icc (by norm_num) le_rfl (eigenvalues_scaledGramMatrix_mem_Icc A hσ hA i)

/-- Specializing `σ = euclideanOpNorm A` for any nonzero matrix `A` places all eigenvalues of
`scaledGramMatrix A (euclideanOpNorm A)` in `[0, 1]`. -/
theorem eigenvalues_scaledGramMatrix_self_mem_Icc {d K : ℕ} {A : Matrix (Fin d) (Fin K) ℝ}
    (hA : A ≠ 0) (i : Fin K) :
    (scaledGramMatrix_isHermitian A (euclideanOpNorm A)).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  eigenvalues_scaledGramMatrix_mem_Icc A (euclideanOpNorm_pos_of_ne_zero hA) le_rfl i

/-- For any embedding matrix `E` whose row-standardized form is nonzero, all eigenvalues of
`scaledGramMatrix (standardizeRows E) (euclideanOpNorm (standardizeRows E))` lie in `[0, 1]`. -/
theorem eigenvalues_scaledGramMatrix_standardizeRows_mem_Icc {d K : ℕ}
    {E : Matrix (Fin d) (Fin K) ℝ} (hE : standardizeRows E ≠ 0) (i : Fin K) :
    (scaledGramMatrix_isHermitian (standardizeRows E)
      (euclideanOpNorm (standardizeRows E))).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  eigenvalues_scaledGramMatrix_self_mem_Icc hE i

/-- For any embedding matrix `E` with `[NeZero K]`,
`scaledGramMatrix (standardizeRows E) σ` is always singular (`det = 0`), has `0` as an eigenvalue,
and is never positive definite, because every row of `standardizeRows E` has sample mean `0`
(`columnMean_standardizeRows`). -/
theorem scaledGramMatrix_standardizeRows_not_posDef {d K : ℕ} [NeZero K]
    (E : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    ¬ (scaledGramMatrix (standardizeRows E) σ).PosDef := by
  intro hpd
  let ones : Fin K → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h ↦ by
    have h0 : ones 0 = (0 : Fin K → ℝ) 0 := congrFun h 0
    simp [ones] at h0
  have hmul : scaleByMaxSingular (standardizeRows E) σ *ᵥ ones = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, scaleByMaxSingular_apply, ones, mul_one, Pi.zero_apply]
    split_ifs
    · simp
    · have hmean : columnMean (standardizeRows E) r = 0 := columnMean_standardizeRows E r
      rw [columnMean_apply, mul_eq_zero] at hmean
      rcases hmean with hK | hsum
      · exact absurd hK (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne K)))
      · rw [← Finset.mul_sum, hsum, mul_zero]
  have hquad :
      dotProduct (star ones) (scaledGramMatrix (standardizeRows E) σ *ᵥ ones) = 0 := by
    rw [scaledGramMatrix_def, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, dotProduct_zero]
  exact (hpd.dotProduct_mulVec_pos hones_ne).ne' hquad

theorem scaledGramMatrix_standardizeRows_det_eq_zero {d K : ℕ} [NeZero K]
    (E : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    (scaledGramMatrix (standardizeRows E) σ).det = 0 := by
  let ones : Fin K → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h ↦ by
    have h0 : ones 0 = (0 : Fin K → ℝ) 0 := congrFun h 0
    simp [ones] at h0
  have hmul_C : scaledGramMatrix (standardizeRows E) σ *ᵥ ones = 0 := by
    rw [scaledGramMatrix_def, ← Matrix.mulVec_mulVec]
    have hB : scaleByMaxSingular (standardizeRows E) σ *ᵥ ones = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, scaleByMaxSingular_apply, ones, mul_one,
        Pi.zero_apply]
      split_ifs
      · simp
      · have hmean : columnMean (standardizeRows E) r = 0 := columnMean_standardizeRows E r
        rw [columnMean_apply, mul_eq_zero] at hmean
        rcases hmean with hK | hsum
        · exact absurd hK (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne K)))
        · rw [← Finset.mul_sum, hsum, mul_zero]
    rw [hB, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨ones, hones_ne, hmul_C⟩

theorem exists_eigenvalue_eq_zero_scaledGramMatrix_standardizeRows {d K : ℕ} [NeZero K]
    (E : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ) :
    ∃ i : Fin K, (scaledGramMatrix_isHermitian (standardizeRows E) σ).eigenvalues i = 0 := by
  have hdet : (scaledGramMatrix (standardizeRows E) σ).det = 0 :=
    scaledGramMatrix_standardizeRows_det_eq_zero E σ
  rw [(scaledGramMatrix_isHermitian (standardizeRows E) σ).det_eq_prod_eigenvalues] at hdet
  simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and] at hdet
  exact hdet

end StandardizationAndScaling

section ChebyshevMatVec

/-- Matrix-vector Chebyshev recurrence `v_m = T_m(C) z`:
`v_0 = z`, `v_1 = C z`, and `v_{m+2} = 2 C v_{m+1} - v_m`. -/
noncomputable def chebyshevMatVec {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ) :
    ℕ → (Fin K → ℝ)
  | 0 => z
  | 1 => C *ᵥ z
  | m + 2 => (2 : ℝ) • (C *ᵥ chebyshevMatVec C z (m + 1)) - chebyshevMatVec C z m

@[simp]
lemma chebyshevMatVec_zero {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ) :
    chebyshevMatVec C z 0 = z := by
  rfl

@[simp]
lemma chebyshevMatVec_one {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ) :
    chebyshevMatVec C z 1 = C *ᵥ z := by
  rfl

@[simp]
lemma chebyshevMatVec_add_two {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ) (m : ℕ) :
    chebyshevMatVec C z (m + 2) =
      (2 : ℝ) • (C *ᵥ chebyshevMatVec C z (m + 1)) - chebyshevMatVec C z m := by
  rfl

/-- **Chebyshev Matrix-Vector Equivalence**: the three-term
matrix-vector recurrence computes `T_m(C) *ᵥ z` for every degree `m : ℕ`. -/
theorem chebyshevMatVec_eq_aeval_mulVec {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (z : Fin K → ℝ) (m : ℕ) :
    chebyshevMatVec C z m = (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) *ᵥ z := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · have hcast : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      have hrec :
          Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        rw [hcast, Polynomial.Chebyshev.T_add_two]
        push_cast
        rfl
      have haeval :
          Polynomial.aeval C (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)) =
            (2 : ℝ) • (C * Polynomial.aeval C (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ))) -
              Polynomial.aeval C (Polynomial.Chebyshev.T ℝ (m : ℤ)) := by
        have h2 :
            (2 : ℝ) • (C * Polynomial.aeval C (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ))) =
              2 * C * Polynomial.aeval C (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) := by
          rw [Algebra.smul_def, mul_assoc, map_ofNat]
        rw [hrec, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X, h2]
      rw [chebyshevMatVec_add_two, haeval, Matrix.sub_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ih (m + 1) (by omega), ih m (by omega)]

/-- Factored `O(d K)` Gram matrix-vector product `(Bᵀ * B) *ᵥ v = Bᵀ *ᵥ (B *ᵥ v)` avoiding
explicit formation of the `K × K` covariance matrix. -/
theorem chebyshevMatVec_gram_step {d K : ℕ} (B : Matrix (Fin d) (Fin K) ℝ) (v : Fin K → ℝ) :
    (Bᵀ * B) *ᵥ v = Bᵀ *ᵥ (B *ᵥ v) :=
  (Matrix.mulVec_mulVec v Bᵀ B).symm

/-- Factored recurrence step for `C = scaledGramMatrix A σ`. -/
theorem chebyshevMatVec_scaledGramMatrix_add_two {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    (σ : ℝ) (z : Fin K → ℝ) (m : ℕ) :
    chebyshevMatVec (scaledGramMatrix A σ) z (m + 2) =
      (2 : ℝ) • ((scaleByMaxSingular A σ)ᵀ *ᵥ
        ((scaleByMaxSingular A σ) *ᵥ chebyshevMatVec (scaledGramMatrix A σ) z (m + 1))) -
      chebyshevMatVec (scaledGramMatrix A σ) z m := by
  rw [chebyshevMatVec_add_two, scaledGramMatrix_def, chebyshevMatVec_gram_step]

private lemma transpose_aeval {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (p : ℝ[X]) :
    (Polynomial.aeval C p)ᵀ = Polynomial.aeval Cᵀ p := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp [map_add, Matrix.transpose_add, hp, hq]
  | monomial n a _ =>
    simp [Algebra.algebraMap_eq_smul_one]

/-- Any real polynomial of a symmetric matrix is symmetric (Hermitian). -/
theorem isHermitian_aeval_chebyshevT {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (m : ℕ) :
    (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_aeval,
    hC.isSymm.eq]

private lemma toEuclideanLin_aeval_eigenvector {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (p : ℝ[X]) (j : Fin K) :
    (Polynomial.aeval C p).toEuclideanLin (hC.eigenvectorBasis j) =
      (p.eval (hC.eigenvalues j)) • hC.eigenvectorBasis j := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext r
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp [map_add, add_smul, hp, hq]
  | monomial n a _ =>
    have hmul : ∀ (M N : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin K)),
        (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := fun M N v ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hpow : ∀ (k : ℕ),
        (C ^ k).toEuclideanLin (hC.eigenvectorBasis j) =
          (hC.eigenvalues j ^ k) • hC.eigenvectorBasis j := by
      intro k
      induction k with
      | zero =>
        ext r
        simp
      | succ k hk =>
        rw [pow_succ, hmul, hC.toEuclideanLin_eigenvectorBasis j]
        simp only [RCLike.ofReal_real_eq_id, id_eq, map_smul, hk, smul_smul, pow_succ, mul_comm]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [LinearEquiv.map_smul, LinearMap.smul_apply, hpow, smul_smul]

/-- When all eigenvalues of a symmetric matrix `C` lie in `[-1, 1]`, every Chebyshev matrix
polynomial `T_m(C)` has Euclidean operator norm at most `1`. -/
theorem euclideanOpNorm_aeval_chebyshevT_le_one {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (hspec : ∀ i : Fin K, hC.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    euclideanOpNorm (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) ≤ 1 := by
  set A := Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)
  set b := hC.eigenvectorBasis
  have hT_le : ∀ j : Fin K, |(Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j)| ≤ 1 := by
    intro j
    rw [← Real.cos_arccos (hspec j).1 (hspec j).2, ← Int.cast_natCast,
      Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  rw [euclideanOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hx : x = ∑ j : Fin K, b.repr x j • b j := (b.sum_repr x).symm
  have hAx :
      A.toEuclideanLin x =
        ∑ j : Fin K,
          (b.repr x j * (Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j)) • b j := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_aeval_eigenvector hC, smul_smul]
  have hnorm_Ax :
      ‖A.toEuclideanLin x‖ ^ 2 =
        ∑ j : Fin K,
          (b.repr x j * (Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j)) ^ 2 := by
    rw [hAx, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin K, (b.repr x j) ^ 2 := by
    conv_lhs => rw [hx, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  have hsum_le :
      ∑ j : Fin K, (b.repr x j * (Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j)) ^ 2 ≤
        ∑ j : Fin K, (b.repr x j) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]
    have hsq : (Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((Polynomial.Chebyshev.T ℝ m).eval (hC.eigenvalues j)), hT_le j]
    exact mul_le_of_le_one_right (sq_nonneg _) hsq
  change ‖A.toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

/-- Any matrix `A ∈ ℝ^{d × K}` with `euclideanOpNorm A ≤ 1` has squared Frobenius norm at most
`K`. -/
theorem sum_sq_le_card_of_euclideanOpNorm_le_one {d K : ℕ} {A : Matrix (Fin d) (Fin K) ℝ}
    (hA : euclideanOpNorm A ≤ 1) :
    ∑ i : Fin d, ∑ j : Fin K, A i j ^ 2 ≤ (K : ℝ) := by
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin K, ∑ i : Fin d, A i j ^ 2 ≤ ∑ _j : Fin K, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set e : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have he : ‖e‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp [e, Pi.single_apply]
      have hcol : ∑ i : Fin d, A i j ^ 2 = ‖A.toEuclideanLin e‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        simp [e, Matrix.toLpLin_apply]
      have hle :=
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin K) A).toContinuousLinearMap.le_opNorm
          e
      have hnorm : ‖A.toEuclideanLin e‖ ≤ 1 := by
        calc
          ‖A.toEuclideanLin e‖ ≤ euclideanOpNorm A * ‖e‖ := hle
          _ ≤ 1 * 1 := by rw [he]; exact mul_le_mul_of_nonneg_right hA zero_le_one
          _ = 1 := one_mul 1
      rw [hcol]
      nlinarith [norm_nonneg (A.toEuclideanLin e)]
    _ = (K : ℝ) := by simp

end ChebyshevMatVec

section StochasticTraceEstimation

/-- Stochastic DOS moment estimator `d_m = K⁻¹ * N_z⁻¹ * ∑ j, z_jᵀ T_m(C) z_j` using `N_z`
random probing vectors `Z : Fin N_z → Fin K → Ω → ℝ`. -/
noncomputable def stochasticDosCoeff {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (m N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) : ℝ :=
  (K : ℝ)⁻¹ *
    ProbabilityTheory.hutchinsonSampleEst
      (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) N_z Z ω

lemma stochasticDosCoeff_def {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (m N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) :
    stochasticDosCoeff C m N_z Z =
      fun ω ↦ (K : ℝ)⁻¹ *
        ProbabilityTheory.hutchinsonSampleEst
          (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) N_z Z ω := by
  rfl

@[simp]
lemma stochasticDosCoeff_apply {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (m N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) :
    stochasticDosCoeff C m N_z Z ω =
      (K : ℝ)⁻¹ *
        ProbabilityTheory.hutchinsonSampleEst
          (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) N_z Z ω := by
  rfl

lemma stochasticDosCoeff_zero_samples {K : ℕ} {Ω : Type*}
    (C : Matrix (Fin K) (Fin K) ℝ) (m : ℕ) (Z : Fin 0 → Fin K → Ω → ℝ) (ω : Ω) :
    stochasticDosCoeff C m 0 Z ω = 0 := by
  simp [stochasticDosCoeff_apply]

private lemma quadForm_eq_dotProduct_mulVec {K : ℕ} {Ω : Type*}
    (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.quadForm A x ω = (fun i ↦ x i ω) ⬝ᵥ (A *ᵥ fun i ↦ x i ω) := by
  rw [ProbabilityTheory.quadForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Chebyshev Matvec Form of `stochasticDosCoeff`**: each probe quadratic form `z_jᵀ T_m(C) z_j`
equals the dot product `z_j ⬝ᵥ chebyshevMatVec C z_j m`. -/
theorem stochasticDosCoeff_eq_chebyshevMatVec {K : ℕ} {Ω : Type*}
    (C : Matrix (Fin K) (Fin K) ℝ) (m N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) :
    stochasticDosCoeff C m N_z Z ω =
      (K : ℝ)⁻¹ * (N_z : ℝ)⁻¹ *
        ∑ j : Fin N_z, (fun i ↦ Z j i ω) ⬝ᵥ chebyshevMatVec C (fun i ↦ Z j i ω) m := by
  rw [stochasticDosCoeff_apply, ProbabilityTheory.hutchinsonSampleEst_def, ← mul_assoc]
  rw [Finset.sum_congr rfl fun j _ ↦ ?_]
  rw [ProbabilityTheory.hutchinsonEst_def, quadForm_eq_dotProduct_mulVec,
    chebyshevMatVec_eq_aeval_mulVec]

/-- **Unbiasedness of Stochastic DOS Estimator**: for `N_z > 0` independent standard Gaussian
probing vectors `Z j i ~ N(0, 1)`, `𝔼[stochasticDosCoeff C m N_z Z] = K⁻¹ * trace(T_m(C))`. -/
theorem integral_stochasticDosCoeff_eq_inv_card_trace_gaussian {K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (C : Matrix (Fin K) (Fin K) ℝ) (m : ℕ)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) :
    ∫ ω, stochasticDosCoeff C m N_z Z ω ∂P =
      (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)).trace := by
  set A := Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)
  have hint_single (j : Fin N_z) :
      Integrable (fun ω ↦ ProbabilityTheory.hutchinsonEst A (Z j) ω) P := by
    have hmem (i : Fin K) : MemLp (Z j i) 2 P :=
      (ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_gaussianReal (hZ j i)).memLp 2
    simp_rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_
    simpa [mul_assoc] using ((hmem i).integrable_mul (hmem k)).const_mul (A i k)
  have heq_single (j : Fin N_z) :
      ∫ ω, ProbabilityTheory.hutchinsonEst A (Z j) ω ∂P = A.trace :=
    ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian A
      (hindep.precomp (g := fun i ↦ (j, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hZ j)
  have hsum :
      ∫ ω, ∑ j : Fin N_z, ProbabilityTheory.hutchinsonEst A (Z j) ω ∂P =
        ∑ j : Fin N_z, ∫ ω, ProbabilityTheory.hutchinsonEst A (Z j) ω ∂P :=
    integral_finsetSum Finset.univ fun j _ ↦ hint_single j
  have hNz_ne : (N_z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNz.ne'
  simp_rw [stochasticDosCoeff_apply, ProbabilityTheory.hutchinsonSampleEst_def]
  rw [integral_const_mul, integral_const_mul, hsum]
  simp_rw [heq_single]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc ((N_z : ℝ)⁻¹), inv_mul_cancel₀ hNz_ne, one_mul]

/-- **Hanson-Wright Tail Concentration for `stochasticDosCoeff`**: finite-sample exponential tail
bound for `|stochasticDosCoeff C m N_z Z - K⁻¹ * trace(T_m(C))|` under `N_z` independent
standard Gaussian probes (`K ≥ 1`, `N_z ≥ 1`, `t ≥ 0`). -/
theorem measureReal_abs_stochasticDosCoeff_sub_ge_le_gaussian {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (C : Matrix (Fin K) (Fin K) ℝ) (m : ℕ)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |stochasticDosCoeff C m N_z Z ω -
        (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)).trace|} ≤
      2 * Real.exp (-((N_z : ℝ) * ((K : ℝ) * t) ^ 2) /
        (2 * (32 * (∑ i : Fin K, ∑ j : Fin K,
            (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) i j ^ 2) +
          8 * euclideanOpNorm (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)) *
            ((K : ℝ) * t)))) := by
  set A := Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hset :
      {ω | t ≤ |stochasticDosCoeff C m N_z Z ω - (K : ℝ)⁻¹ * A.trace|} =
        {ω | (K : ℝ) * t ≤ |ProbabilityTheory.hutchinsonSampleEst A N_z Z ω - A.trace|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, stochasticDosCoeff_apply, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hK), le_inv_mul_iff₀ hK]
    rfl
  rw [hset]
  exact (ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian
    A hNz hindep hZ (mul_nonneg hK.le ht)).trans_eq (by rfl)

/-- **Uniform-in-Degree Concentration on Spectrally Scaled Gram Matrices**: when `C` is symmetric
with eigenvalues in `[-1, 1]`, the sub-gamma tail parameters of `stochasticDosCoeff C m N_z Z`
are bounded uniformly in the Chebyshev degree `m` (`32 * K` variance proxy and `8` scale). -/
theorem measureReal_abs_stochasticDosCoeff_sub_ge_le_uniform_gaussian {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (hspec : ∀ i : Fin K, hC.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1)
    (m : ℕ) {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |stochasticDosCoeff C m N_z Z ω -
        (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)).trace|} ≤
      2 * Real.exp (-((N_z : ℝ) * ((K : ℝ) * t) ^ 2) /
        (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * t)))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set A := Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)
  rcases ht.eq_or_lt with rfl | ht_pos
  · calc
      P.real {ω | (0 : ℝ) ≤ |stochasticDosCoeff C m N_z Z ω - (K : ℝ)⁻¹ * A.trace|} ≤
          P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 2 * Real.exp (-((N_z : ℝ) * ((K : ℝ) * 0) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * 0)))) := by simp
  · by_cases hA0 : A = 0
    · have hempty :
          {ω | t ≤ |stochasticDosCoeff C m N_z Z ω - (K : ℝ)⁻¹ * A.trace|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hzero : stochasticDosCoeff C m N_z Z ω - (K : ℝ)⁻¹ * A.trace = 0 := by
          change (K : ℝ)⁻¹ * ProbabilityTheory.hutchinsonSampleEst A N_z Z ω -
            (K : ℝ)⁻¹ * A.trace = 0
          simp [hA0]
        rw [hzero, abs_zero]
        exact ht_pos
      rw [hempty, measureReal_empty]
      positivity
    · have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
      have hnorm : euclideanOpNorm A ≤ 1 := euclideanOpNorm_aeval_chebyshevT_le_one hC hspec m
      have hfrob : ∑ i : Fin K, ∑ j : Fin K, A i j ^ 2 ≤ (K : ℝ) :=
        sum_sq_le_card_of_euclideanOpNorm_le_one hnorm
      have hKt : 0 < (K : ℝ) * t := mul_pos hK ht_pos
      have hden_le :
          2 * (32 * (∑ i : Fin K, ∑ j : Fin K, A i j ^ 2) +
            8 * euclideanOpNorm A * ((K : ℝ) * t)) ≤
            2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * t)) := by
        nlinarith
      have hden_pos :
          0 < 2 * (32 * (∑ i : Fin K, ∑ j : Fin K, A i j ^ 2) +
            8 * euclideanOpNorm A * ((K : ℝ) * t)) := by
        have hsum_nn : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, A i j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnorm_pos : 0 < euclideanOpNorm A := euclideanOpNorm_pos_of_ne_zero hA0
        linarith [mul_pos hnorm_pos hKt]
      refine (measureReal_abs_stochasticDosCoeff_sub_ge_le_gaussian
        C m hNz hindep hZ ht_pos.le).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have hnum_nn : 0 ≤ (N_z : ℝ) * ((K : ℝ) * t) ^ 2 :=
        mul_nonneg (Nat.cast_nonneg N_z) (sq_nonneg _)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

end StochasticTraceEstimation

section SensitivityDropout

/-- Binary dropout mask `M_S ∈ ℝ^N` zeroing out coordinates in `S` and preserving coordinates
outside `S`. -/
def dropoutMask {N : ℕ} (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i ↦ if i ∈ S then 0 else 1

lemma dropoutMask_def {N : ℕ} (S : Finset (Fin N)) :
    dropoutMask S = fun i ↦ if i ∈ S then 0 else 1 := by
  rfl

@[simp]
lemma dropoutMask_apply {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    dropoutMask S i = if i ∈ S then 0 else 1 := by
  rfl

lemma dropoutMask_of_mem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    dropoutMask S i = 0 := by
  simp [hi]

lemma dropoutMask_of_not_mem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) :
    dropoutMask S i = 1 := by
  simp [hi]

lemma dropoutMask_mul_self {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    dropoutMask S i * dropoutMask S i = dropoutMask S i := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Deterministic Sensitivity Dropout operator `applyDropout S v = dropoutMask S ⊙ v`. -/
def applyDropout {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ dropoutMask S i * v i

lemma applyDropout_def {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℝ) :
    applyDropout S v = fun i ↦ dropoutMask S i * v i := by
  rfl

@[simp]
lemma applyDropout_apply {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    applyDropout S v i = dropoutMask S i * v i := by
  rfl

/-- Applying Sensitivity Dropout with the same index set `S` is idempotent. -/
@[simp]
theorem applyDropout_idempotent {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℝ) :
    applyDropout S (applyDropout S v) = applyDropout S v := by
  ext i
  simp only [applyDropout_apply, ← mul_assoc, dropoutMask_mul_self]

/-- Every dropped embedding coordinate `i ∈ S` is zeroed out by `applyDropout S`. -/
theorem applyDropout_zero_of_mem {N : ℕ} {S : Finset (Fin N)} (v : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ S) :
    applyDropout S v i = 0 := by
  simp [hi]

/-- Every non-dropped embedding coordinate `i ∉ S` is preserved by `applyDropout S`. -/
theorem applyDropout_eq_of_not_mem {N : ℕ} {S : Finset (Fin N)} (v : Fin N → ℝ)
    {i : Fin N} (hi : i ∉ S) :
    applyDropout S v i = v i := by
  simp [hi]

/-- Checkpoint-window average variability `V_avg = N_s⁻¹ * ∑_{s=0}^{N_s - 1} V_s` across `N_s`
tracking windows (\label{alg:send}, line 439, repaired from the off-by-one `0..N_s` range). -/
noncomputable def avgVariability {N : ℕ} (V : ℕ → Fin N → ℝ) (N_s : ℕ) :
    Fin N → ℝ :=
  fun i ↦ (N_s : ℝ)⁻¹ * ∑ s : Fin N_s, V s.1 i

lemma avgVariability_def {N : ℕ} (V : ℕ → Fin N → ℝ) (N_s : ℕ) :
    avgVariability V N_s = fun i ↦ (N_s : ℝ)⁻¹ * ∑ s : Fin N_s, V s.1 i := by
  rfl

@[simp]
lemma avgVariability_apply {N : ℕ} (V : ℕ → Fin N → ℝ) (N_s : ℕ) (i : Fin N) :
    avgVariability V N_s i = (N_s : ℝ)⁻¹ * ∑ s : Fin N_s, V s.1 i := by
  rfl

theorem avgVariability_nonneg {N : ℕ} {V : ℕ → Fin N → ℝ} (hV : ∀ s i, 0 ≤ V s i)
    (N_s : ℕ) (i : Fin N) :
    0 ≤ avgVariability V N_s i := by
  rw [avgVariability_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s))
    (Finset.sum_nonneg fun s _ ↦ hV s.1 i)

/-- **Counterexample (`alg:send`, `main.tex:439`)**: summing `i = 0, ..., N_s` (`N_s + 1` terms)
with prefactor `N_s⁻¹` gives `2 ≠ 1` on a constant unit variability sequence `V_i ≡ 1` when
`N_s = 1`, whereas averaging over `Fin N_s` yields `1`. -/
theorem avgVariability_off_by_one_counterexample :
    let V : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let N_s : ℕ := 1
    (N_s : ℝ)⁻¹ * ∑ s ∈ Finset.range (N_s + 1), V s 0 = 2 ∧
      avgVariability V N_s 0 = 1 := by
  intro V N_s
  simp [V, N_s, avgVariability_apply]

/-- Sensitivity Dropout index set `s = sensitiveIndices (avgVariability V N_s) k` selecting the
top-`k%` most variable embedding coordinates (\label{alg:send}, line 440). -/
noncomputable def sendDropSet {N : ℕ} [NeZero N] (V : ℕ → Fin N → ℝ) (N_s : ℕ)
    (k : ℝ) : Finset (Fin N) :=
  sensitiveIndices (avgVariability V N_s) k

lemma sendDropSet_def {N : ℕ} [NeZero N] (V : ℕ → Fin N → ℝ) (N_s : ℕ)
    (k : ℝ) :
    sendDropSet V N_s k = sensitiveIndices (avgVariability V N_s) k := by
  rfl

lemma mem_sendDropSet_iff {N : ℕ} [NeZero N] (V : ℕ → Fin N → ℝ) (N_s : ℕ)
    (k : ℝ) (i : Fin N) :
    i ∈ sendDropSet V N_s k ↔
      empiricalPercentile (avgVariability V N_s) (100 - k) ≤ avgVariability V N_s i :=
  mem_sensitiveIndices_iff _ _ _

theorem sendDropSet_nonempty {N : ℕ} [NeZero N] (V : ℕ → Fin N → ℝ) (N_s : ℕ)
    (k : ℝ) :
    (sendDropSet V N_s k).Nonempty :=
  sensitiveIndices_nonempty _ _

/-- Masking out coordinate `i ∈ S` zeroes its inter-checkpoint net change at every step `t`. -/
theorem netChange_applyDropout_eq_zero_of_mem {N : ℕ} (S : Finset (Fin N))
    (e : ℕ → Fin N → ℝ) (t : ℕ) {i : Fin N} (hi : i ∈ S) :
    netChange (fun s ↦ applyDropout S (e s)) t i = 0 := by
  rw [netChange_apply, applyDropout_zero_of_mem (e t) hi,
    applyDropout_zero_of_mem (e (t - 1)) hi, sub_self, abs_zero]

/-- **SenD Variability Suppression**: if an embedding coordinate `i ∈ S` is masked out across a
checkpoint window `C ≤ T`, its total variability score `variabilityScore` over that window
vanishes. -/
theorem variabilityScore_applyDropout_eq_zero_of_mem {N : ℕ} (S : Finset (Fin N))
    (e : ℕ → Fin N → ℝ) (T C : ℕ) (hCT : C ≤ T) {i : Fin N} (hi : i ∈ S) :
    variabilityScore (fun s ↦ applyDropout S (e s)) T C hCT i = 0 := by
  rw [variabilityScore_def]
  have hnet :
      ∑ k : Fin C, netChange (fun s ↦ applyDropout S (e s)) (T - C + 1 + k.1) i = 0 :=
    Finset.sum_eq_zero fun k _ ↦ netChange_applyDropout_eq_zero_of_mem S e (T - C + 1 + k.1) hi
  rw [hnet, mul_zero]

/-- Any coordinate `i ∉ S` not dropped by SenD retains its exact variability score. -/
theorem variabilityScore_applyDropout_eq_of_not_mem {N : ℕ} (S : Finset (Fin N))
    (e : ℕ → Fin N → ℝ) (T C : ℕ) (hCT : C ≤ T) {i : Fin N} (hi : i ∉ S) :
    variabilityScore (fun s ↦ applyDropout S (e s)) T C hCT i = variabilityScore e T C hCT i := by
  rw [variabilityScore_def, variabilityScore_def]
  congr 1
  · congr 1
    ext k
    exact applyDropout_eq_of_not_mem (e (T - C + 1 + k.1)) hi
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [netChange_apply, netChange_apply, applyDropout_eq_of_not_mem _ hi,
      applyDropout_eq_of_not_mem _ hi]

/-- **Joint Non-Vacuity Witness**: exhibits concrete `3 × 2` matrices `A` and `E` with
`0 < euclideanOpNorm A`, positive definite `regularizedCovariance (empiricalCovariance E) 1`,
`scaledGramMatrix A (euclideanOpNorm A)` positive definite with all eigenvalues in `(0, 1]`,
nontrivial Gaussian Hutchinson trace estimation `∫ ω, stochasticDosCoeff ... = 5 / 8`, and a
proper nonempty `sendDropSet` whose masked variability vanishes. -/
theorem exists_ees_and_send_witness :
    ∃ (A E : Matrix (Fin 3) (Fin 2) ℝ) (e : ℕ → Fin 3 → ℝ)
      (P : Measure (Fin 2 → ℝ)) (Z : Fin 1 → Fin 2 → (Fin 2 → ℝ) → ℝ),
      0 < euclideanOpNorm A ∧
      (regularizedCovariance (empiricalCovariance E) 1).PosDef ∧
      (scaledGramMatrix A (euclideanOpNorm A)).PosDef ∧
      (∀ i : Fin 2,
        (scaledGramMatrix_isHermitian A (euclideanOpNorm A)).eigenvalues i ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun p : Fin 1 × Fin 2 ↦ Z p.1 p.2) P ∧
      (∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) ∧
      ∫ ω, stochasticDosCoeff (scaledGramMatrix A (euclideanOpNorm A)) 1 1 Z ω ∂P = 5 / 8 ∧
      let V : ℕ → Fin 3 → ℝ := fun _ ↦ variabilityScore e 2 2 le_rfl
      (sendDropSet V 1 50).Nonempty ∧
      (0 : Fin 3) ∉ sendDropSet V 1 50 ∧
      (2 : Fin 3) ∈ sendDropSet V 1 50 ∧
      variabilityScore (fun t ↦ applyDropout (sendDropSet V 1 50) (e t)) 2 2 le_rfl 2 = 0 := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![2, 0; 0, 1; 0, 0]
  let E : Matrix (Fin 3) (Fin 2) ℝ := !![1, 3; 0, 2; 0, 0]
  let e : ℕ → Fin 3 → ℝ := fun t ↦ if t = 1 then ![0, 2, 4] else ![0, 0, 0]
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 1 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ i ω ↦ ω i
  have hAtA : Aᵀ * A = Matrix.diagonal (![4, 1] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hnorm_AtA :
      @norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (Aᵀ * A) = 4 := by
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.instL2OpNormedAddCommGroup
    rw [hAtA, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · have h0 := norm_le_pi_norm (![4, 1] : Fin 2 → ℝ) 0
      simpa using h0
  have hnorm_A : euclideanOpNorm A = 2 := by
    let _ : NormedAddCommGroup (Matrix (Fin 3) (Fin 2) ℝ) := Matrix.instL2OpNormedAddCommGroup
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.instL2OpNormedAddCommGroup
    have hsq : euclideanOpNorm A * euclideanOpNorm A = 4 := by
      rw [euclideanOpNorm_eq_l2_opNorm, ← Matrix.l2_opNorm_conjTranspose_mul_self A,
        Matrix.conjTranspose_eq_transpose_of_trivial, hnorm_AtA]
    nlinarith [euclideanOpNorm_nonneg A]
  have hσ_pos : 0 < euclideanOpNorm A := by rw [hnorm_A]; norm_num
  have hC_eq :
      scaledGramMatrix A (euclideanOpNorm A) = Matrix.diagonal (![1, 1 / 4] : Fin 2 → ℝ) := by
    rw [hnorm_A, scaledGramMatrix_def, scaleByMaxSingular_eq_inv_smul A (by norm_num),
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAtA]
    ext i j
    fin_cases i <;> fin_cases j
    · simp; norm_num
    · simp
    · simp
    · simp; norm_num
  have hC_posDef : (scaledGramMatrix A (euclideanOpNorm A)).PosDef := by
    rw [hC_eq]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hC_eigs :
      ∀ i : Fin 2,
        (scaledGramMatrix_isHermitian A (euclideanOpNorm A)).eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 := by
    intro i
    exact ⟨hC_posDef.eigenvalues_pos i,
      (eigenvalues_scaledGramMatrix_mem_Icc A hσ_pos le_rfl i).2⟩
  have hE_reg : (regularizedCovariance (empiricalCovariance E) 1).PosDef :=
    regularizedCovariance_posDef (posSemidef_empiricalCovariance E) zero_lt_one
  have hind_pi : iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → ℝ ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hind_Z : iIndepFun (fun p : Fin 1 × Fin 2 ↦ Z p.1 p.2) P := by
    let eIdx : Fin 1 × Fin 2 ≃ Fin 2 :=
      { toFun := fun p ↦ p.2
        invFun := fun i ↦ (0, i)
        left_inv := fun ⟨q, i⟩ ↦ by fin_cases q; rfl
        right_inv := fun _ ↦ rfl }
    simpa [Z, Function.comp_def, eIdx] using
      hind_pi.precomp (g := eIdx) eIdx.injective
  have hlaw_Z : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P := fun _ i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hint_dos :
      ∫ ω, stochasticDosCoeff (scaledGramMatrix A (euclideanOpNorm A)) 1 1 Z ω ∂P = 5 / 8 := by
    rw [integral_stochasticDosCoeff_eq_inv_card_trace_gaussian _ 1 Nat.one_pos hind_Z hlaw_Z]
    have hT1 :
        Polynomial.aeval (scaledGramMatrix A (euclideanOpNorm A))
            (Polynomial.Chebyshev.T ℝ (1 : ℕ)) =
          scaledGramMatrix A (euclideanOpNorm A) := by
      simp
    rw [hT1, hC_eq, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]
    norm_num
  have hV_val : variabilityScore e 2 2 le_rfl = ![0, 4, 32] := by
    ext i
    rw [variabilityScore_def, empiricalVariance_def, empiricalMean_def]
    fin_cases i <;>
      simp [e, netChange_apply, Fin.sum_univ_two] <;> norm_num
  let V : ℕ → Fin 3 → ℝ := fun _ ↦ variabilityScore e 2 2 le_rfl
  have havg : avgVariability V 1 = ![0, 4, 32] := by
    ext i
    simp [V, avgVariability_apply, hV_val]
  have hmono : Monotone (![0, 4, 32] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hsort : Tuple.sort (![0, 4, 32] : Fin 3 → ℝ) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hfloor : ⌊((100 - 50 : ℝ) / 100) * ((3 - 1 : ℕ) : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hidx : (percentileIndex 3 (100 - 50) : ℕ) = 1 := by
    rw [percentileIndex_def, hfloor]
    decide
  have hpct : empiricalPercentile (avgVariability V 1) (100 - 50) = 4 := by
    rw [empiricalPercentile_def, havg, TauCeti.orderStatistic_def, hsort]
    have hfin : percentileIndex 3 (100 - 50) = (1 : Fin 3) := Fin.ext hidx
    rw [hfin]
    simp
  have h0_not_mem : (0 : Fin 3) ∉ sendDropSet V 1 50 := by
    rw [mem_sendDropSet_iff, hpct, havg]
    simp
  have h2_mem : (2 : Fin 3) ∈ sendDropSet V 1 50 := by
    rw [mem_sendDropSet_iff, hpct, havg]
    simp; norm_num
  refine ⟨A, E, e, P, Z, hσ_pos, hE_reg, hC_posDef, hC_eigs, inferInstance, hind_Z, hlaw_Z,
    hint_dos, sendDropSet_nonempty V 1 50, h0_not_mem, h2_mem,
    variabilityScore_applyDropout_eq_zero_of_mem _ e 2 2 le_rfl h2_mem⟩

end SensitivityDropout

end Papers.arxiv_2410_15460
