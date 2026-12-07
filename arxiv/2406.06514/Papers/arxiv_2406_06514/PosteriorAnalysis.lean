module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Defs
public import Papers.arxiv_2406_06514.ControlAffineModels

import Mathlib.Tactic.FinCases

/-!
# Posterior Variance Analysis and Regularization Consistency

Formalization of the GP/RF posterior variance variational structure and Appendix B.1–B.2
regularization consistency (`sec:gp_background`, `affinenessinu`, Eq. (7) `posterier`,
Eqs. (8)–(9) `train_kernel`, Eqs. (10)–(11) `train_rf`) of `arXiv:2406.06514v2`
(*Random Features Approximation for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024)
under standard Lean axioms:

1. **Variational formula, nonnegativity, monotonicity, and noiseless RKHS bound**:
   `gpPosteriorVar_add_quadForm_eq`, `gpPosteriorVar_eq_norm_sq_add`,
   `gpPosteriorVar_nonneg_of_inner`, `gpPosteriorVar_nonneg`, `gpPosteriorVar_le_variational`,
   `gpPosteriorVar_le_kernel_diag`, `gpPosteriorVar_snoc_le`, `gpPosteriorVar_sample_le`,
   `rfPosteriorVar_nonneg`, `blrPosteriorMean_eq_gpPosteriorMean`,
   `blrPosteriorVar_eq_gpPosteriorVar`, `blrPosteriorVar_nonneg`, `gpPosteriorMean_sub_inner_eq`,
   `abs_gpPosteriorMean_sub_inner_le_of_noiseless`.
2. **Canonical `PaperLib.Statistics.GaussianProcess` and
   `PaperLib.Statistics.Bayesian.KernelBanditPosterior` bridges and joint witness**:
   `kernelGramMatrix_eq_kernelGram`, `kernelEvalVec_eq_kernelVec`,
   `gpPosteriorMean_sq_eq_gpRegMean`, `gpPosteriorVar_sq_eq_gpRegVar`,
   `gpPosteriorStd_sq_eq_gpRegStd`, `kernelGramMatrix_eq_kernelSampleGram`,
   `kernelEvalVec_eq_kernelCrossVec`, `gpPosteriorMean_eq_kernelRidgeMean`,
   `gpPosteriorVar_eq_kernelRidgeVar`, `gpPosteriorStd_eq_kernelRidgeStd`,
   `posteriorAnalysis_joint_domain_inhabited`.
3. **Regularization mismatch and double-$\lambda_N$ counterexamples**:
   `erratum_appA2_regularization_mismatch_counterexample`,
   `erratum_appA2_double_lambda_counterexample`.
4. **Vanilla-K RBF kernel non-affineness (Section 3.3)**:
   `vanillaRbfKernel`, `vanillaRbfKernel_def`, `vanillaRbfKernel_eq_rbfKernel`,
   `posSemidef_vanillaRbfKernel`, `not_isAffineInControl_vanillaRbfKernel`,
   `not_isAffineInControl_gpPosteriorMean_vanillaRbfKernel`.

## Main declarations

* `Papers.arxiv_2406_06514.gpPosteriorVar_add_quadForm_eq`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_eq_norm_sq_add`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_nonneg_of_inner`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_le_variational`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_le_kernel_diag`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_snoc_le`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_sample_le`,
  `Papers.arxiv_2406_06514.rfPosteriorVar_nonneg`,
  `Papers.arxiv_2406_06514.blrPosteriorMean_eq_gpPosteriorMean`,
  `Papers.arxiv_2406_06514.blrPosteriorVar_eq_gpPosteriorVar`,
  `Papers.arxiv_2406_06514.blrPosteriorVar_nonneg`,
  `Papers.arxiv_2406_06514.gpPosteriorMean_sub_inner_eq`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_of_noiseless`.
* `Papers.arxiv_2406_06514.kernelGramMatrix_eq_kernelGram`,
  `Papers.arxiv_2406_06514.kernelEvalVec_eq_kernelVec`,
  `Papers.arxiv_2406_06514.gpPosteriorMean_sq_eq_gpRegMean`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_sq_eq_gpRegVar`,
  `Papers.arxiv_2406_06514.gpPosteriorStd_sq_eq_gpRegStd`,
  `Papers.arxiv_2406_06514.kernelGramMatrix_eq_kernelSampleGram`,
  `Papers.arxiv_2406_06514.kernelEvalVec_eq_kernelCrossVec`,
  `Papers.arxiv_2406_06514.gpPosteriorMean_eq_kernelRidgeMean`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_eq_kernelRidgeVar`,
  `Papers.arxiv_2406_06514.gpPosteriorStd_eq_kernelRidgeStd`,
  `Papers.arxiv_2406_06514.posteriorAnalysis_joint_domain_inhabited`.
* `Papers.arxiv_2406_06514.erratum_appA2_regularization_mismatch_counterexample`,
  `Papers.arxiv_2406_06514.erratum_appA2_double_lambda_counterexample`.
* `Papers.arxiv_2406_06514.vanillaRbfKernel`,
  `Papers.arxiv_2406_06514.vanillaRbfKernel_def`,
  `Papers.arxiv_2406_06514.vanillaRbfKernel_eq_rbfKernel`,
  `Papers.arxiv_2406_06514.posSemidef_vanillaRbfKernel`,
  `Papers.arxiv_2406_06514.not_isAffineInControl_vanillaRbfKernel`,
  `Papers.arxiv_2406_06514.not_isAffineInControl_gpPosteriorMean_vanillaRbfKernel`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v2`), Section 3.3 and
  Appendices B.1–B.2 (`sec:gp_background`, `affinenessinu`, `posterier` / Eq. (7),
  `train_kernel` / Eqs. (8)–(9), `train_rf` / Eqs. (10)–(11)).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. GP and RF Posterior Variance Variational Formula and Nonnegativity -/

section PosteriorVariational

private lemma posSemidef_gram_of_inner {S H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) :
    (kernelGramMatrix k s).PosSemidef := by
  refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun i : Fin N ↦ φ (s i)) fun i j ↦ ?_
  rw [kernelGramMatrix_apply, hk]

private lemma norm_sub_sum_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (φTest : H) (φSample : Fin N → H) (α : Fin N → ℝ) :
    ‖φTest - ∑ i : Fin N, α i • φSample i‖ ^ 2 =
      ⟪φTest, φTest⟫_ℝ - 2 * ∑ i : Fin N, α i * ⟪φSample i, φTest⟫_ℝ +
        ∑ i : Fin N, ∑ j : Fin N, α i * α j * ⟪φSample i, φSample j⟫_ℝ := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq φTest,
    ← real_inner_self_eq_norm_sq (∑ i : Fin N, α i • φSample i), inner_sum, sum_inner]
  have hcross : ∑ i : Fin N, ⟪φTest, α i • φSample i⟫_ℝ =
      ∑ i : Fin N, α i * ⟪φSample i, φTest⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm]
  have hsum : ∑ i : Fin N, ⟪α i • φSample i, ∑ j : Fin N, α j • φSample j⟫_ℝ =
      ∑ i : Fin N, ∑ j : Fin N, α i * α j * ⟪φSample i, φSample j⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]
    ring
  rw [hcross, hsum]

/-- Complete-the-square variational identity for the regularized GP posterior variance: for any
feature realization `k a b = ⟪φ a, φ b⟫_ℝ`, `0 < reg`, and coefficient vector `α : Fin N → ℝ`,
`‖φ sTest - ∑ i, α i • φ (s i)‖ ^ 2 + reg * (α ⬝ᵥ α)` equals
`gpPosteriorVar k s reg sTest + (α - α*) ⬝ᵥ ((kernelGramMatrix k s + reg • 1) *ᵥ (α - α*))`,
where `α* = (kernelGramMatrix k s + reg • 1)⁻¹ *ᵥ kernelEvalVec k s sTest`. -/
theorem gpPosteriorVar_add_quadForm_eq {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) (α : Fin N → ℝ) :
    let K := kernelGramMatrix k s
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    let αStar := M⁻¹ *ᵥ kernelEvalVec k s sTest
    ‖φ sTest - ∑ i : Fin N, α i • φ (s i)‖ ^ 2 + reg * dotProduct α α =
      gpPosteriorVar k s reg sTest + dotProduct (α - αStar) (M *ᵥ (α - αStar)) := by
  intro K M αStar
  have hK : K.PosSemidef := posSemidef_gram_of_inner φ k hk s
  have hM : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hInv : Invertible M := hM.isUnit.invertible
  have hMT : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.isHermitian.eq
  have hMα : M *ᵥ αStar = kernelEvalVec k s sTest := by
    dsimp only [αStar]
    rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
  have hMmul : M *ᵥ α = K *ᵥ α + reg • α := by
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hquad_exp : dotProduct α (M *ᵥ α) =
      (∑ i : Fin N, ∑ j : Fin N, α i * α j * ⟪φ (s i), φ (s j)⟫_ℝ) + reg * dotProduct α α := by
    rw [hMmul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, K, kernelGramMatrix_apply, hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlin_exp : dotProduct α (M *ᵥ αStar) = ∑ i : Fin N, α i * ⟪φ (s i), φ sTest⟫_ℝ := by
    rw [hMα]
    simp only [dotProduct, kernelEvalVec_apply, hk]
  have hquad_star :
      dotProduct (kernelEvalVec k s sTest) αStar = dotProduct αStar (M *ᵥ αStar) := by
    calc dotProduct (kernelEvalVec k s sTest) αStar
        = dotProduct (M *ᵥ αStar) αStar := by rw [hMα]
      _ = dotProduct αStar (M *ᵥ αStar) := dotProduct_comm _ _
  have hvar_exp : gpPosteriorVar k s reg sTest =
      ⟪φ sTest, φ sTest⟫_ℝ - dotProduct αStar (M *ᵥ αStar) := by
    rw [gpPosteriorVar_def, ← hk sTest sTest]
    exact congrArg (⟪φ sTest, φ sTest⟫_ℝ - ·) hquad_star
  have hdiff_exp : dotProduct (α - αStar) (M *ᵥ (α - αStar)) =
      dotProduct α (M *ᵥ α) - 2 * dotProduct α (M *ᵥ αStar) + dotProduct αStar (M *ᵥ αStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hsym : dotProduct αStar (M *ᵥ α) = dotProduct α (M *ᵥ αStar) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
    linarith
  rw [norm_sub_sum_smul_sq, hvar_exp, hdiff_exp, hquad_exp, hlin_exp]
  ring

/-- Exact RKHS-plus-penalty representation of the regularized GP posterior variance:
`gpPosteriorVar k s reg sTest = ‖φ sTest - ∑ i, α* i • φ (s i)‖ ^ 2 + reg * (α* ⬝ᵥ α*)`
for `α* = (kernelGramMatrix k s + reg • 1)⁻¹ *ᵥ kernelEvalVec k s sTest`. -/
theorem gpPosteriorVar_eq_norm_sq_add {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    let αStar := (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
      kernelEvalVec k s sTest
    gpPosteriorVar k s reg sTest =
      ‖φ sTest - ∑ i : Fin N, αStar i • φ (s i)‖ ^ 2 + reg * dotProduct αStar αStar := by
  intro αStar
  have h := gpPosteriorVar_add_quadForm_eq φ k hk s hreg sTest αStar
  change _ = gpPosteriorVar k s reg sTest +
    dotProduct (αStar - αStar) ((kernelGramMatrix k s + reg • 1) *ᵥ (αStar - αStar)) at h
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h
  exact h.symm

/-- Nonnegativity of `gpPosteriorVar` for any kernel realized by Hilbert-space inner products and
any `0 < reg`. -/
theorem gpPosteriorVar_nonneg_of_inner {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    0 ≤ gpPosteriorVar k s reg sTest := by
  rw [gpPosteriorVar_eq_norm_sq_add φ k hk s hreg sTest]
  have h1 : 0 ≤ ‖φ sTest - ∑ i : Fin N,
      ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest) i • φ (s i)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ reg * dotProduct
      ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest)
      ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest) :=
    mul_nonneg hreg.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  linarith

/-- Nonnegativity of `gpPosteriorVar` for every positive-semidefinite kernel `k` and `0 < reg`. -/
theorem gpPosteriorVar_nonneg {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    0 ≤ gpPosteriorVar k s reg sTest :=
  ProbabilityTheory.kernelRidgeVar_nonneg hk hreg s sTest

/-- Variational optimality inequality: for every coefficient vector `α : Fin N → ℝ`,
`gpPosteriorVar k s reg sTest ≤ ‖φ sTest - ∑ i, α i • φ (s i)‖ ^ 2 + reg * (α ⬝ᵥ α)`. -/
theorem gpPosteriorVar_le_variational {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) (α : Fin N → ℝ) :
    gpPosteriorVar k s reg sTest ≤
      ‖φ sTest - ∑ i : Fin N, α i • φ (s i)‖ ^ 2 + reg * dotProduct α α := by
  let M := kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  let αStar := M⁻¹ *ᵥ kernelEvalVec k s sTest
  have hM : M.PosDef := posDef_gram_add_smul_one (posSemidef_gram_of_inner φ k hk s) hreg
  have hquad : 0 ≤ dotProduct (α - αStar) (M *ᵥ (α - αStar)) := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (α - αStar)
  have heq := gpPosteriorVar_add_quadForm_eq φ k hk s hreg sTest α
  linarith

/-- Posterior variance is at most the prior variance `k sTest sTest`. -/
theorem gpPosteriorVar_le_kernel_diag {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    gpPosteriorVar k s reg sTest ≤ k sTest sTest :=
  ProbabilityTheory.kernelRidgeVar_le_diag hk hreg s sTest

/-- Appending an observation never increases the regularized GP posterior variance. -/
theorem gpPosteriorVar_snoc_le {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) (sNew : S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    gpPosteriorVar k (@Fin.snoc _ (fun _ ↦ S) s sNew) reg sTest ≤
      gpPosteriorVar k s reg sTest := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 2).mp hk
  let αStar : Fin N → ℝ :=
    (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ kernelEvalVec k s sTest
  let αSnoc : Fin (N + 1) → ℝ := @Fin.snoc _ (fun _ ↦ ℝ) αStar 0
  have hv :=
    gpPosteriorVar_le_variational φ k hφ (@Fin.snoc _ (fun _ ↦ S) s sNew) hreg sTest αSnoc
  have hsum : (∑ i : Fin (N + 1), αSnoc i • φ (@Fin.snoc _ (fun _ ↦ S) s sNew i)) =
      ∑ i : Fin N, αStar i • φ (s i) := by
    rw [Fin.sum_univ_castSucc
      (f := fun i : Fin (N + 1) ↦ αSnoc i • φ (@Fin.snoc _ (fun _ ↦ S) s sNew i))]
    simp only [αSnoc, @Fin.snoc_castSucc _ (fun _ ↦ ℝ), @Fin.snoc_last _ (fun _ ↦ ℝ),
      @Fin.snoc_castSucc _ (fun _ ↦ S), @Fin.snoc_last _ (fun _ ↦ S), zero_smul, add_zero]
  have hdot : dotProduct αSnoc αSnoc = dotProduct αStar αStar := by
    simp only [dotProduct]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (N + 1) ↦ αSnoc i * αSnoc i)]
    simp only [αSnoc, @Fin.snoc_castSucc _ (fun _ ↦ ℝ), @Fin.snoc_last _ (fun _ ↦ ℝ),
      mul_zero, add_zero]
  rw [hsum, hdot, ← gpPosteriorVar_eq_norm_sq_add φ k hφ s hreg sTest] at hv
  exact hv

/-- At any training sample `s j`, the regularized GP posterior variance is at most `reg`. -/
theorem gpPosteriorVar_sample_le {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (j : Fin N) :
    gpPosteriorVar k s reg (s j) ≤ reg := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 2).mp hk
  classical
  let e : Fin N → ℝ := Pi.single j 1
  have hv := gpPosteriorVar_le_variational φ k hφ s hreg (s j) e
  have hsum : (∑ i : Fin N, e i • φ (s i)) = φ (s j) := by
    simp [e]
  have hdot : dotProduct e e = 1 := by
    simp [e, dotProduct, Pi.single_apply]
  rw [hsum, hdot, sub_self, norm_zero, sq, zero_mul, zero_add, mul_one] at hv
  exact hv

/-- Nonnegativity of the random-feature posterior variance `rfPosteriorVar` for `0 ≤ reg`. -/
theorem rfPosteriorVar_nonneg {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) {reg : ℝ} (hreg : 0 ≤ reg) (sTest : S) :
    0 ≤ rfPosteriorVar φ s reg sTest := by
  rcases hreg.eq_or_lt with rfl | hreg_pos
  · simp [rfPosteriorVar_def]
  · rw [rfPosteriorVar_eq_gpPosteriorVar φ (fun a b ↦ ⟪φ a, φ b⟫_ℝ) (fun _ _ ↦ rfl) s hreg_pos]
    exact gpPosteriorVar_nonneg_of_inner φ _ (fun _ _ ↦ rfl) s hreg_pos sTest

private lemma featureDesignMatrix_mul_cov_mul_transpose {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (covW : Matrix (Fin D) (Fin D) ℝ) (s : Fin N → S) :
    let Φ := featureDesignMatrix φ s
    let k : S → S → ℝ := fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
    Φ * covW * Φᵀ = kernelGramMatrix k s := by
  intro Φ k
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, kernelGramMatrix_apply]
  simp only [k, dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply,
    featureDesignMatrix_apply, Φ]

private lemma featureDesignMatrix_mulVec_cov {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (covW : Matrix (Fin D) (Fin D) ℝ) (s : Fin N → S)
    (sTest : S) :
    let Φ := featureDesignMatrix φ s
    let k : S → S → ℝ := fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
    Φ *ᵥ (covW *ᵥ (φ sTest).ofLp) = kernelEvalVec k s sTest := by
  intro Φ k
  ext i
  rw [kernelEvalVec_apply]
  simp only [k, dotProduct, Matrix.mulVec, featureDesignMatrix_apply, Φ]

/-- Bayesian linear regression posterior mean with feature map
`φ : S → EuclideanSpace ℝ (Fin D)`, symmetric prior weight covariance `covW`, and noise variance
`σ_N ^ 2`, expressed via the induced prior covariance kernel `k a b = (φ a)ᵀ covW (φ b)`. -/
theorem blrPosteriorMean_eq_gpPosteriorMean {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (covW : Matrix (Fin D) (Fin D) ℝ) (hCov : covW.IsSymm)
    (s : Fin N → S) (z : Fin N → ℝ) (σ_N : ℝ) (sTest : S) :
    let k : S → S → ℝ := fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
    let Φ := featureDesignMatrix φ s
    dotProduct (φ sTest).ofLp
        (covW *ᵥ (Φᵀ *ᵥ ((Φ * covW * Φᵀ + σ_N ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z))) =
      gpPosteriorMean k s z (σ_N ^ 2) sTest := by
  intro k Φ
  rw [gpPosteriorMean_def, ← featureDesignMatrix_mul_cov_mul_transpose φ covW s,
    ← featureDesignMatrix_mulVec_cov φ covW s sTest]
  dsimp only [Φ]
  set M : Matrix (Fin N) (Fin N) ℝ :=
    featureDesignMatrix φ s * covW * (featureDesignMatrix φ s)ᵀ +
      σ_N ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)
  set u : Fin N → ℝ := M⁻¹ *ᵥ z
  have hMT : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCov.eq,
      Matrix.mul_assoc]
  have hinvT : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMT]
  have hrow : (φ sTest).ofLp ᵥ* (covW * (featureDesignMatrix φ s)ᵀ) =
      featureDesignMatrix φ s *ᵥ (covW *ᵥ (φ sTest).ofLp) := by
    calc (φ sTest).ofLp ᵥ* (covW * (featureDesignMatrix φ s)ᵀ)
        = (φ sTest).ofLp ᵥ* (covWᵀ * (featureDesignMatrix φ s)ᵀ) := by rw [hCov.eq]
      _ = (φ sTest).ofLp ᵥ* (featureDesignMatrix φ s * covW)ᵀ := by rw [Matrix.transpose_mul]
      _ = (featureDesignMatrix φ s * covW) *ᵥ (φ sTest).ofLp :=
            Matrix.vecMul_transpose _ _
      _ = featureDesignMatrix φ s *ᵥ (covW *ᵥ (φ sTest).ofLp) := by
            rw [← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hrow]
  dsimp only [u]
  rw [Matrix.dotProduct_mulVec, ← hinvT, Matrix.vecMul_transpose, hinvT, dotProduct_comm]

/-- Bayesian linear regression posterior variance with feature map
`φ : S → EuclideanSpace ℝ (Fin D)`, symmetric prior weight covariance `covW`, and noise variance
`σ_N ^ 2`, expressed via the induced prior covariance kernel `k a b = (φ a)ᵀ covW (φ b)`. -/
theorem blrPosteriorVar_eq_gpPosteriorVar {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (covW : Matrix (Fin D) (Fin D) ℝ) (hCov : covW.IsSymm)
    (s : Fin N → S) (σ_N : ℝ) (sTest : S) :
    let k : S → S → ℝ := fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
    let Φ := featureDesignMatrix φ s
    dotProduct (φ sTest).ofLp (covW *ᵥ (φ sTest).ofLp) -
        dotProduct (φ sTest).ofLp
          (covW *ᵥ (Φᵀ *ᵥ ((Φ * covW * Φᵀ + σ_N ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
            (Φ *ᵥ (covW *ᵥ (φ sTest).ofLp))))) =
      gpPosteriorVar k s (σ_N ^ 2) sTest := by
  intro k Φ
  rw [gpPosteriorVar_def, ← featureDesignMatrix_mul_cov_mul_transpose φ covW s,
    ← featureDesignMatrix_mulVec_cov φ covW s sTest]
  dsimp only [Φ]
  congr 1
  have hrow : (φ sTest).ofLp ᵥ* (covW * (featureDesignMatrix φ s)ᵀ) =
      featureDesignMatrix φ s *ᵥ (covW *ᵥ (φ sTest).ofLp) := by
    calc (φ sTest).ofLp ᵥ* (covW * (featureDesignMatrix φ s)ᵀ)
        = (φ sTest).ofLp ᵥ* (covWᵀ * (featureDesignMatrix φ s)ᵀ) := by rw [hCov.eq]
      _ = (φ sTest).ofLp ᵥ* (featureDesignMatrix φ s * covW)ᵀ := by rw [Matrix.transpose_mul]
      _ = (featureDesignMatrix φ s * covW) *ᵥ (φ sTest).ofLp :=
            Matrix.vecMul_transpose _ _
      _ = featureDesignMatrix φ s *ᵥ (covW *ᵥ (φ sTest).ofLp) := by
            rw [← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hrow]

/-- Exact prediction error decomposition for noisy observations `z i = ⟪w, φ (s i)⟫_ℝ + ε i`:
`gpPosteriorMean k s z reg sTest - ⟪w, φ sTest⟫_ℝ =`
`ε ⬝ᵥ α* - ⟪w, φ sTest - ∑ i, α* i • φ (s i)⟫_ℝ`, where
`α* = (kernelGramMatrix k s + reg • 1)⁻¹ *ᵥ kernelEvalVec k s sTest`. -/
theorem gpPosteriorMean_sub_inner_eq {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ)
    {N : ℕ} (s : Fin N → S) (w : H) (ε : Fin N → ℝ) (reg : ℝ) (sTest : S) :
    let αStar := (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
      kernelEvalVec k s sTest
    gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i) reg sTest - ⟪w, φ sTest⟫_ℝ =
      dotProduct ε αStar - ⟪w, φ sTest - ∑ i : Fin N, αStar i • φ (s i)⟫_ℝ := by
  intro αStar
  rw [gpPosteriorMean_def]
  have hsplit : dotProduct (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i) αStar =
      dotProduct (fun i ↦ ⟪w, φ (s i)⟫_ℝ) αStar + dotProduct ε αStar := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib]
  have hinner : dotProduct (fun i ↦ ⟪w, φ (s i)⟫_ℝ) αStar =
      ⟪w, ∑ i : Fin N, αStar i • φ (s i)⟫_ℝ := by
    rw [inner_sum]
    simp only [dotProduct, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [show (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
      kernelEvalVec k s sTest = αStar from rfl, hsplit, hinner, inner_sub_right]
  ring

/-- Deterministic noiseless RKHS interpolation bound: if `z i = ⟪w, φ (s i)⟫_ℝ` and `0 < reg`,
then `|gpPosteriorMean k s z reg sTest - ⟪w, φ sTest⟫_ℝ| ≤ ‖w‖ * gpPosteriorStd k s reg sTest`. -/
theorem abs_gpPosteriorMean_sub_inner_le_of_noiseless {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      ‖w‖ * gpPosteriorStd k s reg sTest := by
  let αStar := (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
    kernelEvalVec k s sTest
  have hdiff := gpPosteriorMean_sub_inner_eq φ k s w 0 reg sTest
  simp only [Pi.zero_apply, add_zero, zero_dotProduct, zero_sub] at hdiff
  have hvar := gpPosteriorVar_eq_norm_sq_add φ k hk s hreg sTest
  have hnorm_le :
      ‖φ sTest - ∑ i : Fin N, αStar i • φ (s i)‖ ^ 2 ≤ gpPosteriorVar k s reg sTest := by
    have hpen : 0 ≤ reg * dotProduct αStar αStar :=
      mul_nonneg hreg.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    dsimp only [αStar] at hvar ⊢
    linarith
  have hsqrt_le : ‖φ sTest - ∑ i : Fin N, αStar i • φ (s i)‖ ≤ gpPosteriorStd k s reg sTest := by
    rw [gpPosteriorStd_def, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_le
  rw [hdiff, abs_neg]
  calc |⟪w, φ sTest - ∑ i : Fin N, αStar i • φ (s i)⟫_ℝ|
      ≤ ‖w‖ * ‖φ sTest - ∑ i : Fin N, αStar i • φ (s i)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * gpPosteriorStd k s reg sTest := mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg w)

private lemma posSemidef_of_covW {S : Type*} {D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) {covW : Matrix (Fin D) (Fin D) ℝ}
    (hCov : covW.PosSemidef) :
    Matrix.PosSemidef (fun a b : S ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  have hSymm : covW.IsSymm := Matrix.isHermitian_iff_isSymm.mp hCov.isHermitian
  have hsym_eval : ∀ a b : S,
      dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp) =
        dotProduct (φ b).ofLp (covW *ᵥ (φ a).ofLp) := fun a b ↦ by
    calc dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
        = dotProduct ((φ a).ofLp ᵥ* covW) (φ b).ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (covWᵀ *ᵥ (φ a).ofLp) (φ b).ofLp := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (covW *ᵥ (φ a).ofLp) (φ b).ofLp := by rw [hSymm.eq]
      _ = dotProduct (φ b).ofLp (covW *ᵥ (φ a).ofLp) := dotProduct_comm _ _
  constructor
  · intro a b
    simpa only [star_trivial] using hsym_eval a b
  · intro ι _ v c
    let u : Fin D → ℝ := ∑ i : ι, c i • (φ (v i)).ofLp
    have hquad : 0 ≤ dotProduct u (covW *ᵥ u) := by
      simpa only [star_trivial] using hCov.dotProduct_mulVec_nonneg u
    have heq : (∑ i : ι, ∑ j : ι,
        star (c i) * dotProduct (φ (v i)).ofLp (covW *ᵥ (φ (v j)).ofLp) * c j) =
        dotProduct u (covW *ᵥ u) := by
      simp only [u, star_trivial, dotProduct_sum, sum_dotProduct, Matrix.mulVec_sum,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym_eval (v i) (v j)]
      ring
    rw [heq]
    exact hquad

/-- Nonnegativity of the Bayesian linear regression posterior variance when `covW` is positive
semidefinite and `σ_N ≠ 0`. -/
theorem blrPosteriorVar_nonneg {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (covW : Matrix (Fin D) (Fin D) ℝ)
    (hCov : covW.PosSemidef) (s : Fin N → S) {σ_N : ℝ} (hσ : σ_N ≠ 0) (sTest : S) :
    let Φ := featureDesignMatrix φ s
    0 ≤ dotProduct (φ sTest).ofLp (covW *ᵥ (φ sTest).ofLp) -
      dotProduct (φ sTest).ofLp
        (covW *ᵥ (Φᵀ *ᵥ ((Φ * covW * Φᵀ + σ_N ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
          (Φ *ᵥ (covW *ᵥ (φ sTest).ofLp))))) := by
  intro Φ
  have hSymm : covW.IsSymm := Matrix.isHermitian_iff_isSymm.mp hCov.isHermitian
  rw [blrPosteriorVar_eq_gpPosteriorVar φ covW hSymm s σ_N sTest]
  exact gpPosteriorVar_nonneg (posSemidef_of_covW φ hCov) s (sq_pos_iff.mpr hσ) sTest

end PosteriorVariational

/-! ### 2. Canonical `GaussianProcess` and `KernelBanditPosterior` Bridges and Joint Witness -/

section CanonicalGPBridges

/-- Bridge between `kernelGramMatrix` and `ProbabilityTheory.kernelGram` in
`PaperLib.Statistics.GaussianProcess.Defs`. -/
theorem kernelGramMatrix_eq_kernelGram {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) :
    kernelGramMatrix k s = ProbabilityTheory.kernelGram k s s :=
  rfl

/-- Bridge between `kernelEvalVec` and `ProbabilityTheory.kernelVec` in
`PaperLib.Statistics.GaussianProcess.Defs`. -/
theorem kernelEvalVec_eq_kernelVec {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (sTest : S) :
    kernelEvalVec k s sTest = ProbabilityTheory.kernelVec k s sTest :=
  rfl

private lemma gram_add_sq_eq_regKernelGram {S : Type*} {N : ℕ} (k : S → S → ℝ)
    (s : Fin N → S) (lam : ℝ) :
    kernelGramMatrix k s + lam ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) =
      ProbabilityTheory.regKernelGram k s lam := by
  ext i j
  simp [ProbabilityTheory.regKernelGram_apply]

/-- Bridge between `gpPosteriorMean` at regularization `lam ^ 2` for a symmetric kernel `k` and
`ProbabilityTheory.gpRegMean` in `PaperLib.Statistics.GaussianProcess.Defs`. -/
theorem gpPosteriorMean_sq_eq_gpRegMean {S : Type*} {N : ℕ} (k : S → S → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : Fin N → S) (z : Fin N → ℝ) (lam : ℝ) (sTest : S) :
    gpPosteriorMean k s z (lam ^ 2) sTest = ProbabilityTheory.gpRegMean k s lam z sTest := by
  rw [gpPosteriorMean_def, ProbabilityTheory.gpRegMean_def, gram_add_sq_eq_regKernelGram,
    kernelEvalVec_eq_kernelVec]
  have hSymm : (ProbabilityTheory.regKernelGram k s lam).IsSymm :=
    ProbabilityTheory.isSymm_regKernelGram hk s lam
  have hInvT : ((ProbabilityTheory.regKernelGram k s lam)⁻¹)ᵀ =
      (ProbabilityTheory.regKernelGram k s lam)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  calc dotProduct z ((ProbabilityTheory.regKernelGram k s lam)⁻¹ *ᵥ
          ProbabilityTheory.kernelVec k s sTest)
      = dotProduct (z ᵥ* (ProbabilityTheory.regKernelGram k s lam)⁻¹)
          (ProbabilityTheory.kernelVec k s sTest) := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (((ProbabilityTheory.regKernelGram k s lam)⁻¹)ᵀ *ᵥ z)
          (ProbabilityTheory.kernelVec k s sTest) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((ProbabilityTheory.regKernelGram k s lam)⁻¹ *ᵥ z)
          (ProbabilityTheory.kernelVec k s sTest) := by rw [hInvT]
    _ = dotProduct (ProbabilityTheory.kernelVec k s sTest)
          ((ProbabilityTheory.regKernelGram k s lam)⁻¹ *ᵥ z) := dotProduct_comm _ _

/-- Bridge between `gpPosteriorVar` at regularization `lam ^ 2` and
`ProbabilityTheory.gpRegVar` in `PaperLib.Statistics.GaussianProcess.Defs`. -/
theorem gpPosteriorVar_sq_eq_gpRegVar {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (lam : ℝ) (sTest : S) :
    gpPosteriorVar k s (lam ^ 2) sTest = ProbabilityTheory.gpRegVar k s lam sTest := by
  rw [gpPosteriorVar_def, ProbabilityTheory.gpRegVar_def, ProbabilityTheory.gpRegCov_def,
    ProbabilityTheory.gpDualWeights_def, gram_add_sq_eq_regKernelGram,
    kernelEvalVec_eq_kernelVec]

/-- Bridge between `gpPosteriorStd` at regularization `lam ^ 2` and
`ProbabilityTheory.gpRegStd` in `PaperLib.Statistics.GaussianProcess.Defs`. -/
theorem gpPosteriorStd_sq_eq_gpRegStd {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (lam : ℝ) (sTest : S) :
    gpPosteriorStd k s (lam ^ 2) sTest = ProbabilityTheory.gpRegStd k s lam sTest := by
  rw [gpPosteriorStd_def, ProbabilityTheory.gpRegStd_def, gpPosteriorVar_sq_eq_gpRegVar]

/-- Bridge between `kernelGramMatrix` and `ProbabilityTheory.kernelSampleGram` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem kernelGramMatrix_eq_kernelSampleGram {S : Type*} {N : ℕ} (k : S → S → ℝ)
    (s : Fin N → S) :
    kernelGramMatrix k s = ProbabilityTheory.kernelSampleGram k s :=
  rfl

/-- Bridge between `kernelEvalVec` and `ProbabilityTheory.kernelCrossVec` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem kernelEvalVec_eq_kernelCrossVec {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (sTest : S) :
    kernelEvalVec k s sTest = ProbabilityTheory.kernelCrossVec k s sTest :=
  rfl

/-- Bridge between `gpPosteriorMean` for a symmetric kernel `k` and
`ProbabilityTheory.kernelRidgeMean` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem gpPosteriorMean_eq_kernelRidgeMean {S : Type*} {N : ℕ} (k : S → S → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (sTest : S) :
    gpPosteriorMean k s z reg sTest = ProbabilityTheory.kernelRidgeMean k reg s z sTest := by
  rw [gpPosteriorMean_def, ProbabilityTheory.kernelRidgeMean_def,
    ← kernelGramMatrix_eq_kernelSampleGram, ← kernelEvalVec_eq_kernelCrossVec]
  set M : Matrix (Fin N) (Fin N) ℝ :=
    kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hMT : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      (ProbabilityTheory.isSymm_kernelSampleGram hk s).eq]
  have hInvT : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMT]
  calc dotProduct z (M⁻¹ *ᵥ kernelEvalVec k s sTest)
      = dotProduct (z ᵥ* M⁻¹) (kernelEvalVec k s sTest) := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct ((M⁻¹)ᵀ *ᵥ z) (kernelEvalVec k s sTest) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (M⁻¹ *ᵥ z) (kernelEvalVec k s sTest) := by rw [hInvT]
    _ = dotProduct (kernelEvalVec k s sTest) (M⁻¹ *ᵥ z) := dotProduct_comm _ _

/-- Bridge between `gpPosteriorVar` and `ProbabilityTheory.kernelRidgeVar` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem gpPosteriorVar_eq_kernelRidgeVar {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) :
    gpPosteriorVar k s reg sTest = ProbabilityTheory.kernelRidgeVar k reg s sTest :=
  rfl

/-- Bridge between `gpPosteriorStd` and `ProbabilityTheory.kernelRidgeStd` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem gpPosteriorStd_eq_kernelRidgeStd {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) :
    gpPosteriorStd k s reg sTest = ProbabilityTheory.kernelRidgeStd k reg s sTest :=
  rfl

/-- Non-degenerate joint-domain witness for `N = 2`, `D = 2`, non-identity positive-definite
weight covariance `covW`, regularization `reg = 1`, and nonzero RKHS weight `w ≠ 0`, simultaneously
inhabiting `gpPosteriorVar_eq_norm_sq_add`, `blrPosteriorMean_eq_gpPosteriorMean`,
`blrPosteriorVar_eq_gpPosteriorVar`, and `abs_gpPosteriorMean_sub_inner_le_of_noiseless`. -/
theorem posteriorAnalysis_joint_domain_inhabited :
    ∃ (covW : Matrix (Fin 2) (Fin 2) ℝ)
      (φ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℝ)
      (w sTest : EuclideanSpace ℝ (Fin 2)),
      let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)
      let Φ := featureDesignMatrix φ s
      let αStar := (kernelGramMatrix k s + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest
      covW ≠ 1 ∧ covW.PosDef ∧ w ≠ 0 ∧ (∀ a b, ⟪ψ a, ψ b⟫_ℝ = k a b) ∧
      gpPosteriorVar k s 1 sTest =
        ‖ψ sTest - ∑ i : Fin 2, αStar i • ψ (s i)‖ ^ 2 + (1 : ℝ) * dotProduct αStar αStar ∧
      dotProduct (φ sTest).ofLp
          (covW *ᵥ (Φᵀ *ᵥ ((Φ * covW * Φᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ z))) =
        gpPosteriorMean k s z 1 sTest ∧
      dotProduct (φ sTest).ofLp (covW *ᵥ (φ sTest).ofLp) -
          dotProduct (φ sTest).ofLp
            (covW *ᵥ (Φᵀ *ᵥ ((Φ * covW * Φᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
              (Φ *ᵥ (covW *ᵥ (φ sTest).ofLp))))) =
        gpPosteriorVar k s 1 sTest ∧
      |gpPosteriorMean k s z 1 sTest - ⟪w, ψ sTest⟫_ℝ| ≤
        ‖w‖ * gpPosteriorStd k s 1 sTest := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 9
  let covW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ (if i = 0 then 2 else 3) * x.ofLp i)
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let z : Fin 2 → ℝ := ![2, 3]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let sTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine ⟨covW, φ, ψ, s, z, w, sTest, ?_⟩
  dsimp only
  have hcov_ne : covW ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [covW, d] at h00
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hcov_pd : covW.PosDef := Matrix.PosDef.diagonal hd_pos
  have hcov_symm : covW.IsSymm := Matrix.isHermitian_iff_isSymm.mp hcov_pd.isHermitian
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [w] at h0
  have hψ : ∀ a b, ⟪ψ a, ψ b⟫_ℝ = dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp) := fun a b ↦ by
    simp only [ψ, φ, covW, d, id_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    norm_num
    ring
  have hz : (fun i : Fin 2 ↦ ⟪w, ψ (s i)⟫_ℝ) = z := by
    ext i
    fin_cases i <;>
      simp [w, ψ, s, z, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  have hvar := gpPosteriorVar_eq_norm_sq_add ψ
    (fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)) hψ s (by norm_num : (0 : ℝ) < 1) sTest
  have hblrM := blrPosteriorMean_eq_gpPosteriorMean φ covW hcov_symm s z 1 sTest
  have hblrV := blrPosteriorVar_eq_gpPosteriorVar φ covW hcov_symm s 1 sTest
  have hnoiseless := abs_gpPosteriorMean_sub_inner_le_of_noiseless ψ
    (fun a b ↦ dotProduct (φ a).ofLp (covW *ᵥ (φ b).ofLp)) hψ s w (by norm_num : (0 : ℝ) < 1) sTest
  rw [one_pow] at hblrM hblrV
  rw [hz] at hnoiseless
  exact ⟨hcov_ne, hcov_pd, hw_ne, hψ, hvar, hblrM, hblrV, hnoiseless⟩

end CanonicalGPBridges

/-! ### 3. Regularization Mismatch and Double-`λ_N` Counterexamples (Appendix B.2) -/

section AppendixA2Counterexamples

/-- Counterexample witnessing the regularization mismatch between the kernel posterior
(with regularization `λ_N ^ 2`) and the random-feature posterior (with regularization `λ_N`): on
the 1-frequency RFF map `rffStateBasis (fun _ ↦ 0)` with matching kernel
`k a b = ⟪rffStateBasis (fun _ ↦ 0) a, rffStateBasis (fun _ ↦ 0) b⟫_ℝ`, taking `λ_N = 2`, `N = 1`,
`s = ![0]`, `z = ![1]`, and `sTest = 0` yields `gpPosteriorMean k s z (λ_N ^ 2) sTest = 1 / 5` vs
`rfPosteriorMean ... s z λ_N sTest = 1 / 3`, and `gpPosteriorVar ... (λ_N ^ 2) = 4 / 5` vs
`rfPosteriorVar ... λ_N = 2 / 3`. -/
theorem erratum_appA2_regularization_mismatch_counterexample :
    ∃ (ω : Fin 1 → EuclideanSpace ℝ (Fin 1)) (s : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (z : Fin 1 → ℝ) (sTest : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      0 < lam ∧
      let φ := rffStateBasis ω
      let k := fun a b ↦ ⟪φ a, φ b⟫_ℝ
      gpPosteriorMean k s z (lam ^ 2) sTest ≠ rfPosteriorMean φ s z lam sTest ∧
        gpPosteriorVar k s (lam ^ 2) sTest ≠ rfPosteriorVar φ s lam sTest := by
  let ω : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let s : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
  let z : Fin 1 → ℝ := ![1]
  let sTest : EuclideanSpace ℝ (Fin 1) := 0
  let lam : ℝ := 2
  refine ⟨ω, s, z, sTest, lam, by norm_num, ?_⟩
  dsimp only
  let φ := rffStateBasis ω
  let k := fun a b ↦ ⟪φ a, φ b⟫_ℝ
  have hlam : (0 : ℝ) < lam := by norm_num
  have hk_one : ∀ a b, k a b = 1 := fun a b ↦ by
    change ⟪rffStateBasis ω a, rffStateBasis ω b⟫_ℝ = 1
    rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_self_eq]
    simp [ω]
  have hK : kernelGramMatrix k s + lam ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of (fun _ _ ↦ 5) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hk_one, lam]
    norm_num
  have hKinv : (kernelGramMatrix k s + lam ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.of (fun _ _ ↦ (1 / 5 : ℝ)) := by
    rw [hK]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hK2 : kernelGramMatrix k s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of (fun _ _ ↦ 3) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hk_one, lam]
    norm_num
  have hK2inv : (kernelGramMatrix k s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
    rw [hK2]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hgpM : gpPosteriorMean k s z (lam ^ 2) sTest = 1 / 5 := by
    rw [gpPosteriorMean_def, hKinv]
    simp [dotProduct, Matrix.mulVec, hk_one, z]
  have hrfM : rfPosteriorMean φ s z lam sTest = 1 / 3 := by
    rw [rfPosteriorMean_eq_gpPosteriorMean φ k (fun _ _ ↦ rfl) s z hlam sTest,
      gpPosteriorMean_def, hK2inv]
    simp [dotProduct, Matrix.mulVec, hk_one, z]
  have hgpV : gpPosteriorVar k s (lam ^ 2) sTest = 4 / 5 := by
    rw [gpPosteriorVar_def, hKinv]
    simp [dotProduct, Matrix.mulVec, hk_one]
    norm_num
  have hrfV : rfPosteriorVar φ s lam sTest = 2 / 3 := by
    rw [rfPosteriorVar_eq_gpPosteriorVar φ k (fun _ _ ↦ rfl) s hlam sTest,
      gpPosteriorVar_def, hK2inv]
    simp [dotProduct, Matrix.mulVec, hk_one]
    norm_num
  rw [hgpM, hrfM, hgpV, hrfV]
  exact ⟨by norm_num, by norm_num⟩

/-- Counterexample showing that multiplying the already-`λ_N`-scaled matrix `G_ADPRF` /
`G_ADRF` by `λ_N` a second time disagrees with the true random-feature posterior variance
`rfPosteriorVar` whenever `λ_N ≠ 1`: for `λ_N = 2`, `N = 1`, `m = 1`, `u = 0`, and constant
`1`-RFF features, `rfPosteriorVar` equals `2 / 3`, whereas `λ_N * rfPosteriorVar = 4 / 3`. -/
theorem erratum_appA2_double_lambda_counterexample :
    ∃ (ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (s : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      0 < lam ∧
      let φAdp := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        adpBasis (fun i ↦ rffStateBasis (ω i)) q.1 q.2
      let φAd := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        adBasis (fun i ↦ rffStateBasis (ω i)) q.1 q.2
      lam * rfPosteriorVar φAdp s lam (x, u) ≠ rfPosteriorVar φAdp s lam (x, u) ∧
        lam * rfPosteriorVar φAd s lam (x, u) ≠ rfPosteriorVar φAd s lam (x, u) := by
  let ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let u : EuclideanSpace ℝ (Fin 1) := 0
  let s : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun _ ↦ (x, u)
  let lam : ℝ := 2
  refine ⟨ω, s, x, u, lam, by norm_num, ?_⟩
  dsimp only
  have hlam : (0 : ℝ) < lam := by norm_num
  have hconst : ∀ i j : Fin 2, ∀ a b : EuclideanSpace ℝ (Fin 1),
      ⟪rffStateBasis (ω i) a, rffStateBasis (ω j) b⟫_ℝ = 1 := fun i j a b ↦ by
    rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
    simp [ω]
  have hadp_inner : ∀ a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) a.1 a.2,
        adpBasis (fun i ↦ rffStateBasis (ω i)) b.1 b.2⟫_ℝ =
      ⟪a.2, b.2⟫_ℝ + 1 := fun a b ↦ by
    rw [inner_adpBasis_eq]
    simp_rw [hconst _ _ a.1 b.1, mul_one]
    have haug : (∑ i : Fin 2, (augControl a.2).ofLp i * (augControl b.2).ofLp i) =
        ⟪augControl a.2, augControl b.2⟫_ℝ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [haug, inner_augControl_eq]
  have had_inner : ∀ a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ⟪adBasis (fun i ↦ rffStateBasis (ω i)) a.1 a.2,
        adBasis (fun i ↦ rffStateBasis (ω i)) b.1 b.2⟫_ℝ =
      (a.2.ofLp 0 + 1) * (b.2.ofLp 0 + 1) := fun a b ↦ by
    rw [inner_adBasis_eq]
    simp_rw [hconst _ _ a.1 b.1, mul_one]
    have hsum2 : ∀ f : Fin 2 → Fin 2 → ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, f i j) = f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hsum2]
    have ha0 : (augControl a.2).ofLp 0 = a.2.ofLp 0 := augControl_castSucc a.2 0
    have ha1 : (augControl a.2).ofLp 1 = 1 := augControl_last a.2
    have hb0 : (augControl b.2).ofLp 0 = b.2.ofLp 0 := augControl_castSucc b.2 0
    have hb1 : (augControl b.2).ofLp 1 = 1 := augControl_last b.2
    rw [ha0, ha1, hb0, hb1]
    ring
  have heval_adp : rfPosteriorVar
      (fun q ↦ adpBasis (fun i ↦ rffStateBasis (ω i)) q.1 q.2) s lam (x, u) = 2 / 3 := by
    rw [rfPosteriorVar_eq_gpPosteriorVar _
      (fun a b ↦ ⟪a.2, b.2⟫_ℝ + 1) hadp_inner s hlam (x, u)]
    have hmat : kernelGramMatrix (fun a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ⟪a.2, b.2⟫_ℝ + 1) s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of (fun _ _ ↦ 3) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [s, u, lam]
      norm_num
    have hinv : (kernelGramMatrix (fun a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ⟪a.2, b.2⟫_ℝ + 1) s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
      rw [hmat]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
    rw [gpPosteriorVar_def, hinv]
    simp [s, u, dotProduct, Matrix.mulVec]
    norm_num
  have heval_ad : rfPosteriorVar
      (fun q ↦ adBasis (fun i ↦ rffStateBasis (ω i)) q.1 q.2) s lam (x, u) = 2 / 3 := by
    rw [rfPosteriorVar_eq_gpPosteriorVar _
      (fun a b ↦ (a.2.ofLp 0 + 1) * (b.2.ofLp 0 + 1)) had_inner s hlam (x, u)]
    have hmat : kernelGramMatrix
        (fun a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (a.2.ofLp 0 + 1) * (b.2.ofLp 0 + 1)) s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of (fun _ _ ↦ 3) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [s, u, lam]
      norm_num
    have hinv : (kernelGramMatrix
        (fun a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (a.2.ofLp 0 + 1) * (b.2.ofLp 0 + 1)) s + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
      rw [hmat]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
    rw [gpPosteriorVar_def, hinv]
    simp [s, u, dotProduct, Matrix.mulVec]
    norm_num
  rw [heval_adp, heval_ad]
  dsimp only [lam]
  exact ⟨by norm_num, by norm_num⟩

end AppendixA2Counterexamples

/-! ### 4. Vanilla-K RBF Kernel Non-Affineness (Section 3.3) -/

section VanillaRbfNonAffineness

/-- Vanilla-K radial basis function (squared-exponential) kernel over concatenated state-control
pairs `s = (x, u)` and `s' = (x', u')` with lengthscale parameter `γ`:
`k(s, s') = exp (-(1 / γ) * (‖s.1 - s'.1‖ ^ 2 + ‖s.2 - s'.2‖ ^ 2))`. -/
noncomputable def vanillaRbfKernel {n m : ℕ} (γ : ℝ)
    (s s' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-(1 / γ) * (‖s.1 - s'.1‖ ^ 2 + ‖s.2 - s'.2‖ ^ 2))

/-- Unfolding equation for `vanillaRbfKernel`. -/
lemma vanillaRbfKernel_def {n m : ℕ} (γ : ℝ)
    (s s' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    vanillaRbfKernel γ s s' =
      Real.exp (-(1 / γ) * (‖s.1 - s'.1‖ ^ 2 + ‖s.2 - s'.2‖ ^ 2)) := by
  unfold vanillaRbfKernel
  rfl

/-- Bridge between `vanillaRbfKernel` and the canonical `ProbabilityTheory.rbfKernel` on the
`L²`-product `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
theorem vanillaRbfKernel_eq_rbfKernel {n m : ℕ} (γ : ℝ)
    (s s' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    vanillaRbfKernel γ s s' =
      ProbabilityTheory.rbfKernel (1 / γ) (WithLp.toLp 2 s) (WithLp.toLp 2 s') := by
  rw [vanillaRbfKernel_def, ProbabilityTheory.rbfKernel_def,
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 s - WithLp.toLp 2 s')]
  rfl

/-- Positive semidefiniteness of `vanillaRbfKernel γ` for `0 < γ`, pulled back from
`ProbabilityTheory.posSemidef_rbfKernel`. -/
theorem posSemidef_vanillaRbfKernel {n m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Matrix.PosSemidef (vanillaRbfKernel (n := n) (m := m) γ) := by
  have heq : vanillaRbfKernel (n := n) (m := m) γ =
      Matrix.submatrix (ProbabilityTheory.rbfKernel (1 / γ))
        (WithLp.toLp 2) (WithLp.toLp 2) := by
    ext s s'
    exact vanillaRbfKernel_eq_rbfKernel γ s s'
  rw [heq]
  exact (ProbabilityTheory.posSemidef_rbfKernel (one_div_nonneg.mpr hγ.le)).submatrix
    (WithLp.toLp 2)

/-- Non-affineness of the Vanilla-K RBF kernel in the control input `u` whenever `0 < m` and
`0 < γ`: for any center `(x', u')`, the section `fun x u ↦ vanillaRbfKernel γ (x', u') (x, u)`
fails `IsAffineInControl`. -/
theorem not_isAffineInControl_vanillaRbfKernel {n m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (x' : EuclideanSpace ℝ (Fin n)) (u' : EuclideanSpace ℝ (Fin m)) :
    ¬ IsAffineInControl (fun x u ↦ vanillaRbfKernel γ (x', u') (x, u)) := by
  intro haff
  obtain ⟨a, b, hab⟩ := haff x'
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have h0 := hab u'
  have hp := hab (u' + e₀)
  have hm' := hab (u' - e₀)
  dsimp only at h0 hp hm'
  have hv0 : vanillaRbfKernel γ (x', u') (x', u') = 1 := by
    simp [vanillaRbfKernel_def]
  have hvp : vanillaRbfKernel γ (x', u') (x', u' + e₀) = Real.exp (-(1 / γ)) := by
    rw [vanillaRbfKernel_def]
    have hsub : u' - (u' + e₀) = -e₀ := by abel
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hsub, norm_neg, he₀_norm, one_pow,
      mul_one]
  have hvm : vanillaRbfKernel γ (x', u') (x', u' - e₀) = Real.exp (-(1 / γ)) := by
    rw [vanillaRbfKernel_def]
    have hsub : u' - (u' - e₀) = e₀ := by abel
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hsub, he₀_norm, one_pow, mul_one]
  rw [hv0] at h0
  rw [hvp, inner_add_right] at hp
  rw [hvm, inner_sub_right] at hm'
  have hexp_eq : Real.exp (-(1 / γ)) = 1 := by linarith
  have hexp_lt : Real.exp (-(1 / γ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hγ))
  linarith

/-- Non-affineness of the single-sample GP posterior mean built with the Vanilla-K RBF kernel
whenever `0 < m`, `0 < γ`, `0 < reg`, and `z₀ ≠ 0`. -/
theorem not_isAffineInControl_gpPosteriorMean_vanillaRbfKernel {n m : ℕ} (hm : 0 < m)
    {γ reg : ℝ} (hγ : 0 < γ) (hreg : 0 < reg)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    ¬ IsAffineInControl
      (fun x u ↦ gpPosteriorMean (vanillaRbfKernel γ) ![s₀] ![z₀] reg (x, u)) := by
  intro haff
  have hpos : (0 : ℝ) < 1 + reg := by linarith
  have hdiag : vanillaRbfKernel γ s₀ s₀ = 1 := by
    simp [vanillaRbfKernel_def]
  have hmat : kernelGramMatrix (vanillaRbfKernel γ) ![s₀] +
      reg • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of (fun _ _ ↦ 1 + reg) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hdiag]
  have hinv : (kernelGramMatrix (vanillaRbfKernel γ) ![s₀] +
      reg • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = Matrix.of (fun _ _ ↦ (1 + reg)⁻¹) := by
    rw [hmat]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hpos.ne']
  have hmean : ∀ x u,
      gpPosteriorMean (vanillaRbfKernel γ) ![s₀] ![z₀] reg (x, u) =
        (z₀ / (1 + reg)) * vanillaRbfKernel γ s₀ (x, u) := fun x u ↦ by
    rw [gpPosteriorMean_def, hinv]
    simp [dotProduct, Matrix.mulVec, div_eq_mul_inv]
    ring
  have hc_ne : z₀ / (1 + reg) ≠ 0 := div_ne_zero hz₀ hpos.ne'
  refine not_isAffineInControl_vanillaRbfKernel hm hγ s₀.1 s₀.2 fun x ↦ ?_
  obtain ⟨a, b, hab⟩ := haff x
  refine ⟨(z₀ / (1 + reg))⁻¹ • a, (z₀ / (1 + reg))⁻¹ * b, fun u ↦ ?_⟩
  have hu := hab u
  dsimp only at hu ⊢
  rw [hmean x u] at hu
  rw [real_inner_smul_left]
  calc vanillaRbfKernel γ (s₀.1, s₀.2) (x, u)
      = (z₀ / (1 + reg))⁻¹ * ((z₀ / (1 + reg)) * vanillaRbfKernel γ s₀ (x, u)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    _ = (z₀ / (1 + reg))⁻¹ * (⟪a, u⟫_ℝ + b) := by rw [hu]
    _ = (z₀ / (1 + reg))⁻¹ * ⟪a, u⟫_ℝ + (z₀ / (1 + reg))⁻¹ * b := by ring

end VanillaRbfNonAffineness

end Papers.arxiv_2406_06514
