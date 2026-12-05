module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.TaskFeatureRisk

/-!
# Optimal Predictors and Exact Risk for the Task-Feature Alignment Model

Derives the complete-the-square identity, strong convexity (`0 < n`, `γ ≠ 0`), exact optimal
predictor and risk (**Theorem 5**, `\eqref{formula task feature app 1}`),
an explicit finite-dimensional counterexample `tfa_paper_counterexample_fin2` to the paper's
`\Delta_4^{\mathrm{paper}}` formula on `tfaCanonicalMeasure`, and defines the large-dimension
approximation targets `tfaApproxScalar` and `tfaApproxRisk`.

## Main declarations

* `Papers.arxiv_2407_10005.tfaDelta0`, `Papers.arxiv_2407_10005.tfaDelta1`,
  `Papers.arxiv_2407_10005.tfaDelta2`, `Papers.arxiv_2407_10005.tfaDelta3`,
  `Papers.arxiv_2407_10005.tfaDelta4True`, `Papers.arxiv_2407_10005.tfaDelta4Paper`.
* `Papers.arxiv_2407_10005.tfaOptNumer`, `Papers.arxiv_2407_10005.tfaOptDenom`,
  `Papers.arxiv_2407_10005.tfaOptDenomDiv`, `Papers.arxiv_2407_10005.tfaOptScalar`,
  `Papers.arxiv_2407_10005.tfaOptRisk`, `Papers.arxiv_2407_10005.tfaPaperDenom`,
  `Papers.arxiv_2407_10005.tfaPaperScalar`, `Papers.arxiv_2407_10005.tfaPaperRisk`,
  `Papers.arxiv_2407_10005.tfaApproxScalar`, `Papers.arxiv_2407_10005.tfaApproxRisk`.
* `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_tfa`,
  `Papers.arxiv_2407_10005.thm_feature_exact`,
  `Papers.arxiv_2407_10005.thm_feature_exact_unique`,
  `Papers.arxiv_2407_10005.tfa_paper_counterexample_fin2`.

## Source correspondence

* `app/proof_feature.tex`: lines 13–45 (`\label{thm:feature app}`,
  `\eqref{formula task feature app 1}`), lines 166–205.

## Formalization Notes

* `\Delta_4` in Theorem 5 (`app/proof_feature.tex:43,199,200`) equals
  `(d + 2) * (3 * n + d + 5)` (`tfaDelta4True`) rather than
  `(d + 2) * (3 * n + d + 3) + (d + 8)` (`tfaDelta4Paper`), due to the missing `2 N_1 + (d + 2) N_2`
  terms from `\eqref{cross moment 4}` and the spurious `\alpha^2 n N_4` term.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2407_10005

/-! ### 1. Exact and approximate TFA optimal parameters and trace identities -/

section TfaDefinitionsAndTraces

/-- Dimension constant `\Delta_0 = d + 2` for task-feature alignment. -/
def tfaDelta0 (d : ℕ) : ℝ := (d + 2 : ℝ)

theorem tfaDelta0_def (d : ℕ) : tfaDelta0 d = (d + 2 : ℝ) := rfl

/-- Dimension constant `\Delta_1 = (d + 2)(d + 4)` for task-feature alignment. -/
def tfaDelta1 (d : ℕ) : ℝ := (d + 2 : ℝ) * (d + 4 : ℝ)

theorem tfaDelta1_def (d : ℕ) : tfaDelta1 d = (d + 2 : ℝ) * (d + 4 : ℝ) := rfl

/-- Polynomial coefficient `\Delta_2 = (d + 2)(d + 4)(d + 6) n` for task-feature alignment. -/
def tfaDelta2 (n d : ℕ) : ℝ := (d + 2 : ℝ) * (d + 4 : ℝ) * (d + 6 : ℝ) * (n : ℝ)

theorem tfaDelta2_def (n d : ℕ) :
    tfaDelta2 n d = (d + 2 : ℝ) * (d + 4 : ℝ) * (d + 6 : ℝ) * (n : ℝ) := rfl

/-- Polynomial coefficient `\Delta_3 = (d + 2)(d + 4)(3 n + 4)` for task-feature alignment. -/
def tfaDelta3 (n d : ℕ) : ℝ := (d + 2 : ℝ) * (d + 4 : ℝ) * (3 * (n : ℝ) + 4)

theorem tfaDelta3_def (n d : ℕ) :
    tfaDelta3 n d = (d + 2 : ℝ) * (d + 4 : ℝ) * (3 * (n : ℝ) + 4) := rfl

/-- Exact quadratic-in-`\alpha` denominator coefficient `\Delta_4 = (d + 2)(3 n + d + 5)`. -/
def tfaDelta4True (n d : ℕ) : ℝ := (d + 2 : ℝ) * (3 * (n : ℝ) + (d : ℝ) + 5)

theorem tfaDelta4True_def (n d : ℕ) :
    tfaDelta4True n d = (d + 2 : ℝ) * (3 * (n : ℝ) + (d : ℝ) + 5) := rfl

/-- Variant quadratic-in-`\alpha` coefficient `(d + 2)(3 n + d + 3) + (d + 8)`. -/
def tfaDelta4Paper (n d : ℕ) : ℝ := (d + 2 : ℝ) * (3 * (n : ℝ) + (d : ℝ) + 3) + (d + 8 : ℝ)

theorem tfaDelta4Paper_def (n d : ℕ) :
    tfaDelta4Paper n d = (d + 2 : ℝ) * (3 * (n : ℝ) + (d : ℝ) + 3) + (d + 8 : ℝ) := rfl

/-- Numerator polynomial `\Delta_1 \alpha^4 + 2 \Delta_0 \alpha^2 + 1` of the optimal TFA weight. -/
def tfaOptNumer (d : ℕ) (α : ℝ) : ℝ :=
  tfaDelta1 d * α ^ 4 + 2 * tfaDelta0 d * α ^ 2 + 1

theorem tfaOptNumer_def (d : ℕ) (α : ℝ) :
    tfaOptNumer d α = tfaDelta1 d * α ^ 4 + 2 * tfaDelta0 d * α ^ 2 + 1 := rfl

/-- Scaled denominator (free of division by `\gamma^2`) in the exact TFA optimal weight `c`. -/
def tfaOptDenom (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  γ ^ 2 * (tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 +
      tfaDelta4True n d * α ^ 2 + (d + n + 1 : ℝ)) +
    σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1)

theorem tfaOptDenom_def (n d : ℕ) (α γ σ : ℝ) :
    tfaOptDenom n d α γ σ =
      γ ^ 2 * (tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 +
          tfaDelta4True n d * α ^ 2 + (d + n + 1 : ℝ)) +
        σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1) := rfl

/-- Unscaled denominator `\Delta_2 \alpha^6 + \Delta_3 \alpha^4 + \Delta_4 \alpha^2
+ (d + n + 1) + \sigma^2 (\Delta_0 \alpha^4 + 2 \alpha^2 + 1) / \gamma^2` of the TFA weight. -/
def tfaOptDenomDiv (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 + tfaDelta4True n d * α ^ 2 + (d + n + 1 : ℝ) +
    σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1) / γ ^ 2

theorem tfaOptDenomDiv_def (n d : ℕ) (α γ σ : ℝ) :
    tfaOptDenomDiv n d α γ σ =
      tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 + tfaDelta4True n d * α ^ 2 + (d + n + 1 : ℝ) +
        σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1) / γ ^ 2 := rfl

/-- Exact optimal isotropic weight scalar `c` for task-feature alignment PGD. -/
def tfaOptScalar (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  γ ^ 2 * tfaOptNumer d α / tfaOptDenom n d α γ σ

theorem tfaOptScalar_def (n d : ℕ) (α γ σ : ℝ) :
    tfaOptScalar n d α γ σ = γ ^ 2 * tfaOptNumer d α / tfaOptDenom n d α γ σ := rfl

theorem tfaOptScalar_eq_div {n d : ℕ} {α γ σ : ℝ} (hγ : γ ≠ 0) :
    tfaOptScalar n d α γ σ = tfaOptNumer d α / tfaOptDenomDiv n d α γ σ := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hd : tfaOptDenom n d α γ σ = γ ^ 2 * tfaOptDenomDiv n d α γ σ := by
    rw [tfaOptDenom_def, tfaOptDenomDiv_def]; field_simp [hγ2]
  rw [tfaOptScalar_def, hd, mul_div_mul_left _ _ hγ2]

/-- Exact minimum population risk `\mathcal{L}_\star` for task-feature alignment PGD. -/
def tfaOptRisk (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  (d : ℝ) * γ ^ 2 * (tfaDelta0 d * α ^ 2 + 1) + σ ^ 2 -
    tfaOptScalar n d α γ σ * n * d * γ ^ 2 * tfaOptNumer d α

theorem tfaOptRisk_def (n d : ℕ) (α γ σ : ℝ) :
    tfaOptRisk n d α γ σ =
      (d : ℝ) * γ ^ 2 * (tfaDelta0 d * α ^ 2 + 1) + σ ^ 2 -
        tfaOptScalar n d α γ σ * n * d * γ ^ 2 * tfaOptNumer d α := rfl

/-- Variant unscaled denominator obtained by substituting `tfaDelta4Paper` for `tfaDelta4True`. -/
def tfaPaperDenom (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 + tfaDelta4Paper n d * α ^ 2 + (d + n + 1 : ℝ) +
    σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1) / γ ^ 2

theorem tfaPaperDenom_def (n d : ℕ) (α γ σ : ℝ) :
    tfaPaperDenom n d α γ σ =
      tfaDelta2 n d * α ^ 6 + tfaDelta3 n d * α ^ 4 + tfaDelta4Paper n d * α ^ 2 + (d + n + 1 : ℝ) +
        σ ^ 2 * (tfaDelta0 d * α ^ 4 + 2 * α ^ 2 + 1) / γ ^ 2 := rfl

/-- Variant isotropic weight scalar `tfaOptNumer / tfaPaperDenom` formed with `tfaDelta4Paper`. -/
def tfaPaperScalar (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  tfaOptNumer d α / tfaPaperDenom n d α γ σ

theorem tfaPaperScalar_def (n d : ℕ) (α γ σ : ℝ) :
    tfaPaperScalar n d α γ σ = tfaOptNumer d α / tfaPaperDenom n d α γ σ := rfl

/-- Variant risk expression formed by substituting `tfaPaperScalar` for `tfaOptScalar`. -/
def tfaPaperRisk (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  (d : ℝ) * γ ^ 2 * (tfaDelta0 d * α ^ 2 + 1) + σ ^ 2 -
    tfaPaperScalar n d α γ σ * n * d * γ ^ 2 * tfaOptNumer d α

theorem tfaPaperRisk_def (n d : ℕ) (α γ σ : ℝ) :
    tfaPaperRisk n d α γ σ =
      (d : ℝ) * γ ^ 2 * (tfaDelta0 d * α ^ 2 + 1) + σ ^ 2 -
        tfaPaperScalar n d α γ σ * n * d * γ ^ 2 * tfaOptNumer d α := rfl

/-- High-dimensional approximate weight scalar `1 / (\kappa n + (d + \sigma^2) / \kappa)` with
`\kappa = \alpha^2 d + 1`. -/
def tfaApproxScalar (n d : ℕ) (α σ : ℝ) : ℝ :=
  let κ := α ^ 2 * (d : ℝ) + 1
  1 / (κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ)

theorem tfaApproxScalar_def (n d : ℕ) (α σ : ℝ) :
    tfaApproxScalar n d α σ =
      1 / ((α ^ 2 * (d : ℝ) + 1) * (n : ℝ) + ((d : ℝ) + σ ^ 2) / (α ^ 2 * (d : ℝ) + 1)) := rfl

/-- High-dimensional approximate risk `d + \sigma^2 - \kappa n d / (\kappa n + (d + \sigma^2) /
\kappa)` with `\kappa = \alpha^2 d + 1`. -/
def tfaApproxRisk (n d : ℕ) (α σ : ℝ) : ℝ :=
  let κ := α ^ 2 * (d : ℝ) + 1
  (d : ℝ) + σ ^ 2 - κ * (n : ℝ) * (d : ℝ) / (κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ)

theorem tfaApproxRisk_def (n d : ℕ) (α σ : ℝ) :
    tfaApproxRisk n d α σ =
      (d : ℝ) + σ ^ 2 - (α ^ 2 * (d : ℝ) + 1) * (n : ℝ) * (d : ℝ) /
        ((α ^ 2 * (d : ℝ) + 1) * (n : ℝ) + ((d : ℝ) + σ ^ 2) / (α ^ 2 * (d : ℝ) + 1)) := rfl

private lemma trace_mul_transpose_nonneg_tfa {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (B * Bᵀ).trace := by
  have heq : (B * Bᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [heq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma traceN2_eq_norm_sq_tfa {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN2 W = ‖W‖ ^ 2 := by
  rw [traceN2_def, Matrix.frobenius_norm_def]
  have hsum : (W * Wᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, (W i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖W i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num [hsum]

private lemma traceN1_nonneg_tfa {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ traceN1 W := by
  have hsym : traceN1 W = W.trace ^ 2 + (1 / 2 : ℝ) * ((W + Wᵀ) * (W + Wᵀ)ᵀ).trace := by
    have htr : ((W + Wᵀ) * (W + Wᵀ)ᵀ).trace = 2 * (W * Wᵀ).trace + 2 * (W * W).trace := by
      rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      have h1 : (Wᵀ * W).trace = (W * Wᵀ).trace := Matrix.trace_mul_comm Wᵀ W
      have h2 : (Wᵀ * Wᵀ).trace = (W * W).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      linarith
    rw [traceN1_def, htr]
    ring
  rw [hsym]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (trace_mul_transpose_nonneg_tfa (W + Wᵀ)))

private lemma traceN1_smul_one_add_tfa {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    traceN1 (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) =
      c ^ 2 * d * (d + 2 : ℝ) + 2 * c * (d + 2 : ℝ) * traceN3 Δ + traceN1 Δ := by
  have htr1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ).trace = c * d + Δ.trace := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have htr2 : ((c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) *
      (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ)ᵀ).trace =
      c ^ 2 * d + 2 * c * Δ.trace + (Δ * Δᵀ).trace := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose]
    ring
  have htr3 : ((c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) *
      (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ)).trace =
      c ^ 2 * d + 2 * c * Δ.trace + (Δ * Δ).trace := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    ring
  rw [traceN1_def, traceN1_def, traceN3_def, htr1, htr2, htr3]
  ring

private lemma traceN2_smul_one_add_tfa {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    traceN2 (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) =
      c ^ 2 * d + 2 * c * traceN3 Δ + traceN2 Δ := by
  rw [traceN2_def, traceN2_def, traceN3_def]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose]
  ring

private lemma traceN3_smul_one_add_tfa {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    traceN3 (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) = c * d + traceN3 Δ := by
  rw [traceN3_def, traceN3_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]

private lemma tfaOptDenom_pos {n d : ℕ} {α γ σ : ℝ} (hγσ : γ ≠ 0 ∨ σ ≠ 0) :
    0 < tfaOptDenom n d α γ σ := by
  rw [tfaOptDenom_def, tfaDelta0_def, tfaDelta2_def, tfaDelta3_def, tfaDelta4True_def]
  have hp1 : 0 ≤ tfaDelta2 n d * α ^ 6 := by rw [tfaDelta2_def]; positivity
  have hp2 : 0 ≤ tfaDelta3 n d * α ^ 4 := by rw [tfaDelta3_def]; positivity
  have hp3 : 0 ≤ tfaDelta4True n d * α ^ 2 := by rw [tfaDelta4True_def]; positivity
  have hp4 : (1 : ℝ) ≤ (d + n + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n]
  have hp5 : (1 : ℝ) ≤ (d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2 + 1 := by
    have : 0 ≤ (d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2 := by positivity
    linarith
  rcases hγσ with hγ | hσ
  · have h1 : 0 < γ ^ 2 * ((d + 2 : ℝ) * (d + 4 : ℝ) * (d + 6 : ℝ) * n * α ^ 6 +
        (d + 2 : ℝ) * (d + 4 : ℝ) * (3 * n + 4 : ℝ) * α ^ 4 +
        (d + 2 : ℝ) * (3 * n + d + 5 : ℝ) * α ^ 2 + (d + n + 1 : ℝ)) := by positivity
    have h2 : 0 ≤ σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2 + 1) := by positivity
    linarith
  · have h1 : 0 ≤ γ ^ 2 * ((d + 2 : ℝ) * (d + 4 : ℝ) * (d + 6 : ℝ) * n * α ^ 6 +
        (d + 2 : ℝ) * (d + 4 : ℝ) * (3 * n + 4 : ℝ) * α ^ 4 +
        (d + 2 : ℝ) * (3 * n + d + 5 : ℝ) * α ^ 2 + (d + n + 1 : ℝ)) := by positivity
    have h2 : 0 < σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2 + 1) := by
      exact mul_pos (sq_pos_of_ne_zero hσ) (by linarith)
    linarith

private lemma tfa_coeffs_relation {n d : ℕ} (hn : 0 < n) {α γ σ : ℝ} (hγσ : γ ≠ 0 ∨ σ ≠ 0) :
    ((d + 2 : ℝ) * (γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4) +
        (γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
          (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1))) * tfaOptScalar n d α γ σ =
      γ ^ 2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) := by
  have hden : tfaOptDenom n d α γ σ ≠ 0 := (tfaOptDenom_pos hγσ).ne'
  have hid : (d + 2 : ℝ) * (γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4) +
      (γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
        (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1)) = (n : ℝ) * tfaOptDenom n d α γ σ := by
    rw [tfaB1True_def, tfaB2True_def, tfaB3True_def, tfaOptDenom_def, tfaDelta0_def,
      tfaDelta2_def, tfaDelta3_def, tfaDelta4True_def]
    ring
  have hrhs : γ ^ 2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) =
      (n : ℝ) * (γ ^ 2 * tfaOptNumer d α) := by
    rw [tfaB4_def, tfaB5_def, tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]
    ring
  rw [hid, hrhs, tfaOptScalar_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hden, hn0]

private lemma pgdRisk_tfa_complete_square {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    let c := tfaOptScalar n d α γ σ
    let K₁ := γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4
    let K₂ := γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
      (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1)
    pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W =
      tfaOptRisk n d α γ σ + K₁ * traceN1 (W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        K₂ * traceN2 (W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  dsimp only
  let c := tfaOptScalar n d α γ σ
  let K₁ := γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4
  let K₂ := γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
    (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1)
  let K₃ := γ ^ 2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α)
  let Δ := W - c • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hW : W = c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ := by simp [Δ]
  have hΔ : W - c • (1 : Matrix (Fin d) (Fin d) ℝ) = Δ := rfl
  by_cases hcase : n = 0 ∨ (γ = 0 ∧ σ = 0)
  · rcases hcase with rfl | ⟨rfl, rfl⟩
    · rw [pgdRisk_tfa_eq h_tfa γ W, tfaOptRisk_def, tfaDelta0_def]
      simp [tfaB1True_def, tfaB2True_def, tfaB3True_def, tfaB4_def, tfaB5_def]
      ring
    · rw [pgdRisk_tfa_eq h_tfa 0 W, tfaOptRisk_def]
      simp
  · push Not at hcase
    have hn : 0 < n := Nat.pos_of_ne_zero hcase.1
    have hγσ : γ ≠ 0 ∨ σ ≠ 0 := by tauto
    have hrel : ((d + 2 : ℝ) * K₁ + K₂) * c = K₃ := tfa_coeffs_relation hn hγσ
    have hrisk : pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W =
        K₁ * traceN1 W + K₂ * traceN2 W - 2 * K₃ * traceN3 W +
          (d : ℝ) * γ ^ 2 * ((d + 2 : ℝ) * α ^ 2 + 1) + σ ^ 2 := by
      rw [pgdRisk_tfa_eq h_tfa γ W]; dsimp [K₁, K₂, K₃]; ring
    have hK₃ : K₃ = (n : ℝ) * γ ^ 2 * tfaOptNumer d α := by
      dsimp [K₃]; rw [tfaB4_def, tfaB5_def, tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]; ring
    rw [hrisk, hΔ, hW, traceN1_smul_one_add_tfa, traceN2_smul_one_add_tfa,
      traceN3_smul_one_add_tfa, tfaOptRisk_def, tfaDelta0_def]
    change _ = (d : ℝ) * γ ^ 2 * ((d + 2 : ℝ) * α ^ 2 + 1) + σ ^ 2 -
      c * (n : ℝ) * (d : ℝ) * γ ^ 2 * tfaOptNumer d α +
      K₁ * traceN1 Δ + K₂ * traceN2 Δ
    linear_combination (c * d + 2 * traceN3 Δ) * hrel - c * d * hK₃

end TfaDefinitionsAndTraces

/-! ### 2. Strong convexity, Theorem 5, and erratum witness -/

section TfaExactTheorems

private lemma optRisk_equivalence_of_tfa {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query =
      optAttRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    optWpgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query =
      optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query =
      optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W =
        optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query →
      ssmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query := by
  have heqv := optRisk_equivalence (hasZeroOddDataMoments_tfa h_tfa γ)
    (hasIndependentZeroOddNoise_tfa h_tfa γ)
  have hs := heqv.2.2 (hasExchangeableDemos_tfa h_tfa γ)
  exact ⟨heqv.1, heqv.2.1, hs.1, hs.2⟩

/-- Strong convexity of `pgdRisk` (equivalently `tfaScaledRisk`) under `IsTfaLinearData` whenever
`0 < n` and `γ ≠ 0`. -/
theorem pgdRisk_strongConvexOn_tfa {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0)
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) :
    let m := 2 * (γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
      (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1))
    0 < m ∧ StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query) := by
  dsimp only
  let K₁ := γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4
  let K₂ := γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
    (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1)
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; rw [tfaB1True_def]; positivity
  have hK₂_pos : 0 < K₂ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
    have hb3 : (n : ℝ) ≤ tfaB3True n d α := by
      rw [tfaB3True_def]
      have h1 : 0 ≤ α ^ 2 * n * (d + 2 : ℝ) * (α ^ 2 * n * (d + 4 : ℝ) + 2 * n + d + 3) := by
        positivity
      have h2 : (n : ℝ) ≤ (n : ℝ) * (d + n + 1 : ℝ) := by nlinarith
      linarith
    have h2 : 0 ≤ γ ^ 2 * α ^ 2 * tfaB2True n d α := by rw [tfaB2True_def]; positivity
    have h3 : 0 ≤ (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1) := by positivity
    dsimp [K₂]; nlinarith
  have hm_pos : 0 < 2 * K₂ := by linarith
  have hdata := hasZeroOddDataMoments_tfa h_tfa γ
  have hnoise := hasIndependentZeroOddNoise_tfa h_tfa γ
  refine ⟨hm_pos, (pgdRisk_strongConvexOn_iff hdata.1 hnoise (2 * K₂)).mpr
    ((strongConvexOn_pgdQuadObj_iff hdata.1 hnoise (2 * K₂)).mpr fun W ↦ ?_)⟩
  rw [pgdQuadObj_tfa_eq h_tfa γ W]
  have hq : K₁ * traceN1 W + K₂ * traceN2 W =
      γ ^ 2 * (α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W) +
        (n : ℝ) * σ ^ 2 * (α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W) := by
    dsimp [K₁, K₂]; ring
  rw [← hq, traceN2_eq_norm_sq_tfa]
  have h1 : 0 ≤ K₁ * traceN1 W := mul_nonneg hK₁_nn (traceN1_nonneg_tfa W)
  linarith

/-- Under `IsTfaLinearData` and label scale `γ`, `W_opt = tfaOptScalar n d α γ σ • 1` globally
minimizes both `tfaScaledRisk` and `pgdRisk`, attaining `optPgdRisk = optAttRisk = optSsmRisk =
tfaOptRisk n d α γ σ`. -/
theorem thm_feature_exact {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    let W_opt := tfaOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
    IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W_opt ∧
    IsMinOn (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query) Set.univ W_opt ∧
    tfaScaledRisk P γ X x β ξ ξ_query W_opt = tfaOptRisk n d α γ σ ∧
    optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk n d α γ σ ∧
    optAttRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk n d α γ σ ∧
    optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk n d α γ σ := by
  dsimp only
  let c := tfaOptScalar n d α γ σ
  let W_opt := c • (1 : Matrix (Fin d) (Fin d) ℝ)
  let K₁ := γ ^ 2 * α ^ 2 * tfaB1True n d α + (n : ℝ) * σ ^ 2 * α ^ 4
  let K₂ := γ ^ 2 * (α ^ 2 * tfaB2True n d α + tfaB3True n d α) +
    (n : ℝ) * σ ^ 2 * (2 * α ^ 2 + 1)
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; rw [tfaB1True_def]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; rw [tfaB2True_def, tfaB3True_def]; positivity
  have hval : pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W_opt = tfaOptRisk n d α γ σ := by
    rw [pgdRisk_tfa_complete_square h_tfa W_opt, sub_self]
    simp [traceN1_def, traceN2_def]
  have hmin : IsMinOn (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query) Set.univ W_opt := fun W _ ↦ by
    change pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W_opt ≤
      pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W
    rw [hval, pgdRisk_tfa_complete_square h_tfa W]
    have h1 : 0 ≤ K₁ * traceN1 (W - W_opt) := mul_nonneg hK₁_nn (traceN1_nonneg_tfa _)
    have h2 : 0 ≤ K₂ * traceN2 (W - W_opt) := by
      rw [traceN2_eq_norm_sq_tfa]; exact mul_nonneg hK₂_nn (sq_nonneg _)
    linarith
  have hmin_sc : IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W_opt := fun W hW ↦ by
    simpa [tfaScaledRisk_eq_pgdRisk] using hmin hW
  have hval_sc : tfaScaledRisk P γ X x β ξ ξ_query W_opt = tfaOptRisk n d α γ σ := by
    rw [tfaScaledRisk_eq_pgdRisk, hval]
  have hopt_pgd : optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk n d α γ σ := by
    rw [← hval]
    refine le_antisymm (optPgdRisk_le ..) ?_
    rw [optPgdRisk_def]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ hW ▸ hmin (Set.mem_univ W)
  have heqv := optRisk_equivalence_of_tfa h_tfa γ
  exact ⟨hmin_sc, hmin, hval_sc, hopt_pgd, heqv.1.symm.trans hopt_pgd,
    heqv.2.2.1.symm.trans hopt_pgd⟩

/-- When `0 < n` and `γ ≠ 0`, `tfaOptScalar n d α γ σ • 1` is the unique global minimizer of
`tfaScaledRisk` and `pgdRisk` under `IsTfaLinearData`, canonical linear attention and all-ones H3
SSM achieve the optimal risk, and every optimal linear-attention predictor agrees `P`-a.e. with
`pgdPred W_opt`. -/
theorem thm_feature_exact_unique {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0)
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) :
    let W_opt := tfaOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query) Set.univ W → W = W_opt) ∧
    attRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
      (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) =
      optAttRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    (∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
      attRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query Wk Wq Wv v =
        optAttRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query →
      attEffectiveWeight Wk Wq Wv v = W_opt ∧
      (fun ω ↦ attPred Wk Wq Wv v (X ω)
        (linearDemoLabels (X ω) (γ • β ω) (ξ ω)) (x ω)) =ᵐ[P]
        (fun ω ↦ pgdPred W_opt (X ω)
          (linearDemoLabels (X ω) (γ • β ω) (ξ ω)) (x ω))) ∧
    ssmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query (ssmWkOfWpgd W_opt) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query := by
  dsimp only
  let W_opt := tfaOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨hm_pos, hsc⟩ := pgdRisk_strongConvexOn_tfa hn hγ h_tfa
  have hthm := thm_feature_exact h_tfa γ
  have hdata := hasZeroOddDataMoments_tfa h_tfa γ
  have hnoise := hasIndependentZeroOddNoise_tfa h_tfa γ
  obtain ⟨W₀, _, hW₀_uniq⟩ :=
    existsUnique_isMinOn_pgdRisk_of_strongConvexOn hdata.1 hnoise hm_pos hsc
  have huniq : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query) Set.univ W → W = W_opt := fun W hW ↦
    (hW₀_uniq W hW).trans (hW₀_uniq W_opt hthm.2.1).symm
  have huniq_sc : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W → W = W_opt := fun W hW ↦
    huniq W fun W' hW' ↦ by simpa [tfaScaledRisk_eq_pgdRisk] using hW hW'
  obtain ⟨W₁, hW₁, _⟩ := optAttPred_ae_eq_optPgdPred hdata hnoise hm_pos hsc
  have hW₁_eq : W₁ = W_opt := huniq W₁ fun W _ ↦ by
    rw [hW₁.1]; exact optPgdRisk_le P X x (fun ω ↦ γ • β ω) ξ ξ_query W
  subst hW₁_eq
  have heqv := optRisk_equivalence_of_tfa h_tfa γ
  refine ⟨huniq_sc, huniq, hW₁.2.1, hW₁.2.2, heqv.2.2.2 W_opt ?_⟩
  rw [← tfaScaledRisk_eq_pgdRisk, hthm.2.2.1, hthm.2.2.2.1]

/-- Two-dimensional task-feature alignment Gaussian evaluation (`d = 2, n = 1, α = 1, γ = 1,
σ = 0`) separating `tfaOptScalar` (`33 / 404`) from `tfaPaperScalar` (`33 / 406`): here
`W_opt = (33 / 404) • 1` is the unique global minimizer of `tfaScaledRisk` achieving risk
`931 / 202`, whereas `(33 / 406) • 1` achieves strictly larger risk. -/
theorem tfa_paper_counterexample_fin2 :
    let P := tfaCanonicalMeasure 1 2 0
    let X : _ → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ (tfaSignalMap (n := 1) (d := 2) 1 ω.1).1
    let x : _ → Fin 2 → ℝ := fun ω ↦ (tfaSignalMap (n := 1) (d := 2) 1 ω.1).2.1
    let β : _ → Fin 2 → ℝ := fun ω ↦ (tfaSignalMap (n := 1) (d := 2) 1 ω.1).2.2
    let ξ : _ → Fin 1 → ℝ := fun ω i ↦ ω.2 i.castSucc
    let ξ_query : _ → ℝ := fun ω ↦ ω.2 (Fin.last 1)
    IsTfaLinearData P 1 0 X x β ξ ξ_query ∧
    tfaOptScalar 1 2 1 1 0 = (33 / 404 : ℝ) ∧
    tfaPaperScalar 1 2 1 1 0 = (33 / 406 : ℝ) ∧
    tfaOptScalar 1 2 1 1 0 ≠ tfaPaperScalar 1 2 1 1 0 ∧
    tfaScaledRisk P 1 X x β ξ ξ_query ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (931 / 202 : ℝ) ∧
    tfaScaledRisk P 1 X x β ξ ξ_query ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) <
      tfaScaledRisk P 1 X x β ξ ξ_query ((33 / 406 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro P X x β ξ ξ_query
  have h_tfa : IsTfaLinearData P 1 0 X x β ξ ξ_query := isTfaLinearData_canonical 1 2 1 0
  have hsc_val : tfaOptScalar 1 2 1 1 0 = (33 / 404 : ℝ) := by
    rw [tfaOptScalar_def, tfaOptNumer_def, tfaOptDenom_def, tfaDelta0_def, tfaDelta1_def,
      tfaDelta2_def, tfaDelta3_def, tfaDelta4True_def]
    norm_num
  have hp_val : tfaPaperScalar 1 2 1 1 0 = (33 / 406 : ℝ) := by
    rw [tfaPaperScalar_def, tfaOptNumer_def, tfaPaperDenom_def, tfaDelta0_def, tfaDelta1_def,
      tfaDelta2_def, tfaDelta3_def, tfaDelta4Paper_def]
    norm_num
  have hrk_val : tfaOptRisk 1 2 1 1 0 = (931 / 202 : ℝ) := by
    rw [tfaOptRisk_def, hsc_val, tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]
    norm_num
  have hthm := thm_feature_exact h_tfa 1
  have huniq := thm_feature_exact_unique (by decide : 0 < 1) one_ne_zero h_tfa
  have hW_true : tfaScaledRisk P 1 X x β ξ ξ_query
      ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (931 / 202 : ℝ) := by
    rw [← hsc_val, ← hrk_val]
    exact hthm.2.2.1
  have hlt : tfaScaledRisk P 1 X x β ξ ξ_query
      ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) <
      tfaScaledRisk P 1 X x β ξ ξ_query
        ((33 / 406 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hle : tfaScaledRisk P 1 X x β ξ ξ_query
        ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤
        tfaScaledRisk P 1 X x β ξ ξ_query
          ((33 / 406 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [← hsc_val]
      exact hthm.1 (Set.mem_univ _)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmin_p : IsMinOn (tfaScaledRisk P 1 X x β ξ ξ_query) Set.univ
        ((33 / 406 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun W hW ↦ by
      rw [← heq, ← hsc_val]
      exact hthm.1 hW
    have hmat : ((33 / 406 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        ((33 / 404 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [← hsc_val]
      exact huniq.1 _ hmin_p
    have h00 := congrFun (congrFun hmat 0) 0
    norm_num at h00
  exact ⟨h_tfa, hsc_val, hp_val, by rw [hsc_val, hp_val]; norm_num, hW_true, hlt⟩

end TfaExactTheorems

end Papers.arxiv_2407_10005

