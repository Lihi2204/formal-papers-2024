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

public import Papers.arxiv_2407_10005.RagRisk

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Predictors and Risk Bounds for the RAG Linear Model

Derives the complete-the-square identity, strong convexity (`0 < n`, `γ ≠ 0`), exact optimal
predictor and risk (**Theorem 4**, `\eqref{formula rag app 1}`),
non-asymptotic approximation bounds and asymptotic limits (**Theorem 2**,
`\eqref{formula rag}`, `\eqref{formula rag app 2}`), and a non-degenerate `d = 2, n = 2`
intended-domain witness (`rag_witness_dim2`) for `IsRagLinearData`.

## Main declarations

* `Papers.arxiv_2407_10005.ragOptDenom`, `Papers.arxiv_2407_10005.ragOptScalar`,
  `Papers.arxiv_2407_10005.ragOptRisk`, `Papers.arxiv_2407_10005.ragApproxScalar`,
  `Papers.arxiv_2407_10005.ragApproxRisk`.
* `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_rag`,
  `Papers.arxiv_2407_10005.thm_rag_exact`,
  `Papers.arxiv_2407_10005.thm_rag_exact_unique`.
* `Papers.arxiv_2407_10005.rag_approx_nonasymptotic_bounds`,
  `Papers.arxiv_2407_10005.thm_rag_asymptotic`,
  `Papers.arxiv_2407_10005.ragOptRisk_one_zero`,
  `Papers.arxiv_2407_10005.thm_rag_alpha_one`,
  `Papers.arxiv_2407_10005.thm_rag_asymptotic_proportional`,
  `Papers.arxiv_2407_10005.rag_witness_dim2`.

## Source correspondence

* `sec/main.tex`: lines 56–68 (`\label{thm:rag}`,
  `\eqref{formula rag}`, `α = 1` specialization).
* `app/proof_rag.tex`: lines 12–31 (`\label{thm:rag exact}`,
  `\eqref{formula rag app 1}`, `\eqref{formula rag app 2}`), lines 106–150.

## Formalization Notes

None (strong convexity and uniqueness additionally require `γ ≠ 0` since skew-symmetric
deviations lie in the kernel of `traceN1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2407_10005

/-! ### 1. Exact and approximate RAG optimal parameters and trace identities -/

section RagDefinitionsAndTraces

/-- Denominator appearing in the exact optimal retrieval-augmented PGD weight scalar `c`. -/
def ragOptDenom (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  α ^ 4 * n * (d + 2 : ℝ) * (d + 4 : ℝ) +
    α ^ 2 * γ ^ 2 * (d + 2 : ℝ) * (d + 2 * n + 3 : ℝ) +
    γ ^ 4 * (d + n + 1 : ℝ) +
    σ ^ 2 * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2)

theorem ragOptDenom_def (n d : ℕ) (α γ σ : ℝ) :
    ragOptDenom n d α γ σ =
      α ^ 4 * n * (d + 2 : ℝ) * (d + 4 : ℝ) +
        α ^ 2 * γ ^ 2 * (d + 2 : ℝ) * (d + 2 * n + 3 : ℝ) +
        γ ^ 4 * (d + n + 1 : ℝ) +
        σ ^ 2 * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) := rfl

/-- Exact optimal isotropic weight scalar `c` for retrieval-augmented PGD. -/
def ragOptScalar (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) / ragOptDenom n d α γ σ

theorem ragOptScalar_def (n d : ℕ) (α γ σ : ℝ) :
    ragOptScalar n d α γ σ =
      (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) / ragOptDenom n d α γ σ := rfl

/-- Exact minimum population risk `L_*` for retrieval-augmented PGD. -/
def ragOptRisk (n d : ℕ) (α γ σ : ℝ) : ℝ :=
  (d : ℝ) + σ ^ 2 - ragOptScalar n d α γ σ * n * d * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2)

theorem ragOptRisk_def (n d : ℕ) (α γ σ : ℝ) :
    ragOptRisk n d α γ σ =
      (d : ℝ) + σ ^ 2 -
        ragOptScalar n d α γ σ * n * d * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) := rfl

/-- High-dimensional approximate weight scalar `1 / (κ n + d + σ²)` with `κ = α² d + 1`. -/
def ragApproxScalar (n d : ℕ) (α σ : ℝ) : ℝ :=
  1 / ((α ^ 2 * d + 1) * n + d + σ ^ 2)

theorem ragApproxScalar_def (n d : ℕ) (α σ : ℝ) :
    ragApproxScalar n d α σ = 1 / ((α ^ 2 * d + 1) * n + d + σ ^ 2) := rfl

/-- High-dimensional approximate risk `d + σ² - κ n d / (κ n + d + σ²)` with `κ = α² d + 1`. -/
def ragApproxRisk (n d : ℕ) (α σ : ℝ) : ℝ :=
  (d : ℝ) + σ ^ 2 - (α ^ 2 * d + 1) * n * d / ((α ^ 2 * d + 1) * n + d + σ ^ 2)

theorem ragApproxRisk_def (n d : ℕ) (α σ : ℝ) :
    ragApproxRisk n d α σ =
      (d : ℝ) + σ ^ 2 - (α ^ 2 * d + 1) * n * d / ((α ^ 2 * d + 1) * n + d + σ ^ 2) := rfl

private lemma trace_mul_transpose_eq_sum_sq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (B * Bᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_transpose_nonneg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (B * Bᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma traceN2_eq_norm_sq {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN2 W = ‖W‖ ^ 2 := by
  rw [traceN2_def, Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖W i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num [trace_mul_transpose_eq_sum_sq]

private lemma traceN1_eq_sym_part {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN1 W = W.trace ^ 2 + (1 / 2 : ℝ) * ((W + Wᵀ) * (W + Wᵀ)ᵀ).trace := by
  have htr : ((W + Wᵀ) * (W + Wᵀ)ᵀ).trace = 2 * (W * Wᵀ).trace + 2 * (W * W).trace := by
    rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have h1 : (Wᵀ * W).trace = (W * Wᵀ).trace := Matrix.trace_mul_comm Wᵀ W
    have h2 : (Wᵀ * Wᵀ).trace = (W * W).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    linarith
  rw [traceN1_def, htr]
  ring

private lemma traceN1_nonneg {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ traceN1 W := by
  rw [traceN1_eq_sym_part]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (trace_mul_transpose_nonneg (W + Wᵀ)))

private lemma traceN1_smul_one_add {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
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

private lemma traceN2_smul_one_add {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    traceN2 (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) =
      c ^ 2 * d + 2 * c * traceN3 Δ + traceN2 Δ := by
  rw [traceN2_def, traceN2_def, traceN3_def]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose]
  ring

private lemma traceN3_smul_one_add {d : ℕ} (c : ℝ) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    traceN3 (c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ) = c * d + traceN3 Δ := by
  rw [traceN3_def, traceN3_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]

private lemma ragOptDenom_pos {n d : ℕ} (hn : 0 < n) {α γ : ℝ} (hαγ : α ≠ 0 ∨ γ ≠ 0) (σ : ℝ) :
    0 < ragOptDenom n d α γ σ := by
  rw [ragOptDenom_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_nn1 : 0 ≤ α ^ 4 * n * (d + 2 : ℝ) * (d + 4 : ℝ) := by positivity
  have h_nn2 : 0 ≤ α ^ 2 * γ ^ 2 * (d + 2 : ℝ) * (d + 2 * n + 3 : ℝ) := by positivity
  have h_nn3 : 0 ≤ γ ^ 4 * (d + n + 1 : ℝ) := by positivity
  have h_nn4 : 0 ≤ σ ^ 2 * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) := by positivity
  rcases hαγ with hα | hγ
  · have hpos : 0 < α ^ 4 * n * (d + 2 : ℝ) * (d + 4 : ℝ) := by positivity
    linarith
  · have hpos : 0 < γ ^ 4 * (d + n + 1 : ℝ) := by positivity
    linarith

private lemma rag_coeffs_relation {n d : ℕ} (hn : 0 < n) {α γ : ℝ} (hαγ : α ≠ 0 ∨ γ ≠ 0)
    (σ : ℝ) :
    ((d + 2 : ℝ) * (ragA1 n d α γ + n * σ ^ 2 * α ^ 2) +
        (ragA2 n d α γ + n * σ ^ 2 * γ ^ 2)) * ragOptScalar n d α γ σ =
      ragA3 n d α γ := by
  have hden : ragOptDenom n d α γ σ ≠ 0 := (ragOptDenom_pos hn hαγ σ).ne'
  have hid : (d + 2 : ℝ) * (ragA1 n d α γ + n * σ ^ 2 * α ^ 2) +
      (ragA2 n d α γ + n * σ ^ 2 * γ ^ 2) = n * ragOptDenom n d α γ σ := by
    rw [ragA1_def, ragA2_def, ragOptDenom_def]; ring
  rw [hid, ragOptScalar_def, ragA3_def]
  field_simp [hden]

private lemma pgdRisk_rag_complete_square {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    let c := ragOptScalar n d α γ σ
    let K₁ := ragA1 n d α γ + (n : ℝ) * σ ^ 2 * α ^ 2
    let K₂ := ragA2 n d α γ + (n : ℝ) * σ ^ 2 * γ ^ 2
    pgdRisk P X x β ξ ξ_query W =
      ragOptRisk n d α γ σ + K₁ * traceN1 (W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        K₂ * traceN2 (W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  dsimp only
  let c := ragOptScalar n d α γ σ
  let K₁ := ragA1 n d α γ + (n : ℝ) * σ ^ 2 * α ^ 2
  let K₂ := ragA2 n d α γ + (n : ℝ) * σ ^ 2 * γ ^ 2
  let K₃ := ragA3 n d α γ
  let Δ := W - c • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hW : W = c • (1 : Matrix (Fin d) (Fin d) ℝ) + Δ := by simp [Δ]
  have hΔ : W - c • (1 : Matrix (Fin d) (Fin d) ℝ) = Δ := rfl
  by_cases hcase : n = 0 ∨ (α = 0 ∧ γ = 0)
  · rcases hcase with rfl | ⟨rfl, rfl⟩
    · simp only [ragA1_def, ragA2_def, ragOptRisk_def, Nat.cast_zero, mul_zero, zero_mul,
        add_zero, sub_zero]
      rw [pgdRisk_rag_eq h_rag W]
      simp [ragA1_def, ragA2_def, ragA3_def]
    · simp only [ragA1_def, ragA2_def, ragOptRisk_def]
      rw [pgdRisk_rag_eq h_rag W]
      simp [ragA1_def, ragA2_def, ragA3_def]
  · push Not at hcase
    have hn : 0 < n := Nat.pos_of_ne_zero hcase.1
    have hαγ : α ≠ 0 ∨ γ ≠ 0 := by tauto
    have hrel : ((d + 2 : ℝ) * K₁ + K₂) * c = K₃ := rag_coeffs_relation hn hαγ σ
    have hrisk : pgdRisk P X x β ξ ξ_query W =
        K₁ * traceN1 W + K₂ * traceN2 W - 2 * K₃ * traceN3 W + (d : ℝ) + σ ^ 2 := by
      rw [pgdRisk_rag_eq h_rag W]; dsimp [K₁, K₂, K₃]; ring
    rw [hrisk, hΔ, hW, traceN1_smul_one_add, traceN2_smul_one_add, traceN3_smul_one_add,
      ragOptRisk_def]
    have hK₃ : K₃ = n * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) := by
      dsimp [K₃]; rw [ragA3_def]; ring
    change _ = (d : ℝ) + σ ^ 2 - c * n * d * (α ^ 2 * (d + 2 : ℝ) + γ ^ 2) +
      K₁ * traceN1 Δ + K₂ * traceN2 Δ
    linear_combination (c * d + 2 * traceN3 Δ) * hrel - c * d * hK₃

end RagDefinitionsAndTraces

/-! ### 2. Strong convexity, Theorem 4, and Theorem 2
-/

section RagTheorems

private lemma optRisk_equivalence_of_isRagLinearData {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {α γ σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query := by
  have heqv := optRisk_equivalence (hasZeroOddDataMoments_of_isRagLinearData h_rag)
    (hasIndependentZeroOddNoise_of_isRagLinearData h_rag)
  have hs := heqv.2.2 (hasExchangeableDemos_of_isRagLinearData h_rag)
  exact ⟨heqv.1, heqv.2.1, hs.1, hs.2⟩

/-- Strong convexity of `pgdRisk` under `IsRagLinearData` whenever `0 < n` and `γ ≠ 0`
(with modulus `2 * (ragA2 n d α γ + n * σ² * γ²) > 0`). -/
theorem pgdRisk_strongConvexOn_rag {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α γ σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n) (hγ : γ ≠ 0)
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    let m := 2 * (ragA2 n d α γ + (n : ℝ) * σ ^ 2 * γ ^ 2)
    0 < m ∧ StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  dsimp only
  let K₁ := ragA1 n d α γ + (n : ℝ) * σ ^ 2 * α ^ 2
  let K₂ := ragA2 n d α γ + (n : ℝ) * σ ^ 2 * γ ^ 2
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; rw [ragA1_def]; positivity
  have hK₂_pos : 0 < K₂ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 0 < γ ^ 4 * n * (d + n + 1 : ℝ) := by positivity
    dsimp [K₂]; rw [ragA2_def]
    have h2 : 0 ≤ α ^ 2 * γ ^ 2 * n * (d + 2 : ℝ) := by positivity
    have h3 : 0 ≤ (n : ℝ) * σ ^ 2 * γ ^ 2 := by positivity
    linarith
  have hm_pos : 0 < 2 * K₂ := by linarith
  have hdata := hasZeroOddDataMoments_of_isRagLinearData h_rag
  have hnoise := hasIndependentZeroOddNoise_of_isRagLinearData h_rag
  refine ⟨hm_pos, (pgdRisk_strongConvexOn_iff hdata.1 hnoise (2 * K₂)).mpr
    ((strongConvexOn_pgdQuadObj_iff hdata.1 hnoise (2 * K₂)).mpr fun W ↦ ?_)⟩
  rw [pgdQuadObj_rag_eq h_rag W]
  have hq : K₁ * traceN1 W + K₂ * traceN2 W =
      ragA1 n d α γ * traceN1 W + ragA2 n d α γ * traceN2 W +
        (n : ℝ) * σ ^ 2 * (α ^ 2 * traceN1 W + γ ^ 2 * traceN2 W) := by
    dsimp [K₁, K₂]; ring
  rw [← hq, traceN2_eq_norm_sq]
  have h1 : 0 ≤ K₁ * traceN1 W := mul_nonneg hK₁_nn (traceN1_nonneg W)
  linarith

/-- Under `IsRagLinearData`, `W_opt = ragOptScalar n d α γ σ • 1` is a global minimizer of
`pgdRisk`, attaining `optPgdRisk = optAttRisk = optSsmRisk = ragOptRisk n d α γ σ`. -/
theorem thm_rag_exact {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    let W_opt := ragOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    pgdRisk P X x β ξ ξ_query W_opt = ragOptRisk n d α γ σ ∧
    optPgdRisk P X x β ξ ξ_query = ragOptRisk n d α γ σ ∧
    optAttRisk P X x β ξ ξ_query = ragOptRisk n d α γ σ ∧
    optSsmRisk P X x β ξ ξ_query = ragOptRisk n d α γ σ := by
  dsimp only
  let c := ragOptScalar n d α γ σ
  let W_opt := c • (1 : Matrix (Fin d) (Fin d) ℝ)
  let K₁ := ragA1 n d α γ + (n : ℝ) * σ ^ 2 * α ^ 2
  let K₂ := ragA2 n d α γ + (n : ℝ) * σ ^ 2 * γ ^ 2
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; rw [ragA1_def]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; rw [ragA2_def]; positivity
  have hval : pgdRisk P X x β ξ ξ_query W_opt = ragOptRisk n d α γ σ := by
    rw [pgdRisk_rag_complete_square h_rag W_opt, sub_self]
    simp [traceN1_def, traceN2_def]
  have hmin : IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt := fun W _ ↦ by
    change pgdRisk P X x β ξ ξ_query W_opt ≤ pgdRisk P X x β ξ ξ_query W
    rw [hval, pgdRisk_rag_complete_square h_rag W]
    have h1 : 0 ≤ K₁ * traceN1 (W - W_opt) := mul_nonneg hK₁_nn (traceN1_nonneg _)
    have h2 : 0 ≤ K₂ * traceN2 (W - W_opt) := by
      rw [traceN2_eq_norm_sq]; exact mul_nonneg hK₂_nn (sq_nonneg _)
    linarith
  have hopt_pgd : optPgdRisk P X x β ξ ξ_query = ragOptRisk n d α γ σ := by
    rw [← hval]
    refine le_antisymm (optPgdRisk_le ..) ?_
    rw [optPgdRisk_def]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ hW ▸ hmin (Set.mem_univ W)
  have heqv := optRisk_equivalence_of_isRagLinearData h_rag
  exact ⟨hmin, hval, hopt_pgd, heqv.1.symm.trans hopt_pgd, heqv.2.2.1.symm.trans hopt_pgd⟩

/-- When `0 < n` and `γ ≠ 0`, `ragOptScalar n d α γ σ • 1` is the unique global minimizer of
`pgdRisk` under `IsRagLinearData`, canonical linear attention and all-ones H3 SSM achieve the
optimal risk, and every optimal linear-attention predictor agrees `P`-a.e. with `pgdPred W_opt`. -/
theorem thm_rag_exact_unique {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n) (hγ : γ ≠ 0)
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    let W_opt := ragOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
      (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = optAttRisk P X x β ξ ξ_query ∧
    (∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
      attRisk P X x β ξ ξ_query Wk Wq Wv v = optAttRisk P X x β ξ ξ_query →
      attEffectiveWeight Wk Wq Wv v = W_opt ∧
      (fun ω ↦ attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
        (fun ω ↦ pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω))) ∧
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W_opt) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      optSsmRisk P X x β ξ ξ_query := by
  dsimp only
  let W_opt := ragOptScalar n d α γ σ • (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨hm_pos, hsc⟩ := pgdRisk_strongConvexOn_rag hn hγ h_rag
  have hthm := thm_rag_exact h_rag
  have hdata := hasZeroOddDataMoments_of_isRagLinearData h_rag
  have hnoise := hasIndependentZeroOddNoise_of_isRagLinearData h_rag
  obtain ⟨W₀, _, hW₀_uniq⟩ :=
    existsUnique_isMinOn_pgdRisk_of_strongConvexOn hdata.1 hnoise hm_pos hsc
  have huniq : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt := fun W hW ↦
    (hW₀_uniq W hW).trans (hW₀_uniq W_opt hthm.1).symm
  obtain ⟨W₁, hW₁, _⟩ := optAttPred_ae_eq_optPgdPred hdata hnoise hm_pos hsc
  have hW₁_eq : W₁ = W_opt := huniq W₁ fun W _ ↦ by
    rw [hW₁.1]; exact optPgdRisk_le P X x β ξ ξ_query W
  subst hW₁_eq
  have heqv := optRisk_equivalence_of_isRagLinearData h_rag
  exact ⟨huniq, hW₁.2.1, hW₁.2.2, heqv.2.2.2 W_opt (hthm.2.1.trans hthm.2.2.1.symm)⟩

private lemma ragOptDenom_eq_expanded {n d : ℕ} {α γ : ℝ} (hγ : γ ^ 2 = 1 - α ^ 2)
    (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    ragOptDenom n d α γ σ =
      (n : ℝ) * (κ + α ^ 2) ^ 2 + 2 * α ^ 4 * n * (d + 2 : ℝ) +
        α ^ 2 * (1 - α ^ 2) * (d + 2 : ℝ) * (d + 3 : ℝ) +
        (1 - α ^ 2) ^ 2 * (d + 1 : ℝ) +
        σ ^ 2 * (κ + α ^ 2) := by
  rw [ragOptDenom_def]
  have hγ4 : γ ^ 4 = (1 - α ^ 2) ^ 2 := by linear_combination (γ ^ 2 + (1 - α ^ 2)) * hγ
  rw [hγ4, hγ]; ring

private lemma ragOptDenom_lower_bounds {n d : ℕ} (hd : 1 ≤ d) {α γ : ℝ}
    (hγ : γ ^ 2 = 1 - α ^ 2) (hα2 : α ^ 2 ≤ 1) (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    let D0 := κ * (κ * n + d + σ ^ 2)
    (n : ℝ) * κ ^ 2 + σ ^ 2 * κ ≤ ragOptDenom n d α γ σ ∧
    (α ^ 2 ≤ 1 / 2 → (1 / 4 : ℝ) * D0 ≤ ragOptDenom n d α γ σ) := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  let D0 := κ * (κ * n + d + σ ^ 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha_nn : 0 ≤ α ^ 2 := sq_nonneg α
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith [mul_nonneg ha_nn hd_pos.le]
  have h1a : 0 ≤ 1 - α ^ 2 := sub_nonneg.mpr hα2
  have hden := ragOptDenom_eq_expanded (n := n) (d := d) hγ σ
  have hp1 : (n : ℝ) * (α ^ 2 * d + 1) ^ 2 ≤ (n : ℝ) * (α ^ 2 * d + 1 + α ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  have hp2 : 0 ≤ 2 * α ^ 4 * n * (d + 2 : ℝ) := by positivity
  have hp3 : 0 ≤ α ^ 2 * (1 - α ^ 2) * (d + 2 : ℝ) * (d + 3 : ℝ) := by positivity
  have hp4 : 0 ≤ (1 - α ^ 2) ^ 2 * (d + 1 : ℝ) := by positivity
  have hp5 : σ ^ 2 * (α ^ 2 * d + 1) ≤ σ ^ 2 * (α ^ 2 * d + 1 + α ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg σ)
  refine ⟨by rw [hden]; linarith, fun hhalf ↦ ?_⟩
  have hD0 : D0 = (n : ℝ) * κ ^ 2 + κ * d + σ ^ 2 * κ := by dsimp [D0]; ring
  have hsub : 1 / 2 ≤ 1 - α ^ 2 := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - α ^ 2) ^ 2 := by nlinarith
  have h1 : (1 / 4 : ℝ) * (α ^ 2 * d * d) ≤
      α ^ 2 * (1 - α ^ 2) * (d + 2 : ℝ) * (d + 3 : ℝ) := by
    calc (1 / 4 : ℝ) * (α ^ 2 * d * d) ≤ (1 / 2 : ℝ) * (α ^ 2 * d * d) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = α ^ 2 * (1 / 2 : ℝ) * d * d := by ring
      _ ≤ α ^ 2 * (1 - α ^ 2) * (d + 2 : ℝ) * (d + 3 : ℝ) := by gcongr <;> linarith
  have h2 : (1 / 4 : ℝ) * d ≤ (1 - α ^ 2) ^ 2 * (d + 1 : ℝ) := by
    calc (1 / 4 : ℝ) * d ≤ (1 - α ^ 2) ^ 2 * d := by gcongr
      _ ≤ (1 - α ^ 2) ^ 2 * (d + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hd_part : (1 / 4 : ℝ) * (κ * d) ≤
      α ^ 2 * (1 - α ^ 2) * (d + 2 : ℝ) * (d + 3 : ℝ) + (1 - α ^ 2) ^ 2 * (d + 1 : ℝ) := by
    rw [show (1 / 4 : ℝ) * (κ * d) = (1 / 4 : ℝ) * (α ^ 2 * d * d) + (1 / 4 : ℝ) * d by
      dsimp [κ]; ring]
    exact add_le_add h1 h2
  have hD0_le : (1 / 4 : ℝ) * D0 ≤ (n : ℝ) * κ ^ 2 + (1 / 4 : ℝ) * (κ * d) + σ ^ 2 * κ := by
    rw [hD0]
    have : 0 ≤ (n : ℝ) * κ ^ 2 := by positivity
    have : 0 ≤ σ ^ 2 * κ := by positivity
    linarith
  rw [hden]
  dsimp only [κ] at hD0_le hd_part
  linarith

private lemma ragOptDenom_sub_approx_le {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α γ : ℝ} (hγ : γ ^ 2 = 1 - α ^ 2) (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    let D0 := κ * (κ * n + d + σ ^ 2)
    |ragOptDenom n d α γ σ - D0| ≤ ((11 * κ + 9) / d) * D0 := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  let D0 := κ * (κ * n + d + σ ^ 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith [mul_nonneg (sq_nonneg α) hd_pos.le]
  have herr_id : ragOptDenom n d α γ σ - D0 =
      (α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n) +
        (α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1) +
        α ^ 2 * σ ^ 2 := by
    rw [ragOptDenom_eq_expanded hγ σ]; dsimp [D0, κ]; ring
  rw [herr_id]
  have hκ_sq_id : κ ^ 2 = α ^ 4 * (d : ℝ) ^ 2 + 2 * α ^ 2 * (d : ℝ) + 1 := by
    dsimp [κ]; ring
  have ha_d_le : α ^ 2 * (d : ℝ) ≤ κ := by dsimp [κ]; linarith
  have ha_d_sq_le : α ^ 4 * (d : ℝ) ^ 2 ≤ κ ^ 2 := by
    calc α ^ 4 * (d : ℝ) ^ 2 = (α ^ 2 * (d : ℝ)) ^ 2 := by ring
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) ha_d_le 2
  have hκ_le_sq : κ ≤ κ ^ 2 := by
    calc κ = κ * 1 := (mul_one κ).symm
      _ ≤ κ * κ := mul_le_mul_of_nonneg_left hκ_ge1 (by positivity)
      _ = κ ^ 2 := (sq κ).symm
  have t1 : |α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n| ≤ (9 / d) * (κ ^ 2 * n) := by
    rw [abs_of_nonneg (by positivity)]
    have h45 : (4 * d + 5 : ℝ) ≤ 9 * d := by linarith
    have h1 : α ^ 4 * (4 * d + 5 : ℝ) * d ≤ 9 * (α ^ 4 * (d : ℝ) ^ 2) := by
      calc α ^ 4 * (4 * d + 5 : ℝ) * d = α ^ 4 * (d : ℝ) * (4 * d + 5 : ℝ) := by ring
        _ ≤ α ^ 4 * (d : ℝ) * (9 * d) := by gcongr
        _ = 9 * (α ^ 4 * (d : ℝ) ^ 2) := by ring
    have h2 : 2 * α ^ 2 * (d : ℝ) ≤ 9 * (2 * α ^ 2 * (d : ℝ)) := by
      linarith [show 0 ≤ α ^ 2 * (d : ℝ) by positivity]
    have hmul : (α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n) * d ≤ 9 * (κ ^ 2 * n) := by
      calc (α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n) * d
          = (α ^ 4 * (4 * d + 5 : ℝ) * d + 2 * α ^ 2 * d) * n := by ring
        _ ≤ (9 * (α ^ 4 * (d : ℝ) ^ 2) + 9 * (2 * α ^ 2 * (d : ℝ)) + 9) * n :=
            mul_le_mul_of_nonneg_right (by linarith [h1, h2]) hn_pos.le
        _ = 9 * (κ ^ 2 * n) := by rw [hκ_sq_id]; ring
    calc α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n
        = (α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n) * d / d := by field_simp [hd_pos.ne']
      _ ≤ (9 * (κ ^ 2 * n)) / d := by gcongr
      _ = (9 / d) * (κ ^ 2 * n) := by ring
  have t2 : |α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1| ≤
      (10 * κ / d) * (κ * d) := by
    have h34 : (3 * d + 4 : ℝ) ≤ 7 * d := by linarith
    have hle1 : α ^ 2 * (3 * d + 4 : ℝ) + 1 ≤ 10 * κ ^ 2 := by
      calc α ^ 2 * (3 * d + 4 : ℝ) + 1 ≤ α ^ 2 * (7 * d) + 1 := by gcongr
        _ = 7 * (α ^ 2 * (d : ℝ)) + 1 := by ring
        _ ≤ 7 * κ + κ := add_le_add (by gcongr) hκ_ge1
        _ = 8 * κ := by ring
        _ ≤ 10 * κ ^ 2 := by linarith
    have hd_sq : (d : ℝ) ^ 2 + 4 * d + 5 ≤ 10 * (d : ℝ) ^ 2 := by
      have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        calc (d : ℝ) = d * 1 := (mul_one _).symm
          _ ≤ d * d := by gcongr
          _ = (d : ℝ) ^ 2 := (sq _).symm
      have h1_le_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      linarith
    have hle2 : α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) ≤ 10 * κ ^ 2 := by
      calc α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) ≤ α ^ 4 * (10 * (d : ℝ) ^ 2) := by gcongr
        _ = 10 * (α ^ 4 * (d : ℝ) ^ 2) := by ring
        _ ≤ 10 * κ ^ 2 := by gcongr
    have hnn1 : 0 ≤ α ^ 2 * (3 * d + 4 : ℝ) + 1 := by positivity
    have hnn2 : 0 ≤ α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) := by positivity
    have habs : |α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1| ≤ 10 * κ ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1| ≤ 10 * κ ^ 2 := habs
      _ = (10 * κ / d) * (κ * d) := by field_simp [hd_pos.ne']
  have t3 : |α ^ 2 * σ ^ 2| ≤ (κ / d) * (κ * σ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    have h2 : α ^ 2 * (d : ℝ) ≤ κ ^ 2 := ha_d_le.trans hκ_le_sq
    calc α ^ 2 * σ ^ 2 = (α ^ 2 * d) * σ ^ 2 / d := by field_simp [hd_pos.ne']
      _ ≤ κ ^ 2 * σ ^ 2 / d := by gcongr
      _ = (κ / d) * (κ * σ ^ 2) := by ring
  have hD0_n : κ ^ 2 * n ≤ D0 := by
    rw [show D0 = κ ^ 2 * n + (κ * d + κ * σ ^ 2) by dsimp [D0]; ring]
    exact le_add_of_nonneg_right (by positivity)
  have hD0_d : κ * d ≤ D0 := by
    rw [show D0 = κ * d + (κ ^ 2 * n + κ * σ ^ 2) by dsimp [D0]; ring]
    exact le_add_of_nonneg_right (by positivity)
  have hD0_s : κ * σ ^ 2 ≤ D0 := by
    rw [show D0 = κ * σ ^ 2 + (κ ^ 2 * n + κ * d) by dsimp [D0]; ring]
    exact le_add_of_nonneg_right (by positivity)
  calc |α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n +
        (α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1) + α ^ 2 * σ ^ 2|
      ≤ |α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n +
          (α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1)| +
          |α ^ 2 * σ ^ 2| := abs_add_le _ _
    _ ≤ |α ^ 4 * n * (4 * d + 5 : ℝ) + 2 * α ^ 2 * n| +
        |α ^ 2 * (3 * d + 4 : ℝ) - α ^ 4 * (d ^ 2 + 4 * d + 5 : ℝ) + 1| + |α ^ 2 * σ ^ 2| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (9 / d) * D0 + (10 * κ / d) * D0 + (κ / d) * D0 :=
        add_le_add (add_le_add (t1.trans (mul_le_mul_of_nonneg_left hD0_n (by positivity)))
          (t2.trans (mul_le_mul_of_nonneg_left hD0_d (by positivity))))
          (t3.trans (mul_le_mul_of_nonneg_left hD0_s (by positivity)))
    _ = ((11 * κ + 9) / d) * D0 := by ring

/-- Non-asymptotic retrieval-augmented approximation bounds: when `1 ≤ d`, `1 ≤ n`,
`γ² = 1 - α²`, and `α² ≤ 1 / 2`, the exact scalar ratio `ragOptScalar / ragApproxScalar` differs
from `1` by `O(κ / d)` and the exact risk `ragOptRisk` differs from `ragApproxRisk` by at most
`44 κ + 39` (hence `(ragOptRisk - ragApproxRisk) / d = O(κ / d)`), where `κ = α² d + 1`. -/
theorem rag_approx_nonasymptotic_bounds {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α γ : ℝ} (hγ : γ ^ 2 = 1 - α ^ 2) (hα : α ^ 2 ≤ 1 / 2) (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    |ragOptScalar n d α γ σ / ragApproxScalar n d α σ - 1| ≤ (44 * κ + 40) / d ∧
    |ragOptRisk n d α γ σ - ragApproxRisk n d α σ| ≤ 44 * κ + 39 ∧
    |(ragOptRisk n d α γ σ - ragApproxRisk n d α σ) / d| ≤ (44 * κ + 39) / d := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  let D0 := κ * (κ * n + d + σ ^ 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ_ge1 : 1 ≤ κ := by
    dsimp [κ]; linarith [mul_nonneg (sq_nonneg α) hd_pos.le]
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
  have hα1 : α ^ 2 ≤ 1 := hα.trans (by norm_num)
  obtain ⟨hlb1, hlb2⟩ := ragOptDenom_lower_bounds (n := n) hd hγ hα1 σ
  have herr := ragOptDenom_sub_approx_le hd hn hγ σ
  have hD0_pos : 0 < D0 := by dsimp [D0]; positivity
  have hden_pos : 0 < ragOptDenom n d α γ σ := lt_of_lt_of_le (by positivity) (hlb2 hα)
  have hden_qtr : (1 / 4 : ℝ) * D0 ≤ ragOptDenom n d α γ σ := hlb2 hα
  have hA_pos : 0 < (κ * n + d + σ ^ 2) := by positivity
  have h_num : α ^ 2 * (d + 2 : ℝ) + γ ^ 2 = κ + α ^ 2 := by rw [hγ]; dsimp [κ]; ring
  have h_sc : ragOptScalar n d α γ σ / ragApproxScalar n d α σ - 1 =
      ((α ^ 2 * D0) - κ * (ragOptDenom n d α γ σ - D0)) / (κ * ragOptDenom n d α γ σ) := by
    rw [ragOptScalar_def, ragApproxScalar_def, h_num]
    dsimp [D0]
    field_simp [hden_pos.ne', hA_pos.ne', hκ_pos.ne']
    ring
  have h_sc_bd : |ragOptScalar n d α γ σ / ragApproxScalar n d α σ - 1| ≤ (44 * κ + 40) / d := by
    rw [h_sc, abs_div, abs_of_pos (mul_pos hκ_pos hden_pos)]
    have hnum_le : |α ^ 2 * D0 - κ * (ragOptDenom n d α γ σ - D0)| ≤
        ((11 * κ + 10) / d) * (κ * D0) := by
      have ha_le : α ^ 2 ≤ κ / d := by
        rw [le_div_iff₀ hd_pos]; dsimp [κ]; linarith
      calc |α ^ 2 * D0 - κ * (ragOptDenom n d α γ σ - D0)|
          ≤ |α ^ 2 * D0| + |κ * (ragOptDenom n d α γ σ - D0)| := abs_sub _ _
        _ = α ^ 2 * D0 + κ * |ragOptDenom n d α γ σ - D0| := by
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg α) hD0_pos.le),
              abs_mul, abs_of_pos hκ_pos]
        _ ≤ (κ / d) * D0 + κ * (((11 * κ + 9) / d) * D0) := by gcongr
        _ = ((11 * κ + 10) / d) * (κ * D0) := by ring
    refine div_le_div_of_nonneg_right hnum_le (mul_pos hκ_pos hden_pos).le |>.trans ?_
    have hden_lower : (1 / 4 : ℝ) * (κ * D0) ≤ κ * ragOptDenom n d α γ σ := by
      calc (1 / 4 : ℝ) * (κ * D0) = κ * ((1 / 4 : ℝ) * D0) := by ring
        _ ≤ κ * ragOptDenom n d α γ σ := by gcongr
    calc (((11 * κ + 10) / d) * (κ * D0)) / (κ * ragOptDenom n d α γ σ)
        ≤ (((11 * κ + 10) / d) * (κ * D0)) / ((1 / 4 : ℝ) * (κ * D0)) := by gcongr
      _ = (44 * κ + 40) / d := by
          have hkD : κ * D0 ≠ 0 := by positivity
          field_simp [hkD]
          ring
  have h_rk : ragOptRisk n d α γ σ - ragApproxRisk n d α σ =
      ((d : ℝ) * n * (κ ^ 2 * (ragOptDenom n d α γ σ - D0) -
        (2 * κ + α ^ 2) * α ^ 2 * D0)) / (D0 * ragOptDenom n d α γ σ) := by
    rw [ragOptRisk_def, ragApproxRisk_def, ragOptScalar_def, h_num]
    dsimp [D0, κ]
    field_simp [hden_pos.ne', hA_pos.ne', hκ_pos.ne']
    ring
  have h_rk_bd : |ragOptRisk n d α γ σ - ragApproxRisk n d α σ| ≤ 44 * κ + 39 := by
    rw [h_rk, abs_div, abs_of_pos (mul_pos hD0_pos hden_pos)]
    have h1 : |(d : ℝ) * n * κ ^ 2 * (ragOptDenom n d α γ σ - D0)| /
        (D0 * ragOptDenom n d α γ σ) ≤ 44 * κ + 36 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (d : ℝ) * n * κ ^ 2 * |ragOptDenom n d α γ σ - D0| /
            (D0 * ragOptDenom n d α γ σ)
          ≤ (d : ℝ) * n * κ ^ 2 * (((11 * κ + 9) / d) * D0) /
              (D0 * ((1 / 4 : ℝ) * D0)) := by gcongr
        _ = 4 * (11 * κ + 9) * (κ ^ 2 * n / D0) := by
            field_simp [hd_pos.ne', hD0_pos.ne']
        _ ≤ 4 * (11 * κ + 9) * 1 := by
            gcongr
            rw [div_le_one hD0_pos, show D0 = κ ^ 2 * n + (κ * d + κ * σ ^ 2) by
              dsimp [D0]; ring]
            exact le_add_of_nonneg_right (by positivity)
        _ = 44 * κ + 36 := by ring
    have h2 : |(d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0)| /
        (D0 * ragOptDenom n d α γ σ) ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have hden_n : (n : ℝ) * κ ^ 2 ≤ ragOptDenom n d α γ σ :=
        le_trans (le_add_of_nonneg_right (by positivity)) hlb1
      have had : α ^ 2 * (d : ℝ) ≤ κ := by dsimp [κ]; linarith
      have h2k : 2 * κ + α ^ 2 ≤ 3 * κ := by linarith
      calc (d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0) / (D0 * ragOptDenom n d α γ σ)
          ≤ (d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0) / (D0 * ((n : ℝ) * κ ^ 2)) := by
              gcongr
        _ = (2 * κ + α ^ 2) * (α ^ 2 * d) / κ ^ 2 := by
            field_simp [hn_pos.ne', hκ_pos.ne', hD0_pos.ne']
        _ ≤ (3 * κ) * κ / κ ^ 2 := by gcongr
        _ = 3 := by field_simp [hκ_pos.ne']
    have hsub : |(d : ℝ) * n * (κ ^ 2 * (ragOptDenom n d α γ σ - D0) -
          (2 * κ + α ^ 2) * α ^ 2 * D0)| ≤
        |(d : ℝ) * n * κ ^ 2 * (ragOptDenom n d α γ σ - D0)| +
          |(d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0)| := by
      rw [show (d : ℝ) * n * (κ ^ 2 * (ragOptDenom n d α γ σ - D0) -
            (2 * κ + α ^ 2) * α ^ 2 * D0) =
          (d : ℝ) * n * κ ^ 2 * (ragOptDenom n d α γ σ - D0) -
            (d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0) by ring]
      exact abs_sub _ _
    calc |(d : ℝ) * n * (κ ^ 2 * (ragOptDenom n d α γ σ - D0) -
            (2 * κ + α ^ 2) * α ^ 2 * D0)| / (D0 * ragOptDenom n d α γ σ)
        ≤ (|(d : ℝ) * n * κ ^ 2 * (ragOptDenom n d α γ σ - D0)| +
            |(d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0)|) /
          (D0 * ragOptDenom n d α γ σ) := by gcongr
      _ = |(d : ℝ) * n * κ ^ 2 * (ragOptDenom n d α γ σ - D0)| /
            (D0 * ragOptDenom n d α γ σ) +
          |(d : ℝ) * n * ((2 * κ + α ^ 2) * α ^ 2 * D0)| /
            (D0 * ragOptDenom n d α γ σ) := add_div _ _ _
      _ ≤ (44 * κ + 36) + 3 := add_le_add h1 h2
      _ = 44 * κ + 39 := by ring
  have h_rk_norm : |(ragOptRisk n d α γ σ - ragApproxRisk n d α σ) / d| ≤ (44 * κ + 39) / d := by
    rw [abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right h_rk_bd hd_pos.le
  exact ⟨h_sc_bd, h_rk_bd, h_rk_norm⟩

/-- In the large-dimension scaling regime `d k → ∞`, `n k ≥ 1`, `α = O(1 / √d)`, and
`γ k ^ 2 = 1 - α k ^ 2`, let `W_opt k = ragOptScalar ... • 1` and `W_approx k = ragApproxScalar
... • 1`. Eventually each `W_opt k` minimizes `pgdRisk` (`optPgdRisk = optAttRisk = optSsmRisk`),
the scalar ratio `ragOptScalar / ragApproxScalar` and matrix relative error
`‖W_opt - W_approx‖ / ‖W_approx‖` converge to `1` and `0`, the unnormalized risk gap stays
uniformly bounded (`O(1)`), and `(optPgdRisk - ragApproxRisk) / d → 0`. -/
theorem thm_rag_asymptotic {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {α γ : ℕ → ℝ} {σ : ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ}
    {x β : ∀ k, Ω k → Fin (d k) → ℝ}
    {ξ : ∀ k, Ω k → Fin (n k) → ℝ}
    {ξ_query : ∀ k, Ω k → ℝ}
    (hd_top : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop)
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (hα_bigO : Asymptotics.IsBigO atTop α (fun k ↦ 1 / Real.sqrt (d k : ℝ)))
    (hγ : ∀ᶠ k in atTop, (γ k) ^ 2 = 1 - (α k) ^ 2)
    (h_rag : ∀ k, IsRagLinearData (P k) (α k) (γ k) σ (X k) (x k) (β k) (ξ k) (ξ_query k)) :
    let W_opt (k : ℕ) :=
      ragOptScalar (n k) (d k) (α k) (γ k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
    let W_approx (k : ℕ) :=
      ragApproxScalar (n k) (d k) (α k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (∀ k, IsMinOn (pgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ (W_opt k) ∧
      optAttRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) ∧
    Tendsto (fun k ↦ ragOptScalar (n k) (d k) (α k) (γ k) σ /
        ragApproxScalar (n k) (d k) (α k) σ) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ ‖W_opt k - W_approx k‖ / ‖W_approx k‖) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ k in atTop,
      |optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
        ragApproxRisk (n k) (d k) (α k) σ| ≤ C) ∧
    Tendsto (fun k ↦ (optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
        ragApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)) atTop (𝓝 0) := by
  dsimp only
  let W_opt (k : ℕ) :=
    ragOptScalar (n k) (d k) (α k) (γ k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
  let W_approx (k : ℕ) :=
    ragApproxScalar (n k) (d k) (α k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
  obtain ⟨c_bound, hc_ev⟩ := Asymptotics.isBigO_iff.mp hα_bigO
  let M_α : ℝ := max c_bound 0
  have hM_nn : 0 ≤ M_α := le_max_right _ _
  have hα_sq_d_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) ≤ M_α ^ 2 := by
    filter_upwards [hc_ev, hd_top.eventually_gt_atTop 0] with k hk hdk
    have hk_abs : |α k| ≤ M_α / Real.sqrt (d k : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d k : ℝ) := Real.sqrt_pos.mpr hdk
      have hnorm : |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_pos hsq_pos] using hk
      calc |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := hnorm
        _ ≤ M_α * (1 / Real.sqrt (d k : ℝ)) := by gcongr; exact le_max_left _ _
        _ = M_α / Real.sqrt (d k : ℝ) := by ring
    have hsq : (α k) ^ 2 ≤ M_α ^ 2 / (d k : ℝ) := by
      calc (α k) ^ 2 = |α k| ^ 2 := (sq_abs _).symm
        _ ≤ (M_α / Real.sqrt (d k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        _ = M_α ^ 2 / (Real.sqrt (d k : ℝ)) ^ 2 := div_pow _ _ _
        _ = M_α ^ 2 / (d k : ℝ) := by rw [Real.sq_sqrt hdk.le]
    calc (α k) ^ 2 * (d k : ℝ) ≤ (M_α ^ 2 / (d k : ℝ)) * (d k : ℝ) := by gcongr
      _ = M_α ^ 2 := div_mul_cancel₀ _ hdk.ne'
  have hα_zero : Tendsto (fun k ↦ (α k) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ M_α ^ 2 / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hα_sq_d_bdd, hd_top.eventually_gt_atTop 0] with k hk hdk
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_div_iff₀ hdk).mpr hk
  let Kmax : ℝ := M_α ^ 2 + 1
  have hκ_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) + 1 ≤ Kmax := by
    filter_upwards [hα_sq_d_bdd] with k hk
    dsimp [Kmax]; linarith
  have hev_bds : ∀ᶠ k in atTop,
      |ragOptScalar (n k) (d k) (α k) (γ k) σ / ragApproxScalar (n k) (d k) (α k) σ - 1| ≤
        (44 * Kmax + 40) / (d k : ℝ) ∧
      |ragOptRisk (n k) (d k) (α k) (γ k) σ - ragApproxRisk (n k) (d k) (α k) σ| ≤
        44 * Kmax + 39 ∧
      |(ragOptRisk (n k) (d k) (α k) (γ k) σ - ragApproxRisk (n k) (d k) (α k) σ) /
        (d k : ℝ)| ≤ (44 * Kmax + 39) / (d k : ℝ) := by
    have hα_half : ∀ᶠ k in atTop, (α k) ^ 2 ≤ 1 / 2 :=
      ((tendsto_order.mp hα_zero).2 (1 / 2) (by norm_num)).mono fun _ hk ↦ hk.le
    have hd_ge1 : ∀ᶠ k in atTop, 1 ≤ d k := by
      filter_upwards [hd_top.eventually_ge_atTop 1] with k hk
      exact_mod_cast hk
    filter_upwards [hd_ge1, hn_pos, hγ, hα_half, hκ_bdd] with k hk_d hk_n hk_γ hk_α hk_κ
    have hd_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr hk_d
    obtain ⟨b1, b2, b3⟩ := rag_approx_nonasymptotic_bounds hk_d hk_n hk_γ hk_α σ
    refine ⟨b1.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le),
      b2.trans (by linarith),
      b3.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le)⟩
  have h_sc_tendsto : Tendsto (fun k ↦ ragOptScalar (n k) (d k) (α k) (γ k) σ /
      ragApproxScalar (n k) (d k) (α k) σ) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k ↦ (44 * Kmax + 40) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    have hsub : Tendsto (fun k ↦ ragOptScalar (n k) (d k) (α k) (γ k) σ /
        ragApproxScalar (n k) (d k) (α k) σ - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hev_bds] with k hk
      simpa [Real.norm_eq_abs] using hk.1
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h_mat_tendsto : Tendsto (fun k ↦ ‖W_opt k - W_approx k‖ / ‖W_approx k‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (44 * Kmax + 40) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hev_bds, hd_top.eventually_ge_atTop 1] with k hk hdk1
    have hd_pos : 0 < (d k : ℝ) := lt_of_lt_of_le zero_lt_one hdk1
    have happrox_pos : 0 < ragApproxScalar (n k) (d k) (α k) σ := by
      rw [ragApproxScalar_def]
      have hκ : 0 < (α k) ^ 2 * (d k : ℝ) + 1 := by positivity
      positivity
    have h1_pos : (0 : ℝ) < ‖(1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)‖ := by
      have hk_d : 1 ≤ d k := by exact_mod_cast hdk1
      have hne : (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≠ 0 := by
        intro hzero
        have h00 := congrArg (fun M : Matrix (Fin (d k)) (Fin (d k)) ℝ ↦ M ⟨0, hk_d⟩ ⟨0, hk_d⟩)
          hzero
        simp at h00
      exact norm_pos_iff.mpr hne
    have hdiff : W_opt k - W_approx k =
        (ragOptScalar (n k) (d k) (α k) (γ k) σ - ragApproxScalar (n k) (d k) (α k) σ) •
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := by
      dsimp [W_opt, W_approx]; rw [sub_smul]
    have hnorm_eq : ‖W_opt k - W_approx k‖ / ‖W_approx k‖ =
        |ragOptScalar (n k) (d k) (α k) (γ k) σ / ragApproxScalar (n k) (d k) (α k) σ - 1| := by
      rw [hdiff, norm_smul, show ‖W_approx k‖ =
            ‖ragApproxScalar (n k) (d k) (α k) σ‖ * ‖(1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)‖
          from norm_smul _ _,
        mul_div_mul_right _ _ h1_pos.ne', Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div,
        sub_div, div_self happrox_pos.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hnorm_eq]
    exact hk.1
  have hopt_all (k : ℕ) :
      IsMinOn (pgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ (W_opt k) ∧
      optAttRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) := by
    have hex := thm_rag_exact (h_rag k)
    exact ⟨hex.1, hex.2.2.2.1.trans hex.2.2.1.symm, hex.2.2.2.2.trans hex.2.2.1.symm⟩
  have hopt_eq (k : ℕ) : optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
      ragOptRisk (n k) (d k) (α k) (γ k) σ := (thm_rag_exact (h_rag k)).2.2.1
  have h_rk_bdd : ∃ C : ℝ, ∀ᶠ k in atTop,
      |optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
        ragApproxRisk (n k) (d k) (α k) σ| ≤ C := by
    refine ⟨44 * Kmax + 39, ?_⟩
    filter_upwards [hev_bds] with k hk
    simpa [hopt_eq k] using hk.2.1
  have h_rk_tendsto : Tendsto (fun k ↦ (optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
      ragApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (44 * Kmax + 39) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hev_bds, hd_top.eventually_gt_atTop 0] with k hk hdk
    simpa [Real.norm_eq_abs, hopt_eq k, abs_div, abs_of_pos hdk] using hk.2.2
  exact ⟨hopt_all, h_sc_tendsto, h_mat_tendsto, h_rk_bdd, h_rk_tendsto⟩

/-- Exact closed form for `ragOptRisk` at `α = 1`, `γ = 0`, and `1 ≤ n`:
$\mathcal{L}_\star = \frac{2 n + \sigma^2}{n(d + 4) + \sigma^2} d + \sigma^2$
(`sec/main.tex:68`). -/
theorem ragOptRisk_one_zero {n d : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    ragOptRisk n d 1 0 σ =
      ((2 * (n : ℝ) + σ ^ 2) / ((n : ℝ) * ((d : ℝ) + 4) + σ ^ 2)) * (d : ℝ) + σ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden1 : (1 : ℝ) ^ 4 * (n : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) +
      1 ^ 2 * (0 : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 2 * n + 3) +
      (0 : ℝ) ^ 4 * ((d : ℝ) + n + 1) +
      σ ^ 2 * (1 ^ 2 * ((d : ℝ) + 2) + (0 : ℝ) ^ 2) ≠ 0 := by positivity
  have hden2 : (n : ℝ) * ((d : ℝ) + 4) + σ ^ 2 ≠ 0 := by positivity
  rw [ragOptRisk_def, ragOptScalar_def, ragOptDenom_def]
  field_simp [hden1, hden2]
  ring

/-- The `α = 1`, `γ = 0` specialization discussed after Theorem 2 (`sec/main.tex:65,68`):
the exact minimum risk equals `((2 * n + σ^2) / (n * (d + 4) + σ^2)) * d + σ^2`, stays
eventually at most `2 + 2 * σ^2`, has normalized risk `optPgdRisk / d → 0`, converges to
`2 + σ^2` when `n k → ∞`, and converges to `2` unconditionally on `n k ≥ 1` when `σ = 0`. -/
theorem thm_rag_alpha_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {σ : ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ}
    {x β : ∀ k, Ω k → Fin (d k) → ℝ}
    {ξ : ∀ k, Ω k → Fin (n k) → ℝ}
    {ξ_query : ∀ k, Ω k → ℝ}
    (hd_top : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop)
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (h_rag : ∀ k, IsRagLinearData (P k) 1 0 σ (X k) (x k) (β k) (ξ k) (ξ_query k)) :
    (∀ k,
      let W_opt := ragOptScalar (n k) (d k) 1 0 σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
      IsMinOn (pgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ W_opt ∧
      optAttRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) ∧
    (∀ᶠ k in atTop, optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
      ((2 * (n k : ℝ) + σ ^ 2) / ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2)) * (d k : ℝ) + σ ^ 2) ∧
    (∀ᶠ k in atTop, optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ≤ 2 + 2 * σ ^ 2) ∧
    Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) / (d k : ℝ))
      atTop (𝓝 0) ∧
    (Tendsto (fun k ↦ (n k : ℝ)) atTop atTop →
      Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k))
        atTop (𝓝 (2 + σ ^ 2))) ∧
    (σ = 0 →
      Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) atTop (𝓝 2)) := by
  have hopt_all (k : ℕ) :
      let W_opt := ragOptScalar (n k) (d k) 1 0 σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
      IsMinOn (pgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ W_opt ∧
      optAttRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) := by
    have hex := thm_rag_exact (h_rag k)
    exact ⟨hex.1, hex.2.2.2.1.trans hex.2.2.1.symm, hex.2.2.2.2.trans hex.2.2.1.symm⟩
  have hopt_form : ∀ᶠ k in atTop,
      optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) =
        ((2 * (n k : ℝ) + σ ^ 2) / ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2)) * (d k : ℝ) +
          σ ^ 2 := by
    filter_upwards [hn_pos] with k hnk
    exact (thm_rag_exact (h_rag k)).2.2.1.trans (ragOptRisk_one_zero hnk σ)
  have hle_const : ∀ᶠ k in atTop,
      optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) ≤ 2 + 2 * σ ^ 2 := by
    filter_upwards [hopt_form, hn_pos] with k hfk hnk
    rw [hfk]
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
    have hd0 : (0 : ℝ) ≤ d k := Nat.cast_nonneg _
    have hden_pos : (0 : ℝ) < (n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2 := by positivity
    have hmul : (2 * (n k : ℝ) + σ ^ 2) * (d k : ℝ) ≤
        (2 + σ ^ 2) * ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by
      have h1 : 0 ≤ σ ^ 2 * ((n k : ℝ) - 1) * (d k : ℝ) :=
        mul_nonneg (mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hn1)) hd0
      have h2 : 0 ≤ 8 * (n k : ℝ) + 2 * σ ^ 2 + 4 * (n k : ℝ) * σ ^ 2 + σ ^ 4 := by positivity
      linarith
    have hdiv : ((2 * (n k : ℝ) + σ ^ 2) / ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2)) * (d k : ℝ) ≤
        2 + σ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact hmul
    linarith
  have hnorm_zero :
      Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) / (d k : ℝ))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (2 + 2 * σ ^ 2) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hle_const, hd_top.eventually_gt_atTop 0] with k hle hdk
    have hnn : 0 ≤ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) := by
      rw [optPgdRisk_def]
      exact Real.sInf_nonneg fun _ ⟨_, hW⟩ ↦ hW ▸ pgdRisk_nonneg ..
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hdk.le)]
    exact div_le_div_of_nonneg_right hle hdk.le
  have herr_bd : ∀ᶠ k in atTop,
      |optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) - (2 + σ ^ 2)| ≤
        σ ^ 2 / (n k : ℝ) + (8 + 2 * σ ^ 2) / (d k : ℝ) := by
    filter_upwards [hopt_form, hn_pos, hd_top.eventually_gt_atTop 0] with k hfk hnk hdk
    rw [hfk]
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
    have hden_pos : (0 : ℝ) < (n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2 := by positivity
    have hnd_pos : (0 : ℝ) < (n k : ℝ) * (d k : ℝ) := by positivity
    have hid : ((2 * (n k : ℝ) + σ ^ 2) / ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2)) *
          (d k : ℝ) + σ ^ 2 - (2 + σ ^ 2) =
        (σ ^ 2 * (d k : ℝ) - 8 * (n k : ℝ) - 2 * σ ^ 2) /
          ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by
      field_simp [hden_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum_le : |σ ^ 2 * (d k : ℝ) - 8 * (n k : ℝ) - 2 * σ ^ 2| ≤
        σ ^ 2 * (d k : ℝ) + (8 * (n k : ℝ) + 2 * σ ^ 2) := by
      rw [show σ ^ 2 * (d k : ℝ) - 8 * (n k : ℝ) - 2 * σ ^ 2 =
        σ ^ 2 * (d k : ℝ) - (8 * (n k : ℝ) + 2 * σ ^ 2) by ring]
      calc |σ ^ 2 * (d k : ℝ) - (8 * (n k : ℝ) + 2 * σ ^ 2)|
          ≤ |σ ^ 2 * (d k : ℝ)| + |8 * (n k : ℝ) + 2 * σ ^ 2| := abs_sub _ _
        _ = σ ^ 2 * (d k : ℝ) + (8 * (n k : ℝ) + 2 * σ ^ 2) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hnd_le : (n k : ℝ) * (d k : ℝ) ≤ (n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2 := by
      nlinarith [sq_nonneg σ]
    have h1 : σ ^ 2 * (d k : ℝ) ≤ (σ ^ 2 / (n k : ℝ)) * ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by
      calc σ ^ 2 * (d k : ℝ) = (σ ^ 2 / (n k : ℝ)) * ((n k : ℝ) * (d k : ℝ)) := by
            field_simp [(by linarith : (n k : ℝ) ≠ 0)]
        _ ≤ (σ ^ 2 / (n k : ℝ)) * ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by gcongr
    have h2 : 8 * (n k : ℝ) + 2 * σ ^ 2 ≤
        ((8 + 2 * σ ^ 2) / (d k : ℝ)) * ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by
      have h2a : 8 * (n k : ℝ) + 2 * σ ^ 2 ≤ (8 + 2 * σ ^ 2) * (n k : ℝ) := by
        nlinarith [sq_nonneg σ]
      calc 8 * (n k : ℝ) + 2 * σ ^ 2
          ≤ (8 + 2 * σ ^ 2) * (n k : ℝ) := h2a
        _ = ((8 + 2 * σ ^ 2) / (d k : ℝ)) * ((n k : ℝ) * (d k : ℝ)) := by
            field_simp [hdk.ne']
        _ ≤ ((8 + 2 * σ ^ 2) / (d k : ℝ)) * ((n k : ℝ) * ((d k : ℝ) + 4) + σ ^ 2) := by gcongr
    linarith
  have hn_lim : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop →
      Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k))
        atTop (𝓝 (2 + σ ^ 2)) := fun hn_top ↦ by
    have h0 : Tendsto (fun k ↦ σ ^ 2 / (n k : ℝ) + (8 + 2 * σ ^ 2) / (d k : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hn_top).add (tendsto_const_nhds.div_atTop hd_top)
    have hsub : Tendsto (fun k ↦
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) - (2 + σ ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [herr_bd] with k hk
      simpa [Real.norm_eq_abs] using hk
    have hadd := hsub.add (tendsto_const_nhds (x := (2 : ℝ) + σ ^ 2))
    rw [zero_add] at hadd
    exact hadd.congr fun _ ↦ by ring
  have hσ0 : σ = 0 →
      Tendsto (fun k ↦ optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k)) atTop (𝓝 2) := by
    intro h0_eq
    subst h0_eq
    have h0 : Tendsto (fun k ↦ (8 : ℝ) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    have hsub : Tendsto (fun k ↦
        optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) - 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [herr_bd] with k hk
      simpa [Real.norm_eq_abs] using hk
    simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (2 : ℝ)))
  exact ⟨hopt_all, hopt_form, hle_const, hnorm_zero, hn_lim, hσ0⟩

/-- In the proportional scaling regime of Theorem 2 (`d k → ∞`, `1 ≤ n k`, `n k ≤ C * d k`,
`α = O(1 / √d)`, `γ² = 1 - α²`, `sec/main.tex:57`, `app/proof_rag.tex:26`), the optimal risk ratio
`optPgdRisk / ragApproxRisk` converges to `1`. -/
theorem thm_rag_asymptotic_proportional {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {α γ : ℕ → ℝ} {σ : ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ}
    {x β : ∀ k, Ω k → Fin (d k) → ℝ}
    {ξ : ∀ k, Ω k → Fin (n k) → ℝ}
    {ξ_query : ∀ k, Ω k → ℝ}
    (hd_top : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop)
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (hc_n : ∃ C : ℝ, ∀ᶠ k in atTop, (n k : ℝ) ≤ C * (d k : ℝ))
    (hα_bigO : Asymptotics.IsBigO atTop α (fun k ↦ 1 / Real.sqrt (d k : ℝ)))
    (hγ : ∀ᶠ k in atTop, (γ k) ^ 2 = 1 - (α k) ^ 2)
    (h_rag : ∀ k, IsRagLinearData (P k) (α k) (γ k) σ (X k) (x k) (β k) (ξ k) (ξ_query k)) :
    Tendsto (fun k ↦
      optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) /
        ragApproxRisk (n k) (d k) (α k) σ) atTop (𝓝 1) := by
  have h_asy := thm_rag_asymptotic hd_top hn_pos hα_bigO hγ h_rag
  obtain ⟨c_bound, hc_ev⟩ := Asymptotics.isBigO_iff.mp hα_bigO
  let M_α : ℝ := max c_bound 0
  let Kmax : ℝ := M_α ^ 2 + 1
  have hα_sq_d_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) ≤ M_α ^ 2 := by
    filter_upwards [hc_ev, hd_top.eventually_gt_atTop 0] with k hk hdk
    have hk_abs : |α k| ≤ M_α / Real.sqrt (d k : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d k : ℝ) := Real.sqrt_pos.mpr hdk
      have hnorm : |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_pos hsq_pos] using hk
      calc |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := hnorm
        _ ≤ M_α * (1 / Real.sqrt (d k : ℝ)) := by gcongr; exact le_max_left _ _
        _ = M_α / Real.sqrt (d k : ℝ) := by ring
    have hsq : (α k) ^ 2 ≤ M_α ^ 2 / (d k : ℝ) := by
      calc (α k) ^ 2 = |α k| ^ 2 := (sq_abs _).symm
        _ ≤ (M_α / Real.sqrt (d k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        _ = M_α ^ 2 / (Real.sqrt (d k : ℝ)) ^ 2 := div_pow _ _ _
        _ = M_α ^ 2 / (d k : ℝ) := by rw [Real.sq_sqrt hdk.le]
    calc (α k) ^ 2 * (d k : ℝ) ≤ (M_α ^ 2 / (d k : ℝ)) * (d k : ℝ) := by gcongr
      _ = M_α ^ 2 := div_mul_cancel₀ _ hdk.ne'
  obtain ⟨C0, hC0⟩ := hc_n
  let C_hi : ℝ := max C0 1
  have hC_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_pos : 0 < Kmax := by dsimp [Kmax]; positivity
  let δ : ℝ := 1 / (Kmax * C_hi + 2)
  have hδ_pos : 0 < δ := by positivity
  have h_approx_lb : ∀ᶠ k in atTop, δ * (d k : ℝ) ≤ ragApproxRisk (n k) (d k) (α k) σ := by
    filter_upwards [hα_sq_d_bdd, hC0, hd_top.eventually_ge_atTop (max 1 (σ ^ 2))]
      with k hκ hnk hd_ge
    have hdk : 1 ≤ (d k : ℝ) := (le_max_left _ _).trans hd_ge
    have hσ_le_d : σ ^ 2 ≤ (d k : ℝ) := (le_max_right _ _).trans hd_ge
    have hn_le : (n k : ℝ) ≤ C_hi * (d k : ℝ) := hnk.trans (by gcongr; exact le_max_left _ _)
    let κ := (α k) ^ 2 * (d k : ℝ) + 1
    have hκ_le : κ ≤ Kmax := by dsimp [κ, Kmax]; linarith
    have hκ_ge1 : 1 ≤ κ := by
      dsimp [κ]; linarith [mul_nonneg (sq_nonneg (α k)) (by linarith : 0 ≤ (d k : ℝ))]
    have hden_pos : 0 < κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2 := by positivity
    have happrox_eq : ragApproxRisk (n k) (d k) (α k) σ =
        (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2) + σ ^ 2 := by
      rw [ragApproxRisk_def]
      change (d k : ℝ) + σ ^ 2 -
          κ * (n k : ℝ) * (d k : ℝ) / (κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2) = _
      field_simp [hden_pos.ne']
      ring
    have hden_ub : κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2 ≤ (Kmax * C_hi + 2) * (d k : ℝ) := by
      have h1 : κ * (n k : ℝ) ≤ Kmax * (C_hi * (d k : ℝ)) :=
        mul_le_mul hκ_le hn_le (Nat.cast_nonneg _) hK_pos.le
      linarith
    have hnum_lb : (d k : ℝ) ^ 2 ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) := by
      nlinarith [sq_nonneg σ]
    rw [happrox_eq]
    calc δ * (d k : ℝ) = (d k : ℝ) ^ 2 / ((Kmax * C_hi + 2) * (d k : ℝ)) := by
          dsimp [δ]; field_simp [(by linarith : (d k : ℝ) ≠ 0)]
      _ ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2) := by
          gcongr
      _ ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ * (n k : ℝ) + (d k : ℝ) + σ ^ 2) + σ ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg σ)
  have hsub : Tendsto (fun k ↦
      optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) /
        ragApproxRisk (n k) (d k) (α k) σ - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (1 / δ) *
        |(optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
          ragApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 / δ)).mul h_asy.2.2.2.2.abs
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h_approx_lb, hd_top.eventually_gt_atTop 0] with k hk_lb hdk
    have hk_pos : 0 < ragApproxRisk (n k) (d k) (α k) σ :=
      lt_of_lt_of_le (mul_pos hδ_pos hdk) hk_lb
    rw [Real.norm_eq_abs, div_sub_one hk_pos.ne', abs_div, abs_of_pos hk_pos]
    calc |optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
            ragApproxRisk (n k) (d k) (α k) σ| / ragApproxRisk (n k) (d k) (α k) σ
        ≤ |optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
            ragApproxRisk (n k) (d k) (α k) σ| / (δ * (d k : ℝ)) := by gcongr
      _ = (1 / δ) * |(optPgdRisk (P k) (X k) (x k) (β k) (ξ k) (ξ_query k) -
            ragApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)| := by
          rw [abs_div, abs_of_pos hdk]; ring
  simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

/-! ### 3. Non-degenerate `d = 2, n = 2` intended-domain witness -/

/-- Two-dimensional retrieval-augmented witness (`d = 2, n = 2`, `α = 1/2`, `γ² = 3/4`, `σ = 1/2`)
jointly satisfying `IsRagLinearData`, `HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`,
demonstration exchangeability, strong convexity, unique optimal weight matrix `ragOptScalar • 1`,
and `optPgdRisk = optAttRisk = optSsmRisk`. -/
theorem rag_witness_dim2 :
    let α : ℝ := 1 / 2
    let γ : ℝ := Real.sqrt 3 / 2
    let σ : ℝ := 1 / 2
    let P := (ragSignalBase 2 2).prod (ragNoiseLaw 2 σ)
    let X : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        (Fin 2 → EuclideanSpace ℝ (Fin 2))) × (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ α * ω.1.1 k + γ * ω.1.2.2 i k
    let x : _ → Fin 2 → ℝ := fun ω ↦ ω.1.1.ofLp
    let β : _ → Fin 2 → ℝ := fun ω ↦ ω.1.2.1.ofLp
    let ξ : _ → Fin 2 → ℝ := fun ω i ↦ ω.2 i.castSucc
    let ξ_query : _ → ℝ := fun ω ↦ ω.2 (Fin.last 2)
    let W_opt := ragOptScalar 2 2 α γ σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    γ ^ 2 = 1 - α ^ 2 ∧
    IsRagLinearData P α γ σ X x β ξ ξ_query ∧
    HasZeroOddDataMoments P X x β ∧
    HasIndependentZeroOddNoise P X x β ξ ξ_query ∧
    HasExchangeableDemos P X x β ξ ξ_query ∧
    (∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)) m
      (pgdRisk P X x β ξ ξ_query)) ∧
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    (∀ W, IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    optPgdRisk P X x β ξ ξ_query = ragOptRisk 2 2 α γ σ ∧
    optAttRisk P X x β ξ ξ_query = ragOptRisk 2 2 α γ σ ∧
    optSsmRisk P X x β ξ ξ_query = ragOptRisk 2 2 α γ σ := by
  dsimp only
  have hγ_sq : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_ne : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have h_rag := isRagLinearData_canonical 2 2 (1 / 2) (Real.sqrt 3 / 2) (1 / 2)
  have h_sc := pgdRisk_strongConvexOn_rag (by decide : 0 < 2) hγ_ne h_rag
  have h_ex := thm_rag_exact h_rag
  have h_un := thm_rag_exact_unique (by decide : 0 < 2) hγ_ne h_rag
  exact ⟨hγ_sq, h_rag, hasZeroOddDataMoments_of_isRagLinearData h_rag,
    hasIndependentZeroOddNoise_of_isRagLinearData h_rag,
    hasExchangeableDemos_of_isRagLinearData h_rag, ⟨_, h_sc.1, h_sc.2⟩,
    h_ex.1, h_un.1, h_ex.2.2.1, h_ex.2.2.2.1, h_ex.2.2.2.2⟩

end RagTheorems

end Papers.arxiv_2407_10005
