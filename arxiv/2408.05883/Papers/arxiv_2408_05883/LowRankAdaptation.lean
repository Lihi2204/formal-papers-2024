module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "Low-Rank Approximation,
   Adaptation, and Other Tales", arXiv:2408.05883 (v1), https://arxiv.org/abs/2408.05883.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Papers.arxiv_2408_05883.HadamardDecomposition
public import Papers.arxiv_2408_05883.SpecialMatrixProducts

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank Adaptation and Approximation in Large Language Models

This module formalizes Section 7 of Jun Lu, *"Low-Rank Approximation,
Adaptation, and Other Tales"* (`arXiv:2408.05883v1`), covering low-rank adaptation methods for
pre-trained transformer models (LoRA, LoHA, LoKr, and LoKH), zero-inference-latency weight merging,
parameter-matched rank and Kruskal-rank comparisons, scaled dot-product attention, partition-wise
and shifted-window Hadamard-combined Khatri–Rao adapters, and low-rank layer compression under
standard Lean axioms.

## Main declarations

* `loraDeltaW`, `loraMergedW`, `loraForward`, `loraMergedW_mulVec_add_eq_loraForward`,
  `rank_loraDeltaW_le`, `rank_loraDeltaW_eq_card_of_rank_eq`, `exists_loraDeltaW_eq_of_rank_le`,
  `exists_loraDeltaW_eq_iff_rank_le`, `loraParamCount`: LoRA weight update `ΔW = B * A`, merged
  weight matrix `W + α • ΔW`, forward pass `W *ᵥ x + b + α • (B *ᵥ (A *ᵥ x))`, zero-latency
  weight-merging equivalence, rank upper bound and full-space expressivity for rank-`≤ r` matrices,
  and trainable parameter count `(m + n) * r`.
* `lohaDeltaW`, `lohaMergedW`, `lohaForward`, `lohaMergedW_mulVec_add_eq_lohaForward`,
  `rank_lohaDeltaW_le`, `rank_lohaDeltaW_same_le`, `exists_lohaDeltaW_rank_eq_sq`,
  `lohaParamCount`, `loha_param_and_rank_comparison`, `exists_rank_le_sq_not_lohaDeltaW`,
  `exists_rank_le_four_not_lohaDeltaW`: LoHA Hadamard weight update
  `ΔW = (B₁ * A₁) ⊙ (B₂ * A₂)`, merged forward pass, rank bound `≤ r̄²` (with tightness witness),
  parameter-matched comparison against LoRA (`r = 2 * r̄`, `r > 4`), and strict-subset witnesses
  showing rank-`≤ r̄²` (and rank-`4` at `r = 4, r̄ = 2`) matrices outside the LoHA image.
* `lokrDeltaW`, `lokrMergedW`, `lokrForward`, `lokrMergedW_mulVec_add_eq_lokrForward`,
  `lokrFactoredDeltaW`, `lokrFactoredMergedW`, `lokrFactoredForward`,
  `lokrFactoredMergedW_mulVec_add_eq_lokrFactoredForward`, `lokrFactoredDeltaW_mulVec_apply`,
  `lokrFactoredForward_vecKronecker`, `rank_lokrDeltaW_eq`, `rank_lokrFactoredDeltaW_le`: LoKr and
  factored LoKr (`A ⊗ₖ (C * D)`) adapters, weight merging, slicewise two-stage evaluation via
  `C *ᵥ (D *ᵥ ·)`, and exact/upper rank formulas.
* `lokhDeltaW4`, `lokhMergedW4`, `lokhForward4`, `lokhMergedW4_mulVec_add_eq_lokhForward4`,
  `min_four_factor_le_matrixKruskalRank_lokhDeltaW4`, `min_four_mul_sub_three_le_rank_lokhDeltaW4`,
  `piLokhMergedW`, `piLokhForward`, `piLokhMergedW_mulVec_add_eq_piLokhForward`,
  `min_sum_sub_le_matrixKruskalRank_piKhatriRao`, `min_sum_sub_le_rank_piKhatriRao`,
  `min_mul_sub_le_rank_piKhatriRao`, `lokh4ParamCount`, `lokh4_param_and_rank_regime`: four-factor
  and general `(d + 1)`-factor cascaded LoKH adapters (`Matrix.piKhatriRao`), Kruskal-rank and
  matrix-rank lower bounds, and parameter-matched interpolation `r < 2 * r - 3 < r̄²` between LoRA
  and LoHA.
* `rowSoftmax`, `rowSoftmax_pos`, `sum_rowSoftmax`, `scaledDotProductAttention`,
  `scaledDotProductAttention_eq_neuralNetwork`, `transpose_lokhDeltaW4_mul_lokhDeltaW4`,
  `partitionLokhDeltaW`, `hadamardPartitionLokhDeltaW`, `rank_hadamardPartitionLokhDeltaW_le`,
  `lowRankApproxForward`, `lokh4_vandermonde_rank_eq`, `exists_lokh4_vandermonde_square_witness`,
  `partitionCascadedLokhDeltaW`, `partitionCascadedLokhMergedW`, `partitionCascadedLokhForward`,
  `exists_partitionCascadedLokh_card_cols_ne_prod`: row-wise softmax (via `Finset.softmax`) and
  scaled dot-product attention (bridged to `NeuralNetwork.scaledDotProductAttention`), token-wise
  Khatri–Rao Gram factorization, partition-wise, shifted-window Hadamard-combined, and cascaded
  partition-wise LoKH adapters, low-rank transformer compression, and a concrete `16 × 16`
  Vandermonde witness in the `r̄ = 2`, `n = 16` (`r̄⁴ = n`) regime.

## Source correspondence

Corresponds to Section 7 (`\label{sec:lora_in_llm}`, lines 1406–1530) and Figures 2–4 of
`low_adaptation_approx.tex`:
* LoRA (Equation `\label{equation:lora_eq}`, lines 1435–1442, 1459, Figure 2
  `\label{fig:lora_loha_lokr}`): `loraDeltaW`, `loraMergedW`, `loraForward`,
  `loraMergedW_mulVec_add_eq_loraForward`, `rank_loraDeltaW_le`,
  `rank_loraDeltaW_eq_card_of_rank_eq`, `exists_loraDeltaW_eq_of_rank_le`,
  `exists_loraDeltaW_eq_iff_rank_le`, `loraParamCount`.
* LoHA and Warranty (lines 1444–1461, Figure 2 `\label{fig:lora_loha_lokr}`): `lohaDeltaW`,
  `lohaMergedW`, `lohaForward`, `lohaMergedW_mulVec_add_eq_lohaForward`, `rank_lohaDeltaW_le`,
  `rank_lohaDeltaW_same_le`, `exists_lohaDeltaW_rank_eq_sq`, `lohaParamCount`,
  `loha_param_and_rank_comparison`, `exists_rank_le_sq_not_lohaDeltaW`,
  `exists_rank_le_four_not_lohaDeltaW`.
* LoKr and Factored LoKr (lines 1463–1476, Figure 2 `\label{fig:lora_loha_lokr}`): `lokrDeltaW`,
  `lokrMergedW`, `lokrForward`, `lokrMergedW_mulVec_add_eq_lokrForward`, `lokrFactoredDeltaW`,
  `lokrFactoredMergedW`, `lokrFactoredForward`,
  `lokrFactoredMergedW_mulVec_add_eq_lokrFactoredForward`, `lokrFactoredDeltaW_mulVec_apply`,
  `lokrFactoredForward_vecKronecker`, `rank_lokrDeltaW_eq`, `rank_lokrFactoredDeltaW_le`.
* LoKH, Cascaded LoKH, Attention, and Partition-wise / Shifted-Window / Cascaded-Partition LoKH
  (lines 1485–1516, Figure 3 `\label{fig:lora_loKH}` and Figure 4
  `\label{fig:lora_loha_lokr_approx}`):
  `lokhDeltaW4`, `lokhMergedW4`, `lokhForward4`, `lokhMergedW4_mulVec_add_eq_lokhForward4`,
  `min_four_factor_le_matrixKruskalRank_lokhDeltaW4`, `min_four_mul_sub_three_le_rank_lokhDeltaW4`,
  `piLokhMergedW`, `piLokhForward`, `piLokhMergedW_mulVec_add_eq_piLokhForward`,
  `min_sum_sub_le_matrixKruskalRank_piKhatriRao`, `min_sum_sub_le_rank_piKhatriRao`,
  `min_mul_sub_le_rank_piKhatriRao`, `lokh4ParamCount`, `lokh4_rank_gt_lora_of_three_lt`,
  `lokh4_param_and_rank_regime`, `rowSoftmax`, `scaledDotProductAttention`,
  `scaledDotProductAttention_eq_neuralNetwork`, `transpose_lokhDeltaW4_mul_lokhDeltaW4`,
  `partitionLokhDeltaW`, `hadamardPartitionLokhDeltaW`, `rank_hadamardPartitionLokhDeltaW_le`,
  `lokh4_vandermonde_rank_eq`, `exists_lokh4_vandermonde_square_witness`,
  `partitionCascadedLokhDeltaW`, `partitionCascadedLokhMergedW`, `partitionCascadedLokhForward`,
  `partitionCascadedLokhMergedW_mulVec_add_eq_partitionCascadedLokhForward`,
  `vecMul_transpose_partitionCascadedLokhMergedW_add_eq_forward`,
  `card_rows_partitionCascadedLokhDeltaW`, `card_rows_partitionCascadedLokhDeltaW_uniform`,
  `card_cols_partitionCascadedLokhDeltaW`,
  `exists_partitionCascadedLokh_card_cols_ne_prod`,
  `rank_block_le_rank_partitionCascadedLokhDeltaW`, `rank_partitionCascadedLokhDeltaW_le_sum`,
  `min_sum_sub_le_rank_partitionCascadedLokhDeltaW`.
* Subsection 7.1 Low-Rank Approximation of Transformers (lines 1518–1530, Figure 4
  `\label{fig:lora_loha_lokr_approx}`): `lowRankApproxForward`, `lowRankApproxForward_eq_mulVec`,
  `loraParamCount_lt_mul_of_two_mul_lt`.

## Formalization notes

* Line 1491 states that when factor rank equals $k$-rank, four-factor LoKH identifies models with
  rank strictly greater than $4\overline{r} - 3$ via Theorem 4. Theorem 4 guarantees
  $\mathrm{rank}_k(A \odot B \odot C \odot D) \ge 4\overline{r} - 3$ (assuming $n \ge 4\overline{r}
  - 3$),
  and `lokh4_vandermonde_rank_eq` / `exists_lokh4_vandermonde_square_witness` show that Vandermonde
  factors with $\mathrm{rank} = \mathrm{rank}_k = \overline{r}$ attain exact equality
  $\mathrm{rank}(\Delta W) = 4\overline{r} - 3$ (e.g., $= 5$ when $\overline{r} = 2, r = 4$).
* Figure 4 caption (line 1514) writes $n = n_1 n_2 \ldots n_k$ for the width of the horizontally
  concatenated partition-wise cascaded LoKH matrix; horizontally concatenating $k$ column blocks of
  widths $n_1, \dots, n_k$ yields total width $n = n_1 + n_2 + \dots + n_k$
  (`card_cols_partitionCascadedLokhDeltaW`, `exists_partitionCascadedLokh_card_cols_ne_prod`).
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix
open scoped Kronecker

/-! ### 1. Low-Rank Adaptation (LoRA) -/

/-- The LoRA low-rank weight update `ΔW = B * A : Matrix m n ℝ` factored through an inner rank
index type `r` with `B : Matrix m r ℝ` and `A : Matrix r n ℝ`. -/
def loraDeltaW {m n r : Type*} [Fintype r] (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    Matrix m n ℝ :=
  B * A

/-- Definitional expansion of `loraDeltaW`. -/
theorem loraDeltaW_def {m n r : Type*} [Fintype r] (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    loraDeltaW B A = B * A := by rfl

/-- Entrywise evaluation of `loraDeltaW B A`. -/
@[simp, grind =]
theorem loraDeltaW_apply {m n r : Type*} [Fintype r] (B : Matrix m r ℝ) (A : Matrix r n ℝ)
    (i : m) (j : n) :
    loraDeltaW B A i j = ∑ k : r, B i k * A k j := by rfl

/-- The merged LoRA weight matrix `W + α • (B * A)` obtained by folding the scaled low-rank update
into the frozen pre-trained weight matrix `W` after fine-tuning. -/
def loraMergedW {m n r : Type*} [Fintype r]
    (W : Matrix m n ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) : Matrix m n ℝ :=
  W + α • loraDeltaW B A

/-- Definitional expansion of `loraMergedW`. -/
theorem loraMergedW_def {m n r : Type*} [Fintype r]
    (W : Matrix m n ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    loraMergedW W α B A = W + α • loraDeltaW B A := by rfl

/-- Entrywise evaluation of `loraMergedW W α B A`. -/
@[simp, grind =]
theorem loraMergedW_apply {m n r : Type*} [Fintype r]
    (W : Matrix m n ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) (i : m) (j : n) :
    loraMergedW W α B A i j = W i j + α * loraDeltaW B A i j := by rfl

/-- The unmerged two-branch LoRA forward pass `o = W *ᵥ x + b + α • (B *ᵥ (A *ᵥ x))` with frozen
weight matrix `W`, bias vector `b`, scalar merging ratio `α`, low-rank factors `B` and `A`, and
input vector `x`. -/
def loraForward {m n r : Type*} [Fintype n] [Fintype r]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) (x : n → ℝ) :
    m → ℝ :=
  W *ᵥ x + b + α • (B *ᵥ (A *ᵥ x))

/-- Definitional expansion of `loraForward`. -/
theorem loraForward_def {m n r : Type*} [Fintype n] [Fintype r]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) (x : n → ℝ) :
    loraForward W b α B A x = W *ᵥ x + b + α • (B *ᵥ (A *ᵥ x)) := by rfl

/-- Entrywise evaluation of `loraForward W b α B A x`. -/
@[simp, grind =]
theorem loraForward_apply {m n r : Type*} [Fintype n] [Fintype r]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) (x : n → ℝ)
    (i : m) :
    loraForward W b α B A x i = (W *ᵥ x) i + b i + α * (B *ᵥ (A *ᵥ x)) i := by rfl

/-- Zero-inference-latency weight merging for LoRA: evaluating the merged affine layer
`loraMergedW W α B A *ᵥ x + b` produces the exact same output vector as the two-branch forward pass
`loraForward W b α B A x`. -/
theorem loraMergedW_mulVec_add_eq_loraForward {m n r : Type*} [Fintype n] [Fintype r]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (B : Matrix m r ℝ) (A : Matrix r n ℝ) (x : n → ℝ) :
    loraMergedW W α B A *ᵥ x + b = loraForward W b α B A x := by
  rw [loraMergedW_def, loraForward_def, loraDeltaW_def, add_mulVec, smul_mulVec, mulVec_mulVec,
    add_right_comm]

/-- The matrix rank of a LoRA update `loraDeltaW B A` is bounded above by `Fintype.card r`. -/
theorem rank_loraDeltaW_le {m n r : Type*} [Fintype n] [Fintype r]
    (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    (loraDeltaW B A).rank ≤ Fintype.card r := by
  rw [loraDeltaW_def]
  exact (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_card_width B)

/-- When `B : Matrix m r ℝ` has full column rank `Fintype.card r` and `A : Matrix r n ℝ` has full
row rank `Fintype.card r`, the LoRA update `loraDeltaW B A` achieves exact rank `Fintype.card r`. -/
theorem rank_loraDeltaW_eq_card_of_rank_eq {m n r : Type*} [Fintype n] [Fintype r]
    {B : Matrix m r ℝ} {A : Matrix r n ℝ}
    (hB : B.rank = Fintype.card r) (hA : A.rank = Fintype.card r) :
    (loraDeltaW B A).rank = Fintype.card r := by
  have hle := rank_loraDeltaW_le B A
  have hge := Matrix.rank_add_rank_le_card_add_rank_mul B A
  rw [hB, hA, ← loraDeltaW_def] at hge
  omega

/-- Every matrix `ΔW : Matrix m n ℝ` of rank at most `r` admits an exact LoRA decomposition
`loraDeltaW B A = ΔW` with `B : Matrix m (Fin r) ℝ` and `A : Matrix (Fin r) n ℝ`. -/
theorem exists_loraDeltaW_eq_of_rank_le {m n : Type*} [Fintype n]
    {ΔW : Matrix m n ℝ} {r : ℕ} (hr : ΔW.rank ≤ r) :
    ∃ (B : Matrix m (Fin r) ℝ) (A : Matrix (Fin r) n ℝ), loraDeltaW B A = ΔW := by
  obtain ⟨B, A, hBA⟩ := (Matrix.rank_le_iff_exists_eq_mul ΔW r).mp hr
  exact ⟨B, A, by rw [loraDeltaW_def, hBA]⟩

/-- Exact characterization of the space of matrices representable by rank-`r` LoRA: `ΔW` is of the
form `loraDeltaW B A` for `B : Matrix m (Fin r) ℝ` and `A : Matrix (Fin r) n ℝ` if and only if
`ΔW.rank ≤ r`. -/
theorem exists_loraDeltaW_eq_iff_rank_le {m n : Type*} [Fintype n]
    (ΔW : Matrix m n ℝ) (r : ℕ) :
    (∃ (B : Matrix m (Fin r) ℝ) (A : Matrix (Fin r) n ℝ), loraDeltaW B A = ΔW) ↔
      ΔW.rank ≤ r := by
  refine ⟨?_, exists_loraDeltaW_eq_of_rank_le⟩
  rintro ⟨B, A, rfl⟩
  simpa using rank_loraDeltaW_le B A

/-- Number of trainable scalar parameters `(m + n) * r` in a rank-`r` LoRA adapter for an `m × n`
weight matrix. -/
def loraParamCount (m n r : ℕ) : ℕ :=
  (m + n) * r

/-- Evaluation of `loraParamCount m n r`. -/
@[simp, grind =]
theorem loraParamCount_apply (m n r : ℕ) :
    loraParamCount m n r = (m + n) * r := by rfl

/-! ### 2. Low-Rank Adaptation with Hadamard Product (LoHA) -/

/-- The LoHA weight update `ΔW = (B₁ * A₁) ⊙ (B₂ * A₂)` formed as the Hadamard product of two
low-rank matrix products. -/
def lohaDeltaW {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) : Matrix m n ℝ :=
  (B₁ * A₁) ⊙ (B₂ * A₂)

/-- Definitional expansion of `lohaDeltaW`. -/
theorem lohaDeltaW_def {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) :
    lohaDeltaW B₁ A₁ B₂ A₂ = (B₁ * A₁) ⊙ (B₂ * A₂) := by rfl

/-- Entrywise evaluation of `lohaDeltaW B₁ A₁ B₂ A₂`. -/
@[simp, grind =]
theorem lohaDeltaW_apply {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) (i : m) (j : n) :
    lohaDeltaW B₁ A₁ B₂ A₂ i j = (B₁ * A₁) i j * (B₂ * A₂) i j := by rfl

/-- Merged LoHA weight matrix `W + α • ((B₁ * A₁) ⊙ (B₂ * A₂))`. -/
def lohaMergedW {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (W : Matrix m n ℝ) (α : ℝ)
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) : Matrix m n ℝ :=
  W + α • lohaDeltaW B₁ A₁ B₂ A₂

/-- Definitional expansion of `lohaMergedW`. -/
theorem lohaMergedW_def {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (W : Matrix m n ℝ) (α : ℝ)
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) :
    lohaMergedW W α B₁ A₁ B₂ A₂ = W + α • lohaDeltaW B₁ A₁ B₂ A₂ := by rfl

/-- Unmerged LoHA forward pass `o = W *ᵥ x + b + α • (((B₁ * A₁) ⊙ (B₂ * A₂)) *ᵥ x)`. -/
def lohaForward {m n r₁ r₂ : Type*} [Fintype n] [Fintype r₁] [Fintype r₂]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) (x : n → ℝ) : m → ℝ :=
  W *ᵥ x + b + α • (((B₁ * A₁) ⊙ (B₂ * A₂)) *ᵥ x)

/-- Definitional expansion of `lohaForward`. -/
theorem lohaForward_def {m n r₁ r₂ : Type*} [Fintype n] [Fintype r₁] [Fintype r₂]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) (x : n → ℝ) :
    lohaForward W b α B₁ A₁ B₂ A₂ x = W *ᵥ x + b + α • (((B₁ * A₁) ⊙ (B₂ * A₂)) *ᵥ x) := by rfl

/-- Zero-inference-latency weight merging for LoHA: `lohaMergedW W α B₁ A₁ B₂ A₂ *ᵥ x + b` equals
`lohaForward W b α B₁ A₁ B₂ A₂ x`. -/
theorem lohaMergedW_mulVec_add_eq_lohaForward {m n r₁ r₂ : Type*}
    [Fintype n] [Fintype r₁] [Fintype r₂]
    (W : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) (x : n → ℝ) :
    lohaMergedW W α B₁ A₁ B₂ A₂ *ᵥ x + b = lohaForward W b α B₁ A₁ B₂ A₂ x := by
  rw [lohaMergedW_def, lohaForward_def, lohaDeltaW_def, add_mulVec, smul_mulVec, add_right_comm]

/-- Rank upper bound for LoHA: `(lohaDeltaW B₁ A₁ B₂ A₂).rank ≤ Fintype.card r₁ * Fintype.card r₂`.
-/
theorem rank_lohaDeltaW_le {m n r₁ r₂ : Type*} [Fintype n] [Fintype r₁] [Fintype r₂]
    (B₁ : Matrix m r₁ ℝ) (A₁ : Matrix r₁ n ℝ)
    (B₂ : Matrix m r₂ ℝ) (A₂ : Matrix r₂ n ℝ) :
    (lohaDeltaW B₁ A₁ B₂ A₂).rank ≤ Fintype.card r₁ * Fintype.card r₂ := by
  rw [lohaDeltaW_def]
  have h1 := rank_loraDeltaW_le B₁ A₁
  have h2 := rank_loraDeltaW_le B₂ A₂
  rw [loraDeltaW_def] at h1 h2
  exact (rank_hadamard_le (B₁ * A₁) (B₂ * A₂)).trans (Nat.mul_le_mul h1 h2)

/-- When both Hadamard branches have inner dimension `r`, `(lohaDeltaW B₁ A₁ B₂ A₂).rank` is at
most `(Fintype.card r) ^ 2`. -/
theorem rank_lohaDeltaW_same_le {m n r : Type*} [Fintype n] [Fintype r]
    (B₁ : Matrix m r ℝ) (A₁ : Matrix r n ℝ)
    (B₂ : Matrix m r ℝ) (A₂ : Matrix r n ℝ) :
    (lohaDeltaW B₁ A₁ B₂ A₂).rank ≤ (Fintype.card r) ^ 2 := by
  rw [sq]
  exact rank_lohaDeltaW_le B₁ A₁ B₂ A₂

/-- Tightness of the LoHA rank bound: for every per-branch rank `r_bar : ℕ`, there exist factors
`B₁, B₂ : Matrix (Fin r_bar × Fin r_bar) (Fin r_bar) ℝ` and
`A₁, A₂ : Matrix (Fin r_bar) (Fin r_bar × Fin r_bar) ℝ` whose LoHA update equals the identity
matrix and achieves the maximum rank `r_bar ^ 2`. -/
theorem exists_lohaDeltaW_rank_eq_sq (r_bar : ℕ) :
    ∃ (B₁ B₂ : Matrix (Fin r_bar × Fin r_bar) (Fin r_bar) ℝ)
      (A₁ A₂ : Matrix (Fin r_bar) (Fin r_bar × Fin r_bar) ℝ),
      lohaDeltaW B₁ A₁ B₂ A₂ = 1 ∧ (lohaDeltaW B₁ A₁ B₂ A₂).rank = r_bar ^ 2 := by
  let B₁ : Matrix (Fin r_bar × Fin r_bar) (Fin r_bar) ℝ :=
    Matrix.of fun i k ↦ if i.1 = k then 1 else 0
  let A₁ : Matrix (Fin r_bar) (Fin r_bar × Fin r_bar) ℝ :=
    Matrix.of fun k j ↦ if k = j.1 then 1 else 0
  let B₂ : Matrix (Fin r_bar × Fin r_bar) (Fin r_bar) ℝ :=
    Matrix.of fun i k ↦ if i.2 = k then 1 else 0
  let A₂ : Matrix (Fin r_bar) (Fin r_bar × Fin r_bar) ℝ :=
    Matrix.of fun k j ↦ if k = j.2 then 1 else 0
  have h1 : lohaDeltaW B₁ A₁ B₂ A₂ = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [B₁, A₁, B₂, A₂, Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  refine ⟨B₁, B₂, A₁, A₂, h1, ?_⟩
  rw [h1, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, sq]

/-- Number of trainable scalar parameters `2 * (m + n) * r_bar` in a symmetric LoHA adapter with
per-branch rank `r_bar`. -/
def lohaParamCount (m n r_bar : ℕ) : ℕ :=
  2 * (m + n) * r_bar

/-- Evaluation of `lohaParamCount m n r_bar`. -/
@[simp, grind =]
theorem lohaParamCount_apply (m n r_bar : ℕ) :
    lohaParamCount m n r_bar = 2 * (m + n) * r_bar := by rfl

/-- Parameter-matched comparison between LoHA (with per-branch rank `r_bar`) and LoRA (with rank
`r = 2 * r_bar`): both require the exact same `(m + n) * r` parameters, LoHA's rank upper bound
satisfies `4 * r_bar ^ 2 = r ^ 2`, and whenever `2 < r_bar` (equivalently `4 < r`), `r < r_bar ^ 2`
so LoHA attains strictly higher ranks than LoRA. -/
theorem loha_param_and_rank_comparison (m n r r_bar : ℕ) (hr : r = 2 * r_bar)
    (hbar : 2 < r_bar) :
    lohaParamCount m n r_bar = loraParamCount m n r ∧
      4 < r ∧ r < r_bar ^ 2 ∧ 4 * r_bar ^ 2 = r ^ 2 := by
  subst hr
  exact ⟨by simp; ring, by omega, by nlinarith, by ring⟩

/-- Strict-subset expressivity witness for LoHA (Section 7 Warranty, lines 1458–1459): for every
`r_bar ≥ 2`, there exists an `N × N` real matrix `ΔW` (`N = 2 * (r_bar ^ 2 - r_bar + 1)`) of rank
`r_bar ^ 2 - r_bar + 2 ≤ r_bar ^ 2` that cannot be realized as `lohaDeltaW B₁ A₁ B₂ A₂` for any
rank-`r_bar` LoHA factors. -/
theorem exists_rank_le_sq_not_lohaDeltaW {r_bar : ℕ} (hr : 2 ≤ r_bar) :
    let N := 2 * (r_bar ^ 2 - r_bar + 1)
    ∃ ΔW : Matrix (Fin N) (Fin N) ℝ,
      ΔW.rank = r_bar ^ 2 - r_bar + 2 ∧ ΔW.rank ≤ r_bar ^ 2 ∧
      ∀ (B₁ B₂ : Matrix (Fin N) (Fin r_bar) ℝ) (A₁ A₂ : Matrix (Fin r_bar) (Fin N) ℝ),
        lohaDeltaW B₁ A₁ B₂ A₂ ≠ ΔW := by
  obtain ⟨ΔW, hrk, hle, _, hno⟩ := exists_rank_le_sq_not_hadamard_decomp hr
  exact ⟨ΔW, hrk, hle, fun B₁ B₂ A₁ A₂ ↦ hno B₁ B₂ A₁ A₂⟩

/-- Parameter-matched `r = 4`, `r_bar = 2` strict-subset witness: rank-`4` LoRA represents every
matrix of rank at most `4`, whereas there exists a `6 × 6` real matrix of rank `4` outside the
image of `lohaDeltaW` with per-branch rank `r_bar = 2`. -/
theorem exists_rank_le_four_not_lohaDeltaW :
    ∃ ΔW : Matrix (Fin 6) (Fin 6) ℝ,
      ΔW.rank = 4 ∧
      (∃ (B : Matrix (Fin 6) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 6) ℝ), loraDeltaW B A = ΔW) ∧
      ∀ (B₁ B₂ : Matrix (Fin 6) (Fin 2) ℝ) (A₁ A₂ : Matrix (Fin 2) (Fin 6) ℝ),
        lohaDeltaW B₁ A₁ B₂ A₂ ≠ ΔW := by
  obtain ⟨ΔW, hrk, _, hno⟩ := exists_rank_le_sq_not_lohaDeltaW (r_bar := 2) le_rfl
  exact ⟨ΔW, hrk, exists_loraDeltaW_eq_of_rank_le (by omega), hno⟩

/-! ### 3. Low-Rank Adaptation with Kronecker Product (LoKr) -/

/-- The LoKr weight update `ΔW = A ⊗ₖ B : Matrix (m₁ × m₂) (n₁ × n₂) ℝ` formed as the Kronecker
product of two smaller matrices `A : Matrix m₁ n₁ ℝ` and `B : Matrix m₂ n₂ ℝ`. -/
def lokrDeltaW {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) : Matrix (m₁ × m₂) (n₁ × n₂) ℝ :=
  A ⊗ₖ B

/-- Definitional expansion of `lokrDeltaW`. -/
theorem lokrDeltaW_def {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    lokrDeltaW A B = A ⊗ₖ B := by rfl

/-- Entrywise evaluation of `lokrDeltaW A B`. -/
@[simp, grind =]
theorem lokrDeltaW_apply {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) (i : m₁ × m₂) (j : n₁ × n₂) :
    lokrDeltaW A B i j = A i.1 j.1 * B i.2 j.2 := by rfl

/-- Merged LoKr weight matrix `W + α • (A ⊗ₖ B)`. -/
def lokrMergedW {m₁ m₂ n₁ n₂ : Type*}
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) : Matrix (m₁ × m₂) (n₁ × n₂) ℝ :=
  W + α • lokrDeltaW A B

/-- Definitional expansion of `lokrMergedW`. -/
theorem lokrMergedW_def {m₁ m₂ n₁ n₂ : Type*}
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    lokrMergedW W α A B = W + α • lokrDeltaW A B := by rfl

/-- Unmerged LoKr forward pass `o = W *ᵥ x + b + α • ((A ⊗ₖ B) *ᵥ x)`. -/
def lokrForward {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) (x : n₁ × n₂ → ℝ) : m₁ × m₂ → ℝ :=
  W *ᵥ x + b + α • ((A ⊗ₖ B) *ᵥ x)

/-- Definitional expansion of `lokrForward`. -/
theorem lokrForward_def {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) (x : n₁ × n₂ → ℝ) :
    lokrForward W b α A B x = W *ᵥ x + b + α • ((A ⊗ₖ B) *ᵥ x) := by rfl

/-- Zero-inference-latency weight merging for LoKr: `lokrMergedW W α A B *ᵥ x + b` equals
`lokrForward W b α A B x`. -/
theorem lokrMergedW_mulVec_add_eq_lokrForward {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) (x : n₁ × n₂ → ℝ) :
    lokrMergedW W α A B *ᵥ x + b = lokrForward W b α A B x := by
  rw [lokrMergedW_def, lokrForward_def, lokrDeltaW_def, add_mulVec, smul_mulVec, add_right_comm]

/-- Factored LoKr weight update `ΔW = A ⊗ₖ (C * D)` in which the second Kronecker factor is further
decomposed into low-rank matrices `C : Matrix m₂ k ℝ` and `D : Matrix k n₂ ℝ`. -/
def lokrFactoredDeltaW {m₁ m₂ n₁ n₂ k : Type*} [Fintype k]
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) :
    Matrix (m₁ × m₂) (n₁ × n₂) ℝ :=
  A ⊗ₖ (C * D)

/-- Definitional expansion of `lokrFactoredDeltaW`. -/
theorem lokrFactoredDeltaW_def {m₁ m₂ n₁ n₂ k : Type*} [Fintype k]
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) :
    lokrFactoredDeltaW A C D = A ⊗ₖ (C * D) := by rfl

/-- Merged weight matrix `W + α • (A ⊗ₖ (C * D))` for factored LoKr. -/
def lokrFactoredMergedW {m₁ m₂ n₁ n₂ k : Type*} [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) :
    Matrix (m₁ × m₂) (n₁ × n₂) ℝ :=
  W + α • lokrFactoredDeltaW A C D

/-- Definitional expansion of `lokrFactoredMergedW`. -/
theorem lokrFactoredMergedW_def {m₁ m₂ n₁ n₂ k : Type*} [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) :
    lokrFactoredMergedW W α A C D = W + α • lokrFactoredDeltaW A C D := by rfl

/-- Unmerged forward pass for factored LoKr, applying `D` then `C` on each slice `j₁ : n₁` before
contracting with `A` rather than materializing `C * D` or `A ⊗ₖ (C * D)`. -/
def lokrFactoredForward {m₁ m₂ n₁ n₂ k : Type*} [Fintype n₁] [Fintype n₂] [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) (x : n₁ × n₂ → ℝ) :
    m₁ × m₂ → ℝ :=
  W *ᵥ x + b + α • fun i ↦ ∑ j₁ : n₁, A i.1 j₁ * (C *ᵥ (D *ᵥ fun j₂ ↦ x (j₁, j₂))) i.2

/-- Definitional expansion of `lokrFactoredForward`. -/
theorem lokrFactoredForward_def {m₁ m₂ n₁ n₂ k : Type*} [Fintype n₁] [Fintype n₂] [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) (x : n₁ × n₂ → ℝ) :
    lokrFactoredForward W b α A C D x =
      W *ᵥ x + b + α • fun i ↦ ∑ j₁ : n₁, A i.1 j₁ * (C *ᵥ (D *ᵥ fun j₂ ↦ x (j₁, j₂))) i.2 := by
  rfl

/-- Slicewise evaluation of `lokrFactoredDeltaW A C D *ᵥ x` via sequential multiplication by `D`
and `C`. -/
theorem lokrFactoredDeltaW_mulVec_apply {m₁ m₂ n₁ n₂ k : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k]
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) (x : n₁ × n₂ → ℝ)
    (i : m₁ × m₂) :
    (lokrFactoredDeltaW A C D *ᵥ x) i =
      ∑ j₁ : n₁, A i.1 j₁ * (C *ᵥ (D *ᵥ fun j₂ ↦ x (j₁, j₂))) i.2 := by
  rw [lokrFactoredDeltaW_def]
  have hslice : (∑ j₁ : n₁, A i.1 j₁ * (C *ᵥ (D *ᵥ fun j₂ ↦ x (j₁, j₂))) i.2) =
      ∑ j₁ : n₁, A i.1 j₁ * ((C * D) *ᵥ fun j₂ ↦ x (j₁, j₂)) i.2 :=
    Finset.sum_congr rfl fun j₁ _ ↦ by rw [mulVec_mulVec]
  rw [hslice]
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j₂ _ ↦ mul_assoc (A i.1 j₁) ((C * D) i.2 j₂) (x (j₁, j₂))

/-- Zero-inference-latency weight merging for factored LoKr: evaluating the merged matrix
`lokrFactoredMergedW W α A C D` agrees with `lokrFactoredForward W b α A C D x`. -/
theorem lokrFactoredMergedW_mulVec_add_eq_lokrFactoredForward {m₁ m₂ n₁ n₂ k : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) (x : n₁ × n₂ → ℝ) :
    lokrFactoredMergedW W α A C D *ᵥ x + b = lokrFactoredForward W b α A C D x := by
  ext i
  simp [lokrFactoredMergedW_def, lokrFactoredForward_def, add_mulVec, smul_mulVec,
    lokrFactoredDeltaW_mulVec_apply, add_right_comm]

/-- On a pure vector Kronecker input `vecKronecker x₁ x₂`, `lokrFactoredForward` factors directly
into `vecKronecker (A *ᵥ x₁) (C *ᵥ (D *ᵥ x₂))`. -/
theorem lokrFactoredForward_vecKronecker {m₁ m₂ n₁ n₂ k : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k]
    (W : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (b : m₁ × m₂ → ℝ) (α : ℝ)
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) :
    lokrFactoredForward W b α A C D (vecKronecker x₁ x₂) =
      W *ᵥ vecKronecker x₁ x₂ + b + α • vecKronecker (A *ᵥ x₁) (C *ᵥ (D *ᵥ x₂)) := by
  rw [← lokrFactoredMergedW_mulVec_add_eq_lokrFactoredForward, lokrFactoredMergedW_def,
    lokrFactoredDeltaW_def, add_mulVec, smul_mulVec, kronecker_mulVec_vecKronecker, mulVec_mulVec,
    add_right_comm]

/-- Exact rank multiplicativity for LoKr: `(lokrDeltaW A B).rank = A.rank * B.rank`. -/
theorem rank_lokrDeltaW_eq {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    (lokrDeltaW A B).rank = A.rank * B.rank := by
  rw [lokrDeltaW_def]
  exact Matrix.rank_kronecker A B

/-- Rank upper bound for factored LoKr: `(lokrFactoredDeltaW A C D).rank ≤ A.rank * Fintype.card k`.
-/
theorem rank_lokrFactoredDeltaW_le {m₁ m₂ n₁ n₂ k : Type*} [Fintype n₁] [Fintype n₂] [Fintype k]
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ k ℝ) (D : Matrix k n₂ ℝ) :
    (lokrFactoredDeltaW A C D).rank ≤ A.rank * Fintype.card k := by
  rw [lokrFactoredDeltaW_def, Matrix.rank_kronecker]
  have hCD := rank_loraDeltaW_le C D
  rw [loraDeltaW_def] at hCD
  exact Nat.mul_le_mul_left A.rank hCD

/-! ### 4. Low-Rank Adaptation with Khatri–Rao Product (LoKH), Attention, and Partitioning -/

/-- Row reindexing preserves `matrixKruskalRank` over any field. -/
private theorem matrixKruskalRank_reindex_left {m₁ m₂ n K : Type*} [Field K] [Fintype n]
    (e : m₁ ≃ m₂) (M : Matrix m₁ n K) :
    matrixKruskalRank (Matrix.reindex e (Equiv.refl n) M) = matrixKruskalRank M := by
  have hcol : (Matrix.reindex e (Equiv.refl n) M).col =
      (LinearEquiv.funCongrLeft K K e.symm).toLinearMap ∘ M.col := by
    ext j i; rfl
  rw [matrixKruskalRank_def, matrixKruskalRank_def, hcol]
  exact Module.kruskalRank_comp_of_injective (LinearEquiv.funCongrLeft K K e.symm).injective M.col

/-- Subadditivity of matrix rank across finite sums over a field. -/
private theorem rank_finset_sum_le {α m n K : Type*} [Field K] [Fintype n]
    (s : Finset α) (f : α → Matrix m n K) :
    (∑ a ∈ s, f a).rank ≤ ∑ a ∈ s, (f a).rank := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Four-factor LoKH weight update `ΔW = ((A ⊙ B) ⊙ C) ⊙ D` via iterated column-wise Khatri–Rao
products (`Matrix.khatriRao`). -/
def lokhDeltaW4 {m₁ m₂ m₃ m₄ n : Type*}
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ) :
    Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ :=
  ((A.khatriRao B).khatriRao C).khatriRao D

/-- Definitional expansion of `lokhDeltaW4`. -/
theorem lokhDeltaW4_def {m₁ m₂ m₃ m₄ n : Type*}
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ) :
    lokhDeltaW4 A B C D = ((A.khatriRao B).khatriRao C).khatriRao D := by rfl

/-- Entrywise evaluation of `lokhDeltaW4 A B C D`. -/
@[simp, grind =]
theorem lokhDeltaW4_apply {m₁ m₂ m₃ m₄ n : Type*}
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ)
    (idx : ((m₁ × m₂) × m₃) × m₄) (j : n) :
    lokhDeltaW4 A B C D idx j =
      A idx.1.1.1 j * B idx.1.1.2 j * C idx.1.2 j * D idx.2 j := by
  rw [lokhDeltaW4_def, Matrix.khatriRao_apply, Matrix.khatriRao_apply, Matrix.khatriRao_apply]

/-- Merged four-factor LoKH weight matrix `W + α • lokhDeltaW4 A B C D`. -/
def lokhMergedW4 {m₁ m₂ m₃ m₄ n : Type*}
    (W : Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ) (α : ℝ)
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ) :
    Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ :=
  W + α • lokhDeltaW4 A B C D

/-- Definitional expansion of `lokhMergedW4`. -/
theorem lokhMergedW4_def {m₁ m₂ m₃ m₄ n : Type*}
    (W : Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ) (α : ℝ)
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ) :
    lokhMergedW4 W α A B C D = W + α • lokhDeltaW4 A B C D := by rfl

/-- Unmerged four-factor LoKH forward pass `o = W *ᵥ x + b + α • (lokhDeltaW4 A B C D *ᵥ x)`. -/
def lokhForward4 {m₁ m₂ m₃ m₄ n : Type*} [Fintype n]
    (W : Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ) (b : ((m₁ × m₂) × m₃) × m₄ → ℝ) (α : ℝ)
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ)
    (x : n → ℝ) : ((m₁ × m₂) × m₃) × m₄ → ℝ :=
  W *ᵥ x + b + α • (lokhDeltaW4 A B C D *ᵥ x)

/-- Definitional expansion of `lokhForward4`. -/
theorem lokhForward4_def {m₁ m₂ m₃ m₄ n : Type*} [Fintype n]
    (W : Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ) (b : ((m₁ × m₂) × m₃) × m₄ → ℝ) (α : ℝ)
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ)
    (x : n → ℝ) :
    lokhForward4 W b α A B C D x = W *ᵥ x + b + α • (lokhDeltaW4 A B C D *ᵥ x) := by rfl

/-- Zero-inference-latency weight merging for four-factor LoKH:
`lokhMergedW4 W α A B C D *ᵥ x + b = lokhForward4 W b α A B C D x`. -/
theorem lokhMergedW4_mulVec_add_eq_lokhForward4 {m₁ m₂ m₃ m₄ n : Type*} [Fintype n]
    (W : Matrix (((m₁ × m₂) × m₃) × m₄) n ℝ) (b : ((m₁ × m₂) × m₃) × m₄ → ℝ) (α : ℝ)
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) (D : Matrix m₄ n ℝ)
    (x : n → ℝ) :
    lokhMergedW4 W α A B C D *ᵥ x + b = lokhForward4 W b α A B C D x := by
  rw [lokhMergedW4_def, lokhForward4_def, add_mulVec, smul_mulVec, add_right_comm]

/-- Kruskal-rank lower bound for four-factor LoKH: when each factor `A, B, C, D` has Kruskal rank
at least `1` (no zero columns),
`min (matrixKruskalRank A + matrixKruskalRank B + matrixKruskalRank C + matrixKruskalRank D - 3)
  (Fintype.card n) ≤ matrixKruskalRank (lokhDeltaW4 A B C D)`. -/
theorem min_four_factor_le_matrixKruskalRank_lokhDeltaW4 {m₁ m₂ m₃ m₄ n : Type*}
    [Finite m₂] [Finite m₃] [Finite m₄] [Fintype n]
    {A : Matrix m₁ n ℝ} {B : Matrix m₂ n ℝ} {C : Matrix m₃ n ℝ} {D : Matrix m₄ n ℝ}
    (hA : 1 ≤ matrixKruskalRank A) (hB : 1 ≤ matrixKruskalRank B)
    (hC : 1 ≤ matrixKruskalRank C) (hD : 1 ≤ matrixKruskalRank D) :
    min (matrixKruskalRank A + matrixKruskalRank B +
          matrixKruskalRank C + matrixKruskalRank D - 3) (Fintype.card n) ≤
      matrixKruskalRank (lokhDeltaW4 A B C D) := by
  have hcard : 1 ≤ Fintype.card n := hA.trans (matrixKruskalRank_le_card A)
  have hAB := min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le hA hB
  have hAB1 : 1 ≤ matrixKruskalRank (A.khatriRao B) := by omega
  have hABC := min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le hAB1 hC
  have hABC1 : 1 ≤ matrixKruskalRank ((A.khatriRao B).khatriRao C) := by omega
  have hABCD := min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le hABC1 hD
  rw [lokhDeltaW4_def]
  omega

/-- Matrix-rank lower bound for four-factor LoKH: when `1 ≤ r_bar` and each factor `A, B, C, D` has
Kruskal rank at least `r_bar`, `min (4 * r_bar - 3) (Fintype.card n) ≤ (lokhDeltaW4 A B C D).rank`.
-/
theorem min_four_mul_sub_three_le_rank_lokhDeltaW4 {m₁ m₂ m₃ m₄ n : Type*}
    [Finite m₂] [Finite m₃] [Finite m₄] [Fintype n]
    {A : Matrix m₁ n ℝ} {B : Matrix m₂ n ℝ} {C : Matrix m₃ n ℝ} {D : Matrix m₄ n ℝ}
    {r_bar : ℕ} (hr : 1 ≤ r_bar)
    (hA : r_bar ≤ matrixKruskalRank A) (hB : r_bar ≤ matrixKruskalRank B)
    (hC : r_bar ≤ matrixKruskalRank C) (hD : r_bar ≤ matrixKruskalRank D) :
    min (4 * r_bar - 3) (Fintype.card n) ≤ (lokhDeltaW4 A B C D).rank := by
  have hkr := min_four_factor_le_matrixKruskalRank_lokhDeltaW4
    (hr.trans hA) (hr.trans hB) (hr.trans hC) (hr.trans hD)
  have hle := matrixKruskalRank_le_rank (lokhDeltaW4 A B C D)
  omega

/-- Merged weight matrix `W + α • Matrix.piKhatriRao F` for a general cascaded Khatri–Rao LoKH
adapter with factor family `F : ∀ t : ι, Matrix (α_row t) n ℝ`. -/
def piLokhMergedW {ι n : Type*} [Fintype ι] {α_row : ι → Type*}
    (W : Matrix (∀ t : ι, α_row t) n ℝ) (α : ℝ)
    (F : ∀ t : ι, Matrix (α_row t) n ℝ) : Matrix (∀ t : ι, α_row t) n ℝ :=
  W + α • Matrix.piKhatriRao F

/-- Definitional expansion of `piLokhMergedW`. -/
theorem piLokhMergedW_def {ι n : Type*} [Fintype ι] {α_row : ι → Type*}
    (W : Matrix (∀ t : ι, α_row t) n ℝ) (α : ℝ)
    (F : ∀ t : ι, Matrix (α_row t) n ℝ) :
    piLokhMergedW W α F = W + α • Matrix.piKhatriRao F := by rfl

/-- Unmerged forward pass `W *ᵥ x + b + α • (Matrix.piKhatriRao F *ᵥ x)` for a general cascaded
Khatri–Rao LoKH adapter. -/
def piLokhForward {ι n : Type*} [Fintype ι] [Fintype n] {α_row : ι → Type*}
    (W : Matrix (∀ t : ι, α_row t) n ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ t : ι, Matrix (α_row t) n ℝ) (x : n → ℝ) : (∀ t : ι, α_row t) → ℝ :=
  W *ᵥ x + b + α • (Matrix.piKhatriRao F *ᵥ x)

/-- Definitional expansion of `piLokhForward`. -/
theorem piLokhForward_def {ι n : Type*} [Fintype ι] [Fintype n] {α_row : ι → Type*}
    (W : Matrix (∀ t : ι, α_row t) n ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ t : ι, Matrix (α_row t) n ℝ) (x : n → ℝ) :
    piLokhForward W b α F x = W *ᵥ x + b + α • (Matrix.piKhatriRao F *ᵥ x) := by rfl

/-- Zero-inference-latency weight merging for general cascaded LoKH:
`piLokhMergedW W α F *ᵥ x + b = piLokhForward W b α F x`. -/
theorem piLokhMergedW_mulVec_add_eq_piLokhForward {ι n : Type*} [Fintype ι] [Fintype n]
    {α_row : ι → Type*}
    (W : Matrix (∀ t : ι, α_row t) n ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ t : ι, Matrix (α_row t) n ℝ) (x : n → ℝ) :
    piLokhMergedW W α F *ᵥ x + b = piLokhForward W b α F x := by
  rw [piLokhMergedW_def, piLokhForward_def, add_mulVec, smul_mulVec, add_right_comm]

/-- **Kruskal-rank lower bound for `(d + 1)`-factor cascaded Khatri–Rao products**: over any field
`K`, for a family `F : ∀ t : Fin (d + 1), Matrix (α t) n K` whose factors all have Kruskal rank at
least `1` (no zero columns),
`min ((∑ t : Fin (d + 1), matrixKruskalRank (F t)) - d) (Fintype.card n) ≤
  matrixKruskalRank (Matrix.piKhatriRao F)`. -/
theorem min_sum_sub_le_matrixKruskalRank_piKhatriRao {n K : Type*} [Field K] [Fintype n] :
    ∀ {d : ℕ} {α : Fin (d + 1) → Type*} [∀ t, Finite (α t)]
      {F : ∀ t : Fin (d + 1), Matrix (α t) n K},
      (∀ t : Fin (d + 1), 1 ≤ matrixKruskalRank (F t)) →
      min ((∑ t : Fin (d + 1), matrixKruskalRank (F t)) - d) (Fintype.card n) ≤
        matrixKruskalRank (Matrix.piKhatriRao F)
  | 0, α, _, F, _ => by
      let e₀ : α 0 ≃ (∀ t : Fin 1, α t) :=
        { toFun := fun a t ↦ Subsingleton.elim 0 t ▸ a
          invFun := fun idx ↦ idx 0
          left_inv := fun _ ↦ rfl
          right_inv := fun idx ↦ funext fun t ↦ by cases Fin.eq_zero t; rfl }
      have hre : Matrix.reindex e₀ (Equiv.refl n) (F 0) = Matrix.piKhatriRao F := by
        ext idx c
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          Matrix.piKhatriRao_apply, Fin.prod_univ_one]
        rfl
      rw [← hre, matrixKruskalRank_reindex_left, Fin.sum_univ_one, Nat.sub_zero,
        min_eq_left (matrixKruskalRank_le_card (F 0))]
  | d + 1, α, _, F, hF => by
      let F' : ∀ t : Fin (d + 1), Matrix (α t.succ) n K := fun t ↦ F t.succ
      have hk0 : 1 ≤ matrixKruskalRank (F 0) := hF 0
      have hIH : min ((∑ t : Fin (d + 1), matrixKruskalRank (F' t)) - d) (Fintype.card n) ≤
          matrixKruskalRank (Matrix.piKhatriRao F') :=
        min_sum_sub_le_matrixKruskalRank_piKhatriRao (F := F') (fun t ↦ hF t.succ)
      have hcard : 1 ≤ Fintype.card n := hk0.trans (matrixKruskalRank_le_card (F 0))
      have hsum_ge : d + 1 ≤ ∑ t : Fin (d + 1), matrixKruskalRank (F' t) := by
        calc d + 1 = ∑ _ : Fin (d + 1), 1 := by simp
          _ ≤ ∑ t : Fin (d + 1), matrixKruskalRank (F' t) :=
              Finset.sum_le_sum fun t _ ↦ hF t.succ
      have hF'1 : 1 ≤ matrixKruskalRank (Matrix.piKhatriRao F') := by omega
      have hstep := min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le hk0 hF'1
      let e : α 0 × (∀ t : Fin (d + 1), α t.succ) ≃ (∀ t : Fin (d + 2), α t) :=
        Fin.consEquiv α
      have hre : Matrix.reindex e (Equiv.refl n) ((F 0).khatriRao (Matrix.piKhatriRao F')) =
          Matrix.piKhatriRao F := by
        ext idx c
        symm
        rw [Matrix.piKhatriRao_apply, Fin.prod_univ_succ]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          Matrix.khatriRao_apply, Matrix.piKhatriRao_apply]
        rfl
      rw [← hre, matrixKruskalRank_reindex_left, Fin.sum_univ_succ]
      change min (matrixKruskalRank (F 0) +
          (∑ t : Fin (d + 1), matrixKruskalRank (F' t)) - (d + 1)) (Fintype.card n) ≤
        matrixKruskalRank ((F 0).khatriRao (Matrix.piKhatriRao F'))
      omega

/-- **Matrix-rank lower bound for `(d + 1)`-factor cascaded Khatri–Rao products**: when every factor
`F t` has Kruskal rank at least `1`,
`min ((∑ t : Fin (d + 1), matrixKruskalRank (F t)) - d) (Fintype.card n) ≤
  (Matrix.piKhatriRao F).rank`. -/
theorem min_sum_sub_le_rank_piKhatriRao {n K : Type*} [Field K] [Fintype n]
    {d : ℕ} {α : Fin (d + 1) → Type*} [∀ t, Finite (α t)]
    {F : ∀ t : Fin (d + 1), Matrix (α t) n K}
    (hF : ∀ t : Fin (d + 1), 1 ≤ matrixKruskalRank (F t)) :
    min ((∑ t : Fin (d + 1), matrixKruskalRank (F t)) - d) (Fintype.card n) ≤
      (Matrix.piKhatriRao F).rank :=
  (min_sum_sub_le_matrixKruskalRank_piKhatriRao hF).trans
    (matrixKruskalRank_le_rank (Matrix.piKhatriRao F))

/-- Uniform-rank specialization for `(d + 1)`-factor cascaded LoKH: if `1 ≤ r_bar` and each factor
`F t` has Kruskal rank at least `r_bar`, then
`min ((d + 1) * r_bar - d) (Fintype.card n) ≤ (Matrix.piKhatriRao F).rank`. -/
theorem min_mul_sub_le_rank_piKhatriRao {n K : Type*} [Field K] [Fintype n]
    {d r_bar : ℕ} {α : Fin (d + 1) → Type*} [∀ t, Finite (α t)]
    {F : ∀ t : Fin (d + 1), Matrix (α t) n K}
    (hr : 1 ≤ r_bar) (hF : ∀ t : Fin (d + 1), r_bar ≤ matrixKruskalRank (F t)) :
    min ((d + 1) * r_bar - d) (Fintype.card n) ≤ (Matrix.piKhatriRao F).rank := by
  have hsum : (d + 1) * r_bar ≤ ∑ t : Fin (d + 1), matrixKruskalRank (F t) := by
    calc (d + 1) * r_bar = ∑ _ : Fin (d + 1), r_bar := by simp
      _ ≤ ∑ t : Fin (d + 1), matrixKruskalRank (F t) := Finset.sum_le_sum fun t _ ↦ hF t
  have h := min_sum_sub_le_rank_piKhatriRao fun t ↦ hr.trans (hF t)
  omega

/-- Number of trainable scalar parameters `4 * r_bar * n` in a four-factor LoKH adapter for a
square `n × n` matrix with per-factor row count `r_bar`. -/
def lokh4ParamCount (n r_bar : ℕ) : ℕ :=
  4 * r_bar * n

/-- Evaluation of `lokh4ParamCount n r_bar`. -/
@[simp, grind =]
theorem lokh4ParamCount_apply (n r_bar : ℕ) :
    lokh4ParamCount n r_bar = 4 * r_bar * n := by rfl

/-- When `r = 2 * r_bar` and `3 < r` (equivalently `2 ≤ r_bar`), four-factor LoKH on an `n × n`
matrix uses the exact same `2 * n * r` parameters as LoRA while its guaranteed Kruskal-rank bound
`4 * r_bar - 3 = 2 * r - 3` strictly exceeds LoRA's rank cap `r`. -/
theorem lokh4_rank_gt_lora_of_three_lt (n r r_bar : ℕ) (hr : r = 2 * r_bar) (hgt : 3 < r) :
    lokh4ParamCount n r_bar = loraParamCount n n r ∧
      4 * r_bar - 3 = 2 * r - 3 ∧ r < 4 * r_bar - 3 := by
  subst hr
  exact ⟨by simp; ring, by omega, by omega⟩

/-- Complete parameter-matched rank hierarchy across LoRA (`r = 2 * r_bar`), four-factor LoKH
(`4 * r_bar - 3 = 2 * r - 3`), and LoHA (`r_bar ^ 2 = r ^ 2 / 4`) on an `n × n` matrix: all three
use the exact same parameter budget `4 * r_bar * n`, and for `6 < r` (equivalently `4 ≤ r_bar`),
`r < 2 * r - 3 ∧ 2 * r - 3 < r_bar ^ 2`. -/
theorem lokh4_param_and_rank_regime (n r r_bar : ℕ) (hr : r = 2 * r_bar) (hgt : 6 < r) :
    lokh4ParamCount n r_bar = loraParamCount n n r ∧
      lokh4ParamCount n r_bar = lohaParamCount n n r_bar ∧
      4 * r_bar - 3 = 2 * r - 3 ∧
      r < 2 * r - 3 ∧ 2 * r - 3 < r_bar ^ 2 := by
  subst hr
  have hbar : 4 ≤ r_bar := by omega
  have hsq : 4 * r_bar < r_bar ^ 2 + 3 := by nlinarith
  exact ⟨by simp; ring, by simp; ring, by omega, by omega, by omega⟩

/-- Row-wise softmax of a real matrix `M : Matrix m n ℝ` via `Finset.softmax`, normalizing each
row `i` by `∑ k : n, Real.exp (M i k)`. -/
noncomputable def rowSoftmax {m n : Type*} [Fintype n] (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (M i) j

/-- Definitional expansion of `rowSoftmax` in terms of `Finset.softmax`. -/
theorem rowSoftmax_def {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    rowSoftmax M = Matrix.of fun i j ↦ Finset.univ.softmax (M i) j := by rfl

/-- Entrywise evaluation of `rowSoftmax M`. -/
@[simp, grind =]
theorem rowSoftmax_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmax M i j = Real.exp (M i j) / ∑ k : n, Real.exp (M i k) := by
  rw [rowSoftmax_def, Matrix.of_apply, Finset.softmax_apply]

/-- Every entry of `rowSoftmax M` is nonnegative. -/
theorem rowSoftmax_nonneg {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ rowSoftmax M i j :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun k _ ↦ Real.exp_nonneg (M i k))

/-- On a nonempty column index type `n`, every entry of `rowSoftmax M` is strictly positive. -/
theorem rowSoftmax_pos {m n : Type*} [Fintype n] [Nonempty n]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    0 < rowSoftmax M i j :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (M i k)) Finset.univ_nonempty)

/-- On a nonempty column index type `n`, every row of `rowSoftmax M` sums to `1`. -/
theorem sum_rowSoftmax {m n : Type*} [Fintype n] [Nonempty n] (M : Matrix m n ℝ) (i : m) :
    ∑ j : n, rowSoftmax M i j = 1 := by
  simp only [rowSoftmax_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun k _ ↦ Real.exp_pos (M i k)) Finset.univ_nonempty))

/-- Every entry of `rowSoftmax M` is at most `1`. -/
theorem rowSoftmax_le_one {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmax M i j ≤ 1 := by
  have : Nonempty n := ⟨j⟩
  calc rowSoftmax M i j
      ≤ ∑ k : n, rowSoftmax M i k :=
        Finset.single_le_sum (fun k _ ↦ rowSoftmax_nonneg M i k) (Finset.mem_univ j)
    _ = 1 := sum_rowSoftmax M i

/-- Transformer scaled dot-product attention `softmax((Qᵀ * K) / √d_k) * Vᵀ : Matrix n ν ℝ` for
query and key matrices `Q, K : Matrix κ n ℝ` (feature dimension `κ`, sequence length `n`), value
matrix `V : Matrix ν n ℝ` (value dimension `ν`, sequence length `n`), and scaling parameter
`d_k : ℝ`. -/
noncomputable def scaledDotProductAttention {κ ν n : Type*} [Fintype κ] [Fintype n]
    (d_k : ℝ) (Q K : Matrix κ n ℝ) (V : Matrix ν n ℝ) : Matrix n ν ℝ :=
  rowSoftmax ((Real.sqrt d_k)⁻¹ • (Qᵀ * K)) * Vᵀ

/-- Definitional expansion of `scaledDotProductAttention`. -/
theorem scaledDotProductAttention_def {κ ν n : Type*} [Fintype κ] [Fintype n]
    (d_k : ℝ) (Q K : Matrix κ n ℝ) (V : Matrix ν n ℝ) :
    scaledDotProductAttention d_k Q K V =
      rowSoftmax ((Real.sqrt d_k)⁻¹ • (Qᵀ * K)) * Vᵀ := by rfl

/-- On `Fin`-indexed query, key, and value matrices, `scaledDotProductAttention (d_k : ℝ) Q K V`
agrees entrywise with `NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n n)` applied
to the transposed token-row matrices `Qᵀ`, `Kᵀ`, and `Vᵀ`. -/
theorem scaledDotProductAttention_eq_neuralNetwork {d_k d_v n : ℕ}
    (Q K : Matrix (Fin d_k) (Fin n) ℝ) (V : Matrix (Fin d_v) (Fin n) ℝ) :
    scaledDotProductAttention (d_k : ℝ) Q K V =
      Matrix.of (NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n n)
        Qᵀ Kᵀ Vᵀ) := by
  refine Matrix.ext fun i a ↦ ?_
  have hrhs := NeuralNetwork.scaledDotProductAttention_eq_sum_univ
    (NeuralNetwork.fullMask n n) Qᵀ Kᵀ Vᵀ i a
  have hw (j : Fin n) := NeuralNetwork.attentionWeights_of_mem
    (NeuralNetwork.fullMask n n) Qᵀ Kᵀ i (NeuralNetwork.mem_fullMask i j)
  rw [scaledDotProductAttention_def, Matrix.mul_apply, Matrix.of_apply, hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [rowSoftmax_apply, hw j, NeuralNetwork.fullMask_def, Finset.softmax_apply]
  have hscore : ∀ r : Fin n,
      ((Real.sqrt (d_k : ℝ))⁻¹ • (Qᵀ * K)) i r =
        NeuralNetwork.attentionScore d_k (Qᵀ i) (Kᵀ r) :=
    fun r ↦ by
      rw [NeuralNetwork.attentionScore_def, div_eq_inv_mul]
      simp [Matrix.mul_apply]
  simp only [hscore]

/-- Token-wise Khatri–Rao alignment in attention inner products: for four-factor LoKH query and key
matrices `Q = lokhDeltaW4 A₁ B₁ C₁ D₁` and `K = lokhDeltaW4 A₂ B₂ C₂ D₂`, the cross-Gram matrix
`Qᵀ * K` factors as the Hadamard product of per-factor token-similarity matrices. -/
theorem transpose_lokhDeltaW4_mul_lokhDeltaW4 {m₁ m₂ m₃ m₄ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype m₄]
    (A₁ : Matrix m₁ n₁ ℝ) (B₁ : Matrix m₂ n₁ ℝ) (C₁ : Matrix m₃ n₁ ℝ) (D₁ : Matrix m₄ n₁ ℝ)
    (A₂ : Matrix m₁ n₂ ℝ) (B₂ : Matrix m₂ n₂ ℝ) (C₂ : Matrix m₃ n₂ ℝ) (D₂ : Matrix m₄ n₂ ℝ) :
    (lokhDeltaW4 A₁ B₁ C₁ D₁)ᵀ * lokhDeltaW4 A₂ B₂ C₂ D₂ =
      (((A₁ᵀ * A₂) ⊙ (B₁ᵀ * B₂)) ⊙ (C₁ᵀ * C₂)) ⊙ (D₁ᵀ * D₂) := by
  rw [lokhDeltaW4_def, lokhDeltaW4_def, transpose_khatriRao_mul_khatriRao,
    transpose_khatriRao_mul_khatriRao, transpose_khatriRao_mul_khatriRao]

/-- Partition-wise LoKH weight update `partitionLokhDeltaW A B = partitionKhatriRao A B`, dividing
the token/patch columns into blocks `r : ρ` with local Kronecker structure `A r ⊗ₖ B r`. -/
def partitionLokhDeltaW {ρ ι μ : Type*} {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ) :
    Matrix (ι × μ) (Σ r : ρ, M r × N r) ℝ :=
  partitionKhatriRao A B

/-- Definitional expansion of `partitionLokhDeltaW`. -/
theorem partitionLokhDeltaW_def {ρ ι μ : Type*} {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ) :
    partitionLokhDeltaW A B = partitionKhatriRao A B := by rfl

/-- Merged weight matrix `W + α • partitionLokhDeltaW A B` for partition-wise LoKH. -/
def partitionLokhMergedW {ρ ι μ : Type*} {M N : ρ → Type*}
    (W : Matrix (ι × μ) (Σ r : ρ, M r × N r) ℝ) (α : ℝ)
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ) :
    Matrix (ι × μ) (Σ r : ρ, M r × N r) ℝ :=
  W + α • partitionLokhDeltaW A B

/-- Unmerged forward pass for partition-wise LoKH. -/
def partitionLokhForward {ρ ι μ : Type*} [Fintype ρ] {M N : ρ → Type*}
    [∀ r, Fintype (M r)] [∀ r, Fintype (N r)]
    (W : Matrix (ι × μ) (Σ r : ρ, M r × N r) ℝ) (b : ι × μ → ℝ) (α : ℝ)
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ)
    (x : (Σ r : ρ, M r × N r) → ℝ) : ι × μ → ℝ :=
  W *ᵥ x + b + α • (partitionLokhDeltaW A B *ᵥ x)

/-- Zero-inference-latency weight merging for partition-wise LoKH. -/
theorem partitionLokhMergedW_mulVec_add_eq_partitionLokhForward {ρ ι μ : Type*} [Fintype ρ]
    {M N : ρ → Type*} [∀ r, Fintype (M r)] [∀ r, Fintype (N r)]
    (W : Matrix (ι × μ) (Σ r : ρ, M r × N r) ℝ) (b : ι × μ → ℝ) (α : ℝ)
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ)
    (x : (Σ r : ρ, M r × N r) → ℝ) :
    partitionLokhMergedW W α A B *ᵥ x + b = partitionLokhForward W b α A B x := by
  simp only [partitionLokhMergedW, partitionLokhForward, add_mulVec, smul_mulVec, add_right_comm]

/-- Each token block `r : ρ` contributes at least `(A r).rank * (B r).rank` to the rank of
`partitionLokhDeltaW A B`. -/
theorem rank_block_le_rank_partitionLokhDeltaW {ρ ι μ : Type*} [Fintype ρ]
    {M N : ρ → Type*} [∀ r, Fintype (M r)] [∀ r, Fintype (N r)]
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ) (r : ρ) :
    (A r).rank * (B r).rank ≤ (partitionLokhDeltaW A B).rank := by
  rw [← Matrix.rank_kronecker (A r) (B r), ← partitionKhatriRao_submatrix_block A B r,
    ← partitionLokhDeltaW_def]
  exact Matrix.rank_submatrix_le (partitionLokhDeltaW A B) id (Sigma.mk r)

/-- The rank of `partitionLokhDeltaW A B` is bounded above by `∑ r : ρ, (A r).rank * (B r).rank`. -/
theorem rank_partitionLokhDeltaW_le_sum {ρ ι μ : Type*} [Fintype ρ]
    {M N : ρ → Type*} [∀ r, Fintype (M r)] [∀ r, Fintype (N r)]
    (A : ∀ r, Matrix ι (M r) ℝ) (B : ∀ r, Matrix μ (N r) ℝ) :
    (partitionLokhDeltaW A B).rank ≤ ∑ r : ρ, (A r).rank * (B r).rank := by
  classical
  let P : ∀ r : ρ, Matrix (M r × N r) (Σ s : ρ, M s × N s) ℝ := fun r ↦
    Matrix.of fun mn smn ↦ if h : smn.1 = r then (if mn = h ▸ smn.2 then 1 else 0) else 0
  have hsum : partitionLokhDeltaW A B = ∑ r : ρ, (A r ⊗ₖ B r) * P r := by
    ext im ⟨r₀, mn₀⟩
    simp [partitionLokhDeltaW_def, P, Matrix.sum_apply, Matrix.mul_apply]
  rw [hsum]
  refine (rank_finset_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← Matrix.rank_kronecker (A r) (B r)]
  exact Matrix.rank_mul_le_left (A r ⊗ₖ B r) (P r)

/-- Shifted-window Hadamard-combined partition-wise LoKH weight update: combines two partition-wise
Khatri–Rao decompositions along two (possibly shifted) token-block partitions
`e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n` and `e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n` via the Hadamard product
`⊙`. -/
def hadamardPartitionLokhDeltaW {ρ₁ ρ₂ ι μ n : Type*}
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ) :
    Matrix (ι × μ) n ℝ :=
  Matrix.reindex (Equiv.refl (ι × μ)) e₁ (partitionKhatriRao A₁ B₁) ⊙
    Matrix.reindex (Equiv.refl (ι × μ)) e₂ (partitionKhatriRao A₂ B₂)

/-- Definitional expansion of `hadamardPartitionLokhDeltaW`. -/
theorem hadamardPartitionLokhDeltaW_def {ρ₁ ρ₂ ι μ n : Type*}
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ) :
    hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂ =
      Matrix.reindex (Equiv.refl (ι × μ)) e₁ (partitionKhatriRao A₁ B₁) ⊙
        Matrix.reindex (Equiv.refl (ι × μ)) e₂ (partitionKhatriRao A₂ B₂) := by rfl

/-- Merged weight matrix for shifted-window Hadamard-combined partition-wise LoKH. -/
def hadamardPartitionLokhMergedW {ρ₁ ρ₂ ι μ n : Type*}
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    (W : Matrix (ι × μ) n ℝ) (α : ℝ)
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ) :
    Matrix (ι × μ) n ℝ :=
  W + α • hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂

/-- Unmerged forward pass for shifted-window Hadamard-combined partition-wise LoKH. -/
def hadamardPartitionLokhForward {ρ₁ ρ₂ ι μ n : Type*} [Fintype n]
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    (W : Matrix (ι × μ) n ℝ) (b : ι × μ → ℝ) (α : ℝ)
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ)
    (x : n → ℝ) : ι × μ → ℝ :=
  W *ᵥ x + b + α • (hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂ *ᵥ x)

/-- Zero-inference-latency weight merging for shifted-window Hadamard-combined partition-wise LoKH.
-/
theorem hadamardPartitionLokhMergedW_mulVec_add_eq_hadamardPartitionLokhForward
    {ρ₁ ρ₂ ι μ n : Type*} [Fintype n]
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    (W : Matrix (ι × μ) n ℝ) (b : ι × μ → ℝ) (α : ℝ)
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ)
    (x : n → ℝ) :
    hadamardPartitionLokhMergedW W α e₁ A₁ B₁ e₂ A₂ B₂ *ᵥ x + b =
      hadamardPartitionLokhForward W b α e₁ A₁ B₁ e₂ A₂ B₂ x := by
  simp only [hadamardPartitionLokhMergedW, hadamardPartitionLokhForward, add_mulVec, smul_mulVec,
    add_right_comm]

/-- Rank submultiplicativity for shifted-window Hadamard-combined partition-wise LoKH via
`rank_hadamard_le`: the combined update has rank at most the product of the ranks of the two
partition-wise Khatri–Rao factors, and hence at most
`(∑ r : ρ₁, (A₁ r).rank * (B₁ r).rank) * (∑ s : ρ₂, (A₂ s).rank * (B₂ s).rank)`. -/
theorem rank_hadamardPartitionLokhDeltaW_le {ρ₁ ρ₂ ι μ n : Type*}
    [Fintype ρ₁] [Fintype ρ₂] [Fintype n]
    {M₁ N₁ : ρ₁ → Type*} {M₂ N₂ : ρ₂ → Type*}
    [∀ r, Fintype (M₁ r)] [∀ r, Fintype (N₁ r)]
    [∀ s, Fintype (M₂ s)] [∀ s, Fintype (N₂ s)]
    (e₁ : (Σ r : ρ₁, M₁ r × N₁ r) ≃ n)
    (A₁ : ∀ r, Matrix ι (M₁ r) ℝ) (B₁ : ∀ r, Matrix μ (N₁ r) ℝ)
    (e₂ : (Σ s : ρ₂, M₂ s × N₂ s) ≃ n)
    (A₂ : ∀ s, Matrix ι (M₂ s) ℝ) (B₂ : ∀ s, Matrix μ (N₂ s) ℝ) :
    (hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂).rank ≤
        (partitionKhatriRao A₁ B₁).rank * (partitionKhatriRao A₂ B₂).rank ∧
      (hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂).rank ≤
        (∑ r : ρ₁, (A₁ r).rank * (B₁ r).rank) * (∑ s : ρ₂, (A₂ s).rank * (B₂ s).rank) := by
  have h1 : (hadamardPartitionLokhDeltaW e₁ A₁ B₁ e₂ A₂ B₂).rank ≤
      (partitionKhatriRao A₁ B₁).rank * (partitionKhatriRao A₂ B₂).rank := by
    rw [hadamardPartitionLokhDeltaW_def]
    refine (rank_hadamard_le _ _).trans ?_
    rw [Matrix.rank_reindex, Matrix.rank_reindex]
  have hsum1 := rank_partitionLokhDeltaW_le_sum A₁ B₁
  have hsum2 := rank_partitionLokhDeltaW_le_sum A₂ B₂
  rw [partitionLokhDeltaW_def] at hsum1 hsum2
  exact ⟨h1, h1.trans (Nat.mul_le_mul hsum1 hsum2)⟩

/-! ### 5. Low-Rank Approximation of Transformer Layers and Square `16 × 16` Witness -/

/-- Forward pass `A *ᵥ (B *ᵥ x) + b` of a compressed fully connected layer whose weight matrix
`W : Matrix m n ℝ` is replaced directly by a low-rank approximation `A * B` (`A : Matrix m r ℝ`,
`B : Matrix r n ℝ`). -/
def lowRankApproxForward {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (b : m → ℝ) (x : n → ℝ) : m → ℝ :=
  A *ᵥ (B *ᵥ x) + b

/-- Associativity identity `(A * B) *ᵥ x + b = lowRankApproxForward A B b x` for a low-rank
compressed layer. -/
theorem lowRankApproxForward_eq_mulVec {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (b : m → ℝ) (x : n → ℝ) :
    (A * B) *ᵥ x + b = lowRankApproxForward A B b x := by
  rw [lowRankApproxForward, mulVec_mulVec]

/-- Replacing a dense `m × n` weight matrix (`m * n` parameters) by low-rank factors `A` and `B`
(`m * r + n * r = loraParamCount m n r` parameters) strictly reduces the parameter count whenever
`0 < r`, `2 * r < m`, and `2 * r < n`. -/
theorem loraParamCount_lt_mul_of_two_mul_lt {m n r : ℕ}
    (hr : 0 < r) (hm : 2 * r < m) (hn : 2 * r < n) :
    m * r + n * r = loraParamCount m n r ∧ loraParamCount m n r < m * n :=
  ⟨by simp [add_mul], by simp; nlinarith⟩

/-- Exact rank and Kruskal rank equality `4 * r_bar - 3` for four-factor Vandermonde LoKH
(`low_adaptation_approx.tex:1491` refinement): for every `r_bar ≥ 1` and `n ≥ 4 * r_bar - 3`,
taking `V : Matrix (Fin r_bar) (Fin n) ℝ` with `V i j = j ^ i` gives `V.rank = r_bar` and
`matrixKruskalRank V = r_bar`, yet `lokhDeltaW4 V V V V` has both Kruskal rank and matrix rank
equal to `4 * r_bar - 3` (not strictly greater than `4 * r_bar - 3`, contrary to line 1491's
citation of Theorem 4). -/
theorem lokh4_vandermonde_rank_eq {r_bar n : ℕ} (hr : 1 ≤ r_bar) (hn : 4 * r_bar - 3 ≤ n) :
    let V : Matrix (Fin r_bar) (Fin n) ℝ :=
      Matrix.of fun i j ↦ TauCeti.vandermondeVec r_bar (j.1 : ℝ) i
    V.rank = r_bar ∧ matrixKruskalRank V = r_bar ∧
      matrixKruskalRank (lokhDeltaW4 V V V V) = 4 * r_bar - 3 ∧
      (lokhDeltaW4 V V V V).rank = 4 * r_bar - 3 := by
  intro V
  have ht : Function.Injective (fun j : Fin n ↦ (j.1 : ℝ)) := fun j₁ j₂ h ↦
    Fin.ext (Nat.cast_injective h)
  have hV_kr : matrixKruskalRank V = r_bar := by
    have hcol : V.col = fun j : Fin n ↦ TauCeti.vandermondeVec r_bar (j.1 : ℝ) := rfl
    rw [matrixKruskalRank_def, hcol, Module.kruskalRank_vandermondeVec ht, Fintype.card_fin]
    exact min_eq_left (by omega)
  have hV_rank : V.rank = r_bar := by
    refine le_antisymm ?_ (hV_kr.symm.trans_le (matrixKruskalRank_le_rank V))
    simpa using V.rank_le_card_height
  let U : Matrix (((Fin r_bar × Fin r_bar) × Fin r_bar) × Fin r_bar)
      (Fin (4 * r_bar - 3)) ℝ :=
    Matrix.of fun idx s ↦
      if idx.1.1.1.1 + idx.1.1.2.1 + idx.1.2.1 + idx.2.1 = s.1 then 1 else 0
  let W' : Matrix (Fin (4 * r_bar - 3)) (Fin n) ℝ :=
    Matrix.of fun s j ↦ TauCeti.vandermondeVec (4 * r_bar - 3) (j.1 : ℝ) s
  have hfac : lokhDeltaW4 V V V V = U * W' := by
    ext idx j
    have hlt : idx.1.1.1.1 + idx.1.1.2.1 + idx.1.2.1 + idx.2.1 < 4 * r_bar - 3 := by
      have h1 := idx.1.1.1.isLt
      have h2 := idx.1.1.2.isLt
      have h3 := idx.1.2.isLt
      have h4 := idx.2.isLt
      omega
    let s₀ : Fin (4 * r_bar - 3) :=
      ⟨idx.1.1.1.1 + idx.1.1.2.1 + idx.1.2.1 + idx.2.1, hlt⟩
    have hsum : (U * W') idx j = W' s₀ j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s₀]
      · simp [U, s₀]
      · intro s _ hne
        have hne' : s₀.1 ≠ s.1 := fun h ↦ hne (Fin.ext h).symm
        simp [U, s₀, hne']
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ s₀))
    rw [hsum]
    simp only [lokhDeltaW4_apply, V, W', Matrix.of_apply, TauCeti.vandermondeVec_apply]
    simp only [s₀, ← pow_add]
  have hkr_ge : 4 * r_bar - 3 ≤ matrixKruskalRank (lokhDeltaW4 V V V V) := by
    have h := min_four_factor_le_matrixKruskalRank_lokhDeltaW4
      (A := V) (B := V) (C := V) (D := V)
      (by omega) (by omega) (by omega) (by omega)
    rw [hV_kr, Fintype.card_fin] at h
    omega
  have hrk_le : (lokhDeltaW4 V V V V).rank ≤ 4 * r_bar - 3 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right U W').trans (by simpa using W'.rank_le_card_height)
  have hkr_le_rk := matrixKruskalRank_le_rank (lokhDeltaW4 V V V V)
  exact ⟨hV_rank, hV_kr, by omega, by omega⟩

/-- Concrete square `16 × 16` transformer witness in the exact `r̄ = 2`, `n = 16` (`r̄ ^ 4 = n`)
regime: taking `2 × 16` Vandermonde factor matrices `A, B, C, D` reindexed along
`(((Fin 2 × Fin 2) × Fin 2) × Fin 2) ≃ Fin 16` to a square matrix `ΔW : Matrix (Fin 16) (Fin 16) ℝ`,
each factor satisfies `rank = matrixKruskalRank = 2`, four-factor LoKH and rank-`4` LoRA use the
exact same `128` scalar parameters, every rank-`4` LoRA update has rank at most `4`, and `ΔW` has
both Kruskal rank and matrix rank exactly `5 > 4` (hence cannot be represented by any rank-`4` LoRA
update, while simultaneously illustrating that Theorem 4 yields `4 * r̄ - 3 = 5`, not `> 5`). -/
theorem exists_lokh4_vandermonde_square_witness :
    ∃ (A B C D : Matrix (Fin 2) (Fin 16) ℝ)
      (e : (((Fin 2 × Fin 2) × Fin 2) × Fin 2) ≃ Fin 16)
      (ΔW : Matrix (Fin 16) (Fin 16) ℝ),
      ΔW = Matrix.reindex e (Equiv.refl (Fin 16)) (lokhDeltaW4 A B C D) ∧
      A.rank = 2 ∧ matrixKruskalRank A = 2 ∧
      B.rank = 2 ∧ matrixKruskalRank B = 2 ∧
      C.rank = 2 ∧ matrixKruskalRank C = 2 ∧
      D.rank = 2 ∧ matrixKruskalRank D = 2 ∧
      lokh4ParamCount 16 2 = 128 ∧ loraParamCount 16 16 4 = 128 ∧
      matrixKruskalRank ΔW = 5 ∧ ΔW.rank = 5 ∧
      ∀ (B₀ : Matrix (Fin 16) (Fin 4) ℝ) (A₀ : Matrix (Fin 4) (Fin 16) ℝ),
        (loraDeltaW B₀ A₀).rank ≤ 4 ∧ loraDeltaW B₀ A₀ ≠ ΔW := by
  let V : Matrix (Fin 2) (Fin 16) ℝ :=
    Matrix.of fun i j ↦ TauCeti.vandermondeVec 2 (j.1 : ℝ) i
  obtain ⟨hV_rank, hV_kr, hkr4, hrk4⟩ :=
    lokh4_vandermonde_rank_eq (r_bar := 2) (n := 16) (by omega) (by omega)
  let e₁₂ : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv
  let e₁₂₃ : ((Fin 2 × Fin 2) × Fin 2) ≃ Fin 8 :=
    (Equiv.prodCongrLeft fun _ ↦ e₁₂).trans finProdFinEquiv
  let e : (((Fin 2 × Fin 2) × Fin 2) × Fin 2) ≃ Fin 16 :=
    (Equiv.prodCongrLeft fun _ ↦ e₁₂₃).trans finProdFinEquiv
  let ΔW : Matrix (Fin 16) (Fin 16) ℝ :=
    Matrix.reindex e (Equiv.refl (Fin 16)) (lokhDeltaW4 V V V V)
  have hΔW_kr : matrixKruskalRank ΔW = 5 := by
    rw [show ΔW = Matrix.reindex e (Equiv.refl (Fin 16)) (lokhDeltaW4 V V V V) from rfl,
      matrixKruskalRank_reindex_left]
    exact hkr4
  have hΔW_rank : ΔW.rank = 5 := by
    rw [show ΔW = Matrix.reindex e (Equiv.refl (Fin 16)) (lokhDeltaW4 V V V V) from rfl,
      Matrix.rank_reindex]
    exact hrk4
  refine ⟨V, V, V, V, e, ΔW, rfl, hV_rank, hV_kr, hV_rank, hV_kr, hV_rank, hV_kr, hV_rank, hV_kr,
    by decide, by decide, hΔW_kr, hΔW_rank, fun B₀ A₀ ↦ ?_⟩
  have hlora : (loraDeltaW B₀ A₀).rank ≤ 4 := by
    simpa using rank_loraDeltaW_le B₀ A₀
  refine ⟨hlora, fun heq ↦ ?_⟩
  rw [heq] at hlora
  omega

/-! ### 6. Partition-Wise Cascaded LoKH (Figure 4 Bottom-Right) -/

/-- Partition-wise cascaded LoKH weight update (Figure 4 bottom-right, `L1514`): horizontally
concatenates `ρ`-indexed blocks where each block `r : ρ` is a cascaded Khatri–Rao product
`Matrix.piKhatriRao (F r)` of factors `F r t : Matrix (α t) (N r) ℝ`, yielding a matrix with
`∏ t, card (α t)` rows and `∑ r, card (N r)` columns. -/
def partitionCascadedLokhDeltaW {ρ ι : Type*} {α : ι → Type*} {N : ρ → Type*} [Fintype ι]
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ) :
    Matrix (∀ t : ι, α t) (Σ r : ρ, N r) ℝ :=
  Matrix.of fun i sj ↦ Matrix.piKhatriRao (F sj.1) i sj.2

/-- Definitional expansion of `partitionCascadedLokhDeltaW`. -/
theorem partitionCascadedLokhDeltaW_def {ρ ι : Type*} {α : ι → Type*} {N : ρ → Type*} [Fintype ι]
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ) :
    partitionCascadedLokhDeltaW F = Matrix.of fun i sj ↦ Matrix.piKhatriRao (F sj.1) i sj.2 := by
  rfl

/-- Entrywise evaluation of `partitionCascadedLokhDeltaW F`. -/
@[simp, grind =]
theorem partitionCascadedLokhDeltaW_apply {ρ ι : Type*} {α : ι → Type*} {N : ρ → Type*}
    [Fintype ι] (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ)
    (i : ∀ t : ι, α t) (sj : Σ r : ρ, N r) :
    partitionCascadedLokhDeltaW F i sj = ∏ t : ι, F sj.1 t (i t) sj.2 := by
  rw [partitionCascadedLokhDeltaW_def, Matrix.of_apply, Matrix.piKhatriRao_apply]

/-- Restricting `partitionCascadedLokhDeltaW F` to block `r : ρ` recovers the single-block
cascaded Khatri–Rao matrix `Matrix.piKhatriRao (F r)`. -/
theorem partitionCascadedLokhDeltaW_submatrix_block {ρ ι : Type*} {α : ι → Type*}
    {N : ρ → Type*} [Fintype ι] (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ) (r : ρ) :
    (partitionCascadedLokhDeltaW F).submatrix id (Sigma.mk r) = Matrix.piKhatriRao (F r) := by
  ext i j
  simp [Matrix.piKhatriRao_apply]

/-- Merged weight matrix `W + α • partitionCascadedLokhDeltaW F` for Figure 4's partition-wise
cascaded LoKH adapter. -/
def partitionCascadedLokhMergedW {ρ ι : Type*} {α_row : ι → Type*} {N : ρ → Type*} [Fintype ι]
    (W : Matrix (∀ t : ι, α_row t) (Σ r : ρ, N r) ℝ) (α : ℝ)
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α_row t) (N r) ℝ) :
    Matrix (∀ t : ι, α_row t) (Σ r : ρ, N r) ℝ :=
  W + α • partitionCascadedLokhDeltaW F

/-- Unmerged forward pass for Figure 4's partition-wise cascaded LoKH adapter. -/
def partitionCascadedLokhForward {ρ ι : Type*} {α_row : ι → Type*} {N : ρ → Type*}
    [Fintype ι] [Fintype ρ] [∀ r, Fintype (N r)]
    (W : Matrix (∀ t : ι, α_row t) (Σ r : ρ, N r) ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α_row t) (N r) ℝ) (x : (Σ r : ρ, N r) → ℝ) :
    (∀ t : ι, α_row t) → ℝ :=
  W *ᵥ x + b + α • (partitionCascadedLokhDeltaW F *ᵥ x)

/-- Zero-inference-latency weight merging for Figure 4's partition-wise cascaded LoKH adapter. -/
theorem partitionCascadedLokhMergedW_mulVec_add_eq_partitionCascadedLokhForward
    {ρ ι : Type*} {α_row : ι → Type*} {N : ρ → Type*}
    [Fintype ι] [Fintype ρ] [∀ r, Fintype (N r)]
    (W : Matrix (∀ t : ι, α_row t) (Σ r : ρ, N r) ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α_row t) (N r) ℝ) (x : (Σ r : ρ, N r) → ℝ) :
    partitionCascadedLokhMergedW W α F *ᵥ x + b = partitionCascadedLokhForward W b α F x := by
  simp only [partitionCascadedLokhMergedW, partitionCascadedLokhForward, add_mulVec, smul_mulVec,
    add_right_comm]

/-- Reconciliation between Figure 4's visual row-vector dataflow (`xᵀ W`) and Section 7's
column-vector convention (`W x`). -/
theorem vecMul_transpose_partitionCascadedLokhMergedW_add_eq_forward
    {ρ ι : Type*} {α_row : ι → Type*} {N : ρ → Type*}
    [Fintype ι] [Fintype ρ] [∀ r, Fintype (N r)]
    (W : Matrix (∀ t : ι, α_row t) (Σ r : ρ, N r) ℝ) (b : (∀ t : ι, α_row t) → ℝ) (α : ℝ)
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α_row t) (N r) ℝ) (x : (Σ r : ρ, N r) → ℝ) :
    x ᵥ* (partitionCascadedLokhMergedW W α F)ᵀ + b =
      partitionCascadedLokhForward W b α F x := by
  rw [Matrix.vecMul_transpose,
    partitionCascadedLokhMergedW_mulVec_add_eq_partitionCascadedLokhForward]

/-- Row height `∏ t, card (α t)` of `partitionCascadedLokhDeltaW F`. -/
theorem card_rows_partitionCascadedLokhDeltaW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ t, Fintype (α t)] :
    Fintype.card (∀ t : ι, α t) = ∏ t : ι, Fintype.card (α t) := by
  simp

/-- Uniform factor height `r_bar` yields row height `r_bar ^ card ι`. -/
theorem card_rows_partitionCascadedLokhDeltaW_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ t, Fintype (α t)] (r_bar : ℕ)
    (hr : ∀ t : ι, Fintype.card (α t) = r_bar) :
    Fintype.card (∀ t : ι, α t) = r_bar ^ Fintype.card ι := by
  simp [hr]

/-- Total column width of Figure 4's horizontally concatenated cascaded LoKH matrix is the **sum**
`∑ r, card (N r)` (refuting Figure 4 caption's product formula `n = n₁ n₂ ... n_k`). -/
theorem card_cols_partitionCascadedLokhDeltaW {ρ : Type*} [Fintype ρ]
    (N : ρ → Type*) [∀ r, Fintype (N r)] :
    Fintype.card (Σ r : ρ, N r) = ∑ r : ρ, Fintype.card (N r) := by
  simp

/-- Counterexample to Figure 4's caption formula `n = n₁ n₂ ... n_k` (`L1514`): concatenating
blocks of widths `2` and `3` gives `2 + 3 = 5 ≠ 6 = 2 * 3` columns. -/
theorem exists_partitionCascadedLokh_card_cols_ne_prod :
    ∃ (N : Fin 2 → Type) (_ : ∀ r, Fintype (N r)),
      Fintype.card (Σ r : Fin 2, N r) = ∑ r : Fin 2, Fintype.card (N r) ∧
      Fintype.card (Σ r : Fin 2, N r) ≠ ∏ r : Fin 2, Fintype.card (N r) := by
  let N : Fin 2 → Type := fun r ↦ Fin (r.1 + 2)
  refine ⟨N, inferInstance, card_cols_partitionCascadedLokhDeltaW N, ?_⟩
  rw [card_cols_partitionCascadedLokhDeltaW, Fin.sum_univ_two, Fin.prod_univ_two]
  simp [N]

/-- Each block `r : ρ` contributes at least `(Matrix.piKhatriRao (F r)).rank` to the rank of
`partitionCascadedLokhDeltaW F`. -/
theorem rank_block_le_rank_partitionCascadedLokhDeltaW {ρ ι : Type*} {α : ι → Type*}
    {N : ρ → Type*} [Fintype ι] [Fintype ρ] [∀ r, Fintype (N r)]
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ) (r : ρ) :
    (Matrix.piKhatriRao (F r)).rank ≤ (partitionCascadedLokhDeltaW F).rank := by
  rw [← partitionCascadedLokhDeltaW_submatrix_block F r]
  exact Matrix.rank_submatrix_le (partitionCascadedLokhDeltaW F) id (Sigma.mk r)

/-- Subadditive rank upper bound `∑ r, (Matrix.piKhatriRao (F r)).rank` for Figure 4's
partition-wise cascaded LoKH matrix. -/
theorem rank_partitionCascadedLokhDeltaW_le_sum {ρ ι : Type*} {α : ι → Type*}
    {N : ρ → Type*} [Fintype ι] [Fintype ρ] [∀ r, Fintype (N r)]
    (F : ∀ r : ρ, ∀ t : ι, Matrix (α t) (N r) ℝ) :
    (partitionCascadedLokhDeltaW F).rank ≤ ∑ r : ρ, (Matrix.piKhatriRao (F r)).rank := by
  classical
  let P : ∀ r : ρ, Matrix (N r) (Σ s : ρ, N s) ℝ := fun r ↦
    Matrix.of fun j sj ↦ if h : sj.1 = r then (if j = h ▸ sj.2 then 1 else 0) else 0
  have hsum : partitionCascadedLokhDeltaW F = ∑ r : ρ, Matrix.piKhatriRao (F r) * P r := by
    ext i ⟨r₀, j₀⟩
    simp [P, Matrix.sum_apply, Matrix.mul_apply, Matrix.piKhatriRao_apply]
  rw [hsum]
  refine (rank_finset_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  exact Matrix.rank_mul_le_left (Matrix.piKhatriRao (F r)) (P r)

/-- Any block `r : ρ` whose factors have nonzero columns induces a Kruskal-rank lower bound on
`partitionCascadedLokhDeltaW F`. -/
theorem min_sum_sub_le_rank_partitionCascadedLokhDeltaW {ρ : Type*} {d : ℕ}
    {α : Fin (d + 1) → Type*} {N : ρ → Type*}
    [Fintype ρ] [∀ t, Finite (α t)] [∀ r, Fintype (N r)]
    (F : ∀ r : ρ, ∀ t : Fin (d + 1), Matrix (α t) (N r) ℝ) (r : ρ)
    (hF : ∀ t : Fin (d + 1), 1 ≤ matrixKruskalRank (F r t)) :
    min ((∑ t : Fin (d + 1), matrixKruskalRank (F r t)) - d) (Fintype.card (N r)) ≤
      (partitionCascadedLokhDeltaW F).rank :=
  (min_sum_sub_le_rank_piKhatriRao hF).trans
    (rank_block_le_rank_partitionCascadedLokhDeltaW F r)

end Papers.arxiv_2408_05883
