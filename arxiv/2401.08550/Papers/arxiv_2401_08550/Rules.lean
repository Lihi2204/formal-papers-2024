module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Defs
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Composition Rules and Graph Product Visualization for Hamiltonian Embedding

Formalizes the four algebraic rules for constructing Hamiltonian embeddings (`lem:addition`,
`lem:multiplication`, `lem:composition`, Tensor product lemma, and `thm:rules`), together with
the Cartesian and tensor graph-product matrix identities (`rem:graph_vis`).

## Main declarations

- `Papers.«arxiv-2401.08550».embedding_addition_with` (`lem:addition`).
- `Papers.«arxiv-2401.08550».embedding_multiplication_with`, `embedding_multiplication`
  (`lem:multiplication`).
- `Papers.«arxiv-2401.08550».embedding_composition_with`, `embedding_composition`
  (`lem:composition`).
- `Papers.«arxiv-2401.08550».embedding_tensorProduct_with`, `embedding_tensorProduct`
  (`appendix.tex:76-86`).
- `Papers.«arxiv-2401.08550».rules_summary` (`thm:rules`).
- `Papers.«arxiv-2401.08550».adjMatrix_boxProd`, `adjMatrix_tensorProd`, `lapMatrix_boxProd`
  (`rem:graph_vis`).

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `main.tex:310-317` (`\label{thm:rules}`): `rules_summary`.
- `appendix.tex:37-86` (`\label{append:building}`, `\label{lem:addition}`,
  `\label{lem:multiplication}`, `\label{lem:composition}`): `embedding_addition_with`,
  `embedding_multiplication_with`, `embedding_composition_with`, `embedding_tensorProduct_with`.
- `appendix.tex:88-95` (`\label{rem:graph_vis}`): `adjMatrix_boxProd`, `adjMatrix_tensorProd`.

## Formalization notes

In `main.tex:312` (`thm:rules` item 1), the informal statement of the Addition rule omits the
shared-unitary and shared-subspace assumption explicitly stated in `lem:addition`
(`appendix.tex:41`), and `main.tex:313` writes `\epsilon_j` in the hypothesis instead of `\epsilon`.
Both `embedding_addition_with` and `rules_summary` follow the rigorous statements in
`appendix.tex:41-53`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Addition and Scalar Multiplication Rules -/

/-- Addition rule (`lem:addition`, `appendix.tex:41-46`): if `H₁` and `H₂` embed `A₁` and `A₂`
with the same isometry `V` and unitary `U`, then `H₁ + H₂` is a `(q, η, ε₁ + ε₂)`-embedding of
`A₁ + A₂` with the same `(V, U)`. -/
theorem embedding_addition_with {q : ℕ} {η ε₁ ε₂ : ℝ} {H₁ H₂ : QubitOp q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A₁ A₂ : TargetOp ι}
    {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h₁ : IsEmbeddingWith q η ε₁ H₁ A₁ V U) (h₂ : IsEmbeddingWith q η ε₂ H₂ A₂ V U) :
    IsEmbeddingWith q η (ε₁ + ε₂) (H₁ + H₂) (A₁ + A₂) V U := by
  rw [isEmbeddingWith_def] at h₁ h₂ ⊢
  obtain ⟨hV, hU, hbd₁, hη, hε₁⟩ := h₁
  obtain ⟨_, _, hbd₂, _, hε₂⟩ := h₂
  set P := V * Vᴴ
  have hrot : Uᴴ * (H₁ + H₂) * U = Uᴴ * H₁ * U + Uᴴ * H₂ * U := by
    simp [Matrix.mul_add, Matrix.add_mul]
  refine ⟨hV, hU, ?_, hη, ?_⟩
  · rw [isBlockDiag_def, hrot]
    rw [isBlockDiag_def] at hbd₁ hbd₂
    refine ⟨?_, ?_⟩
    · calc P * (Uᴴ * H₁ * U + Uᴴ * H₂ * U) * (1 - P)
          = P * (Uᴴ * H₁ * U) * (1 - P) + P * (Uᴴ * H₂ * U) * (1 - P) := by
            simp [Matrix.mul_add, Matrix.add_mul]
        _ = 0 + 0 := by rw [hbd₁.1, hbd₂.1]
        _ = 0 := zero_add 0
    · calc (1 - P) * (Uᴴ * H₁ * U + Uᴴ * H₂ * U) * P
          = (1 - P) * (Uᴴ * H₁ * U) * P + (1 - P) * (Uᴴ * H₂ * U) * P := by
            simp [Matrix.mul_add, Matrix.add_mul]
        _ = 0 + 0 := by rw [hbd₁.2, hbd₂.2]
        _ = 0 := zero_add 0
  · have hdiff : Vᴴ * (Uᴴ * (H₁ + H₂) * U) * V - (A₁ + A₂) =
        (Vᴴ * (Uᴴ * H₁ * U) * V - A₁) + (Vᴴ * (Uᴴ * H₂ * U) * V - A₂) := by
      rw [hrot]
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hdiff]
    exact (norm_add_le _ _).trans (add_le_add hε₁ hε₂)

/-- Scalar multiplication rule (`lem:multiplication`, `appendix.tex:48-53`): for any `α : ℝ`,
`α • H` is a `(q, η, |α| * ε)`-embedding of `α • A` with the same `(V, U)`. -/
theorem embedding_multiplication_with {q : ℕ} {η ε : ℝ} {H : QubitOp q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : TargetOp ι}
    {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) (α : ℝ) :
    IsEmbeddingWith q η (|α| * ε) ((α : ℂ) • H) ((α : ℂ) • A) V U := by
  rw [isEmbeddingWith_def] at h ⊢
  obtain ⟨hV, hU, hbd, hη, hε⟩ := h
  set P := V * Vᴴ
  have hrot : Uᴴ * ((α : ℂ) • H) * U = (α : ℂ) • (Uᴴ * H * U) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hV, hU, ?_, hη, ?_⟩
  · rw [isBlockDiag_def, hrot]
    rw [isBlockDiag_def] at hbd
    exact ⟨by simp only [Matrix.mul_smul, Matrix.smul_mul, hbd.1, smul_zero],
      by simp only [Matrix.mul_smul, Matrix.smul_mul, hbd.2, smul_zero]⟩
  · have hdiff : Vᴴ * (Uᴴ * ((α : ℂ) • H) * U) * V - (α : ℂ) • A =
        (α : ℂ) • (Vᴴ * (Uᴴ * H * U) * V - A) := by
      rw [hrot]
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hε (abs_nonneg α)

/-- Existential form of `lem:multiplication` (`thm:rules` part 2). -/
theorem embedding_multiplication {q : ℕ} {η ε : ℝ} {H : QubitOp q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : TargetOp ι}
    (h : IsEmbedding q η ε H A) (α : ℝ) :
    IsEmbedding q η (|α| * ε) ((α : ℂ) • H) ((α : ℂ) • A) := by
  rw [isEmbedding_def] at h
  rcases h with ⟨V, U, hW⟩
  exact (embedding_multiplication_with hW α).toIsEmbedding

/-! ### 2. Kronecker Norm and Algebraic Helpers -/

private lemma kronecker_add_left {l m n p R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ A₂ : Matrix l m R) (B : Matrix n p R) :
    (A₁ + A₂) ⊗ₖ B = A₁ ⊗ₖ B + A₂ ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [add_mul]

private lemma kronecker_add_right {l m n p R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix l m R) (B₁ B₂ : Matrix n p R) :
    A ⊗ₖ (B₁ + B₂) = A ⊗ₖ B₁ + A ⊗ₖ B₂ := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [mul_add]

private lemma kronecker_sub_left {l m n p R : Type*} [NonUnitalNonAssocRing R]
    (A₁ A₂ : Matrix l m R) (B : Matrix n p R) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [sub_mul]

private lemma kronecker_sub_right {l m n p R : Type*} [NonUnitalNonAssocRing R]
    (A : Matrix l m R) (B₁ B₂ : Matrix n p R) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [mul_sub]

private lemma l2_opNorm_unitary_kron_sub_le {q₁ q₂ : ℕ} {η₁ η₂ : ℝ}
    {U₁ : QubitOp q₁} {U₂ : QubitOp q₂}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitBasis q₁) ℂ)
    (hη₁ : ‖(1 : QubitOp q₁) - U₁‖ ≤ η₁) (hη₂ : ‖(1 : QubitOp q₂) - U₂‖ ≤ η₂) :
    ‖(1 : QubitOp (q₁ + q₂)) - kronQubit U₁ U₂‖ ≤ η₁ + η₂ := by
  have h1 : (1 : QubitOp (q₁ + q₂)) - kronQubit U₁ U₂ =
      kronQubit (1 - U₁) 1 + kronQubit U₁ (1 - U₂) := by
    rw [← kronQubit_one_one (q₁ := q₁) (q₂ := q₂), kronQubit_sub_left, kronQubit_sub_right]
    abel
  have hU1_norm : ‖U₁‖ ≤ 1 := l2_opNorm_unitary_le_one hU₁
  have h1_norm₁ : ‖(1 : QubitOp q₁)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h1_norm₂ : ‖(1 : QubitOp q₂)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hη1_nn : 0 ≤ η₁ := (norm_nonneg _).trans hη₁
  have hη2_nn : 0 ≤ η₂ := (norm_nonneg _).trans hη₂
  rw [h1]
  calc ‖kronQubit (1 - U₁) 1 + kronQubit U₁ (1 - U₂)‖
      ≤ ‖kronQubit (1 - U₁) 1‖ + ‖kronQubit U₁ (1 - U₂)‖ := norm_add_le _ _
    _ = ‖(1 : QubitOp q₁) - U₁‖ * ‖(1 : QubitOp q₂)‖ +
          ‖U₁‖ * ‖(1 : QubitOp q₂) - U₂‖ := by
        rw [l2_opNorm_kronQubit, l2_opNorm_kronQubit]
    _ ≤ η₁ * 1 + 1 * η₂ := by gcongr
    _ = η₁ + η₂ := by ring

private lemma isBlockDiag_kronQubit {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    {M₁ : QubitOp q₁} {M₂ : QubitOp q₂}
    (hbd₁ : IsBlockDiag (V₁ * V₁ᴴ) M₁) (hbd₂ : IsBlockDiag (V₂ * V₂ᴴ) M₂) :
    IsBlockDiag (kronIsometry V₁ V₂ * (kronIsometry V₁ V₂)ᴴ) (kronQubit M₁ M₂) := by
  set P₁ := V₁ * V₁ᴴ
  set P₂ := V₂ * V₂ᴴ
  set P := kronIsometry V₁ V₂ * (kronIsometry V₁ V₂)ᴴ
  have hPeq : P = kronQubit P₁ P₂ := kronIsometry_mul_conjTranspose V₁ V₂
  have hleft : P * kronQubit M₁ M₂ = P * kronQubit M₁ M₂ * P := by
    calc P * kronQubit M₁ M₂
        = kronQubit P₁ P₂ * kronQubit M₁ M₂ := by rw [hPeq]
      _ = kronQubit (P₁ * M₁) (P₂ * M₂) := kronQubit_mul P₁ M₁ P₂ M₂
      _ = kronQubit (P₁ * M₁ * P₁) (P₂ * M₂ * P₂) :=
          congrArg₂ kronQubit hbd₁.proj_mul hbd₂.proj_mul
      _ = kronQubit (P₁ * M₁) (P₂ * M₂) * kronQubit P₁ P₂ := (kronQubit_mul _ P₁ _ P₂).symm
      _ = P * kronQubit M₁ M₂ * P := by rw [← kronQubit_mul, ← hPeq]
  have hright : kronQubit M₁ M₂ * P = P * kronQubit M₁ M₂ * P := by
    calc kronQubit M₁ M₂ * P
        = kronQubit M₁ M₂ * kronQubit P₁ P₂ := by rw [hPeq]
      _ = kronQubit (M₁ * P₁) (M₂ * P₂) := kronQubit_mul M₁ P₁ M₂ P₂
      _ = kronQubit (P₁ * M₁ * P₁) (P₂ * M₂ * P₂) :=
          congrArg₂ kronQubit hbd₁.mul_proj hbd₂.mul_proj
      _ = kronQubit (P₁ * M₁) (P₂ * M₂) * kronQubit P₁ P₂ := (kronQubit_mul _ P₁ _ P₂).symm
      _ = P * kronQubit M₁ M₂ * P := by rw [← kronQubit_mul, ← hPeq]
  rw [isBlockDiag_def]
  refine ⟨?_, ?_⟩
  · calc P * kronQubit M₁ M₂ * (1 - P) = P * kronQubit M₁ M₂ - P * kronQubit M₁ M₂ * P := by
          simp [Matrix.mul_sub]
      _ = 0 := sub_eq_zero.mpr hleft
  · calc (1 - P) * kronQubit M₁ M₂ * P = kronQubit M₁ M₂ * P - P * kronQubit M₁ M₂ * P := by
          simp [Matrix.sub_mul]
      _ = 0 := sub_eq_zero.mpr hright

private lemma isBlockDiag_kronQubit_left_one {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    (hV₂ : IsIsometry V₂) {M₁ : QubitOp q₁}
    (hbd₁ : IsBlockDiag (V₁ * V₁ᴴ) M₁) :
    IsBlockDiag (kronIsometry V₁ V₂ * (kronIsometry V₁ V₂)ᴴ) (kronQubit M₁ 1) := by
  refine isBlockDiag_kronQubit hbd₁ ?_
  rw [isBlockDiag_def]
  exact ⟨by simp [isometry_proj_mul_self hV₂, Matrix.mul_sub],
    by simp [isometry_proj_mul_self hV₂, Matrix.sub_mul]⟩

private lemma isBlockDiag_kronQubit_one_right {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    (hV₁ : IsIsometry V₁) {M₂ : QubitOp q₂}
    (hbd₂ : IsBlockDiag (V₂ * V₂ᴴ) M₂) :
    IsBlockDiag (kronIsometry V₁ V₂ * (kronIsometry V₁ V₂)ᴴ) (kronQubit 1 M₂) := by
  refine isBlockDiag_kronQubit ?_ hbd₂
  rw [isBlockDiag_def]
  exact ⟨by simp [isometry_proj_mul_self hV₁, Matrix.mul_sub],
    by simp [isometry_proj_mul_self hV₁, Matrix.sub_mul]⟩

/-! ### 3. Composition and Tensor Product Rules (`lem:composition`, `thm:rules`) -/

/-- Composition rule (`lem:composition`, `appendix.tex:55-73`):
`H₁ ⊗ I + I ⊗ H₂` is a `(q₁ + q₂, η₁ + η₂, ε₁ + ε₂)`-embedding of `A₁ ⊗ I + I ⊗ A₂`
via `kronIsometry V₁ V₂` and `kronQubit U₁ U₂`. -/
theorem embedding_composition_with {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ}
    {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂}
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    {U₁ : QubitOp q₁} {U₂ : QubitOp q₂}
    (h₁ : IsEmbeddingWith q₁ η₁ ε₁ H₁ A₁ V₁ U₁)
    (h₂ : IsEmbeddingWith q₂ η₂ ε₂ H₂ A₂ V₂ U₂) :
    IsEmbeddingWith (q₁ + q₂) (η₁ + η₂) (ε₁ + ε₂)
      (kronQubit H₁ 1 + kronQubit 1 H₂) (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂)
      (kronIsometry V₁ V₂) (kronQubit U₁ U₂) := by
  have h₁_eps := h₁.eps_nonneg
  have h₂_eps := h₂.eps_nonneg
  rw [isEmbeddingWith_def] at h₁ h₂ ⊢
  obtain ⟨hV₁, hU₁, hbd₁, hη₁, hε₁⟩ := h₁
  obtain ⟨hV₂, hU₂, hbd₂, hη₂, hε₂⟩ := h₂
  have hU1_u : U₁ᴴ * U₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₁
  have hU2_u : U₂ᴴ * U₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₂
  have hrot : (kronQubit U₁ U₂)ᴴ * (kronQubit H₁ 1 + kronQubit 1 H₂) * kronQubit U₁ U₂ =
      kronQubit (U₁ᴴ * H₁ * U₁) 1 + kronQubit 1 (U₂ᴴ * H₂ * U₂) := by
    rw [kronQubit_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      kronQubit_mul, kronQubit_mul, kronQubit_mul, kronQubit_mul,
      Matrix.mul_one, hU2_u, Matrix.mul_one, hU1_u]
  refine ⟨kronIsometry_isIsometry hV₁ hV₂, kronQubit_mem_unitaryGroup hU₁ hU₂, ?_,
    l2_opNorm_unitary_kron_sub_le hU₁ hη₁ hη₂, ?_⟩
  · rw [isBlockDiag_def, hrot]
    have hb₁ := isBlockDiag_kronQubit_left_one hV₂ hbd₁
    have hb₂ := isBlockDiag_kronQubit_one_right hV₁ hbd₂
    rw [isBlockDiag_def] at hb₁ hb₂
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_add, Matrix.add_mul, hb₁.1, hb₂.1, add_zero]
    · simp only [Matrix.mul_add, Matrix.add_mul, hb₁.2, hb₂.2, add_zero]
  · have hVerr : (kronIsometry V₁ V₂)ᴴ *
        ((kronQubit U₁ U₂)ᴴ * (kronQubit H₁ 1 + kronQubit 1 H₂) * kronQubit U₁ U₂) *
          kronIsometry V₁ V₂ - (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) =
        (V₁ᴴ * (U₁ᴴ * H₁ * U₁) * V₁ - A₁) ⊗ₖ 1 +
          1 ⊗ₖ (V₂ᴴ * (U₂ᴴ * H₂ * U₂) * V₂ - A₂) := by
      rw [hrot, Matrix.mul_add, Matrix.add_mul,
        kronIsometry_conjTranspose_mul_kronQubit_mul,
        kronIsometry_conjTranspose_mul_kronQubit_mul,
        Matrix.mul_one, hV₂.eq, Matrix.mul_one, hV₁.eq,
        kronecker_sub_left, kronecker_sub_right]
      abel
    rw [hVerr]
    calc ‖(V₁ᴴ * (U₁ᴴ * H₁ * U₁) * V₁ - A₁) ⊗ₖ (1 : TargetOp ι₂) +
            (1 : TargetOp ι₁) ⊗ₖ (V₂ᴴ * (U₂ᴴ * H₂ * U₂) * V₂ - A₂)‖
        ≤ ‖(V₁ᴴ * (U₁ᴴ * H₁ * U₁) * V₁ - A₁) ⊗ₖ (1 : TargetOp ι₂)‖ +
            ‖(1 : TargetOp ι₁) ⊗ₖ (V₂ᴴ * (U₂ᴴ * H₂ * U₂) * V₂ - A₂)‖ := norm_add_le _ _
      _ = ‖V₁ᴴ * (U₁ᴴ * H₁ * U₁) * V₁ - A₁‖ * ‖(1 : TargetOp ι₂)‖ +
            ‖(1 : TargetOp ι₁)‖ * ‖V₂ᴴ * (U₂ᴴ * H₂ * U₂) * V₂ - A₂‖ := by
          rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
      _ ≤ ε₁ * 1 + 1 * ε₂ := by
          gcongr
          · exact Matrix.l2_opNorm_one_le
          · exact Matrix.l2_opNorm_one_le
      _ = ε₁ + ε₂ := by ring

/-- Existential form of `lem:composition` (`thm:rules` part 3). -/
theorem embedding_composition {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ}
    {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂}
    (h₁ : IsEmbedding q₁ η₁ ε₁ H₁ A₁) (h₂ : IsEmbedding q₂ η₂ ε₂ H₂ A₂) :
    IsEmbedding (q₁ + q₂) (η₁ + η₂) (ε₁ + ε₂)
      (kronQubit H₁ 1 + kronQubit 1 H₂) (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) := by
  rw [isEmbedding_def] at h₁ h₂
  rcases h₁ with ⟨V₁, U₁, hW₁⟩
  rcases h₂ with ⟨V₂, U₂, hW₂⟩
  exact (embedding_composition_with hW₁ hW₂).toIsEmbedding

/-- Tensor product rule (`appendix.tex:76-86`):
`H₁ ⊗ H₂` is a `(q₁ + q₂, η₁ + η₂, ‖A₁‖ * ε₂ + ‖A₂‖ * ε₁ + ε₁ * ε₂)`-embedding of `A₁ ⊗ A₂`
via `kronIsometry V₁ V₂` and `kronQubit U₁ U₂`. -/
theorem embedding_tensorProduct_with {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ}
    {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂}
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    {U₁ : QubitOp q₁} {U₂ : QubitOp q₂}
    (h₁ : IsEmbeddingWith q₁ η₁ ε₁ H₁ A₁ V₁ U₁)
    (h₂ : IsEmbeddingWith q₂ η₂ ε₂ H₂ A₂ V₂ U₂) :
    IsEmbeddingWith (q₁ + q₂) (η₁ + η₂) (‖A₁‖ * ε₂ + ‖A₂‖ * ε₁ + ε₁ * ε₂)
      (kronQubit H₁ H₂) (A₁ ⊗ₖ A₂) (kronIsometry V₁ V₂) (kronQubit U₁ U₂) := by
  have h₁_eps := h₁.eps_nonneg
  have h₂_eps := h₂.eps_nonneg
  rw [isEmbeddingWith_def] at h₁ h₂ ⊢
  obtain ⟨hV₁, hU₁, hbd₁, hη₁, hε₁⟩ := h₁
  obtain ⟨hV₂, hU₂, hbd₂, hη₂, hε₂⟩ := h₂
  have hrot : (kronQubit U₁ U₂)ᴴ * kronQubit H₁ H₂ * kronQubit U₁ U₂ =
      kronQubit (U₁ᴴ * H₁ * U₁) (U₂ᴴ * H₂ * U₂) := by
    rw [kronQubit_conjTranspose, kronQubit_mul, kronQubit_mul]
  refine ⟨kronIsometry_isIsometry hV₁ hV₂, kronQubit_mem_unitaryGroup hU₁ hU₂, ?_,
    l2_opNorm_unitary_kron_sub_le hU₁ hη₁ hη₂, ?_⟩
  · rw [hrot]
    exact isBlockDiag_kronQubit hbd₁ hbd₂
  · set B₁ := V₁ᴴ * (U₁ᴴ * H₁ * U₁) * V₁
    set B₂ := V₂ᴴ * (U₂ᴴ * H₂ * U₂) * V₂
    have hB1_norm : ‖B₁‖ ≤ ‖A₁‖ + ε₁ := by
      calc ‖B₁‖ = ‖(B₁ - A₁) + A₁‖ := by simp
        _ ≤ ‖B₁ - A₁‖ + ‖A₁‖ := norm_add_le _ _
        _ ≤ ε₁ + ‖A₁‖ := by gcongr
        _ = ‖A₁‖ + ε₁ := add_comm _ _
    have hVerr : (kronIsometry V₁ V₂)ᴴ *
        ((kronQubit U₁ U₂)ᴴ * kronQubit H₁ H₂ * kronQubit U₁ U₂) * kronIsometry V₁ V₂ -
          A₁ ⊗ₖ A₂ =
        (B₁ - A₁) ⊗ₖ A₂ + B₁ ⊗ₖ (B₂ - A₂) := by
      rw [hrot, kronIsometry_conjTranspose_mul_kronQubit_mul,
        kronecker_sub_left, kronecker_sub_right]
      abel
    rw [hVerr]
    calc ‖(B₁ - A₁) ⊗ₖ A₂ + B₁ ⊗ₖ (B₂ - A₂)‖
        ≤ ‖(B₁ - A₁) ⊗ₖ A₂‖ + ‖B₁ ⊗ₖ (B₂ - A₂)‖ := norm_add_le _ _
      _ = ‖B₁ - A₁‖ * ‖A₂‖ + ‖B₁‖ * ‖B₂ - A₂‖ := by
          rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
      _ ≤ ε₁ * ‖A₂‖ + (‖A₁‖ + ε₁) * ε₂ := by gcongr
      _ = ‖A₁‖ * ε₂ + ‖A₂‖ * ε₁ + ε₁ * ε₂ := by ring

/-- Existential form of the Tensor product rule (`thm:rules` part 4). -/
theorem embedding_tensorProduct {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ}
    {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂}
    (h₁ : IsEmbedding q₁ η₁ ε₁ H₁ A₁) (h₂ : IsEmbedding q₂ η₂ ε₂ H₂ A₂) :
    IsEmbedding (q₁ + q₂) (η₁ + η₂) (‖A₁‖ * ε₂ + ‖A₂‖ * ε₁ + ε₁ * ε₂)
      (kronQubit H₁ H₂) (A₁ ⊗ₖ A₂) := by
  rw [isEmbedding_def] at h₁ h₂
  rcases h₁ with ⟨V₁, U₁, hW₁⟩
  rcases h₂ with ⟨V₂, U₂, hW₂⟩
  exact (embedding_tensorProduct_with hW₁ hW₂).toIsEmbedding

/-- Combined statement of the four building rules (`thm:rules`, `main.tex:310-317`). -/
theorem rules_summary :
    (∀ {q : ℕ} {η ε₁ ε₂ : ℝ} {H₁ H₂ : QubitOp q}
        {ι : Type*} [Fintype ι] [DecidableEq ι] {A₁ A₂ : TargetOp ι}
        {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q},
        IsEmbeddingWith q η ε₁ H₁ A₁ V U → IsEmbeddingWith q η ε₂ H₂ A₂ V U →
        IsEmbeddingWith q η (ε₁ + ε₂) (H₁ + H₂) (A₁ + A₂) V U) ∧
    (∀ {q : ℕ} {η ε : ℝ} {H : QubitOp q}
        {ι : Type*} [Fintype ι] [DecidableEq ι] {A : TargetOp ι} (α : ℝ),
        IsEmbedding q η ε H A → IsEmbedding q η (|α| * ε) ((α : ℂ) • H) ((α : ℂ) • A)) ∧
    (∀ {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ} {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
        {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂},
        IsEmbedding q₁ η₁ ε₁ H₁ A₁ → IsEmbedding q₂ η₂ ε₂ H₂ A₂ →
        IsEmbedding (q₁ + q₂) (η₁ + η₂) (ε₁ + ε₂)
          (kronQubit H₁ 1 + kronQubit 1 H₂) (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂)) ∧
    (∀ {q₁ q₂ : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ} {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
        {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        {A₁ : TargetOp ι₁} {A₂ : TargetOp ι₂},
        IsEmbedding q₁ η₁ ε₁ H₁ A₁ → IsEmbedding q₂ η₂ ε₂ H₂ A₂ →
        IsEmbedding (q₁ + q₂) (η₁ + η₂) (‖A₁‖ * ε₂ + ‖A₂‖ * ε₁ + ε₁ * ε₂)
          (kronQubit H₁ H₂) (A₁ ⊗ₖ A₂)) :=
  ⟨fun h₁ h₂ ↦ embedding_addition_with h₁ h₂,
   fun α h ↦ embedding_multiplication h α,
   fun h₁ h₂ ↦ embedding_composition h₁ h₂,
   fun h₁ h₂ ↦ embedding_tensorProduct h₁ h₂⟩

/-! ### 4. Graph Product Identities (`rem:graph_vis`) -/

/-- Cartesian product adjacency identity (`rem:graph_vis`, `appendix.tex:93`):
`(G₁ □ G₂).adjMatrix R = G₁.adjMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.adjMatrix R`. -/
theorem adjMatrix_boxProd {α β R : Type*} [DecidableEq α] [DecidableEq β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [Semiring R] :
    (G₁ □ G₂).adjMatrix R = G₁.adjMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.adjMatrix R := by
  rw [SimpleGraph.adjMatrix_boxProd, Matrix.kroneckerSum_def]

/-- Tensor product adjacency identity (`rem:graph_vis`, `appendix.tex:93`):
`(G₁.tensorProd G₂).adjMatrix R = G₁.adjMatrix R ⊗ₖ G₂.adjMatrix R`. -/
theorem adjMatrix_tensorProd {α β R : Type*}
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [Semiring R] :
    (G₁.tensorProd G₂).adjMatrix R = G₁.adjMatrix R ⊗ₖ G₂.adjMatrix R :=
  SimpleGraph.adjMatrix_tensorProd G₁ G₂ R

/-- Cartesian product Laplacian identity used for lattice Laplacians:
`(G₁ □ G₂).lapMatrix R = G₁.lapMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.lapMatrix R`. -/
theorem lapMatrix_boxProd {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [Ring R] :
    (G₁ □ G₂).lapMatrix R = G₁.lapMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.lapMatrix R := by
  calc (G₁ □ G₂).lapMatrix R
      = (G₁ □ G₂).degMatrix R - (G₁ □ G₂).adjMatrix R := rfl
    _ = (G₁.degMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.degMatrix R) -
          (G₁.adjMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.adjMatrix R) := by
        rw [SimpleGraph.degMatrix_boxProd, adjMatrix_boxProd]
    _ = (G₁.degMatrix R - G₁.adjMatrix R) ⊗ₖ 1 + 1 ⊗ₖ (G₂.degMatrix R - G₂.adjMatrix R) := by
        rw [kronecker_sub_left, kronecker_sub_right]
        abel
    _ = G₁.lapMatrix R ⊗ₖ 1 + 1 ⊗ₖ G₂.lapMatrix R := rfl

end

end Papers.arxiv_2401_08550
