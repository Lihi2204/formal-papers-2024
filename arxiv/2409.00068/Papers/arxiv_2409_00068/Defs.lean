module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Conti, "An alternative formulation of
   attention pooling function in translation", arXiv:2409.00068 (v1),
   https://arxiv.org/abs/2409.00068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Attention Pooling, Structured Head Families, and Entrywise L1 Matrix Norm

This module formalizes the foundational definitions and basic properties from Sections 1 and 2 of
Eddie Conti, *"An alternative formulation of attention pooling function in translation"*,
`arXiv:2409.00068v1` (`main.tex`, lines 48–205).

## Main declarations

- `Papers.«arxiv-2409.00068».attentionPool`: General attention pooling output
  `∑ i, α i • g (v i)` for weights `α` and value map `g`.
- `Papers.«arxiv-2409.00068».softmaxAttentionWeight`: Softmax attention weights
  `exp ⟪q, kᵢ⟫ / ∑ l, exp ⟪q, kₗ⟫` via `Finset.softmax`, together with simplex weight membership
  (`softmaxAttentionWeight_isSimplexWeight`, `softmaxAttentionWeight_toStdSimplex`).
- `Papers.«arxiv-2409.00068».scaledDotProductAttention`: Scaled dot-product self-attention score
  matrix `Softmax(Q Kᵀ / √k)` with row-wise simplex and `[0, 1]` entry bounds.
- `Papers.«arxiv-2409.00068».structuredAttentionScores`: Alternative score matrix `Iₙ * P + E`.
- `Papers.«arxiv-2409.00068».isPositionalHead`, `Papers.«arxiv-2409.00068».isSyntacticHead`,
  `Papers.«arxiv-2409.00068».isRareTokenHead`, `Papers.«arxiv-2409.00068».isStructuredHead`:
  The three structured head matrix families `Σ₁`, `Σ₂`, `Σ₃`, and `Σ = Σ₁ ∪ Σ₂ ∪ Σ₃`, together
  with inclusion in the `w`-band matrix class `Matrix.IsBanded w w` (`isStructuredHead_isBanded`).
- `Papers.«arxiv-2409.00068».entrywiseL1Norm`: The entrywise `ℓ¹` norm `∑ i, ∑ j, |M i j|` on
  `Matrix (Fin n) (Fin n) ℝ`, its normed-space axioms, and topological equivalence with the
  standard elementwise sup-norm (`continuous_entrywiseL1Norm`).

## Source correspondence

- `main.tex:52-71`: `attentionPool`, `softmaxAttentionWeight`, `dotProductAttentionWeight`.
- `main.tex:114-116, 281-283`: `scaledDotProductAttention`.
- `main.tex:125-192`: `structuredAttentionScores`, `isPositionalHead`, `isSyntacticHead`,
  `rareTokenBlockMatrix`, `isRareTokenHead`, `isStructuredHead`.
- `main.tex:199-205`: `entrywiseL1Norm` and its normed vector space properties.

## Formalization notes

- Normalized dot-product attention (`main.tex:66`) requires a nonzero denominator `C ≠ 0`, made
  explicit in `sum_dotProductAttentionWeight` and `dotProductAttentionWeight_isSimplexWeight`.
-/

@[expose] public section

namespace Papers.arxiv_2409_00068

open Finset Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Attention pooling and simplex properties (`main.tex:52-71`) -/

/-- General attention pooling output `∑ i, α i • g (v i)` for a query's attention weights `α`,
a linear value transformation `g`, and key-paired value vectors `v`. -/
def attentionPool {m d : ℕ} (α : Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin m, α i • g (v i)

/-- Unfolding lemma for `attentionPool`. -/
theorem attentionPool_def {m d : ℕ} (α : Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    attentionPool α g v = ∑ i : Fin m, α i • g (v i) := rfl

/-- Softmax attention pooling weights `α(q, kᵢ) = exp ⟪q, kᵢ⟫ / ∑ l, exp ⟪q, kₗ⟫` for query
vector `q` and key vectors `k`. -/
noncomputable def softmaxAttentionWeight {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  (univ : Finset (Fin m)).softmax (fun l ↦ inner ℝ q (k l))

/-- Unfolding lemma for `softmaxAttentionWeight`. -/
theorem softmaxAttentionWeight_def {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) :
    softmaxAttentionWeight q k = (univ : Finset (Fin m)).softmax (fun l ↦ inner ℝ q (k l)) := rfl

/-- Entrywise evaluation of `softmaxAttentionWeight`. -/
@[simp]
theorem softmaxAttentionWeight_apply {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    softmaxAttentionWeight q k i =
      Real.exp (inner ℝ q (k i)) / ∑ l : Fin m, Real.exp (inner ℝ q (k l)) :=
  Finset.softmax_apply univ (fun l ↦ inner ℝ q (k l)) i

/-- Softmax attention weights are nonnegative. -/
theorem softmaxAttentionWeight_nonneg {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    0 ≤ softmaxAttentionWeight q k i :=
  Finset.softmax_nonneg univ (fun l ↦ inner ℝ q (k l)) i

/-- Softmax attention weights are at most `1`. -/
theorem softmaxAttentionWeight_le_one {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    softmaxAttentionWeight q k i ≤ 1 :=
  Finset.softmax_le_one (fun l ↦ inner ℝ q (k l)) (mem_univ i)

/-- For a nonempty key sequence (`[NeZero m]`), softmax attention weights sum to `1`. -/
theorem sum_softmaxAttentionWeight {m d : ℕ} [NeZero m] (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, softmaxAttentionWeight q k i = 1 :=
  Finset.sum_softmax univ_nonempty (fun l ↦ inner ℝ q (k l))

/-- For a nonempty key sequence (`[NeZero m]`), softmax attention weights form a convex
combination (`Finset.IsSimplexWeightOn`). -/
theorem softmaxAttentionWeight_isSimplexWeight {m d : ℕ} [NeZero m]
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin m → EuclideanSpace ℝ (Fin d)) :
    (univ : Finset (Fin m)).IsSimplexWeightOn (softmaxAttentionWeight q k) :=
  Finset.isSimplexWeightOn_softmax univ_nonempty (fun l ↦ inner ℝ q (k l))

/-- Canonical `Convexity.StdSimplex` element induced by `softmaxAttentionWeight` when `0 < m`. -/
noncomputable def softmaxAttentionWeightStdSimplex {m d : ℕ} [NeZero m]
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin m → EuclideanSpace ℝ (Fin d)) :
    Convexity.StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm (softmaxAttentionWeight q k)
  nonneg i := softmaxAttentionWeight_nonneg q k i
  total := by
    rw [Finsupp.sum_fintype]
    · exact sum_softmaxAttentionWeight q k
    · intro _; rfl

/-- Normalized dot-product attention pooling weights `⟪q, kᵢ⟫ / ∑ l, ⟪q, kₗ⟫`. -/
noncomputable def dotProductAttentionWeight {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun i ↦ inner ℝ q (k i) / ∑ l : Fin m, inner ℝ q (k l)

/-- Unfolding lemma for `dotProductAttentionWeight`. -/
theorem dotProductAttentionWeight_def {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) :
    dotProductAttentionWeight q k =
      fun i ↦ inner ℝ q (k i) / ∑ l : Fin m, inner ℝ q (k l) := rfl

/-- Entrywise evaluation of `dotProductAttentionWeight`. -/
@[simp]
theorem dotProductAttentionWeight_apply {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    dotProductAttentionWeight q k i =
      inner ℝ q (k i) / ∑ l : Fin m, inner ℝ q (k l) := rfl

/-- When the normalizing constant `C = ∑ i, ⟪q, kᵢ⟫` is nonzero, normalized dot-product weights
sum to `1`. -/
theorem sum_dotProductAttentionWeight {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d))
    (hC : ∑ l : Fin m, inner ℝ q (k l) ≠ 0) :
    ∑ i : Fin m, dotProductAttentionWeight q k i = 1 := by
  simp only [dotProductAttentionWeight_apply, ← sum_div]
  exact div_self hC

/-- When `⟪q, kᵢ⟫ ≥ 0` for all `i` and `C = ∑ l, ⟪q, kₗ⟫ > 0`, normalized dot-product attention
weights form a convex combination (`Finset.IsSimplexWeightOn`). -/
theorem dotProductAttentionWeight_isSimplexWeight {m d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (k : Fin m → EuclideanSpace ℝ (Fin d))
    (hnonneg : ∀ i : Fin m, 0 ≤ inner ℝ q (k i))
    (hpos : 0 < ∑ l : Fin m, inner ℝ q (k l)) :
    (univ : Finset (Fin m)).IsSimplexWeightOn (dotProductAttentionWeight q k) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun i _ ↦ div_nonneg (hnonneg i) hpos.le,
    sum_dotProductAttentionWeight q k hpos.ne'⟩

/-- Scaled dot-product self-attention score matrix `Softmax(Q Kᵀ / √k)` for query and key
matrices `Q, K : Matrix (Fin n) (Fin k) ℝ`. -/
noncomputable def scaledDotProductAttention {n k : ℕ}
    (Q K : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (univ : Finset (Fin n)).softmax (fun l ↦ (Q * Kᵀ) i l / Real.sqrt k) j

/-- Unfolding lemma for `scaledDotProductAttention`. -/
theorem scaledDotProductAttention_def {n k : ℕ} (Q K : Matrix (Fin n) (Fin k) ℝ) :
    scaledDotProductAttention Q K =
      Matrix.of fun i j ↦
        (univ : Finset (Fin n)).softmax (fun l ↦ (Q * Kᵀ) i l / Real.sqrt k) j := rfl

/-- Entrywise evaluation of `scaledDotProductAttention`. -/
@[simp]
theorem scaledDotProductAttention_apply {n k : ℕ} (Q K : Matrix (Fin n) (Fin k) ℝ)
    (i j : Fin n) :
    scaledDotProductAttention Q K i j =
      (univ : Finset (Fin n)).softmax (fun l ↦ (Q * Kᵀ) i l / Real.sqrt k) j := rfl

/-- Every entry of `scaledDotProductAttention Q K` lies in `[0, 1]`. -/
theorem scaledDotProductAttention_mem_unitInterval {n k : ℕ} (Q K : Matrix (Fin n) (Fin k) ℝ)
    (i j : Fin n) :
    scaledDotProductAttention Q K i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [scaledDotProductAttention_apply]
  exact ⟨Finset.softmax_nonneg univ _ j, Finset.softmax_le_one _ (mem_univ j)⟩

/-- Each row of `scaledDotProductAttention Q K` forms a simplex weight vector when `0 < n`. -/
theorem scaledDotProductAttention_row_isSimplexWeight {n k : ℕ} [NeZero n]
    (Q K : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (univ : Finset (Fin n)).IsSimplexWeightOn (scaledDotProductAttention Q K i) := by
  rw [Finset.isSimplexWeightOn_iff]
  refine ⟨fun j _ ↦ (scaledDotProductAttention_mem_unitInterval Q K i j).1, ?_⟩
  simp only [scaledDotProductAttention_apply]
  exact Finset.sum_softmax univ_nonempty _

/-! ### Alternative attention formulation and structured head families (`main.tex:125-192`) -/

/-- Alternative attention score matrix `f(P, E) = Iₙ * P + E` (`main.tex:125`). -/
def structuredAttentionScores {n : ℕ}
    (P E : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) * P + E

/-- Unfolding lemma for `structuredAttentionScores`. -/
theorem structuredAttentionScores_def {n : ℕ} (P E : Matrix (Fin n) (Fin n) ℝ) :
    structuredAttentionScores P E = (1 : Matrix (Fin n) (Fin n) ℝ) * P + E := rfl

/-- Simplification `Iₙ * P + E = P + E` for `structuredAttentionScores`. -/
@[simp]
theorem structuredAttentionScores_eq_add {n : ℕ} (P E : Matrix (Fin n) (Fin n) ℝ) :
    structuredAttentionScores P E = P + E := by
  rw [structuredAttentionScores_def, Matrix.one_mul]

/-- Alternative attention value output `(Iₙ * P + E) * V` (`main.tex:129`). -/
def structuredAttentionOutput {n d : ℕ}
    (P E : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  structuredAttentionScores P E * V

/-- Unfolding lemma for `structuredAttentionOutput`. -/
theorem structuredAttentionOutput_def {n d : ℕ}
    (P E : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) :
    structuredAttentionOutput P E V = structuredAttentionScores P E * V := rfl

/-- Positional head family `Σ₁ = {Iₙ}` (`main.tex:138`). -/
def isPositionalHead {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P = 1

/-- Unfolding lemma for `isPositionalHead`. -/
theorem isPositionalHead_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    isPositionalHead P = (P = 1) := rfl

/-- Characterization of `isPositionalHead`. -/
@[simp]
theorem isPositionalHead_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    isPositionalHead P ↔ P = 1 := Iff.rfl

/-- Every positional head matrix is `w`-banded for every bandwidth `w : ℕ`. -/
theorem isPositionalHead_isBanded {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isPositionalHead P) (w : ℕ) : P.IsBanded w w := by
  rw [hP]
  exact Matrix.IsBanded.one n w w

/-- Every positional head matrix has entries in `[0, 1]`. -/
theorem isPositionalHead_mem_unitInterval {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isPositionalHead P) (i j : Fin n) : P i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hP, Matrix.one_apply]
  split_ifs <;> norm_num

/-- Syntactic head family `Σ₂(w)` (`main.tex:177-191`): a matrix obtained from a `w`-banded
matrix `B` by zeroing out a subset of entries (dropout). -/
def isSyntacticHead {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsBanded w w ∧ ∀ i j : Fin n, P i j = B i j ∨ P i j = 0

/-- Unfolding lemma for `isSyntacticHead`. -/
theorem isSyntacticHead_def {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) :
    isSyntacticHead w P =
      ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsBanded w w ∧ ∀ i j : Fin n, P i j = B i j ∨ P i j = 0 :=
  rfl

/-- Every syntactic head matrix in `Σ₂(w)` is `w`-banded. -/
theorem isSyntacticHead_isBanded {n w : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isSyntacticHead w P) : P.IsBanded w w := by
  rcases hP with ⟨B, hB, hdrop⟩
  intro i j hgt
  rcases hdrop i j with h1 | h0
  · rw [h1]; exact hB i j hgt
  · exact h0

/-- Single-token rare-token block matrix `diag(I_{d₁}, R, I_{d₂})` (`main.tex:154-175`), where
the `w₁ × w₁` block `R` has `1`s in local column `c : Fin w₁` and `0`s elsewhere. -/
def rareTokenBlockMatrix {n : ℕ} (d₁ w₁ : ℕ) (c : Fin w₁) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if d₁ ≤ i.val ∧ i.val < d₁ + w₁ then
      (if j.val = d₁ + c.val then 1 else 0)
    else
      (if i = j then 1 else 0)

/-- Unfolding lemma for `rareTokenBlockMatrix`. -/
theorem rareTokenBlockMatrix_def {n : ℕ} (d₁ w₁ : ℕ) (c : Fin w₁) :
    rareTokenBlockMatrix (n := n) d₁ w₁ c =
      Matrix.of fun i j ↦
        if d₁ ≤ i.val ∧ i.val < d₁ + w₁ then
          (if j.val = d₁ + c.val then 1 else 0)
        else
          (if i = j then 1 else 0) := rfl

/-- Entrywise evaluation of `rareTokenBlockMatrix`. -/
@[simp]
theorem rareTokenBlockMatrix_apply {n : ℕ} (d₁ w₁ : ℕ) (c : Fin w₁) (i j : Fin n) :
    rareTokenBlockMatrix (n := n) d₁ w₁ c i j =
      if d₁ ≤ i.val ∧ i.val < d₁ + w₁ then
        (if j.val = d₁ + c.val then 1 else 0)
      else
        (if i = j then 1 else 0) := rfl

/-- Any `rareTokenBlockMatrix` with window size `w₁ ≤ w + 1` is `w`-banded (`main.tex:192`). -/
theorem rareTokenBlockMatrix_isBanded {n d₁ w₁ w : ℕ} (c : Fin w₁) (hw : w₁ ≤ w + 1) :
    (rareTokenBlockMatrix (n := n) d₁ w₁ c).IsBanded w w := by
  intro i j hgt
  simp only [rareTokenBlockMatrix_apply]
  split_ifs with hi hj hij
  · exfalso
    have hc : c.val < w₁ := c.isLt
    omega
  · rfl
  · subst hij
    omega
  · rfl

/-- Every entry of `rareTokenBlockMatrix` is `0` or `1`, hence lies in `[0, 1]`. -/
theorem rareTokenBlockMatrix_mem_unitInterval {n d₁ w₁ : ℕ} (c : Fin w₁) (i j : Fin n) :
    rareTokenBlockMatrix (n := n) d₁ w₁ c i j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [rareTokenBlockMatrix_apply]
  split_ifs <;> norm_num

/-- Rare-token head family `Σ₃(w)` (`main.tex:146-175, 192`). -/
def isRareTokenHead {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (d₁ w₁ : ℕ) (c : Fin w₁), w₁ ≤ w + 1 ∧ P = rareTokenBlockMatrix d₁ w₁ c

/-- Unfolding lemma for `isRareTokenHead`. -/
theorem isRareTokenHead_def {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) :
    isRareTokenHead w P =
      ∃ (d₁ w₁ : ℕ) (c : Fin w₁), w₁ ≤ w + 1 ∧ P = rareTokenBlockMatrix d₁ w₁ c := rfl

/-- Every rare-token head matrix in `Σ₃(w)` is `w`-banded. -/
theorem isRareTokenHead_isBanded {n w : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isRareTokenHead w P) : P.IsBanded w w := by
  rcases hP with ⟨d₁, w₁, c, hw, rfl⟩
  exact rareTokenBlockMatrix_isBanded c hw

/-- Every rare-token head matrix has entries in `[0, 1]`. -/
theorem isRareTokenHead_mem_unitInterval {n w : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isRareTokenHead w P) (i j : Fin n) : P i j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hP with ⟨d₁, w₁, c, _, rfl⟩
  exact rareTokenBlockMatrix_mem_unitInterval c i j

/-- Union of the three structured head matrix families `Σ(w) = Σ₁ ∪ Σ₂(w) ∪ Σ₃(w)`
(`main.tex:142`). -/
def isStructuredHead {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  isPositionalHead P ∨ isSyntacticHead w P ∨ isRareTokenHead w P

/-- Unfolding lemma for `isStructuredHead`. -/
theorem isStructuredHead_def {n : ℕ} (w : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) :
    isStructuredHead w P =
      (isPositionalHead P ∨ isSyntacticHead w P ∨ isRareTokenHead w P) := rfl

/-- Every matrix in `Σ(w) = Σ₁ ∪ Σ₂(w) ∪ Σ₃(w)` is `w`-banded (`main.tex:192`). -/
theorem isStructuredHead_isBanded {n w : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : isStructuredHead w P) : P.IsBanded w w := by
  rcases hP with h1 | h2 | h3
  · exact isPositionalHead_isBanded h1 w
  · exact isSyntacticHead_isBanded h2
  · exact isRareTokenHead_isBanded h3

/-! ### Entrywise `ℓ¹` matrix norm (`main.tex:199-205`) -/

/-- Entrywise `1`-norm `|M|₁ = ∑ i, ∑ j, |M i j|` on `Matrix (Fin n) (Fin n) ℝ` (`main.tex:200`). -/
def entrywiseL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

/-- Unfolding lemma for `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm M = ∑ i : Fin n, ∑ j : Fin n, |M i j| := rfl

/-- Nonnegativity of `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entrywiseL1Norm M :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `entrywiseL1Norm` of the zero matrix is `0`. -/
@[simp]
theorem entrywiseL1Norm_zero (n : ℕ) :
    entrywiseL1Norm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [entrywiseL1Norm_def]

/-- Definiteness: `entrywiseL1Norm M = 0` if and only if `M = 0`. -/
theorem entrywiseL1Norm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, entrywiseL1Norm_zero]⟩
  ext i j
  have hi : ∑ j' : Fin n, |M i j'| = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i (mem_univ i)
  have hij : |M i j| = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j (mem_univ j)
  exact abs_eq_zero.mp hij

/-- `entrywiseL1Norm` is invariant under negation. -/
@[simp]
theorem entrywiseL1Norm_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm (-M) = entrywiseL1Norm M := by
  simp [entrywiseL1Norm_def]

/-- Absolute homogeneity of `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm (c • M) = |c| * entrywiseL1Norm M := by
  simp only [entrywiseL1Norm_def, Matrix.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]

/-- Triangle inequality for `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm (A + B) ≤ entrywiseL1Norm A + entrywiseL1Norm B := by
  simp only [entrywiseL1Norm_def, Matrix.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)

/-- Triangle inequality for differences in `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_sub_le {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm (A - C) ≤ entrywiseL1Norm (A - B) + entrywiseL1Norm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact entrywiseL1Norm_add_le (A - B) (B - C)

/-- Each entry's absolute value is bounded by `entrywiseL1Norm M`. -/
theorem abs_entry_le_entrywiseL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ entrywiseL1Norm M := by
  calc |M i j|
      ≤ ∑ j' : Fin n, |M i j'| :=
        single_le_sum (fun j' _ ↦ abs_nonneg (M i j')) (mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, |M i' j'| :=
        single_le_sum (fun i' _ ↦ sum_nonneg fun j' _ ↦ abs_nonneg (M i' j')) (mem_univ i)

/-- The elementwise matrix sup-norm is bounded above by `entrywiseL1Norm`. -/
theorem norm_le_entrywiseL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ entrywiseL1Norm M := by
  rw [Matrix.norm_le_iff (entrywiseL1Norm_nonneg M)]
  intro i j
  rw [Real.norm_eq_abs]
  exact abs_entry_le_entrywiseL1Norm M i j

/-- `entrywiseL1Norm M` is bounded above by `n^2 * ‖M‖`. -/
theorem entrywiseL1Norm_le_mul_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseL1Norm M ≤ (n * n : ℝ) * ‖M‖ := by
  have hterm : ∀ i j : Fin n, |M i j| ≤ ‖M‖ := fun i j ↦ by
    rw [← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm M
  calc entrywiseL1Norm M
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖M‖ :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = (n * n : ℝ) * ‖M‖ := by
        simp [mul_assoc]

/-- `entrywiseL1Norm` is continuous with respect to the standard topology on
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_entrywiseL1Norm (n : ℕ) :
    Continuous (entrywiseL1Norm (n := n)) := by
  unfold entrywiseL1Norm
  fun_prop

end Papers.arxiv_2409_00068
