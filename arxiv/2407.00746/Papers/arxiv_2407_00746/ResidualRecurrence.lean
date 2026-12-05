module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2407_00746.Foundations

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-Recurrence PLSS Residual, Orthogonality, and Rectangular Finite Termination

This module formalizes the one-step short recurrence of the Projected Linear Systems Solver (PLSS)
with residual sketches (`plssResSeq`), proves its exact equivalence with the full block update
`plssUpdate` and the `2 × 2` saddle-point system, establishes pairwise residual orthogonality,
the sketched residual identity `S_{k+1}ᵀ r_k = ‖r_k‖₂² e_k`, pairwise `B`-orthogonality of updates,
and the sharp step bound `K ≤ min (Fintype.card m) (Fintype.card n)` for general nonsingular
symmetric weights `B`, proves unconditional breakdown-free finite termination in at most
`min (Fintype.card m) (Fintype.card n)` steps for SPD weights `B` on all consistent rectangular
systems `∃ xStar, A *ᵥ xStar = b`, and provides a `Fin 2` counterexample for Section 2.5.

## Main declarations

- **PLSS residual short recurrence and sketch matrices**:
  `Papers.«arxiv-2407.00746».PlssResState`, `Papers.«arxiv-2407.00746».plssResBeta`,
  `Papers.«arxiv-2407.00746».plssResGamma`, `Papers.«arxiv-2407.00746».plssResSeq`,
  `Papers.«arxiv-2407.00746».plssResSketch`, `Papers.«arxiv-2407.00746».plssResStepCoeff`.
- **Recurrence identities, residual orthogonality, and full-update equivalence**:
  `Papers.«arxiv-2407.00746».plssResSeq_residual`,
  `Papers.«arxiv-2407.00746».plssResSeq_mulVec_p`, `Papers.«arxiv-2407.00746».plssResSeq_w_zero`,
  `Papers.«arxiv-2407.00746».plssResSeq_w_succ`,
  `Papers.«arxiv-2407.00746».plssResSketch_transpose_mulVec_last`,
  `Papers.«arxiv-2407.00746».plssResSeq_properties`.
- **Finite termination for SPD and general symmetric weights**:
  `Papers.«arxiv-2407.00746».plssResSeq_nonBreakdown_of_posDef`,
  `Papers.«arxiv-2407.00746».plssResSeq_finite_termination_of_posDef`,
  `Papers.«arxiv-2407.00746».plssResSeq_finite_termination_of_posDef_of_injective_transpose`,
  `Papers.«arxiv-2407.00746».plssResSeq_finite_termination_of_square`.
- **Concrete rectangular witness and Section 2.5 erratum counterexample**:
  `Papers.«arxiv-2407.00746».plssResSeq_rectangular_overdetermined_witness`,
  `Papers.«arxiv-2407.00746».plssRes_sec25_gamma_literal_fails_fin_two`.

## Source correspondence

- `article.tex` (`arXiv:2407.00746v1`):
  - Section 2 (`\label{sec:plss}`, `\label{eq:sketch}`, `\label{eq:xsaddle}`, `\label{eq:saddle}`,
    lines 208–211, 245) and Section 2.2 (`\label{sec:finite}`): `plssResSeq_properties`,
    `plssResSeq_nonBreakdown_of_posDef`, `plssResSeq_finite_termination_of_posDef`,
    `plssResSeq_finite_termination_of_posDef_of_injective_transpose`,
    `plssResSeq_finite_termination_of_square`, `plssResSeq_rectangular_overdetermined_witness`.
  - Section 2.5 (`\label{sec:plssres}`, `\label{eq:orth}`, `\label{eq:pkShortW}`, line 420) and
    Section 3 (`\label{eq:notation}`): `PlssResState`, `plssResBeta`, `plssResGamma`, `plssResSeq`,
    `plssResSketch`, `plssResStepCoeff`, `plssResSeq_residual`, `plssResSeq_mulVec_p`,
    `plssResSeq_w_zero`, `plssResSeq_w_succ`, `plssResSketch_transpose_mulVec_last`,
    `plssResSeq_properties`, `plssRes_sec25_gamma_literal_fails_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Matrix

/-! ### 1. PLSS Residual Recurrence Definitions and Scalar Algebra -/

section ResidualDefs

variable {m n : Type*}

/-- State of the PLSS residual recurrence storing iterate `x`, step update `p`, and residual `r`. -/
@[ext]
structure PlssResState (m n : Type*) where
  /-- Current iterate `x_k : n → ℝ`. -/
  x : n → ℝ
  /-- Current step update `p_k : n → ℝ`. -/
  p : n → ℝ
  /-- Current residual `r_k : m → ℝ`. -/
  r : m → ℝ

/-- Scalar recurrence coefficient `β = 1 / (θ * φ / (ω * ω) - 1)`. -/
noncomputable def plssResBeta (θ φ ω : ℝ) : ℝ := 1 / (θ * φ / (ω * ω) - 1)

/-- Definitional formula for `plssResBeta`. -/
theorem plssResBeta_def (θ φ ω : ℝ) : plssResBeta θ φ ω = 1 / (θ * φ / (ω * ω) - 1) := rfl

/-- Simplified rational formula `plssResBeta θ φ ω = ω ^ 2 / (θ * φ - ω ^ 2)` when `ω ≠ 0`. -/
theorem plssResBeta_eq {θ φ ω : ℝ} (hω : ω ≠ 0) :
    plssResBeta θ φ ω = ω ^ 2 / (θ * φ - ω ^ 2) := by
  rw [plssResBeta_def, show θ * φ / (ω * ω) - 1 = (θ * φ - ω ^ 2) / ω ^ 2 by
    rw [← sq ω]; field_simp [hω], one_div_div]

/-- Scalar recurrence coefficient `γ = (θ / ω) * plssResBeta θ φ ω`. -/
noncomputable def plssResGamma (θ φ ω : ℝ) : ℝ := (θ / ω) * plssResBeta θ φ ω

/-- Definitional formula for `plssResGamma`. -/
theorem plssResGamma_def (θ φ ω : ℝ) : plssResGamma θ φ ω = (θ / ω) * plssResBeta θ φ ω := rfl

/-- Simplified rational formula `plssResGamma θ φ ω = θ * ω / (θ * φ - ω ^ 2)` when `ω ≠ 0`. -/
theorem plssResGamma_eq {θ φ ω : ℝ} (hω : ω ≠ 0) :
    plssResGamma θ φ ω = θ * ω / (θ * φ - ω ^ 2) := by
  rw [plssResGamma_def, plssResBeta_eq hω]; field_simp [hω]

/-- Short-recurrence PLSS residual iteration parameterized by weight `B` and inverse weight `W`. -/
noncomputable def plssResSeq [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) : ℕ → PlssResState m n
  | 0 => ⟨x₀, 0, residual A b x₀⟩
  | 1 =>
    let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀; let w₀ := W *ᵥ y₀
    let p₁ := ((r₀ ⬝ᵥ r₀) / (y₀ ⬝ᵥ w₀)) • w₀
    ⟨x₀ + p₁, p₁, r₀ - A *ᵥ p₁⟩
  | k + 2 =>
    let prev := plssResSeq B W A b x₀ (k + 1)
    let y := Aᵀ *ᵥ prev.r; let w := W *ᵥ y; let θ := prev.p ⬝ᵥ (B *ᵥ prev.p)
    let p' := plssResBeta θ (y ⬝ᵥ w) (prev.r ⬝ᵥ prev.r) • prev.p +
      plssResGamma θ (y ⬝ᵥ w) (prev.r ⬝ᵥ prev.r) • w
    ⟨prev.x + p', p', prev.r - A *ᵥ p'⟩

@[simp]
theorem plssResSeq_zero [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) : plssResSeq B W A b x₀ 0 = ⟨x₀, 0, residual A b x₀⟩ := rfl

/-- Step-1 formula for `plssResSeq`. -/
theorem plssResSeq_one [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) : plssResSeq B W A b x₀ 1 =
      let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀; let w₀ := W *ᵥ y₀
      let p₁ := ((r₀ ⬝ᵥ r₀) / (y₀ ⬝ᵥ w₀)) • w₀
      ⟨x₀ + p₁, p₁, r₀ - A *ᵥ p₁⟩ := rfl

/-- Inductive step formula (`k + 2`) for `plssResSeq`. -/
theorem plssResSeq_add_two [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (k : ℕ) : plssResSeq B W A b x₀ (k + 2) =
      let prev := plssResSeq B W A b x₀ (k + 1)
      let y := Aᵀ *ᵥ prev.r; let w := W *ᵥ y; let θ := prev.p ⬝ᵥ (B *ᵥ prev.p)
      let p' := plssResBeta θ (y ⬝ᵥ w) (prev.r ⬝ᵥ prev.r) • prev.p +
        plssResGamma θ (y ⬝ᵥ w) (prev.r ⬝ᵥ prev.r) • w
      ⟨prev.x + p', p', prev.r - A *ᵥ p'⟩ := rfl

/-- Residual sketch matrix `S_k = [r_0 | ... | r_{k-1}]` from the first `k` residuals. -/
noncomputable def plssResSketch [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (k : ℕ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun i j ↦ (plssResSeq B W A b x₀ j.1).r i

/-- Definitional formula for `plssResSketch`. -/
theorem plssResSketch_def [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (k : ℕ) :
    plssResSketch B W A b x₀ k = Matrix.of fun i j ↦ (plssResSeq B W A b x₀ j.1).r i := rfl

@[simp]
theorem plssResSketch_apply [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (k : ℕ) (i : m) (j : Fin k) :
    plssResSketch B W A b x₀ k i j = (plssResSeq B W A b x₀ j.1).r i := rfl

/-- Prefix submatrices of `plssResSketch` agree with smaller residual sketches. -/
theorem plssResSketch_prefixCols [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) {i k : ℕ} (hi : i ≤ k) :
    prefixCols (plssResSketch B W A b x₀ k) i hi = plssResSketch B W A b x₀ i := by
  ext r c; rw [prefixCols_apply, plssResSketch_apply, plssResSketch_apply]

/-- Step-`j` scalar multiplier `γ_j` on `W *ᵥ (Aᵀ *ᵥ r_j)`. -/
noncomputable def plssResStepCoeff [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) : ℕ → ℝ
  | 0 => let r₀ := (plssResSeq B W A b x₀ 0).r; (r₀ ⬝ᵥ r₀) / weightedNormSq W (Aᵀ *ᵥ r₀)
  | j + 1 =>
    let s := plssResSeq B W A b x₀ (j + 1)
    plssResGamma (weightedNormSq B s.p) (weightedNormSq W (Aᵀ *ᵥ s.r)) (s.r ⬝ᵥ s.r)

/-- Formula for `plssResStepCoeff` at `0`. -/
theorem plssResStepCoeff_zero [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) : plssResStepCoeff B W A b x₀ 0 =
      let r₀ := (plssResSeq B W A b x₀ 0).r; (r₀ ⬝ᵥ r₀) / weightedNormSq W (Aᵀ *ᵥ r₀) := rfl

/-- Formula for `plssResStepCoeff` at `j + 1`. -/
theorem plssResStepCoeff_succ [Fintype m] [Fintype n] (B W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (j : ℕ) : plssResStepCoeff B W A b x₀ (j + 1) =
      let s := plssResSeq B W A b x₀ (j + 1)
      plssResGamma (weightedNormSq B s.p) (weightedNormSq W (Aᵀ *ᵥ s.r)) (s.r ⬝ᵥ s.r) := rfl

end ResidualDefs

/-! ### 2. General Short-Recurrence Equivalence, Orthogonality, and Finite Termination -/

section ResidualTheory

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma dotProduct_self_nonneg' (v : m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_symm_mulVec_comm {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma inv_isSymm_of_isSymm [DecidableEq n] {B : Matrix n n ℝ} (hB_symm : B.IsSymm) :
    B⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB_symm.eq]

private lemma dotProduct_inv_transpose_mulVec_mulVec [DecidableEq n] {B W : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹) (A : Matrix m n ℝ)
    (u : m → ℝ) (v : n → ℝ) : (W *ᵥ (Aᵀ *ᵥ u)) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ (A *ᵥ v) := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  have hW_symm : W.IsSymm := hW ▸ inv_isSymm_of_isSymm hB_symm
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm.eq,
    Matrix.mulVec_mulVec, hW, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose]

private lemma dotProduct_mulVec_inv_transpose_comm [DecidableEq n] {B W : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hW : W = B⁻¹) (A : Matrix m n ℝ) (u v : m → ℝ) :
    u ⬝ᵥ (A *ᵥ (W *ᵥ (Aᵀ *ᵥ v))) = (A *ᵥ (W *ᵥ (Aᵀ *ᵥ u))) ⬝ᵥ v := by
  have hW_symm : W.IsSymm := hW ▸ inv_isSymm_of_isSymm hB_symm
  have hAW_symm : (A * W * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hW_symm.eq, Matrix.mul_assoc]
  rw [show A *ᵥ (W *ᵥ (Aᵀ *ᵥ v)) = (A * W * Aᵀ) *ᵥ v by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
    show A *ᵥ (W *ᵥ (Aᵀ *ᵥ u)) = (A * W * Aᵀ) *ᵥ u by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], dotProduct_comm _ v]
  exact dotProduct_symm_mulVec_comm hAW_symm u v

private lemma mulVec_plssResSketch_left (B W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (x₀ : n → ℝ) (k : ℕ) (c : Fin k → ℝ) :
    (W * Aᵀ * plssResSketch B W A b x₀ k) *ᵥ c =
      ∑ j : Fin k, c j • (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, plssResSketch_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ t : n, ∑ i : m, A i t * ∑ j : Fin k, (plssResSeq B W A b x₀ j.1).r i * c j =
      ∑ j : Fin k, c j * ∑ i : m, A i t * (plssResSeq B W A b x₀ j.1).r i := fun t ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]
  calc ∑ x : n, W a x * ∑ j : Fin k, c j * ∑ i : m, A i x * (plssResSeq B W A b x₀ j.1).r i
      = ∑ x : n, ∑ j : Fin k, c j * (W a x * ∑ i : m, A i x * (plssResSeq B W A b x₀ j.1).r i) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin k, ∑ x : n, c j * (W a x * ∑ i : m, A i x * (plssResSeq B W A b x₀ j.1).r i) :=
          Finset.sum_comm
    _ = ∑ j : Fin k, c j * ∑ x : n, W a x * ∑ i : m, A i x * (plssResSeq B W A b x₀ j.1).r i :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- At every step `k`, the `r` field of `plssResSeq` equals `residual A b x_k`. -/
theorem plssResSeq_residual (B W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ) :
    ∀ k : ℕ, (plssResSeq B W A b x₀ k).r = residual A b (plssResSeq B W A b x₀ k).x
  | 0 => by simp
  | 1 => by rw [plssResSeq_one]; dsimp only; rw [residual_add_update, residual_def]
  | k + 2 => by rw [plssResSeq_add_two]; dsimp only; rw [residual_add_update, plssResSeq_residual]

/-- At every step `k`, `A *ᵥ p_{k+1}` equals the residual difference `r_k - r_{k+1}`. -/
theorem plssResSeq_mulVec_p (B W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ) :
    ∀ k : ℕ, A *ᵥ (plssResSeq B W A b x₀ (k + 1)).p =
      (plssResSeq B W A b x₀ k).r - (plssResSeq B W A b x₀ (k + 1)).r
  | 0 => by rw [plssResSeq_one, plssResSeq_zero]; dsimp only; abel
  | t + 1 => by rw [plssResSeq_add_two]; dsimp only; abel

/-- Initial weighted gradient identity `W *ᵥ (Aᵀ *ᵥ r_0) = γ_0⁻¹ • p_1` when `γ_0 ≠ 0`. -/
theorem plssResSeq_w_zero (B W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ)
    (hγ : plssResStepCoeff B W A b x₀ 0 ≠ 0) :
    W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r) =
      (plssResStepCoeff B W A b x₀ 0)⁻¹ • (plssResSeq B W A b x₀ 1).p := by
  rw [plssResSeq_one, plssResStepCoeff_zero, plssResSeq_zero]; dsimp only
  rw [weightedNormSq_def, smul_smul, inv_mul_cancel₀, one_smul]
  simpa [plssResStepCoeff_zero, weightedNormSq_def] using hγ

/-- Step-`(t + 1)` weighted gradient identity expressing `W *ᵥ (Aᵀ *ᵥ r_{t+1})` as a linear
combination of `p_{t+2}` and `p_{t+1}` when `γ_{t+1} ≠ 0`. -/
theorem plssResSeq_w_succ (B W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ)
    (t : ℕ) (hγ : plssResStepCoeff B W A b x₀ (t + 1) ≠ 0) :
    W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ (t + 1)).r) =
      (plssResStepCoeff B W A b x₀ (t + 1))⁻¹ •
        ((plssResSeq B W A b x₀ (t + 2)).p -
          plssResBeta (weightedNormSq B (plssResSeq B W A b x₀ (t + 1)).p)
            (weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ (t + 1)).r))
            ((plssResSeq B W A b x₀ (t + 1)).r ⬝ᵥ (plssResSeq B W A b x₀ (t + 1)).r) •
            (plssResSeq B W A b x₀ (t + 1)).p) := by
  rw [plssResSeq_add_two, plssResStepCoeff_succ]; dsimp only
  rw [weightedNormSq_def, weightedNormSq_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀,
    one_smul]
  simpa [plssResStepCoeff_succ, weightedNormSq_def] using hγ

/-- Sketched residual simplification: when `r_k` is orthogonal to all previous residuals
`r_0, ..., r_{k-1}`, `(plssResSketch B W A b x₀ (k + 1))ᵀ *ᵥ r_k` simplifies to
`(r_k ⬝ᵥ r_k) • Pi.single (Fin.last k) 1`. -/
theorem plssResSketch_transpose_mulVec_last {B W : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {x₀ : n → ℝ} {k : ℕ}
    (horth : ∀ i < k, (plssResSeq B W A b x₀ i).r ⬝ᵥ (plssResSeq B W A b x₀ k).r = 0) :
    (plssResSketch B W A b x₀ (k + 1))ᵀ *ᵥ (plssResSeq B W A b x₀ k).r =
      ((plssResSeq B W A b x₀ k).r ⬝ᵥ (plssResSeq B W A b x₀ k).r) • Pi.single (Fin.last k) 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, plssResSketch_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = Fin.last k
  · subst hj; rw [Pi.single_eq_same, mul_one, Fin.val_last]
  · rw [Pi.single_eq_of_ne hj, mul_zero]
    exact horth j.1 (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (Fin.val_ne_of_ne hj))

private lemma plssResSeq_inductive_core [DecidableEq n] {B W : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹) (A : Matrix m n ℝ) (b : m → ℝ)
    (x₀ : n → ℝ) (K : ℕ)
    (hφ₀ : 1 ≤ K → weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r) ≠ 0)
    (hstep : ∀ j, 1 ≤ j → j < K →
      let s := plssResSeq B W A b x₀ j
      s.r ⬝ᵥ s.r ≠ 0 ∧
        weightedNormSq B s.p * weightedNormSq W (Aᵀ *ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2 ≠ 0) :
    ∀ k ≤ K,
      (∀ i < k, (plssResSeq B W A b x₀ i).r ⬝ᵥ (plssResSeq B W A b x₀ k).r = 0) ∧
      (k < K → (plssResSeq B W A b x₀ k).r ≠ 0) ∧
      (k < K → plssResStepCoeff B W A b x₀ k ≠ 0) ∧
      (1 ≤ k →
        weightedNormSq B (plssResSeq B W A b x₀ k).p =
          plssResStepCoeff B W A b x₀ (k - 1) *
            ((plssResSeq B W A b x₀ (k - 1)).r ⬝ᵥ (plssResSeq B W A b x₀ (k - 1)).r) ∧
        weightedNormSq B (plssResSeq B W A b x₀ k).p ≠ 0) ∧
      (1 ≤ k → ∀ i, 1 ≤ i → i < k →
        (plssResSeq B W A b x₀ i).p ⬝ᵥ (B *ᵥ (plssResSeq B W A b x₀ k).p) = 0) ∧
      (1 ≤ k → ∀ i < k,
        (plssResSeq B W A b x₀ i).r ⬝ᵥ (A *ᵥ (plssResSeq B W A b x₀ k).p) =
          if i = k - 1 then
            (plssResSeq B W A b x₀ (k - 1)).r ⬝ᵥ (plssResSeq B W A b x₀ (k - 1)).r
          else 0) ∧
      (1 ≤ k → ∃ c : Fin k → ℝ,
        (plssResSeq B W A b x₀ k).p = (W * Aᵀ * plssResSketch B W A b x₀ k) *ᵥ c) := by
  let s := plssResSeq B W A b x₀; let r (j : ℕ) := (s j).r; let p (j : ℕ) := (s j).p
  let θ (j : ℕ) := weightedNormSq B (p j); let ω (j : ℕ) := r j ⬝ᵥ r j
  let φ (j : ℕ) := weightedNormSq W (Aᵀ *ᵥ r j); let γ (j : ℕ) := plssResStepCoeff B W A b x₀ j
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkK; rcases k with _ | _ | t
    · have hr0 : 0 < K → r 0 ≠ 0 := fun hK hzero ↦
        hφ₀ hK (by
          rw [weightedNormSq_def, show (plssResSeq B W A b x₀ 0).r = r 0 from rfl, hzero]; simp)
      have hγ0 : 0 < K → γ 0 ≠ 0 := fun hK ↦ by
        have hω0 : ω 0 ≠ 0 := mt dotProduct_self_eq_zero.mp (hr0 hK)
        simpa [γ, plssResStepCoeff_zero, ω, r, s] using div_ne_zero hω0 (hφ₀ hK)
      exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hr0, hγ0, fun h ↦ absurd h (by omega),
        fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    · have h0 := ih 0 (by omega) (by omega)
      have hr0_ne : r 0 ≠ 0 := h0.2.1 (by omega)
      have hγ0_ne : γ 0 ≠ 0 := h0.2.2.1 (by omega)
      have hφ0_ne : φ 0 ≠ 0 := hφ₀ hkK
      have hω0_ne : ω 0 ≠ 0 := mt dotProduct_self_eq_zero.mp hr0_ne
      have hp1_eq : p 1 = γ 0 • (W *ᵥ (Aᵀ *ᵥ r 0)) := by
        simp only [p, s, plssResSeq_one, γ, plssResStepCoeff_zero, plssResSeq_zero, r,
          weightedNormSq_def]
      have hAp1 : ∀ i < 1, r i ⬝ᵥ (A *ᵥ p 1) = if i = 0 then ω 0 else 0 := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        simp only [↓reduceIte, hp1_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        rw [show r 0 ⬝ᵥ (A *ᵥ (W *ᵥ (Aᵀ *ᵥ r 0))) = φ 0 by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl]
        exact div_mul_cancel₀ (ω 0) hφ0_ne
      have horth1 : ∀ i < 1, r i ⬝ᵥ r 1 = 0 := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show r 1 = r 0 - A *ᵥ p 1 by
          rw [plssResSeq_mulVec_p B W A b x₀ 0]; change r 1 = r 0 - (r 0 - r 1); abel,
          dotProduct_sub, show r 0 ⬝ᵥ (A *ᵥ p 1) = ω 0 by simpa using hAp1 0 (by omega)]; simp [ω]
      have hr1_ne : 1 < K → r 1 ≠ 0 := fun hK hzero ↦
        (hstep 1 le_rfl hK).1 (by change r 1 ⬝ᵥ r 1 = 0; rw [hzero]; simp)
      have hθ1 : θ 1 = γ 0 * ω 0 ∧ θ 1 ≠ 0 := by
        have hθ1_eq : θ 1 = γ 0 * ω 0 := by
          change p 1 ⬝ᵥ (B *ᵥ p 1) = γ 0 * ω 0
          have hap : r 0 ⬝ᵥ (A *ᵥ p 1) = ω 0 := by simpa using hAp1 0 (by omega)
          nth_rw 1 [hp1_eq]
          rw [smul_dotProduct, smul_eq_mul,
            dotProduct_inv_transpose_mulVec_mulVec hB_symm hB_unit hW, hap]
        exact ⟨hθ1_eq, hθ1_eq ▸ mul_ne_zero hγ0_ne hω0_ne⟩
      have hγ1_ne : 1 < K → γ 1 ≠ 0 := fun hK ↦ by
        obtain ⟨hω1_ne, hden_ne⟩ := hstep 1 le_rfl hK
        change plssResGamma (θ 1) (φ 1) (ω 1) ≠ 0
        rw [plssResGamma_eq hω1_ne]; exact div_ne_zero (mul_ne_zero hθ1.2 hω1_ne) hden_ne
      have hrange1 : ∃ c : Fin 1 → ℝ, p 1 = (W * Aᵀ * plssResSketch B W A b x₀ 1) *ᵥ c :=
        ⟨fun _ ↦ γ 0, by rw [mulVec_plssResSketch_left, Fin.sum_univ_one]; exact hp1_eq⟩
      exact ⟨horth1, hr1_ne, hγ1_ne, fun _ ↦ hθ1, fun _ _ hi1 hi2 ↦ by omega,
        fun _ ↦ hAp1, fun _ ↦ hrange1⟩
    · have ht1 := ih (t + 1) (by omega) (by omega)
      have hγ_t1_ne : γ (t + 1) ≠ 0 := ht1.2.2.1 (by omega)
      obtain ⟨hω_t1_ne, hden_t1_ne⟩ := hstep (t + 1) (by omega) (by omega)
      obtain ⟨hθ_t1_eq, hθ_t1_ne⟩ := ht1.2.2.2.1 (by omega)
      let β₁ := plssResBeta (θ (t + 1)) (φ (t + 1)) (ω (t + 1))
      let γ₁ := plssResGamma (θ (t + 1)) (φ (t + 1)) (ω (t + 1))
      have hp_t2 : p (t + 2) = β₁ • p (t + 1) + γ₁ • (W *ᵥ (Aᵀ *ᵥ r (t + 1))) := by
        simp only [p, s, plssResSeq_add_two, β₁, γ₁, θ, φ, ω, r, weightedNormSq_def]
      have hβ₁ : β₁ = ω (t + 1) ^ 2 / (θ (t + 1) * φ (t + 1) - ω (t + 1) ^ 2) :=
        plssResBeta_eq hω_t1_ne
      have hγ₁ : γ₁ = θ (t + 1) * ω (t + 1) / (θ (t + 1) * φ (t + 1) - ω (t + 1) ^ 2) :=
        plssResGamma_eq hω_t1_ne
      have hAw_dot : ∀ i ≤ t, r i ⬝ᵥ (A *ᵥ (W *ᵥ (Aᵀ *ᵥ r (t + 1)))) =
          if i = t then -ω (t + 1) / γ t else 0 := fun i hi ↦ by
        have hγi_ne : γ i ≠ 0 := (ih i (by omega) (by omega)).2.2.1 (by omega)
        rw [dotProduct_mulVec_inv_transpose_comm hB_symm hW]
        cases i with
        | zero =>
          rw [plssResSeq_w_zero B W A b x₀ hγi_ne, Matrix.mulVec_smul, plssResSeq_mulVec_p,
            smul_dotProduct, smul_eq_mul, sub_dotProduct, ht1.1 0 (by omega), zero_sub]
          by_cases ht0 : t = 0
          · subst ht0; simp [γ, ω]; ring
          · simp only [Ne.symm ht0, ↓reduceIte]; rw [ht1.1 1 (by omega), neg_zero, mul_zero]
        | succ i' =>
          rw [plssResSeq_w_succ B W A b x₀ i' hγi_ne, Matrix.mulVec_smul, Matrix.mulVec_sub,
            Matrix.mulVec_smul, plssResSeq_mulVec_p, plssResSeq_mulVec_p, smul_dotProduct,
            sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_dotProduct,
            sub_dotProduct, ht1.1 i' (by omega), ht1.1 (i' + 1) (by omega)]
          by_cases hit : i' + 1 = t
          · rw [hit]; simp [γ, ω]; ring
          · simp only [hit, ↓reduceIte]; rw [ht1.1 (i' + 2) (by omega)]; ring
      have hAp2 : ∀ i < t + 2, r i ⬝ᵥ (A *ᵥ p (t + 2)) =
          if i = t + 1 then ω (t + 1) else 0 := fun i hi ↦ by
        rw [hp_t2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        by_cases hit1 : i = t + 1
        · subst hit1
          have hAp_prev : r (t + 1) ⬝ᵥ (A *ᵥ p (t + 1)) = -ω (t + 1) := by
            rw [plssResSeq_mulVec_p]; change r (t + 1) ⬝ᵥ (r t - r (t + 1)) = -ω (t + 1)
            rw [dotProduct_sub, dotProduct_comm (r (t + 1)) (r t), ht1.1 t (by omega), zero_sub]
          simp only [↓reduceIte, show r (t + 1) ⬝ᵥ (A *ᵥ (W *ᵥ (Aᵀ *ᵥ r (t + 1)))) = φ (t + 1) by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl, hAp_prev, hβ₁, hγ₁]
          have hden : θ (t + 1) * φ (t + 1) - ω (t + 1) ^ 2 ≠ 0 := hden_t1_ne
          field_simp [hden]; ring
        · simp only [hit1, ↓reduceIte]
          rw [ht1.2.2.2.2.2.1 (by omega) i (by omega), hAw_dot i (by omega)]
          by_cases hit : i = t
          · subst hit
            have hγt_ne : γ i ≠ 0 := (ih i (by omega) (by omega)).2.2.1 (by omega)
            have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
            rw [show (if i = i + 1 - 1 then (plssResSeq B W A b x₀ (i + 1 - 1)).r ⬝ᵥ
                (plssResSeq B W A b x₀ (i + 1 - 1)).r else 0) = ω i by simp [hsub, ω, r, s],
              show (if i = i then -ω (i + 1) / γ i else 0) = -ω (i + 1) / γ i by simp, hβ₁, hγ₁]
            have hθeq : θ (i + 1) = γ i * ω i := hθ_t1_eq.trans (by simp [hsub, γ, ω, r, s])
            have hden : θ (i + 1) * φ (i + 1) - ω (i + 1) ^ 2 ≠ 0 := hden_t1_ne
            rw [hθeq] at hden ⊢; field_simp [hden, hγt_ne]; ring
          · simp only [show i ≠ t + 1 - 1 by omega, hit, ↓reduceIte, mul_zero, add_zero]
      have horth2 : ∀ i < t + 2, r i ⬝ᵥ r (t + 2) = 0 := fun i hi ↦ by
        rw [show r (t + 2) = r (t + 1) - A *ᵥ p (t + 2) by
          rw [plssResSeq_mulVec_p]; change r (t + 2) = r (t + 1) - (r (t + 1) - r (t + 2)); abel,
          dotProduct_sub, hAp2 i hi]
        by_cases hit1 : i = t + 1
        · subst hit1; simp [ω]
        · simp only [hit1, ↓reduceIte, sub_zero]; exact ht1.1 i (by omega)
      have hr2_ne : t + 2 < K → r (t + 2) ≠ 0 := fun hK hzero ↦
        (hstep (t + 2) (by omega) hK).1 (by change r (t + 2) ⬝ᵥ r (t + 2) = 0; rw [hzero]; simp)
      have hB_orth2 : ∀ i, 1 ≤ i → i < t + 2 → p i ⬝ᵥ (B *ᵥ p (t + 2)) = 0 := fun i hi1 hi2 ↦ by
        obtain ⟨ci, hci⟩ := (ih i (by omega) (by omega)).2.2.2.2.2.2 hi1
        change p i = _ at hci; rw [hci, mulVec_plssResSketch_left, sum_dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [smul_dotProduct, smul_eq_mul, dotProduct_inv_transpose_mulVec_mulVec hB_symm hB_unit hW,
          hAp2 j.1 (by omega)]
        simp [show j.1 ≠ t + 1 by omega]
      have hθ2 : θ (t + 2) = γ (t + 1) * ω (t + 1) ∧ θ (t + 2) ≠ 0 := by
        have hθ2_eq : θ (t + 2) = γ (t + 1) * ω (t + 1) := by
          change p (t + 2) ⬝ᵥ (B *ᵥ p (t + 2)) = γ (t + 1) * ω (t + 1)
          have hap : r (t + 1) ⬝ᵥ (A *ᵥ p (t + 2)) = ω (t + 1) := by
            simpa using hAp2 (t + 1) (by omega)
          nth_rw 1 [hp_t2]
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            hB_orth2 (t + 1) (by omega) (by omega), mul_zero, zero_add,
            dotProduct_inv_transpose_mulVec_mulVec hB_symm hB_unit hW, hap]; rfl
        exact ⟨hθ2_eq, hθ2_eq ▸ mul_ne_zero hγ_t1_ne hω_t1_ne⟩
      have hγ2_ne : t + 2 < K → γ (t + 2) ≠ 0 := fun hK ↦ by
        obtain ⟨hω2_ne, hden2_ne⟩ := hstep (t + 2) (by omega) hK
        change plssResGamma (θ (t + 2)) (φ (t + 2)) (ω (t + 2)) ≠ 0
        rw [plssResGamma_eq hω2_ne]; exact div_ne_zero (mul_ne_zero hθ2.2 hω2_ne) hden2_ne
      have hrange2 : ∃ c : Fin (t + 2) → ℝ,
          p (t + 2) = (W * Aᵀ * plssResSketch B W A b x₀ (t + 2)) *ᵥ c := by
        obtain ⟨c1, hc1⟩ := ht1.2.2.2.2.2.2 (by omega)
        let c2 : Fin (t + 2) → ℝ := fun j ↦ if hj : j.1 < t + 1 then β₁ * c1 ⟨j.1, hj⟩ else γ₁
        refine ⟨c2, ?_⟩; rw [mulVec_plssResSketch_left, Fin.sum_univ_castSucc]
        have hcast : ∀ j : Fin (t + 1), c2 j.castSucc = β₁ * c1 j := fun j ↦ by
          dsimp only [c2]
          rw [dite_eq_left_of_eq_true (eq_true (by simpa [Fin.val_castSucc] using j.2))]; rfl
        rw [show c2 (Fin.last (t + 1)) = γ₁ by simp [c2], Fin.val_last,
          show (∑ j : Fin (t + 1),
              c2 j.castSucc • (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ (j.castSucc).1).r))) =
            ∑ j : Fin (t + 1),
              (β₁ * c1 j) • (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r)) from
            Finset.sum_congr rfl fun j _ ↦ by rw [hcast j, Fin.val_castSucc],
          hp_t2, show p (t + 1) = (W * Aᵀ * plssResSketch B W A b x₀ (t + 1)) *ᵥ c1 from hc1,
          mulVec_plssResSketch_left, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      exact ⟨horth2, hr2_ne, hγ2_ne, fun _ ↦ hθ2, fun _ ↦ hB_orth2, fun _ ↦ hAp2,
        fun _ ↦ hrange2⟩

private lemma injective_mulVec_of_weighted_orthog {α : Type*} [Fintype α] {k : ℕ}
    {M : Matrix α α ℝ} (hM_symm : M.IsSymm) (P : Matrix α (Fin k) ℝ)
    (hdiag : ∀ j : Fin k, P.col j ⬝ᵥ (M *ᵥ P.col j) ≠ 0)
    (horth : ∀ i j : Fin k, i < j → P.col i ⬝ᵥ (M *ᵥ P.col j) = 0) :
    Function.Injective P.mulVec := by
  intro u v huv
  have hd : P *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  ext i
  have h0 : (Pᵀ *ᵥ (M *ᵥ (P *ᵥ (u - v)))) i = 0 := by
    rw [hd, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply]
  have hcol : P *ᵥ (u - v) = ∑ j : Fin k, (u - v) j • P.col j := by
    ext a; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, mul_comm]
  have hsum : (Pᵀ *ᵥ (M *ᵥ (P *ᵥ (u - v)))) i =
      ∑ j : Fin k, (u - v) j * (P.col i ⬝ᵥ (M *ᵥ P.col j)) := by
    change P.col i ⬝ᵥ (M *ᵥ (P *ᵥ (u - v))) = _
    rw [hcol, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hsum, Finset.sum_eq_single i] at h0
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hdiag i))
  · intro j _ hji
    have hij : P.col i ⬝ᵥ (M *ᵥ P.col j) = 0 := by
      rcases lt_trichotomy i j with hij | rfl | hji'
      · exact horth i j hij
      · exact absurd rfl hji
      · rw [dotProduct_symm_mulVec_comm hM_symm]; exact horth j i hji'
    rw [hij, mul_zero]
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma isUnit_plssResSketch_schur [DecidableEq n] {B W : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (K : ℕ)
    (hφ₀ : 1 ≤ K → weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r) ≠ 0)
    (hstep : ∀ j, 1 ≤ j → j < K →
      let s := plssResSeq B W A b x₀ j
      s.r ⬝ᵥ s.r ≠ 0 ∧
        weightedNormSq B s.p * weightedNormSq W (Aᵀ *ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2 ≠ 0)
    {k : ℕ} (_hk1 : 1 ≤ k) (hkK : k ≤ K) :
    IsUnit ((plssResSketch B W A b x₀ k)ᵀ * A * W * Aᵀ * plssResSketch B W A b x₀ k) := by
  have hcore := plssResSeq_inductive_core hB_symm hB_unit hW A b x₀ K hφ₀ hstep
  let S := plssResSketch B W A b x₀ k; rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv; let d := u - v; let q : n → ℝ := (W * Aᵀ * S) *ᵥ d
  have hSq : Sᵀ *ᵥ (A *ᵥ q) = 0 := by
    simpa only [S, q, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      (by rw [Matrix.mulVec_sub, huv, sub_self] : (Sᵀ * A * W * Aᵀ * S) *ᵥ d = 0)
  have hrq : ∀ j : Fin k, (plssResSeq B W A b x₀ j.1).r ⬝ᵥ (A *ᵥ q) = 0 := fun j ↦ by
    simpa [S, Matrix.mulVec, dotProduct, Matrix.transpose_apply, plssResSketch_apply] using
      congrFun hSq j
  have hpq : ∀ i : Fin k, (plssResSeq B W A b x₀ (i.1 + 1)).p ⬝ᵥ (B *ᵥ q) = 0 := fun i ↦ by
    obtain ⟨ci, hci⟩ := (hcore (i.1 + 1) (by omega)).2.2.2.2.2.2 (by omega)
    rw [hci, mulVec_plssResSketch_left, sum_dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_inv_transpose_mulVec_mulVec hB_symm hB_unit hW,
      hrq ⟨j.1, by omega⟩, mul_zero]
  have hd_down : ∀ m : ℕ, ∀ (i : Fin k), k - i.1 ≤ m → d i = 0 := by
    intro m; induction m with
    | zero => intro i hi; omega
    | succ m ihm =>
      intro i hi; have h0 := hpq i
      rw [show q = ∑ j : Fin k, d j • (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r)) from
        mulVec_plssResSketch_left B W A b x₀ k d] at h0
      rw [show B *ᵥ ∑ j : Fin k, d j • (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r)) =
          ∑ j : Fin k, d j • (B *ᵥ (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r))) by
        simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul], dotProduct_sum] at h0
      have hterm : ∀ j : Fin k, (plssResSeq B W A b x₀ (i.1 + 1)).p ⬝ᵥ
          (d j • (B *ᵥ (W *ᵥ (Aᵀ *ᵥ (plssResSeq B W A b x₀ j.1).r)))) =
          d j * ((plssResSeq B W A b x₀ j.1).r ⬝ᵥ
            ((plssResSeq B W A b x₀ i.1).r - (plssResSeq B W A b x₀ (i.1 + 1)).r)) := fun j ↦ by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_symm_mulVec_comm hB_symm,
          dotProduct_inv_transpose_mulVec_mulVec hB_symm hB_unit hW, plssResSeq_mulVec_p]
      simp_rw [hterm] at h0
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          by_cases hsucc : j.1 = i.1 + 1
          · rw [ihm j (by omega), zero_mul]
          · rw [dotProduct_sub]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hj | hj
            · rw [(hcore i.1 (by omega)).1 j.1 hj,
                (hcore (i.1 + 1) (by omega)).1 j.1 (by omega), sub_zero, mul_zero]
            · rw [dotProduct_comm _ (plssResSeq B W A b x₀ i.1).r,
                (hcore j.1 (by omega)).1 i.1 (by omega),
                dotProduct_comm _ (plssResSeq B W A b x₀ (i.1 + 1)).r,
                (hcore j.1 (by omega)).1 (i.1 + 1) (by omega), sub_zero, mul_zero])
        (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem),
        dotProduct_sub, dotProduct_comm (plssResSeq B W A b x₀ i.1).r,
        (hcore (i.1 + 1) (by omega)).1 i.1 (by omega), sub_zero] at h0
      have hri : (plssResSeq B W A b x₀ i.1).r ≠ 0 :=
        (hcore i.1 (by omega)).2.1 (lt_of_lt_of_le i.isLt hkK)
      exact (mul_eq_zero.mp h0).resolve_right (mt dotProduct_self_eq_zero.mp hri)
  ext i; exact sub_eq_zero.mp (hd_down k i (Nat.sub_le k i.1))

/-- **Main PLSS residual short-recurrence theorem.** For any symmetric invertible `B` (`W = B⁻¹`)
and `K : ℕ`, assuming non-breakdown up to step `K`, every step `k ≤ K` satisfies:
1. pairwise residual orthogonality `r_i ⬝ᵥ r_k = 0` (`i < k`), and `r_j ≠ 0` and
   `plssResStepCoeff B W A b x₀ j ≠ 0` for `j < K`;
2. pairwise `B`-orthogonality of updates `p_i ⬝ᵥ (B *ᵥ p_k) = 0` (`1 ≤ i < k`);
3. the energy recurrence
   `weightedNormSq B p_k = plssResStepCoeff ... (k - 1) * (r_{k-1} ⬝ᵥ r_{k-1}) ≠ 0` (`1 ≤ k`);
4. exact equivalence with `plssUpdate W A S_k r_{k-1}`, invertibility of `S_kᵀ * A * W * Aᵀ * S_k`,
   and solvability of the saddle-point system;
5. full column rank of `S_K` and the sharp step bound
   `K ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem plssResSeq_properties [DecidableEq n] {B W : Matrix n n ℝ} (hB_symm : B.IsSymm)
    (hB_unit : IsUnit B) (hW : W = B⁻¹) (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ) (K : ℕ)
    (hφ₀ : 1 ≤ K → weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r) ≠ 0)
    (hstep : ∀ j, 1 ≤ j → j < K →
      let s := plssResSeq B W A b x₀ j
      s.r ⬝ᵥ s.r ≠ 0 ∧
        weightedNormSq B s.p * weightedNormSq W (Aᵀ *ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2 ≠ 0) :
    (∀ k ≤ K, ∀ i < k, (plssResSeq B W A b x₀ i).r ⬝ᵥ (plssResSeq B W A b x₀ k).r = 0) ∧
    (∀ j < K, (plssResSeq B W A b x₀ j).r ≠ 0) ∧
    (∀ j < K, plssResStepCoeff B W A b x₀ j ≠ 0) ∧
    (∀ k ≤ K, 1 ≤ k → ∀ i, 1 ≤ i → i < k →
      (plssResSeq B W A b x₀ i).p ⬝ᵥ (B *ᵥ (plssResSeq B W A b x₀ k).p) = 0) ∧
    (∀ k ≤ K, 1 ≤ k →
      weightedNormSq B (plssResSeq B W A b x₀ k).p =
        plssResStepCoeff B W A b x₀ (k - 1) *
          ((plssResSeq B W A b x₀ (k - 1)).r ⬝ᵥ (plssResSeq B W A b x₀ (k - 1)).r) ∧
      weightedNormSq B (plssResSeq B W A b x₀ k).p ≠ 0) ∧
    (∀ k ≤ K, 1 ≤ k →
      let S_k := plssResSketch B W A b x₀ k
      let s_prev := plssResSeq B W A b x₀ (k - 1)
      let s_k := plssResSeq B W A b x₀ k
      IsUnit (S_kᵀ * A * W * Aᵀ * S_k) ∧
      s_k.p = plssUpdate W A S_k s_prev.r ∧
      ∃ z : Fin k → ℝ,
        plssSaddleMatrix B A S_k *ᵥ Sum.elim s_k.p z =
          Sum.elim (0 : n → ℝ) (S_kᵀ *ᵥ s_prev.r)) ∧
    Function.Injective (plssResSketch B W A b x₀ K).mulVec ∧
    K ≤ min (Fintype.card m) (Fintype.card n) := by
  classical
  have hcore := plssResSeq_inductive_core hB_symm hB_unit hW A b x₀ K hφ₀ hstep
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  have hS_inj : Function.Injective (plssResSketch B W A b x₀ K).mulVec := by
    refine injective_mulVec_of_weighted_orthog Matrix.isSymm_one (plssResSketch B W A b x₀ K) ?_ ?_
    · intro j; rw [Matrix.one_mulVec]; simpa [dotProduct, Matrix.col_apply, plssResSketch_apply]
        using mt dotProduct_self_eq_zero.mp ((hcore j.1 (by omega)).2.1 j.2)
    · intro i j hij; rw [Matrix.one_mulVec]
      simpa [dotProduct, Matrix.col_apply, plssResSketch_apply] using
        (hcore j.1 (by omega)).1 i.1 hij
  have hK_le_m : K ≤ Fintype.card m := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective
        (f := (plssResSketch B W A b x₀ K).mulVecLin) (by rw [Matrix.coe_mulVecLin]; exact hS_inj)
  have hK_le_n : K ≤ Fintype.card n := by
    let P : Matrix n (Fin K) ℝ := Matrix.of fun a j ↦ (plssResSeq B W A b x₀ (j.1 + 1)).p a
    have hP_col : ∀ j : Fin K, P.col j = (plssResSeq B W A b x₀ (j.1 + 1)).p := fun _ ↦ rfl
    have hP_inj : Function.Injective P.mulVec := by
      refine injective_mulVec_of_weighted_orthog hB_symm P ?_ ?_
      · intro j; rw [hP_col, ← weightedNormSq_def]
        exact ((hcore (j.1 + 1) (by omega)).2.2.2.1 (by omega)).2
      · intro i j hij; rw [hP_col, hP_col]
        exact (hcore (j.1 + 1) (by omega)).2.2.2.2.1 (by omega) (i.1 + 1) (by omega)
          (Nat.add_lt_add_right hij 1)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective (f := P.mulVecLin)
        (by rw [Matrix.coe_mulVecLin]; exact hP_inj)
  refine ⟨fun k hk ↦ (hcore k hk).1, fun j hj ↦ (hcore j (by omega)).2.1 hj,
    fun j hj ↦ (hcore j (by omega)).2.2.1 hj,
    fun k hk ↦ (hcore k hk).2.2.2.2.1, fun k hk ↦ (hcore k hk).2.2.2.1, fun k hk hk1 ↦ ?_,
    hS_inj, le_min hK_le_m hK_le_n⟩
  intro S_k s_prev s_k
  have hSchur := isUnit_plssResSketch_schur hB_symm hB_unit hW A b x₀ K hφ₀ hstep hk1 hk
  obtain ⟨c, hc⟩ := (hcore k hk).2.2.2.2.2.2 hk1
  have hsaddle : plssSaddleMatrix B A S_k *ᵥ Sum.elim s_k.p (-c) =
      Sum.elim (0 : n → ℝ) (S_kᵀ *ᵥ s_prev.r) := by
    rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    have htop : B *ᵥ s_k.p + (Aᵀ * S_k) *ᵥ (-c) = 0 := by
      have hp_eq : s_k.p = (B⁻¹ * Aᵀ * S_k) *ᵥ c := by
        change (plssResSeq B W A b x₀ k).p = (B⁻¹ * Aᵀ * plssResSketch B W A b x₀ k) *ᵥ c
        rw [← hW]; exact hc
      rw [hp_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        show B * (B⁻¹ * Aᵀ * S_k) = (B * B⁻¹) * (Aᵀ * S_k) by simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mul, add_neg_cancel]
    have hbot : (S_kᵀ * A) *ᵥ s_k.p + (0 : Matrix (Fin k) (Fin k) ℝ) *ᵥ (-c) =
        S_kᵀ *ᵥ s_prev.r := by
      rw [Matrix.zero_mulVec, add_zero]; ext j
      rw [show ((S_kᵀ * A) *ᵥ s_k.p) j = (plssResSeq B W A b x₀ j.1).r ⬝ᵥ (A *ᵥ s_k.p) by
          rw [← Matrix.mulVec_mulVec]
          simp [S_k, Matrix.mulVec, dotProduct, Matrix.transpose_apply, plssResSketch_apply],
        show (S_kᵀ *ᵥ s_prev.r) j = (plssResSeq B W A b x₀ j.1).r ⬝ᵥ s_prev.r by
          simp [S_k, Matrix.mulVec, dotProduct, Matrix.transpose_apply, plssResSketch_apply],
        (hcore k hk).2.2.2.2.2.1 hk1 j.1 j.2]
      by_cases hj : j.1 = k - 1
      · simp [hj, s_prev]
      · simp only [hj, ↓reduceIte]; exact ((hcore (k - 1) (by omega)).1 j.1 (by omega)).symm
    ext (a | j)
    · exact congrFun htop a
    · exact congrFun hbot j
  have hSchurB : IsUnit (S_kᵀ * A * B⁻¹ * Aᵀ * S_k) := by rwa [← hW]
  have hp_upd : s_k.p = plssUpdate W A S_k s_prev.r := by
    have hprim := plssSaddle_primal_eq_plssUpdate hB_unit hSchurB hsaddle
    change (Sum.elim s_k.p (-c) ∘ Sum.inl) = plssUpdate B⁻¹ A S_k s_prev.r at hprim
    rw [show (Sum.elim s_k.p (-c) ∘ Sum.inl) = s_k.p from rfl] at hprim
    change s_k.p = plssUpdate W A S_k s_prev.r; rw [hW]; exact hprim
  exact ⟨hSchur, hp_upd, -c, hsaddle⟩

private lemma eq_zero_of_mem_range_of_transpose_mulVec_eq_zero {A : Matrix m n ℝ} {u : m → ℝ}
    (hu : u ∈ LinearMap.range A.mulVecLin) (hATu : Aᵀ *ᵥ u = 0) : u = 0 := by
  rcases hu with ⟨q, hq⟩
  refine dotProduct_self_eq_zero.mp ?_
  calc u ⬝ᵥ u
      = u ⬝ᵥ (A *ᵥ q) := by rw [← Matrix.mulVecLin_apply, hq]
    _ = q ⬝ᵥ (Aᵀ *ᵥ u) := (Matrix.dotProduct_transpose_mulVec A q u).symm
    _ = 0 := by rw [hATu, dotProduct_zero]

private lemma plssResSeq_r_mem_range {B W : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {xStar : n → ℝ} (hxStar : A *ᵥ xStar = b) (x₀ : n → ℝ) (j : ℕ) :
    (plssResSeq B W A b x₀ j).r ∈ LinearMap.range A.mulVecLin :=
  ⟨xStar - (plssResSeq B W A b x₀ j).x, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxStar, ← residual_def, ← plssResSeq_residual]⟩

/-- For positive definite `B` (`W = B⁻¹`) and any consistent rectangular system
`∃ xStar, A *ᵥ xStar = b`, no breakdown can occur up to step `K` as long as all earlier residuals
`r_0, ..., r_{K-1}` are nonzero. -/
theorem plssResSeq_nonBreakdown_of_posDef [DecidableEq n] {B W : Matrix n n ℝ} (hB : B.PosDef)
    (hW : W = B⁻¹) {A : Matrix m n ℝ} {b : m → ℝ} (hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b)
    (x₀ : n → ℝ) :
    ∀ K : ℕ, (∀ j < K, (plssResSeq B W A b x₀ j).r ≠ 0) →
      (1 ≤ K → 0 < weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r)) ∧
      (∀ j, 1 ≤ j → j < K →
        let s := plssResSeq B W A b x₀ j
        0 < s.r ⬝ᵥ s.r ∧
          0 < weightedNormSq B s.p * weightedNormSq W (Aᵀ *ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2) := by
  rcases hb with ⟨xStar, hxStar⟩
  have hB_symm : B.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hW_inj : Function.Injective W.mulVec := by
    simpa only [hW] using (Matrix.mulVec_injective_iff_isUnit).mpr hB.inv.isUnit
  intro K; induction K with
  | zero => intro _; exact ⟨fun h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega)⟩
  | succ k ih =>
    intro hnz; cases k with
    | zero =>
      refine ⟨fun _ ↦ weightedNormSq_pos_of_posDef (hW ▸ hB.inv) fun h ↦ (hnz 0 (by omega))
        (eq_zero_of_mem_range_of_transpose_mulVec_eq_zero (plssResSeq_r_mem_range hxStar x₀ 0) h),
        fun _ _ h ↦ absurd h (by omega)⟩
    | succ t =>
      obtain ⟨ih0, ihstep⟩ := ih (fun j hj ↦ hnz j (by omega))
      have hcore := plssResSeq_inductive_core hB_symm hB.isUnit hW A b x₀ (t + 1)
        (fun h ↦ (ih0 h).ne')
        (fun j hj1 hj2 ↦ ⟨(ihstep j hj1 hj2).1.ne', (ihstep j hj1 hj2).2.ne'⟩)
      refine ⟨fun _ ↦ ih0 (by omega), fun j hj1 hj2 ↦ ?_⟩
      by_cases hjt : j < t + 1
      · exact ihstep j hj1 hjt
      · obtain rfl : j = t + 1 := by omega
        let s := plssResSeq B W A b x₀ (t + 1)
        let ω := s.r ⬝ᵥ s.r; let θ := weightedNormSq B s.p; let φ := weightedNormSq W (Aᵀ *ᵥ s.r)
        have hω_pos : 0 < ω := lt_of_le_of_ne (dotProduct_self_nonneg' _)
          (Ne.symm (mt dotProduct_self_eq_zero.mp (hnz (t + 1) (by omega))))
        have hθ_pos : 0 < θ :=
          lt_of_le_of_ne (weightedNormSq_nonneg_of_posSemidef hB.posSemidef s.p)
            ((hcore (t + 1) le_rfl).2.2.2.1 (by omega) |>.2).symm
        obtain ⟨c, hc⟩ := (hcore (t + 1) le_rfl).2.2.2.2.2.2 (by omega)
        let w := W *ᵥ (Aᵀ *ᵥ s.r); let z := w + (ω / θ) • s.p
        have hz_ne : z ≠ 0 := by
          intro hz0
          let S_t := plssResSketch B W A b x₀ (t + 1)
          let u : m → ℝ := (-(ω / θ)) • (S_t *ᵥ c)
          have hw_eq : W *ᵥ (Aᵀ *ᵥ s.r) = W *ᵥ (Aᵀ *ᵥ u) := by
            calc W *ᵥ (Aᵀ *ᵥ s.r)
                = -(ω / θ) • s.p := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz0
              _ = -(ω / θ) • ((W * Aᵀ * S_t) *ᵥ c) := by rw [hc]
              _ = W *ᵥ (Aᵀ *ᵥ u) := by
                  dsimp only [u]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mul_assoc,
                    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hAT_diff : Aᵀ *ᵥ (s.r - u) = 0 := by
            rw [Matrix.mulVec_sub, sub_eq_zero]; exact hW_inj hw_eq
          have hu_mem : u ∈ LinearMap.range A.mulVecLin := by
            have hsum : S_t *ᵥ c = ∑ l : Fin (t + 1), c l • (plssResSeq B W A b x₀ l.1).r := by
              ext i; simp only [S_t, Matrix.mulVec, dotProduct, plssResSketch_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
            refine Submodule.smul_mem _ (-(ω / θ)) (hsum ▸ Submodule.sum_mem _ fun l _ ↦ ?_)
            exact Submodule.smul_mem _ (c l) (plssResSeq_r_mem_range hxStar x₀ l.1)
          have hr_eq : s.r = u := sub_eq_zero.mp
            (eq_zero_of_mem_range_of_transpose_mulVec_eq_zero
              (Submodule.sub_mem _ (plssResSeq_r_mem_range hxStar x₀ (t + 1)) hu_mem) hAT_diff)
          have hSr : S_tᵀ *ᵥ s.r = 0 := by
            ext j'; simpa [S_t, Matrix.mulVec, dotProduct, plssResSketch_apply] using
              (hcore (t + 1) le_rfl).1 j'.1 j'.2
          have hdot_zero : s.r ⬝ᵥ s.r = 0 := by
            have h1 : s.r ⬝ᵥ s.r = (-(ω / θ) • (S_t *ᵥ c)) ⬝ᵥ s.r := congrArg (· ⬝ᵥ s.r) hr_eq
            rw [h1, smul_dotProduct, smul_eq_mul, dotProduct_comm, Matrix.dotProduct_mulVec]
            change -(ω / θ) * ((s.r ᵥ* S_t) ⬝ᵥ c) = 0
            rw [← Matrix.mulVec_transpose, hSr, zero_dotProduct, mul_zero]
          exact hω_pos.ne' hdot_zero
        have hz_pos : 0 < weightedNormSq B z := weightedNormSq_pos_of_posDef hB hz_ne
        have hdot_sp_w : s.p ⬝ᵥ (B *ᵥ w) = -ω := by
          rw [dotProduct_symm_mulVec_comm hB_symm,
            dotProduct_inv_transpose_mulVec_mulVec hB_symm hB.isUnit hW, plssResSeq_mulVec_p,
            dotProduct_sub, dotProduct_comm s.r, (hcore (t + 1) le_rfl).1 t (by omega), zero_sub]
        have hdot_w_Bw : w ⬝ᵥ (B *ᵥ w) = φ := by
          rw [dotProduct_inv_transpose_mulVec_mulVec hB_symm hB.isUnit hW]
          change s.r ⬝ᵥ (A *ᵥ (W *ᵥ (Aᵀ *ᵥ s.r))) = weightedNormSq W (Aᵀ *ᵥ s.r)
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, weightedNormSq_def]
        have hz_eq : weightedNormSq B z = (θ * φ - ω ^ 2) / θ := by
          rw [weightedNormSq_def]; dsimp only [z]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdot_w_Bw,
            dotProduct_symm_mulVec_comm hB_symm w s.p, hdot_sp_w,
            show s.p ⬝ᵥ (B *ᵥ s.p) = θ from rfl]
          field_simp [hθ_pos.ne']; ring
        rw [hz_eq, div_pos_iff_of_pos_right hθ_pos] at hz_pos
        exact ⟨hω_pos, hz_pos⟩

/-- **Unconditional finite termination for SPD `B` on consistent rectangular systems:** for positive
definite `B` (`W = B⁻¹`) and any consistent linear system `∃ xStar, A *ᵥ xStar = b` (square,
overdetermined, underdetermined, or rank-deficient), `plssResSeq` reaches `r_k = 0` and
`A *ᵥ x_k = b` in at most `min (Fintype.card m) (Fintype.card n)` steps with all prior residuals
nonzero. -/
theorem plssResSeq_finite_termination_of_posDef [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.PosDef) (hW : W = B⁻¹) {A : Matrix m n ℝ} {b : m → ℝ}
    (hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b) (x₀ : n → ℝ) :
    ∃ k ≤ min (Fintype.card m) (Fintype.card n),
      (∀ j < k, (plssResSeq B W A b x₀ j).r ≠ 0) ∧
      (plssResSeq B W A b x₀ k).r = 0 ∧
      A *ᵥ (plssResSeq B W A b x₀ k).x = b := by
  classical
  have hB_symm : B.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  let M := min (Fintype.card m) (Fintype.card n)
  have hex : ∃ k : ℕ, (plssResSeq B W A b x₀ k).r = 0 := by
    by_contra hnone; push Not at hnone
    have hnb := plssResSeq_nonBreakdown_of_posDef hB hW hb x₀ (M + 1) fun j _ ↦ hnone j
    have hle := (plssResSeq_properties hB_symm hB.isUnit hW A b x₀ (M + 1) (fun h ↦ (hnb.1 h).ne')
      (fun j hj1 hj2 ↦ ⟨(hnb.2 j hj1 hj2).1.ne', (hnb.2 j hj1 hj2).2.ne'⟩)).2.2.2.2.2.2.2
    omega
  let k := Nat.find hex
  have hk_zero : (plssResSeq B W A b x₀ k).r = 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, (plssResSeq B W A b x₀ j).r ≠ 0 := fun j hj ↦ Nat.find_min hex hj
  have hnb := plssResSeq_nonBreakdown_of_posDef hB hW hb x₀ k hk_min
  have hk_le : k ≤ min (Fintype.card m) (Fintype.card n) :=
    (plssResSeq_properties hB_symm hB.isUnit hW A b x₀ k (fun h ↦ (hnb.1 h).ne')
      (fun j hj1 hj2 ↦ ⟨(hnb.2 j hj1 hj2).1.ne', (hnb.2 j hj1 hj2).2.ne'⟩)).2.2.2.2.2.2.2
  exact ⟨k, hk_le, hk_min, hk_zero,
    (residual_eq_zero_iff A b _).mp ((plssResSeq_residual B W A b x₀ k).symm.trans hk_zero)⟩

/-- Corollary of `plssResSeq_finite_termination_of_posDef` when `Aᵀ.mulVec` is injective (full row
rank), guaranteeing consistency for every right-hand side `b : m → ℝ` and termination in at most
`min (Fintype.card m) (Fintype.card n)` steps. -/
theorem plssResSeq_finite_termination_of_posDef_of_injective_transpose [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.PosDef) (hW : W = B⁻¹) {A : Matrix m n ℝ}
    (hAT : Function.Injective Aᵀ.mulVec) (b : m → ℝ) (x₀ : n → ℝ) :
    ∃ k ≤ min (Fintype.card m) (Fintype.card n),
      (∀ j < k, (plssResSeq B W A b x₀ j).r ≠ 0) ∧
      (plssResSeq B W A b x₀ k).r = 0 ∧
      A *ᵥ (plssResSeq B W A b x₀ k).x = b := by
  classical
  refine plssResSeq_finite_termination_of_posDef hB hW
    ⟨((Aᵀ * A).pinv * Aᵀ) *ᵥ b, ?_⟩ x₀
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_pinv_transpose_mul_self_mul_transpose_eq_one hAT, Matrix.one_mulVec]

/-- **Finite termination for general symmetric invertible `B` on square nonsingular `A`:** if
`plssResSeq` runs without breakdown up to step `N = Fintype.card n`, then `r_N = 0` and
`x_N = A⁻¹ *ᵥ b`. -/
theorem plssResSeq_finite_termination_of_square [DecidableEq n] {B W : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹) {A : Matrix n n ℝ}
    (hA : IsUnit A) (b x₀ : n → ℝ)
    (hφ₀ : 1 ≤ Fintype.card n → weightedNormSq W (Aᵀ *ᵥ (plssResSeq B W A b x₀ 0).r) ≠ 0)
    (hstep : ∀ j, 1 ≤ j → j < Fintype.card n →
      let s := plssResSeq B W A b x₀ j
      s.r ⬝ᵥ s.r ≠ 0 ∧
        weightedNormSq B s.p * weightedNormSq W (Aᵀ *ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2 ≠ 0) :
    (plssResSeq B W A b x₀ (Fintype.card n)).r = 0 ∧
      (plssResSeq B W A b x₀ (Fintype.card n)).x = A⁻¹ *ᵥ b := by
  let N := Fintype.card n
  have hprops := plssResSeq_properties hB_symm hB_unit hW A b x₀ N hφ₀ hstep
  let S_N := plssResSketch B W A b x₀ N
  have hS_surj : Function.Surjective S_N.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_fintype_fun_eq_card, N])).mp
      (by rw [Matrix.coe_mulVecLin]; exact hprops.2.2.2.2.2.2.1)
  obtain ⟨u, hu⟩ := hS_surj (plssResSeq B W A b x₀ N).r
  have hSNr : S_Nᵀ *ᵥ (plssResSeq B W A b x₀ N).r = 0 := by
    ext j; simpa [S_N, Matrix.mulVec, dotProduct, plssResSketch_apply] using
      hprops.1 N le_rfl j.1 j.2
  have hr_zero : (plssResSeq B W A b x₀ N).r = 0 := dotProduct_self_eq_zero.mp <|
    calc (plssResSeq B W A b x₀ N).r ⬝ᵥ (plssResSeq B W A b x₀ N).r
        = (S_N *ᵥ u) ⬝ᵥ (plssResSeq B W A b x₀ N).r := by rw [← Matrix.mulVecLin_apply, hu]
      _ = u ⬝ᵥ (S_Nᵀ *ᵥ (plssResSeq B W A b x₀ N).r) := by
            rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
      _ = 0 := by rw [hSNr, dotProduct_zero]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hAx : A *ᵥ (plssResSeq B W A b x₀ N).x = b :=
    (residual_eq_zero_iff A b _).mp ((plssResSeq_residual B W A b x₀ N).symm.trans hr_zero)
  exact ⟨hr_zero, by
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
      using congrArg (A⁻¹ *ᵥ ·) hAx⟩

end ResidualTheory

/-! ### 3. Concrete Rectangular Witness and Section 2.5 Erratum Counterexample -/

section Witnesses

private lemma finTwo_diag_isUnit (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    IsUnit (Matrix.diagonal ![a, c]) := by
  refine ⟨⟨Matrix.diagonal ![a, c], Matrix.diagonal ![a⁻¹, c⁻¹], ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc]

/-- Non-degenerate rectangular (`3 × 2`, `m > n`) witness where `Aᵀ.mulVec` is not injective yet
`A *ᵥ ![1, 1] = b` is consistent: `plssResSeq` with `B = W = 1` terminates in
`≤ min (Fintype.card (Fin 3)) (Fintype.card (Fin 2)) = 2` steps at an exact solution of `Ax = b`. -/
theorem plssResSeq_rectangular_overdetermined_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 3 → ℝ := ![1, 2, 3]; let x₀ : Fin 2 → ℝ := 0
    B.PosDef ∧ ¬ Function.Injective Aᵀ.mulVec ∧ A *ᵥ ![1, 1] = b ∧
      ∃ k ≤ min (Fintype.card (Fin 3)) (Fintype.card (Fin 2)),
        (∀ j < k, (plssResSeq B W A b x₀ j).r ≠ 0) ∧
        (plssResSeq B W A b x₀ k).r = 0 ∧
        A *ᵥ (plssResSeq B W A b x₀ k).x = b := by
  intro A B W b x₀
  have hB : B.PosDef := Matrix.PosDef.one
  have hnot_inj : ¬ Function.Injective Aᵀ.mulVec := fun hinj ↦ by
    have hker : Aᵀ *ᵥ (![1, 1, -1] : Fin 3 → ℝ) = Aᵀ *ᵥ 0 := by
      ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    have h0 := congrFun (hinj hker) 0; norm_num at h0
  have hcons : A *ᵥ ![1, 1] = b := by
    ext i; fin_cases i <;> simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hB, hnot_inj, hcons,
    plssResSeq_finite_termination_of_posDef hB (by simp [B, W]) ⟨![1, 1], hcons⟩ x₀⟩

/-- **Unscaled `γ` coefficient counterexample on `Fin 2`.** On `A = diagonal ![1, 2]`, `B = W = 1`,
`b = ![1, 1]`, `x₀ = 0`, at step `k = 2` we have `ω₁ = 18 / 25 ≠ 1` and `φ₁ = 9 / 5 ≠ 1`. The
scaled coefficient `γ₁ = plssResGamma θ₁ φ₁ ω₁ = 5 / 8` recovers `plssUpdate W A S₂ r₁` and yields
`r₂ = 0`, whereas `γ₁_lit = 1 / (1 - (ω₁ * ω₁) / (θ₁ * φ₁)) = 25 / 16` differs from `γ₁`, fails to
match `plssUpdate W A S₂ r₁`, breaks residual orthogonality (`r₁ ⬝ᵥ r₂_lit ≠ 0`), and leaves
`r₂_lit = ![-9 / 16, 9 / 4] ≠ 0`. -/
theorem plssRes_sec25_gamma_literal_fails_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1, 1]; let x₀ : Fin 2 → ℝ := 0
    let s₁ := plssResSeq B W A b x₀ 1; let s₂ := plssResSeq B W A b x₀ 2
    let S₂ := plssResSketch B W A b x₀ 2
    let θ₁ := weightedNormSq B s₁.p; let ω₁ := s₁.r ⬝ᵥ s₁.r
    let φ₁ := weightedNormSq W (Aᵀ *ᵥ s₁.r); let β₁ := plssResBeta θ₁ φ₁ ω₁
    let γ₁ := plssResGamma θ₁ φ₁ ω₁; let γ₁_lit := 1 / (1 - (ω₁ * ω₁) / (θ₁ * φ₁))
    let p₂_lit := β₁ • s₁.p + γ₁_lit • (W *ᵥ (Aᵀ *ᵥ s₁.r)); let r₂_lit := s₁.r - A *ᵥ p₂_lit
    B.PosDef ∧ IsUnit A ∧ s₂.p = plssUpdate W A S₂ s₁.r ∧ s₂.r = 0 ∧ s₂.x = ![1, 1 / 2] ∧
      γ₁ = 5 / 8 ∧ γ₁_lit = 25 / 16 ∧ γ₁_lit ≠ γ₁ ∧ p₂_lit ≠ plssUpdate W A S₂ s₁.r ∧
      r₂_lit = ![-9 / 16, 9 / 4] ∧ r₂_lit ≠ 0 ∧ s₁.r ⬝ᵥ r₂_lit ≠ 0 := by
  intro A B W b x₀ s₁ s₂ S₂ θ₁ ω₁ φ₁ β₁ γ₁ γ₁_lit p₂_lit r₂_lit
  have hB : B.PosDef := Matrix.PosDef.one
  have hA : IsUnit A := finTwo_diag_isUnit 1 2 (by norm_num) (by norm_num)
  have hs1 : s₁ = ⟨![2 / 5, 4 / 5], ![2 / 5, 4 / 5], ![3 / 5, -3 / 5]⟩ := by
    change plssResSeq B W A b x₀ 1 = _; rw [plssResSeq_one]; dsimp only
    have hy0 : Aᵀ *ᵥ ![1, 1] = ![1, 2] := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    rw [show residual A b x₀ = ![1, 1] by simp [residual_def, b, x₀], hy0]
    simp only [W, Matrix.one_mulVec,
      show (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] = 2 by simp [dotProduct, Fin.sum_univ_two]; norm_num,
      show (![1, 2] : Fin 2 → ℝ) ⬝ᵥ ![1, 2] = 5 by simp [dotProduct, Fin.sum_univ_two]; norm_num]
    ext i <;> fin_cases i <;> simp [x₀, A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hθ1 : θ₁ = 4 / 5 := by
    rw [show θ₁ = _ from weightedNormSq_def B s₁.p, hs1]
    simp [B, dotProduct, Fin.sum_univ_two]; norm_num
  have hω1 : ω₁ = 18 / 25 := by dsimp [ω₁]; rw [hs1]; simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hy1 : Aᵀ *ᵥ s₁.r = ![3 / 5, -6 / 5] := by
    rw [hs1]; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hφ1 : φ₁ = 9 / 5 := by
    rw [show φ₁ = _ from weightedNormSq_def W (Aᵀ *ᵥ s₁.r), hy1]
    simp [W, dotProduct, Fin.sum_univ_two]; norm_num
  have hβ1 : β₁ = 9 / 16 := by dsimp [β₁]; rw [hθ1, hω1, hφ1, plssResBeta_eq (by norm_num)]; ring
  have hγ1 : γ₁ = 5 / 8 := by dsimp [γ₁]; rw [hθ1, hω1, hφ1, plssResGamma_eq (by norm_num)]; ring
  have hγ1_lit : γ₁_lit = 25 / 16 := by dsimp [γ₁_lit]; rw [hθ1, hω1, hφ1]; norm_num
  have hs2 : s₂ = ⟨![1, 1 / 2], ![3 / 5, -3 / 10], 0⟩ := by
    change plssResSeq B W A b x₀ 2 = _; rw [plssResSeq_add_two]; dsimp only
    rw [show (plssResSeq B W A b x₀ 1).p ⬝ᵥ (B *ᵥ (plssResSeq B W A b x₀ 1).p) = θ₁ from rfl,
      show (plssResSeq B W A b x₀ 1).r ⬝ᵥ (plssResSeq B W A b x₀ 1).r = ω₁ from rfl,
      show Aᵀ *ᵥ (plssResSeq B W A b x₀ 1).r = Aᵀ *ᵥ s₁.r from rfl, hy1,
      show (![3 / 5, -6 / 5] : Fin 2 → ℝ) ⬝ᵥ (W *ᵥ ![3 / 5, -6 / 5]) = φ₁ by
        rw [← hy1, ← weightedNormSq_def],
      show plssResBeta θ₁ φ₁ ω₁ = β₁ from rfl, show plssResGamma θ₁ φ₁ ω₁ = γ₁ from rfl,
      hβ1, hγ1, show plssResSeq B W A b x₀ 1 = s₁ from rfl, hs1, show W = 1 from rfl,
      Matrix.one_mulVec]
    ext i <;> fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hp2_upd : s₂.p = plssUpdate W A S₂ s₁.r :=
    ((plssResSeq_properties Matrix.isSymm_one isUnit_one
      (show W = B⁻¹ from (Matrix.inv_eq_right_inv (mul_one 1)).symm) A b x₀ 2
      (fun _ ↦ by
        rw [weightedNormSq_def, plssResSeq_zero]
        simp [residual_def, b, x₀, A, W, mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
      (fun j hj1 hj2 ↦ by
        obtain rfl : j = 1 := by omega
        change ω₁ ≠ 0 ∧ θ₁ * φ₁ - ω₁ ^ 2 ≠ 0; rw [hθ1, hω1, hφ1]; norm_num)).2.2.2.2.2.1
      2 le_rfl (by omega)).2.1
  have hr2_lit : r₂_lit = ![-9 / 16, 9 / 4] := by
    dsimp only [r₂_lit, p₂_lit]; rw [hβ1, hγ1_lit, hy1, hs1]; simp only [W, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hp2_ne : p₂_lit ≠ plssUpdate W A S₂ s₁.r := fun h ↦ by
    have hr_eq : r₂_lit = 0 := by
      dsimp only [r₂_lit]; rw [congrArg (A *ᵥ ·) (h.trans hp2_upd.symm), hs2, hs1]
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hr2_lit] at hr_eq; have h0 := congrFun hr_eq 0; norm_num at h0
  exact ⟨hB, hA, hp2_upd, by rw [hs2], by rw [hs2], hγ1, hγ1_lit, by rw [hγ1, hγ1_lit]; norm_num,
    hp2_ne, hr2_lit, fun h ↦ by rw [hr2_lit] at h; have h0 := congrFun h 0; norm_num at h0,
    by rw [hs1, hr2_lit]; simp [dotProduct, Fin.sum_univ_two]; norm_num⟩

end Witnesses

end Papers.arxiv_2407_00746
