module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2408_08294.InterlacingAndMain

import PaperLib.Analysis.Matrix.BlockSVD
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ridge Regularization in the Generalized Aliasing Decomposition

Formalizes the L²-regularization (ridge regression) analysis of the Generalized Aliasing
Decomposition (`arXiv:2408.08294`, Section `\ref{sec:discussion}`, "Regularization",
`main.tex:1037–1082`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.08294».ridgeDesignMatrix`,
  `Papers.«arxiv-2408.08294».ridgeResponseVec`,
  `Papers.«arxiv-2408.08294».ridgeTopLeftPinv`: augmented design matrix
  `M̃_TM = [M_TM; √(n * λ) I_m]`, augmented target `ỹ = [y; 0]`, and truncated top-left
  pseudoinverse block `(M̃_TM⁺)_T`.
- `Papers.«arxiv-2408.08294».ridgeObjective_eq_augmented`,
  `Papers.«arxiv-2408.08294».ridgeTopLeftPinv_mulVec_eq_pinv_mulVec_ridgeResponseVec`,
  `Papers.«arxiv-2408.08294».ridgeObjective_minimizer_iff`,
  `Papers.«arxiv-2408.08294».ridgeObjective_unique_minimizer`: augmented least-squares
  equivalence, normal equations `(Mᵀ M + n * λ I_m) θ̂ = Mᵀ y`, closed form, and unique
  global minimality of `θ̂ = (M̃_TM⁺)_T y`.
- `Papers.«arxiv-2408.08294».ridgeDesignMatrix_transpose_mul_self`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_ridgeDesignMatrix_transpose_mul_self`,
  `Papers.«arxiv-2408.08294».singularValues_ridgeDesignMatrix_eq`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_ridgeDesignMatrix_eq`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_ridgeDesignMatrix_le`: Gram identity
  `M̃ᵀ M̃ = Mᵀ M + n * λ I_m`, shifted eigenvalues, exact singular values `√(σ_i² + n * λ)`,
  and sharp operator-norm bound `‖M̃_TM⁺‖ ≤ (√(n * λ))⁻¹`.
- `Papers.«arxiv-2408.08294».l2_opNorm_ridgeAliasing_le`,
  `Papers.«arxiv-2408.08294».l2_opNorm_ridgeDataInsufficiency_le`,
  `Papers.«arxiv-2408.08294».tendsto_ridgeTopLeftPinv_mul_zero`,
  `Papers.«arxiv-2408.08294».tendsto_ridgeDataInsufficiency_one`: operator-norm bounds on
  `Ã = (M̃_TM⁺)_T M_TU` and `P̃_N = I_m - (M̃_TM⁺)_T M_TM`, and `λ → ∞` convergence `P̃_N → I_m`.
- `Papers.«arxiv-2408.08294».erratum_ridge_gram_shape_counterexample`,
  `Papers.«arxiv-2408.08294».erratum_ridge_singularValue_shift_counterexample`,
  `Papers.«arxiv-2408.08294».erratum_ridge_pinvNorm_formula_counterexample`: non-degenerate
  (`n = 2`) counterexamples documenting the corrected Gram product, singular values, and `‖M̃_TM⁺‖`.

## Source correspondence

- Section `\ref{sec:discussion}` ("Regularization", `\label{eq:2-regularize-as-LM}`,
  `main.tex:1037–1082`): all definitions, bounds, convergence theorems, and erratum counterexamples
  above.

## Formalization notes

- `main.tex:1051` writes `-\tMTM^+ \MTM` for the top-right aliasing block of `Ẽ_θ` (the unmodeled
  block is `-\tMTM^+ \MTU`, as written in prose at `main.tex:1055`).
- `main.tex:1058` writes `M̃ M̃ᵀ = M Mᵀ + nλ I_m` (dimension mismatch unless `n = m`; the true
  identity is `M̃ᵀ M̃ = Mᵀ M + nλ I_m`, and `(M̃ M̃ᵀ).toBlocks₁₁ = M Mᵀ ≠ M Mᵀ + nλ I_n`).
- `main.tex:1060–1064` asserts shifted singular values `σ_i + √(nλ)` and
  `‖M̃⁺‖ = (‖M⁺‖⁻¹ + √(nλ))⁻¹` instead of `√(σ_i² + nλ)` and
  `‖M̃⁺‖ = (√(σ_{m-1}(M)² + nλ))⁻¹` (`= (√(nλ))⁻¹` if rank `< m`).
-/

public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2408_08294

/-! ### 1. Augmented Design Matrix, Objective Equivalence, and Unique Minimizer -/

section RidgeDefinitionsAndOptimality

/-- Augmented design matrix `M̃_TM = [M_TM; √(n * λ) I_m] : Matrix (Fin n ⊕ Fin m) (Fin m) ℝ`
for L²-regularized (ridge) regression on `n` training points and `m` parameters. -/
@[expose] noncomputable def ridgeDesignMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun r j ↦
    Sum.elim (fun i ↦ M i j) (fun k ↦ if k = j then Real.sqrt ((n : ℝ) * lam) else 0) r

/-- Augmented target vector `ỹ = [y; 0] : EuclideanSpace ℝ (Fin n ⊕ Fin m)`. -/
@[expose] noncomputable def ridgeResponseVec {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim y.ofLp (fun _ ↦ 0))

/-- Truncated top-left inverse block `(M̃_TM⁺)_T : Matrix (Fin m) (Fin n) ℝ` extracting the action
of `M̃_TM⁺` on the training labels `y ∈ ℝⁿ` (`ỹ = [y; 0]`). -/
@[expose] noncomputable def ridgeTopLeftPinv {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (ridgeDesignMatrix M lam).pinv i (Sum.inl j)

/-- Defining equation for `ridgeDesignMatrix`. -/
theorem ridgeDesignMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    ridgeDesignMatrix M lam =
      Matrix.of fun r j ↦
        Sum.elim (fun i ↦ M i j) (fun k ↦ if k = j then Real.sqrt ((n : ℝ) * lam) else 0) r :=
  rfl

/-- Defining equation for `ridgeResponseVec`. -/
theorem ridgeResponseVec_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ridgeResponseVec (m := m) y = WithLp.toLp 2 (Sum.elim y.ofLp (fun _ ↦ 0)) := rfl

/-- Defining equation for `ridgeTopLeftPinv`. -/
theorem ridgeTopLeftPinv_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    ridgeTopLeftPinv M lam =
      Matrix.of fun i j ↦ (ridgeDesignMatrix M lam).pinv i (Sum.inl j) := rfl

@[simp, grind =]
theorem ridgeDesignMatrix_inl {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) (i : Fin n) (j : Fin m) :
    ridgeDesignMatrix M lam (Sum.inl i) j = M i j := rfl

@[simp, grind =]
theorem ridgeDesignMatrix_inr {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) (k j : Fin m) :
    ridgeDesignMatrix M lam (Sum.inr k) j =
      if k = j then Real.sqrt ((n : ℝ) * lam) else 0 := rfl

@[simp, grind =]
theorem ridgeResponseVec_inl {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (ridgeResponseVec (m := m) y) (Sum.inl i) = y i := rfl

@[simp, grind =]
theorem ridgeResponseVec_inr {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    (ridgeResponseVec (m := m) y) (Sum.inr k) = 0 := rfl

@[simp, grind =]
theorem ridgeTopLeftPinv_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) (i : Fin m) (j : Fin n) :
    ridgeTopLeftPinv M lam i j = (ridgeDesignMatrix M lam).pinv i (Sum.inl j) := rfl

private lemma ridgeDesignMatrix_toEuclideanLin_inl {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    ((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inl i) = (M.toEuclideanLin θ) i := by
  change ((ridgeDesignMatrix M lam) *ᵥ θ.ofLp) (Sum.inl i) = (M *ᵥ θ.ofLp) i
  simp [Matrix.mulVec, dotProduct]

private lemma ridgeDesignMatrix_toEuclideanLin_inr {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inr k) =
      Real.sqrt ((n : ℝ) * lam) * θ k := by
  change ((ridgeDesignMatrix M lam) *ᵥ θ.ofLp) (Sum.inr k) = _
  simp [Matrix.mulVec, dotProduct]

private lemma norm_sq_ridgeDesignMatrix_toEuclideanLin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (θ : EuclideanSpace ℝ (Fin m)) :
    ‖(ridgeDesignMatrix M lam).toEuclideanLin θ‖ ^ 2 =
      ‖M.toEuclideanLin θ‖ ^ 2 + ((n : ℝ) * lam) * ‖θ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Finset.mul_sum]
  have h1 :
      ∑ i : Fin n, ‖((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inl i)‖ ^ 2 =
        ∑ i : Fin n, ‖(M.toEuclideanLin θ) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ridgeDesignMatrix_toEuclideanLin_inl]
  have h2 :
      ∑ k : Fin m, ‖((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inr k)‖ ^ 2 =
        ∑ k : Fin m, (n : ℝ) * lam * ‖θ k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ridgeDesignMatrix_toEuclideanLin_inr]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hlam)]
  rw [h1, h2]

/-- **Augmented objective equivalence**: for `0 < n` and `0 ≤ λ`,
`(n : ℝ)⁻¹ * ‖y - M θ‖² + λ * ‖θ‖² = (n : ℝ)⁻¹ * ‖ỹ - M̃ θ‖²`. -/
theorem ridgeObjective_eq_augmented {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
    (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) :
    (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2 =
      (n : ℝ)⁻¹ *
        ‖ridgeResponseVec (m := m) y - (ridgeDesignMatrix M lam).toEuclideanLin θ‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm_sq :
      ‖ridgeResponseVec (m := m) y - (ridgeDesignMatrix M lam).toEuclideanLin θ‖ ^ 2 =
        ‖y - M.toEuclideanLin θ‖ ^ 2 + ((n : ℝ) * lam) * ‖θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type, Finset.mul_sum]
    have h1 :
        ∑ i : Fin n,
            ‖(ridgeResponseVec (m := m) y -
              (ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inl i)‖ ^ 2 =
          ∑ i : Fin n, ‖(y - M.toEuclideanLin θ) i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖ridgeResponseVec (m := m) y (Sum.inl i) -
        ((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inl i)‖ ^ 2 = _
      rw [ridgeResponseVec_inl, ridgeDesignMatrix_toEuclideanLin_inl]
      rfl
    have h2 :
        ∑ k : Fin m,
            ‖(ridgeResponseVec (m := m) y -
              (ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inr k)‖ ^ 2 =
          ∑ k : Fin m, (n : ℝ) * lam * ‖θ k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖ridgeResponseVec (m := m) y (Sum.inr k) -
        ((ridgeDesignMatrix M lam).toEuclideanLin θ) (Sum.inr k)‖ ^ 2 = _
      rw [ridgeResponseVec_inr, ridgeDesignMatrix_toEuclideanLin_inr, zero_sub, norm_neg]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]
      rw [Real.sq_sqrt (mul_nonneg hn_pos.le hlam)]
    rw [h1, h2]
  rw [hnorm_sq]
  field_simp [hn_pos.ne']

/-- Action of the truncated block `(M̃_TM⁺)_T` on `y ∈ ℝⁿ` agrees with `(M̃_TM)⁺ ỹ`. -/
theorem ridgeTopLeftPinv_mulVec_eq_pinv_mulVec_ridgeResponseVec {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ridgeTopLeftPinv M lam).toEuclideanLin y =
      (ridgeDesignMatrix M lam).pinv.toEuclideanLin (ridgeResponseVec y) := by
  apply WithLp.ofLp_injective 2
  ext i
  change ((ridgeTopLeftPinv M lam) *ᵥ y.ofLp) i =
    ((ridgeDesignMatrix M lam).pinv *ᵥ (ridgeResponseVec (m := m) y).ofLp) i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Ridge Gram matrix identity**: for `0 ≤ λ`, `M̃_TMᵀ M̃_TM = M_TMᵀ M_TM + (n * λ) • I_m`. -/
theorem ridgeDesignMatrix_transpose_mul_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (ridgeDesignMatrix M lam)ᵀ * ridgeDesignMatrix M lam =
      Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_sum_type, ridgeDesignMatrix_inl,
    ridgeDesignMatrix_inr]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      exact Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg n) hlam)
    · simp only [hij, ↓reduceIte, mul_zero]
  · intro k _ hne
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

private lemma ridgeDesignMatrix_transpose_mulVec_ridgeResponseVec {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ridgeDesignMatrix M lam)ᵀ *ᵥ (ridgeResponseVec (m := m) y).ofLp = Mᵀ *ᵥ y.ofLp := by
  ext i
  change (∑ r : Fin n ⊕ Fin m,
      (ridgeDesignMatrix M lam) r i * (ridgeResponseVec (m := m) y) r) =
    ∑ j : Fin n, M j i * y j
  rw [Fintype.sum_sum_type]
  simp only [ridgeDesignMatrix_inl, ridgeResponseVec_inl, ridgeResponseVec_inr, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- **Normal equations for ridge regression**: for `0 ≤ λ`, `θ̂ = (M̃_TM⁺)_T y` satisfies
`(Mᵀ M + (n * λ) I_m) θ̂ = Mᵀ y`. -/
theorem ridgeNormalEquations {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        ((ridgeTopLeftPinv M lam).toEuclideanLin y).ofLp =
      Mᵀ *ᵥ y.ofLp := by
  have hgram := ridgeDesignMatrix_transpose_mul_self M hlam
  have hmp := Matrix.conjTranspose_mul_self_mulVec_pinv (ridgeDesignMatrix M lam)
    (ridgeResponseVec (m := m) y).ofLp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hgram] at hmp
  have hsol : ((ridgeTopLeftPinv M lam).toEuclideanLin y).ofLp =
      (ridgeDesignMatrix M lam).pinv *ᵥ (ridgeResponseVec (m := m) y).ofLp :=
    congrArg WithLp.ofLp
      (ridgeTopLeftPinv_mulVec_eq_pinv_mulVec_ridgeResponseVec M lam y)
  rw [hsol, hmp, ridgeDesignMatrix_transpose_mulVec_ridgeResponseVec]

private lemma ridge_gram_posDef {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hMM : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hI : (((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos hn_pos hlam)
  rw [add_comm]
  exact hI.add_posSemidef hMM

private lemma ridgeObjective_sq_diff_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
    (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) :
    let θhat := (ridgeTopLeftPinv M lam).toEuclideanLin y
    (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2 =
      ((n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θhat‖ ^ 2 + lam * ‖θhat‖ ^ 2) +
        ((n : ℝ)⁻¹ * ‖M.toEuclideanLin (θ - θhat)‖ ^ 2 + lam * ‖θ - θhat‖ ^ 2) := by
  intro θhat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hls := Matrix.isLeastSquaresInverse_pinv (ridgeDesignMatrix M lam)
  have hpyth := hls.norm_toEuclideanLin_sub_sq_add (ridgeResponseVec (m := m) y) θ
  have hθhat_eq : (ridgeDesignMatrix M lam).pinv.toEuclideanLin (ridgeResponseVec y) =
      θhat := (ridgeTopLeftPinv_mulVec_eq_pinv_mulVec_ridgeResponseVec M lam y).symm
  rw [hθhat_eq, norm_sub_rev _ (ridgeResponseVec y), norm_sub_rev _ (ridgeResponseVec y),
    ← map_sub] at hpyth
  rw [ridgeObjective_eq_augmented M y θ hn hlam,
    ridgeObjective_eq_augmented M y θhat hn hlam, ← hpyth,
    norm_sq_ridgeDesignMatrix_toEuclideanLin M hlam (θ - θhat)]
  field_simp [hn_pos.ne']

/-- Characterization of minimizers of the ridge objective for `0 < n` and `0 < λ`. -/
theorem ridgeObjective_minimizer_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (∀ θ' : EuclideanSpace ℝ (Fin m),
        (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2 ≤
          (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ'‖ ^ 2 + lam * ‖θ'‖ ^ 2) ↔
      θ = (ridgeTopLeftPinv M lam).toEuclideanLin y := by
  let θhat := (ridgeTopLeftPinv M lam).toEuclideanLin y
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro hmin
    have hle := hmin θhat
    have hdiff := ridgeObjective_sq_diff_eq M y θ hn hlam.le
    dsimp only at hdiff
    have hnonneg1 : 0 ≤ (n : ℝ)⁻¹ * ‖M.toEuclideanLin (θ - θhat)‖ ^ 2 := by positivity
    have hnorm0 : ‖θ - θhat‖ ^ 2 ≤ 0 := by nlinarith
    have hzero : ‖θ - θhat‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl θ'
    have hdiff := ridgeObjective_sq_diff_eq M y θ' hn hlam.le
    dsimp only at hdiff
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ‖M.toEuclideanLin (θ' - θhat)‖ ^ 2 +
        lam * ‖θ' - θhat‖ ^ 2 := by positivity
    linarith

/-- **Unique ridge minimizer and closed-form normal solution**: for `0 < n` and `0 < λ`,
`θ̂ = (M̃_TM⁺)_T y` is the strict unique global minimizer of `(n : ℝ)⁻¹ * ‖y - M θ‖² + λ * ‖θ‖²`,
satisfies `(Mᵀ M + n λ I_m) θ̂ = Mᵀ y`, and equals `(Mᵀ M + n λ I_m)⁻¹ Mᵀ y`. -/
theorem ridgeObjective_unique_minimizer {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    let θhat := (ridgeTopLeftPinv M lam).toEuclideanLin y
    (∀ θ : EuclideanSpace ℝ (Fin m),
      (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θhat‖ ^ 2 + lam * ‖θhat‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2) ∧
    (∀ θ : EuclideanSpace ℝ (Fin m), θ ≠ θhat →
      (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θhat‖ ^ 2 + lam * ‖θhat‖ ^ 2 <
        (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2) ∧
    (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ θhat.ofLp =
      Mᵀ *ᵥ y.ofLp ∧
    θhat.ofLp =
      (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ (Mᵀ *ᵥ y.ofLp) := by
  intro θhat
  have hmin : ∀ θ, (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θhat‖ ^ 2 + lam * ‖θhat‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2 :=
    (ridgeObjective_minimizer_iff M y θhat hn hlam).mpr rfl
  have hstrict : ∀ θ, θ ≠ θhat →
      (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θhat‖ ^ 2 + lam * ‖θhat‖ ^ 2 <
        (n : ℝ)⁻¹ * ‖y - M.toEuclideanLin θ‖ ^ 2 + lam * ‖θ‖ ^ 2 := by
    intro θ hne
    have hdiff := ridgeObjective_sq_diff_eq M y θ hn hlam.le
    dsimp only at hdiff
    have hpos_norm : 0 < ‖θ - θhat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_term : 0 < lam * ‖θ - θhat‖ ^ 2 := mul_pos hlam (pow_pos hpos_norm 2)
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ‖M.toEuclideanLin (θ - θhat)‖ ^ 2 := by positivity
    linarith
  have hnorm_eq := ridgeNormalEquations M y hlam.le
  have hunit_det : IsUnit (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
    (ridge_gram_posDef M hn hlam).det_pos.ne'.isUnit
  have hclosed : θhat.ofLp =
      (Mᵀ * M + ((n : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ (Mᵀ *ᵥ y.ofLp) := by
    rw [← hnorm_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_det, Matrix.one_mulVec]
  exact ⟨hmin, hstrict, hnorm_eq, hclosed⟩

end RidgeDefinitionsAndOptimality

/-! ### 2. Spectrum, Singular Values, Operator Norms, and Large-λ Limit -/

section RidgeSpectrumAndBounds

/-- Eigenvalues of `M̃_TMᵀ M̃_TM` are `λ_i(M_TMᵀ M_TM) + n * λ`. -/
theorem eigenvalues₀_ridgeDesignMatrix_transpose_mul_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin m) :
    (Matrix.isHermitian_mul_conjTranspose_self (ridgeDesignMatrix M lam)ᵀ).eigenvalues₀
        ⟨i.1, by simp only [Fintype.card_fin]; exact i.2⟩ =
      (Matrix.isHermitian_mul_conjTranspose_self Mᵀ).eigenvalues₀
        ⟨i.1, by simp only [Fintype.card_fin]; exact i.2⟩ + (n : ℝ) * lam := by
  have hM := Matrix.isHermitian_mul_conjTranspose_self Mᵀ
  have hMtilde := Matrix.isHermitian_mul_conjTranspose_self (ridgeDesignMatrix M lam)ᵀ
  have hsymM := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let c : ℝ := (n : ℝ) * lam
  let w := hsymM.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card (Fin m)) → ℝ := fun k ↦ hM.eigenvalues₀ k + c
  have hanti : Antitone μ := fun a b hab ↦ by
    dsimp [μ]
    linarith [hM.eigenvalues₀_antitone hab]
  have hw : ∀ k, (ridgeDesignMatrix M lam)ᵀ.toEuclideanLin.comp
      ((ridgeDesignMatrix M lam).toEuclideanLin) (w k) = μ k • w k := by
    have hgram : (ridgeDesignMatrix M lam)ᵀ * ridgeDesignMatrix M lam =
        Mᵀ * M + c • (1 : Matrix (Fin m) (Fin m) ℝ) :=
      ridgeDesignMatrix_transpose_mul_self M hlam
    intro k
    have hlin : (ridgeDesignMatrix M lam)ᵀ.toEuclideanLin.comp
        (ridgeDesignMatrix M lam).toEuclideanLin =
        (Mᵀ * M).toEuclideanLin + c • LinearMap.id := by
      change (ridgeDesignMatrix M lam)ᵀ.toLpLin 2 2 ∘ₗ
          (ridgeDesignMatrix M lam).toLpLin 2 2 =
        (Mᵀ * M).toLpLin 2 2 + c • LinearMap.id
      rw [← Matrix.toLpLin_mul_same, hgram, map_add, map_smul, Matrix.toLpLin_one]
    have heig := hsymM.apply_eigenvectorBasis finrank_euclideanSpace k
    have hM_eq : (Mᵀ * M).toEuclideanLin = (Mᵀ * (Mᵀ)ᴴ).toEuclideanLin := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hlin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hM_eq]
    change (Mᵀ * (Mᵀ)ᴴ).toEuclideanLin (w k) + c • w k = (hM.eigenvalues₀ k + c) • w k
    rw [heig, add_smul]
    rfl
  have hconj :
      ((ridgeDesignMatrix M lam)ᵀ * ((ridgeDesignMatrix M lam)ᵀ)ᴴ).toEuclideanLin =
        (ridgeDesignMatrix M lam)ᵀ.toEuclideanLin.comp
          (ridgeDesignMatrix M lam).toEuclideanLin := by
    change ((ridgeDesignMatrix M lam)ᵀ * ((ridgeDesignMatrix M lam)ᵀ)ᴴ).toLpLin 2 2 =
      (ridgeDesignMatrix M lam)ᵀ.toLpLin 2 2 ∘ₗ
        (ridgeDesignMatrix M lam).toLpLin 2 2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.toLpLin_mul_same]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMtilde)
    finrank_euclideanSpace w hanti fun k ↦ by
      rw [hconj]
      exact hw k
  exact congrFun heq ⟨i.1, by simp only [Fintype.card_fin]; exact i.2⟩

/-- **Exact singular values of ridge-regularized design matrix**: for `0 ≤ λ`, the `i`-th singular
value of `M̃_TM` is `√(σ_i(M_TM)² + n * λ)`. -/
theorem singularValues_ridgeDesignMatrix_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin m) :
    (ridgeDesignMatrix M lam).toEuclideanLin.singularValues i.1 =
      Real.sqrt (M.toEuclideanLin.singularValues i.1 ^ 2 + (n : ℝ) * lam) := by
  have hi : i.1 < Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using i.2
  have hsq1 : (ridgeDesignMatrix M lam).toEuclideanLin.singularValues i.1 ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self (ridgeDesignMatrix M lam)ᵀ).eigenvalues₀
        ⟨i.1, hi⟩ := by
    have hadj : LinearMap.adjoint (ridgeDesignMatrix M lam).toEuclideanLin ∘ₗ
        (ridgeDesignMatrix M lam).toEuclideanLin =
        ((ridgeDesignMatrix M lam)ᵀ * ((ridgeDesignMatrix M lam)ᵀ)ᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same]
    have h1 := (ridgeDesignMatrix M lam).toEuclideanLin.sq_singularValues_of_lt
      finrank_euclideanSpace hi
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_mul_conjTranspose_self (ridgeDesignMatrix M lam)ᵀ))]
    rfl
  have hsq2 : M.toEuclideanLin.singularValues i.1 ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self Mᵀ).eigenvalues₀ ⟨i.1, hi⟩ := by
    have hadj : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin =
        (Mᵀ * (Mᵀ)ᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same]
    have h1 := M.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace hi
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self Mᵀ))]
    rfl
  have heig := eigenvalues₀_ridgeDesignMatrix_transpose_mul_self M hlam i
  rw [← hsq1, ← hsq2] at heig
  have hnonneg : 0 ≤ (ridgeDesignMatrix M lam).toEuclideanLin.singularValues i.1 :=
    LinearMap.singularValues_nonneg _ _
  rw [← Real.sqrt_sq hnonneg, heig]

/-- Exact norm of `(M̃_TM)⁺` when `0 < n`, `0 < m`, and `0 < λ`:
`‖M̃_TM⁺‖ = 1 / √(σ_{m - 1}(M_TM)² + n * λ)`. -/
theorem l2_opNorm_pinv_ridgeDesignMatrix_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hm : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ‖(ridgeDesignMatrix M lam).pinv‖ =
      (Real.sqrt (M.toEuclideanLin.singularValues (m - 1) ^ 2 + (n : ℝ) * lam))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc_pos : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
  have hinj : Function.Injective (ridgeDesignMatrix M lam).toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hnorm := norm_sq_ridgeDesignMatrix_toEuclideanLin M hlam.le x
    rw [hx, norm_zero, zero_pow two_ne_zero] at hnorm
    have hxnorm : ‖x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖M.toEuclideanLin x‖, sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxnorm)
  have hrank : (ridgeDesignMatrix M lam).rank = m := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have heq := LinearMap.finrank_range_of_inj hinj
    simpa only [finrank_euclideanSpace_fin] using heq
  rw [l2_opNorm_pinv_eq_inv_smallest_singularValue (hrank.symm ▸ hm), hrank]
  rw [singularValues_ridgeDesignMatrix_eq M hlam.le ⟨m - 1, Nat.sub_lt hm one_pos⟩]

/-- **Sharp upper bound on `‖M̃_TM⁺‖`**: `‖M̃_TM⁺‖ ≤ 1 / √(n * λ)` whenever `0 < n` and `0 < λ`. -/
theorem l2_opNorm_pinv_ridgeDesignMatrix_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ‖(ridgeDesignMatrix M lam).pinv‖ ≤ (Real.sqrt ((n : ℝ) * lam))⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hr0 : (ridgeDesignMatrix M lam).rank = 0 := by
      simpa only [Fintype.card_fin] using
        Nat.eq_zero_of_le_zero (ridgeDesignMatrix M lam).rank_le_card_width
    rw [l2_opNorm_pinv_eq_zero_of_rank_zero hr0]
    positivity
  · rw [l2_opNorm_pinv_ridgeDesignMatrix_eq M hm hn hlam]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hc_pos : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
    refine inv_anti₀ (Real.sqrt_pos.mpr hc_pos) ?_
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma l2_opNorm_ridgeTopLeftPinv_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    ‖ridgeTopLeftPinv M lam‖ ≤ ‖(ridgeDesignMatrix M lam).pinv‖ := by
  rw [Matrix.l2_opNorm_def (ridgeTopLeftPinv M lam),
    Matrix.l2_opNorm_def (ridgeDesignMatrix M lam).pinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let ytilde : EuclideanSpace ℝ (Fin n ⊕ Fin m) := ridgeResponseVec y
  have hy_norm : ‖ytilde‖ = ‖y‖ := by
    have hsq : ‖ytilde‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [ytilde]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heq : (ridgeTopLeftPinv M lam).toEuclideanLin y =
      (ridgeDesignMatrix M lam).pinv.toEuclideanLin ytilde :=
    ridgeTopLeftPinv_mulVec_eq_pinv_mulVec_ridgeResponseVec M lam y
  change ‖(ridgeTopLeftPinv M lam).toEuclideanLin y‖ ≤
    ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (ridgeDesignMatrix M lam).pinv‖ * ‖y‖
  rw [heq, ← hy_norm]
  exact (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
    (ridgeDesignMatrix M lam).pinv).le_opNorm ytilde

/-- **Ridge aliasing operator norm bound**: `‖Ã‖ = ‖(M̃_TM⁺)_T M_TU‖ ≤ ‖M_TU‖ / √(n * λ)`. -/
theorem l2_opNorm_ridgeAliasing_le {n m k : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (M_TU : Matrix (Fin n) (Fin k) ℝ) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeTopLeftPinv M lam * M_TU‖ ≤ ‖M_TU‖ / Real.sqrt ((n : ℝ) * lam) := by
  calc ‖ridgeTopLeftPinv M lam * M_TU‖
      ≤ ‖ridgeTopLeftPinv M lam‖ * ‖M_TU‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(ridgeDesignMatrix M lam).pinv‖ * ‖M_TU‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_ridgeTopLeftPinv_le M lam) (norm_nonneg _)
    _ ≤ (Real.sqrt ((n : ℝ) * lam))⁻¹ * ‖M_TU‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_pinv_ridgeDesignMatrix_le M hn hlam)
          (norm_nonneg _)
    _ = ‖M_TU‖ / Real.sqrt ((n : ℝ) * lam) := by rw [div_eq_inv_mul]

/-- **Ridge data-insufficiency operator norm bound**:
`‖(M̃_TM⁺)_T M_TM‖ ≤ ‖M_TM‖ / √(n * λ)` and
`‖P̃_N‖ = ‖I_m - (M̃_TM⁺)_T M_TM‖ ≤ 1 + ‖M_TM‖ / √(n * λ)`. -/
theorem l2_opNorm_ridgeDataInsufficiency_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeTopLeftPinv M lam * M‖ ≤ ‖M‖ / Real.sqrt ((n : ℝ) * lam) ∧
      ‖1 - ridgeTopLeftPinv M lam * M‖ ≤ 1 + ‖M‖ / Real.sqrt ((n : ℝ) * lam) := by
  have h1 : ‖ridgeTopLeftPinv M lam * M‖ ≤ ‖M‖ / Real.sqrt ((n : ℝ) * lam) :=
    l2_opNorm_ridgeAliasing_le M M hn hlam
  refine ⟨h1, ?_⟩
  have hone : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  calc ‖1 - ridgeTopLeftPinv M lam * M‖
      ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + ‖ridgeTopLeftPinv M lam * M‖ := norm_sub_le _ _
    _ ≤ 1 + ‖M‖ / Real.sqrt ((n : ℝ) * lam) := add_le_add hone h1

/-- As `λ → ∞` (for `0 < n`), `(M̃_TM⁺)_T M_TM → 0`. -/
theorem tendsto_ridgeTopLeftPinv_mul_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ ridgeTopLeftPinv M lam * M) atTop (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_sqrt : Tendsto (fun lam : ℝ ↦ Real.sqrt ((n : ℝ) * lam)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hn_pos)
  have h_inv : Tendsto (fun lam : ℝ ↦ ‖M‖ * (Real.sqrt ((n : ℝ) * lam))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using tendsto_const_nhds.mul h_sqrt.inv_tendsto_atTop
  have h_norm : Tendsto (fun lam : ℝ ↦ ‖ridgeTopLeftPinv M lam * M‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_inv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simpa only [div_eq_mul_inv] using (l2_opNorm_ridgeDataInsufficiency_le M hn hlam).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero] using h_norm

/-- As `λ → ∞` (for `0 < n`), the ridge data-insufficiency operator `P̃_N = I_m - (M̃_TM⁺)_T M_TM`
converges to `I_m`. -/
theorem tendsto_ridgeDataInsufficiency_one {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) - ridgeTopLeftPinv M lam * M)
      atTop (𝓝 1) := by
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_ridgeTopLeftPinv_mul_zero M hn)

end RidgeSpectrumAndBounds

/-! ### 3. Erratum Counterexamples -/

section RidgeErrata

/-- Exact top-left `n × n` block of `M̃_TM M̃_TMᵀ` is `M_TM M_TMᵀ` (with no `n * λ I` shift). -/
theorem ridgeDesignMatrix_mul_transpose_toBlocks₁₁ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℝ) :
    (ridgeDesignMatrix M lam * (ridgeDesignMatrix M lam)ᵀ).toBlocks₁₁ = M * Mᵀ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Erratum counterexample (Gram matrix shape and missing shift)**:
for `M = [1; 0] : Matrix (Fin 2) (Fin 1) ℝ` (`n = 2`, `m = 1`, `λ = 1 / 2`, so `n λ = 1`):
- `M̃_TM M̃_TMᵀ` is `3 × 3`, `M_TM M_TMᵀ` is `2 × 2`, and `I_m` is `1 × 1`;
- the top-left `2 × 2` block `(M̃_TM M̃_TMᵀ).toBlocks₁₁` equals `M_TM M_TMᵀ`, which differs from
  `M_TM M_TMᵀ + (2 * (1 / 2)) • I_2`;
- the true Gram identity holds on `M̃_TMᵀ M̃_TM = M_TMᵀ M_TM + (2 * (1 / 2)) • I_1`. -/
theorem erratum_ridge_gram_shape_counterexample :
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    Fintype.card (Fin 2 ⊕ Fin 1) = 3 ∧
      Fintype.card (Fin 2) = 2 ∧
      Fintype.card (Fin 1) = 1 ∧
      (ridgeDesignMatrix M (1 / 2) * (ridgeDesignMatrix M (1 / 2))ᵀ).toBlocks₁₁ = M * Mᵀ ∧
      (ridgeDesignMatrix M (1 / 2) * (ridgeDesignMatrix M (1 / 2))ᵀ).toBlocks₁₁ ≠
        M * Mᵀ + (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (ridgeDesignMatrix M (1 / 2))ᵀ * ridgeDesignMatrix M (1 / 2) =
        Mᵀ * M + (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro M
  have h11 : (ridgeDesignMatrix M (1 / 2) * (ridgeDesignMatrix M (1 / 2))ᵀ).toBlocks₁₁ = M * Mᵀ :=
    ridgeDesignMatrix_mul_transpose_toBlocks₁₁ M (1 / 2)
  have hne : (ridgeDesignMatrix M (1 / 2) * (ridgeDesignMatrix M (1 / 2))ᵀ).toBlocks₁₁ ≠
      M * Mᵀ + (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro heq
    rw [h11] at heq
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) heq
    simp [Matrix.mul_apply] at h00
  exact ⟨by decide, by decide, by decide, h11, hne,
    ridgeDesignMatrix_transpose_mul_self M (by norm_num)⟩

/-- **Erratum counterexample (singular value shift and full-rank `‖M̃⁺‖`)**:
for `M = I₂ : Matrix (Fin 2) (Fin 2) ℝ` (`n = 2`, `m = 2`) and `λ = 1 / 2` (`n λ = 1`):
`σ₀(M̃_TM) = √2 ≠ 1 + √1 = 2` and `‖M̃_TM⁺‖ = (√2)⁻¹ ≠ 1 / 2 = (‖M⁺‖⁻¹ + √(n λ))⁻¹`. -/
theorem erratum_ridge_singularValue_shift_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    M.toEuclideanLin.singularValues 0 = 1 ∧
      M.toEuclideanLin.singularValues 1 = 1 ∧
      (ridgeDesignMatrix M (1 / 2)).toEuclideanLin.singularValues 0 = Real.sqrt 2 ∧
      M.toEuclideanLin.singularValues 0 + Real.sqrt ((2 : ℝ) * (1 / 2)) = 2 ∧
      Real.sqrt 2 ≠ 2 ∧
      ‖M.pinv‖ = 1 ∧
      ‖(ridgeDesignMatrix M (1 / 2)).pinv‖ = (Real.sqrt 2)⁻¹ ∧
      (1 : ℝ) / ((‖M.pinv‖)⁻¹ + Real.sqrt ((2 : ℝ) * (1 / 2))) = 1 / 2 ∧
      (Real.sqrt 2)⁻¹ ≠ 1 / 2 := by
  intro M
  have hadj : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin = LinearMap.id := by
    change LinearMap.adjoint ((1 : Matrix (Fin 2) (Fin 2) ℝ).toLpLin 2 2) ∘ₗ
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toLpLin 2 2 = LinearMap.id
    rw [Matrix.toLpLin_one, LinearMap.adjoint_id, LinearMap.comp_id]
  have heig : (LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).eigenvalues
      finrank_euclideanSpace = fun _ ↦ 1 :=
    (LinearMap.IsSymmetric.id).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
      (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ _ _ ↦ le_rfl) fun k ↦ by simp
  have hM_sig0 : M.toEuclideanLin.singularValues 0 = 1 := by
    have h1 := M.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace (i := 0) (by simp)
    have hsq : M.toEuclideanLin.singularValues 0 ^ 2 = 1 := by
      rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _ LinearMap.IsSymmetric.id, heig]
    exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by
      linarith [LinearMap.singularValues_nonneg M.toEuclideanLin 0]
  have hM_sig1 : M.toEuclideanLin.singularValues 1 = 1 := by
    have h1 := M.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace (i := 1) (by simp)
    have hsq : M.toEuclideanLin.singularValues 1 ^ 2 = 1 := by
      rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _ LinearMap.IsSymmetric.id, heig]
    exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by
      linarith [LinearMap.singularValues_nonneg M.toEuclideanLin 1]
  have hridge_sig :
      (ridgeDesignMatrix M (1 / 2)).toEuclideanLin.singularValues 0 = Real.sqrt 2 := by
    have h := singularValues_ridgeDesignMatrix_eq M (lam := 1 / 2) (by norm_num) ⟨0, by decide⟩
    rw [hM_sig0] at h
    norm_num at h ⊢
    exact h
  have hsq2 : Real.sqrt 2 ≠ 2 := by
    intro heq
    have h2 := congrArg (· ^ 2) heq
    norm_num at h2
  have hM_pinv_norm : ‖M.pinv‖ = 1 := by
    dsimp [M]
    rw [Matrix.pinv_one, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    have h0 : ‖(1 : Fin 2 → ℝ) 0‖ ≤ ‖(1 : Fin 2 → ℝ)‖ := norm_le_pi_norm (1 : Fin 2 → ℝ) 0
    rw [Pi.one_apply, norm_one] at h0
    exact h0
  have hridge_pinv_norm : ‖(ridgeDesignMatrix M (1 / 2)).pinv‖ = (Real.sqrt 2)⁻¹ := by
    rw [l2_opNorm_pinv_ridgeDesignMatrix_eq M (by decide) (by decide) (by norm_num), hM_sig1]
    norm_num
  have hinv_ne : (Real.sqrt 2)⁻¹ ≠ 1 / 2 := by
    intro heq
    apply hsq2
    have h := congrArg (·⁻¹) heq
    norm_num at h
    exact h
  refine ⟨hM_sig0, hM_sig1, hridge_sig, ?_, hsq2, hM_pinv_norm, hridge_pinv_norm, ?_, hinv_ne⟩
  · rw [hM_sig0]; norm_num
  · rw [hM_pinv_norm]; norm_num

/-- **Erratum counterexample (rank-deficient pseudoinverse norm formula)**:
for `M = [I₂ | 0] : Matrix (Fin 2) (Fin 3) ℝ` (`n = 2`, `m = 3`, rank `2 < 3`) and `λ = 1 / 2`
(`n λ = 1`), `‖M⁺‖ = 1` and `‖M̃_TM⁺‖ = 1`, whereas `(‖M⁺‖⁻¹ + √(n λ))⁻¹ = 1 / 2`. -/
theorem erratum_ridge_pinvNorm_formula_counterexample :
    let M : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    M.rank = 2 ∧
      ‖M.pinv‖ = 1 ∧
      ‖(ridgeDesignMatrix M (1 / 2)).pinv‖ = 1 ∧
      (1 : ℝ) / ((‖M.pinv‖)⁻¹ + Real.sqrt ((2 : ℝ) * (1 / 2))) = 1 / 2 ∧
      (1 : ℝ) ≠ 1 / 2 := by
  intro M
  have hM_pinv : M.pinv = Mᵀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
      exact Matrix.isHermitian_mul_conjTranspose_self M
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
      exact Matrix.isHermitian_conjTranspose_mul_self M
  have hMMT : M * Mᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank : M.rank = 2 := by
    have h1 : 2 ≤ M.rank := by
      have hr : (M * Mᵀ).rank ≤ M.rank := Matrix.rank_mul_le_left M Mᵀ
      rw [hMMT, Matrix.rank_one, Fintype.card_fin] at hr
      exact hr
    have h2 : M.rank ≤ 2 := by
      simpa only [Fintype.card_fin] using M.rank_le_card_height
    omega
  have hM_norm : ‖M.pinv‖ = 1 := by
    rw [hM_pinv]
    have hsq : ‖Mᵀ‖ * ‖Mᵀ‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Mᵀ,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hMMT]
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
      have h0 : ‖(1 : Fin 2 → ℝ) 0‖ ≤ ‖(1 : Fin 2 → ℝ)‖ := norm_le_pi_norm (1 : Fin 2 → ℝ) 0
      rw [Pi.one_apply, norm_one] at h0
      exact h0
    rw [hone] at hsq
    have hsq' : ‖Mᵀ‖ ^ 2 = 1 := by linarith [sq ‖Mᵀ‖]
    exact (sq_eq_one_iff.mp hsq').resolve_right fun h ↦ by linarith [norm_nonneg Mᵀ]
  have hM_sig2 : M.toEuclideanLin.singularValues 2 = 0 :=
    M.toEuclideanLin.singularValues_of_finrank_le_right (by simp)
  have hridge_norm : ‖(ridgeDesignMatrix M (1 / 2)).pinv‖ = 1 := by
    rw [l2_opNorm_pinv_ridgeDesignMatrix_eq M (by decide) (by decide) (by norm_num), hM_sig2]
    norm_num
  refine ⟨hrank, hM_norm, hridge_norm, ?_, by norm_num⟩
  rw [hM_norm]
  norm_num

end RidgeErrata

end Papers.arxiv_2408_08294
