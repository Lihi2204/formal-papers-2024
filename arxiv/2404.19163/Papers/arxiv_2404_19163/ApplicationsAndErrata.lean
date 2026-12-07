module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adela Habib, Joshua Finkelstein, Anders M.
   N. Niklasson, "Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix
   in Electronic Structure Calculations with AI-Hardware and GPUs", arXiv:2404.19163 (v1),
   https://arxiv.org/abs/2404.19163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19163.Congruence
public import Papers.arxiv_2404_19163.PolynomialIteration
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Synthetic Overlap Matrices, Zero Padding, Non-Vacuity, and Errata Counterexamples

Formalization of the numerical test-matrix constructions from Section 5,
block zero-padding invariance from Section 5.4, an intended-domain joint non-vacuity witness on
a non-diagonal $2 \times 2$ symmetric positive-definite overlap matrix, and compiling
counterexamples for the three typographical discrepancies in Habib, Finkelstein, and Niklasson
(`arXiv:2404.19163v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_19163.syntheticPreOverlapRaw`,
  `Papers.arxiv_2404_19163.syntheticPreOverlapSymm`,
  `Papers.arxiv_2404_19163.isSymm_syntheticPreOverlapSymm`: the raw synthetic pre-overlap
  matrix $\tilde{S}_{ij} = e^{-|i-j|/2}\sin(i+1)$ ($1 \le i, j \le N$) from Eq. (39) and its
  symmetrized form $e^{-|i-j|/2}\sin(i+1)\sin(j+1)$ (represented on 0-based `i, j : Fin N` via
  $i + 1, j + 1$).
- `Papers.arxiv_2404_19163.spectralShiftOverlap`,
  `Papers.arxiv_2404_19163.posDef_spectralShiftOverlap`: spectral shift
  $S = \tilde{S} + (\gamma - \varepsilon_1) I$ (Section 5.1) and proof of positive definiteness
  whenever $\varepsilon_1$ lower-bounds all eigenvalues of a real symmetric matrix $\tilde{S}$
  and $\gamma > 0$.
- `Papers.arxiv_2404_19163.perturbedLowdinGuess`,
  `Papers.arxiv_2404_19163.perturbedLowdinGuess_zero_alpha`: perturbed Löwdin initial guess
  $Z_0 = S^{-1/2} + \alpha U$ (Eq. (40)).
- `Papers.arxiv_2404_19163.zeroPadMatrix`, `Papers.arxiv_2404_19163.zeroPadMatrix_add`,
  `Papers.arxiv_2404_19163.zeroPadMatrix_smul`,
  `Papers.arxiv_2404_19163.zeroPadMatrix_transpose`,
  `Papers.arxiv_2404_19163.zeroPadMatrix_mul`,
  `Papers.arxiv_2404_19163.iterX_zeroPadMatrix`,
  `Papers.arxiv_2404_19163.iterZ_zeroPadMatrix_succ`: block zero-padding of $S$ and $Z_0$
  (Section 5.4) and exact commutation with all polynomial iterations $X_k$ and $Z_{k+1}$.
- `Papers.arxiv_2404_19163.witnessS`, `Papers.arxiv_2404_19163.witnessZ₀`,
  `Papers.arxiv_2404_19163.witnessS_posDef`,
  `Papers.arxiv_2404_19163.witness_iterX_zero_sub_one_norm_pos`,
  `Papers.arxiv_2404_19163.witness_iterX_zero_sub_one_norm_lt_one`: explicit $2 \times 2$
  non-diagonal SPD witness with $0 < \|X_0 - I\|_F < 1$.
- `Papers.arxiv_2404_19163.erratum_delta_form_lhs_counterexample`,
  `Papers.arxiv_2404_19163.erratum_synthetic_preoverlap_not_symm`,
  `Papers.arxiv_2404_19163.erratum_appendixA_quadratic_coeff_counterexample`: machine-checked
  counterexamples for the three source discrepancies.

## Source correspondence

- Section 5.1 (Eqs. (39)–(40)): `syntheticPreOverlapRaw`,
  `syntheticPreOverlapSymm`, `isSymm_syntheticPreOverlapSymm`, `spectralShiftOverlap`,
  `posDef_spectralShiftOverlap`, `perturbedLowdinGuess`, `perturbedLowdinGuess_zero_alpha`.
- Section 5.4 (`main.tex`, lines 564–567): `zeroPadMatrix`, `zeroPadMatrix_add`,
  `zeroPadMatrix_smul`, `zeroPadMatrix_transpose`, `zeroPadMatrix_mul`, `iterX_zeroPadMatrix`,
  `iterZ_zeroPadMatrix_succ`.
-/

public section

namespace Papers.arxiv_2404_19163

open scoped Matrix

/-! ### 1. Synthetic Overlap Matrices and Spectral Shift -/

section SyntheticOverlap

/-- As-printed synthetic pre-overlap matrix $\tilde{S}_{i,j} = e^{-|i-j|/2} \sin(i + 1)$
($1 \le i, j \le N$) from Section 5.1 (Eq. (39)) of `arXiv:2404.19163v1`, indexed in Lean by
0-based `i, j : Fin N` (representing $1$-based indices $i + 1$ and $j + 1$, so the sine factor
is $\sin((i : \mathbb{R}) + 2)$). -/
noncomputable def syntheticPreOverlapRaw (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦ Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2)

/-- Definitional formula for `syntheticPreOverlapRaw`. -/
theorem syntheticPreOverlapRaw_def (N : ℕ) :
    syntheticPreOverlapRaw N =
      Matrix.of fun (i j : Fin N) ↦
        Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2) := by
  rfl

/-- Entrywise evaluation of `syntheticPreOverlapRaw`. -/
@[simp]
theorem syntheticPreOverlapRaw_apply (N : ℕ) (i j : Fin N) :
    syntheticPreOverlapRaw N i j =
      Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2) := by
  rfl

/-- Symmetrized synthetic pre-overlap matrix
$\tilde{S}^{\mathrm{sym}}_{i,j} = e^{-|i-j|/2} \sin(i + 1) \sin(j + 1)$ ($1 \le i, j \le N$)
restoring the symmetry intended in Section 5.1 of `arXiv:2404.19163v1`, indexed in Lean by
0-based `i, j : Fin N` (evaluating the sine factors at $(i : \mathbb{R}) + 2$ and
$(j : \mathbb{R}) + 2$). -/
noncomputable def syntheticPreOverlapSymm (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2) * Real.sin ((j : ℝ) + 2)

/-- Definitional formula for `syntheticPreOverlapSymm`. -/
theorem syntheticPreOverlapSymm_def (N : ℕ) :
    syntheticPreOverlapSymm N =
      Matrix.of fun (i j : Fin N) ↦
        Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2) * Real.sin ((j : ℝ) + 2) := by
  rfl

/-- Entrywise evaluation of `syntheticPreOverlapSymm`. -/
@[simp]
theorem syntheticPreOverlapSymm_apply (N : ℕ) (i j : Fin N) :
    syntheticPreOverlapSymm N i j =
      Real.exp (-|(i : ℝ) - (j : ℝ)| / 2) * Real.sin ((i : ℝ) + 2) * Real.sin ((j : ℝ) + 2) := by
  rfl

/-- The symmetrized synthetic pre-overlap matrix `syntheticPreOverlapSymm N` is symmetric. -/
theorem isSymm_syntheticPreOverlapSymm (N : ℕ) :
    (syntheticPreOverlapSymm N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, syntheticPreOverlapSymm_apply, abs_sub_comm]
  ring

/-- Spectrally shifted overlap matrix $S = A + (\gamma - \varepsilon_1) I$ from Section 5.1
(`main.tex`, line 399) of `arXiv:2404.19163v1`. -/
def spectralShiftOverlap {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ε₁ γ : ℝ) : Matrix ι ι ℝ :=
  A + (γ - ε₁) • (1 : Matrix ι ι ℝ)

/-- Definitional formula for `spectralShiftOverlap`. -/
theorem spectralShiftOverlap_def {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ε₁ γ : ℝ) :
    spectralShiftOverlap A ε₁ γ = A + (γ - ε₁) • (1 : Matrix ι ι ℝ) := by
  rfl

/-- Shifting a symmetric matrix by $(\gamma - \varepsilon_1) I$ preserves symmetry. -/
theorem isSymm_spectralShiftOverlap {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (ε₁ γ : ℝ) :
    (spectralShiftOverlap A ε₁ γ).IsSymm := by
  rw [spectralShiftOverlap_def]
  exact hA.add (Matrix.isSymm_one.smul (γ - ε₁))

/-- If $A$ is a real symmetric matrix whose eigenvalues are bounded below by $\varepsilon_1$ and
$\gamma > 0$, then the shifted overlap matrix $S = A + (\gamma - \varepsilon_1) I$ is positive
definite. -/
theorem posDef_spectralShiftOverlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {ε₁ γ : ℝ}
    (hε₁ : ∀ i, ε₁ ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) (hγ : 0 < γ) :
    (spectralShiftOverlap A ε₁ γ).PosDef := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hshift : (spectralShiftOverlap A ε₁ γ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_spectralShiftOverlap hA ε₁ γ)
  rw [hshift.posDef_iff_eigenvalues_pos]
  intro i
  have heig : hshift.eigenvalues i = hAH.eigenvalues i + (γ - ε₁) :=
    hAH.eigenvalues_add_smul_one (γ - ε₁) i
  rw [heig]
  linarith [hε₁ i]

/-- Perturbed Löwdin initial guess $Z_0 = S^{-1/2} + \alpha U$ from Section 5.1 (Eq. (40))
of `arXiv:2404.19163v1`. -/
noncomputable def perturbedLowdinGuess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ℝ) (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  lowdinFactor hS + α • U

/-- Definitional formula for `perturbedLowdinGuess`. -/
theorem perturbedLowdinGuess_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ℝ) (U : Matrix ι ι ℝ) :
    perturbedLowdinGuess hS α U = lowdinFactor hS + α • U := by
  rfl

/-- At perturbation scale $\alpha = 0$, `perturbedLowdinGuess` reduces to the exact Löwdin factor
$S^{-1/2}$. -/
theorem perturbedLowdinGuess_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (U : Matrix ι ι ℝ) :
    perturbedLowdinGuess hS 0 U = lowdinFactor hS := by
  rw [perturbedLowdinGuess_def, zero_smul, add_zero]

end SyntheticOverlap

/-! ### 2. Block Zero-Padding Invariance (Section 5.4) -/

section ZeroPadding

/-- Block zero-padding of a real matrix $A$ into $\begin{pmatrix} A & 0 \\ 0 & 0 \end{pmatrix}$
for Tensor-core dimension alignment (Section 5.4 of `arXiv:2404.19163v1`). -/
def zeroPadMatrix {m n p q : Type*} (A : Matrix m n ℝ) : Matrix (m ⊕ p) (n ⊕ q) ℝ :=
  Matrix.fromBlocks A 0 0 0

/-- Definitional formula for `zeroPadMatrix`. -/
theorem zeroPadMatrix_def {m n p q : Type*} (A : Matrix m n ℝ) :
    (zeroPadMatrix A : Matrix (m ⊕ p) (n ⊕ q) ℝ) = Matrix.fromBlocks A 0 0 0 := by
  rfl

/-- Zero-padding distributes over matrix addition. -/
theorem zeroPadMatrix_add {m n p q : Type*} (A B : Matrix m n ℝ) :
    (zeroPadMatrix (A + B) : Matrix (m ⊕ p) (n ⊕ q) ℝ) =
      zeroPadMatrix A + zeroPadMatrix B := by
  rw [zeroPadMatrix_def, zeroPadMatrix_def, zeroPadMatrix_def, Matrix.fromBlocks_add]
  simp only [add_zero]

/-- Zero-padding commutes with scalar multiplication. -/
theorem zeroPadMatrix_smul {m n p q : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    (zeroPadMatrix (c • A) : Matrix (m ⊕ p) (n ⊕ q) ℝ) =
      c • zeroPadMatrix A := by
  rw [zeroPadMatrix_def, zeroPadMatrix_def, Matrix.fromBlocks_smul]
  simp only [smul_zero]

/-- Zero-padding commutes with matrix transposition. -/
theorem zeroPadMatrix_transpose {m n p q : Type*} (A : Matrix m n ℝ) :
    (zeroPadMatrix A : Matrix (m ⊕ p) (n ⊕ q) ℝ)ᵀ = zeroPadMatrix Aᵀ := by
  rw [zeroPadMatrix_def, zeroPadMatrix_def, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]

/-- Zero-padding preserves matrix multiplication:
$\mathrm{pad}(A) \mathrm{pad}(B) = \mathrm{pad}(A B)$. -/
theorem zeroPadMatrix_mul {m n k p q r : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (zeroPadMatrix A : Matrix (m ⊕ p) (n ⊕ q) ℝ) *
      (zeroPadMatrix B : Matrix (n ⊕ q) (k ⊕ r) ℝ) =
      zeroPadMatrix (A * B) := by
  rw [zeroPadMatrix_def, zeroPadMatrix_def, zeroPadMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]

private lemma zeroPadMatrix_mul_iterPoly {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (a₀ a₁ a₂ : ℝ) (Z X : Matrix n n ℝ) :
    (zeroPadMatrix Z : Matrix (n ⊕ p) (n ⊕ p) ℝ) *
      iterPoly a₀ a₁ a₂ (zeroPadMatrix X) =
      zeroPadMatrix (Z * iterPoly a₀ a₁ a₂ X) := by
  rw [iterPoly_def, iterPoly_def, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, Matrix.mul_one, ← Matrix.mul_assoc, zeroPadMatrix_mul, zeroPadMatrix_mul,
    ← zeroPadMatrix_smul, ← zeroPadMatrix_smul, ← zeroPadMatrix_smul,
    ← zeroPadMatrix_add, ← zeroPadMatrix_add]
  simp only [mul_add, mul_smul_comm, Matrix.mul_one, Matrix.mul_assoc]

private theorem iterZWith_zeroPadMatrix {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterZWith a₀ a₁ a₂ (zeroPadMatrix S : Matrix (n ⊕ p) (n ⊕ p) ℝ)
      (zeroPadMatrix Z₀) k =
      zeroPadMatrix (iterZWith a₀ a₁ a₂ S Z₀ k) := by
  induction k with
  | zero =>
    rw [iterZWith_zero, iterZWith_zero]
  | succ k ih =>
    rw [iterZWith_succ, iterZWith_succ, iterXWith_def, iterXWith_def, ih,
      zeroPadMatrix_transpose, zeroPadMatrix_mul, zeroPadMatrix_mul,
      zeroPadMatrix_mul_iterPoly]

private theorem iterXWith_zeroPadMatrix {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterXWith a₀ a₁ a₂ (zeroPadMatrix S : Matrix (n ⊕ p) (n ⊕ p) ℝ)
      (zeroPadMatrix Z₀) k =
      zeroPadMatrix (iterXWith a₀ a₁ a₂ S Z₀ k) := by
  rw [iterXWith_def, iterXWith_def, iterZWith_zeroPadMatrix, zeroPadMatrix_transpose,
    zeroPadMatrix_mul, zeroPadMatrix_mul]

/-- Every canonical residual Gram iterate $X_k$ of the block zero-padded matrices
$\mathrm{pad}(S)$ and $\mathrm{pad}(Z_0)$ equals the zero-padded iterate $\mathrm{pad}(X_k)$. -/
theorem iterX_zeroPadMatrix {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterX (zeroPadMatrix S : Matrix (n ⊕ p) (n ⊕ p) ℝ) (zeroPadMatrix Z₀) k =
      zeroPadMatrix (iterX S Z₀ k) := by
  rw [iterX_def, iterX_def]
  exact iterXWith_zeroPadMatrix coeffA₀ coeffA₁ coeffA₂ S Z₀ k

/-- Every positive canonical factor iterate $Z_{k+1}$ of the block zero-padded matrices
$\mathrm{pad}(S)$ and $\mathrm{pad}(Z_0)$ equals the zero-padded iterate
$\mathrm{pad}(Z_{k+1})$. -/
theorem iterZ_zeroPadMatrix_succ {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterZ (zeroPadMatrix S : Matrix (n ⊕ p) (n ⊕ p) ℝ) (zeroPadMatrix Z₀) (k + 1) =
      zeroPadMatrix (iterZ S Z₀ (k + 1)) := by
  rw [iterZ_def, iterZ_def]
  exact iterZWith_zeroPadMatrix coeffA₀ coeffA₁ coeffA₂ S Z₀ (k + 1)

end ZeroPadding

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

open scoped Matrix.Norms.Frobenius

/-- Non-diagonal $2 \times 2$ symmetric positive-definite witness overlap matrix
$S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def witnessS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Initial factor guess $Z_0 = \begin{pmatrix} 3/4 & -1/4 \\ -1/4 & 3/4 \end{pmatrix}$
approximating $S^{-1/2}$ for `witnessS`. -/
noncomputable def witnessZ₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), -(1 / 4 : ℝ)], ![-(1 / 4 : ℝ), (3 / 4 : ℝ)]]

/-- Symmetry of the $2 \times 2$ witness overlap matrix `witnessS`. -/
theorem witnessS_isSymm : witnessS.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessS]

/-- Positive definiteness of the non-diagonal $2 \times 2$ witness overlap matrix `witnessS`. -/
theorem witnessS_posDef : witnessS.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr witnessS_isSymm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (witnessS *ᵥ x) =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessS,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hx01 with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Exact initial residual Gram matrix
$X_0 = Z_0^{\mathsf{T}} S Z_0 = \begin{pmatrix} 7/8 & -1/8 \\ -1/8 & 7/8 \end{pmatrix}$
for `(witnessS, witnessZ₀)`. -/
theorem witness_iterX_zero_eq :
    iterX witnessS witnessZ₀ 0 =
      Matrix.of ![![(7 / 8 : ℝ), -(1 / 8 : ℝ)], ![-(1 / 8 : ℝ), (7 / 8 : ℝ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [iterX_zero, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessS, witnessZ₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

private lemma witness_iterX_zero_sub_one_sq_norm :
    ‖iterX witnessS witnessZ₀ 0 - 1‖ ^ 2 = (1 / 16 : ℝ) := by
  have hsq : ‖iterX witnessS witnessZ₀ 0 - 1‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖(iterX witnessS witnessZ₀ 0 - 1) i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnonneg :
        0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖(iterX witnessS witnessZ₀ 0 - 1) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hsq, witness_iterX_zero_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  norm_num

/-- Strict positivity of the initial residual error $\|X_0 - I\|_F > 0$ on the non-diagonal
$2 \times 2$ witness `(witnessS, witnessZ₀)`. -/
theorem witness_iterX_zero_sub_one_norm_pos :
    0 < ‖iterX witnessS witnessZ₀ 0 - 1‖ := by
  by_contra h
  have hle : ‖iterX witnessS witnessZ₀ 0 - 1‖ ≤ 0 := le_of_not_gt h
  have heq : ‖iterX witnessS witnessZ₀ 0 - 1‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hsq := witness_iterX_zero_sub_one_sq_norm
  rw [heq] at hsq
  norm_num at hsq

/-- Initial residual error bound $\|X_0 - I\|_F < 1$ on the non-diagonal $2 \times 2$ witness
`(witnessS, witnessZ₀)` (since $\|X_0 - I\|_F^2 = 1/16 < 1$). -/
theorem witness_iterX_zero_sub_one_norm_lt_one :
    ‖iterX witnessS witnessZ₀ 0 - 1‖ < 1 := by
  nlinarith [witness_iterX_zero_sub_one_sq_norm, norm_nonneg (iterX witnessS witnessZ₀ 0 - 1)]

end NonVacuityWitness

/-! ### 4. Compiling Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to Section 3, Eq. (16) (`main.tex`, line 197), which prints $X_{n+1}$ instead
of $Z_{n+1}$ on the left-hand side of
$Z_{n+1} = Z_n (I - \frac{1}{2}\delta_n + \frac{3}{8}\delta_n^2)$:
for `(witnessS, witnessZ₀)` at $n = 0$, the two sides differ at entry $(0, 0)$. -/
theorem erratum_delta_form_lhs_counterexample :
    iterX witnessS witnessZ₀ 1 ≠
      witnessZ₀ *
        (1 - (1 / 2 : ℝ) • (iterX witnessS witnessZ₀ 0 - 1) +
          (3 / 8 : ℝ) • ((iterX witnessS witnessZ₀ 0 - 1) ^ 2)) := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have hZ1 : iterZ witnessS witnessZ₀ 1 =
      witnessZ₀ *
        (1 - (1 / 2 : ℝ) • (iterX witnessS witnessZ₀ 0 - 1) +
          (3 / 8 : ℝ) •
            ((iterX witnessS witnessZ₀ 0 - 1) * (iterX witnessS witnessZ₀ 0 - 1))) := by
    rw [iterZ_succ, iterZ_zero, iterPoly2_eq_delta_form]
  rw [iterX_succ (k := 0), hZ1, sq] at h00
  rw [witness_iterX_zero_eq] at h00
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, witnessS, witnessZ₀,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
  norm_num at h00

/-- Counterexample to Section 5.1, Eq. (39) (`main.tex`, line 397), which defines
$\tilde{S}_{i,j} := \exp(-|i-j|/2)\sin(i+1)$ ($1 \le i, j \le N$) without the factor
$\sin(j+1)$: for $N = 2$ (comparing 0-based entries $(1,0)$ and $(0,1)$, i.e., $1$-based $(2,1)$
and $(1,2)$), $e^{-1/2}\sin 3 \neq e^{-1/2}\sin 2$, so `syntheticPreOverlapRaw 2` is not
symmetric. -/
theorem erratum_synthetic_preoverlap_not_symm :
    ¬ (syntheticPreOverlapRaw 2).IsSymm := by
  intro h
  have h01 : syntheticPreOverlapRaw 2 1 0 = syntheticPreOverlapRaw 2 0 1 :=
    congr_fun (congr_fun h 0) 1
  simp only [syntheticPreOverlapRaw_apply, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero,
    Nat.cast_one] at h01
  have habs : -|(1 : ℝ) - 0| / 2 = -|(0 : ℝ) - 1| / 2 := by
    rw [abs_sub_comm]
  rw [habs] at h01
  have hsin : Real.sin ((1 : ℝ) + 2) = Real.sin ((0 : ℝ) + 2) :=
    mul_left_cancel₀ (Real.exp_ne_zero _) h01
  norm_num at hsin
  have hsin_lt : Real.sin 3 < Real.sin 2 := by
    rw [← Real.sin_pi_sub 3, ← Real.sin_pi_sub 2]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_lt_four])
      (by linarith)
  linarith

/-- Counterexample to `main.tex`, line 643 (Appendix A), which prints $6 a_1^2$ instead of
$3 a_1^2$ in the $\delta^2$ error coefficient: at $(a_0, a_1, a_2) = (15/8, -5/4, 3/8)$, the
misprinted polynomial evaluates to $75/16 \neq 0$. -/
theorem erratum_appendixA_quadratic_coeff_counterexample :
    2 * coeffA₀ * coeffA₁ + 6 * coeffA₀ * coeffA₂ + 6 * coeffA₁ ^ 2 +
      12 * coeffA₁ * coeffA₂ + 10 * coeffA₂ ^ 2 ≠ 0 := by
  rw [coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2404_19163
