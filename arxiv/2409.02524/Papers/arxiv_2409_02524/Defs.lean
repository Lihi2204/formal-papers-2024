module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Complex Networks, Matrix Norms, and Centrality Definitions

Core definitions and API for weighted network adjacency matrices, sparsity pattern subspaces,
Frobenius and operator `ℓ¹`/`ℓ_∞` matrix norms, Katz centrality, and PageRank centrality,
following Sections 1.1 and 2 of Cipolla–Durastante–Meini (`arXiv:2409.02524v2`).

## Main declarations

* `Papers.arxiv_2409_02524.supportPairs`, `Papers.arxiv_2409_02524.patternCount`,
  `Papers.arxiv_2409_02524.InPattern`, `Papers.arxiv_2409_02524.degreeVec`,
  `Papers.arxiv_2409_02524.degreeMatrix`, `Papers.arxiv_2409_02524.offDiagMatrix`.
* `Papers.arxiv_2409_02524.frobeniusNorm`,
  `Papers.arxiv_2409_02524.l1OpNorm_le_entryL1Norm`,
  `Papers.arxiv_2409_02524.vecL2Norm_mulVec_le_frobeniusNorm`.
* `Papers.arxiv_2409_02524.katzCentrality`, `Papers.arxiv_2409_02524.one_le_katzCentrality`,
  `Papers.arxiv_2409_02524.one_sub_smul_mulVec_katzCentrality`.
* `Papers.arxiv_2409_02524.transitionMatrix`, `Papers.arxiv_2409_02524.googleMatrix`,
  `Papers.arxiv_2409_02524.googleRowMatrix`, `Papers.arxiv_2409_02524.pageRankVector`,
  `Papers.arxiv_2409_02524.googleMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2409_02524.existsUnique_pageRankVector`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`),
Section 1.1 (Notation) and Section 2 (`\label{sec:prel}`,
`\label{sec:katz-definition}`, `\label{sec:pagerank-definition}`).
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix NNReal

section Patterns

variable {ι : Type*}

/-- Sparsity pattern subspace `𝕊(M)`: `Δ` vanishes wherever `M` vanishes (`Δ i j ≠ 0 → M i j ≠ 0`).
-/
def InPattern (M Δ : Matrix ι ι ℝ) : Prop := ∀ i j, M i j = 0 → Δ i j = 0

theorem inPattern_def (M Δ : Matrix ι ι ℝ) :
    InPattern M Δ ↔ ∀ i j, M i j = 0 → Δ i j = 0 := by rfl

@[simp]
theorem inPattern_iff {M Δ : Matrix ι ι ℝ} :
    InPattern M Δ ↔ ∀ i j, M i j = 0 → Δ i j = 0 := by rfl

theorem InPattern.eq_zero {M Δ : Matrix ι ι ℝ} (h : InPattern M Δ) {i j : ι}
    (hij : M i j = 0) : Δ i j = 0 := h i j hij

theorem InPattern.self (A : Matrix ι ι ℝ) : InPattern A A := fun _ _ h ↦ h

theorem InPattern.zero (M : Matrix ι ι ℝ) : InPattern M 0 := fun _ _ _ ↦ rfl

theorem InPattern.add {M Δ₁ Δ₂ : Matrix ι ι ℝ} (h₁ : InPattern M Δ₁) (h₂ : InPattern M Δ₂) :
    InPattern M (Δ₁ + Δ₂) := fun i j hij ↦ by simp [h₁.eq_zero hij, h₂.eq_zero hij]

theorem InPattern.smul {M Δ : Matrix ι ι ℝ} (c : ℝ) (h : InPattern M Δ) :
    InPattern M (c • Δ) := fun i j hij ↦ by simp [h.eq_zero hij]

/-- Off-diagonal part `off-diag(A)` obtained by zeroing the main diagonal of `A`. -/
def offDiagMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ if i = j then 0 else A i j

theorem offDiagMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    offDiagMatrix A = fun i j ↦ if i = j then 0 else A i j := by rfl

@[simp]
theorem offDiagMatrix_apply_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    offDiagMatrix A i i = 0 := by
  simp [offDiagMatrix_def]

@[simp]
theorem offDiagMatrix_apply_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    offDiagMatrix A i j = A i j := by
  simp [offDiagMatrix_def, hij]

theorem isIrreducible_of_supportDigraph_isStronglyConnected [Nontrivial ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hsc : A.supportDigraph.IsStronglyConnected) : A.IsIrreducible :=
  (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hA).mpr hsc

end Patterns

section PatternsAndDegrees

variable {ι : Type*} [Fintype ι]

/-- Set of nonzero entry indices `Ω_A = {(i, j) | A i j ≠ 0}` of a finite square matrix `A`. -/
noncomputable def supportPairs (A : Matrix ι ι ℝ) : Finset (ι × ι) := by
  classical exact Finset.univ.filter fun p : ι × ι ↦ A p.1 p.2 ≠ 0

theorem supportPairs_def (A : Matrix ι ι ℝ) :
    supportPairs A = by
      classical exact Finset.univ.filter fun p : ι × ι ↦ A p.1 p.2 ≠ 0 := by rfl

@[simp]
theorem mem_supportPairs_iff (A : Matrix ι ι ℝ) (p : ι × ι) :
    p ∈ supportPairs A ↔ A p.1 p.2 ≠ 0 := by
  classical simp [supportPairs_def]

/-- Number of nonzero entries `n_{p_A} = |Ω_A|` of `A`. -/
noncomputable def patternCount (A : Matrix ι ι ℝ) : ℕ := (supportPairs A).card

theorem patternCount_def (A : Matrix ι ι ℝ) : patternCount A = (supportPairs A).card := by rfl

theorem InPattern.mono {M N Δ : Matrix ι ι ℝ} (hMN : supportPairs M ⊆ supportPairs N)
    (h : InPattern M Δ) : InPattern N Δ := by
  intro i j hN
  by_contra hΔ
  have hM : M i j ≠ 0 := fun hz ↦ hΔ (h.eq_zero hz)
  have hmem : (i, j) ∈ supportPairs N := hMN ((mem_supportPairs_iff M (i, j)).mpr hM)
  exact (mem_supportPairs_iff N (i, j)).mp hmem hN

/-- Weighted out-degree vector `A *ᵥ 1`, whose `i`-th entry is `∑ j, A i j`. -/
def degreeVec (A : Matrix ι ι ℝ) : ι → ℝ := A *ᵥ (fun _ ↦ 1)

theorem degreeVec_def (A : Matrix ι ι ℝ) : degreeVec A = A *ᵥ (fun _ ↦ 1) := by rfl

@[simp]
theorem degreeVec_apply (A : Matrix ι ι ℝ) (i : ι) : degreeVec A i = ∑ j : ι, A i j := by
  simp [degreeVec_def, Matrix.mulVec, dotProduct]

/-- Degree matrix `D = diag(A *ᵥ 1)`. -/
def degreeMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (degreeVec A)

theorem degreeMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    degreeMatrix A = Matrix.diagonal (degreeVec A) := by rfl

@[simp]
theorem degreeMatrix_apply_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    degreeMatrix A i i = degreeVec A i := by
  simp [degreeMatrix_def]

@[simp]
theorem degreeMatrix_apply_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    degreeMatrix A i j = 0 := by
  simp [degreeMatrix_def, hij]

theorem degreeVec_pos_of_isIrreducible [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (i : ι) : 0 < degreeVec A i := by
  obtain ⟨j, hj⟩ := hA.exists_pos i
  rw [degreeVec_apply]
  exact Finset.sum_pos' (fun k _ ↦ hA.nonneg i k) ⟨j, Finset.mem_univ j, hj⟩

end PatternsAndDegrees

section NormsAndBounds

variable {l m n ι : Type*}

theorem entryL1Norm_eq_l1VecNorm_vec [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.entryL1Norm A = Matrix.l1VecNorm A.vec := by
  rw [Matrix.entryL1Norm_def, Matrix.l1VecNorm_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

theorem l1OpNorm_le_entryL1Norm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.l1OpNorm A ≤ Matrix.entryL1Norm A := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Matrix.l1OpNorm_def, Matrix.linftyOpNorm_def, Matrix.entryL1Norm_def]
  · rw [Matrix.l1OpNorm_eq_sup'_colSum, Matrix.entryL1Norm_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (A l k))
      (Finset.mem_univ j)

theorem linftyOpNorm_le_entryL1Norm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.linftyOpNorm A ≤ Matrix.entryL1Norm A := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [Matrix.linftyOpNorm_def, Matrix.entryL1Norm_def]
  · rw [Matrix.linftyOpNorm_eq_sup'_rowSum, Matrix.entryL1Norm_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (A k l))
      (Finset.mem_univ i)

theorem l1VecNorm_ones [Fintype n] :
    Matrix.l1VecNorm (fun _ : n ↦ (1 : ℝ)) = Fintype.card n := by
  simp [Matrix.l1VecNorm_def]

/-- Frobenius matrix norm `‖A‖_F = (∑ i, ∑ j, (A i j)^2)^(1/2)`. -/
noncomputable def frobeniusNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

theorem frobeniusNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by rfl

@[simp]
theorem frobeniusNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_eq_norm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
    frobeniusNorm A = ‖A‖ := by
  dsimp only
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    ?_)
  simp [Real.norm_eq_abs, sq_abs]

theorem vecL2Norm_eq_sqrt_sum_sq [Fintype n] (v : n → ℝ) :
    Matrix.vecL2Norm v = Real.sqrt (∑ i : n, (v i) ^ 2) := by
  have h : frobeniusNorm (Matrix.replicateCol Unit v) = Matrix.vecL2Norm v := by
    rw [frobeniusNorm_eq_norm, Matrix.frobenius_norm_replicateCol, Matrix.vecL2Norm_eq_norm_toLp]
  rw [← h, frobeniusNorm_def]
  simp [Matrix.replicateCol_apply]

theorem vecL2Norm_sq_eq_sum_sq [Fintype n] (v : n → ℝ) :
    Matrix.vecL2Norm v ^ 2 = ∑ i : n, (v i) ^ 2 := by
  rw [vecL2Norm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem vecL2Norm_ones [Fintype n] :
    Matrix.vecL2Norm (fun _ : n ↦ (1 : ℝ)) = Real.sqrt (Fintype.card n) := by
  rw [vecL2Norm_eq_sqrt_sum_sq]
  simp

theorem frobeniusNorm_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frobeniusNorm_eq_vecL2Norm_vec [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Matrix.vecL2Norm A.vec := by
  rw [frobeniusNorm_def, vecL2Norm_eq_sqrt_sum_sq, Fintype.sum_prod_type_right]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp

theorem frobeniusNorm_mul_le [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := l) (n := m) (α := ℝ)
  simpa only [frobeniusNorm_eq_norm] using Matrix.frobenius_norm_mul A B

theorem vecL2Norm_mulVec_le_frobeniusNorm [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    Matrix.vecL2Norm (A *ᵥ v) ≤ frobeniusNorm A * Matrix.vecL2Norm v := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := Unit) (α := ℝ)
  have hcol : Matrix.replicateCol Unit (A *ᵥ v) = A * Matrix.replicateCol Unit v := by
    ext i _
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hmul : frobeniusNorm (Matrix.replicateCol Unit (A *ᵥ v)) ≤
      frobeniusNorm A * frobeniusNorm (Matrix.replicateCol Unit v) := by
    rw [hcol]
    exact frobeniusNorm_mul_le A (Matrix.replicateCol Unit v)
  have hL : frobeniusNorm (Matrix.replicateCol Unit (A *ᵥ v)) = Matrix.vecL2Norm (A *ᵥ v) := by
    rw [frobeniusNorm_eq_norm, Matrix.frobenius_norm_replicateCol, Matrix.vecL2Norm_eq_norm_toLp]
  have hR : frobeniusNorm (Matrix.replicateCol Unit v) = Matrix.vecL2Norm v := by
    rw [frobeniusNorm_eq_norm, Matrix.frobenius_norm_replicateCol, Matrix.vecL2Norm_eq_norm_toLp]
  rwa [hL, hR] at hmul

theorem frobeniusNorm_diagonal_mul_le [Fintype m] [Fintype n] [DecidableEq m]
    (d : m → ℝ) (A : Matrix m n ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    frobeniusNorm (Matrix.diagonal d * A) ≤ M * frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : m, ∑ j : n, ((Matrix.diagonal d * A) i j) ^ 2
      = ∑ i : m, ∑ j : n, (d i) ^ 2 * (A i j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.diagonal_mul]
          ring
    _ ≤ ∑ i : m, ∑ j : n, M ^ 2 * (A i j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (d i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    _ = M ^ 2 * ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
          simp_rw [← Finset.mul_sum]

theorem frobeniusNorm_mul_diagonal_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (d : n → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ j, |d j| ≤ M) :
    frobeniusNorm (A * Matrix.diagonal d) ≤ M * frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : m, ∑ j : n, ((A * Matrix.diagonal d) i j) ^ 2
      = ∑ i : m, ∑ j : n, (d j) ^ 2 * (A i j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_diagonal]
          ring
    _ ≤ ∑ i : m, ∑ j : n, M ^ 2 * (A i j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (d j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
    _ = M ^ 2 * ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
          simp_rw [← Finset.mul_sum]

theorem frobeniusNorm_pos_of_isUnit [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < frobeniusNorm A := by
  rw [frobeniusNorm_def, Real.sqrt_pos]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow : ∃ j₀, A i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero (Matrix.det_eq_zero_of_row_eq_zero i₀ h)
  obtain ⟨j₀, hj₀⟩ := hrow
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩⟩

theorem linftyOpNorm_mul_le [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.linftyOpNorm (A * B) ≤ Matrix.linftyOpNorm A * Matrix.linftyOpNorm B := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := l) (n := m) (α := ℝ)
  simpa only [Matrix.linftyOpNorm_eq_norm] using Matrix.linfty_opNorm_mul A B

theorem l1OpNorm_mul_le [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.l1OpNorm (A * B) ≤ Matrix.l1OpNorm A * Matrix.l1OpNorm B := by
  rw [Matrix.l1OpNorm_def, Matrix.transpose_mul, mul_comm (Matrix.l1OpNorm A)]
  exact linftyOpNorm_mul_le Bᵀ Aᵀ

theorem linftyOpNorm_pos_of_isUnit [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < Matrix.linftyOpNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow : ∃ j₀, A i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero (Matrix.det_eq_zero_of_row_eq_zero i₀ h)
  obtain ⟨j₀, hj₀⟩ := hrow
  rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
  refine lt_of_lt_of_le (abs_pos.mpr hj₀) ?_
  refine le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (A i₀ j)) (Finset.mem_univ j₀)) ?_
  exact Finset.le_sup' (fun i : ι ↦ ∑ j : ι, |A i j|) (Finset.mem_univ i₀)

theorem l1OpNorm_pos_of_isUnit [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < Matrix.l1OpNorm A := by
  rw [Matrix.l1OpNorm_def]
  have hAt : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hA)
  exact linftyOpNorm_pos_of_isUnit hAt

theorem linftyOpNorm_diagonal [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ℝ) :
    Matrix.linftyOpNorm (Matrix.diagonal d) = Matrix.linftyVecNorm d := by
  rw [Matrix.linftyOpNorm_eq_sup'_rowSum, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem l1OpNorm_diagonal [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ℝ) :
    Matrix.l1OpNorm (Matrix.diagonal d) = Matrix.linftyVecNorm d := by
  rw [Matrix.l1OpNorm_def, Matrix.diagonal_transpose, linftyOpNorm_diagonal]

theorem l1VecNorm_mulVec_le [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    Matrix.l1VecNorm (A *ᵥ v) ≤ Matrix.l1OpNorm A * Matrix.l1VecNorm v := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Matrix.l1VecNorm_def, Matrix.mulVec, dotProduct]
  · calc Matrix.l1VecNorm (A *ᵥ v)
        = ∑ i : m, |∑ j : n, A i j * v j| := rfl
      _ ≤ ∑ i : m, ∑ j : n, |A i j| * |v j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ A i j * v j) Finset.univ
      _ = ∑ j : n, (∑ i : m, |A i j|) * |v j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ j : n, Matrix.l1OpNorm A * |v j| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [Matrix.l1OpNorm_eq_sup'_colSum]
          exact Finset.le_sup' (fun k : n ↦ ∑ i : m, |A i k|) (Finset.mem_univ j)
      _ = Matrix.l1OpNorm A * Matrix.l1VecNorm v := by
          rw [← Finset.mul_sum, Matrix.l1VecNorm_def]

theorem linftyVecNorm_mulVec_le [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    Matrix.linftyVecNorm (A *ᵥ v) ≤ Matrix.linftyOpNorm A * Matrix.linftyVecNorm v := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  have hv : ‖v‖ = Matrix.linftyVecNorm v := by
    rw [Pi.norm_def, Matrix.linftyVecNorm_def]
  have hAv : ‖A *ᵥ v‖ = Matrix.linftyVecNorm (A *ᵥ v) := by
    rw [Pi.norm_def, Matrix.linftyVecNorm_def]
  rw [← hAv, ← hv, Matrix.linftyOpNorm_eq_norm]
  exact Matrix.linfty_opNorm_mulVec A v

theorem linftyVecNorm_le_vecL2Norm [Fintype n] (v : n → ℝ) :
    Matrix.linftyVecNorm v ≤ Matrix.vecL2Norm v := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Matrix.linftyVecNorm_def, vecL2Norm_eq_sqrt_sum_sq]
  · rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, vecL2Norm_eq_sqrt_sum_sq]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← Real.sqrt_sq (abs_nonneg (v i)), sq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

theorem linftyOpNorm_one [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Matrix.linftyOpNorm (1 : Matrix ι ι ℝ) = 1 := by
  rw [← Matrix.diagonal_one, linftyOpNorm_diagonal, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
  simp

theorem linftyOpNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    Matrix.linftyOpNorm (A + B) ≤ Matrix.linftyOpNorm A + Matrix.linftyOpNorm B := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  simpa only [Matrix.linftyOpNorm_eq_norm] using norm_add_le A B

theorem linftyOpNorm_inv_one_sub_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Matrix.linftyOpNorm Q < 1) :
    IsUnit ((1 : Matrix ι ι ℝ) - Q) ∧
      Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - Q)⁻¹ ≤ (1 - Matrix.linftyOpNorm Q)⁻¹ := by
  have hρ : Matrix.perronRoot Q < 1 := (Matrix.perronRoot_le_linftyOpNorm Q).trans_lt hQ
  have hunit : IsUnit ((1 : Matrix ι ι ℝ) - Q) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  refine ⟨hunit, ?_⟩
  set R : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - Q)⁻¹
  have hmul : ((1 : Matrix ι ι ℝ) - Q) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hR_eq : R = 1 + Q * R := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hle : Matrix.linftyOpNorm R ≤ 1 + Matrix.linftyOpNorm Q * Matrix.linftyOpNorm R := by
    calc Matrix.linftyOpNorm R
        = Matrix.linftyOpNorm (1 + Q * R) := congrArg Matrix.linftyOpNorm hR_eq
      _ ≤ Matrix.linftyOpNorm (1 : Matrix ι ι ℝ) + Matrix.linftyOpNorm (Q * R) :=
          linftyOpNorm_add_le _ _
      _ ≤ 1 + Matrix.linftyOpNorm Q * Matrix.linftyOpNorm R := by
          rw [linftyOpNorm_one]
          exact add_le_add_right (linftyOpNorm_mul_le Q R) _
  have h1Q : 0 < 1 - Matrix.linftyOpNorm Q := sub_pos.mpr hQ
  rw [← one_div, le_div_iff₀ h1Q]
  linarith

end NormsAndBounds

section KatzCentrality

private lemma map_ofReal_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp

private lemma spectralRadius_smul_real {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix ι ι ℂ) :
    spectralRadius ℂ ((c : ℂ) • M) = ‖(c : ℂ)‖₊ * spectralRadius ℂ M := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmul_c : ((c : ℂ) • (1 : Matrix ι ι ℂ)) * ((c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hc', one_smul]
  have hmul_ci : ((c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) * ((c : ℂ) • (1 : Matrix ι ι ℂ)) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hc', one_smul]
  have hunit_c : IsUnit ((c : ℂ) • (1 : Matrix ι ι ℂ)) :=
    ⟨⟨(c : ℂ) • (1 : Matrix ι ι ℂ), (c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ), hmul_c, hmul_ci⟩, rfl⟩
  have hunit_ci : IsUnit ((c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) :=
    ⟨⟨(c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ), (c : ℂ) • (1 : Matrix ι ι ℂ), hmul_ci, hmul_c⟩, rfl⟩
  have hspec : spectrum ℂ ((c : ℂ) • M) = (fun z : ℂ ↦ (c : ℂ) * z) '' spectrum ℂ M := by
    ext μ
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hu
      refine ⟨(c : ℂ)⁻¹ * μ, fun h ↦ hu ?_, by field_simp [hc']⟩
      have hfac : ((c : ℂ) • (1 : Matrix ι ι ℂ)) * (((c : ℂ)⁻¹ * μ) • (1 : Matrix ι ι ℂ) - M) =
          μ • (1 : Matrix ι ι ℂ) - (c : ℂ) • M := by
        rw [mul_sub, smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel_left₀ hc', smul_mul_assoc,
          Matrix.one_mul]
      exact hfac ▸ hunit_c.mul h
    · rintro ⟨z, hz, rfl⟩ h
      have hfac : ((c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) *
          (((c : ℂ) * z) • (1 : Matrix ι ι ℂ) - (c : ℂ) • M) = z • (1 : Matrix ι ι ℂ) - M := by
        rw [mul_sub, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel_left₀ hc',
          smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hc', one_smul]
      exact hz (hfac ▸ hunit_ci.mul h)
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  simp only [iSup_image, ← ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun z ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [nnNorm_mul, NNReal.coe_mul, ENNReal.ofReal_mul (NNReal.coe_nonneg _)]

theorem perronRoot_smul_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0_le : Matrix.perronRoot (0 : Matrix ι ι ℝ) ≤ 0 := by
      have hlin : Matrix.linftyOpNorm (0 : Matrix ι ι ℝ) = 0 := by
        simp [Matrix.linftyOpNorm_def]
      exact (Matrix.perronRoot_le_linftyOpNorm _).trans_eq hlin
    have h0_eq : Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 :=
      le_antisymm h0_le (Matrix.perronRoot_nonneg _)
    simp [h0_eq]
  · rw [Matrix.perronRoot_def, Matrix.perronRoot_def, map_ofReal_smul,
      spectralRadius_smul_real hc0, Complex.nnNorm_real, Real.nnNorm_of_nonneg hc,
      ENNReal.toReal_mul]
    simp

theorem perronRoot_pos_of_rowSum_pos {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i) : 0 < Matrix.perronRoot A := by
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ degreeVec A i)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow i
  have hle : ∀ i, c ≤ ∑ j, A i j := fun i ↦
    (Finset.inf'_le (fun k ↦ degreeVec A k) (Finset.mem_univ i)).trans_eq (degreeVec_apply A i)
  exact lt_of_lt_of_le hc_pos (Matrix.le_perronRoot_of_le_rowSum hA hc_pos.le hle)

theorem perronRoot_smul_lt_one_of_lt_inv {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {A : Matrix ι ι ℝ} (hρ : Matrix.perronRoot A < α⁻¹) : Matrix.perronRoot (α • A) < 1 := by
  rw [perronRoot_smul_nonneg hα.le]
  calc α * Matrix.perronRoot A < α * α⁻¹ := mul_lt_mul_of_pos_left hρ hα
    _ = 1 := mul_inv_cancel₀ hα.ne'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isUnit_one_sub_smul_of_perronRoot_lt {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hρ : Matrix.perronRoot A < α⁻¹) : IsUnit ((1 : Matrix ι ι ℝ) - α • A) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_smul_lt_one_of_lt_inv hα hρ)

theorem inv_one_sub_smul_nonneg_of_perronRoot_lt {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A < α⁻¹) (i j : ι) :
    0 ≤ ((1 : Matrix ι ι ℝ) - α • A)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (fun a b ↦ mul_nonneg hα.le (hA a b))
    (perronRoot_smul_lt_one_of_lt_inv hα hρ) i j

/-- Katz centrality vector `μ = (I - α A)⁻¹ 1`. -/
noncomputable def katzCentrality (α : ℝ) (A : Matrix ι ι ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (fun _ ↦ 1)

theorem katzCentrality_def (α : ℝ) (A : Matrix ι ι ℝ) :
    katzCentrality α A = ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (fun _ ↦ 1) := by rfl

@[simp]
theorem katzCentrality_apply (α : ℝ) (A : Matrix ι ι ℝ) (i : ι) :
    katzCentrality α A i = ∑ j : ι, ((1 : Matrix ι ι ℝ) - α • A)⁻¹ i j := by
  simp [katzCentrality_def, Matrix.mulVec, dotProduct]

theorem one_sub_smul_mulVec_katzCentrality {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hρ : Matrix.perronRoot A < α⁻¹) :
    ((1 : Matrix ι ι ℝ) - α • A) *ᵥ katzCentrality α A = fun _ ↦ 1 := by
  have hu := isUnit_one_sub_smul_of_perronRoot_lt hα hρ
  have hmul : ((1 : Matrix ι ι ℝ) - α • A) * ((1 : Matrix ι ι ℝ) - α • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [katzCentrality_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

theorem one_le_katzCentrality {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A < α⁻¹) (i : ι) :
    1 ≤ katzCentrality α A i := by
  have hnn : ∀ a b, 0 ≤ ((1 : Matrix ι ι ℝ) - α • A)⁻¹ a b :=
    inv_one_sub_smul_nonneg_of_perronRoot_lt hα hA hρ
  have hu := isUnit_one_sub_smul_of_perronRoot_lt hα hρ
  have hmul : ((1 : Matrix ι ι ℝ) - α • A) * ((1 : Matrix ι ι ℝ) - α • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hR_eq : ((1 : Matrix ι ι ℝ) - α • A)⁻¹ =
      1 + (α • A) * ((1 : Matrix ι ι ℝ) - α • A)⁻¹ := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hdiag : 1 ≤ ((1 : Matrix ι ι ℝ) - α • A)⁻¹ i i := by
    rw [hR_eq]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    refine le_add_of_nonneg_right ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hα.le (hA i k)) (hnn k i)
  rw [katzCentrality_apply]
  exact hdiag.trans (Finset.single_le_sum (fun j _ ↦ hnn i j) (Finset.mem_univ i))

end KatzCentrality

section PageRankCentrality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transition matrix `D⁻¹ A` associated to adjacency matrix `A` and degree matrix `D`. -/
noncomputable def transitionMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (degreeMatrix A)⁻¹ * A

theorem transitionMatrix_def (A : Matrix ι ι ℝ) :
    transitionMatrix A = (degreeMatrix A)⁻¹ * A := by rfl

theorem transitionMatrix_apply {A : Matrix ι ι ℝ} (hrow : ∀ k, degreeVec A k ≠ 0) (i j : ι) :
    transitionMatrix A i j = (degreeVec A i)⁻¹ * A i j := by
  let u : (ι → ℝ)ˣ :=
    ⟨degreeVec A, fun k ↦ (degreeVec A k)⁻¹,
      funext fun k ↦ mul_inv_cancel₀ (hrow k),
      funext fun k ↦ inv_mul_cancel₀ (hrow k)⟩
  have hinv : Ring.inverse (degreeVec A) = fun k ↦ (degreeVec A k)⁻¹ :=
    Ring.inverse_unit u
  rw [transitionMatrix_def, degreeMatrix_def, Matrix.inv_diagonal, hinv, Matrix.diagonal_mul]

theorem transitionMatrix_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 ≤ transitionMatrix A i j := by
  by_cases hrow : ∀ k, degreeVec A k ≠ 0
  · rw [transitionMatrix_apply hrow]
    refine mul_nonneg (inv_nonneg.mpr ?_) (hA i j)
    rw [degreeVec_apply]
    exact Finset.sum_nonneg fun k _ ↦ hA i k
  · push Not at hrow
    obtain ⟨k, hk⟩ := hrow
    have hnu : ¬ IsUnit (degreeVec A) := by
      rintro ⟨u, hu⟩
      have h1 := congrFun u.mul_inv k
      have hk0 : (u : ι → ℝ) k = 0 := by rw [hu]; exact hk
      simp [hk0] at h1
    rw [transitionMatrix_def, degreeMatrix_def, Matrix.inv_diagonal,
      Ring.inverse_non_unit _ hnu]
    simp

theorem transitionMatrix_mem_rowStochastic {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i) :
    transitionMatrix A ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨transitionMatrix_nonneg hA, fun i ↦ ?_⟩
  simp only [transitionMatrix_apply (fun k ↦ (hrow k).ne'), ← Finset.mul_sum, ← degreeVec_apply]
  exact inv_mul_cancel₀ (hrow i).ne'

theorem transitionMatrix_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hrow : ∀ i, 0 < degreeVec A i) :
    (transitionMatrix A).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (transitionMatrix_nonneg hA.nonneg)]
  intro i j
  obtain ⟨m, hm1, hmpos⟩ := (Matrix.isIrreducible_iff_forall_hasAccess hA.nonneg).mp hA i j
  have hpow : ∀ k : ℕ, ∀ a b : ι, 0 < (A ^ k) a b → 0 < (transitionMatrix A ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      simpa using hab
    | succ k ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply] at hab ⊢
      have ⟨c, _, hc⟩ : ∃ c ∈ Finset.univ, 0 < (A ^ k) a c * A c b := by
        by_contra! hle
        exact hab.not_ge (Finset.sum_nonpos fun x hx ↦ hle x hx)
      have hac : 0 < (A ^ k) a c := by
        rcases mul_pos_iff.mp hc with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd (Matrix.pow_apply_nonneg hA.nonneg k a c) h1.not_ge
      have hcb : 0 < A c b := by
        rcases mul_pos_iff.mp hc with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd (hA.nonneg c b) h2.not_ge
      have h1 : 0 < (transitionMatrix A ^ k) a c := ih a c hac
      have h2 : 0 < transitionMatrix A c b := by
        rw [transitionMatrix_apply (fun k ↦ (hrow k).ne')]
        exact mul_pos (inv_pos.mpr (hrow c)) hcb
      exact Finset.sum_pos' (fun x _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg (transitionMatrix_nonneg hA.nonneg) k a x)
        (transitionMatrix_nonneg hA.nonneg x b)) ⟨c, Finset.mem_univ c, mul_pos h1 h2⟩
  exact ⟨m, hm1, hpow m i j hmpos⟩

/-- Column-stochastic Google matrix `G = α (D⁻¹ A)ᵀ + (1 - α) v 1ᵀ`. -/
noncomputable def googleMatrix (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  α • (transitionMatrix A)ᵀ + (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)

theorem googleMatrix_def (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    googleMatrix α A v = α • (transitionMatrix A)ᵀ + (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1) :=
  by rfl

@[simp]
theorem googleMatrix_apply (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) (i j : ι) :
    googleMatrix α A v i j = α * transitionMatrix A j i + (1 - α) * v i := by
  simp [googleMatrix_def, Matrix.vecMulVec_apply]

/-- Row-stochastic Google matrix `G_row = α D⁻¹ A + (1 - α) 1 vᵀ`. -/
noncomputable def googleRowMatrix (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  α • transitionMatrix A + (1 - α) • Matrix.vecMulVec (fun _ ↦ 1) v

theorem googleRowMatrix_def (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    googleRowMatrix α A v = α • transitionMatrix A + (1 - α) • Matrix.vecMulVec (fun _ ↦ 1) v :=
  by rfl

@[simp]
theorem googleRowMatrix_apply (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) (i j : ι) :
    googleRowMatrix α A v i j = α * transitionMatrix A i j + (1 - α) * v j := by
  simp [googleRowMatrix_def, Matrix.vecMulVec_apply]

theorem googleRowMatrix_transpose (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (googleRowMatrix α A v)ᵀ = googleMatrix α A v := by
  ext i j
  simp

theorem googleRowMatrix_mem_rowStochastic {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_sum : ∑ i : ι, v i = 1) :
    googleRowMatrix α A v ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [googleRowMatrix_apply]
    exact add_nonneg (mul_nonneg hα0 (transitionMatrix_nonneg hA i j))
      (mul_nonneg (sub_nonneg.mpr hα1) (hv j))
  · simp only [googleRowMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hP := (Matrix.mem_rowStochastic_iff_sum.mp
      (transitionMatrix_mem_rowStochastic hA hrow)).2 i
    rw [hP, hv_sum]
    ring

theorem googleMatrix_mem_colStochastic {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_sum : ∑ i : ι, v i = 1) :
    googleMatrix α A v ∈ Matrix.colStochastic ℝ ι := by
  rw [← googleRowMatrix_transpose, Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic]
  exact googleRowMatrix_mem_rowStochastic hα0 hα1 hA hrow hv hv_sum

theorem googleMatrix_mulVec_eq_iff {α : ℝ} (hα : α ≠ 1) (A : Matrix ι ι ℝ)
    {v : ι → ℝ} (hv_sum : ∑ i : ι, v i = 1) (hrow : ∀ i, 0 < degreeVec A i)
    {A_nn : ∀ i j, 0 ≤ A i j} (π : ι → ℝ) :
    (googleMatrix α A v *ᵥ π = π ∧ ∑ i : ι, π i = 1) ↔
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ π = (1 - α) • v := by
  have hP := (Matrix.mem_rowStochastic_iff_sum.mp
    (transitionMatrix_mem_rowStochastic A_nn hrow)).2
  constructor
  · rintro ⟨hGπ, hπ_sum⟩
    have hG' : α • (transitionMatrix A)ᵀ *ᵥ π + (1 - α) • v = π := by
      have hvec : (Matrix.vecMulVec v (fun _ : ι ↦ (1 : ℝ))) *ᵥ π = v := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hπ_sum]
      rw [googleMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, hvec] at hGπ
      exact hGπ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    have hi := congrFun hG' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    linarith
  · intro hlin
    have hsum_P : ∑ i : ι, ((transitionMatrix A)ᵀ *ᵥ π) i = ∑ j : ι, π j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_mul, hP j, one_mul]
    have hsum_eq : (1 - α) * ∑ i : ι, π i = (1 - α) * 1 := by
      have htot := congrArg (Finset.univ.sum ·) hlin
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
      rw [hsum_P, hv_sum] at htot
      linarith
    have h1α : (1 - α) ≠ 0 := sub_ne_zero.mpr hα.symm
    have hπ_sum : ∑ i : ι, π i = 1 := mul_left_cancel₀ h1α hsum_eq
    refine ⟨?_, hπ_sum⟩
    have hvec : (Matrix.vecMulVec v (fun _ : ι ↦ (1 : ℝ))) *ᵥ π = v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hπ_sum]
    rw [googleMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hvec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
    ext i
    have hi := congrFun hlin i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith

theorem isUnit_one_sub_smul_transitionMatrix [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i) :
    IsUnit ((1 : Matrix ι ι ℝ) - α • transitionMatrix A) := by
  have hP := transitionMatrix_mem_rowStochastic hA hrow
  have hρ : Matrix.perronRoot (transitionMatrix A) = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic hP
  have hρα : Matrix.perronRoot (α • transitionMatrix A) < 1 := by
    rw [perronRoot_smul_nonneg hα0, hρ, mul_one]
    exact hα1
  exact Matrix.isUnit_one_sub_of_perronRoot_lt_one hρα

theorem isUnit_one_sub_smul_transitionMatrix_transpose [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i) :
    IsUnit ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) := by
  have hu := isUnit_one_sub_smul_transitionMatrix hα0 hα1 hA hrow
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have huT : IsUnit ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  simpa only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul] using huT

/-- PageRank centrality vector `π = (I - α (D⁻¹ A)ᵀ)⁻¹ ((1 - α) v)`. -/
noncomputable def pageRankVector (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *ᵥ ((1 - α) • v)

theorem pageRankVector_def (α : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    pageRankVector α A v = ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *ᵥ ((1 - α) • v) :=
  by rfl

theorem existsUnique_pageRankVector [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {v : ι → ℝ} (hv_sum : ∑ i : ι, v i = 1) :
    ∃! π : ι → ℝ, googleMatrix α A v *ᵥ π = π ∧ ∑ i : ι, π i = 1 := by
  have hu := isUnit_one_sub_smul_transitionMatrix_transpose hα0 hα1 hA hrow
  have hmul : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hmul' : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  refine ⟨pageRankVector α A v, ?_, fun π hπ ↦ ?_⟩
  · dsimp only
    rw [googleMatrix_mulVec_eq_iff hα1.ne A hv_sum hrow (A_nn := hA), pageRankVector_def,
      Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  · dsimp only at hπ
    rw [googleMatrix_mulVec_eq_iff hα1.ne A hv_sum hrow (A_nn := hA)] at hπ
    rw [pageRankVector_def, ← hπ, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]

theorem pageRankVector_nonneg [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) : 0 ≤ pageRankVector α A v i := by
  have hP := transitionMatrix_mem_rowStochastic hA hrow
  have hρ : Matrix.perronRoot (transitionMatrix A) = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic hP
  have hρα : Matrix.perronRoot (α • (transitionMatrix A)ᵀ) < 1 := by
    rw [perronRoot_smul_nonneg hα0, Matrix.perronRoot_transpose, hρ, mul_one]
    exact hα1
  have hinv_nn : ∀ a b, 0 ≤ ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ a b :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
      (fun a b ↦ mul_nonneg hα0 (transitionMatrix_nonneg hA b a)) hρα
  rw [pageRankVector_def, Matrix.mulVec]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hinv_nn i j) (mul_nonneg (sub_nonneg.mpr hα1.le) (hv j))

theorem pageRankVector_pos [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i : ι) : 0 < pageRankVector α A v i := by
  have hu := isUnit_one_sub_smul_transitionMatrix_transpose hα0 hα1 hA hrow
  have hmul : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hP := transitionMatrix_mem_rowStochastic hA hrow
  have hρ : Matrix.perronRoot (transitionMatrix A) = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic hP
  have hρα : Matrix.perronRoot (α • (transitionMatrix A)ᵀ) < 1 := by
    rw [perronRoot_smul_nonneg hα0, Matrix.perronRoot_transpose, hρ, mul_one]
    exact hα1
  have hinv_nn : ∀ a b, 0 ≤ ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ a b :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
      (fun a b ↦ mul_nonneg hα0 (transitionMatrix_nonneg hA b a)) hρα
  have hdiag : 1 ≤ ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ i i := by
    have hR : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ =
        1 + (α • (transitionMatrix A)ᵀ) * ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ := by
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
      exact hmul
    rw [hR]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    refine le_add_of_nonneg_right ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg hα0 (transitionMatrix_nonneg hA k i)) (hinv_nn k i)
  rw [pageRankVector_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_pos' (fun j _ ↦
    mul_nonneg (hinv_nn i j) (mul_nonneg (sub_nonneg.mpr hα1.le) (hv j).le))
    ⟨i, Finset.mem_univ i, mul_pos (by linarith) (mul_pos (sub_pos.mpr hα1) (hv i))⟩

end PageRankCentrality

end Papers.arxiv_2409_02524
