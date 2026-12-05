module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Path-Graph Dirac Operators, Reduced Matrices `L(d, z)` and `T(d, z)`, and Parity Shuffle

This module formalizes the path-graph matrix constructions and spectral/norm identities from
Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`, Section 3.1):

1. **Path Dirac matrix and `L(d, z)`**: `pathDiracMatrix`, compatibility with
   `SimpleGraph.pathGraph n`, characterization `eq_pathDiracMatrix_of_symm_tridiag`, and
   `pathLMatrix` with linearity and symmetry APIs.
2. **Reduced matrix `T(d, z)` and elementary rank-one summands `R_j`**: `pathTMatrix`,
   `pathTMatrix_apply_edge`, `pathRMatrix`, `pathTMatrix_eq_sum_smul_pathRMatrix`, and entrywise
   bounds by the Euclidean operator norm.
3. **Parity-shuffle similarity and spectral identities**: `parityShuffleEquiv`,
   `pathLMatrix_reindex_parityShuffleEquiv`,
   `l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix`,
   `realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix`, and alternating-sign conjugation
   `gkSignMatrix_mul_pathLMatrix_mul`.

## Main declarations

- `Papers.arxiv_2409_04146.pathDiracMatrix`,
  `Papers.arxiv_2409_04146.pathDiracMatrix_compat_pathGraph`,
  `Papers.arxiv_2409_04146.eq_pathDiracMatrix_of_symm_tridiag`
- `Papers.arxiv_2409_04146.pathLMatrix`, `Papers.arxiv_2409_04146.pathTMatrix`,
  `Papers.arxiv_2409_04146.pathRMatrix`,
  `Papers.arxiv_2409_04146.pathTMatrix_eq_sum_smul_pathRMatrix`
- `Papers.arxiv_2409_04146.parityShuffleEquiv`,
  `Papers.arxiv_2409_04146.pathLMatrix_reindex_parityShuffleEquiv`,
  `Papers.arxiv_2409_04146.l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix`,
  `Papers.arxiv_2409_04146.realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix`,
  `Papers.arxiv_2409_04146.gkSignMatrix_mul_pathLMatrix_mul`

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Section `\label{sect:path}`:
- `\label{eq-Dirac-op}`: `pathDiracMatrix`, `pathDiracMatrix_compat_pathGraph`,
  `eq_pathDiracMatrix_of_symm_tridiag`.
- `\label{def:LandT}`, `\label{rem:dtomunu}`: `pathLMatrix`, `pathTMatrix`,
  `pathTMatrix_apply_edge`, `pathRMatrix`.
- `\label{L:equiv}` (block-shuffle, norm, spectral-radius, and sign-symmetry ingredients):
  `parityShuffleEquiv`, `pathLMatrix_reindex_parityShuffleEquiv`,
  `l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix`,
  `realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix`,
  `gkSignMatrix_mul_pathLMatrix_mul`.

## Formalization notes

None.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
  NNReal ENNReal

namespace Papers.arxiv_2409_04146

/-! ### 1. Path Dirac Matrix and Symmetric Tridiagonal Matrix `L(d, z)` -/

section PathMatrices

/-- Real `n × n` path-graph Dirac matrix with zero diagonal and superdiagonal and subdiagonal
entries `d : Fin (n - 1) → ℝ`. -/
def pathDiracMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symTridiag n 0 d

/-- Definitional expansion of `pathDiracMatrix`. -/
theorem pathDiracMatrix_def (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathDiracMatrix n d = Matrix.symTridiag n 0 d := by rfl

@[simp, grind =]
theorem pathDiracMatrix_apply_self {n : ℕ} (d : Fin (n - 1) → ℝ) (i : Fin n) :
    pathDiracMatrix n d i i = 0 :=
  symTridiag_apply_self 0 d i

@[simp, grind =]
theorem pathDiracMatrix_apply_succ {n : ℕ} (d : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    pathDiracMatrix n d ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = d i :=
  symTridiag_succ 0 d i

@[simp, grind =]
theorem pathDiracMatrix_apply_pred {n : ℕ} (d : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    pathDiracMatrix n d ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = d i :=
  symTridiag_pred 0 d i

/-- Entries of `pathDiracMatrix` outside the main diagonal and adjacent off-diagonals vanish. -/
theorem pathDiracMatrix_eq_zero_of_dist_gt_one {n : ℕ} (d : Fin (n - 1) → ℝ) {i j : Fin n}
    (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    pathDiracMatrix n d i j = 0 :=
  symTridiag_eq_zero_of_dist_gt_one 0 d hij h1 h2

@[simp, grind =]
theorem pathDiracMatrix_transpose {n : ℕ} (d : Fin (n - 1) → ℝ) :
    (pathDiracMatrix n d)ᵀ = pathDiracMatrix n d :=
  symTridiag_transpose 0 d

/-- Every `pathDiracMatrix n d` is symmetric. -/
theorem isSymm_pathDiracMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) :
    (pathDiracMatrix n d).IsSymm :=
  isSymm_symTridiag n 0 d

/-- Every `pathDiracMatrix n d` is Hermitian over `ℝ`. -/
theorem isHermitian_pathDiracMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) :
    (pathDiracMatrix n d).IsHermitian :=
  isHermitian_symTridiag n 0 d

/-- Every `pathDiracMatrix n d` is tridiagonal. -/
theorem isTridiagonal_pathDiracMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) :
    (pathDiracMatrix n d).IsTridiagonal := by
  intro i j hij
  exact pathDiracMatrix_eq_zero_of_dist_gt_one d
    (fun h ↦ by subst h; omega) (by omega) (by omega)

/-- Compatibility of `pathDiracMatrix n d` with `SimpleGraph.pathGraph n`: distinct non-adjacent
vertices have zero matrix entry. -/
theorem pathDiracMatrix_compat_pathGraph (n : ℕ) (d : Fin (n - 1) → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hadj : ¬ (SimpleGraph.pathGraph n).Adj i j) :
    pathDiracMatrix n d i j = 0 := by
  rw [SimpleGraph.pathGraph_adj] at hadj
  exact symTridiag_eq_zero_of_dist_gt_one 0 d hij
    (fun h ↦ hadj (Or.inl h)) (fun h ↦ hadj (Or.inr h))

/-- Every non-adjacent pair `(i, j)` in `SimpleGraph.pathGraph n` has zero entry in
`pathDiracMatrix n d`. -/
theorem pathDiracMatrix_eq_zero_of_not_adj (n : ℕ) (d : Fin (n - 1) → ℝ) {i j : Fin n}
    (hadj : ¬ (SimpleGraph.pathGraph n).Adj i j) :
    pathDiracMatrix n d i j = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact pathDiracMatrix_apply_self d i
  · exact pathDiracMatrix_compat_pathGraph n d hij hadj

/-- Any real symmetric tridiagonal `n × n` matrix with zero diagonal and superdiagonal `d`
equals `pathDiracMatrix n d`. -/
theorem eq_pathDiracMatrix_of_symm_tridiag {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hdiag : ∀ i : Fin n, D i i = 0)
    {d : Fin (n - 1) → ℝ}
    (hsup : ∀ i : Fin (n - 1), D ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = d i)
    (htri : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → D i j = 0) :
    D = pathDiracMatrix n d := by
  ext i j
  by_cases h0 : i = j
  · subst h0
    simp [hdiag]
  by_cases h1 : i.1 + 1 = j.1
  · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
    calc D i j = D ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := congrArg (D i) hj
      _ = d ⟨i.1, by omega⟩ := hsup ⟨i.1, by omega⟩
      _ = pathDiracMatrix n d ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ :=
        (pathDiracMatrix_apply_succ d ⟨i.1, by omega⟩).symm
      _ = pathDiracMatrix n d i j := congrArg (pathDiracMatrix n d i) hj.symm
  by_cases h2 : j.1 + 1 = i.1
  · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
    have hsym : D ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ =
        D ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := hSymm.apply _ _
    calc D i j = D ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ := congrArg (fun r ↦ D r j) hi
      _ = D ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := hsym
      _ = d ⟨j.1, by omega⟩ := hsup ⟨j.1, by omega⟩
      _ = pathDiracMatrix n d ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ :=
        (pathDiracMatrix_apply_pred d ⟨j.1, by omega⟩).symm
      _ = pathDiracMatrix n d i j := congrArg (fun r ↦ pathDiracMatrix n d r j) hi.symm
  exact (htri i j h0 h1 h2).trans (pathDiracMatrix_eq_zero_of_dist_gt_one d h0 h1 h2).symm

/-- Real `n × n` symmetric tridiagonal matrix `L(d, z)` with zero diagonal and off-diagonal
entries `d i * z i`. -/
def pathLMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symTridiag n 0 (fun i ↦ d i * z i)

/-- Definitional expansion of `pathLMatrix`. -/
theorem pathLMatrix_def (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    pathLMatrix n d z = Matrix.symTridiag n 0 (fun i ↦ d i * z i) := by rfl

@[simp, grind =]
theorem pathLMatrix_apply_self {n : ℕ} (d z : Fin (n - 1) → ℝ) (i : Fin n) :
    pathLMatrix n d z i i = 0 :=
  symTridiag_apply_self 0 (fun i ↦ d i * z i) i

@[simp, grind =]
theorem pathLMatrix_apply_succ {n : ℕ} (d z : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    pathLMatrix n d z ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = d i * z i :=
  symTridiag_succ 0 (fun i ↦ d i * z i) i

@[simp, grind =]
theorem pathLMatrix_apply_pred {n : ℕ} (d z : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    pathLMatrix n d z ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = d i * z i :=
  symTridiag_pred 0 (fun i ↦ d i * z i) i

/-- Entries of `pathLMatrix` outside the main diagonal and adjacent off-diagonals vanish. -/
theorem pathLMatrix_eq_zero_of_dist_gt_one {n : ℕ} (d z : Fin (n - 1) → ℝ) {i j : Fin n}
    (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    pathLMatrix n d z i j = 0 :=
  symTridiag_eq_zero_of_dist_gt_one 0 (fun i ↦ d i * z i) hij h1 h2

@[simp, grind =]
theorem pathLMatrix_transpose {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z)ᵀ = pathLMatrix n d z :=
  symTridiag_transpose 0 (fun i ↦ d i * z i)

/-- Every `pathLMatrix n d z` is symmetric. -/
theorem isSymm_pathLMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z).IsSymm :=
  isSymm_symTridiag n 0 (fun i ↦ d i * z i)

/-- Every `pathLMatrix n d z` is Hermitian over `ℝ`. -/
theorem isHermitian_pathLMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z).IsHermitian :=
  isHermitian_symTridiag n 0 (fun i ↦ d i * z i)

/-- Every `pathLMatrix n d z` is tridiagonal. -/
theorem isTridiagonal_pathLMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z).IsTridiagonal := by
  intro i j hij
  exact pathLMatrix_eq_zero_of_dist_gt_one d z
    (fun h ↦ by subst h; omega) (by omega) (by omega)

/-- Evaluating `pathLMatrix` at the all-ones vector recovers `pathDiracMatrix`. -/
@[simp]
theorem pathLMatrix_one (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathLMatrix n d 1 = pathDiracMatrix n d := by
  rw [pathLMatrix_def, pathDiracMatrix_def]
  congr 1; ext i; simp

/-- `pathLMatrix n d` is additive in `z`. -/
theorem pathLMatrix_add {n : ℕ} (d z₁ z₂ : Fin (n - 1) → ℝ) :
    pathLMatrix n d (z₁ + z₂) = pathLMatrix n d z₁ + pathLMatrix n d z₂ := by
  rw [pathLMatrix_def, pathLMatrix_def, pathLMatrix_def, symTridiag_add]
  congr 1
  · ext i; simp
  · ext i; simp [mul_add]

/-- `pathLMatrix n d` commutes with scalar multiplication in `z`. -/
theorem pathLMatrix_smul {n : ℕ} (c : ℝ) (d z : Fin (n - 1) → ℝ) :
    pathLMatrix n d (c • z) = c • pathLMatrix n d z := by
  rw [pathLMatrix_def, pathLMatrix_def, symTridiag_smul]
  congr 1
  · ext i; simp
  · ext i; simp [mul_left_comm]

/-- Evaluating `pathLMatrix` at `0` yields the zero matrix. -/
@[simp]
theorem pathLMatrix_zero (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathLMatrix n d 0 = 0 := by
  have h := pathLMatrix_smul (0 : ℝ) d 0
  simpa using h

/-! ### 2. Reduced Lower-Bidiagonal Matrix `T(d, z)` and Elementary Summands `R_j` -/

/-- Rectangular `((n + 1) / 2) × (n / 2)` reduced lower-bidiagonal matrix `T(d, z)` whose
`(r, c)` entry is `d_{2c} z_{2c}` on the main diagonal `r = c` and `d_{2c+1} z_{2c+1}` on the
subdiagonal `r = c + 1`. -/
def pathTMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    Matrix (Fin ((n + 1) / 2)) (Fin (n / 2)) ℝ :=
  Matrix.of fun r c ↦
    if h1 : r.1 = c.1 ∧ 2 * c.1 < n - 1 then
      d ⟨2 * c.1, h1.2⟩ * z ⟨2 * c.1, h1.2⟩
    else if h2 : r.1 = c.1 + 1 ∧ 2 * c.1 + 1 < n - 1 then
      d ⟨2 * c.1 + 1, h2.2⟩ * z ⟨2 * c.1 + 1, h2.2⟩
    else 0

/-- Definitional expansion of `pathTMatrix`. -/
theorem pathTMatrix_def (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    pathTMatrix n d z = Matrix.of fun r c ↦
      if h1 : r.1 = c.1 ∧ 2 * c.1 < n - 1 then
        d ⟨2 * c.1, h1.2⟩ * z ⟨2 * c.1, h1.2⟩
      else if h2 : r.1 = c.1 + 1 ∧ 2 * c.1 + 1 < n - 1 then
        d ⟨2 * c.1 + 1, h2.2⟩ * z ⟨2 * c.1 + 1, h2.2⟩
      else 0 := by rfl

private lemma pathTMatrix_apply_eq {n : ℕ} (d z : Fin (n - 1) → ℝ)
    (r : Fin ((n + 1) / 2)) (c : Fin (n / 2)) :
    pathTMatrix n d z r c =
      if h1 : r.1 = c.1 ∧ 2 * c.1 < n - 1 then
        d ⟨2 * c.1, h1.2⟩ * z ⟨2 * c.1, h1.2⟩
      else if h2 : r.1 = c.1 + 1 ∧ 2 * c.1 + 1 < n - 1 then
        d ⟨2 * c.1 + 1, h2.2⟩ * z ⟨2 * c.1 + 1, h2.2⟩
      else 0 := rfl

/-- Edge-index formula for `pathTMatrix`: for `i : Fin (n - 1)`, the weight `d i * z i` lies at
row `(i + 1) / 2` and column `i / 2`. -/
theorem pathTMatrix_apply_edge {n : ℕ} (d z : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    pathTMatrix n d z ⟨(i.1 + 1) / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ = d i * z i := by
  rw [pathTMatrix_apply_eq]
  dsimp only
  rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hi2 := i.2
    split_ifs with hc1 hc2
    · exact congrArg₂ (· * ·) (congrArg d (Fin.ext (by dsimp; omega)))
        (congrArg z (Fin.ext (by dsimp; omega)))
    · exact False.elim (hc1 ⟨by omega, by omega⟩)
    · exact False.elim (hc1 ⟨by omega, by omega⟩)
  · have hi2 := i.2
    split_ifs with hc1 hc2
    · exact False.elim (by omega)
    · exact congrArg₂ (· * ·) (congrArg d (Fin.ext (by dsimp; omega)))
        (congrArg z (Fin.ext (by dsimp; omega)))
    · exact False.elim (hc2 ⟨by omega, by omega⟩)

/-- Diagonal entry `(c, c)` of `pathTMatrix n d z`. -/
@[simp, grind =]
theorem pathTMatrix_apply_diag {n : ℕ} (d z : Fin (n - 1) → ℝ) (c : Fin (n / 2)) :
    pathTMatrix n d z ⟨c.1, by omega⟩ c = d ⟨2 * c.1, by omega⟩ * z ⟨2 * c.1, by omega⟩ := by
  have hc2 := c.2
  rw [pathTMatrix_apply_eq]
  dsimp only
  split_ifs with hc1 hc2'
  · rfl
  · exact False.elim (hc1 ⟨rfl, by omega⟩)
  · exact False.elim (hc1 ⟨rfl, by omega⟩)

/-- Subdiagonal entry `(c + 1, c)` of `pathTMatrix n d z`. -/
theorem pathTMatrix_apply_subdiag {n : ℕ} (d z : Fin (n - 1) → ℝ) (c : Fin (n / 2))
    (hc : 2 * c.1 + 1 < n - 1) :
    pathTMatrix n d z ⟨c.1 + 1, by omega⟩ c = d ⟨2 * c.1 + 1, hc⟩ * z ⟨2 * c.1 + 1, hc⟩ := by
  rw [pathTMatrix_apply_eq]
  dsimp only
  split_ifs with hc1 hc2
  · exact False.elim (by omega)
  · rfl
  · exact False.elim (hc2 ⟨rfl, hc⟩)

/-- Entries of `pathTMatrix` outside the main diagonal `r = c` and first subdiagonal `r = c + 1`
vanish. -/
theorem pathTMatrix_apply_eq_zero {n : ℕ} (d z : Fin (n - 1) → ℝ)
    {r : Fin ((n + 1) / 2)} {c : Fin (n / 2)} (h1 : r.1 ≠ c.1) (h2 : r.1 ≠ c.1 + 1) :
    pathTMatrix n d z r c = 0 := by
  rw [pathTMatrix_apply_eq]
  split_ifs with h1' h2'
  · exact False.elim (h1 h1'.1)
  · exact False.elim (h2 h2'.1)
  · rfl

/-- Evaluating `pathTMatrix` at `0` yields the zero matrix. -/
@[simp]
theorem pathTMatrix_zero (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathTMatrix n d 0 = 0 := by
  ext r c
  rw [pathTMatrix_apply_eq, Matrix.zero_apply]
  split_ifs <;> simp

/-- `pathTMatrix n d` is additive in `z`. -/
theorem pathTMatrix_add {n : ℕ} (d z₁ z₂ : Fin (n - 1) → ℝ) :
    pathTMatrix n d (z₁ + z₂) = pathTMatrix n d z₁ + pathTMatrix n d z₂ := by
  ext r c
  rw [Matrix.add_apply, pathTMatrix_apply_eq, pathTMatrix_apply_eq, pathTMatrix_apply_eq]
  split_ifs <;> simp [mul_add]

/-- `pathTMatrix n d` commutes with scalar multiplication in `z`. -/
theorem pathTMatrix_smul {n : ℕ} (c : ℝ) (d z : Fin (n - 1) → ℝ) :
    pathTMatrix n d (c • z) = c • pathTMatrix n d z := by
  ext r s
  rw [Matrix.smul_apply, smul_eq_mul, pathTMatrix_apply_eq, pathTMatrix_apply_eq]
  split_ifs <;> simp [mul_left_comm]

/-- Elementary rank-one matrix `R_j` with single entry `d j` at `((j + 1) / 2, j / 2)`, giving
`pathTMatrix n d z = ∑ j, z j • pathRMatrix n d j`. -/
def pathRMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    Matrix (Fin ((n + 1) / 2)) (Fin (n / 2)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = (j.1 + 1) / 2 ∧ c.1 = j.1 / 2 then d j else 0

/-- Definitional expansion of `pathRMatrix`. -/
theorem pathRMatrix_def (n : ℕ) (d : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    pathRMatrix n d j = Matrix.of fun r c ↦
      if r.1 = (j.1 + 1) / 2 ∧ c.1 = j.1 / 2 then d j else 0 := by rfl

@[simp, grind =]
theorem pathRMatrix_apply {n : ℕ} (d : Fin (n - 1) → ℝ) (j : Fin (n - 1))
    (r : Fin ((n + 1) / 2)) (c : Fin (n / 2)) :
    pathRMatrix n d j r c = if r.1 = (j.1 + 1) / 2 ∧ c.1 = j.1 / 2 then d j else 0 := by rfl

/-- Evaluating `pathTMatrix` on a standard basis vector `Pi.single j 1` yields `pathRMatrix`. -/
theorem pathTMatrix_single {n : ℕ} (d : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    pathTMatrix n d (Pi.single j 1) = pathRMatrix n d j := by
  ext r c
  rw [pathTMatrix_apply_eq, pathRMatrix_apply]
  split_ifs with h1 h2 h3 h4 h5
  · have hjeq : (⟨2 * c.1, h1.2⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp; omega)
    rw [hjeq, Pi.single_eq_same, mul_one]
  · have hne : (⟨2 * c.1, h1.2⟩ : Fin (n - 1)) ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      exact h2 ⟨by omega, by omega⟩
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · have hjeq : (⟨2 * c.1 + 1, h3.2⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp; omega)
    rw [hjeq, Pi.single_eq_same, mul_one]
  · have hne : (⟨2 * c.1 + 1, h3.2⟩ : Fin (n - 1)) ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      exact h4 ⟨by omega, by omega⟩
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · exfalso
    have hj := j.2
    rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact h1 ⟨by omega, by omega⟩
    · exact h3 ⟨by omega, by omega⟩
  · rfl

/-- Linear decomposition `T(d, z) = ∑ j, z j • R_j`. -/
theorem pathTMatrix_eq_sum_smul_pathRMatrix {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    pathTMatrix n d z = ∑ j : Fin (n - 1), z j • pathRMatrix n d j := by
  let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] Matrix (Fin ((n + 1) / 2)) (Fin (n / 2)) ℝ :=
    { toFun := pathTMatrix n d
      map_add' := pathTMatrix_add d
      map_smul' := fun c v ↦ by simpa using pathTMatrix_smul c d v }
  have hz : z = ∑ j : Fin (n - 1), z j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc pathTMatrix n d z
      = L (∑ j : Fin (n - 1), z j • Pi.single j (1 : ℝ)) := congrArg L hz
    _ = ∑ j : Fin (n - 1), z j • L (Pi.single j (1 : ℝ)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
    _ = ∑ j : Fin (n - 1), z j • pathRMatrix n d j := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (z j • ·) (pathTMatrix_single d j)

/-- Bilinear evaluation `u ⬝ᵥ (R_j *ᵥ v) = d j * u_{(j+1)/2} * v_{j/2}`. -/
theorem dotProduct_pathRMatrix_mulVec {n : ℕ} (d : Fin (n - 1) → ℝ) (j : Fin (n - 1))
    (u : Fin ((n + 1) / 2) → ℝ) (v : Fin (n / 2) → ℝ) :
    u ⬝ᵥ (pathRMatrix n d j *ᵥ v) =
      d j * u ⟨(j.1 + 1) / 2, by omega⟩ * v ⟨j.1 / 2, by omega⟩ := by
  let r₀ : Fin ((n + 1) / 2) := ⟨(j.1 + 1) / 2, by omega⟩
  let c₀ : Fin (n / 2) := ⟨j.1 / 2, by omega⟩
  simp only [dotProduct, mulVec]
  rw [Finset.sum_eq_single r₀]
  · rw [Finset.sum_eq_single c₀]
    · simp [r₀, c₀, pathRMatrix_apply]; ring
    · intro c _ hc
      have hne : c.1 ≠ j.1 / 2 := fun h ↦ hc (Fin.ext h)
      simp [pathRMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · intro r _ hr
    have hne : r.1 ≠ (j.1 + 1) / 2 := fun h ↦ hr (Fin.ext h)
    have hzero : ∑ c : Fin (n / 2), pathRMatrix n d j r c * v c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [pathRMatrix_apply, hne]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- Every entry `|d i * z i|` is bounded above by the Euclidean operator norm
`‖pathTMatrix n d z‖`. -/
theorem abs_mul_le_l2_opNorm_pathTMatrix {n : ℕ} (d z : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    |d i * z i| ≤ ‖pathTMatrix n d z‖ := by
  let r₀ : Fin ((n + 1) / 2) := ⟨(i.1 + 1) / 2, by omega⟩
  let c₀ : Fin (n / 2) := ⟨i.1 / 2, by omega⟩
  let ec : EuclideanSpace ℝ (Fin (n / 2)) := WithLp.toLp 2 (Pi.single c₀ (1 : ℝ))
  have hec_norm : ‖ec‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    rw [Finset.sum_eq_single c₀]
    · simp [ec]
    · intro c _ hc; simp [ec, Pi.single_eq_of_ne hc]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  have hcol : ((pathTMatrix n d z).toEuclideanLin ec) r₀ = d i * z i := by
    change (pathTMatrix n d z *ᵥ Pi.single c₀ (1 : ℝ)) r₀ = d i * z i
    simp only [mulVec_single, op_smul_eq_smul, one_smul, col_apply]
    exact pathTMatrix_apply_edge d z i
  calc |d i * z i|
      = ‖((pathTMatrix n d z).toEuclideanLin ec) r₀‖ := by rw [hcol, Real.norm_eq_abs]
    _ ≤ ‖(pathTMatrix n d z).toEuclideanLin ec‖ := PiLp.norm_apply_le _ r₀
    _ ≤ ‖pathTMatrix n d z‖ * ‖ec‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (LinearMap.toContinuousLinearMap (pathTMatrix n d z).toEuclideanLin).le_opNorm ec
    _ = ‖pathTMatrix n d z‖ := by rw [hec_norm, mul_one]

/-- Continuity of `z ↦ pathTMatrix n d z` under the Euclidean operator norm. -/
theorem continuous_pathTMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) :
    Continuous (fun z : Fin (n - 1) → ℝ ↦ pathTMatrix n d z) := by
  let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] Matrix (Fin ((n + 1) / 2)) (Fin (n / 2)) ℝ :=
    { toFun := pathTMatrix n d
      map_add' := pathTMatrix_add d
      map_smul' := fun c z ↦ by simpa using pathTMatrix_smul c d z }
  exact L.continuous_of_finiteDimensional

/-! ### 3. Parity Shuffle, Block Similarity, and Spectral Radius Equality -/

/-- The parity-shuffle equivalence `Fin n ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2)` sending even indices
`2 * k` to `Sum.inl k` and odd indices `2 * k + 1` to `Sum.inr k`. -/
def parityShuffleEquiv (n : ℕ) : Fin n ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2) where
  toFun r :=
    if h : r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩
    else Sum.inr ⟨r.1 / 2, by omega⟩
  invFun c := match c with
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  left_inv r := by
    by_cases h : r.1 % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> exact Fin.ext (by dsimp; omega)
  right_inv c := by
    rcases c with k | k
    · simp only [show (2 * k.1) % 2 = 0 by omega, ↓reduceDIte, Sum.inl.injEq]
      exact Fin.ext (by dsimp; omega)
    · simp only [show (2 * k.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp; omega)

/-- Definitional formula for `parityShuffleEquiv`. -/
theorem parityShuffleEquiv_def (n : ℕ) (r : Fin n) :
    parityShuffleEquiv n r =
      if h : r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩
      else Sum.inr ⟨r.1 / 2, by omega⟩ := by rfl

@[simp]
theorem parityShuffleEquiv_symm_inl {n : ℕ} (k : Fin ((n + 1) / 2)) :
    (parityShuffleEquiv n).symm (Sum.inl k) = ⟨2 * k.1, by omega⟩ := by rfl

@[simp]
theorem parityShuffleEquiv_symm_inr {n : ℕ} (k : Fin (n / 2)) :
    (parityShuffleEquiv n).symm (Sum.inr k) = ⟨2 * k.1 + 1, by omega⟩ := by rfl

@[simp]
theorem parityShuffleEquiv_even {n : ℕ} (k : Fin ((n + 1) / 2)) :
    parityShuffleEquiv n ⟨2 * k.1, by omega⟩ = Sum.inl k :=
  (parityShuffleEquiv n).apply_symm_apply (Sum.inl k)

@[simp]
theorem parityShuffleEquiv_odd {n : ℕ} (k : Fin (n / 2)) :
    parityShuffleEquiv n ⟨2 * k.1 + 1, by omega⟩ = Sum.inr k :=
  (parityShuffleEquiv n).apply_symm_apply (Sum.inr k)

/-- Parity-shuffle block decomposition of `pathLMatrix n d z`: reindexing by `parityShuffleEquiv n`
yields `fromBlocks 0 (pathTMatrix n d z) (pathTMatrix n d z)ᵀ 0`. -/
theorem pathLMatrix_reindex_parityShuffleEquiv {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    Matrix.reindex (parityShuffleEquiv n) (parityShuffleEquiv n) (pathLMatrix n d z) =
      fromBlocks 0 (pathTMatrix n d z) (pathTMatrix n d z)ᵀ 0 := by
  have hinl_inr : ∀ (r : Fin ((n + 1) / 2)) (c : Fin (n / 2)),
      pathLMatrix n d z ⟨2 * r.1, by omega⟩ ⟨2 * c.1 + 1, by omega⟩ =
        pathTMatrix n d z r c := by
    intro r c
    by_cases h1 : r.1 = c.1
    · have hlt : 2 * c.1 < n - 1 := by have := c.2; omega
      have hl : pathLMatrix n d z ⟨2 * r.1, by omega⟩ ⟨2 * c.1 + 1, by omega⟩ =
          pathLMatrix n d z ⟨2 * c.1, by omega⟩ ⟨2 * c.1 + 1, by omega⟩ :=
        congrArg (fun x ↦ pathLMatrix n d z x ⟨2 * c.1 + 1, by omega⟩)
          (Fin.ext (by dsimp; omega))
      have hr : pathTMatrix n d z r c = pathTMatrix n d z ⟨c.1, by omega⟩ c :=
        congrArg (fun x ↦ pathTMatrix n d z x c) (Fin.ext h1)
      rw [hl, hr, pathLMatrix_apply_succ d z ⟨2 * c.1, hlt⟩, pathTMatrix_apply_diag]
    · by_cases h2 : r.1 = c.1 + 1
      · have hlt : 2 * c.1 + 1 < n - 1 := by have := r.2; omega
        have hl : pathLMatrix n d z ⟨2 * r.1, by omega⟩ ⟨2 * c.1 + 1, by omega⟩ =
            pathLMatrix n d z ⟨2 * c.1 + 1 + 1, by omega⟩ ⟨2 * c.1 + 1, by omega⟩ :=
          congrArg (fun x ↦ pathLMatrix n d z x ⟨2 * c.1 + 1, by omega⟩)
            (Fin.ext (by dsimp; omega))
        have hr : pathTMatrix n d z r c = pathTMatrix n d z ⟨c.1 + 1, by omega⟩ c :=
          congrArg (fun x ↦ pathTMatrix n d z x c) (Fin.ext h2)
        rw [hl, hr, pathLMatrix_apply_pred d z ⟨2 * c.1 + 1, hlt⟩,
          pathTMatrix_apply_subdiag d z c hlt]
      · rw [pathLMatrix_eq_zero_of_dist_gt_one d z
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (by dsimp; omega) (by dsimp; omega),
          pathTMatrix_apply_eq_zero d z h1 h2]
  ext a b
  rw [Matrix.reindex_apply, submatrix_apply]
  rcases a with r | r <;> rcases b with c | c
  · simp only [parityShuffleEquiv_symm_inl, fromBlocks_apply₁₁, Matrix.zero_apply]
    rcases eq_or_ne r c with rfl | hne
    · exact pathLMatrix_apply_self d z _
    · exact pathLMatrix_eq_zero_of_dist_gt_one d z
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        (by dsimp; omega) (by dsimp; omega)
  · simp only [parityShuffleEquiv_symm_inl, parityShuffleEquiv_symm_inr, fromBlocks_apply₁₂]
    exact hinl_inr r c
  · simp only [parityShuffleEquiv_symm_inr, parityShuffleEquiv_symm_inl, fromBlocks_apply₂₁,
      transpose_apply]
    rw [(isSymm_pathLMatrix n d z).apply ⟨2 * c.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩]
    exact hinl_inr c r
  · simp only [parityShuffleEquiv_symm_inr, fromBlocks_apply₂₂, Matrix.zero_apply]
    rcases eq_or_ne r c with rfl | hne
    · exact pathLMatrix_apply_self d z _
    · exact pathLMatrix_eq_zero_of_dist_gt_one d z
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        (by dsimp; omega) (by dsimp; omega)

private lemma l2_opNorm_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℝ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  have hmul : ∀ (M : Matrix α α ℝ) (x : EuclideanSpace ℝ α),
      (Matrix.reindex e e M).toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ e.symm)) =
        WithLp.toLp 2 ((M.toEuclideanLin x).ofLp ∘ e.symm) := by
    intro M x
    apply WithLp.ofLp_injective 2
    ext b
    change ((Matrix.reindex e e M) *ᵥ (x.ofLp ∘ e.symm)) b = (M *ᵥ x.ofLp) (e.symm b)
    simp only [mulVec, dotProduct, Matrix.reindex_apply, submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun a ↦ M (e.symm b) a * x.ofLp a)
  have hnorm : ∀ (x : EuclideanSpace ℝ α),
      ‖(WithLp.toLp 2 (x.ofLp ∘ e.symm) : EuclideanSpace ℝ β)‖ = ‖x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun a ↦ (x a) ^ 2)
  have hnorm' : ∀ (y : EuclideanSpace ℝ β),
      ‖(WithLp.toLp 2 (y.ofLp ∘ e) : EuclideanSpace ℝ α)‖ = ‖y‖ := by
    intro y
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Function.comp_apply]
    exact Equiv.sum_comp e (fun b ↦ (y b) ^ 2)
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
    let x : EuclideanSpace ℝ α := WithLp.toLp 2 (y.ofLp ∘ e)
    have hy : y = WithLp.toLp 2 (x.ofLp ∘ e.symm) := by
      apply WithLp.ofLp_injective 2; ext b; simp [x]
    have hx_norm : ‖x‖ = ‖y‖ := hnorm' y
    calc ‖(Matrix.reindex e e A).toEuclideanLin y‖
        = ‖WithLp.toLp 2 ((A.toEuclideanLin x).ofLp ∘ e.symm)‖ := by
          rw [hy, hmul A x]
      _ = ‖A.toEuclideanLin x‖ := hnorm (A.toEuclideanLin x)
      _ ≤ ‖A‖ * ‖x‖ := by
          rw [Matrix.l2_opNorm_def]
          exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm x
      _ = ‖A‖ * ‖y‖ := by rw [hx_norm]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Matrix.reindex e e A)) fun x ↦ ?_
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (x.ofLp ∘ e.symm)
    calc ‖A.toEuclideanLin x‖
        = ‖WithLp.toLp 2 ((A.toEuclideanLin x).ofLp ∘ e.symm)‖ := (hnorm _).symm
      _ = ‖(Matrix.reindex e e A).toEuclideanLin y‖ := by rw [hmul A x]
      _ ≤ ‖Matrix.reindex e e A‖ * ‖y‖ := by
          rw [Matrix.l2_opNorm_def]
          exact (LinearMap.toContinuousLinearMap
            (Matrix.reindex e e A).toEuclideanLin).le_opNorm y
      _ = ‖Matrix.reindex e e A‖ * ‖x‖ := by rw [hnorm x]

private lemma l2_opNorm_fromBlocks_offDiag {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (B : Matrix X Y ℝ) :
    ‖fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)‖ = ‖B‖ := by
  let M : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := fromBlocks 0 B Bᵀ 0
  have hBt : ‖Bᵀ‖ = ‖B‖ := by
    have hconj : Bᴴ = Bᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    simpa [hconj] using Matrix.l2_opNorm_conjTranspose B
  have hsplit : ∀ w : EuclideanSpace ℝ (X ⊕ Y),
      let u : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x ↦ w (Sum.inl x))
      let v : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun y ↦ w (Sum.inr y))
      ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧
        ‖M.toEuclideanLin w‖ ^ 2 = ‖B.toEuclideanLin v‖ ^ 2 + ‖Bᵀ.toEuclideanLin u‖ ^ 2 := by
    intro w
    dsimp only
    constructor
    · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ 2) ?_
        change (M *ᵥ w.ofLp) (Sum.inl x) = (B *ᵥ (fun y ↦ w (Sum.inr y))) x
        simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
      · refine Finset.sum_congr rfl fun y _ ↦ congrArg (· ^ 2) ?_
        change (M *ᵥ w.ofLp) (Sum.inr y) = (Bᵀ *ᵥ (fun x ↦ w (Sum.inl x))) y
        simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w ↦ ?_
    obtain ⟨hw_sq, hMw_sq⟩ := hsplit w
    let u : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x ↦ w (Sum.inl x))
    let v : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun y ↦ w (Sum.inr y))
    have hBv : ‖B.toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact (LinearMap.toContinuousLinearMap B.toEuclideanLin).le_opNorm v
    have hBtu : ‖Bᵀ.toEuclideanLin u‖ ≤ ‖B‖ * ‖u‖ := by
      rw [← hBt, Matrix.l2_opNorm_def]
      exact (LinearMap.toContinuousLinearMap Bᵀ.toEuclideanLin).le_opNorm u
    have hsq : ‖M.toEuclideanLin w‖ ^ 2 ≤ (‖B‖ * ‖w‖) ^ 2 := by
      rw [hMw_sq, mul_pow, hw_sq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hBv 2,
        pow_le_pow_left₀ (norm_nonneg _) hBtu 2]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
    let w : EuclideanSpace ℝ (X ⊕ Y) := WithLp.toLp 2 (Sum.elim (0 : X → ℝ) v.ofLp)
    obtain ⟨hw_sq, hMw_sq⟩ := hsplit w
    have hu0 : (WithLp.toLp 2 (fun x ↦ w (Sum.inl x)) : EuclideanSpace ℝ X) = 0 := by
      apply WithLp.ofLp_injective 2; ext x; simp [w]
    have hv_eq : (WithLp.toLp 2 (fun y ↦ w (Sum.inr y)) : EuclideanSpace ℝ Y) = v := by
      apply WithLp.ofLp_injective 2; ext y; simp [w]
    have hwn : ‖w‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hw_sq, hu0, hv_eq, norm_zero, zero_pow two_ne_zero, zero_add]
    have hMw_le : ‖M.toEuclideanLin w‖ ≤ ‖M‖ * ‖w‖ := by
      rw [Matrix.l2_opNorm_def]
      exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm w
    have hsq : ‖B.toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
      have hMw2 := pow_le_pow_left₀ (norm_nonneg _) hMw_le 2
      rw [hMw_sq, hv_eq, hwn] at hMw2
      nlinarith [sq_nonneg ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 fun x ↦ w (Sum.inl x))‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- The Euclidean operator norm of `pathLMatrix n d z` equals that of `pathTMatrix n d z`. -/
theorem l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    ‖pathLMatrix n d z‖ = ‖pathTMatrix n d z‖ := by
  rw [← l2_opNorm_reindex (parityShuffleEquiv n) (pathLMatrix n d z),
    pathLMatrix_reindex_parityShuffleEquiv, l2_opNorm_fromBlocks_offDiag]

/-- For any real symmetric matrix `A`, its real spectral radius equals its Euclidean operator
norm. -/
theorem realSpectralRadius_eq_l2_opNorm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.realSpectralRadius = ‖A‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hA0 : A = 0 := by ext i; exact isEmptyElim i
    subst hA0
    rw [realSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero,
      norm_zero]
  · let hH := isHermitian_iff_isSymm.mpr hA
    refine le_antisymm ?_ ?_
    · refine (ENNReal.ofReal_le_ofReal_iff (norm_nonneg A)).mp ?_
      rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      have hroot : Polynomial.IsRoot ((A.map Complex.ofRealHom : Matrix ι ι ℂ).charpoly) μ :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
      rw [Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod] at hroot
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hroot
      obtain ⟨i, hi⟩ := hroot
      have hμ_eq : μ = (hH.eigenvalues i : ℂ) := sub_eq_zero.mp hi
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm, hμ_eq, Complex.norm_real, Real.norm_eq_abs,
        hH.l2_opNorm_eq_norm_eigenvalues]
      exact ENNReal.ofReal_le_ofReal
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i)
    · rw [hH.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg A.realSpectralRadius_nonneg).mpr fun i ↦ ?_
      have hmem : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix ι ι ℂ) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hH.charpoly_eq,
          Polynomial.map_prod]
        simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
        exact ⟨i, sub_self _⟩
      have hle : (‖(hH.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal A.realSpectralRadius := by
        rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le _ hmem le_rfl
      rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs] at hle
      simpa only [Real.norm_eq_abs] using
        (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hle

/-- The real spectral radius of `pathLMatrix n d z` equals the Euclidean operator norm
`‖pathTMatrix n d z‖`. -/
theorem realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z).realSpectralRadius = ‖pathTMatrix n d z‖ := by
  rw [realSpectralRadius_eq_l2_opNorm_of_isSymm (isSymm_pathLMatrix n d z),
    l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]

/-- Conjugating `pathLMatrix n d z` by the alternating-sign diagonal matrix
`Matrix.gkSignMatrix n ℝ` negates `pathLMatrix n d z`. -/
theorem gkSignMatrix_mul_pathLMatrix_mul (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    gkSignMatrix n ℝ * pathLMatrix n d z * gkSignMatrix n ℝ = -pathLMatrix n d z :=
  gkSignMatrix_mul_isTridiagonal_mul (isTridiagonal_pathLMatrix n d z)
    (pathLMatrix_apply_self d z)

/-- Eigenvalue sign-pairing for `pathLMatrix n d z`: if `v` is an eigenvector with eigenvalue `μ`,
then `gkSignMatrix n ℝ *ᵥ v` is an eigenvector with eigenvalue `-μ`. -/
theorem pathLMatrix_mulVec_gkSignMatrix_mulVec {n : ℕ} (d z : Fin (n - 1) → ℝ) {μ : ℝ}
    {v : Fin n → ℝ} (hv : pathLMatrix n d z *ᵥ v = μ • v) :
    pathLMatrix n d z *ᵥ (gkSignMatrix n ℝ *ᵥ v) = (-μ) • (gkSignMatrix n ℝ *ᵥ v) := by
  calc pathLMatrix n d z *ᵥ (gkSignMatrix n ℝ *ᵥ v)
      = (1 * pathLMatrix n d z) *ᵥ (gkSignMatrix n ℝ *ᵥ v) := by rw [Matrix.one_mul]
    _ = ((gkSignMatrix n ℝ * gkSignMatrix n ℝ) * pathLMatrix n d z) *ᵥ (gkSignMatrix n ℝ *ᵥ v) := by
        rw [gkSignMatrix_mul_self]
    _ = gkSignMatrix n ℝ *ᵥ
          ((gkSignMatrix n ℝ * pathLMatrix n d z * gkSignMatrix n ℝ) *ᵥ v) := by
        simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = gkSignMatrix n ℝ *ᵥ ((-pathLMatrix n d z) *ᵥ v) := by
        rw [gkSignMatrix_mul_pathLMatrix_mul]
    _ = -(gkSignMatrix n ℝ *ᵥ (pathLMatrix n d z *ᵥ v)) := by
        rw [neg_mulVec, mulVec_neg]
    _ = (-μ) • (gkSignMatrix n ℝ *ᵥ v) := by
        rw [hv, mulVec_smul, neg_smul]

end PathMatrices

end Papers.arxiv_2409_04146
