module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2406_05512.Defs
public import Papers.arxiv_2406_05512.PathSpectrum

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2406_05512.TridiagonalCharpoly

/-!
# Reflection Block-Diagonalization, Spectral Interlacing, and Bridged Disjoint Unions

This module establishes the reflection block-diagonalization and exact `λ_min` equality between
the optimally `1`-port perturbed path graph `P_n` and `2`-port perturbed path graph `P_{2n}` for
odd `n` and arbitrary `ε : ℝ`, proves full strict eigenvalue interlacing across all `n` and `2n`
eigenvalues via the rank-one secular equation, and gives an unconditional proof on general graphs
and path graphs that duplicating a perturbed graph (`G ⊕g G`) or joining two copies by any single
bridge edge (`(G ⊕g G) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)`) preserves `λ_min`, all
under standard Lean axioms.

## Main declarations

- **Reflection folding, block-diagonalization, and equality of `λ_min`**:
  `pathOptimalCenters_two_mul_odd`, `pathFoldEquiv`, `pathFoldEquiv_inl`, `pathFoldEquiv_inr`,
  `pathReflectionMatrix`, `pathReflectionMatrix_def`, `transpose_pathReflectionMatrix`,
  `pathReflectionMatrix_mul_self`, `perturbedLaplacian_pathGraph_two_mul_blockDiag`,
  `minEigenvalue_perturbedLaplacian_pathGraph_two_mul_eq`, `odd_not_exists_quarter_port`,
  `not_minEigenvalue_eq_floor_ports_pathGraph_six`.
- **Simple spectrum and full strict eigenvalue interlacing**:
  `strictMono_eigenvaluesInc_perturbedLaplacian_pathGraph`,
  `eigenvaluesInc_perturbedLaplacian_pathGraph_interlace`.
- **Bridged disjoint-union insensitivity of `λ_min`**:
  `minEigenvalue_sum_sup_edge`, `minEigenvalue_pathGraph_sum_sup_edge`,
  `minEigenvalue_sum_sup_edge_of_connected`, `minEigenvalue_pathGraph_sum_sup_edge_of_connected`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2406.05512v1`):
- Theorem 3.8 (`\label{thm:LnL2nfirstEigenvalue}`, `main.tex`, lines 282--289; `appendix.tex`,
  lines 273--288) -> `perturbedLaplacian_pathGraph_two_mul_blockDiag`,
  `minEigenvalue_perturbedLaplacian_pathGraph_two_mul_eq`.
- Observation 3.9 (`main.tex`, lines 291--300) ->
  `strictMono_eigenvaluesInc_perturbedLaplacian_pathGraph`,
  `eigenvaluesInc_perturbedLaplacian_pathGraph_interlace`.
- Conjecture 3.10 (`\label{conj:PnvsP2n}`, `main.tex`, lines 305--308) ->
  `minEigenvalue_sum_sup_edge`, `minEigenvalue_pathGraph_sum_sup_edge`,
  `minEigenvalue_sum_sup_edge_of_connected`, `minEigenvalue_pathGraph_sum_sup_edge_of_connected`.

## Formalization notes

- In Theorem 3.8 (`\label{thm:LnL2nfirstEigenvalue}`, `main.tex`, line 286; `appendix.tex`,
  line 276) and Observation 3.9 (`main.tex`, line 296) of `arXiv:2406.05512v1`, the `2`-port
  indices for `P_{2n}` (`n` odd) are written as `p_1^* = (n + 2) / 4` and
  `p_2^* = (3n + 2) / 4` by copying the `N`-node formula `(N + 2) / 4, (3N + 2) / 4` without
  substituting `N = 2n`. For odd `n`, neither `(n + 2) / 4` nor `(3n + 2) / 4` is an integer
  (`odd_not_exists_quarter_port`), and rounding them down to `{1, 2}` (`0`-indexed `{0, 1}` on
  `P_6` for `n = 3`, `ε = 1`) refutes `λ_min` equality
  (`not_minEigenvalue_eq_floor_ports_pathGraph_six`). Substituting `N = 2n` gives the exact
  `1`-indexed centers `(n + 1) / 2` and `(3n + 1) / 2` (`pathOptimalCenters (2 * n) 2`), for
  which both theorems hold unconditionally for all `ε : ℝ`.
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2406_05512

open Matrix SimpleGraph

private lemma elim_dotProduct_elim {α : Type*} [Fintype α] (u₁ u₂ w₁ w₂ : α → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim w₁ w₂ = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### 1. Reflection Block-Diagonalization of `P_{2n}` and Equality of `λ_min` -/

section ReflectionBlockDiag

/-- For odd `n`, the two-center set `pathOptimalCenters (2 * n) 2` of `pathGraph (2 * n)` consists
of `⟨(n - 1) / 2, _⟩` and its reversal mirror `⟨n + (n - 1) / 2, _⟩`. -/
theorem pathOptimalCenters_two_mul_odd {n : ℕ} (hodd : Odd n) :
    pathOptimalCenters (2 * n) 2 =
      {⟨(n - 1) / 2, by have := hodd.pos; omega⟩,
       ⟨n + (n - 1) / 2, by have := hodd.pos; omega⟩} := by
  rw [pathOptimalCenters_two (by have := hodd.pos; omega) (even_two_mul n) (by simpa using hodd)]
  obtain ⟨m, rfl⟩ := hodd
  congr 1; · (ext; dsimp; omega)
  · congr 1; ext; dsimp; omega

/-- Folding equivalence identifying `Fin n ⊕ Fin n` with `Fin (2 * n)` via left half `i ↦ i` and
reversed right half `i ↦ 2 * n - 1 - i`. -/
def pathFoldEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨2 * n - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨2 * n - 1 - k.1, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr i => by
        have hlt : ¬ (2 * n - 1 - i.1 < n) := by omega
        simp only [hlt, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv k := by
    by_cases hk : k.1 < n
    · simp [hk]
    · simp [hk, Fin.ext_iff]; omega

/-- Left-half action of `pathFoldEquiv`. -/
@[simp, grind =]
theorem pathFoldEquiv_inl {n : ℕ} (i : Fin n) :
    pathFoldEquiv n (Sum.inl i) = ⟨i.1, by omega⟩ := by rfl

/-- Reversed right-half action of `pathFoldEquiv`. -/
@[simp, grind =]
theorem pathFoldEquiv_inr {n : ℕ} (i : Fin n) :
    pathFoldEquiv n (Sum.inr i) = ⟨2 * n - 1 - i.1, by omega⟩ := by rfl

/-- Orthogonal `(2 × 2)`-block Hadamard reflection matrix `(1 / √2) [I, I; I, -I]` on
`Fin n ⊕ Fin n`. -/
noncomputable def pathReflectionMatrix (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 / Real.sqrt 2) • Matrix.fromBlocks 1 1 1 (-1)

/-- Definitional unfolding of `pathReflectionMatrix`. -/
theorem pathReflectionMatrix_def (n : ℕ) :
    pathReflectionMatrix n = (1 / Real.sqrt 2) • Matrix.fromBlocks 1 1 1 (-1) := by rfl

/-- `pathReflectionMatrix n` is symmetric. -/
theorem transpose_pathReflectionMatrix (n : ℕ) :
    (pathReflectionMatrix n)ᵀ = pathReflectionMatrix n := by
  rw [pathReflectionMatrix_def, Matrix.transpose_smul, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_one]

/-- `pathReflectionMatrix n` is involutive (`H * H = 1`), hence orthogonal. -/
theorem pathReflectionMatrix_mul_self (n : ℕ) :
    pathReflectionMatrix n * pathReflectionMatrix n = 1 := by
  rw [pathReflectionMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.fromBlocks_multiply]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num

private lemma mem_pathOptimalCenters_fold_iff {n : ℕ} (hodd : Odd n) (x : Fin n ⊕ Fin n) :
    pathFoldEquiv n x ∈ pathOptimalCenters (2 * n) 2 ↔
      Sum.elim id id x ∈ pathOptimalCenters n 1 := by
  rw [pathOptimalCenters_two_mul_odd hodd, pathOptimalCenters_one hodd.pos]
  obtain ⟨m, rfl⟩ := hodd
  cases x <;> simp only [pathFoldEquiv_inl, pathFoldEquiv_inr, Sum.elim_inl, Sum.elim_inr,
    id_eq, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega

private lemma degree_pathGraph_fold_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (((pathGraph (2 * n)).degree (pathFoldEquiv n (Sum.inl i)) : ℝ) =
        ((pathGraph n).degree i : ℝ) + if i.1 = n - 1 then 1 else 0) ∧
      (((pathGraph (2 * n)).degree (pathFoldEquiv n (Sum.inr i)) : ℝ) =
        ((pathGraph n).degree i : ℝ) + if i.1 = n - 1 then 1 else 0) := by
  have h2n : 2 ≤ 2 * n := by omega
  rcases eq_or_lt_of_le hn with rfl | hn2
  · fin_cases i
    have hdeg1 : (pathGraph 1).degree ⟨0, zero_lt_one⟩ = 0 := by
      rw [SimpleGraph.degree]
      have : (pathGraph 1).neighborFinset ⟨0, zero_lt_one⟩ = ∅ := by ext q; fin_cases q; simp
      rw [this, Finset.card_empty]
    constructor <;>
      · rw [pathGraph_degree_eq h2n, hdeg1]; dsimp [pathFoldEquiv]; norm_num
  · constructor
    · rw [pathGraph_degree_eq h2n, pathGraph_degree_eq hn2]
      simp only [pathFoldEquiv_inl]
      by_cases h0 : i.1 = 0
      · rw [ite_eq_left (Or.inl h0), ite_eq_left (Or.inl h0), ite_eq_right (by omega)]; norm_num
      · by_cases hlast : i.1 = n - 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hlast]; norm_num
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hlast]; norm_num
    · rw [pathGraph_degree_eq h2n, pathGraph_degree_eq hn2]
      simp only [pathFoldEquiv_inr]
      by_cases h0 : i.1 = 0
      · rw [ite_eq_left (by omega), ite_eq_left (Or.inl h0), ite_eq_right (by omega)]; norm_num
      · by_cases hlast : i.1 = n - 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hlast]; norm_num
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hlast]; norm_num

private lemma perturbedLaplacian_pathGraph_two_mul_submatrix_fold {n : ℕ} (hodd : Odd n)
    (ε : ℝ) :
    let A := perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)
    let E : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.single ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩
        ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ 1
    (perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)).submatrix
        (pathFoldEquiv n) (pathFoldEquiv n) =
      Matrix.fromBlocks (A + E) (-E) (-E) (A + E) := by
  intro A E
  have hn : 1 ≤ n := hodd.pos
  ext (i | i) (j | j)
  · have hdeg := (degree_pathGraph_fold_eq hn i).1
    have hmem := mem_pathOptimalCenters_fold_iff hodd (Sum.inl i)
    simp only [Sum.elim_inl, id_eq] at hmem
    by_cases hij : i = j
    · subst hij
      have hP : (if pathFoldEquiv n (Sum.inl i) ∈ pathOptimalCenters (2 * n) 2 then (1 : ℝ)
          else 0) = if i ∈ pathOptimalCenters n 1 then 1 else 0 := by
        by_cases hm : i ∈ pathOptimalCenters n 1 <;> simp only [hmem, hm, ↓reduceIte]
      have hE : E i i = if i.1 = n - 1 then 1 else 0 := by
        by_cases hi : i.1 = n - 1 <;> simp [E, Matrix.single_apply, Fin.ext_iff, hi, eq_comm]
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, A, hE,
        perturbedLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply,
        smul_eq_mul, ↓reduceIte, SimpleGraph.irrefl, hdeg, hP]
      ring
    · have hE : E i j = 0 := by
        simp only [E, Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro h1 h2; exact hij (h1.symm.trans h2)
      have hfij : pathFoldEquiv n (Sum.inl i) ≠ pathFoldEquiv n (Sum.inl j) :=
        fun h ↦ hij (Sum.inl.inj ((pathFoldEquiv n).injective h))
      have hadj : (pathGraph (2 * n)).Adj (pathFoldEquiv n (Sum.inl i))
          (pathFoldEquiv n (Sum.inl j)) ↔ (pathGraph n).Adj i j := by
        simp only [pathFoldEquiv_inl, pathGraph_adj]
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, A, hE,
        add_zero, perturbedLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
        Matrix.smul_apply, portProj_apply, smul_eq_mul, hadj, hij, hfij, ↓reduceIte]
  · have hne : (pathFoldEquiv n (Sum.inl i)).1 ≠ (pathFoldEquiv n (Sum.inr j)).1 := by
      simp only [pathFoldEquiv_inl, pathFoldEquiv_inr]; omega
    have hadj : (pathGraph (2 * n)).Adj (pathFoldEquiv n (Sum.inl i))
        (pathFoldEquiv n (Sum.inr j)) ↔ (n - 1 = i.1 ∧ n - 1 = j.1) := by
      simp only [pathFoldEquiv_inl, pathFoldEquiv_inr, pathGraph_adj]; omega
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, E,
      perturbedLaplacian_def, Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, portProj_apply, smul_eq_mul, Matrix.single_apply, hadj, Fin.ext_iff,
      hne, ↓reduceIte]
    split_ifs <;> ring
  · have hne : (pathFoldEquiv n (Sum.inr i)).1 ≠ (pathFoldEquiv n (Sum.inl j)).1 := by
      simp only [pathFoldEquiv_inr, pathFoldEquiv_inl]; omega
    have hadj : (pathGraph (2 * n)).Adj (pathFoldEquiv n (Sum.inr i))
        (pathFoldEquiv n (Sum.inl j)) ↔ (n - 1 = i.1 ∧ n - 1 = j.1) := by
      simp only [pathFoldEquiv_inr, pathFoldEquiv_inl, pathGraph_adj]; omega
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, E,
      perturbedLaplacian_def, Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, portProj_apply, smul_eq_mul, Matrix.single_apply, hadj, Fin.ext_iff,
      hne, ↓reduceIte]
    split_ifs <;> ring
  · have hdeg := (degree_pathGraph_fold_eq hn i).2
    have hmem := mem_pathOptimalCenters_fold_iff hodd (Sum.inr i)
    simp only [Sum.elim_inr, id_eq] at hmem
    by_cases hij : i = j
    · subst hij
      have hP : (if pathFoldEquiv n (Sum.inr i) ∈ pathOptimalCenters (2 * n) 2 then (1 : ℝ)
          else 0) = if i ∈ pathOptimalCenters n 1 then 1 else 0 := by
        by_cases hm : i ∈ pathOptimalCenters n 1 <;> simp only [hmem, hm, ↓reduceIte]
      have hE : E i i = if i.1 = n - 1 then 1 else 0 := by
        by_cases hi : i.1 = n - 1 <;> simp [E, Matrix.single_apply, Fin.ext_iff, hi, eq_comm]
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, A, hE,
        perturbedLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply,
        smul_eq_mul, ↓reduceIte, SimpleGraph.irrefl, hdeg, hP]
      ring
    · have hE : E i j = 0 := by
        simp only [E, Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro h1 h2; exact hij (h1.symm.trans h2)
      have hfij : pathFoldEquiv n (Sum.inr i) ≠ pathFoldEquiv n (Sum.inr j) :=
        fun h ↦ hij (Sum.inr.inj ((pathFoldEquiv n).injective h))
      have hadj : (pathGraph (2 * n)).Adj (pathFoldEquiv n (Sum.inr i))
          (pathFoldEquiv n (Sum.inr j)) ↔ (pathGraph n).Adj i j := by
        simp only [pathFoldEquiv_inr, pathGraph_adj]; omega
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, A, hE,
        add_zero, perturbedLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
        Matrix.smul_apply, portProj_apply, smul_eq_mul, hadj, hij, hfij, ↓reduceIte]

/-- Orthogonal reflection block-diagonalization of the optimally two-port perturbed Laplacian on
`pathGraph (2 * n)` for odd `n` into the symmetric block `perturbedLaplacian (pathGraph n) ε
(pathOptimalCenters n 1)` and the antisymmetric rank-one-shifted block adding `2` at `n - 1`. -/
theorem perturbedLaplacian_pathGraph_two_mul_blockDiag {n : ℕ} (hodd : Odd n) (ε : ℝ) :
    (pathReflectionMatrix n)ᵀ *
        ((perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)).submatrix
          (pathFoldEquiv n) (pathFoldEquiv n)) *
        pathReflectionMatrix n =
      Matrix.fromBlocks (perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)) 0 0
        (perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1) +
          (2 : ℝ) • Matrix.single ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ 1) := by
  rw [transpose_pathReflectionMatrix, perturbedLaplacian_pathGraph_two_mul_submatrix_fold hodd ε,
    pathReflectionMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]
  ext (i | i) (j | j)
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring

private lemma submatrix_fold_mul_pathReflectionMatrix {n : ℕ} (hodd : Odd n) (ε : ℝ) :
    ((perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)).submatrix
        (pathFoldEquiv n) (pathFoldEquiv n)) * pathReflectionMatrix n =
      pathReflectionMatrix n *
        Matrix.fromBlocks (perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)) 0 0
          (perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1) +
            (2 : ℝ) • Matrix.single ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ 1) := by
  set Mf := (perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)).submatrix
    (pathFoldEquiv n) (pathFoldEquiv n)
  calc
    Mf * pathReflectionMatrix n
      = (pathReflectionMatrix n * pathReflectionMatrix n) * Mf * pathReflectionMatrix n := by
          rw [pathReflectionMatrix_mul_self, Matrix.one_mul]
    _ = pathReflectionMatrix n *
          ((pathReflectionMatrix n)ᵀ * Mf * pathReflectionMatrix n) := by
          rw [transpose_pathReflectionMatrix]; simp [Matrix.mul_assoc]
    _ = _ := by rw [perturbedLaplacian_pathGraph_two_mul_blockDiag hodd ε]

private lemma dotProduct_pathReflectionMatrix_mulVec {n : ℕ} (x y : Fin n ⊕ Fin n → ℝ) :
    (pathReflectionMatrix n *ᵥ x) ⬝ᵥ (pathReflectionMatrix n *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_pathReflectionMatrix,
    Matrix.mulVec_mulVec, pathReflectionMatrix_mul_self, Matrix.one_mulVec]

/-- For odd `n` and arbitrary real perturbation weight `ε`, the smallest eigenvalue of the
one-center perturbed Laplacian on `pathGraph n` equals the smallest eigenvalue of the two-center
perturbed Laplacian on `pathGraph (2 * n)`. -/
theorem minEigenvalue_perturbedLaplacian_pathGraph_two_mul_eq {n : ℕ} (hodd : Odd n) (ε : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hodd.pos⟩⟩
    let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by have := hodd.pos; omega⟩⟩
    (isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)).minEigenvalue =
      (isHermitian_perturbedLaplacian (pathGraph (2 * n)) ε
        (pathOptimalCenters (2 * n) 2)).minEigenvalue := by
  intro _ _
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hodd.pos⟩⟩
  set A := perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)
  set pLast : Fin n := ⟨n - 1, Nat.sub_lt hodd.pos zero_lt_one⟩
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.single pLast pLast 1
  set M := perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)
  set Mf := M.submatrix (pathFoldEquiv n) (pathFoldEquiv n)
  have hA : A.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hM : M.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hMf : Mf.IsHermitian := hM.submatrix (pathFoldEquiv n)
  have hcomm : Mf * pathReflectionMatrix n =
      pathReflectionMatrix n * Matrix.fromBlocks A 0 0 (A + (2 : ℝ) • E) :=
    submatrix_fold_mul_pathReflectionMatrix hodd ε
  change hA.minEigenvalue = hM.minEigenvalue
  rw [← minEigenvalue_submatrix_equiv hM (pathFoldEquiv n)]
  refine le_antisymm ?_ ?_
  · refine le_minEigenvalue_of_forall_dotProduct hMf fun y ↦ ?_
    set x : Fin n ⊕ Fin n → ℝ := pathReflectionMatrix n *ᵥ y
    have hy : y = pathReflectionMatrix n *ᵥ x := by
      simp [x, Matrix.mulVec_mulVec, pathReflectionMatrix_mul_self]
    clear_value x
    set x₁ : Fin n → ℝ := x ∘ Sum.inl
    set x₂ : Fin n → ℝ := x ∘ Sum.inr
    have hx : x = Sum.elim x₁ x₂ := (Sum.elim_comp_inl_inr x).symm
    have hE : x₂ ⬝ᵥ (E *ᵥ x₂) = (x₂ pLast) ^ 2 := by
      dsimp only [E]; rw [← portProj_singleton pLast, dotProduct_portProj_mulVec,
        Finset.sum_singleton]
    have hquad : y ⬝ᵥ (Mf *ᵥ y) =
        x₁ ⬝ᵥ (A *ᵥ x₁) + x₂ ⬝ᵥ (A *ᵥ x₂) + 2 * (x₂ pLast) ^ 2 := by
      rw [hy, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
        dotProduct_pathReflectionMatrix_mulVec, hx, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
        Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [elim_dotProduct_elim, dotProduct_add, dotProduct_smul, smul_eq_mul, hE]
      ring
    have hnorm : y ⬝ᵥ y = x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ := by
      rw [hy, dotProduct_pathReflectionMatrix_mulVec, hx, elim_dotProduct_elim]
    rw [hnorm, hquad]
    linarith [hA.minEigenvalue_mul_dotProduct_le x₁,
      hA.minEigenvalue_mul_dotProduct_le x₂, sq_nonneg (x₂ pLast)]
  · obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_minEigenvalue hA
    set z : Fin n ⊕ Fin n → ℝ := pathReflectionMatrix n *ᵥ Sum.elim v 0
    have hzne : z ≠ 0 := fun h0 ↦ by
      have hz : Sum.elim v (0 : Fin n → ℝ) = pathReflectionMatrix n *ᵥ z := by
        simp [z, Matrix.mulVec_mulVec, pathReflectionMatrix_mul_self]
      rw [h0, Matrix.mulVec_zero] at hz
      have hv0 : v = 0 := by ext i; exact congrFun hz (Sum.inl i)
      simp [hv0] at hv1
    refine minEigenvalue_le_of_eigenvector hMf hzne ?_
    rw [show Mf *ᵥ z = (Mf * pathReflectionMatrix n) *ᵥ Sum.elim v 0 by
      simp [z, Matrix.mulVec_mulVec], hcomm, ← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
      add_zero, hvEig]
    have hsmul : Sum.elim (hA.minEigenvalue • v) (0 : Fin n → ℝ) =
        hA.minEigenvalue • Sum.elim v 0 := by ext (i | i) <;> simp
    rw [hsmul, Matrix.mulVec_smul]

/-- For every odd `n`, neither `(n + 2) / 4` nor `(3 * n + 2) / 4` equals the `1`-indexed
coordinate `j + 1` of any vertex `j` of `pathGraph (2 * n)`. -/
theorem odd_not_exists_quarter_port {n : ℕ} (hodd : Odd n) :
    (¬ ∃ j : Fin (2 * n), (j.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4) ∧
      (¬ ∃ j : Fin (2 * n), (j.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4) := by
  obtain ⟨m, rfl⟩ := hodd
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hN : 4 * (j.1 + 1) = 2 * m + 1 + 2 :=
      Nat.cast_injective (by push_cast at hj ⊢; linarith : (_ : ℝ) = _)
    omega
  · have hN : 4 * (j.1 + 1) = 3 * (2 * m + 1) + 2 :=
      Nat.cast_injective (by push_cast at hj ⊢; linarith : (_ : ℝ) = _)
    omega

/-- At `n = 3` and `ε = 1`, rounding the non-integer `1`-indexed values `(3 + 2) / 4` and
`(9 + 2) / 4` down to `{1, 2}` (`0`-indexed `{0, 1}` on `pathGraph 6`) yields a strictly smaller
minimum eigenvalue than the optimal single-center perturbation on `pathGraph 3`. -/
theorem not_minEigenvalue_eq_floor_ports_pathGraph_six :
    (isHermitian_perturbedLaplacian (pathGraph 3) 1 (pathOptimalCenters 3 1)).minEigenvalue ≠
      (isHermitian_perturbedLaplacian (pathGraph 6) 1
        ({0, 1} : Finset (Fin 6))).minEigenvalue := by
  set A₃ := perturbedLaplacian (pathGraph 3) 1 (pathOptimalCenters 3 1)
  set A₆ := perturbedLaplacian (pathGraph 6) 1 ({0, 1} : Finset (Fin 6))
  have hA₃ : A₃.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hA₆ : A₆.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hlow : (1 / 4 : ℝ) ≤ hA₃.minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct hA₃ fun x ↦ ?_
    have hc : pathOptimalCenters 3 1 = {1} := by rw [pathOptimalCenters_one (by omega)]; rfl
    have hq : x ⬝ᵥ (A₃ *ᵥ x) =
        x 0 ^ 2 - 2 * x 0 * x 1 + 3 * x 1 ^ 2 - 2 * x 1 * x 2 + x 2 ^ 2 := by
      simp only [A₃, hc, perturbedLaplacian_def, Matrix.add_mulVec, one_smul, dotProduct_add,
        dotProduct_portProj_mulVec, Finset.sum_singleton]
      rw [dotProduct, Fin.sum_univ_three]
      simp only [SimpleGraph.lapMatrix_mulVec_apply, pathGraph_degree_eq (by omega : 2 ≤ 3)]
      have hn0 : (pathGraph 3).neighborFinset 0 = {1} := by decide
      have hn1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
      have hn2 : (pathGraph 3).neighborFinset 2 = {1} := by decide
      rw [hn0, hn1, hn2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      norm_num; ring
    have hn : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [dotProduct, Fin.sum_univ_three]; ring
    rw [hq, hn]
    nlinarith [sq_nonneg (x 0 - 4 / 3 * x 1), sq_nonneg (x 2 - 4 / 3 * x 1), sq_nonneg (x 1)]
  have hhigh : hA₆.minEigenvalue < 1 / 4 := by
    let y : Fin 6 → ℝ := ![1, 2, 4, 6, 8, 9]
    have hynorm : y ⬝ᵥ y = 202 := by simp [dotProduct, Fin.sum_univ_six, y]; norm_num
    refine minEigenvalue_lt_of_dotProduct hA₆ (by linarith) ?_
    have hyquad : y ⬝ᵥ (A₆ *ᵥ y) = 19 := by
      simp only [A₆, perturbedLaplacian_def, Matrix.add_mulVec, one_smul, dotProduct_add,
        dotProduct_portProj_mulVec, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)]
      rw [dotProduct, Fin.sum_univ_six]
      simp only [SimpleGraph.lapMatrix_mulVec_apply, pathGraph_degree_eq (by omega : 2 ≤ 6)]
      have h0 : (pathGraph 6).neighborFinset 0 = {1} := by decide
      have h1 : (pathGraph 6).neighborFinset 1 = {0, 2} := by decide
      have h2 : (pathGraph 6).neighborFinset 2 = {1, 3} := by decide
      have h3 : (pathGraph 6).neighborFinset 3 = {2, 4} := by decide
      have h4 : (pathGraph 6).neighborFinset 4 = {3, 5} := by decide
      have h5 : (pathGraph 6).neighborFinset 5 = {4} := by decide
      rw [h0, h1, h2, h3, h4, h5]; simp [y]; norm_num
    rw [hyquad, hynorm]; norm_num
  change hA₃.minEigenvalue ≠ hA₆.minEigenvalue
  linarith

end ReflectionBlockDiag

/-! ### 2. Simple Spectrum and Full Strict Eigenvalue Interlacing -/

section StrictInterlacing

private lemma sum_neighborFinset_pathGraph_apply {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ)
    (i : Fin m) :
    ∑ q ∈ (pathGraph m).neighborFinset i, v q =
      (if h0 : i.1 = 0 then 0 else v ⟨i.1 - 1, by omega⟩) +
        (if hl : i.1 + 1 = m then 0 else v ⟨i.1 + 1, by omega⟩) := by
  by_cases hi0 : i.1 = 0
  · have hset : (pathGraph m).neighborFinset i = {⟨1, by omega⟩} := by
      ext q; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]; simp [hi0, show ¬ (0 + 1 = m) by omega]
  · by_cases hil : i.1 + 1 = m
    · have hset : (pathGraph m).neighborFinset i = {⟨m - 2, by omega⟩} := by
        ext q; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]
      simp [hi0, hil, show (⟨m - 2, by omega⟩ : Fin m) = ⟨i.1 - 1, by omega⟩ by ext; dsimp; omega]
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hset : (pathGraph m).neighborFinset i =
          {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
        ext q; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.sum_pair hne]; simp [hi0, hil]

private lemma eq_zero_of_lapMatrix_add_diagonal_mulVec_last_zero {m : ℕ} (hm : 1 ≤ m)
    (d : Fin m → ℝ) {μ : ℝ} {v : Fin m → ℝ}
    (heig : ((pathGraph m).lapMatrix ℝ + Matrix.diagonal d) *ᵥ v = μ • v)
    (hlast : v ⟨m - 1, by omega⟩ = 0) : v = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · ext i; fin_cases i; exact hlast
  · have hstep : ∀ r : ℕ, r < m → v ⟨m - 1 - r, by omega⟩ = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hrm
        rcases r with _ | r
        · simpa using hlast
        · set idx : Fin m := ⟨m - 1 - r, by omega⟩
          have hv_idx : v idx = 0 := ih r (Nat.lt_succ_self r) (by omega)
          have hrow := congrFun heig idx
          simp only [Matrix.add_mulVec, Pi.add_apply, SimpleGraph.lapMatrix_mulVec_apply,
            Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hv_idx, mul_zero, zero_sub,
            add_zero] at hrow
          rw [sum_neighborFinset_pathGraph_apply hm2 v idx] at hrow
          have h0 : ¬ (idx.1 = 0) := by dsimp [idx]; omega
          have hright : (if hl : idx.1 + 1 = m then 0 else v ⟨idx.1 + 1, by omega⟩) = 0 := by
            split_ifs with hl
            · rfl
            · have heq : (⟨idx.1 + 1, by omega⟩ : Fin m) = ⟨m - 1 - (r - 1), by omega⟩ := by
                ext; dsimp [idx] at hl ⊢; omega
              rw [heq]; exact ih (r - 1) (by dsimp [idx] at hl; omega) (by omega)
          simp only [h0, ↓reduceDIte, hright, add_zero, neg_eq_zero] at hrow
          have hidx_eq : (⟨idx.1 - 1, by omega⟩ : Fin m) = ⟨m - 1 - (r + 1), by omega⟩ := by
            ext; dsimp [idx]; omega
          rwa [← hidx_eq]
    ext i
    have hi_eq : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := by ext; dsimp; omega
    simpa [hi_eq] using hstep (m - 1 - i.1) (by omega)

/-- Every diagonally port-perturbed Laplacian on `pathGraph n` has strictly simple real spectrum
(`StrictMono (isHermitian_perturbedLaplacian (pathGraph n) ε S).eigenvaluesInc`). -/
theorem strictMono_eigenvaluesInc_perturbedLaplacian_pathGraph (n : ℕ) (ε : ℝ)
    (S : Finset (Fin n)) :
    StrictMono (isHermitian_perturbedLaplacian (pathGraph n) ε S).eigenvaluesInc := by
  set A := perturbedLaplacian (pathGraph n) ε S
  set hA := isHermitian_perturbedLaplacian (pathGraph n) ε S
  intro i j hij
  have hjlt : j.1 < n := j.isLt.trans_eq (Fintype.card_fin n)
  have hn : 1 ≤ n := by omega
  refine lt_of_le_of_ne (hA.eigenvaluesInc_mono hij.le) fun heq ↦ ?_
  let eCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idxI : Fin n := eCard i.rev
  let idxJ : Fin n := eCard j.rev
  have hneIdx : idxI ≠ idxJ := fun h ↦ hij.ne (Fin.rev_inj.mp (eCard.injective h))
  set u := (hA.eigenvectorBasis idxI).ofLp
  set v := (hA.eigenvectorBasis idxJ).ofLp
  have hAdiag : A = (pathGraph n).lapMatrix ℝ +
      Matrix.diagonal (fun p ↦ ε * if p ∈ S then 1 else 0) := by
    ext p q; simp [A, perturbedLaplacian_def, portProj_def, Matrix.diagonal_apply]
  have huEig : A *ᵥ u = hA.eigenvaluesInc i • u := by
    rw [hA.mulVec_eigenvectorBasis idxI, Matrix.IsHermitian.eigenvalues,
      eCard.symm_apply_apply, hA.eigenvaluesInc_def]
  have hvEig : A *ᵥ v = hA.eigenvaluesInc i • v := by
    rw [heq, hA.mulVec_eigenvectorBasis idxJ, Matrix.IsHermitian.eigenvalues,
      eCard.symm_apply_apply, hA.eigenvaluesInc_def]
  have hvNorm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.eigenvectorBasis idxJ‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 idxJ, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [v, dotProduct, sq, Real.norm_eq_abs] using h1
  have hvne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvNorm
  set pLast : Fin n := ⟨n - 1, by omega⟩
  have hvLast : v pLast ≠ 0 := fun h0 ↦ hvne <|
    eq_zero_of_lapMatrix_add_diagonal_mulVec_last_zero hn _ (hAdiag ▸ hvEig) h0
  set z : Fin n → ℝ := v pLast • u - u pLast • v
  have hzEig : A *ᵥ z = hA.eigenvaluesInc i • z := by
    ext q; simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, huEig, hvEig]; ring
  have hz0 : z = 0 :=
    eq_zero_of_lapMatrix_add_diagonal_mulVec_last_zero hn _ (hAdiag ▸ hzEig)
      (by simp [z, pLast, mul_comm])
  have huNorm : u ⬝ᵥ u = 1 := by
    have h1 : ‖hA.eigenvectorBasis idxI‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 idxI, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [u, dotProduct, sq, Real.norm_eq_abs] using h1
  have huv0 : v ⬝ᵥ u = 0 := by
    have h0 := hA.eigenvectorBasis.orthonormal.2 (Ne.symm hneIdx)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, u, v, dotProduct_comm] using h0
  have hdot : z ⬝ᵥ u = v pLast := by simp [z, sub_dotProduct, smul_dotProduct, huNorm, huv0]
  rw [hz0, zero_dotProduct] at hdot; exact hvLast hdot.symm

private lemma continuousOn_secular {n : ℕ} (lam c : Fin n → ℝ) {xL xR : ℝ}
    (hne : ∀ x ∈ Set.Icc xL xR, ∀ i : Fin n, x - lam i ≠ 0) :
    ContinuousOn (fun x ↦ 1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (x - lam i)) (Set.Icc xL xR) := by
  have hsum : ∀ s : Finset (Fin n),
      ContinuousOn (fun x ↦ ∑ i ∈ s, (c i) ^ 2 / (x - lam i)) (Set.Icc xL xR) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
        have hterm : ContinuousOn (fun x ↦ (c a) ^ 2 / (x - lam a)) (Set.Icc xL xR) :=
          ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
            fun y hy ↦ hne y hy a
        exact (hterm.add ih).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact continuousOn_const.sub (continuousOn_const.mul (hsum Finset.univ))

private lemma exists_secular_root_between {n : ℕ} {lam c : Fin n → ℝ} (hlam : StrictMono lam)
    (hc : ∀ i, c i ≠ 0) (hcsum : ∑ i : Fin n, (c i) ^ 2 = 1) (k : Fin n) (hk : k.1 + 1 < n) :
    ∃ ν : ℝ, lam k < ν ∧ ν < lam ⟨k.1 + 1, hk⟩ ∧
      1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (ν - lam i) = 0 := by
  set k' : Fin n := ⟨k.1 + 1, hk⟩
  set g : ℝ := lam k' - lam k
  have hg : 0 < g := sub_pos.mpr (hlam (show k.1 < k.1 + 1 by omega))
  have hden : 0 < 1 + 3 / g := by positivity
  set δL : ℝ := min (g / 3) ((c k) ^ 2 / (1 + 3 / g))
  set δR : ℝ := min (g / 3) ((c k') ^ 2 / (1 + 3 / g))
  have hδL0 : 0 < δL := lt_min (by positivity) (div_pos (sq_pos_of_ne_zero (hc k)) hden)
  have hδR0 : 0 < δR := lt_min (by positivity) (div_pos (sq_pos_of_ne_zero (hc k')) hden)
  have hδLg : δL ≤ g / 3 := min_le_left _ _
  have hδRg : δR ≤ g / 3 := min_le_left _ _
  set xL : ℝ := lam k + δL
  set xR : ℝ := lam k' - δR
  have hxLR : xL ≤ xR := by dsimp [xL, xR, g] at *; linarith
  have hne : ∀ x ∈ Set.Icc xL xR, ∀ i : Fin n, x - lam i ≠ 0 := fun x hx i ↦ by
    by_cases hik : i ≤ k
    · linarith [hlam.monotone hik, hx.1]
    · have hik' : k' ≤ i := by change k.1 + 1 ≤ i.1; have : k.1 < i.1 := not_le.mp hik; omega
      linarith [hlam.monotone hik', hx.2]
  set f : ℝ → ℝ := fun x ↦ 1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (x - lam i)
  have hfL : f xL ≤ 0 := by
    have hmain : 1 + 3 / g ≤ (c k) ^ 2 / (xL - lam k) := by
      rw [show xL - lam k = δL by dsimp [xL]; ring, le_div_iff₀ hδL0, mul_comm]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans_eq
        (div_mul_cancel₀ _ hden.ne')
    have herase : ∀ i ∈ Finset.univ.erase k,
        -(3 / (2 * g)) * (c i) ^ 2 ≤ (c i) ^ 2 / (xL - lam i) := fun i hi ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt | hgt
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (sq_nonneg _)).trans (div_nonneg (sq_nonneg _) (by linarith [hlam hlt]))
      · have hik' : k' ≤ i := hgt
        have hgap : (2 / 3) * g ≤ lam i - xL := by
          have := hlam.monotone hik'; dsimp [xL, g] at *; linarith
        have hdiv : (c i) ^ 2 / (lam i - xL) ≤ (3 / (2 * g)) * (c i) ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          have : (3 / (2 * g)) * (c i) ^ 2 * ((2 / 3) * g) = (c i) ^ 2 := by field_simp [hg.ne']
          nlinarith [sq_nonneg (c i), show 0 < 3 / (2 * g) by positivity]
        rw [show xL - lam i = -(lam i - xL) by ring, div_neg]; linarith
    have hsum_erase : -(3 / (2 * g)) ≤ ∑ i ∈ Finset.univ.erase k, (c i) ^ 2 / (xL - lam i) := by
      have h1 := Finset.sum_le_sum herase; rw [← Finset.mul_sum] at h1
      have hsub_le : ∑ i ∈ Finset.univ.erase k, (c i) ^ 2 ≤ 1 := by
        rw [← hcsum]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (c i)
      exact (by nlinarith [show 0 < 3 / (2 * g) by positivity] : _ ≤ _).trans h1
    have htot : 1 ≤ ∑ i : Fin n, (c i) ^ 2 / (xL - lam i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have : 3 / g = 2 * (3 / (2 * g)) := by field_simp [hg.ne']
      linarith [show 0 < 3 / (2 * g) by positivity]
    dsimp [f]; linarith
  have hfR : 0 ≤ f xR := by
    have hmain : (c k') ^ 2 / (xR - lam k') ≤ -(1 + 3 / g) := by
      rw [show xR - lam k' = -δR by dsimp [xR]; ring, div_neg, neg_le_neg_iff, le_div_iff₀ hδR0,
        mul_comm]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans_eq
        (div_mul_cancel₀ _ hden.ne')
    have herase : ∀ i ∈ Finset.univ.erase k',
        (c i) ^ 2 / (xR - lam i) ≤ (3 / (2 * g)) * (c i) ^ 2 := fun i hi ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt | hgt
      · have hik : i ≤ k := by change i.1 ≤ k.1; have : i.1 < k.1 + 1 := hlt; omega
        have hgap : (2 / 3) * g ≤ xR - lam i := by
          have := hlam.monotone hik; dsimp [xR, g] at *; linarith
        rw [div_le_iff₀ (by linarith)]
        have : (3 / (2 * g)) * (c i) ^ 2 * ((2 / 3) * g) = (c i) ^ 2 := by field_simp [hg.ne']
        nlinarith [sq_nonneg (c i), show 0 < 3 / (2 * g) by positivity]
      · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hlam hgt])).trans
          (mul_nonneg (by positivity) (sq_nonneg _))
    have hsum_erase : ∑ i ∈ Finset.univ.erase k', (c i) ^ 2 / (xR - lam i) ≤ 3 / (2 * g) := by
      have h1 := Finset.sum_le_sum herase; rw [← Finset.mul_sum] at h1
      have hsub_le : ∑ i ∈ Finset.univ.erase k', (c i) ^ 2 ≤ 1 := by
        rw [← hcsum]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (c i)
      exact h1.trans (by nlinarith [show 0 < 3 / (2 * g) by positivity])
    have htot : ∑ i : Fin n, (c i) ^ 2 / (xR - lam i) ≤ 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k')]
      have : 3 / g = 2 * (3 / (2 * g)) := by field_simp [hg.ne']
      linarith [show 0 < 3 / (2 * g) by positivity]
    dsimp [f]; linarith
  obtain ⟨ν, hνmem, hν0⟩ :=
    intermediate_value_Icc hxLR (continuousOn_secular lam c hne) ⟨hfL, hfR⟩
  exact ⟨ν, by linarith [hνmem.1], by linarith [hνmem.2], hν0⟩

private lemma exists_secular_root_above {n : ℕ} (hn : 1 ≤ n) {lam c : Fin n → ℝ}
    (hlam : StrictMono lam) (hc : ∀ i, c i ≠ 0) (hcsum : ∑ i : Fin n, (c i) ^ 2 = 1) :
    let pLast : Fin n := ⟨n - 1, by omega⟩
    ∃ ν : ℝ, lam pLast < ν ∧ 1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (ν - lam i) = 0 := by
  intro pLast
  have hcLast : 0 < (c pLast) ^ 2 := sq_pos_of_ne_zero (hc pLast)
  set xL : ℝ := lam pLast + (c pLast) ^ 2
  set xR : ℝ := lam pLast + (c pLast) ^ 2 + 3
  have hxLR : xL ≤ xR := by dsimp [xL, xR]; linarith
  have hleLast : ∀ i : Fin n, lam i ≤ lam pLast := fun i ↦
    hlam.monotone (show i.1 ≤ n - 1 by omega)
  have hne : ∀ x ∈ Set.Icc xL xR, ∀ i : Fin n, x - lam i ≠ 0 := fun x hx i ↦ by
    linarith [hx.1, hleLast i]
  set f : ℝ → ℝ := fun x ↦ 1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (x - lam i)
  have hfL : f xL ≤ 0 := by
    have h1 : (c pLast) ^ 2 / (xL - lam pLast) ≤ ∑ i : Fin n, (c i) ^ 2 / (xL - lam i) :=
      Finset.single_le_sum (f := fun i : Fin n ↦ (c i) ^ 2 / (xL - lam i))
        (fun i _ ↦ div_nonneg (sq_nonneg _) (by dsimp [xL]; linarith [hleLast i]))
        (Finset.mem_univ pLast)
    have hself : (c pLast) ^ 2 / (xL - lam pLast) = 1 := by
      rw [show xL - lam pLast = (c pLast) ^ 2 by dsimp [xL]; ring, div_self hcLast.ne']
    dsimp [f]; linarith
  have hfR : 0 ≤ f xR := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (c i) ^ 2 / (xR - lam i) ≤ (1 / 3 : ℝ) * (c i) ^ 2 := fun i _ ↦ by
      have hden : 3 ≤ xR - lam i := by dsimp [xR]; linarith [hleLast i]
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (c i)]
    have h1 := Finset.sum_le_sum hterm; rw [← Finset.mul_sum, hcsum, mul_one] at h1
    dsimp [f]; linarith
  obtain ⟨ν, hνmem, hν0⟩ :=
    intermediate_value_Icc hxLR (continuousOn_secular lam c hne) ⟨hfL, hfR⟩
  exact ⟨ν, by linarith [hνmem.1], hν0⟩

private lemma exists_antisymm_eigenvector_of_secular_root {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hw : ∀ i, A *ᵥ (w i).ofLp = lam i • (w i).ofLp)
    {ν : ℝ} (hν_ne : ∀ i, ν ≠ lam i)
    (hsec : 1 - 2 * ∑ i : Fin n, ((w i).ofLp ⟨n - 1, by omega⟩) ^ 2 / (ν - lam i) = 0) :
    let pLast : Fin n := ⟨n - 1, by omega⟩
    ∃ u : Fin n → ℝ, u ≠ 0 ∧
      (A + (2 : ℝ) • Matrix.single pLast pLast 1) *ᵥ u = ν • u := by
  intro pLast
  set c : Fin n → ℝ := fun i ↦ (w i).ofLp pLast
  set u : Fin n → ℝ := ∑ i : Fin n, (c i / (ν - lam i)) • (w i).ofLp
  have huLast : u pLast = 1 / 2 := by
    have hval : u pLast = ∑ i : Fin n, (c i) ^ 2 / (ν - lam i) := by
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by change (c i / (ν - lam i)) * c i = _; ring
    linarith
  refine ⟨u, fun h0 ↦ by rw [h0] at huLast; norm_num at huLast, ?_⟩
  let eLast : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single pLast 1)
  have hrepr : ∀ i : Fin n, (w.repr eLast).ofLp i = c i := fun i ↦ by
    rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change Pi.single pLast (1 : ℝ) ⬝ᵥ (w i).ofLp = c i
    simp [dotProduct, Pi.single_apply, c]
  have heLast : ∑ i : Fin n, c i • (w i).ofLp = Pi.single pLast 1 := by
    have hsum := congrArg WithLp.ofLp (w.sum_repr eLast)
    ext q
    have hq := congrFun hsum q
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hrepr] at hq
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eLast] using hq
  have hAu : A *ᵥ u = ∑ i : Fin n, (lam i * c i / (ν - lam i)) • (w i).ofLp := by
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hw i, smul_smul]; congr 1; ring
  have hEu : ((2 : ℝ) • Matrix.single pLast pLast (1 : ℝ)) *ᵥ u =
      ∑ i : Fin n, c i • (w i).ofLp := by
    rw [heLast]; ext q
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← portProj_singleton pLast,
      portProj_mulVec_apply]
    simp only [Finset.mem_singleton, Pi.single_apply]
    split_ifs with hq
    · subst hq; linarith
    · ring
  rw [Matrix.add_mulVec, hAu, hEu, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul, smul_smul]; congr 1
  have hne : ν - lam i ≠ 0 := sub_ne_zero.mpr (hν_ne i)
  field_simp [hne]; ring

/-- Full strict eigenvalue interlacing between the one-center perturbed Laplacian on `pathGraph n`
(`λ_0 < ... < λ_{n-1}`) and the two-center perturbed Laplacian on `pathGraph (2 * n)`
(`μ_0 < ... < μ_{2n-1}`) for odd `n` and arbitrary `ε : ℝ`:
`λ_0 = μ_0 < μ_1 < λ_1 = μ_2 < ... < λ_{n-1} = μ_{2n-2} < μ_{2n-1}`. -/
theorem eigenvaluesInc_perturbedLaplacian_pathGraph_interlace {n : ℕ} (hodd : Odd n)
    (ε : ℝ) :
    let hA := isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)
    let hM :=
      isHermitian_perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)
    StrictMono hA.eigenvaluesInc ∧
      StrictMono hM.eigenvaluesInc ∧
      (∀ k : Fin n,
        hM.eigenvaluesInc ⟨2 * k.1, by rw [Fintype.card_fin]; omega⟩ =
          hA.eigenvaluesInc ⟨k.1, by rw [Fintype.card_fin]; omega⟩) ∧
      (∀ k : Fin n,
        hA.eigenvaluesInc ⟨k.1, by rw [Fintype.card_fin]; omega⟩ <
          hM.eigenvaluesInc ⟨2 * k.1 + 1, by rw [Fintype.card_fin]; omega⟩) ∧
      (∀ (k : Fin n) (_ : k.1 + 1 < n),
        hM.eigenvaluesInc ⟨2 * k.1 + 1, by rw [Fintype.card_fin]; omega⟩ <
          hA.eigenvaluesInc ⟨k.1 + 1, by rw [Fintype.card_fin]; omega⟩) := by
  intro hA hM
  have hn : 1 ≤ n := hodd.pos
  set A := perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)
  set M := perturbedLaplacian (pathGraph (2 * n)) ε (pathOptimalCenters (2 * n) 2)
  set pLast : Fin n := ⟨n - 1, by omega⟩
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.single pLast pLast 1
  have hstrictA : StrictMono hA.eigenvaluesInc :=
    strictMono_eigenvaluesInc_perturbedLaplacian_pathGraph n ε (pathOptimalCenters n 1)
  set lam : Fin n → ℝ := fun k ↦
    hA.eigenvaluesInc ⟨k.1, k.isLt.trans_eq (Fintype.card_fin n).symm⟩
  have hlam : StrictMono lam := fun i j hij ↦ hstrictA hij
  let eCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let eRev : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (finCongr (Fintype.card_fin n)).symm.trans Fin.revPerm
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hA.eigenvectorBasis.reindex (eRev.trans eCard).symm
  have hwEig : ∀ k : Fin n, A *ᵥ (w k).ofLp = lam k • (w k).ofLp := fun k ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply]
    rw [hA.mulVec_eigenvectorBasis, Matrix.IsHermitian.eigenvalues, eCard.symm_apply_apply]
    dsimp [lam]; rw [hA.eigenvaluesInc_def]; rfl
  set c : Fin n → ℝ := fun k ↦ (w k).ofLp pLast
  have hAdiag : A = (pathGraph n).lapMatrix ℝ +
      Matrix.diagonal (fun p ↦ ε * if p ∈ pathOptimalCenters n 1 then 1 else 0) := by
    ext p q; simp [A, perturbedLaplacian_def, portProj_def, Matrix.diagonal_apply]
  have hc_ne : ∀ k : Fin n, c k ≠ 0 := fun k h0 ↦ by
    have hw1 : ‖w k‖ = 1 := w.orthonormal.1 k
    have hwne : (w k).ofLp ≠ 0 := fun hz ↦ by
      have : w k = 0 := by ext i; exact congrFun hz i
      simp [this] at hw1
    exact hwne <| eq_zero_of_lapMatrix_add_diagonal_mulVec_last_zero hn _ (hAdiag ▸ hwEig k) h0
  have hcsum : ∑ k : Fin n, (c k) ^ 2 = 1 := by
    let eLast : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single pLast 1)
    have hrepr : ∀ k : Fin n, w.repr eLast k = c k := fun k ↦ by
      rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change Pi.single pLast (1 : ℝ) ⬝ᵥ (w k).ofLp = c k; simp [dotProduct, Pi.single_apply, c]
    have hnorm : ‖w.repr eLast‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      simp [eLast, Pi.single_apply]
    rw [EuclideanSpace.norm_sq_eq] at hnorm; simpa [Real.norm_eq_abs, hrepr] using hnorm
  have hsec_all : ∀ k : Fin n, ∃ ν : ℝ, lam k < ν ∧
      (∀ hk : k.1 + 1 < n, ν < lam ⟨k.1 + 1, hk⟩) ∧
      1 - 2 * ∑ i : Fin n, (c i) ^ 2 / (ν - lam i) = 0 := fun k ↦ by
    by_cases hk : k.1 + 1 < n
    · obtain ⟨ν, h1, h2, h3⟩ := exists_secular_root_between hlam hc_ne hcsum k hk
      exact ⟨ν, h1, fun _ ↦ h2, h3⟩
    · obtain ⟨ν, h1, h3⟩ := exists_secular_root_above hn hlam hc_ne hcsum
      have hkp : k = pLast := by ext; dsimp [pLast]; omega
      exact ⟨ν, hkp ▸ h1, fun hk' ↦ absurd hk' hk, h3⟩
  choose ν hν_gt hν_lt hν_sec using hsec_all
  have hν_ne : ∀ k i : Fin n, ν k ≠ lam i := fun k i ↦ by
    by_cases hk : k.1 + 1 < n
    · by_cases hik : i ≤ k
      · linarith [hlam.monotone hik, hν_gt k]
      · have hik' : (⟨k.1 + 1, hk⟩ : Fin n) ≤ i := by
          change k.1 + 1 ≤ i.1; have : k.1 < i.1 := not_le.mp hik; omega
        linarith [hlam.monotone hik', hν_lt k hk]
    · linarith [hlam.monotone (show i ≤ k by change i.1 ≤ k.1; omega), hν_gt k]
  have hanti_all : ∀ k : Fin n, ∃ u : Fin n → ℝ, u ≠ 0 ∧ (A + (2 : ℝ) • E) *ᵥ u = ν k • u :=
    fun k ↦ exists_antisymm_eigenvector_of_secular_root hn w hwEig (hν_ne k) (hν_sec k)
  choose u hu_ne hu_eig using hanti_all
  set Mf := M.submatrix (pathFoldEquiv n) (pathFoldEquiv n)
  have hcomm : Mf * pathReflectionMatrix n =
      pathReflectionMatrix n * Matrix.fromBlocks A 0 0 (A + (2 : ℝ) • E) :=
    submatrix_fold_mul_pathReflectionMatrix hodd ε
  let μ : Fin (2 * n) → ℝ := fun q ↦
    if q.1 % 2 = 0 then lam ⟨q.1 / 2, by omega⟩ else ν ⟨q.1 / 2, by omega⟩
  let vec : Fin (2 * n) → Fin (2 * n) → ℝ := fun q ↦
    if q.1 % 2 = 0 then
      (pathReflectionMatrix n *ᵥ Sum.elim (w ⟨q.1 / 2, by omega⟩).ofLp 0) ∘
        (pathFoldEquiv n).symm
    else
      (pathReflectionMatrix n *ᵥ Sum.elim 0 (u ⟨q.1 / 2, by omega⟩)) ∘
        (pathFoldEquiv n).symm
  have hμ_step : ∀ (r : ℕ) (hr : r + 1 < 2 * n), μ ⟨r, by omega⟩ < μ ⟨r + 1, hr⟩ := fun r hr ↦ by
    by_cases hpar : r % 2 = 0
    · have hp1 : (r + 1) % 2 ≠ 0 := by omega
      have hidx : (⟨(r + 1) / 2, by omega⟩ : Fin n) = ⟨r / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [μ, hpar, hp1, ↓reduceIte, hidx]
      exact hν_gt ⟨r / 2, by omega⟩
    · have hp1 : (r + 1) % 2 = 0 := by omega
      have hklt : r / 2 + 1 < n := by omega
      have hidx : (⟨(r + 1) / 2, by omega⟩ : Fin n) = ⟨r / 2 + 1, hklt⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [μ, hpar, hp1, ↓reduceIte, hidx]
      exact hν_lt ⟨r / 2, by omega⟩ hklt
  have hμ_strict : StrictMono μ := by
    have hnat : ∀ d r : ℕ, (hr : r + d + 1 < 2 * n) →
        μ ⟨r, by omega⟩ < μ ⟨r + d + 1, hr⟩ := by
      intro d; induction d with
      | zero => intro r hr; exact hμ_step r hr
      | succ d ih =>
          intro r hr
          exact (ih r (by omega)).trans (hμ_step (r + d + 1) hr)
    intro i j hij
    have heq : j = ⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
    rw [heq]; exact hnat (j.1 - i.1 - 1) i.1 (by omega)
  have hpull_ne : ∀ z : Fin n ⊕ Fin n → ℝ, z ≠ 0 →
      (pathReflectionMatrix n *ᵥ z) ∘ (pathFoldEquiv n).symm ≠ 0 := fun z hzne h0 ↦ by
    have hz1 : pathReflectionMatrix n *ᵥ z = 0 := by
      ext x; simpa [Function.comp_apply] using congrFun h0 (pathFoldEquiv n x)
    have hz2 : z = pathReflectionMatrix n *ᵥ (pathReflectionMatrix n *ᵥ z) := by
      simp [Matrix.mulVec_mulVec, pathReflectionMatrix_mul_self]
    rw [hz1, Matrix.mulVec_zero] at hz2; exact hzne hz2
  have hpull_eig : ∀ (z : Fin n ⊕ Fin n → ℝ) (val : ℝ),
      Matrix.fromBlocks A 0 0 (A + (2 : ℝ) • E) *ᵥ z = val • z →
      M *ᵥ ((pathReflectionMatrix n *ᵥ z) ∘ (pathFoldEquiv n).symm) =
        val • ((pathReflectionMatrix n *ᵥ z) ∘ (pathFoldEquiv n).symm) := fun z val hz ↦ by
    set w' : Fin n ⊕ Fin n → ℝ := pathReflectionMatrix n *ᵥ z
    have hMf_z : Mf *ᵥ w' = val • w' := by
      dsimp only [w']; rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_smul]
    ext p
    have hsum :
        (M *ᵥ (w' ∘ (pathFoldEquiv n).symm)) p = Mf.mulVec w' ((pathFoldEquiv n).symm p) := by
      simp only [Mf, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      rw [← Equiv.sum_comp (pathFoldEquiv n) fun x ↦ M p x * w' ((pathFoldEquiv n).symm x)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hsum, hMf_z]; rfl
  have hvec_ne : ∀ q : Fin (2 * n), vec q ≠ 0 := fun q ↦ by
    dsimp only [vec]; split_ifs with hpar
    · refine hpull_ne _ fun h0 ↦ ?_
      have hw1 : ‖w ⟨q.1 / 2, by omega⟩‖ = 1 := w.orthonormal.1 _
      have hw0 : w ⟨q.1 / 2, by omega⟩ = 0 := by ext i; exact congrFun h0 (Sum.inl i)
      simp [hw0] at hw1
    · exact hpull_ne _ fun h0 ↦
        hu_ne ⟨q.1 / 2, by omega⟩ (by ext i; exact congrFun h0 (Sum.inr i))
  have hvec_eig : ∀ q : Fin (2 * n), M *ᵥ vec q = μ q • vec q := fun q ↦ by
    dsimp only [vec, μ]; split_ifs with hpar
    · refine hpull_eig _ _ ?_
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
        add_zero, hwEig]
      ext (i | i) <;> simp
    · refine hpull_eig _ _ ?_
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
        zero_add, hu_eig]
      ext (i | i) <;> simp
  have hM_eq : ∀ q : Fin (2 * n),
      hM.eigenvaluesInc ⟨q.1, q.isLt.trans_eq (Fintype.card_fin (2 * n)).symm⟩ = μ q :=
    eigenvaluesInc_eq_of_strictMono_eigenvectors hM hμ_strict hvec_eig hvec_ne
  have hstrictM : StrictMono hM.eigenvaluesInc := fun i j hij ↦ by
    have hi' : i.1 < 2 * n := i.isLt.trans_eq (Fintype.card_fin (2 * n))
    have hj' : j.1 < 2 * n := j.isLt.trans_eq (Fintype.card_fin (2 * n))
    simpa [hM_eq ⟨i.1, hi'⟩, hM_eq ⟨j.1, hj'⟩] using hμ_strict (show (⟨i.1, hi'⟩ : Fin (2 * n)) <
      ⟨j.1, hj'⟩ from hij)
  refine ⟨hstrictA, hstrictM, fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · simpa [μ, lam] using hM_eq ⟨2 * k.1, by omega⟩
  · rw [hM_eq ⟨2 * k.1 + 1, by omega⟩]
    have hpar : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    simp only [μ, hpar, ↓reduceIte]
    convert hν_gt k using 2; ext; dsimp; omega
  · rw [hM_eq ⟨2 * k.1 + 1, by omega⟩]
    have hpar : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    simp only [μ, hpar, ↓reduceIte]
    convert hν_lt k hk using 2; ext; dsimp; omega

end StrictInterlacing

/-! ### 3. Unconditional Bridged Disjoint-Union Insensitivity of `λ_min` -/

section BridgedDisjointUnion

variable {V : Type*}

private lemma perturbedLaplacian_sum_eq_fromBlocks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G ⊕g G).Adj]
    (ε : ℝ) (S : Finset V) :
    perturbedLaplacian (G ⊕g G) ε (S.disjSum S) =
      Matrix.fromBlocks (perturbedLaplacian G ε S) 0 0 (perturbedLaplacian G ε S) := by
  have hdegL : ∀ (u : V) [Fintype ((G ⊕g G).neighborSet (Sum.inl u))],
      (G ⊕g G).degree (Sum.inl u) = G.degree u := fun u _ ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have hset : (G ⊕g G).neighborFinset (Sum.inl u) =
        (G.neighborFinset u).map Function.Embedding.inl := by
      ext (v | v) <;> simp [SimpleGraph.sum_adj]
    rw [hset, Finset.card_map]
  have hdegR : ∀ (u : V) [Fintype ((G ⊕g G).neighborSet (Sum.inr u))],
      (G ⊕g G).degree (Sum.inr u) = G.degree u := fun u _ ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have hset : (G ⊕g G).neighborFinset (Sum.inr u) =
        (G.neighborFinset u).map Function.Embedding.inr := by
      ext (v | v) <;> simp [SimpleGraph.sum_adj]
    rw [hset, Finset.card_map]
  ext (u | u) (v | v)
  · simp [perturbedLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj, hdegL]
  · simp [perturbedLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj]
  · simp [perturbedLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj]
  · simp [perturbedLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj, hdegR]

private lemma perturbedLaplacian_sum_sup_edge_eq_fromBlocks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G ⊕g G).Adj]
    (ε : ℝ) (S : Finset V) (u₀ v₀ : V) :
    perturbedLaplacian ((G ⊕g G) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)) ε (S.disjSum S) =
      Matrix.fromBlocks
        (perturbedLaplacian G ε S + Matrix.single u₀ u₀ 1) (-Matrix.single u₀ v₀ 1)
        (-Matrix.single v₀ u₀ 1) (perturbedLaplacian G ε S + Matrix.single v₀ v₀ 1) := by
  let H : SimpleGraph (V ⊕ V) := (G ⊕g G) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)
  have hadj_inl_inl : ∀ u v : V, H.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := fun u v ↦ by
    simp [H, SimpleGraph.edge_adj]
  have hadj_inr_inr : ∀ u v : V, H.Adj (Sum.inr u) (Sum.inr v) ↔ G.Adj u v := fun u v ↦ by
    simp [H, SimpleGraph.edge_adj]
  have hadj_inl_inr : ∀ u v : V, H.Adj (Sum.inl u) (Sum.inr v) ↔ u = u₀ ∧ v = v₀ :=
    fun u v ↦ by simp [H, SimpleGraph.edge_adj]
  have hadj_inr_inl : ∀ v u : V, H.Adj (Sum.inr v) (Sum.inl u) ↔ u = u₀ ∧ v = v₀ :=
    fun v u ↦ by simp [H, SimpleGraph.edge_adj, and_comm]
  have hdegL : ∀ u : V, H.degree (Sum.inl u) =
      G.degree u + if u = u₀ then 1 else 0 := fun u ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have hset : H.neighborFinset (Sum.inl u) =
        (G.neighborFinset u).map Function.Embedding.inl ∪
          (if u = u₀ then {Sum.inr v₀} else ∅) := by
      ext (w | w) <;> by_cases hu : u = u₀ <;>
        simp [hu, hadj_inl_inl, hadj_inl_inr, eq_comm]
    have hdisj : Disjoint ((G.neighborFinset u).map Function.Embedding.inl)
        (if u = u₀ then ({Sum.inr v₀} : Finset (V ⊕ V)) else ∅) := by
      by_cases hu : u = u₀ <;> simp [hu, Finset.disjoint_left]
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hu : u = u₀ <;> simp [hu]
  have hdegR : ∀ v : V, H.degree (Sum.inr v) =
      G.degree v + if v = v₀ then 1 else 0 := fun v ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have hset : H.neighborFinset (Sum.inr v) =
        (G.neighborFinset v).map Function.Embedding.inr ∪
          (if v = v₀ then {Sum.inl u₀} else ∅) := by
      ext (w | w) <;> by_cases hv : v = v₀ <;>
        simp [hv, hadj_inr_inr, hadj_inr_inl, eq_comm]
    have hdisj : Disjoint ((G.neighborFinset v).map Function.Embedding.inr)
        (if v = v₀ then ({Sum.inl u₀} : Finset (V ⊕ V)) else ∅) := by
      by_cases hv : v = v₀ <;> simp [hv, Finset.disjoint_left]
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hv : v = v₀ <;> simp [hv]
  change perturbedLaplacian H ε (S.disjSum S) = _
  ext (u | u) (v | v)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, perturbedLaplacian_def,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply, smul_eq_mul,
      Matrix.single_apply, Sum.inl.injEq, Finset.inl_mem_disjSum, hadj_inl_inl, hdegL,
      Nat.cast_add]
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = u₀
      · subst hu; simp only [↓reduceIte, and_self, Nat.cast_one]; ring
      · simp [hu, Ne.symm hu]
    · simp [huv, show ¬ (u₀ = u ∧ u₀ = v) from fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, perturbedLaplacian_def,
      Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply,
      smul_eq_mul, Matrix.single_apply, reduceCtorEq, ↓reduceIte, hadj_inl_inr]
    by_cases h : u = u₀ ∧ v = v₀ <;> [rcases h with ⟨rfl, rfl⟩; skip]
    · simp
    · simp [h, show ¬ (u₀ = u ∧ v₀ = v) from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, perturbedLaplacian_def,
      Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply,
      smul_eq_mul, Matrix.single_apply, reduceCtorEq, ↓reduceIte, hadj_inr_inl]
    by_cases h : v = u₀ ∧ u = v₀ <;> [rcases h with ⟨rfl, rfl⟩; skip]
    · simp
    · simp [h, show ¬ (v₀ = u ∧ u₀ = v) from fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, perturbedLaplacian_def,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, Matrix.smul_apply, portProj_apply, smul_eq_mul,
      Matrix.single_apply, Sum.inr.injEq, Finset.inr_mem_disjSum, hadj_inr_inr, hdegR,
      Nat.cast_add]
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = v₀
      · subst hu; simp only [↓reduceIte, and_self, Nat.cast_one]; ring
      · simp [hu, Ne.symm hu]
    · simp [huv, show ¬ (v₀ = u ∧ v₀ = v) from fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)]

/-- For every nonempty finite graph `G`, perturbation weight `ε : ℝ`, port subset `S : Finset V`,
and bridge endpoints `u₀ v₀ : V`, duplicating `(G, S)` onto `G ⊕g G` (`S.disjSum S`) and adding
the cross-edge `SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)` both preserve
`Matrix.IsHermitian.minEigenvalue`. -/
theorem minEigenvalue_sum_sup_edge [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (S : Finset V) (u₀ v₀ : V) :
    let _ : DecidableRel (G ⊕g G).Adj := Classical.decRel _
    (isHermitian_perturbedLaplacian G ε S).minEigenvalue =
      (isHermitian_perturbedLaplacian (G ⊕g G) ε (S.disjSum S)).minEigenvalue ∧
    (isHermitian_perturbedLaplacian G ε S).minEigenvalue =
      (isHermitian_perturbedLaplacian ((G ⊕g G) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)) ε
        (S.disjSum S)).minEigenvalue := by
  intro _
  set P := perturbedLaplacian G ε S
  set Md := perturbedLaplacian (G ⊕g G) ε (S.disjSum S)
  set Mb :=
    perturbedLaplacian ((G ⊕g G) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)) ε (S.disjSum S)
  have hP : P.IsHermitian := isHermitian_perturbedLaplacian G ε S
  have hMd : Md.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hMb : Mb.IsHermitian := isHermitian_perturbedLaplacian _ _ _
  have hMd_eq : Md = Matrix.fromBlocks P 0 0 P :=
    perturbedLaplacian_sum_eq_fromBlocks G ε S
  have hMb_eq : Mb = Matrix.fromBlocks
      (P + Matrix.single u₀ u₀ 1) (-Matrix.single u₀ v₀ 1)
      (-Matrix.single v₀ u₀ 1) (P + Matrix.single v₀ v₀ 1) :=
    perturbedLaplacian_sum_sup_edge_eq_fromBlocks G ε S u₀ v₀
  obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_minEigenvalue hP
  have hvne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hsingle_mul : ∀ (a b : V) (z : V → ℝ),
      (Matrix.single a b (1 : ℝ) *ᵥ z) = z b • Pi.single a 1 := fun a b z ↦ by
    ext q; simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b (fun i _ hib ↦ by simp [hib.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    by_cases haq : a = q <;> simp [haq, eq_comm]
  change hP.minEigenvalue = hMd.minEigenvalue ∧ hP.minEigenvalue = hMb.minEigenvalue
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine le_minEigenvalue_of_forall_dotProduct hMd fun y ↦ ?_
    set y₁ := y ∘ Sum.inl
    set y₂ := y ∘ Sum.inr
    have hy : y = Sum.elim y₁ y₂ := (Sum.elim_comp_inl_inr y).symm
    rw [hy, hMd_eq, Matrix.fromBlocks_mulVec, elim_dotProduct_elim, elim_dotProduct_elim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    linarith [hP.minEigenvalue_mul_dotProduct_le y₁,
      hP.minEigenvalue_mul_dotProduct_le y₂]
  · have hwne : (Sum.elim v (0 : V → ℝ)) ≠ 0 :=
      fun h0 ↦ hvne (by ext x; exact congrFun h0 (.inl x))
    refine minEigenvalue_le_of_eigenvector hMd hwne ?_
    rw [hMd_eq, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
      add_zero, hvEig]
    ext (x | x) <;> simp
  · refine le_minEigenvalue_of_forall_dotProduct hMb fun y ↦ ?_
    set y₁ := y ∘ Sum.inl
    set y₂ := y ∘ Sum.inr
    have hy : y = Sum.elim y₁ y₂ := (Sum.elim_comp_inl_inr y).symm
    have hquad : y ⬝ᵥ (Mb *ᵥ y) =
        y₁ ⬝ᵥ (P *ᵥ y₁) + y₂ ⬝ᵥ (P *ᵥ y₂) + (y₁ u₀ - y₂ v₀) ^ 2 := by
      rw [hy, hMb_eq, Matrix.fromBlocks_mulVec, elim_dotProduct_elim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
        hsingle_mul, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_single,
        smul_eq_mul, mul_one]
      ring
    rw [hquad, hy, elim_dotProduct_elim]
    linarith [hP.minEigenvalue_mul_dotProduct_le y₁,
      hP.minEigenvalue_mul_dotProduct_le y₂, sq_nonneg (y₁ u₀ - y₂ v₀)]
  · by_cases hvu0 : v u₀ = 0
    · have hwne : (Sum.elim v (0 : V → ℝ)) ≠ 0 :=
        fun h0 ↦ hvne (by ext x; exact congrFun h0 (.inl x))
      refine minEigenvalue_le_of_eigenvector hMb hwne ?_
      rw [hMb_eq, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_zero, hsingle_mul, hvEig, hvu0, zero_smul, add_zero, neg_zero]
      ext (x | x) <;> simp
    · set w : V ⊕ V → ℝ := Sum.elim (v v₀ • v) (v u₀ • v)
      have hwne : w ≠ 0 := fun h0 ↦ by
        have h2 : v u₀ • v = 0 := by ext x; exact congrFun h0 (Sum.inr x)
        exact hvne ((smul_eq_zero.mp h2).resolve_left hvu0)
      refine minEigenvalue_le_of_eigenvector hMb hwne ?_
      dsimp only [w]
      rw [hMb_eq, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_smul, hsingle_mul, hvEig]
      ext (x | x) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul] <;>
        ring

/-- For odd `n`, arbitrary `ε : ℝ`, and any cross-bridge endpoints `u₀ v₀ : Fin n`, the
single-center set `pathOptimalCenters n 1` consists of the exact integer midpoint `p` satisfying
`2 * (p.1 + 1) = n + 1`,
`(pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)` is connected, and
both the disjoint union and the single-edge-bridged union have the same smallest perturbed
Laplacian eigenvalue as `pathGraph n`. -/
theorem minEigenvalue_pathGraph_sum_sup_edge {n : ℕ} (hodd : Odd n) (ε : ℝ)
    (u₀ v₀ : Fin n) :
    let _ : Nonempty (Fin n) := ⟨u₀⟩
    let _ : DecidableRel (pathGraph n ⊕g pathGraph n).Adj := Classical.decRel _
    (∃ p : Fin n, 2 * (p.1 + 1) = n + 1 ∧ pathOptimalCenters n 1 = {p}) ∧
      ((pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)).Connected ∧
      (isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)).minEigenvalue =
        (isHermitian_perturbedLaplacian (pathGraph n ⊕g pathGraph n) ε
          ((pathOptimalCenters n 1).disjSum (pathOptimalCenters n 1))).minEigenvalue ∧
      (isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)).minEigenvalue =
        (isHermitian_perturbedLaplacian
          ((pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr v₀)) ε
          ((pathOptimalCenters n 1).disjSum (pathOptimalCenters n 1))).minEigenvalue := by
  intro _ _
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr hodd.pos.ne'
  refine ⟨⟨⟨(n - 1) / 2, by have := hodd.pos; omega⟩, ?_, pathOptimalCenters_one hodd.pos⟩,
    hconn.sum_sup_edge hconn,
    minEigenvalue_sum_sup_edge (pathGraph n) ε (pathOptimalCenters n 1) u₀ v₀⟩
  obtain ⟨m, rfl⟩ := hodd; dsimp; omega

private lemma walk_sum_sup_edge_side_eq {W : Type*} (G : SimpleGraph W) (x y : W ⊕ W)
    (hxy : Sum.elim (fun _ ↦ true) (fun _ ↦ false) x =
      Sum.elim (fun _ ↦ true) (fun _ ↦ false) y)
    {a b : W ⊕ W} (w : ((G ⊕g G) ⊔ SimpleGraph.edge x y).Walk a b) :
    Sum.elim (fun _ ↦ true) (fun _ ↦ false) a =
      Sum.elim (fun _ ↦ true) (fun _ ↦ false) b := by
  induction w with
  | nil => rfl
  | @cons u v _ hadj _ ih =>
    have huv : Sum.elim (fun _ ↦ true) (fun _ ↦ false) u =
        Sum.elim (fun _ ↦ true) (fun _ ↦ false) v := by
      rcases hadj with hsum | hedge
      · cases u <;> cases v <;> simp_all [SimpleGraph.sum_adj]
      · rw [SimpleGraph.edge_adj] at hedge
        rcases hedge with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hxy
        · exact hxy.symm
    exact huv.trans ih

private lemma minEigenvalue_perturbedLaplacian_congr {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {H₁ H₂ : SimpleGraph W} {inst₁ : DecidableRel H₁.Adj}
    {inst₂ : DecidableRel H₂.Adj} (hH : H₁ = H₂) (ε : ℝ) (S : Finset W) :
    (@isHermitian_perturbedLaplacian W _ _ H₁ inst₁ ε S).minEigenvalue =
      (@isHermitian_perturbedLaplacian W _ _ H₂ inst₂ ε S).minEigenvalue := by
  subst hH
  have hinst : inst₁ = inst₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  subst hinst
  rfl

/-- For every nonempty finite graph `G`, perturbation weight `ε : ℝ`, port subset `S : Finset V`,
and arbitrary pair of vertices `x y : V ⊕ V` such that `(G ⊕g G) ⊔ SimpleGraph.edge x y` is
connected, both the disjoint union `G ⊕g G` and the single-edge-bridged union
`(G ⊕g G) ⊔ SimpleGraph.edge x y` have the same smallest perturbed Laplacian eigenvalue as `G`. -/
theorem minEigenvalue_sum_sup_edge_of_connected [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (S : Finset V) (x y : V ⊕ V)
    [DecidableRel ((G ⊕g G) ⊔ SimpleGraph.edge x y).Adj]
    (hconn : ((G ⊕g G) ⊔ SimpleGraph.edge x y).Connected) :
    let _ : DecidableRel (G ⊕g G).Adj := Classical.decRel _
    (isHermitian_perturbedLaplacian G ε S).minEigenvalue =
      (isHermitian_perturbedLaplacian (G ⊕g G) ε (S.disjSum S)).minEigenvalue ∧
    (isHermitian_perturbedLaplacian G ε S).minEigenvalue =
      (isHermitian_perturbedLaplacian ((G ⊕g G) ⊔ SimpleGraph.edge x y) ε
        (S.disjSum S)).minEigenvalue := by
  intro _
  obtain ⟨w₀⟩ := ‹Nonempty V›
  rcases x with u₀ | v₀ <;> rcases y with u₁ | v₁
  · obtain ⟨w⟩ := hconn (Sum.inl w₀) (Sum.inr w₀)
    have hfalse := walk_sum_sup_edge_side_eq G (Sum.inl u₀) (Sum.inl u₁) rfl w
    simp at hfalse
  · have h := minEigenvalue_sum_sup_edge G ε S u₀ v₁
    exact ⟨h.1, h.2.trans (minEigenvalue_perturbedLaplacian_congr rfl ε (S.disjSum S))⟩
  · have h := minEigenvalue_sum_sup_edge G ε S u₁ v₀
    refine ⟨h.1, h.2.trans (minEigenvalue_perturbedLaplacian_congr ?_ ε (S.disjSum S))⟩
    rw [SimpleGraph.edge_comm]
  · obtain ⟨w⟩ := hconn (Sum.inl w₀) (Sum.inr w₀)
    have hfalse := walk_sum_sup_edge_side_eq G (Sum.inr v₀) (Sum.inr v₁) rfl w
    simp at hfalse

/-- For odd `n`, arbitrary `ε : ℝ`, and any pair of vertices `x y : Fin n ⊕ Fin n` such that
`(pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge x y` is connected, the single-center set
`pathOptimalCenters n 1` consists of the exact integer midpoint `p` satisfying
`2 * (p.1 + 1) = n + 1`, and both `pathGraph n ⊕g pathGraph n` and
`(pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge x y` have the same smallest perturbed Laplacian
eigenvalue as `pathGraph n`. -/
theorem minEigenvalue_pathGraph_sum_sup_edge_of_connected {n : ℕ} (hodd : Odd n) (ε : ℝ)
    (x y : Fin n ⊕ Fin n)
    [DecidableRel ((pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge x y).Adj]
    (hconn : ((pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge x y).Connected) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hodd.pos⟩⟩
    let _ : DecidableRel (pathGraph n ⊕g pathGraph n).Adj := Classical.decRel _
    (∃ p : Fin n, 2 * (p.1 + 1) = n + 1 ∧ pathOptimalCenters n 1 = {p}) ∧
      (isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)).minEigenvalue =
        (isHermitian_perturbedLaplacian (pathGraph n ⊕g pathGraph n) ε
          ((pathOptimalCenters n 1).disjSum (pathOptimalCenters n 1))).minEigenvalue ∧
      (isHermitian_perturbedLaplacian (pathGraph n) ε (pathOptimalCenters n 1)).minEigenvalue =
        (isHermitian_perturbedLaplacian
          ((pathGraph n ⊕g pathGraph n) ⊔ SimpleGraph.edge x y) ε
          ((pathOptimalCenters n 1).disjSum (pathOptimalCenters n 1))).minEigenvalue := by
  intro _ _
  refine ⟨⟨⟨(n - 1) / 2, by have := hodd.pos; omega⟩, ?_, pathOptimalCenters_one hodd.pos⟩,
    minEigenvalue_sum_sup_edge_of_connected (pathGraph n) ε (pathOptimalCenters n 1) x y hconn⟩
  obtain ⟨m, rfl⟩ := hodd; dsimp; omega

end BridgedDisjointUnion

end Papers.arxiv_2406_05512
