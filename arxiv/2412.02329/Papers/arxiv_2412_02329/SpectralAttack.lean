module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Azogagh, Zelma Aubin Birba, Josée
   Desharnais, Sébastien Gambs, Marc-Olivier Killijian, Nadia Tawbi, "GRAND : Graph
   Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329,
   https://arxiv.org/abs/2412.02329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02329.CoSquare
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Theory, Eckart–Young Theorem, Spectral Attack, and Metrics (`arXiv:2412.02329`)

This module formalizes Section 3.1, Section 3.3.2
(`\label{subsec:singular_val_decomp}` and Theorem 1, Eckart and Young), Section 4.2 (Algorithm 9,
`SpectralAttack`), Section 4.3 (Algorithm 10, `TargetedErrorForgetting`), and Section 5
(`RAE` and `CNE` evaluation metrics) of Azogagh et al., *"GRAND : Graph Reconstruction from
potential partial Adjacency and Neighborhood Data"* (`arXiv:2412.02329`).

## Main definitions

* `binarizeMatrix`, `restrictMatrix`, `spectralObjective`, `spectralAttackStep`, and
  `spectralAttack` (Algorithm 9, and the minimization objective on
  lines 803–816).
* `targetedErrorForgetting` (Algorithm 10).
* `relativeAbsoluteError` (`RAE`) and `commonNeighborsError` (`CNE`) (Section 5, lines 898–902).

## Main results

* `exists_orthogonal_eigendecomp_adjMatrix`: real symmetric eigendecomposition `M_G = U Λ Uᵀ`
  and squared eigendecomposition `G² = U Λ² Uᵀ` (Eq. 1 and Section 3.3.2).
* `exists_eigenbasis_sq_not_diagonalizing_adjMatrix` and
  `orthogonal_diagonalizes_adjMatrix_of_simple_sq_spectrum`: sharp analysis of when an orthogonal
  eigenbasis of `G²` also diagonalizes `G` (Section 3.3.2, lines 395–399).
* `eckart_young_frobenius_norm_adjMatrix` and `eckart_young_symmetric_frobenius`: **Theorem 1**
  (Eckart–Young in Frobenius norm, both directly via
  `PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart.eckart_young_frobenius_norm` and in
  the exact symmetric outer-product form `∑_{i=1}^k σ_i u_i u_iᵀ` ordered by decreasing `|σ_i|`).
* `counterexample_eckart_young_algebraic_eigenvalue_order`: disproof of literal line 404
  (ordering by algebraic eigenvalue instead of magnitude `|σ_i|`) on the connected path `P₃`
  at `k = 2`.
* `spectralAttackStep_objective_eq_min` and `spectralAttack_binary`: greedy step optimality and
  binary output guarantee for Algorithm 9.
* `exists_neighborhood_mismatch_of_commonNeighborsMatrix_ne`,
  `targetedErrorForgetting_exact_eq`, `targetedErrorForgetting_consistent_on_mismatch`, and
  `targetedErrorForgetting_incompleteness_witness`: theoretical justification and co-square
  incompleteness witness for Algorithm 10 (Section 4.3, lines 825–827).
* `relativeAbsoluteError_eq_zero_iff`, `commonNeighborsError_eq_zero_iff`, and
  `cne_cycle6_twoTriangles_zero_rae_pos`: exact characterizations `RAE = 0 ↔ Ghat = G` and
  `CNE = 0 ↔ AreCoSquare G Ghat` for nonempty graphs.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_02329

section SpectralDecomposition

/-- Real adjacency matrices are Hermitian (symmetric). -/
theorem isHermitian_adjMatrix_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

private theorem unitary_transpose_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) : (U : Matrix V V ℝ)ᵀ * (U : Matrix V V ℝ) = 1 := by
  have h : star (U : Matrix V V ℝ) * (U : Matrix V V ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.prop
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem unitary_mul_transpose_self {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) : (U : Matrix V V ℝ) * (U : Matrix V V ℝ)ᵀ = 1 := by
  have h : (U : Matrix V V ℝ) * star (U : Matrix V V ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.prop
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem spectral_theorem_real {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_def] using h

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Equation (1) & Section 3.3.2** (`\label{eq:eigen-decomp}`, lines 249 and 391–399):
every finite simple graph's real adjacency matrix admits an orthogonal eigendecomposition
`M_G = U * diagonal σ * Uᵀ`, and the same orthogonal matrix simultaneously diagonalizes the
common neighbors matrix `G² = U * diagonal (σ ^ 2) * Uᵀ`. -/
theorem exists_orthogonal_eigendecomp_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (U : Matrix.unitaryGroup V ℝ) (σ : V → ℝ),
      G.adjMatrix ℝ =
        (U : Matrix V V ℝ) * Matrix.diagonal σ * (U : Matrix V V ℝ)ᵀ ∧
      G.adjMatrix ℝ * G.adjMatrix ℝ =
        (U : Matrix V V ℝ) * Matrix.diagonal (fun i ↦ σ i ^ 2) * (U : Matrix V V ℝ)ᵀ := by
  have hH : (G.adjMatrix ℝ).IsHermitian := isHermitian_adjMatrix_real G
  let Um : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : G.adjMatrix ℝ = Um * D * Umᵀ := spectral_theorem_real hH
  have hUtU : Umᵀ * Um = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, hspec, ?_⟩
  calc G.adjMatrix ℝ * G.adjMatrix ℝ
      = (Um * D * Umᵀ) * (Um * D * Umᵀ) := by rw [hspec]
    _ = Um * D * (Umᵀ * Um) * D * Umᵀ := by simp only [Matrix.mul_assoc]
    _ = Um * (D * D) * Umᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Um * Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 2) * Umᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2
        congr 1
        ext i
        exact (sq (hH.eigenvalues i)).symm

/-- Subtlety in Section 3.3.2 (lines 395–399): when `G²` has repeated eigenvalues, an arbitrary
orthogonal eigenbasis `U` of `G²` need **not** diagonalize `G`. For `K₂`, `U = I₂` is orthogonal
and satisfies `A_{K₂}² = U * diagonal ![1, 1] * Uᵀ`, yet no diagonal matrix `Σ` satisfies
`A_{K₂} = U * Σ * Uᵀ`. -/
theorem exists_eigenbasis_sq_not_diagonalizing_adjMatrix :
    let G : SimpleGraph (Fin 2) := ⊤
    let U : Matrix.unitaryGroup (Fin 2) ℝ := 1
    G.adjMatrix ℝ * G.adjMatrix ℝ =
      (U : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, 1] * (U : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
    ¬ ∃ σ : Fin 2 → ℝ,
      G.adjMatrix ℝ =
        (U : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal σ * (U : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  intro G U
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · rintro ⟨σ, hσ⟩
    have h01 := congrFun (congrFun hσ 0) 1
    simp [G, U] at h01

/-- Sharp converse for Section 3.3.2 (lines 395–399): whenever `G²` has **simple** (distinct)
eigenvalues `λ_1, …, λ_n`, every orthogonal eigenbasis `U` of `G²` automatically diagonalizes
`G` as `G = U * diagonal (fun i ↦ s i * √(λ i)) * Uᵀ` for some sign assignment `s i ∈ {1, -1}`. -/
theorem orthogonal_diagonalizes_adjMatrix_of_simple_sq_spectrum
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Matrix.unitaryGroup V ℝ) (lam : V → ℝ) (hinj : Function.Injective lam)
    (hsq : G.adjMatrix ℝ * G.adjMatrix ℝ =
      (U : Matrix V V ℝ) * Matrix.diagonal lam * (U : Matrix V V ℝ)ᵀ) :
    (∀ i, 0 ≤ lam i) ∧
    ∃ s : V → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      G.adjMatrix ℝ =
        (U : Matrix V V ℝ) * Matrix.diagonal (fun i ↦ s i * Real.sqrt (lam i)) *
          (U : Matrix V V ℝ)ᵀ := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let Um : Matrix V V ℝ := (U : Matrix V V ℝ)
  have hUtU : Umᵀ * Um = 1 := unitary_transpose_mul_self U
  have hUUt : Um * Umᵀ = 1 := unitary_mul_transpose_self U
  let B : Matrix V V ℝ := Umᵀ * A * Um
  have hB_sq : B * B = Matrix.diagonal lam := by
    calc B * B
        = Umᵀ * A * (Um * Umᵀ) * A * Um := by simp only [B, Matrix.mul_assoc]
      _ = Umᵀ * (A * A) * Um := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Umᵀ * Um) * Matrix.diagonal lam * (Umᵀ * Um) := by
          change Umᵀ * (G.adjMatrix ℝ * G.adjMatrix ℝ) * Um = _
          rw [hsq]
          simp only [Um, Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hcomm : B * Matrix.diagonal lam = Matrix.diagonal lam * B := by
    calc B * Matrix.diagonal lam
        = B * (B * B) := by rw [hB_sq]
      _ = (B * B) * B := (Matrix.mul_assoc B B B).symm
      _ = Matrix.diagonal lam * B := by rw [hB_sq]
  let b : V → ℝ := fun i ↦ B i i
  have hdiag : B = Matrix.diagonal b := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [b]
    · simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
      have hentry := congrFun (congrFun hcomm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hinj h).symm
      have hzero : (lam j - lam i) * B i j = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left hne
  have hBii_sq : ∀ i, b i ^ 2 = lam i := by
    intro i
    have hdiag_sq : Matrix.diagonal (fun k ↦ b k ^ 2) = Matrix.diagonal lam := by
      calc Matrix.diagonal (fun k ↦ b k ^ 2)
          = Matrix.diagonal (fun k ↦ b k * b k) := by
            congr 1; ext k; exact sq (b k)
        _ = Matrix.diagonal b * Matrix.diagonal b := (Matrix.diagonal_mul_diagonal b b).symm
        _ = B * B := by rw [← hdiag]
        _ = Matrix.diagonal lam := hB_sq
    have hi := congrFun (congrFun hdiag_sq i) i
    simpa [Matrix.diagonal_apply] using hi
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ by rw [← hBii_sq i]; exact sq_nonneg _
  let s : V → ℝ := fun i ↦ if 0 ≤ b i then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by
    dsimp only [s]; split_ifs <;> simp
  have hB_eq : B = Matrix.diagonal fun i ↦ s i * Real.sqrt (lam i) := by
    rw [hdiag]
    congr 1
    ext i
    rw [← hBii_sq i, Real.sqrt_sq_eq_abs]
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  refine ⟨hlam_nn, s, hs, ?_⟩
  calc A = (Um * Umᵀ) * A * (Um * Umᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = Um * B * Umᵀ := by simp only [B, Matrix.mul_assoc]
    _ = Um * Matrix.diagonal (fun i ↦ s i * Real.sqrt (lam i)) * Umᵀ := by rw [hB_eq]

end SpectralDecomposition

section EckartYoung

/-- Direct specialization of **Theorem 1** (Eckart–Young in Frobenius norm, Section 3.3.2,
lines 401–405) to graph adjacency matrices, recalling
`PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart.eckart_young_frobenius_norm`. -/
theorem eckart_young_frobenius_norm_adjMatrix {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    IsLeast
      { t : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ k ∧ t = ‖G.adjMatrix ℝ - B‖ }
      √(∑ i : Fin (min n n), if k ≤ (i : ℕ) then
        Matrix.OrderedSVD.singVal (G.adjMatrix ℝ) i ^ 2 else 0) :=
  Matrix.OrderedSVD.eckart_young_frobenius_norm (G.adjMatrix ℝ) k

/-- Helper: squared Frobenius norm of a real matrix equals `trace (Mᵀ * M)`. -/
private theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact sq (M i j)

/-- **Theorem 1** (Eckart and Young, symmetric outer-product form, Section 3.3.2, lines 401–405,
with magnitude ordering `|σ_1| ≥ … ≥ |σ_n|`):
every real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` (in particular any graph adjacency
matrix `G.adjMatrix ℝ`) admits an orthonormal eigenbasis `u_1, …, u_n` (columns of an orthogonal
matrix `U`) with eigenvalues `σ_1, …, σ_n` ordered by decreasing **absolute value** `|σ_i|` such
that:
1. `A = ∑ i, σ_i • (u_i u_iᵀ)`;
2. the `i`-th singular value of `A` is `|σ_i|`;
3. for every `k : ℕ`, the rank-`≤ k` truncated spectral sum
   `A_k = ∑_{i < k} σ_i • (u_i u_iᵀ)` attains the exact minimum Frobenius approximation error
   `‖A - B‖_F` over all matrices `B` with `B.rank ≤ k`. -/
theorem eckart_young_symmetric_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℝ) (σ : Fin n → ℝ),
      Antitone (fun i ↦ |σ i|) ∧
      (A = ∑ i : Fin n, σ i • Matrix.vecMulVec
        (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)
        (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)) ∧
      (∀ i : Fin (min n n),
        Matrix.OrderedSVD.singVal A i = |σ (Fin.cast (min_self n) i)|) ∧
      ∀ k : ℕ,
        let Ak : Matrix (Fin n) (Fin n) ℝ :=
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
            σ i • Matrix.vecMulVec
              (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)
              (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)
        Ak.rank ≤ k ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - Ak‖ = √(∑ i : Fin n, if k ≤ (i : ℕ) then σ i ^ 2 else 0)) ∧
        (open scoped Matrix.Norms.Frobenius in
          IsLeast
            { t : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ k ∧ t = ‖A - B‖ }
            ‖A - Ak‖) := by
  let U₀ : Matrix.unitaryGroup (Fin n) ℝ := hA.eigenvectorUnitary
  let μ : Fin n → ℝ := hA.eigenvalues
  let p : Equiv.Perm (Fin n) := Tuple.sort fun i ↦ OrderDual.toDual |μ i|
  have hanti : Antitone fun i : Fin n ↦ |μ (p i)| := by
    intro a b hab
    exact Tuple.monotone_sort (fun i ↦ OrderDual.toDual |μ i|) hab
  let σ : Fin n → ℝ := fun i ↦ μ (p i)
  let Pmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = p j then 1 else 0
  have hP_unit : Pmat ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Pmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (p.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro b _ hb
      have hne : i ≠ p b := fun h ↦ hb (p.injective (by simpa using h.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Punit : Matrix.unitaryGroup (Fin n) ℝ := ⟨Pmat, hP_unit⟩
  let U : Matrix.unitaryGroup (Fin n) ℝ := U₀ * Punit
  have hU_entry : ∀ r i : Fin n,
      (U : Matrix (Fin n) (Fin n) ℝ) r i = (U₀ : Matrix (Fin n) (Fin n) ℝ) r (p i) := by
    intro r i
    change ((U₀ : Matrix (Fin n) (Fin n) ℝ) * Pmat) r i = _
    simp only [Pmat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hA_diag : A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have hspec : A = (U₀ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal μ *
        (U₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ := spectral_theorem_real hA
    rw [hspec]
    ext r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hU_entry, σ]
    exact (Equiv.sum_comp p fun j ↦
      (U₀ : Matrix (Fin n) (Fin n) ℝ) r j * μ j * (U₀ : Matrix (Fin n) (Fin n) ℝ) c j).symm
  have houter : ∀ d : Fin n → ℝ,
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      ∑ i : Fin n, d i • Matrix.vecMulVec
        (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)
        (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i) := by
    intro d
    ext r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hA_outer : A = ∑ i : Fin n, σ i • Matrix.vecMulVec
      (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i)
      (fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r i) := by
    rw [hA_diag, houter]
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ if 0 ≤ σ i then (1 : ℝ) else -1
  have hS_unit : S ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply, ↓reduceIte]
      split_ifs <;> norm_num
    · simp [S, Matrix.diagonal_transpose, h]
  let V : Matrix.unitaryGroup (Fin n) ℝ := U * ⟨S, hS_unit⟩
  have hD_eq : Matrix.diagonal σ =
      Matrix.OrderedSVD.rectDiag n n (fun i ↦ |σ (Fin.cast (min_self n) i)|) * S := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hdiag_i : Matrix.OrderedSVD.rectDiag n n
          (fun k ↦ |σ (Fin.cast (min_self n) k)|) i i = |σ i| := by
        rw [Matrix.OrderedSVD.rectDiag_apply_of_eq _ _ _ rfl]
        rfl
      simp only [S, Matrix.mul_diagonal, Matrix.diagonal_apply, ↓reduceIte, hdiag_i]
      split_ifs with hs
      · rw [mul_one, abs_of_nonneg hs]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hs), neg_neg]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [S, Matrix.mul_diagonal, hij, hne]
  have hSVD : A = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.OrderedSVD.rectDiag n n (fun i ↦ |σ (Fin.cast (min_self n) i)|) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    have hVh : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ = S * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      change ((U : Matrix (Fin n) (Fin n) ℝ) * S)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [S]
    rw [hA_diag, hVh, hD_eq]
    simp only [Matrix.mul_assoc]
  have hsing : Matrix.OrderedSVD.singVal A = fun i ↦ |σ (Fin.cast (min_self n) i)| :=
    Matrix.OrderedSVD.singVal_eq_of_svd_factorization A
      (fun i ↦ |σ (Fin.cast (min_self n) i)|)
      (fun _ ↦ abs_nonneg _)
      (fun a b hab ↦ hanti hab) U V hSVD
  refine ⟨U, σ, hanti, hA_outer, fun i ↦ congrFun hsing i, fun k ↦ ?_⟩
  intro Ak
  have hAk_diag : Ak = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then σ i else 0) *
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [houter]
    simp only [Ak]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hrank : Ak.rank ≤ k := by
    let dk : Fin (min n n) → ℝ := fun i ↦
      if (i : ℕ) < k then |σ (Fin.cast (min_self n) i)| else 0
    have hdk_nn : ∀ i, 0 ≤ dk i := fun i ↦ by
      dsimp only [dk]; split_ifs <;> positivity
    have hdk_anti : Antitone dk := by
      intro a b hab
      dsimp only [dk]
      split_ifs with hb ha ha
      · exact hanti hab
      · exact absurd (lt_of_le_of_lt (show (a : ℕ) ≤ (b : ℕ) from hab) hb) ha
      · exact abs_nonneg _
      · exact le_rfl
    have hDk_eq : Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then σ i else 0) =
        Matrix.OrderedSVD.rectDiag n n dk * S := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag_i : Matrix.OrderedSVD.rectDiag n n dk i i =
            if (i : ℕ) < k then |σ i| else 0 := by
          rw [Matrix.OrderedSVD.rectDiag_apply_of_eq _ _ _ rfl]
          rfl
        simp only [S, Matrix.mul_diagonal, Matrix.diagonal_apply, ↓reduceIte, hdiag_i]
        by_cases hi : (i : ℕ) < k
        · simp only [hi, ↓reduceIte]
          split_ifs with hs
          · rw [mul_one, abs_of_nonneg hs]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hs), neg_neg]
        · simp [hi]
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        simp [S, Matrix.mul_diagonal, hij, hne]
    have hAk_svd : Ak = (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.OrderedSVD.rectDiag n n dk * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
      have hVh : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ = S * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        change ((U : Matrix (Fin n) (Fin n) ℝ) * S)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [S]
      rw [hAk_diag, hVh, hDk_eq]
      simp only [Matrix.mul_assoc]
    have hsing_k : Matrix.OrderedSVD.singVal Ak = dk :=
      Matrix.OrderedSVD.singVal_eq_of_svd_factorization Ak dk hdk_nn hdk_anti U V hAk_svd
    rw [Matrix.OrderedSVD.rank_eq_card_pos_singVal]
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn (fun i : Fin (min n n) ↦ (i : ℕ))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    have hpos : 0 < Matrix.OrderedSVD.singVal Ak i := (Finset.mem_filter.mp hi).2
    rw [hsing_k] at hpos
    dsimp only [dk] at hpos
    by_contra hmem
    have hge : ¬ (i : ℕ) < k := by simpa [Finset.mem_range] using hmem
    simp [hge] at hpos
  have hdiff : A - Ak = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n ↦ if k ≤ (i : ℕ) then σ i else 0) *
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hA_diag, hAk_diag, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte]
      by_cases hk : (i : ℕ) < k
      · have hle : ¬ k ≤ (i : ℕ) := not_le.mpr hk
        simp [hk, hle]
      · have hle : k ≤ (i : ℕ) := le_of_not_gt hk
        simp [hk, hle]
    · simp [Matrix.sub_apply, hij]
  have hUtU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    unitary_transpose_mul_self U
  have hnorm_sq : open scoped Matrix.Norms.Frobenius in
      ‖A - Ak‖ ^ 2 = ∑ i : Fin n, if k ≤ (i : ℕ) then σ i ^ 2 else 0 := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hdiff]
    let Um : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i : Fin n ↦ if k ≤ (i : ℕ) then σ i else 0
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    have hprod : (Um * D * Umᵀ)ᵀ * (Um * D * Umᵀ) = Um * (D * D) * Umᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDT]
      calc Um * (D * Umᵀ) * (Um * D * Umᵀ)
          = Um * D * (Umᵀ * Um) * D * Umᵀ := by simp only [Matrix.mul_assoc]
        _ = Um * (D * D) * Umᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hnorm : open scoped Matrix.Norms.Frobenius in
      ‖A - Ak‖ = √(∑ i : Fin n, if k ≤ (i : ℕ) then σ i ^ 2 else 0) := by
    open scoped Matrix.Norms.Frobenius in
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have htail_eq :
      (∑ i : Fin (min n n), if k ≤ (i : ℕ) then Matrix.OrderedSVD.singVal A i ^ 2 else 0) =
      ∑ i : Fin n, if k ≤ (i : ℕ) then σ i ^ 2 else 0 := by
    refine Fintype.sum_equiv (finCongr (min_self n)) _ _ fun i ↦ ?_
    have hval : ((finCongr (min_self n) i : Fin n) : ℕ) = (i : ℕ) := rfl
    rw [hval, hsing]
    split_ifs <;> simp [sq_abs]
  refine ⟨hrank, hnorm, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  have hleast := Matrix.OrderedSVD.eckart_young_frobenius_norm A k
  rw [htail_eq, ← hnorm] at hleast
  exact hleast

/-- Helper: explicit entry values of `path3Graph.adjMatrix ℝ` by `Fin.val` matching. -/
private theorem path3_adjMatrix_real_val (i j : Fin 3) :
    path3Graph.adjMatrix ℝ i j =
      match i.val, j.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => (1 : ℝ)
      | _, _ => 0 := by
  simp only [SimpleGraph.adjMatrix_apply, path3Graph_adj_iff]
  fin_cases i <;> fin_cases j <;> simp

/-- Counterexample disproving the literal algebraic eigenvalue ordering stated in **Theorem 1**
(Section 3.3.2, line 404: "where `σ_i` is the `i`-th largest eigenvalue of `G`", instead of
ordering by singular value `|σ_i|`):
for the connected 3-vertex path `P₃` (`path3Graph`), the real adjacency matrix `A` has
eigenvalues `√2 > 0 > -√2` with orthonormal eigenvectors `u₀, u₁, u₂`. Keeping the `k = 2`
algebraically largest eigenvalues (`√2` and `0`) yields `A_alg2 = √2 • (u₀ u₀ᵀ)` with Frobenius
approximation error `‖A - A_alg2‖ = √2 > 0`, whereas `A` itself has `A.rank ≤ 2` and error
`‖A - A‖ = 0 < √2`. -/
theorem counterexample_eckart_young_algebraic_eigenvalue_order :
    let A : Matrix (Fin 3) (Fin 3) ℝ := path3Graph.adjMatrix ℝ
    let u₀ : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 1 / 2 | 1 => Real.sqrt 2 / 2 | _ => 1 / 2
    let u₁ : Fin 3 → ℝ :=
      fun i ↦ match i.val with | 0 => Real.sqrt 2 / 2 | 1 => 0 | _ => -Real.sqrt 2 / 2
    let u₂ : Fin 3 → ℝ :=
      fun i ↦ match i.val with | 0 => 1 / 2 | 1 => -Real.sqrt 2 / 2 | _ => 1 / 2
    let A_alg2 : Matrix (Fin 3) (Fin 3) ℝ :=
      Real.sqrt 2 • Matrix.vecMulVec u₀ u₀ + (0 : ℝ) • Matrix.vecMulVec u₁ u₁
    A *ᵥ u₀ = Real.sqrt 2 • u₀ ∧
    A *ᵥ u₁ = (0 : ℝ) • u₁ ∧
    A *ᵥ u₂ = (-Real.sqrt 2) • u₂ ∧
    (u₀ ⬝ᵥ u₀ = 1 ∧ u₁ ⬝ᵥ u₁ = 1 ∧ u₂ ⬝ᵥ u₂ = 1 ∧
      u₀ ⬝ᵥ u₁ = 0 ∧ u₀ ⬝ᵥ u₂ = 0 ∧ u₁ ⬝ᵥ u₂ = 0) ∧
    (Real.sqrt 2 > 0 ∧ (0 : ℝ) > -Real.sqrt 2) ∧
    A.rank ≤ 2 ∧
    (open scoped Matrix.Norms.Frobenius in ‖A - A‖ < ‖A - A_alg2‖) := by
  intro A u₀ u₁ u₂ A_alg2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hA_eq : A = Real.sqrt 2 • Matrix.vecMulVec u₀ u₀ +
      (-Real.sqrt 2) • Matrix.vecMulVec u₂ u₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, u₀, u₂, path3_adjMatrix_real_val, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul] <;>
      nlinarith [hs2]
  have hdiff : A - A_alg2 = (-Real.sqrt 2) • Matrix.vecMulVec u₂ u₂ := by
    rw [hA_eq]
    simp only [A_alg2, zero_smul, add_zero, add_sub_cancel_left]
  have hrank : A.rank ≤ 2 := by
    classical
    let s : Finset (Fin 3 → ℝ) := {u₀, u₂}
    have hcol : LinearMap.range (Matrix.mulVecLin A) ≤ Submodule.span ℝ (s : Set (Fin 3 → ℝ)) := by
      rintro y ⟨x, rfl⟩
      have hy : Matrix.mulVecLin A x =
          (Real.sqrt 2 * (u₀ ⬝ᵥ x)) • u₀ + ((-Real.sqrt 2) * (u₂ ⬝ᵥ x)) • u₂ := by
        rw [hA_eq]
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hy]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
    have h1 : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) ≤
        Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin 3 → ℝ))) := Submodule.finrank_mono hcol
    have h2 : Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin 3 → ℝ))) ≤ s.card := by
      simpa [Fintype.card_coe] using finrank_span_le_card (s : Set (Fin 3 → ℝ))
    exact le_trans (le_trans h1 h2) Finset.card_le_two
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hs2_pos, by linarith⟩, hrank, ?_⟩
  · ext i
    fin_cases i <;>
      simp only [A, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, path3_adjMatrix_real_val,
        Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      nlinarith [hs2]
  · ext i
    fin_cases i <;>
      simp only [A, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, path3_adjMatrix_real_val,
        Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      ring
  · ext i
    fin_cases i <;>
      simp only [A, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, path3_adjMatrix_real_val,
        Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      nlinarith [hs2]
  · simp only [u₀, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hs2]
  · simp only [u₁, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hs2]
  · simp only [u₂, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hs2]
  · simp only [u₀, u₁, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · simp only [u₀, u₂, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hs2]
  · simp only [u₁, u₂, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · open scoped Matrix.Norms.Frobenius in
    rw [sub_self, norm_zero, hdiff, norm_pos_iff]
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, smul_eq_mul,
      u₂, Fin.val_zero] at h00
    linarith

end EckartYoung

section SpectralAttackAlgorithm

/-- Entrywise binarization `BM(i, j) = 1` if `M(i, j) > t`, else `0` (Section 4.2, lines
809–815). -/
@[expose] noncomputable def binarizeMatrix {V : Type*} (t : ℝ) (M : Matrix V V ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if t < M i j then 1 else 0

/-- Every entry of `binarizeMatrix t M` is either `0` or `1`. -/
theorem binarizeMatrix_mem_zero_one {V : Type*} (t : ℝ) (M : Matrix V V ℝ) (i j : V) :
    binarizeMatrix t M i j = 0 ∨ binarizeMatrix t M i j = 1 := by
  classical
  simp only [binarizeMatrix, Matrix.of_apply]
  split_ifs <;> simp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restriction of a matrix `M` to an index set `E ⊆ V × V` (zeroing entries outside `E`,
Section 4.2, line 819). -/
@[expose] def restrictMatrix (E : Finset (V × V)) (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ E then M i j else 0

/-- Joint Frobenius objective minimized at each sign-selection step of **Algorithm 9**
(`SpectralAttack`, lines 762–763 and 803–805):
`α ‖M - B_t(M)‖_F + β ‖M|_{E⋆} - G⋆|_{E⋆}‖_F`. -/
@[expose] noncomputable def spectralObjective (α β t : ℝ) (Gstar : PartialGraph V)
    (M : Matrix V V ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  α * ‖M - binarizeMatrix t M‖ +
    β * ‖restrictMatrix Gstar.knownEntries M -
      restrictMatrix Gstar.knownEntries Gstar.toRealMatrix‖

/-- `spectralObjective` is nonnegative whenever `0 ≤ α` and `0 ≤ β`. -/
theorem spectralObjective_nonneg {α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (Gstar : PartialGraph V) (M : Matrix V V ℝ) :
    0 ≤ spectralObjective α β t Gstar M := by
  open scoped Matrix.Norms.Frobenius in
  unfold spectralObjective
  exact add_nonneg (mul_nonneg hα (norm_nonneg _)) (mul_nonneg hβ (norm_nonneg _))

/-- One greedy sign-selection step of **Algorithm 9** (`SpectralAttack`, lines 760–768):
given current accumulator `M`, singular value `s = √(Λ(i, i))`, left/right singular vectors `u, v`,
chooses between `M + s • (u vᵀ)` and `M - s • (u vᵀ)` to minimize `spectralObjective`. -/
@[expose] noncomputable def spectralAttackStep (α β t : ℝ) (Gstar : PartialGraph V)
    (M : Matrix V V ℝ) (u v : V → ℝ) (s : ℝ) : Matrix V V ℝ := by
  classical
  let Mplus := M + s • Matrix.vecMulVec u v
  let Mminus := M - s • Matrix.vecMulVec u v
  exact if spectralObjective α β t Gstar Mplus < spectralObjective α β t Gstar Mminus then Mplus
    else Mminus

/-- Each step of `SpectralAttack` achieves the exact minimum of `spectralObjective` over both
sign choices `s ∈ {+, -}` (Section 4.2, Eq. lines 803–805). -/
theorem spectralAttackStep_objective_eq_min (α β t : ℝ) (Gstar : PartialGraph V)
    (M : Matrix V V ℝ) (u v : V → ℝ) (s : ℝ) :
    spectralObjective α β t Gstar (spectralAttackStep α β t Gstar M u v s) =
      min (spectralObjective α β t Gstar (M + s • Matrix.vecMulVec u v))
          (spectralObjective α β t Gstar (M - s • Matrix.vecMulVec u v)) := by
  classical
  simp only [spectralAttackStep]
  split_ifs with h
  · exact (min_eq_left (le_of_lt h)).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

/-- **Algorithm 9** (`SpectralAttack`, lines 750–773):
iteratively chooses signs for `√(Λ(i, i))` for `i = 0, …, n - 1` starting from `M₀ = 0`, and
returns the thresholded binary matrix `B_t(M_n)`. -/
@[expose] noncomputable def spectralAttack {n : ℕ} (Gstar : PartialGraph (Fin n))
    (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (Vmat : Matrix (Fin n) (Fin n) ℝ)
    (α β t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Mfinal := Fin.foldl n
    (fun acc i ↦ spectralAttackStep α β t Gstar acc
      (fun r ↦ U r i) (fun c ↦ Vmat c i) (Real.sqrt (lam i)))
    (0 : Matrix (Fin n) (Fin n) ℝ)
  binarizeMatrix t Mfinal

/-- Every entry output by Algorithm 9 (`spectralAttack`) is binary (`0` or `1`). -/
theorem spectralAttack_binary {n : ℕ} (Gstar : PartialGraph (Fin n))
    (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (Vmat : Matrix (Fin n) (Fin n) ℝ)
    (α β t : ℝ) (i j : Fin n) :
    spectralAttack Gstar U lam Vmat α β t i j = 0 ∨
    spectralAttack Gstar U lam Vmat α β t i j = 1 :=
  binarizeMatrix_mem_zero_one t _ i j

end SpectralAttackAlgorithm

section TargetedErrorForgetting

variable {V : Type*} [Fintype V]

/-- **Algorithm 10** (`TargetedErrorForgetting`, lines 776–798):
given a spectrally reconstructed graph `Ghat`, the trusted topological partial graph `Gt`, and
the true common neighbors matrix `M`, rolls back the neighborhoods of every vertex participating
in a common-neighbor mismatch `M(u, v) ≠ Ghat²(u, v)` to `Gt` (retaining `Ghat` elsewhere). -/
@[expose] def targetedErrorForgetting (Ghat : SimpleGraph V) [DecidableRel Ghat.Adj]
    (Gt : PartialGraph V) (M : Matrix V V ℕ) : PartialGraph V where
  entry u v :=
    if (∃ x : V, M u x ≠ commonNeighborsMatrix Ghat u x) ∨
       (∃ x : V, M v x ≠ commonNeighborsMatrix Ghat v x) then
      Gt.entry u v
    else if Ghat.Adj u v then .present
    else .absent
  symm u v := by
    by_cases h : (∃ x : V, M u x ≠ commonNeighborsMatrix Ghat u x) ∨
        (∃ x : V, M v x ≠ commonNeighborsMatrix Ghat v x)
    · have h' : (∃ x : V, M v x ≠ commonNeighborsMatrix Ghat v x) ∨
          (∃ x : V, M u x ≠ commonNeighborsMatrix Ghat u x) := h.symm
      simp only [h, h', ↓reduceIte, Gt.symm u v]
    · have h' : ¬ ((∃ x : V, M v x ≠ commonNeighborsMatrix Ghat v x) ∨
          (∃ x : V, M u x ≠ commonNeighborsMatrix Ghat u x)) := fun hs ↦ h hs.symm
      simp only [h, h', ↓reduceIte, SimpleGraph.adj_comm]
  loopless u := by
    split_ifs with h1 h2
    · exact Gt.loopless u
    · exact absurd h2 (Ghat.loopless.irrefl u)
    · rfl

/-- Core justification of **Targeted Error Forgetting** (Section 4.3, line 825):
if two vertices `u, v` do not have the right number of common neighbors in `Ghat`
(`Ghat²(u, v) ≠ G²(u, v)`), then there must be an error in the neighborhood of `u`, in the
neighborhood of `v`, or both. -/
theorem exists_neighborhood_mismatch_of_commonNeighborsMatrix_ne
    (G Ghat : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Ghat.Adj] {u v : V}
    (hne : commonNeighborsMatrix Ghat u v ≠ commonNeighborsMatrix G u v) :
    Ghat.neighborFinset u ≠ G.neighborFinset u ∨ Ghat.neighborFinset v ≠ G.neighborFinset v := by
  classical
  by_contra hboth
  push Not at hboth
  apply hne
  rw [commonNeighborsMatrix_apply, commonNeighborsMatrix_apply, hboth.1, hboth.2]

/-- If `Ghat` matches `G` exactly (zero spectral error), `targetedErrorForgetting` leaves `G`
completely intact. -/
theorem targetedErrorForgetting_exact_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (Gt : PartialGraph V) :
    (targetedErrorForgetting G Gt (commonNeighborsMatrix G)).IsComplete ∧
    (targetedErrorForgetting G Gt (commonNeighborsMatrix G)).knownGraph = G := by
  constructor
  · rw [PartialGraph.isComplete_iff]
    intro u v
    simp only [targetedErrorForgetting, ne_eq, not_true_eq_false, exists_false, or_self,
      ↓reduceIte]
    split_ifs <;> decide
  · ext u v
    rw [PartialGraph.knownGraph_adj_iff]
    simp only [targetedErrorForgetting, ne_eq, not_true_eq_false, exists_false, or_self,
      ↓reduceIte]
    split_ifs with hadj <;> simp [hadj]

/-- Every entry rolled back by `targetedErrorForgetting` on a vertex with a detected
common-neighbor mismatch inherits soundness from `Gt`. -/
theorem targetedErrorForgetting_consistent_on_mismatch
    {G Ghat : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Ghat.Adj]
    {Gt : PartialGraph V} (hGt : Gt.Consistent G) {u v w : V}
    (hmis : commonNeighborsMatrix G u v ≠ commonNeighborsMatrix Ghat u v) :
    ((targetedErrorForgetting Ghat Gt (commonNeighborsMatrix G)).entry u w = .present →
      G.Adj u w) ∧
    ((targetedErrorForgetting Ghat Gt (commonNeighborsMatrix G)).entry u w = .absent →
      ¬ G.Adj u w) := by
  have hex : (∃ x : V, commonNeighborsMatrix G u x ≠ commonNeighborsMatrix Ghat u x) ∨
      (∃ x : V, commonNeighborsMatrix G w x ≠ commonNeighborsMatrix Ghat w x) :=
    Or.inl ⟨v, hmis⟩
  simp only [targetedErrorForgetting, hex, ↓reduceIte]
  exact ⟨fun hp ↦ hGt.adj_of_present hp, fun ha ↦ hGt.not_adj_of_absent ha⟩

/-- Incompleteness witness for Targeted Error Forgetting (Section 4.3, line 827):
because `C₆` and `K₃ ⊔ K₃` are distinct co-square graphs, `targetedErrorForgetting` detects zero
common-neighbor mismatches on `Ghat = K₃ ⊔ K₃` against `C₆²` and retains `K₃ ⊔ K₃ ≠ C₆`. -/
theorem targetedErrorForgetting_incompleteness_witness (Gt : PartialGraph (Fin 6)) :
    (targetedErrorForgetting twoTrianglesGraph Gt
      (commonNeighborsMatrix cycle6Graph)).knownGraph = twoTrianglesGraph ∧
    twoTrianglesGraph ≠ cycle6Graph := by
  have hcosq : commonNeighborsMatrix cycle6Graph = commonNeighborsMatrix twoTrianglesGraph :=
    (areCoSquare_iff cycle6Graph twoTrianglesGraph).mp areCoSquare_cycle6_twoTriangles
  refine ⟨?_, ?_⟩
  · rw [hcosq]
    exact (targetedErrorForgetting_exact_eq twoTrianglesGraph Gt).2
  · intro h
    exact isEmpty_iso_cycle6_twoTriangles.false (h ▸ SimpleGraph.Iso.refl)

end TargetedErrorForgetting

section EvaluationMetrics

variable {V : Type*} [Fintype V]

/-- **Relative Absolute Error** (`RAE`, Section 5, line 899):
`‖A_G - A_Ghat‖_F / ‖A_G‖_F`. -/
@[expose] noncomputable def relativeAbsoluteError (G Ghat : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖G.adjMatrix ℝ - Ghat.adjMatrix ℝ‖ / ‖G.adjMatrix ℝ‖

/-- **Common Neighbors Error** (`CNE`, Section 5, line 901):
`‖A_G² - A_Ghat²‖_F / ‖A_G²‖_F`. -/
@[expose] noncomputable def commonNeighborsError (G Ghat : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖G.adjMatrix ℝ * G.adjMatrix ℝ - Ghat.adjMatrix ℝ * Ghat.adjMatrix ℝ‖ /
    ‖G.adjMatrix ℝ * G.adjMatrix ℝ‖

/-- `RAE` is always nonnegative. -/
theorem relativeAbsoluteError_nonneg (G Ghat : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] :
    0 ≤ relativeAbsoluteError G Ghat := by
  open scoped Matrix.Norms.Frobenius in
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `CNE` is always nonnegative. -/
theorem commonNeighborsError_nonneg (G Ghat : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] :
    0 ≤ commonNeighborsError G Ghat := by
  open scoped Matrix.Norms.Frobenius in
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Helper: a graph with at least one edge (`G ≠ ⊥`) has nonzero real adjacency matrix and
nonzero squared adjacency matrix. -/
private theorem adjMatrix_ne_zero_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    G.adjMatrix ℝ ≠ 0 ∧ G.adjMatrix ℝ * G.adjMatrix ℝ ≠ 0 := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    apply hG
    ext u v
    simp [hnone u v]
  obtain ⟨u, v, huv⟩ := hex
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congrFun (congrFun h0 u) v
    simp [SimpleGraph.adjMatrix_apply, huv] at h
  · have h := congrFun (congrFun h0 u) u
    rw [SimpleGraph.adjMatrix_mul_self_apply_self] at h
    have hdeg : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hcast : (G.degree u : ℝ) = 0 := by simpa using h
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg)) hcast

/-- For any nonempty graph `G ≠ ⊥`, `RAE(G, Ghat) = 0` if and only if `Ghat = G` (Section 5,
lines 898–899). -/
theorem relativeAbsoluteError_eq_zero_iff {G Ghat : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] (hG : G ≠ ⊥) :
    relativeAbsoluteError G Ghat = 0 ↔ Ghat = G := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm_ne : ‖G.adjMatrix ℝ‖ ≠ 0 := norm_ne_zero_iff.mpr (adjMatrix_ne_zero_of_ne_bot hG).1
  rw [relativeAbsoluteError, div_eq_zero_iff]
  simp only [hnorm_ne, or_false, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    ext u v
    have huv := congrFun (congrFun h u) v
    simp only [SimpleGraph.adjMatrix_apply] at huv
    by_cases h1 : G.Adj u v <;> by_cases h2 : Ghat.Adj u v <;> simp_all
  · intro h
    subst h
    ext u v
    simp [SimpleGraph.adjMatrix_apply]

/-- For any nonempty graph `G ≠ ⊥`, `CNE(G, Ghat) = 0` if and only if `G` and `Ghat` are
**co-square** (Section 5, lines 900–902 and 948). -/
theorem commonNeighborsError_eq_zero_iff {G Ghat : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Ghat.Adj] (hG : G ≠ ⊥) :
    commonNeighborsError G Ghat = 0 ↔ AreCoSquare G Ghat := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm_ne : ‖G.adjMatrix ℝ * G.adjMatrix ℝ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (adjMatrix_ne_zero_of_ne_bot hG).2
  rw [commonNeighborsError, div_eq_zero_iff]
  simp only [hnorm_ne, or_false, norm_eq_zero, sub_eq_zero]
  exact (areCoSquare_iff_real_adjMatrix_sq G Ghat).symm

/-- Concrete illustration of why GRAND introduces `CNE` alongside `RAE` (Section 5, lines 900
and 948): for the Figure 3 co-square pair `(C₆, K₃ ⊔ K₃)`, `CNE = 0` while `RAE > 0`. -/
theorem cne_cycle6_twoTriangles_zero_rae_pos :
    commonNeighborsError cycle6Graph twoTrianglesGraph = 0 ∧
    0 < relativeAbsoluteError cycle6Graph twoTrianglesGraph := by
  have hne_bot : cycle6Graph ≠ ⊥ := by
    intro h
    have hadj : cycle6Graph.Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  refine ⟨(commonNeighborsError_eq_zero_iff hne_bot).mpr areCoSquare_cycle6_twoTriangles, ?_⟩
  have hnn := relativeAbsoluteError_nonneg cycle6Graph twoTrianglesGraph
  have hne : relativeAbsoluteError cycle6Graph twoTrianglesGraph ≠ 0 := by
    intro h0
    have heq := (relativeAbsoluteError_eq_zero_iff hne_bot).mp h0
    exact isEmpty_iso_cycle6_twoTriangles.false (heq ▸ SimpleGraph.Iso.refl)
  exact lt_of_le_of_ne hnn hne.symm

end EvaluationMetrics

end Papers.arxiv_2412_02329
