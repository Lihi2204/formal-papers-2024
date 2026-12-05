module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov and U. A. Rozikov,
   "A many-loci system with evolution characterized by uncountable linear operators",
   arXiv:2409.19687 (v1), https://arxiv.org/abs/2409.19687v1. Copyright (c) 2024 B. A. Omirov
   and U. A. Rozikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2409_19687.FiberLinearization

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Papers.arxiv_2409_19687.PerronFrobenius

/-!
# Fiber Partition, Stochastic Decomposition, and Three-Loci Symmetric Model

This module formalizes the invariant fiber partition, column-stochastic (left-stochastic) fiber
matrix structure, uncountable Markov-chain decomposition, and explicit three-loci (`m = 3`)
spectral and trajectory analysis from Section 2 of B. A. Omirov and U. A. Rozikov, *A many-loci
system with evolution characterized by uncountable linear operators* (`arXiv:2409.19687v1`).

When the interaction matrix `A : Matrix (Fin m) (Fin m) ℝ` has entries in `[0, 1]` and is
symmetric, each fiber matrix `fiberMatrix A c` for `c` in the standard `(m - 1)`-simplex is
column-stochastic (`fiberMatrix_mem_colStochastic`), its transpose is row-stochastic, and every
complex eigenvalue of `fiberMatrix A c` has modulus at most `1`. For `2 ≤ m`, the standard
`(2m - 1)`-simplex partitions into uncountably many pairwise disjoint, nonempty invariant fibers
`fiberSimplex c`, decomposing `manyLociOp A` into an uncountable family of Markov-chain linear
evolutions (`manyLociOp_markov_decomposition`). For the symmetric three-loci specialization
`exampleThreeMatrix a b`, we compute the closed-form `3 × 3` fiber matrix, factor its
characteristic polynomial, establish exact eigenvalue bounds on `(0, 1]` and `(0, 1)`, and prove
trajectory convergence whenever `c` has strictly positive coordinates.

## Main declarations

* Off-diagonal row-sum positivity and invariant fiber partition:
  `HasPosOffDiagRowSum`, `hasPosOffDiagRowSum_of_offDiag_pos`, `not_hasPosOffDiagRowSum_fin_one`,
  `disjoint_fiberSimplex`, `pairwise_disjoint_fiberSimplex`, `fiberSimplex_nonempty`,
  `fiberSimplex_nonempty_iff`, `existsUnique_mem_fiberSimplex`,
  `not_countable_stdSimplex_of_two_le`.
* Stochastic fiber matrices, spectral modulus bound, and Markov decomposition:
  `fiberMatrix_mem_colStochastic`, `transpose_fiberMatrix_mem_rowStochastic`,
  `norm_le_one_of_mem_spectrum_colStochastic`, `norm_le_one_of_mem_spectrum_fiberMatrix_of_isSymm`,
  `manyLociOp_markov_decomposition`.
* Three-loci symmetric specialization (`m = 3`), spectrum, and trajectory convergence:
  `exampleThreeMatrix`, `isSymm_exampleThreeMatrix`, `exampleThreeMatrix_entries_mem_Icc`,
  `hasPosOffDiagRowSum_exampleThreeMatrix`, `fiberMatrix_exampleThreeMatrix`,
  `fiberMatrix_exampleThreeMatrix_mem_colStochastic`, `charpoly_fiberMatrix_exampleThreeMatrix`,
  `charpoly_fiberMatrix_exampleThreeMatrix_of_mem_stdSimplex`, `exampleThree_eigenvalues_mem_Ico`,
  `exampleThree_eigenvalues_mem_Ioo`, `exists_exampleThree_eigenvalue_zero_on_Ioc`,
  `fiberMatrix_exampleThreeMatrix_pos`, `tendsto_pow_fiberMatrix_exampleThreeMatrix`.

## Source correspondence

* Section 2, off-diagonal row-sum condition `\label{c}` (lines 425–429):
  `HasPosOffDiagRowSum`, `hasPosOffDiagRowSum_of_offDiag_pos`, `not_hasPosOffDiagRowSum_fin_one`.
* Section 2, fiber partition `\label{ss}` and unique fiber assignment (lines 438–442, 522):
  `disjoint_fiberSimplex`, `pairwise_disjoint_fiberSimplex`, `fiberSimplex_nonempty`,
  `fiberSimplex_nonempty_iff`, `existsUnique_mem_fiberSimplex`,
  `not_countable_stdSimplex_of_two_le`.
* Section 2, left-stochasticity `\label{si}`, spectral modulus bound, and Markov decomposition
  corollary (lines 488–501):
  `fiberMatrix_mem_colStochastic`, `transpose_fiberMatrix_mem_rowStochastic`,
  `norm_le_one_of_mem_spectrum_colStochastic`, `norm_le_one_of_mem_spectrum_fiberMatrix_of_isSymm`,
  `manyLociOp_markov_decomposition`.
* Section 2, three-loci example `\label{m3}` (lines 506–520):
  `exampleThreeMatrix`, `fiberMatrix_exampleThreeMatrix`,
  `fiberMatrix_exampleThreeMatrix_mem_colStochastic`, `charpoly_fiberMatrix_exampleThreeMatrix`,
  `exampleThree_eigenvalues_mem_Ico`, `exampleThree_eigenvalues_mem_Ioo`,
  `exists_exampleThree_eigenvalue_zero_on_Ioc`, `fiberMatrix_exampleThreeMatrix_pos`,
  `tendsto_pow_fiberMatrix_exampleThreeMatrix`.

## Formalization Notes

* In Section 2, equation `\label{m3}` example (lines 506, 518–519), the text states that for any
  `a, b ∈ (0, 1]` and `\gamma ∈ [0, 1]` the subdominant eigenvalues `\lambda_2 = 1 - b` and
  `\lambda_3 = 1 - a + (a - b)\gamma` satisfy `0 < \lambda_2 < 1` and `0 < \lambda_3 < 1`. At the
  right endpoint `b = 1` (or `a = 1, \gamma = 0`), `\lambda_2 = 0` (respectively `\lambda_3 = 0`),
  so on `a, b ∈ (0, 1]` the sharp interval is `[0, 1)` (`exampleThree_eigenvalues_mem_Ico` and
  boundary witness `exists_exampleThree_eigenvalue_zero_on_Ioc`), while strict positivity
  `0 < \lambda_2, \lambda_3 < 1` holds for `a, b ∈ (0, 1)` (`exampleThree_eigenvalues_mem_Ioo`).
  Note that strict entrywise positivity of `B_c` and unique trajectory convergence
  (`fiberMatrix_exampleThreeMatrix_pos`, `tendsto_pow_fiberMatrix_exampleThreeMatrix`) hold across
  all `a, b ∈ (0, 1]` whenever `c` has strictly positive coordinates (`\forall i, 0 < c_i`,
  matching the interior reduction made explicit in lines 528–532).
-/

@[expose] public section

namespace Papers.arxiv_2409_19687

open Convexity Matrix Finset Filter Polynomial
open scoped Matrix Topology

/-! ### 1. Off-Diagonal Row-Sum Condition and Invariant Fiber Partition -/

section FiberPartition

/-- Off-diagonal row-sum positivity condition `\sum_{j \neq i} A i j > 0` for every locus
`i : Fin m`. -/
def HasPosOffDiagRowSum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i : Fin m, 0 < ∑ j ∈ univ.erase i, A i j

theorem hasPosOffDiagRowSum_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    HasPosOffDiagRowSum A = (∀ i : Fin m, 0 < ∑ j ∈ univ.erase i, A i j) := rfl

@[simp, grind =]
theorem hasPosOffDiagRowSum_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    HasPosOffDiagRowSum A ↔ ∀ i : Fin m, 0 < ∑ j ∈ univ.erase i, A i j := Iff.rfl

/-- For `2 ≤ m`, if every off-diagonal entry of `A` is strictly positive, then `A` satisfies
`HasPosOffDiagRowSum A`. -/
theorem hasPosOffDiagRowSum_of_offDiag_pos {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hpos : ∀ i j : Fin m, i ≠ j → 0 < A i j) :
    HasPosOffDiagRowSum A := by
  rw [hasPosOffDiagRowSum_iff]
  intro i
  have hne : (univ.erase i).Nonempty := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩⟩
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · refine ⟨⟨0, by omega⟩, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩⟩
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
  exact sum_pos (fun j hj ↦ hpos i j (mem_erase.mp hj).1.symm) hne

/-- For `m = 1`, no `1 × 1` matrix satisfies `HasPosOffDiagRowSum` since every off-diagonal index
set `univ.erase i` is empty. -/
theorem not_hasPosOffDiagRowSum_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ HasPosOffDiagRowSum A := by
  rw [hasPosOffDiagRowSum_iff]
  intro h
  have h0 := h 0
  have hempty : (univ.erase (0 : Fin 1)) = ∅ := by
    ext j
    fin_cases j
    simp
  rw [hempty, sum_empty] at h0
  exact lt_irrefl 0 h0

/-- Distinct locus-marginal vectors `c₁ ≠ c₂` define disjoint fibers `fiberSimplex c₁` and
`fiberSimplex c₂`. -/
theorem disjoint_fiberSimplex {m : ℕ} {c₁ c₂ : Fin m → ℝ} (hc : c₁ ≠ c₂) :
    Disjoint (fiberSimplex c₁) (fiberSimplex c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hc ((mem_fiberSimplex_iff.mp hx₁).2.symm.trans (mem_fiberSimplex_iff.mp hx₂).2)

/-- The family of fibers `c ↦ fiberSimplex c` is pairwise disjoint across all `c : Fin m → ℝ`. -/
theorem pairwise_disjoint_fiberSimplex (m : ℕ) :
    Pairwise fun c₁ c₂ : Fin m → ℝ ↦ Disjoint (fiberSimplex c₁) (fiberSimplex c₂) :=
  fun _ _ hne ↦ disjoint_fiberSimplex hne

/-- For every `c` in the standard `(m - 1)`-simplex, the fiber `fiberSimplex c` is nonempty. -/
theorem fiberSimplex_nonempty {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    (fiberSimplex c).Nonempty :=
  ⟨interleaveVec c c,
    (interleaveVec_mem_fiberSimplex_iff hc).mpr (self_mem_oddBox_of_mem_stdSimplex hc)⟩

/-- A fiber `fiberSimplex c` is nonempty if and only if `c` belongs to the standard
`(m - 1)`-simplex. -/
@[simp]
theorem fiberSimplex_nonempty_iff {m : ℕ} {c : Fin m → ℝ} :
    (fiberSimplex c).Nonempty ↔
      c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fiberSimplex_nonempty⟩
  obtain ⟨hxS, rfl⟩ := mem_fiberSimplex_iff.mp hx
  exact locusSum_mem_stdSimplex hxS

/-- Every initial state `t₀` in the standard `(2m - 1)`-simplex belongs to `fiberSimplex c` for a
unique marginal vector `c` in the standard `(m - 1)`-simplex (namely `c = locusSum t₀`). -/
theorem existsUnique_mem_fiberSimplex {m : ℕ} {t₀ : Fin (2 * m) → ℝ}
    (ht₀ : t₀ ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) :
    ∃! c : Fin m → ℝ,
      c ∈ (Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) ∧ t₀ ∈ fiberSimplex c := by
  refine ⟨locusSum t₀, ⟨locusSum_mem_stdSimplex ht₀, mem_fiberSimplex_iff.mpr ⟨ht₀, rfl⟩⟩, ?_⟩
  rintro c ⟨-, hc⟩
  exact (mem_fiberSimplex_iff.mp hc).2.symm

/-- For `2 ≤ m`, the standard `(m - 1)`-simplex is uncountable. -/
theorem not_countable_stdSimplex_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ Set.Countable (Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  let emb : ℝ → Fin m → ℝ :=
    fun t ↦ t • Pi.single i₀ (1 : ℝ) + (1 - t) • Pi.single i₁ (1 : ℝ)
  let proj : (Fin m → ℝ) → ℝ := fun c ↦ c i₀
  have hsum_single (k : Fin m) : ∑ i : Fin m, (Pi.single k (1 : ℝ) : Fin m → ℝ) i = 1 :=
    (sum_eq_single k (fun j _ hj ↦ Pi.single_eq_of_ne hj 1)
      fun hk ↦ absurd (mem_univ k) hk).trans (Pi.single_eq_same k 1)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆
      proj '' (Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) := by
    intro t ⟨ht0, ht1⟩
    refine ⟨emb t, ?_, by simp [proj, emb, Pi.single_eq_same, Pi.single_eq_of_ne h01]⟩
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [emb]
      have hsingle0 : 0 ≤ (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i := by
        rcases eq_or_ne i i₀ with rfl | hi
        · simp
        · simp [hi]
      have hsingle1 : 0 ≤ (Pi.single i₁ (1 : ℝ) : Fin m → ℝ) i := by
        rcases eq_or_ne i i₁ with rfl | hi
        · simp
        · simp [hi]
      exact add_nonneg (mul_nonneg ht0 hsingle0) (mul_nonneg (sub_nonneg.mpr ht1) hsingle1)
    · simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hsum_single]
      ring
  intro hcnt
  have hIcc : (Set.Icc (0 : ℝ) 1).Countable := (hcnt.image proj).mono hsub
  rw [Cardinal.Real.Icc_countable_iff] at hIcc
  linarith

end FiberPartition

/-! ### 2. Column-Stochastic Fiber Matrices and Uncountable Markov Decomposition -/

section StochasticDecomposition

/-- When `A` is symmetric with entries in `[0, 1]` and `c` lies in the standard `(m - 1)`-simplex,
the fiber matrix `fiberMatrix A c` is column-stochastic (left-stochastic). -/
theorem fiberMatrix_mem_colStochastic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hsym : A.IsSymm) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    fiberMatrix A c ∈ Matrix.colStochastic ℝ (Fin m) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fiberMatrix_nonneg hA hc, fun k ↦ ?_⟩
  rw [← add_sum_erase _ _ (mem_univ k), fiberMatrix_diag]
  have hoff : ∑ i ∈ univ.erase k, fiberMatrix A c i k =
      ∑ i ∈ univ.erase k, A k i * c i := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [fiberMatrix_offDiag A c (mem_erase.mp hi).1, hsym.apply k i, mul_comm]
  rw [hoff]
  ring

/-- When `A` is symmetric with entries in `[0, 1]` and `c` lies in the standard `(m - 1)`-simplex,
the transpose `(fiberMatrix A c)ᵀ` is row-stochastic. -/
theorem transpose_fiberMatrix_mem_rowStochastic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hsym : A.IsSymm) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    (fiberMatrix A c)ᵀ ∈ Matrix.rowStochastic ℝ (Fin m) :=
  Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
    (fiberMatrix_mem_colStochastic hA hsym hc)

private lemma norm_le_one_of_mem_spectrum_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.rowStochastic ℝ n)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ))) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨z, hz, hMz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hle : M *ᵥ (1 : n → ℝ) ≤ (1 : ℝ) • (1 : n → ℝ) := by
    rw [Matrix.one_vecMul_of_mem_rowStochastic hM, one_smul]
  exact Matrix.norm_le_of_mulVec_le_smul (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hM)
    (fun _ ↦ zero_lt_one) hle hz hMz

/-- Every complex eigenvalue of a column-stochastic (left-stochastic) real matrix has modulus at
most `1`. -/
theorem norm_le_one_of_mem_spectrum_colStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.colStochastic ℝ n)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ))) :
    ‖μ‖ ≤ 1 := by
  have hMT : Mᵀ ∈ Matrix.rowStochastic ℝ n :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hM
  have hspec : μ ∈ spectrum ℂ (Mᵀ.map ((↑) : ℝ → ℂ)) := by
    rwa [Matrix.transpose_map, Matrix.spectrum_transpose]
  exact norm_le_one_of_mem_spectrum_rowStochastic hMT hspec

/-- For a symmetric interaction matrix `A` with entries in `[0, 1]` and `c` in the standard
`(m - 1)`-simplex, every complex eigenvalue of `fiberMatrix A c` has modulus at most `1`. -/
theorem norm_le_one_of_mem_spectrum_fiberMatrix_of_isSymm {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hsym : A.IsSymm)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((fiberMatrix A c).map ((↑) : ℝ → ℂ))) :
    ‖μ‖ ≤ 1 :=
  norm_le_one_of_mem_spectrum_colStochastic (fiberMatrix_mem_colStochastic hA hsym hc) hμ

/-- **Uncountable Markov-chain decomposition of `manyLociOp A`**: for `2 ≤ m` and a symmetric
matrix `A` with entries in `[0, 1]`, the standard `(m - 1)`-simplex is uncountable, the fibers
`fiberSimplex c` partition the standard `(2m - 1)`-simplex into pairwise disjoint nonempty
`manyLociOp A`-invariant sets, and on each fiber `fiberMatrix A c` is column-stochastic (with
row-stochastic transpose) governing all trajectory iterates via `interleaveVec c`. -/
theorem manyLociOp_markov_decomposition {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hsym : A.IsSymm) :
    ¬ Set.Countable (Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) ∧
    (⋃ c ∈ Set.range (fun s : StdSimplex ℝ (Fin m) => ⇑s.weights), fiberSimplex c) =
      Set.range (fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) ∧
    Pairwise (fun c₁ c₂ : Fin m → ℝ ↦ Disjoint (fiberSimplex c₁) (fiberSimplex c₂)) ∧
    ∀ c ∈ Set.range (fun s : StdSimplex ℝ (Fin m) => ⇑s.weights),
      (fiberSimplex c).Nonempty ∧
      Set.MapsTo (manyLociOp A) (fiberSimplex c) (fiberSimplex c) ∧
      fiberMatrix A c ∈ Matrix.colStochastic ℝ (Fin m) ∧
      (fiberMatrix A c)ᵀ ∈ Matrix.rowStochastic ℝ (Fin m) ∧
      ∀ u : Fin m → ℝ, ∀ n : ℕ,
        ((manyLociOp A)^[n]) (interleaveVec c u) =
          interleaveVec c ((fiberMatrix A c ^ n) *ᵥ u) :=
  ⟨not_countable_stdSimplex_of_two_le hm,
    iUnion_fiberSimplex_eq_stdSimplex m,
    pairwise_disjoint_fiberSimplex m,
    fun c hc ↦ ⟨fiberSimplex_nonempty hc,
      mapsTo_manyLociOp_fiberSimplex hA c,
      fiberMatrix_mem_colStochastic hA hsym hc,
      transpose_fiberMatrix_mem_rowStochastic hA hsym hc,
      fun u n ↦ iterate_manyLociOp_interleaveVec A c u n⟩⟩

end StochasticDecomposition

/-! ### 3. Three-Loci Symmetric Model (`m = 3`), Eigenvalues, and Trajectory Convergence -/

section ExampleThreeLoci

/-- Symmetric `3 × 3` interaction matrix with parameters `a, b : ℝ`, setting `A 0 1 = A 1 0 = a`,
`A 0 2 = A 2 0 = A 1 2 = A 2 1 = b`, and zero diagonal entries. -/
def exampleThreeMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, a, b], ![a, 0, b], ![b, b, 0]]

theorem exampleThreeMatrix_def (a b : ℝ) :
    exampleThreeMatrix a b = Matrix.of ![![0, a, b], ![a, 0, b], ![b, b, 0]] := rfl

/-- `exampleThreeMatrix a b` is symmetric for all `a, b : ℝ`. -/
theorem isSymm_exampleThreeMatrix (a b : ℝ) : (exampleThreeMatrix a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- When `a, b ∈ [0, 1]`, every entry of `exampleThreeMatrix a b` lies in `[0, 1]`. -/
theorem exampleThreeMatrix_entries_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i j : Fin 3) :
    exampleThreeMatrix a b i j ∈ Set.Icc 0 1 := by
  fin_cases i <;> fin_cases j <;> simp [exampleThreeMatrix_def, ha, hb]

/-- When `a, b ∈ (0, 1]`, `exampleThreeMatrix a b` has strictly positive off-diagonal row sums. -/
theorem hasPosOffDiagRowSum_exampleThreeMatrix {a b : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    HasPosOffDiagRowSum (exampleThreeMatrix a b) := by
  refine hasPosOffDiagRowSum_of_offDiag_pos (by omega) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [exampleThreeMatrix_def, ha.1, hb.1]

private lemma sum_erase_fin_three_zero (f : Fin 3 → ℝ) :
    ∑ j ∈ univ.erase 0, f j = f 1 + f 2 := by
  have h := add_sum_erase univ f (mem_univ 0)
  rw [Fin.sum_univ_three] at h
  linarith

private lemma sum_erase_fin_three_one (f : Fin 3 → ℝ) :
    ∑ j ∈ univ.erase 1, f j = f 0 + f 2 := by
  have h := add_sum_erase univ f (mem_univ 1)
  rw [Fin.sum_univ_three] at h
  linarith

private lemma sum_erase_fin_three_two (f : Fin 3 → ℝ) :
    ∑ j ∈ univ.erase 2, f j = f 0 + f 1 := by
  have h := add_sum_erase univ f (mem_univ 2)
  rw [Fin.sum_univ_three] at h
  linarith

/-- Explicit `3 × 3` formula for `fiberMatrix (exampleThreeMatrix a b) c`. -/
theorem fiberMatrix_exampleThreeMatrix (a b : ℝ) (c : Fin 3 → ℝ) :
    fiberMatrix (exampleThreeMatrix a b) c =
      Matrix.of ![
        ![1 - a * c 1 - b * c 2, a * c 0, b * c 0],
        ![a * c 1, 1 - a * c 0 - b * c 2, b * c 1],
        ![b * c 2, b * c 2, 1 - b * c 0 - b * c 1]] := by
  have hfin2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  ext i k
  rw [fiberMatrix_apply]
  fin_cases i <;> fin_cases k <;>
    simp only [hfin2, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, sum_erase_fin_three_zero, sum_erase_fin_three_one,
      sum_erase_fin_three_two, exampleThreeMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- For `a, b ∈ (0, 1]` and `c` in the standard `2`-simplex,
`fiberMatrix (exampleThreeMatrix a b) c` is column-stochastic. -/
theorem fiberMatrix_exampleThreeMatrix_mem_colStochastic {a b : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) {c : Fin 3 → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights) :
    fiberMatrix (exampleThreeMatrix a b) c ∈ Matrix.colStochastic ℝ (Fin 3) :=
  fiberMatrix_mem_colStochastic
    (exampleThreeMatrix_entries_mem_Icc (Set.Ioc_subset_Icc_self ha) (Set.Ioc_subset_Icc_self hb))
    (isSymm_exampleThreeMatrix a b) hc

/-- Characteristic polynomial factorization of `fiberMatrix (exampleThreeMatrix a b) c` whenever
`c 0 + c 1 + c 2 = 1`: its roots are `1`, `1 - b`, and `1 - a + (a - b) * c 2`. -/
theorem charpoly_fiberMatrix_exampleThreeMatrix (a b : ℝ) {c : Fin 3 → ℝ}
    (hc : c 0 + c 1 + c 2 = 1) :
    (fiberMatrix (exampleThreeMatrix a b) c).charpoly =
      (X - 1) * (X - C (1 - b)) * (X - C (1 - a + (a - b) * c 2)) := by
  have hc0 : c 0 = 1 - c 1 - c 2 := by linarith
  rw [fiberMatrix_exampleThreeMatrix, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hc0, map_sub, map_add, map_mul, map_one, zero_sub]
  ring

/-- Characteristic polynomial factorization of `fiberMatrix (exampleThreeMatrix a b) c` for any `c`
in the standard `2`-simplex. -/
theorem charpoly_fiberMatrix_exampleThreeMatrix_of_mem_stdSimplex (a b : ℝ) {c : Fin 3 → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights) :
    (fiberMatrix (exampleThreeMatrix a b) c).charpoly =
      (X - 1) * (X - C (1 - b)) * (X - C (1 - a + (a - b) * c 2)) := by
  obtain ⟨-, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  rw [Fin.sum_univ_three] at hc1
  exact charpoly_fiberMatrix_exampleThreeMatrix a b hc1

/-- On the half-open parameter range `a, b ∈ (0, 1]` and `γ ∈ [0, 1]`, the subdominant eigenvalues
`1 - b` and `1 - a + (a - b) * γ` lie in `[0, 1)`. -/
theorem exampleThree_eigenvalues_mem_Ico {a b γ : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    (1 - b) ∈ Set.Ico 0 1 ∧ (1 - a + (a - b) * γ) ∈ Set.Ico 0 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hγ0, hγ1⟩ := hγ
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
  · have hconv : 1 - a + (a - b) * γ = (1 - γ) * (1 - a) + γ * (1 - b) := by ring
    rw [hconv]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hγ0 (by linarith))
  · have hm : 0 < min a b := lt_min ha0 hb0
    have h1 : (1 - γ) * min a b ≤ (1 - γ) * a :=
      mul_le_mul_of_nonneg_left (min_le_left a b) (by linarith)
    have h2 : γ * min a b ≤ γ * b := mul_le_mul_of_nonneg_left (min_le_right a b) hγ0
    have hsum : (1 - γ) * min a b + γ * min a b = min a b := by ring
    have hrew : 1 - a + (a - b) * γ = 1 - ((1 - γ) * a + γ * b) := by ring
    linarith

/-- On the open parameter range `a, b ∈ (0, 1)` and `γ ∈ [0, 1]`, the subdominant eigenvalues
`1 - b` and `1 - a + (a - b) * γ` lie strictly in `(0, 1)`. -/
theorem exampleThree_eigenvalues_mem_Ioo {a b γ : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    (1 - b) ∈ Set.Ioo 0 1 ∧ (1 - a + (a - b) * γ) ∈ Set.Ioo 0 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hupper :=
    (exampleThree_eigenvalues_mem_Ico ⟨ha0, ha1.le⟩ ⟨hb0, hb1.le⟩ ⟨hγ0, hγ1⟩).2.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, hupper⟩⟩
  have hm : 0 < min (1 - a) (1 - b) := lt_min (by linarith) (by linarith)
  have h1 : (1 - γ) * min (1 - a) (1 - b) ≤ (1 - γ) * (1 - a) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  have h2 : γ * min (1 - a) (1 - b) ≤ γ * (1 - b) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hγ0
  have hsum : (1 - γ) * min (1 - a) (1 - b) + γ * min (1 - a) (1 - b) =
      min (1 - a) (1 - b) := by ring
  have hconv : 1 - a + (a - b) * γ = (1 - γ) * (1 - a) + γ * (1 - b) := by ring
  linarith

/-- **Boundary-parameter counterexample (`b = 1 ∈ (0, 1]`)**: at `a = 1 / 2 ∈ (0, 1]`,
`b = 1 ∈ (0, 1]`, and the interior barycenter `c = ![1 / 3, 1 / 3, 1 / 3]` of the `2`-simplex,
`exampleThreeMatrix a b` is symmetric and satisfies `HasPosOffDiagRowSum`, yet `1 - b = 0` so `0`
is a root of `(fiberMatrix (exampleThreeMatrix a b) c).charpoly` and lies in the complex spectrum,
showing that strict positivity `0 < 1 - b` requires `b < 1`. -/
theorem exists_exampleThree_eigenvalue_zero_on_Ioc :
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
    ∃ c ∈ (Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights),
      (∀ i : Fin 3, 0 < c i) ∧
      (exampleThreeMatrix a b).IsSymm ∧
      HasPosOffDiagRowSum (exampleThreeMatrix a b) ∧
      1 - b = 0 ∧
      (fiberMatrix (exampleThreeMatrix a b) c).charpoly.IsRoot 0 ∧
      (0 : ℂ) ∈ spectrum ℂ ((fiberMatrix (exampleThreeMatrix a b) c).map ((↑) : ℝ → ℂ)) := by
  let a : ℝ := 1 / 2
  let b : ℝ := 1
  let c : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have ha : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [a], by norm_num [a]⟩
  have hb : b ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [b], le_rfl⟩
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hc_mem : c ∈ Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    exact ⟨fun i ↦ (hc_pos i).le, by norm_num [c, Fin.sum_univ_three]⟩
  have hroot : (fiberMatrix (exampleThreeMatrix a b) c).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, charpoly_fiberMatrix_exampleThreeMatrix_of_mem_stdSimplex a b hc_mem]
    simp [b]
  have hspec :
      (0 : ℂ) ∈ spectrum ℂ ((fiberMatrix (exampleThreeMatrix a b) c).map ((↑) : ℝ → ℂ)) := by
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![(-1 : ℂ), -1, 2], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
    · ext i
      rw [fiberMatrix_exampleThreeMatrix]
      fin_cases i <;> simp [a, b, c, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  exact ⟨a, ha, b, hb, c, hc_mem, hc_pos, isSymm_exampleThreeMatrix a b,
    hasPosOffDiagRowSum_exampleThreeMatrix ha hb, by norm_num [b], hroot, hspec⟩

/-- For `a, b ∈ (0, 1]` and an interior point `c` of the standard `2`-simplex (`∀ i, 0 < c i`),
every entry of `fiberMatrix (exampleThreeMatrix a b) c` is strictly positive. -/
theorem fiberMatrix_exampleThreeMatrix_pos {a b : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) {c : Fin 3 → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights)
    (hc_pos : ∀ i : Fin 3, 0 < c i) (i k : Fin 3) :
    0 < fiberMatrix (exampleThreeMatrix a b) c i k := by
  have hA : ∀ p q : Fin 3, exampleThreeMatrix a b p q ∈ Set.Icc 0 1 :=
    exampleThreeMatrix_entries_mem_Icc (Set.Ioc_subset_Icc_self ha) (Set.Ioc_subset_Icc_self hb)
  by_cases hik : i = k
  · subst hik
    exact (hc_pos i).trans_le (fiberMatrix_diag_ge hA hc i)
  · rw [fiberMatrix_offDiag _ c hik]
    have hpos : 0 < exampleThreeMatrix a b i k := by
      fin_cases i <;> fin_cases k <;> simp_all [exampleThreeMatrix_def, ha.1, hb.1]
    exact mul_pos (hc_pos i) hpos

/-- For `a, b ∈ (0, 1]` and `c` in the standard `2`-simplex with `∀ i, 0 < c i`, the trajectory
`(fiberMatrix (exampleThreeMatrix a b) c ^ n) *ᵥ u₀` converges to `(∑ i, u₀ i) • c` for every
initial vector `u₀ : Fin 3 → ℝ`. -/
theorem tendsto_pow_fiberMatrix_exampleThreeMatrix {a b : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) {c : Fin 3 → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin 3) => ⇑s.weights)
    (hc_pos : ∀ i : Fin 3, 0 < c i) (u₀ : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ ↦ (fiberMatrix (exampleThreeMatrix a b) c ^ n) *ᵥ u₀)
      atTop (𝓝 ((∑ i, u₀ i) • c)) := by
  let B := fiberMatrix (exampleThreeMatrix a b) c
  have hprim : B.IsPrimitive :=
    isPrimitive_of_forall_pos (fiberMatrix_exampleThreeMatrix_pos ha hb hc hc_pos)
  have hBc : B *ᵥ c = c := fiberMatrix_mulVec_self (exampleThreeMatrix a b) c
  have hBT : Bᵀ ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    transpose_fiberMatrix_mem_rowStochastic
      (exampleThreeMatrix_entries_mem_Icc (Set.Ioc_subset_Icc_self ha) (Set.Ioc_subset_Icc_self hb))
      (isSymm_exampleThreeMatrix a b) hc
  have hB1 : Bᵀ *ᵥ (1 : Fin 3 → ℝ) = 1 := Matrix.one_vecMul_of_mem_rowStochastic hBT
  have hdot : (1 : Fin 3 → ℝ) ⬝ᵥ c = 1 := by
    simpa [dotProduct] using (StdSimplex.mem_range_toFun_comp_weights_iff.mp hc).2
  have hlim :=
    tendsto_pow_mulVec_of_isPrimitive_perronRoot_one hprim hc_pos hBc hB1 hdot u₀
  have hu : (1 : Fin 3 → ℝ) ⬝ᵥ u₀ = ∑ i, u₀ i := by simp [dotProduct]
  rwa [hu] at hlim

end ExampleThreeLoci


end Papers.arxiv_2409_19687
