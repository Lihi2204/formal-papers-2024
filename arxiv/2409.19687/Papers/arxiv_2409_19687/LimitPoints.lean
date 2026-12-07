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

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2409_19687.FiberStochastic

import Mathlib.Analysis.Real.Cardinality
import Papers.arxiv_2409_19687.PerronFrobenius
import Papers.arxiv_2409_19687.ZeroLocusReduction

/-!
# Perron Projections on Fibers, Fixed-Point Locus, and Limit Points of Many-Loci Systems

This module formalizes the remaining results of Section 2 (lines 555–625) and the asymptotic
linkage-equilibrium corollary of Section 3 (lines 684–691) of B. A. Omirov and U. A. Rozikov,
*A many-loci system with evolution characterized by uncountable linear operators*
(`arXiv:2409.19687v1`).

When the interaction matrix `A : Matrix (Fin m) (Fin m) ℝ` has entries in `[0, 1]` and strictly
positive off-diagonal entries (`∀ i j, i ≠ j → 0 < A i j`), and the marginal vector `c` in the
standard `(m - 1)`-simplex has strictly positive coordinates (`∀ i, 0 < c i`), every entry of
`fiberMatrix A c` is strictly positive. Consequently `fiberMatrix A c` is primitive with simple
Perron–Frobenius root `1`, every other complex eigenvalue has modulus strictly less than `1`, there
exists a unique strictly positive left eigenvector `w` normalized by `w ⬝ᵥ c = 1`, and matrix
powers `fiberMatrix A c ^ n` converge to the rank-one Perron projection `vecMulVec c w`.

On every fiber `fiberSimplex c`, the fixed-point locus `fiberFixedPoints A c` is uncountable (it
contains the segment `interleaveVec c (t • c)` for all `t ∈ [0, 1]`, and the homogeneous linear
system `fixedPointMatrix A c *ᵥ u = 0` is singular). Combining the Perron projection limit on
strictly positive marginals with the zero-locus dimension reduction (`ZeroLocusReduction`), we
prove that for every initial state `t₀ ∈ fiberSimplex c` (with arbitrary `c` in the standard
`(m - 1)`-simplex), the trajectory `(manyLociOp A)^[n] t₀` converges to
`interleaveVec c (β • c)` for a unique scalar `β ∈ [0, 1]`, and the recombination flux at every
locus converges to `0` (asymptotic linkage equilibrium).

## Main declarations

* Primitivity, simplicity of `1`, and Perron projection limits on positive fibers:
  `fiberMatrix_pos_of_offDiag_pos`, `isPrimitive_fiberMatrix_of_offDiag_pos`,
  `perronRoot_fiberMatrix_eq_one`, `norm_lt_one_of_mem_spectrum_fiberMatrix`,
  `rootMultiplicity_one_fiberMatrix_charpoly`,
  `existsUnique_pos_left_eigenvector_fiberMatrix`,
  `leftEigenvector_dotProduct_mem_Icc_of_mem_oddBox`,
  `tendsto_pow_fiberMatrix_eq_vecMulVec`, `tendsto_pow_fiberMatrix_mulVec`.
* Fixed-point locus `Fix(W_c)`, matrix `H_c`, and uncountability:
  `fiberFixedPoints`, `mem_fiberFixedPoints_iff`, `interleaveVec_smul_mem_fiberFixedPoints`,
  `interleaveVec_self_mem_fiberFixedPoints`, `not_countable_fiberFixedPoints`,
  `fixedPointMatrix`, `fixedPointMatrix_mulVec_eq_zero_iff`, `fixedPointMatrix_mulVec_self`,
  `det_fixedPointMatrix_eq_zero`.
* Main trajectory convergence theorem, necessity counterexample, and asymptotic linkage
  equilibrium:
  `tendsto_iterate_manyLociOp_of_forall_pos`, `tendsto_iterate_manyLociOp`,
  `exists_tendsto_iterate_manyLociOp_of_mem_stdSimplex`,
  `exists_hasPosOffDiagRowSum_not_tendsto_proportional`,
  `tendsto_recombination_flux_eq_zero`.

## Source correspondence

* Section 2, Lemma 5 (lines 556–560):
  `fiberMatrix_pos_of_offDiag_pos`, `isPrimitive_fiberMatrix_of_offDiag_pos`,
  `perronRoot_fiberMatrix_eq_one`, `norm_lt_one_of_mem_spectrum_fiberMatrix`,
  `rootMultiplicity_one_fiberMatrix_charpoly`.
* Section 2, Perron projection limit Eq. (2.8) and odd-coordinate trajectory limit Eq. (2.9)
  (lines 564–588):
  `existsUnique_pos_left_eigenvector_fiberMatrix`,
  `leftEigenvector_dotProduct_mem_Icc_of_mem_oddBox`,
  `tendsto_pow_fiberMatrix_eq_vecMulVec`, `tendsto_pow_fiberMatrix_mulVec`.
* Section 2, fixed-point set `\mathrm{Fix}(W_c)`, system Eq. (2.10), matrix `H_c`,
  and uncountability Lemma 6 (lines 591–615):
  `fiberFixedPoints`, `mem_fiberFixedPoints_iff`, `interleaveVec_smul_mem_fiberFixedPoints`,
  `interleaveVec_self_mem_fiberFixedPoints`, `not_countable_fiberFixedPoints`,
  `fixedPointMatrix`, `fixedPointMatrix_mulVec_eq_zero_iff`, `fixedPointMatrix_mulVec_self`,
  `det_fixedPointMatrix_eq_zero`.
* Section 2, Main Trajectory Limit Theorem 2, Eq. (2.11) (lines 617–625):
  `tendsto_iterate_manyLociOp_of_forall_pos`, `tendsto_iterate_manyLociOp`,
  `exists_tendsto_iterate_manyLociOp_of_mem_stdSimplex`,
  `exists_hasPosOffDiagRowSum_not_tendsto_proportional`.
* Section 3, asymptotic linkage-equilibrium limit (lines 688–691):
  `tendsto_recombination_flux_eq_zero`.

## Formalization Notes

* In Theorem 2 (Eq. (2.11), lines 617–625) and Section 3 (lines 688–691), the source statement
  omits an explicit quantifier on `a_{ij}`, inheriting `a_{ij} > 0` implicitly from Lemma 5
  (line 556) via Eq. (2.9) (line 584). In Lean,
  `tendsto_iterate_manyLociOp_of_forall_pos`, `tendsto_iterate_manyLociOp`,
  `exists_tendsto_iterate_manyLociOp_of_mem_stdSimplex`, and `tendsto_recombination_flux_eq_zero`
  make this sharp off-diagonal hypothesis explicit as `∀ i j : Fin m, i ≠ j → 0 < A i j` (since
  diagonal entries `A i i` never appear in `manyLociOp A`, `fiberMatrix A c`, or
  `fixedPointMatrix A c`). As witnessed by `exists_hasPosOffDiagRowSum_not_tendsto_proportional`,
  the weaker row-sum condition Eq. (2.1) (`HasPosOffDiagRowSum A`) alone is insufficient for
  convergence to a proportional limit `interleaveVec c (β • c)` on reducible block-diagonal `A`.
-/

public section

namespace Papers.arxiv_2409_19687

open Convexity Matrix Finset Filter
open scoped Matrix Topology

/-! ### 1. Positivity, Primitivity, and Perron Projections of `fiberMatrix A c` -/

section FiberMatrixPerron

/-- When `A` has entries in `[0, 1]` with strictly positive off-diagonal entries and `c` lies in
the standard `(m - 1)`-simplex with strictly positive coordinates, every entry of `fiberMatrix A c`
is strictly positive. -/
theorem fiberMatrix_pos_of_offDiag_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) (i k : Fin m) :
    0 < fiberMatrix A c i k := by
  by_cases hik : i = k
  · subst hik
    exact (hc_pos i).trans_le (fiberMatrix_diag_ge hA hc i)
  · rw [fiberMatrix_offDiag A c hik]
    exact mul_pos (hc_pos i) (hposA i k hik)

/-- Under `A i j ∈ [0, 1]`, `A i j > 0` for `i ≠ j`, and `c i > 0` on the standard simplex,
`fiberMatrix A c` is primitive. -/
theorem isPrimitive_fiberMatrix_of_offDiag_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) :
    (fiberMatrix A c).IsPrimitive :=
  isPrimitive_of_forall_pos (fiberMatrix_pos_of_offDiag_pos hA hposA hc hc_pos)

/-- For `1 ≤ m`, `A i j ∈ [0, 1]`, `A i j > 0` for `i ≠ j`, and `c i > 0` on the standard simplex,
`fiberMatrix A c` has Perron–Frobenius root `1`. -/
theorem perronRoot_fiberMatrix_eq_one {m : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) :
    (fiberMatrix A c).perronRoot = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim.isIrreducible zero_le_one hc_pos
    (by rw [one_smul]; exact fiberMatrix_mulVec_self A c)

/-- Every complex eigenvalue `μ ≠ 1` of `fiberMatrix A c` has modulus strictly less than `1` when
`1 ≤ m`, `A i j ∈ [0, 1]`, `A i j > 0` for `i ≠ j`, and `c i > 0` on the standard simplex. -/
theorem norm_lt_one_of_mem_spectrum_fiberMatrix {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((fiberMatrix A c).map ((↑) : ℝ → ℂ))) (hne : μ ≠ 1) :
    ‖μ‖ < 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  have hroot := perronRoot_fiberMatrix_eq_one hm hA hposA hc hc_pos
  have hlt := norm_lt_perronRoot_of_mem_spectrum hprim hμ (by rwa [hroot, Complex.ofReal_one])
  rwa [hroot] at hlt

/-- Under the hypotheses of `norm_lt_one_of_mem_spectrum_fiberMatrix`, `1` is a simple root of
`(fiberMatrix A c).charpoly`. -/
theorem rootMultiplicity_one_fiberMatrix_charpoly {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) :
    (fiberMatrix A c).charpoly.rootMultiplicity 1 = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  have hroot := perronRoot_fiberMatrix_eq_one hm hA hposA hc hc_pos
  rw [← hroot]
  exact rootMultiplicity_perronRoot_eq_one hprim.isIrreducible

/-- Existence and uniqueness of the strictly positive left `1`-eigenvector `w` of `fiberMatrix A c`
normalized by `w ⬝ᵥ c = 1`. -/
theorem existsUnique_pos_left_eigenvector_fiberMatrix {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) :
    ∃! w : Fin m → ℝ, (fiberMatrix A c)ᵀ *ᵥ w = w ∧ w ⬝ᵥ c = 1 ∧ ∀ i : Fin m, 0 < w i := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  have hBc : fiberMatrix A c *ᵥ c = (1 : ℝ) • c := by
    rw [one_smul]
    exact fiberMatrix_mulVec_self A c
  obtain ⟨w, ⟨hw_eig, hw_dot⟩, huniq⟩ :=
    existsUnique_pos_left_eigenvector_dotProduct_eq_one hprim zero_lt_one hc_pos hBc
  have hw_eig1 : (fiberMatrix A c)ᵀ *ᵥ w = w := by rwa [one_smul] at hw_eig
  have hw_pos : ∀ i : Fin m, 0 < w i :=
    pos_of_left_eigenvector_dotProduct_eq_one hprim.isIrreducible hc_pos hBc hw_eig hw_dot
  refine ⟨w, ⟨hw_eig1, hw_dot, hw_pos⟩, fun w' ⟨hw'_eig, hw'_dot, _⟩ ↦ huniq w' ⟨?_, hw'_dot⟩⟩
  rwa [one_smul]

/-- For any nonnegative weight vector `w` satisfying `w ⬝ᵥ c = 1`, the projection coefficient
`w ⬝ᵥ u` of any vector `u ∈ oddBox c` lies in `[0, 1]`. -/
theorem leftEigenvector_dotProduct_mem_Icc_of_mem_oddBox {m : ℕ} {c w u : Fin m → ℝ}
    (hw_nn : ∀ i : Fin m, 0 ≤ w i) (hwc : w ⬝ᵥ c = 1) (hu : u ∈ oddBox c) :
    w ⬝ᵥ u ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hu_bounds, -⟩ := mem_oddBox_iff.mp hu
  refine ⟨?_, ?_⟩
  · rw [dotProduct]
    exact sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hu_bounds i).1
  · calc w ⬝ᵥ u = ∑ i : Fin m, w i * u i := rfl
      _ ≤ ∑ i : Fin m, w i * c i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_bounds i).2 (hw_nn i)
      _ = w ⬝ᵥ c := rfl
      _ = 1 := hwc

/-- **Perron projection limit for `fiberMatrix A c`**: matrix powers
`fiberMatrix A c ^ n` converge to `vecMulVec c w` as `n → ∞`. -/
theorem tendsto_pow_fiberMatrix_eq_vecMulVec {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c w : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) (hw_eig : (fiberMatrix A c)ᵀ *ᵥ w = w)
    (hw_dot : w ⬝ᵥ c = 1) :
    Tendsto (fun n : ℕ ↦ fiberMatrix A c ^ n) atTop (𝓝 (vecMulVec c w)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  have hBc : fiberMatrix A c *ᵥ c = (1 : ℝ) • c := by
    rw [one_smul]
    exact fiberMatrix_mulVec_self A c
  have hPw : (fiberMatrix A c)ᵀ *ᵥ w = (1 : ℝ) • w := by rwa [one_smul]
  simpa only [inv_one, one_smul] using
    tendsto_pow_div_perronRoot_eq_vecMulVec hprim zero_lt_one hc_pos hBc hPw hw_dot

/-- **Odd-coordinate trajectory limit**: for every `u₀ : Fin m → ℝ`,
`(fiberMatrix A c ^ n) *ᵥ u₀` converges to `(w ⬝ᵥ u₀) • c` as `n → ∞`. -/
theorem tendsto_pow_fiberMatrix_mulVec {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c w : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) (hw_eig : (fiberMatrix A c)ᵀ *ᵥ w = w)
    (hw_dot : w ⬝ᵥ c = 1) (u₀ : Fin m → ℝ) :
    Tendsto (fun n : ℕ ↦ (fiberMatrix A c ^ n) *ᵥ u₀) atTop (𝓝 ((w ⬝ᵥ u₀) • c)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprim := isPrimitive_fiberMatrix_of_offDiag_pos hA hposA hc hc_pos
  exact tendsto_pow_mulVec_of_isPrimitive_perronRoot_one hprim hc_pos
    (fiberMatrix_mulVec_self A c) hw_eig hw_dot u₀

end FiberMatrixPerron

/-! ### 2. Fixed-Point Locus `Fix(W_c)`, Matrix `H_c`, and Uncountability -/

section FixedPoints

/-- The set `Fix(W_c)` of fixed points of `manyLociOp A` inside the fiber `fiberSimplex c`. -/
def fiberFixedPoints {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Set (Fin (2 * m) → ℝ) :=
  {x ∈ fiberSimplex c | manyLociOp A x = x}

theorem fiberFixedPoints_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    fiberFixedPoints A c = {x ∈ fiberSimplex c | manyLociOp A x = x} := by rfl

/-- Explicit equation characterization of `fiberFixedPoints A c` (Eq. (2.10)): a point
`x ∈ fiberSimplex c` is fixed by `manyLociOp A` if and only if
`∑ j, A i j * (c i * x (oddIdx j) - c j * x (oddIdx i)) = 0` for all `i : Fin m`. -/
theorem mem_fiberFixedPoints_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} :
    x ∈ fiberFixedPoints A c ↔
      x ∈ fiberSimplex c ∧
        ∀ i : Fin m, ∑ j : Fin m, A i j * (c i * x (oddIdx j) - c j * x (oddIdx i)) = 0 := by
  rw [fiberFixedPoints_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hfix⟩ ↦ ⟨hx, fun i ↦ ?_⟩, fun ⟨hx, heq⟩ ↦ ⟨hx, ?_⟩⟩
  · have hodd := congrFun hfix (oddIdx i)
    rw [manyLociOp_oddIdx] at hodd
    have hsum_zero :
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) = 0 := by
      linarith
    have hterm (j : Fin m) :
        A i j * (c i * x (oddIdx j) - c j * x (oddIdx i)) =
          A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
      have hci : x (oddIdx i) + x (evenIdx i) = c i := by
        simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 i
      have hcj : x (oddIdx j) + x (evenIdx j) = c j := by
        simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 j
      rw [← hci, ← hcj]
      ring
    simp_rw [hterm]
    exact hsum_zero
  · refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [manyLociOp_oddIdx]
      have hterm (j : Fin m) :
          A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
            A i j * (c i * x (oddIdx j) - c j * x (oddIdx i)) := by
        have hci : x (oddIdx i) + x (evenIdx i) = c i := by
          simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 i
        have hcj : x (oddIdx j) + x (evenIdx j) = c j := by
          simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 j
        rw [← hci, ← hcj]
        ring
      simp_rw [hterm, heq i, add_zero]
    · rw [manyLociOp_evenIdx]
      have hterm (j : Fin m) :
          A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
            A i j * (c i * x (oddIdx j) - c j * x (oddIdx i)) := by
        have hci : x (oddIdx i) + x (evenIdx i) = c i := by
          simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 i
        have hcj : x (oddIdx j) + x (evenIdx j) = c j := by
          simpa [locusSum_apply] using congrFun (mem_fiberSimplex_iff.mp hx).2 j
        rw [← hci, ← hcj]
        ring
      simp_rw [hterm, heq i, sub_zero]

/-- For every `c` in the standard `(m - 1)`-simplex and every `t ∈ [0, 1]`, the proportional
state `interleaveVec c (t • c)` is a fixed point in `fiberFixedPoints A c`. -/
theorem interleaveVec_smul_mem_fiberFixedPoints {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interleaveVec c (t • c) ∈ fiberFixedPoints A c := by
  obtain ⟨hc0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  rw [mem_fiberFixedPoints_iff]
  refine ⟨(interleaveVec_mem_fiberSimplex_iff hc).mpr ?_, fun i ↦ ?_⟩
  · rw [mem_oddBox_iff_forall_of_mem_stdSimplex hc]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ht.1 (hc0 i), mul_le_of_le_one_left (hc0 i) ht.2⟩
  · refine sum_eq_zero fun j _ ↦ ?_
    simp only [interleaveVec_oddIdx, Pi.smul_apply, smul_eq_mul]
    ring

/-- The corner state `interleaveVec c c = (c_1, 0, ..., c_m, 0)` belongs to `fiberFixedPoints A c`
for every `c` in the standard `(m - 1)`-simplex. -/
theorem interleaveVec_self_mem_fiberFixedPoints {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    interleaveVec c c ∈ fiberFixedPoints A c := by
  simpa using interleaveVec_smul_mem_fiberFixedPoints A hc ⟨zero_le_one, le_rfl⟩

/-- For every `c` in the standard `(m - 1)`-simplex, the fixed-point set `fiberFixedPoints A c` is
uncountable. -/
theorem not_countable_fiberFixedPoints {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    ¬ (fiberFixedPoints A c).Countable := by
  obtain ⟨-, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
  have hi₀' : c i₀ ≠ 0 := hi₀
  let emb : ℝ → Fin (2 * m) → ℝ := fun t ↦ interleaveVec c (t • c)
  let proj : (Fin (2 * m) → ℝ) → ℝ := fun x ↦ x (oddIdx i₀) / c i₀
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ proj '' fiberFixedPoints A c := by
    intro t ht
    refine ⟨emb t, interleaveVec_smul_mem_fiberFixedPoints A hc ht, ?_⟩
    simp only [proj, emb, interleaveVec_oddIdx, Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_right₀ t hi₀'
  intro hcnt
  have hIcc : (Set.Icc (0 : ℝ) 1).Countable := (hcnt.image proj).mono hsub
  rw [Cardinal.Real.Icc_countable_iff] at hIcc
  linarith

/-- The `m × m` fixed-point coefficient matrix `H_c` from Eq. (2.10) whose kernel characterizes
the linear fixed-point condition `∑ j, A i j * (c i * u j - c j * u i) = 0`. -/
def fixedPointMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ univ.erase i, A i k * c k else -(c i * A i j)

theorem fixedPointMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    fixedPointMatrix A c = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ univ.erase i, A i k * c k else -(c i * A i j) := by rfl

/-- `fixedPointMatrix A c *ᵥ u = 0` holds if and only if `u` satisfies the linear system
`∑ j, A i j * (c i * u j - c j * u i) = 0` for all `i : Fin m`. -/
theorem fixedPointMatrix_mulVec_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c u : Fin m → ℝ) :
    fixedPointMatrix A c *ᵥ u = 0 ↔
      ∀ i : Fin m, ∑ j : Fin m, A i j * (c i * u j - c j * u i) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hi : (fixedPointMatrix A c *ᵥ u) i =
      ∑ j : Fin m, A i j * (c j * u i - c i * u j) := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_univ i)]
    simp only [fixedPointMatrix_def, Matrix.of_apply, ↓reduceIte, sub_self, mul_zero, zero_add]
    have hoff : ∑ j ∈ univ.erase i, (if i = j then ∑ k ∈ univ.erase i, A i k * c k
        else -(c i * A i j)) * u j =
        ∑ j ∈ univ.erase i, -(c i * A i j * u j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte]
      ring
    rw [hoff, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hi, Pi.zero_apply]
  have hneg : ∑ j : Fin m, A i j * (c j * u i - c i * u j) =
      -(∑ j : Fin m, A i j * (c i * u j - c j * u i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hneg, neg_eq_zero]

/-- `c` always lies in the kernel of `fixedPointMatrix A c`: `fixedPointMatrix A c *ᵥ c = 0`. -/
@[simp]
theorem fixedPointMatrix_mulVec_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    fixedPointMatrix A c *ᵥ c = 0 :=
  (fixedPointMatrix_mulVec_eq_zero_iff A c c).mpr fun i ↦
    sum_eq_zero fun j _ ↦ by ring

/-- For `1 ≤ m` and `c` in the standard `(m - 1)`-simplex, `(fixedPointMatrix A c).det = 0`. -/
theorem det_fixedPointMatrix_eq_zero {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    (fixedPointMatrix A c).det = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨-, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc1
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, fixedPointMatrix_mulVec_self A c⟩

end FixedPoints

/-! ### 3. Main Trajectory Limit Theorem and Linkage Equilibrium -/

section MainLimitTheorem

/-- **Trajectory limit theorem on strictly positive marginals**: for `1 ≤ m`,
`A i j ∈ [0, 1]` with `A i j > 0` for `i ≠ j`, `c` in the standard `(m - 1)`-simplex with
`c i > 0` everywhere, and any initial state `t₀ ∈ fiberSimplex c`, let `w` be the unique left
`1`-eigenvector of `fiberMatrix A c` with `w ⬝ᵥ c = 1` and set `β = w ⬝ᵥ oddProj t₀`. Then
`β ∈ [0, 1]` and `(manyLociOp A)^[n] t₀` converges to `interleaveVec c (β • c)` as `n → ∞`. -/
theorem tendsto_iterate_manyLociOp_of_forall_pos {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (hc_pos : ∀ i : Fin m, 0 < c i) {t₀ : Fin (2 * m) → ℝ} (ht₀ : t₀ ∈ fiberSimplex c) :
    ∃ w : Fin m → ℝ,
      (fiberMatrix A c)ᵀ *ᵥ w = w ∧
      w ⬝ᵥ c = 1 ∧
      (∀ i : Fin m, 0 < w i) ∧
      w ⬝ᵥ oddProj t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      interleaveVec c ((w ⬝ᵥ oddProj t₀) • c) ∈ fiberFixedPoints A c ∧
      Tendsto (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) atTop
        (𝓝 (interleaveVec c ((w ⬝ᵥ oddProj t₀) • c))) := by
  obtain ⟨w, ⟨hw_eig, hw_dot, hw_pos⟩, -⟩ :=
    existsUnique_pos_left_eigenvector_fiberMatrix hm hA hposA hc hc_pos
  have hβ : w ⬝ᵥ oddProj t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    leftEigenvector_dotProduct_mem_Icc_of_mem_oddBox (fun i ↦ (hw_pos i).le) hw_dot
      (oddProj_mem_oddBox_of_mem_fiberSimplex ht₀)
  have hodd_lim :
      Tendsto (fun n : ℕ ↦ (fiberMatrix A c ^ n) *ᵥ oddProj t₀) atTop
        (𝓝 ((w ⬝ᵥ oddProj t₀) • c)) :=
    tendsto_pow_fiberMatrix_mulVec hm hA hposA hc hc_pos hw_eig hw_dot (oddProj t₀)
  have hlim :
      Tendsto (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) atTop
        (𝓝 (interleaveVec c ((w ⬝ᵥ oddProj t₀) • c))) := by
    rw [tendsto_pi_nhds]
    intro k
    have h_it (n : ℕ) :
        ((manyLociOp A)^[n]) t₀ = interleaveVec c ((fiberMatrix A c ^ n) *ᵥ oddProj t₀) := by
      conv_lhs => rw [← interleaveVec_oddProj (mem_fiberSimplex_iff.mp ht₀).2]
      exact iterate_manyLociOp_interleaveVec A c (oddProj t₀) n
    simp_rw [h_it]
    rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [interleaveVec_oddIdx]
      exact (continuous_apply i).continuousAt.tendsto.comp hodd_lim
    · simp only [interleaveVec_evenIdx]
      exact tendsto_const_nhds.sub ((continuous_apply i).continuousAt.tendsto.comp hodd_lim)
  exact ⟨w, hw_eig, hw_dot, hw_pos, hβ,
    interleaveVec_smul_mem_fiberFixedPoints A hc hβ, hlim⟩

/-- **Main trajectory limit theorem on arbitrary fibers**: for any `m : ℕ`, any
interaction matrix `A` with entries in `[0, 1]` and `A i j > 0` for `i ≠ j`, any marginal vector
`c` in the standard `(m - 1)`-simplex (allowing nonempty zero-locus `Z(c)`), and any initial state
`t₀ ∈ fiberSimplex c`, there exists `β ∈ [0, 1]` such that `(manyLociOp A)^[n] t₀` converges to
`interleaveVec c (β • c) ∈ fiberFixedPoints A c` as `n → ∞`. -/
theorem tendsto_iterate_manyLociOp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    {t₀ : Fin (2 * m) → ℝ} (ht₀ : t₀ ∈ fiberSimplex c) :
    ∃ β ∈ Set.Icc (0 : ℝ) 1,
      interleaveVec c (β • c) ∈ fiberFixedPoints A c ∧
      Tendsto (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) atTop
        (𝓝 (interleaveVec c (β • c))) := by
  let r : ℕ := Fintype.card {i : Fin m // i ∉ zeroLocus c}
  have hr_eq : r = m - (zeroLocus c).card := card_compl_zeroLocus c
  have hlt : (zeroLocus c).card < m := card_zeroLocus_lt_of_mem_stdSimplex hc
  have hr1 : 1 ≤ r := by omega
  let e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c} := (Fintype.equivFin _).symm
  let c' : Fin r → ℝ := c ∘ Subtype.val ∘ e
  let A' : Matrix (Fin r) (Fin r) ℝ := reducedMatrix A e
  let t₀' : Fin (2 * r) → ℝ := restrictFiberVec e t₀
  have ht₀' : t₀' ∈ fiberSimplex c' := restrictFiberVec_mem_fiberSimplex e ht₀
  have hc' : c' ∈ Set.range fun s : StdSimplex ℝ (Fin r) => ⇑s.weights := by
    dsimp only [c']
    rw [← locusSum_restrictFiberVec e (mem_fiberSimplex_iff.mp ht₀).2]
    exact locusSum_mem_stdSimplex (mem_fiberSimplex_iff.mp ht₀').1
  have hc'_pos : ∀ j : Fin r, 0 < c' j := pos_comp_equiv_compl_zeroLocus hc e
  have hA' : ∀ j k : Fin r, A' j k ∈ Set.Icc 0 1 := reducedMatrix_entries_mem_Icc hA e
  have hposA' : ∀ j k : Fin r, j ≠ k → 0 < A' j k := fun j k hjk ↦ by
    dsimp only [A']
    rw [reducedMatrix_apply]
    exact hposA (e j).1 (e k).1 fun hval ↦ hjk (e.injective (Subtype.ext hval))
  obtain ⟨w', -, -, -, hβ, -, hlim'⟩ :=
    tendsto_iterate_manyLociOp_of_forall_pos hr1 hA' hposA' hc' hc'_pos ht₀'
  let β : ℝ := w' ⬝ᵥ oddProj t₀'
  refine ⟨β, hβ, interleaveVec_smul_mem_fiberFixedPoints A hc hβ, ?_⟩
  rw [tendsto_pi_nhds]
  intro k
  rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_cases hi : i ∈ zeroLocus c
    · have hci0 : c i = 0 := mem_zeroLocus_iff.mp hi
      have hconst : (fun n : ℕ ↦ (((manyLociOp A)^[n]) t₀) (oddIdx i)) = fun _ ↦ 0 :=
        funext fun n ↦ apply_oddIdx_eq_zero_of_mem_zeroLocus
          (mapsTo_iterate_manyLociOp_fiberSimplex hA c n ht₀) hi
      rw [hconst, interleaveVec_oddIdx, Pi.smul_apply, smul_eq_mul, hci0, mul_zero]
      exact tendsto_const_nhds
    · let j : Fin r := e.symm ⟨i, hi⟩
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hcoord (n : ℕ) :
          (((manyLociOp A)^[n]) t₀) (oddIdx i) = (((manyLociOp A')^[n]) t₀') (oddIdx j) := by
        rw [← restrictFiberVec_iterate_manyLociOp hA e ht₀ n, restrictFiberVec_oddIdx, hej]
      simp_rw [hcoord]
      have hlim_j := tendsto_pi_nhds.mp hlim' (oddIdx j)
      simpa [interleaveVec_oddIdx, c', hej, β] using hlim_j
  · by_cases hi : i ∈ zeroLocus c
    · have hci0 : c i = 0 := mem_zeroLocus_iff.mp hi
      have hconst : (fun n : ℕ ↦ (((manyLociOp A)^[n]) t₀) (evenIdx i)) = fun _ ↦ 0 :=
        funext fun n ↦ apply_evenIdx_eq_zero_of_mem_zeroLocus
          (mapsTo_iterate_manyLociOp_fiberSimplex hA c n ht₀) hi
      rw [hconst, interleaveVec_evenIdx, Pi.smul_apply, smul_eq_mul, hci0, mul_zero, sub_zero]
      exact tendsto_const_nhds
    · let j : Fin r := e.symm ⟨i, hi⟩
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hcoord (n : ℕ) :
          (((manyLociOp A)^[n]) t₀) (evenIdx i) = (((manyLociOp A')^[n]) t₀') (evenIdx j) := by
        rw [← restrictFiberVec_iterate_manyLociOp hA e ht₀ n, restrictFiberVec_evenIdx, hej]
      simp_rw [hcoord]
      have hlim_j := tendsto_pi_nhds.mp hlim' (evenIdx j)
      simpa [interleaveVec_evenIdx, c', hej, β] using hlim_j

/-- **Global trajectory limit existence on the standard `(2m - 1)`-simplex**: for every initial
state `t₀` in the standard simplex on `Fin (2 * m)` (when `A i j ∈ [0, 1]` and `A i j > 0` for
`i ≠ j`), the trajectory `(manyLociOp A)^[n] t₀` converges to `interleaveVec (locusSum t₀)
(β • locusSum t₀)` for some `β ∈ [0, 1]`. -/
theorem exists_tendsto_iterate_manyLociOp_of_mem_stdSimplex {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j) {t₀ : Fin (2 * m) → ℝ}
    (ht₀ : t₀ ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) :
    ∃ β ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) atTop
        (𝓝 (interleaveVec (locusSum t₀) (β • locusSum t₀))) := by
  obtain ⟨β, hβ, -, hlim⟩ := tendsto_iterate_manyLociOp hA hposA (locusSum_mem_stdSimplex ht₀)
    (mem_fiberSimplex_iff.mpr ⟨ht₀, rfl⟩)
  exact ⟨β, hβ, hlim⟩

/-- **Asymptotic linkage equilibrium (Section 3)**: along any trajectory `x⁽ⁿ⁾ = (manyLociOp A)^[n]
t₀` starting in `fiberSimplex c`, the recombination flux
`∑ j, A i j * (x⁽ⁿ⁾ (evenIdx i) * x⁽ⁿ⁾ (oddIdx j) - x⁽ⁿ⁾ (oddIdx i) * x⁽ⁿ⁾ (evenIdx j))`
converges to `0` as `n → ∞` for every locus `i : Fin m`. -/
theorem tendsto_recombination_flux_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hposA : ∀ i j : Fin m, i ≠ j → 0 < A i j)
    {c : Fin m → ℝ} (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    {t₀ : Fin (2 * m) → ℝ} (ht₀ : t₀ ∈ fiberSimplex c) (i : Fin m) :
    Tendsto (fun n : ℕ ↦
      ∑ j : Fin m, A i j *
        ((((manyLociOp A)^[n]) t₀) (evenIdx i) * (((manyLociOp A)^[n]) t₀) (oddIdx j) -
         (((manyLociOp A)^[n]) t₀) (oddIdx i) * (((manyLociOp A)^[n]) t₀) (evenIdx j)))
      atTop (𝓝 0) := by
  obtain ⟨β, -, hfix, hlim⟩ := tendsto_iterate_manyLociOp hA hposA hc ht₀
  let xStar := interleaveVec c (β • c)
  have hflux_cont :
      Continuous (fun x : Fin (2 * m) → ℝ ↦
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j))) := by
    fun_prop
  have hflux_lim := hflux_cont.continuousAt.tendsto.comp hlim
  have hflux_zero :
      ∑ j : Fin m, A i j *
        (xStar (evenIdx i) * xStar (oddIdx j) - xStar (oddIdx i) * xStar (evenIdx j)) = 0 := by
    have hodd := congrFun hfix.2 (oddIdx i)
    rw [manyLociOp_oddIdx] at hodd
    linarith
  rwa [hflux_zero] at hflux_lim

/-- **Necessity of off-diagonal positivity in Theorem 2 (Eq. (2.11))**: condition Eq. (2.1)
(`HasPosOffDiagRowSum A`) together with symmetry and `A i j ∈ [0, 1]` is not sufficient for
every trajectory on a strictly positive fiber `fiberSimplex c` to converge to a proportional
fixed point `interleaveVec c (β • c)`. On `Fin 4`, the symmetric block-diagonal interaction
matrix `A = diag([[0, 1], [1, 0]], [[0, 1], [1, 0]])` satisfies `A i j ∈ [0, 1]`, `A.IsSymm`, and
`HasPosOffDiagRowSum A`, yet on the strictly positive barycenter fiber `c = ![1 / 4, 1 / 4, 1 / 4,
1 / 4]`, the point `t₀ = ![1 / 4, 0, 1 / 4, 0, 0, 1 / 4, 0, 1 / 4] ∈ fiberSimplex c` is fixed by
`manyLociOp A` and its trajectory does not converge to `interleaveVec c (β • c)` for any `β`. -/
theorem exists_hasPosOffDiagRowSum_not_tendsto_proportional :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (t₀ : Fin (2 * 4) → ℝ),
      (∀ i j, A i j ∈ Set.Icc 0 1) ∧
      A.IsSymm ∧
      HasPosOffDiagRowSum A ∧
      c ∈ (Set.range fun s : StdSimplex ℝ (Fin 4) => ⇑s.weights) ∧
      (∀ i : Fin 4, 0 < c i) ∧
      t₀ ∈ fiberSimplex c ∧
      manyLociOp A t₀ = t₀ ∧
      ¬ ∃ β : ℝ, Tendsto (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) atTop
        (𝓝 (interleaveVec c (β • c))) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  let t₀ : Fin (2 * 4) → ℝ := ![1 / 4, 0, 1 / 4, 0, 0, 1 / 4, 0, 1 / 4]
  have hA : ∀ i j, A i j ∈ Set.Icc 0 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hrow : HasPosOffDiagRowSum A := by
    rw [hasPosOffDiagRowSum_iff]
    intro i
    have hsum : ∑ j ∈ univ.erase i, A i j = ∑ j : Fin 4, A i j - A i i := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      ring
    rw [hsum, Fin.sum_univ_four]
    fin_cases i <;> norm_num [A]
  have hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin 4) => ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [c], ?_⟩
    rw [Fin.sum_univ_four]
    norm_num [c]
  have hc_pos : ∀ i : Fin 4, 0 < c i := by
    intro i
    fin_cases i <;> norm_num [c]
  have ht₀ : t₀ ∈ fiberSimplex c := by
    rw [mem_fiberSimplex_iff, StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [t₀], ?_⟩, ?_⟩
    · rw [Fin.sum_univ_eight]
      norm_num [t₀]
    · ext i
      fin_cases i <;> simp [locusSum_apply, oddIdx_def, evenIdx_def, t₀, c]
  have hfix : manyLociOp A t₀ = t₀ := by
    refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [manyLociOp_oddIdx, Fin.sum_univ_four]
      fin_cases i <;> simp [oddIdx_def, evenIdx_def, A, t₀]
    · rw [manyLociOp_evenIdx, Fin.sum_univ_four]
      fin_cases i <;> simp [oddIdx_def, evenIdx_def, A, t₀]
  refine ⟨A, c, t₀, hA, hsym, hrow, hc, hc_pos, ht₀, hfix, ?_⟩
  rintro ⟨β, hlim⟩
  have hconst : (fun n : ℕ ↦ ((manyLociOp A)^[n]) t₀) = fun _ ↦ t₀ :=
    funext fun n ↦ Function.iterate_fixed hfix n
  rw [hconst] at hlim
  have heq : t₀ = interleaveVec c (β • c) := tendsto_nhds_unique tendsto_const_nhds hlim
  have h0 := congrFun heq (oddIdx 0)
  have h2 := congrFun heq (oddIdx 2)
  simp only [interleaveVec_oddIdx, Pi.smul_apply, smul_eq_mul] at h0 h2
  simp only [oddIdx_def, t₀, c] at h0 h2
  norm_num at h0 h2
  linarith

end MainLimitTheorem

end Papers.arxiv_2409_19687
