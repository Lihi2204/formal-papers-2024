module

/- Source paper attribution (adapted work):
Title: Adaptive Voronoi-based Column Selection Methods for Interpretable
Dimensionality Reduction
Authors: Maria Emelianenko, Guy B. Oldaker IV
Source: arXiv:2402.07325 (publication date 2024-02-11), https://arxiv.org/abs/2402.07325
Copyright: Copyright (c) 2024 Maria Emelianenko, Guy B. Oldaker IV
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_07325.PartitionedDeim

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Formal Counterexample to Literal Lemma 1

Formal counterexample to the literal statement of `\label{lemma1}` in Section 5 (`main.tex` lines
506–515) of Emelianenko and Oldaker IV, *Adaptive Voronoi-based Column Selection Methods for
Interpretable Dimensionality Reduction* (`arXiv:2402.07325`, 2024-02-11).

We construct an explicit full-row-rank matrix `lemma1CexMatrix : Matrix (Fin 5) (Fin 13) ℝ`
(`rank = 5`), target rank `r = 4 < 5`, and cluster partition `lemma1CexPart : Fin 13 → Fin 2`
splitting the columns into 10 origin-centered columns spanning `ℝ^5` and 3 affine-shifted columns
lying in `span {e₀, e₁, e₂}` (`z₁ = (0, 0, 100, 0, 0)`), and prove:

1. `(lemma1CexPart, U)` and `(lemma1CexPart, ⟨fun _ ↦ 2, U⟩)` are exact fixed points of both
   VQPCA (`vqpcaStep`) and adaptive VQPCA (`adaptVqpcaStep` with `r = 4`), with
   `adaptClusterRanks` selecting `d = (2, 2)` and `∑ i, d i = 4`.
2. Applying `partitionedDeim` to `(lemma1CexMatrix, lemma1CexPart, fun _ ↦ 2)` produces a `5 × 4`
   column-subset matrix `C` whose column rank satisfies `C.rank ≤ 3 < 4` (strictly less than full
   column rank), because the two DEIM columns selected from cluster `0` lie in `span {e₀, e₁}`
   and every column of cluster `1` lies in `span {e₀, e₁, e₂}`.
3. Applying the rank-clamped variant `adaptivePartitionedDeim` yields column count `≤ 3 < 4`.

## Main declarations

* `lemma1CexMatrix`, `lemma1CexPart`, `lemma1CexRanks`, `lemma1CexMatrix_rank`.
* `lemma1Cex_vqpcaStep_fix`, `lemma1Cex_adaptVqpcaStep_fix`.
* `lemma1_counterexample_vqpca`.

## Source correspondence

* Section 5, `\label{lemma1}` (`main.tex` lines 506–515): `lemma1_counterexample_vqpca`.

## Formalization Notes

* `\label{lemma1}` (`main.tex` lines 506–515): see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2402_07325

section Lemma1Counterexample

/-- Explicit `5 × 13` counterexample matrix for literal `\label{lemma1}`: columns `0..9` form
cluster `0` (`±10 e₀, ±5 e₁, ±2 e₂, ±e₃, ±e₄`), and columns `10..12` form cluster `1` inside
the affine plane `x₂ = 100, x₃ = x₄ = 0`. -/
def lemma1CexMatrix : Matrix (Fin 5) (Fin 13) ℝ :=
  Matrix.of ![
    ![10, -10, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, -40],
    ![0, 0, 5, -5, 0, 0, 0, 0, 0, 0, 30, -30, 0],
    ![0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 100, 100, 100],
    ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
  ]

/-- Definitional formula for `lemma1CexMatrix`. -/
theorem lemma1CexMatrix_def :
    lemma1CexMatrix = Matrix.of ![
      ![10, -10, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, -40],
      ![0, 0, 5, -5, 0, 0, 0, 0, 0, 0, 30, -30, 0],
      ![0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 100, 100, 100],
      ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
    ] := rfl

/-- Partition assigning columns `0..9` to cluster `0` and columns `10..12` to cluster `1`. -/
def lemma1CexPart (j : Fin 13) : Fin 2 :=
  if (j : ℕ) < 10 then 0 else 1

/-- Definitional formula for `lemma1CexPart`. -/
theorem lemma1CexPart_def (j : Fin 13) :
    lemma1CexPart j = if (j : ℕ) < 10 then 0 else 1 := rfl

/-- Target cluster rank allocation `d = (2, 2)` (`∑ i, d i = 4 < 5`). -/
def lemma1CexRanks : Fin 2 → ℕ := fun _ ↦ 2

/-- Definitional formula for `lemma1CexRanks`. -/
theorem lemma1CexRanks_def (i : Fin 2) : lemma1CexRanks i = 2 := rfl

private lemma cexPart_card_zero : Fintype.card {j : Fin 13 // lemma1CexPart j = 0} = 10 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun j : Fin 13 ↦ lemma1CexPart j = 0) =
      Finset.univ.filter fun j : Fin 13 ↦ (j : ℕ) < 10 := by
    ext j
    by_cases hlt : (j : ℕ) < 10 <;> simp [lemma1CexPart_def, hlt]
  rw [h]
  decide

private lemma cexPart_card_one : Fintype.card {j : Fin 13 // lemma1CexPart j = 1} = 3 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun j : Fin 13 ↦ lemma1CexPart j = 1) =
      Finset.univ.filter fun j : Fin 13 ↦ ¬ (j : ℕ) < 10 := by
    ext j
    by_cases hlt : (j : ℕ) < 10 <;> simp [lemma1CexPart_def]
  rw [h]
  decide

private lemma sum_cexPart_zero (f : Fin 13 → ℝ) :
    (∑ j : {j : Fin 13 // lemma1CexPart j = 0}, f j.1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 13 ↦ (j : ℕ) < 10), f j := by
  have himg : (Finset.univ : Finset {j : Fin 13 // lemma1CexPart j = 0}).image Subtype.val =
      Finset.univ.filter fun j : Fin 13 ↦ (j : ℕ) < 10 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right, Finset.mem_filter]
    by_cases hlt : (j : ℕ) < 10 <;> simp [lemma1CexPart_def]
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

private lemma sum_cexPart_one (f : Fin 13 → ℝ) :
    (∑ j : {j : Fin 13 // lemma1CexPart j = 1}, f j.1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 13 ↦ ¬ (j : ℕ) < 10), f j := by
  have himg : (Finset.univ : Finset {j : Fin 13 // lemma1CexPart j = 1}).image Subtype.val =
      Finset.univ.filter fun j : Fin 13 ↦ ¬ (j : ℕ) < 10 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right, Finset.mem_filter]
    by_cases hlt : (j : ℕ) < 10 <;> simp [lemma1CexPart_def]
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

/-- Each cluster of `lemma1CexPart` has at least `lemma1CexRanks i = 2` columns (`10` and `3`). -/
theorem lemma1CexRanks_le_card :
    ∀ i : Fin 2, lemma1CexRanks i ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = i} := by
  intro i
  fin_cases i
  · change 2 ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 0}
    rw [cexPart_card_zero]; norm_num
  · change 2 ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 1}
    rw [cexPart_card_one]; norm_num

/-- Each cluster target rank `lemma1CexRanks i = 2` is at most the row dimension `5`. -/
theorem lemma1CexRanks_le_dim : ∀ i : Fin 2, lemma1CexRanks i ≤ 5 := fun _ ↦ by
  rw [lemma1CexRanks_def]; norm_num

/-- `lemma1CexMatrix` has full row rank `5` (exceeding target rank `r = 4`). -/
theorem lemma1CexMatrix_rank : lemma1CexMatrix.rank = 5 := by
  refine le_antisymm ?_ ?_
  · simpa using lemma1CexMatrix.rank_le_card_height
  · have hsurj : Function.Surjective lemma1CexMatrix.mulVecLin := fun y ↦ by
      let v : Fin 13 → ℝ := ![y 0 / 10, 0, y 1 / 5, 0, y 2 / 2, 0, y 3, 0, y 4, 0, 0, 0, 0]
      refine ⟨v, funext fun row ↦ ?_⟩
      change (∑ j : Fin 13, lemma1CexMatrix row j * v j) = y row
      fin_cases row <;>
        simp [lemma1CexMatrix_def, v, Fin.sum_univ_succ] <;> ring
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
    simp

private lemma cexClusterMean_zero : clusterMean lemma1CexMatrix lemma1CexPart 0 = 0 := by
  rw [clusterMean_def, cexPart_card_zero]
  simp only [Nat.ofNat_pos, ↓reduceIte]
  ext row
  have hsum : (∑ j : {j : Fin 13 // lemma1CexPart j = 0}, lemma1CexMatrix row j.1) = 0 := by
    rw [sum_cexPart_zero]
    fin_cases row <;>
      norm_num [lemma1CexMatrix_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsum, mul_zero, Pi.zero_apply]

private lemma cexClusterMean_one :
    clusterMean lemma1CexMatrix lemma1CexPart 1 = ![0, 0, 100, 0, 0] := by
  rw [clusterMean_def, cexPart_card_one]
  simp only [Nat.ofNat_pos, ↓reduceIte]
  ext row
  have hsum : (∑ j : {j : Fin 13 // lemma1CexPart j = 1}, lemma1CexMatrix row j.1) =
      (![0, 0, 300, 0, 0] : Fin 5 → ℝ) row := by
    rw [sum_cexPart_one]
    fin_cases row <;>
      norm_num [lemma1CexMatrix_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsum]
  fin_cases row <;> norm_num

private noncomputable def cexCenteredBlock (i : Fin 2) :
    Matrix (Fin 5) {j : Fin 13 // lemma1CexPart j = i} ℝ :=
  matrixSubCol (clusterMatrix lemma1CexMatrix lemma1CexPart i)
    (clusterMean lemma1CexMatrix lemma1CexPart i)

private lemma cexGram_zero :
    cexCenteredBlock 0 * (cexCenteredBlock 0)ᵀ = Matrix.diagonal ![200, 50, 8, 2, 2] := by
  ext r s
  rw [Matrix.mul_apply]
  have hterm (j : {j : Fin 13 // lemma1CexPart j = 0}) :
      cexCenteredBlock 0 r j * (cexCenteredBlock 0)ᵀ j s =
        lemma1CexMatrix r j.1 * lemma1CexMatrix s j.1 := by
    simp [cexCenteredBlock, matrixSubCol_apply, clusterMatrix_apply, cexClusterMean_zero]
  have hsum : (∑ j : {j : Fin 13 // lemma1CexPart j = 0},
      cexCenteredBlock 0 r j * (cexCenteredBlock 0)ᵀ j s) =
      ∑ j : {j : Fin 13 // lemma1CexPart j = 0},
        lemma1CexMatrix r j.1 * lemma1CexMatrix s j.1 :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, sum_cexPart_zero (fun j ↦ lemma1CexMatrix r j * lemma1CexMatrix s j)]
  fin_cases r <;> fin_cases s <;>
    norm_num [lemma1CexMatrix_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter]

private lemma cexGram_one :
    cexCenteredBlock 1 * (cexCenteredBlock 1)ᵀ = Matrix.diagonal ![2400, 1800, 0, 0, 0] := by
  ext r s
  rw [Matrix.mul_apply]
  have hterm (j : {j : Fin 13 // lemma1CexPart j = 1}) :
      cexCenteredBlock 1 r j * (cexCenteredBlock 1)ᵀ j s =
        (lemma1CexMatrix r j.1 - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) r) *
          (lemma1CexMatrix s j.1 - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) s) := by
    simp [cexCenteredBlock, matrixSubCol_apply, clusterMatrix_apply, cexClusterMean_one]
  have hsum : (∑ j : {j : Fin 13 // lemma1CexPart j = 1},
      cexCenteredBlock 1 r j * (cexCenteredBlock 1)ᵀ j s) =
      ∑ j : {j : Fin 13 // lemma1CexPart j = 1},
        (lemma1CexMatrix r j.1 - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) r) *
          (lemma1CexMatrix s j.1 - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) s) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, sum_cexPart_one (fun j ↦
    (lemma1CexMatrix r j - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) r) *
      (lemma1CexMatrix s j - (![0, 0, 100, 0, 0] : Fin 5 → ℝ) s))]
  fin_cases r <;> fin_cases s <;>
    norm_num [lemma1CexMatrix_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter]

private lemma singularValues_sq_of_gram_diagonal {c : Type*} [Fintype c] [DecidableEq c]
    (Y : Matrix (Fin 5) c ℝ) (lam : Fin 5 → ℝ)
    (hanti : Antitone lam) (hgram : Y * Yᵀ = Matrix.diagonal lam) :
    ∀ t : Fin 5, ((Matrix.toEuclideanLin Y).singularValues t) ^ 2 = lam t := by
  intro t
  let e : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
    EuclideanSpace.basisFun (Fin 5) ℝ
  have hadj :
      (Matrix.toEuclideanLin Yᵀ).singularValues = (Matrix.toEuclideanLin Y).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hcomp : LinearMap.adjoint Yᵀ.toEuclideanLin ∘ₗ Yᵀ.toEuclideanLin =
      (Y * Yᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      ← Matrix.toLpLin_mul_same]
  have heig : ∀ k : Fin 5,
      (LinearMap.adjoint Yᵀ.toEuclideanLin ∘ₗ Yᵀ.toEuclideanLin) (e k) = lam k • e k := by
    intro k
    rw [hcomp, hgram]
    ext row
    simp only [e, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    rw [Finset.sum_eq_single k]
    · rcases eq_or_ne row k with rfl | hrk
      · simp
      · simp [hrk]
    · intro x _ hxk; simp [hxk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsq := Yᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig t
  rw [hadj] at hsq
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsq

private lemma cexSingularValues_zero (t : Fin 5) :
    ((Matrix.toEuclideanLin (cexCenteredBlock 0)).singularValues t) ^ 2 =
      (![200, 50, 8, 2, 2] : Fin 5 → ℝ) t :=
  singularValues_sq_of_gram_diagonal (cexCenteredBlock 0) ![200, 50, 8, 2, 2]
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num)
    cexGram_zero t

private lemma cexSingularValues_one (t : Fin 5) :
    ((Matrix.toEuclideanLin (cexCenteredBlock 1)).singularValues t) ^ 2 =
      (![2400, 1800, 0, 0, 0] : Fin 5 → ℝ) t :=
  singularValues_sq_of_gram_diagonal (cexCenteredBlock 1) ![2400, 1800, 0, 0, 0]
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num)
    cexGram_one t

private lemma cexAdaptClusterRanks : adaptClusterRanks cexCenteredBlock 4 = lemma1CexRanks := by
  classical
  let s : Fin 2 → Fin 5 → ℝ := fun i j ↦
    let : DecidableEq {j : Fin 13 // lemma1CexPart j = i} :=
      Classical.decEq {j : Fin 13 // lemma1CexPart j = i}
    (Matrix.toEuclideanLin (cexCenteredBlock i)).singularValues j
  let π := clusterSingularOrderEquiv s
  have hsq_eq (i : Fin 2) (j : Fin 5) :
      s i j ^ 2 = ((Matrix.toEuclideanLin (cexCenteredBlock i)).singularValues j) ^ 2 := by
    dsimp only [s]
    have hinst := Subsingleton.elim
      (Classical.decEq {j : Fin 13 // lemma1CexPart j = i}) inferInstance
    rw [hinst]
  have hnn (i : Fin 2) (j : Fin 5) : 0 ≤ s i j := by
    dsimp only [s]
    exact (Matrix.toEuclideanLin (cexCenteredBlock i)).singularValues_nonneg j
  have hgt_iff (i : Fin 2) (j : Fin 5) : Real.sqrt 8 < s i j ↔ (j : ℕ) < 2 := by
    have hlt_sq : Real.sqrt 8 < s i j ↔ (8 : ℝ) < s i j ^ 2 := by
      constructor
      · intro h
        have h' := sq_lt_sq' (by linarith [Real.sqrt_nonneg 8]) h
        rwa [Real.sq_sqrt (by norm_num)] at h'
      · intro h
        by_contra hle
        push Not at hle
        have hsq : s i j ^ 2 ≤ Real.sqrt 8 ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (hnn i j), abs_of_nonneg (Real.sqrt_nonneg 8)]; exact hle)
        rw [Real.sq_sqrt (by norm_num)] at hsq
        linarith
    rw [hlt_sq, hsq_eq]
    fin_cases i
    · change 8 < ((Matrix.toEuclideanLin (cexCenteredBlock 0)).singularValues j) ^ 2 ↔ (j : ℕ) < 2
      rw [cexSingularValues_zero]
      fin_cases j <;> norm_num
    · change 8 < ((Matrix.toEuclideanLin (cexCenteredBlock 1)).singularValues j) ^ 2 ↔ (j : ℕ) < 2
      rw [cexSingularValues_one]
      fin_cases j <;> norm_num
  have hanti : Antitone (fun t : Fin 10 ↦ s (π t).1 (π t).2) := by
    intro a b hab
    have hle : ((singularOrderIso s a).1) ≤ ((singularOrderIso s b).1) :=
      (singularOrderIso s).monotone hab
    have ha := (Finset.mem_image.mp ((singularOrderIso s a).2)).choose_spec.2
    have hb := (Finset.mem_image.mp ((singularOrderIso s b).2)).choose_spec.2
    have ha_eq : singularKey s (π a) = (singularOrderIso s a).1 := ha
    have hb_eq : singularKey s (π b) = (singularOrderIso s b).1 := hb
    rw [← ha_eq, ← hb_eq, singularKey_def, singularKey_def, Prod.Lex.toLex_le_toLex] at hle
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt (OrderDual.ofDual_lt_ofDual.mp hlt)
    · exact le_of_eq (OrderDual.ofDual_inj.mp heq).symm
  have hlt_of_gt : ∀ p q : Fin 2 × Fin 5,
      Real.sqrt 8 < s p.1 p.2 → ¬ Real.sqrt 8 < s q.1 q.2 → π.symm p < π.symm q := by
    intro p q hp hq
    by_contra hge
    have hle_s : s (π (π.symm p)).1 (π (π.symm p)).2 ≤
        s (π (π.symm q)).1 (π (π.symm q)).2 := hanti (not_lt.mp hge)
    simp only [Equiv.apply_symm_apply] at hle_s
    exact hq (lt_of_lt_of_le hp hle_s)
  let hiSet := Finset.univ.filter fun p : Fin 2 × Fin 5 ↦ (p.2 : ℕ) < 2
  let loSet := Finset.univ.filter fun p : Fin 2 × Fin 5 ↦ ¬ (p.2 : ℕ) < 2
  have hhi_card : hiSet.card = 4 := by decide
  have hlo_card : loSet.card = 6 := by decide
  have hlt4_iff (p : Fin 2 × Fin 5) : (π.symm p : ℕ) < 4 ↔ (p.2 : ℕ) < 2 := by
    constructor
    · intro hlt
      by_contra hnot
      have hp_not : ¬ Real.sqrt 8 < s p.1 p.2 := fun h ↦ hnot ((hgt_iff p.1 p.2).mp h)
      have hsub : hiSet ⊆
          Finset.univ.filter fun q : Fin 2 × Fin 5 ↦ (π.symm q : ℕ) < (π.symm p : ℕ) := by
        intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        exact hlt_of_gt q p ((hgt_iff q.1 q.2).mpr (Finset.mem_filter.mp hq).2) hp_not
      have hcard := Finset.card_le_card hsub
      have hfilt : (Finset.univ.filter fun q : Fin 2 × Fin 5 ↦
          (π.symm q : ℕ) < (π.symm p : ℕ)).card = (π.symm p : ℕ) := by
        have himg : (Finset.univ.filter fun q : Fin 2 × Fin 5 ↦
            (π.symm q : ℕ) < (π.symm p : ℕ)).image π.symm =
            Finset.univ.filter fun t : Fin 10 ↦ (t : ℕ) < (π.symm p : ℕ) := by
          ext t
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun ht ↦ ⟨π t, by simpa using ht, by simp⟩⟩
        rw [← Finset.card_image_of_injective _ π.symm.injective, himg, Fin.card_filter_val_lt,
          min_eq_right (π.symm p).isLt.le]
      rw [hhi_card, hfilt] at hcard
      omega
    · intro hp
      by_contra hge
      have hp_gt : Real.sqrt 8 < s p.1 p.2 := (hgt_iff p.1 p.2).mpr hp
      have hsub : loSet ⊆ Finset.univ.filter fun q : Fin 2 × Fin 5 ↦ 4 ≤ (π.symm q : ℕ) := by
        intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        have hq_not : ¬ Real.sqrt 8 < s q.1 q.2 :=
          fun h ↦ (Finset.mem_filter.mp hq).2 ((hgt_iff q.1 q.2).mp h)
        have hlt_q : π.symm p < π.symm q := hlt_of_gt p q hp_gt hq_not
        exact le_trans (not_lt.mp hge) (le_of_lt hlt_q)
      have hfilt : (Finset.univ.filter fun q : Fin 2 × Fin 5 ↦ 4 ≤ (π.symm q : ℕ)).card = 6 := by
        have himg : (Finset.univ.filter fun q : Fin 2 × Fin 5 ↦ 4 ≤ (π.symm q : ℕ)).image π.symm =
            Finset.univ.filter fun t : Fin 10 ↦ 4 ≤ (t : ℕ) := by
          ext t
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun ht ↦ ⟨π t, by simpa using ht, by simp⟩⟩
        rw [← Finset.card_image_of_injective _ π.symm.injective, himg]
        decide
      have hp_not_lo : p ∉ loSet := by simp [loSet]; omega
      have hssub : loSet ⊂ Finset.univ.filter fun q : Fin 2 × Fin 5 ↦ 4 ≤ (π.symm q : ℕ) :=
        ⟨hsub, fun hrev ↦
          hp_not_lo (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ p, not_lt.mp hge⟩))⟩
      have hscard := Finset.card_lt_card hssub
      rw [hlo_card, hfilt] at hscard
      omega
  ext i
  rw [adaptClusterRanks_def, lemma1CexRanks_def]
  have hs_eq : (fun (i : Fin 2) (j : Fin 5) ↦
      let : DecidableEq {j : Fin 13 // lemma1CexPart j = i} :=
        Classical.decEq {j : Fin 13 // lemma1CexPart j = i}
      (Matrix.toEuclideanLin (cexCenteredBlock i)).singularValues j) = s := rfl
  rw [hs_eq]
  dsimp only
  have hfilt :
      (Finset.univ.filter fun j : Fin 5 ↦ ((clusterSingularOrderEquiv s).symm (i, j) : ℕ) < 4) =
        Finset.univ.filter fun j : Fin 5 ↦ (j : ℕ) < 2 := by
    ext j
    simp [π, hlt4_iff (i, j)]
  rw [hfilt]
  decide

private lemma proj_diag_top_two_of_gram {c : Type*} [Fintype c]
    (Y : Matrix (Fin 5) c ℝ) (lam : Fin 5 → ℝ)
    (hanti : Antitone lam) (hstrict0 : lam 1 < lam 0) (hstrict1 : lam 2 < lam 1)
    (hgram : Y * Yᵀ = Matrix.diagonal lam) :
    topLeftSingularCols Y (by norm_num : 2 ≤ 5) *
        (topLeftSingularCols Y (by norm_num : 2 ≤ 5))ᵀ =
      Matrix.diagonal ![1, 1, 0, 0, 0] := by
  classical
  let U := topLeftSingularCols Y (by norm_num : 2 ≤ 5)
  have hU : Uᵀ * U = 1 := transpose_topLeftSingularCols_mul_self Y _
  have heig := mul_transpose_mul_topLeftSingularCols Y (by norm_num : 2 ≤ 5)
  have hσ := singularValues_sq_of_gram_diagonal Y lam hanti hgram
  rw [hgram] at heig
  have hcol0_zero : ∀ row : Fin 5, row ≠ 0 → U row 0 = 0 := by
    intro row hrow
    have hpt := congrFun (congrFun heig row) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hpt
    have hσ0 : ((Matrix.toEuclideanLin Y).singularValues (0 : Fin 2)) ^ 2 = lam 0 := hσ 0
    rw [hσ0] at hpt
    have hne : lam row ≠ lam 0 := by
      fin_cases row
      · exact absurd rfl hrow
      · exact hstrict0.ne
      · exact (lt_of_le_of_lt (hanti (by decide : (1 : Fin 5) ≤ 2)) hstrict0).ne
      · exact (lt_of_le_of_lt (hanti (by decide : (1 : Fin 5) ≤ 3)) hstrict0).ne
      · exact (lt_of_le_of_lt (hanti (by decide : (1 : Fin 5) ≤ 4)) hstrict0).ne
    have hmul : (lam row - lam 0) * U row 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hcol1_zero : ∀ row : Fin 5, row ≠ 1 → U row 1 = 0 := by
    intro row hrow
    have hpt := congrFun (congrFun heig row) 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hpt
    have hσ1 : ((Matrix.toEuclideanLin Y).singularValues (1 : Fin 2)) ^ 2 = lam 1 := hσ 1
    rw [hσ1] at hpt
    have hne : lam row ≠ lam 1 := by
      fin_cases row
      · exact hstrict0.ne'
      · exact absurd rfl hrow
      · exact hstrict1.ne
      · exact (lt_of_le_of_lt (hanti (by decide : (2 : Fin 5) ≤ 3)) hstrict1).ne
      · exact (lt_of_le_of_lt (hanti (by decide : (2 : Fin 5) ≤ 4)) hstrict1).ne
    have hmul : (lam row - lam 1) * U row 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have h00_sq : U 0 0 ^ 2 = 1 := by
    have hpt := congrFun (congrFun hU 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_five] at hpt
    simp only [Matrix.transpose_apply] at hpt
    rw [hcol0_zero 1 (by decide), hcol0_zero 2 (by decide), hcol0_zero 3 (by decide),
      hcol0_zero 4 (by decide)] at hpt
    linarith
  have h11_sq : U 1 1 ^ 2 = 1 := by
    have hpt := congrFun (congrFun hU 1) 1
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_five] at hpt
    simp only [Matrix.transpose_apply] at hpt
    rw [hcol1_zero 0 (by decide), hcol1_zero 2 (by decide), hcol1_zero 3 (by decide),
      hcol1_zero 4 (by decide)] at hpt
    linarith
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply]
  have h00_mul : U 0 0 * U 0 0 = 1 := by linarith [h00_sq]
  have h11_mul : U 1 1 * U 1 1 = 1 := by linarith [h11_sq]
  have hU_entry : ∀ r c, topLeftSingularCols Y (by norm_num : 2 ≤ 5) r c = U r c := fun _ _ ↦ rfl
  simp_rw [hU_entry]
  fin_cases r <;> fin_cases s
  · simp [hcol1_zero 0 (by decide), h00_mul]
  · simp [hcol0_zero 1 (by decide), hcol1_zero 0 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 1 (by decide), hcol1_zero 0 (by decide)]
  · simp [hcol0_zero 1 (by decide), h11_mul]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 2 (by decide), hcol1_zero 2 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 3 (by decide), hcol1_zero 3 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]
  · simp [hcol0_zero 4 (by decide), hcol1_zero 4 (by decide)]

private lemma cexCentroids_proj_zero :
    let U0 := topLeftSingularCols (cexCenteredBlock 0) (by norm_num : 2 ≤ 5)
    U0 * U0ᵀ = Matrix.diagonal ![1, 1, 0, 0, 0] :=
  proj_diag_top_two_of_gram (cexCenteredBlock 0) ![200, 50, 8, 2, 2]
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num)
    (by norm_num) (by norm_num) cexGram_zero

private lemma cexCentroids_proj_one :
    let U1 := topLeftSingularCols (cexCenteredBlock 1) (by norm_num : 2 ≤ 5)
    U1 * U1ᵀ = Matrix.diagonal ![1, 1, 0, 0, 0] :=
  proj_diag_top_two_of_gram (cexCenteredBlock 1) ![2400, 1800, 0, 0, 0]
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num)
    (by norm_num) (by norm_num) cexGram_one

private lemma cexVoronoiDist_zero (x : Fin 5 → ℝ) :
    voronoiDist (updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks
      lemma1CexRanks_le_dim (clusterMean lemma1CexMatrix lemma1CexPart) 0)
      (clusterMean lemma1CexMatrix lemma1CexPart 0) x =
      x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [voronoiDist_def, updateCentroidsFixed_def]
  have hP : topLeftSingularCols (cexCenteredBlock 0) (lemma1CexRanks_le_dim 0) *
      (topLeftSingularCols (cexCenteredBlock 0) (lemma1CexRanks_le_dim 0))ᵀ =
      Matrix.diagonal ![1, 1, 0, 0, 0] := cexCentroids_proj_zero
  change ‖WithLp.toLp 2 ((1 - topLeftSingularCols (cexCenteredBlock 0) (lemma1CexRanks_le_dim 0) *
      (topLeftSingularCols (cexCenteredBlock 0) (lemma1CexRanks_le_dim 0))ᵀ) *ᵥ
      (x - clusterMean lemma1CexMatrix lemma1CexPart 0))‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
  rw [hP, cexClusterMean_zero, sub_zero, EuclideanSpace.norm_sq_eq]
  have hv : (1 - Matrix.diagonal (![1, 1, 0, 0, 0] : Fin 5 → ℝ)) *ᵥ x = ![0, 0, x 2, x 3, x 4] := by
    ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  rw [hv, Fin.sum_univ_five]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma cexVoronoiDist_one (x : Fin 5 → ℝ) :
    voronoiDist (updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks
      lemma1CexRanks_le_dim (clusterMean lemma1CexMatrix lemma1CexPart) 1)
      (clusterMean lemma1CexMatrix lemma1CexPart 1) x =
      (x 2 - 100) ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [voronoiDist_def, updateCentroidsFixed_def]
  have hP : topLeftSingularCols (cexCenteredBlock 1) (lemma1CexRanks_le_dim 1) *
      (topLeftSingularCols (cexCenteredBlock 1) (lemma1CexRanks_le_dim 1))ᵀ =
      Matrix.diagonal ![1, 1, 0, 0, 0] := cexCentroids_proj_one
  change ‖WithLp.toLp 2 ((1 - topLeftSingularCols (cexCenteredBlock 1) (lemma1CexRanks_le_dim 1) *
      (topLeftSingularCols (cexCenteredBlock 1) (lemma1CexRanks_le_dim 1))ᵀ) *ᵥ
      (x - clusterMean lemma1CexMatrix lemma1CexPart 1))‖ ^ 2 =
      (x 2 - 100) ^ 2 + x 3 ^ 2 + x 4 ^ 2
  rw [hP, cexClusterMean_one, EuclideanSpace.norm_sq_eq]
  have hv : (1 - Matrix.diagonal (![1, 1, 0, 0, 0] : Fin 5 → ℝ)) *ᵥ
      (x - ![0, 0, 100, 0, 0]) = ![0, 0, x 2 - 100, x 3, x 4] := by
    ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  rw [hv, Fin.sum_univ_five]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma cexFindVoronoiSets_eq :
    findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix lemma1CexRanks
      (updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_dim
        (clusterMean lemma1CexMatrix lemma1CexPart))
      (clusterMean lemma1CexMatrix lemma1CexPart) = lemma1CexPart := by
  ext j
  set U := updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_dim
    (clusterMean lemma1CexMatrix lemma1CexPart)
  set z := clusterMean lemma1CexMatrix lemma1CexPart
  let x : Fin 5 → ℝ := fun row ↦ lemma1CexMatrix row j
  have hd0 : voronoiDist (U 0) (z 0) x = x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := cexVoronoiDist_zero x
  have hd1 : voronoiDist (U 1) (z 1) x = (x 2 - 100) ^ 2 + x 3 ^ 2 + x 4 ^ 2 := cexVoronoiDist_one x
  have hres_mem : findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix lemma1CexRanks U z j = 0 ∨
      findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix lemma1CexRanks U z j = 1 := by
    generalize hidx :
      findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix lemma1CexRanks U z j = idx
    fin_cases idx <;> simp
  have hlt_0 : (j : ℕ) < 10 → voronoiDist (U 0) (z 0) x < voronoiDist (U 1) (z 1) x := by
    intro hlt
    rw [hd0, hd1]
    dsimp only [x]
    fin_cases j <;> simp_all [lemma1CexMatrix_def] <;> norm_num
  have hlt_1 : ¬ (j : ℕ) < 10 → voronoiDist (U 1) (z 1) x < voronoiDist (U 0) (z 0) x := by
    intro hge
    rw [hd0, hd1]
    dsimp only [x]
    fin_cases j <;> simp_all [lemma1CexMatrix_def]
  by_cases hlt : (j : ℕ) < 10
  · have hcmp := hlt_0 hlt
    have hmin : voronoiDist (U (findVoronoiSets (by norm_num : 0 < 2)
          lemma1CexMatrix lemma1CexRanks U z j))
        (z (findVoronoiSets (by norm_num : 0 < 2)
          lemma1CexMatrix lemma1CexRanks U z j)) x ≤ voronoiDist (U 0) (z 0) x :=
      voronoiDist_findVoronoiSets_le _ _ _ _ _ _ 0
    rcases hres_mem with h0 | h1
    · rw [h0]; simp [lemma1CexPart_def, hlt]
    · rw [h1] at hmin; linarith
  · have hcmp := hlt_1 hlt
    have hmin : voronoiDist (U (findVoronoiSets (by norm_num : 0 < 2)
          lemma1CexMatrix lemma1CexRanks U z j))
        (z (findVoronoiSets (by norm_num : 0 < 2)
          lemma1CexMatrix lemma1CexRanks U z j)) x ≤ voronoiDist (U 1) (z 1) x :=
      voronoiDist_findVoronoiSets_le _ _ _ _ _ _ 1
    rcases hres_mem with h0 | h1
    · rw [h0] at hmin; linarith
    · rw [h1]; simp [lemma1CexPart_def, hlt]

/-- `(lemma1CexPart, U)` is an exact fixed point of fixed-rank VQPCA (`vqpcaStep`). -/
theorem lemma1Cex_vqpcaStep_fix :
    let U := updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks
      lemma1CexRanks_le_dim (clusterMean lemma1CexMatrix lemma1CexPart)
    vqpcaStep (by norm_num : 0 < 2) lemma1CexMatrix lemma1CexRanks lemma1CexRanks_le_dim
      (lemma1CexPart, U) = (lemma1CexPart, U) := by
  intro U
  rw [vqpcaStep_def]
  exact Prod.ext cexFindVoronoiSets_eq rfl

private lemma adaptCexState_eq :
    (⟨adaptClusterRanks cexCenteredBlock 4, adaptCentroids cexCenteredBlock 4⟩ :
        Σ d : Fin 2 → ℕ, ∀ i : Fin 2, Matrix (Fin 5) (Fin (d i)) ℝ) =
      ⟨lemma1CexRanks, updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks
        lemma1CexRanks_le_dim (clusterMean lemma1CexMatrix lemma1CexPart)⟩ := by
  have hcast : ∀ (d : Fin 2 → ℕ) (hd : d = lemma1CexRanks)
      (f : ∀ i : Fin 2, Matrix (Fin 5) (Fin (d i)) ℝ)
      (g : ∀ i : Fin 2, Matrix (Fin 5) (Fin (lemma1CexRanks i)) ℝ),
      (∀ i, HEq (f i) (g i)) → (⟨d, f⟩ : Σ d : Fin 2 → ℕ, ∀ i, Matrix (Fin 5) (Fin (d i)) ℝ) =
        ⟨lemma1CexRanks, g⟩ := by
    rintro d rfl f g hfg
    congr 1
    exact funext fun i ↦ eq_of_heq (hfg i)
  refine hcast _ cexAdaptClusterRanks _ _ fun i ↦ ?_
  rw [adaptCentroids_def, updateCentroidsFixed_def]
  change HEq (topLeftSingularCols (cexCenteredBlock i) (adaptClusterRanks_le cexCenteredBlock 4 i))
    (topLeftSingularCols (cexCenteredBlock i) (by norm_num : 2 ≤ 5))
  have hd_i : adaptClusterRanks cexCenteredBlock 4 i = 2 := by
    rw [cexAdaptClusterRanks, lemma1CexRanks_def]
  have htop_heq : ∀ (k : ℕ) (hk : k ≤ 5) (hk_eq : k = 2),
      HEq (topLeftSingularCols (cexCenteredBlock i) hk)
        (topLeftSingularCols (cexCenteredBlock i) (by norm_num : 2 ≤ 5)) := by
    rintro k hk rfl
    rfl
  exact htop_heq _ _ hd_i

/-- `(lemma1CexPart, ⟨lemma1CexRanks, U⟩)` is an exact fixed point of adaptive VQPCA
(`adaptVqpcaStep` with `r = 4`). -/
theorem lemma1Cex_adaptVqpcaStep_fix :
    let U := updateCentroidsFixed lemma1CexMatrix lemma1CexPart lemma1CexRanks
      lemma1CexRanks_le_dim (clusterMean lemma1CexMatrix lemma1CexPart)
    adaptVqpcaStep (by norm_num : 0 < 2) lemma1CexMatrix 4
      (lemma1CexPart, ⟨lemma1CexRanks, U⟩) = (lemma1CexPart, ⟨lemma1CexRanks, U⟩) := by
  intro U
  rw [adaptVqpcaStep_def]
  have hpart :
      findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix
        (adaptClusterRanks cexCenteredBlock 4) (adaptCentroids cexCenteredBlock 4)
        (clusterMean lemma1CexMatrix lemma1CexPart) = lemma1CexPart := by
    have hsigma := adaptCexState_eq
    have heq_f : ∀ (d : Fin 2 → ℕ) (f : ∀ i : Fin 2, Matrix (Fin 5) (Fin (d i)) ℝ),
        (⟨d, f⟩ : Σ d : Fin 2 → ℕ, ∀ i, Matrix (Fin 5) (Fin (d i)) ℝ) =
          ⟨lemma1CexRanks, U⟩ →
        findVoronoiSets (by norm_num : 0 < 2) lemma1CexMatrix d f
          (clusterMean lemma1CexMatrix lemma1CexPart) = lemma1CexPart := by
      rintro d f heq
      cases heq
      exact cexFindVoronoiSets_eq
    exact heq_f _ _ hsigma
  exact Prod.ext hpart adaptCexState_eq

private lemma lemma1CexMatrix_row3_row4_zero_of_part1 (j : Fin 13) (hj : lemma1CexPart j = 1) :
    lemma1CexMatrix 3 j = 0 ∧ lemma1CexMatrix 4 j = 0 := by
  have hj10 : ¬ (j : ℕ) < 10 := by
    intro hlt
    simp [lemma1CexPart_def, hlt] at hj
  fin_cases j <;> simp_all [lemma1CexMatrix_def]

private lemma lemma1Cex_block0_cols_zero_outside :
    let hd_col : 2 ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 0} := lemma1CexRanks_le_card 0
    let V0 := clusterMatrix lemma1CexMatrix lemma1CexPart 0
    let W0 := topRightSingularCols V0 hd_col
    (∀ col : {j : Fin 13 // lemma1CexPart j = 0}, (2 : ℕ) ≤ (col.1 : ℕ) → W0 col 0 = 0) ∧
      (∀ col : {j : Fin 13 // lemma1CexPart j = 0},
        (col.1 : ℕ) ≠ 2 → (col.1 : ℕ) ≠ 3 → W0 col 1 = 0) := by
  intro hd_col V0 W0
  let hc : Module.finrank ℝ (EuclideanSpace ℝ {j : Fin 13 // lemma1CexPart j = 0}) =
      Fintype.card {j : Fin 13 // lemma1CexPart j = 0} := finrank_euclideanSpace
  let v := V0.toEuclideanLin.rightSingularBasis
  have hGram0 : V0 * V0ᵀ = Matrix.diagonal ![200, 50, 8, 2, 2] := by
    simpa [V0, cexCenteredBlock, cexClusterMean_zero] using cexGram_zero
  have hσ0 : (Matrix.toEuclideanLin V0).singularValues 0 = Real.sqrt 200 := by
    have hsq : ((Matrix.toEuclideanLin V0).singularValues 0) ^ 2 = 200 := by
      simpa [V0, cexCenteredBlock, cexClusterMean_zero] using cexSingularValues_zero 0
    rw [← hsq, Real.sqrt_sq ((Matrix.toEuclideanLin V0).singularValues_nonneg 0)]
  have hσ1 : (Matrix.toEuclideanLin V0).singularValues 1 = Real.sqrt 50 := by
    have hsq : ((Matrix.toEuclideanLin V0).singularValues 1) ^ 2 = 50 := by
      simpa [V0, cexCenteredBlock, cexClusterMean_zero] using cexSingularValues_zero 1
    rw [← hsq, Real.sqrt_sq ((Matrix.toEuclideanLin V0).singularValues_nonneg 1)]
  have hleft_row (t : Fin 2) :
      let u := V0.toEuclideanLin.leftSingularVector (Fin.cast hc.symm (Fin.castLE hd_col t))
      ∀ row : Fin 5, row ≠ ⟨t.1, by omega⟩ → u.ofLp row = 0 := by
    intro u row hrow
    have hself : (V0 * V0ᵀ).toEuclideanLin u =
        ((Matrix.toEuclideanLin V0).singularValues t ^ 2) • u := by
      have h1 : V0.toEuclideanLin ∘ₗ LinearMap.adjoint V0.toEuclideanLin =
          (V0 * V0ᵀ).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same]
      have hadj1 := V0.toEuclideanLin.adjoint_leftSingularVector
        (Fin.cast hc.symm (Fin.castLE hd_col t))
      have hfwd1 := V0.toEuclideanLin.apply_rightSingularBasis
        (Fin.cast hc.symm (Fin.castLE hd_col t))
      have hsval : (Fin.cast hc.symm (Fin.castLE hd_col t) : ℕ) = (t : ℕ) := rfl
      have hlval : V0.toEuclideanLin (v (Fin.cast hc.symm (Fin.castLE hd_col t))) =
          (Matrix.toEuclideanLin V0).singularValues t • u := by
        simpa [u, v, hsval] using hfwd1
      have hadj2 : LinearMap.adjoint V0.toEuclideanLin u =
          (Matrix.toEuclideanLin V0).singularValues t •
            v (Fin.cast hc.symm (Fin.castLE hd_col t)) := by
        simp [u, v]
      calc (V0 * V0ᵀ).toEuclideanLin u
          = V0.toEuclideanLin (LinearMap.adjoint V0.toEuclideanLin u) := by
            rw [← LinearMap.comp_apply, h1]
        _ = (Matrix.toEuclideanLin V0).singularValues t •
              V0.toEuclideanLin (v (Fin.cast hc.symm (Fin.castLE hd_col t))) := by
            rw [hadj2, map_smul]
        _ = ((Matrix.toEuclideanLin V0).singularValues t ^ 2) • u := by
            rw [hlval, smul_smul, sq]
    rw [hGram0] at hself
    have hpt := congrArg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp row) hself
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul] at hpt
    have hpt' : (![200, 50, 8, 2, 2] : Fin 5 → ℝ) row * u.ofLp row =
        ((Matrix.toEuclideanLin V0).singularValues t) ^ 2 * u.ofLp row := by
      have hsum_single : (∑ i : Fin 5, (if row = i then
          (![200, 50, 8, 2, 2] : Fin 5 → ℝ) row else 0) * u.ofLp i) =
          (![200, 50, 8, 2, 2] : Fin 5 → ℝ) row * u.ofLp row := by
        rw [Finset.sum_eq_single row]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro hmem; exact absurd (Finset.mem_univ row) hmem
      exact hsum_single.symm.trans hpt
    have hneq : (![200, 50, 8, 2, 2] : Fin 5 → ℝ) row ≠
        ((Matrix.toEuclideanLin V0).singularValues t) ^ 2 := by
      have hsqt : ((Matrix.toEuclideanLin V0).singularValues t) ^ 2 =
          (![200, 50, 8, 2, 2] : Fin 5 → ℝ) ⟨t.1, by omega⟩ := by
        fin_cases t
        · rw [hσ0]; norm_num
        · rw [hσ1]; norm_num
      rw [hsqt]
      fin_cases t <;> fin_cases row <;> simp_all
    have hmul : ((![200, 50, 8, 2, 2] : Fin 5 → ℝ) row -
        ((Matrix.toEuclideanLin V0).singularValues t) ^ 2) * u.ofLp row = 0 := by
      rw [sub_mul, hpt', sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hneq)
  have hW_eq (t : Fin 2) (col : {j : Fin 13 // lemma1CexPart j = 0}) :
      ((Matrix.toEuclideanLin V0).singularValues t) * W0 col t =
        (V0.toEuclideanLin.leftSingularVector
          (Fin.cast hc.symm (Fin.castLE hd_col t))).ofLp ⟨t.1, by omega⟩ *
          V0 ⟨t.1, by omega⟩ col := by
    have hadj := V0.toEuclideanLin.adjoint_leftSingularVector
      (Fin.cast hc.symm (Fin.castLE hd_col t))
    have hlin : LinearMap.adjoint V0.toEuclideanLin = V0ᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hlin] at hadj
    have hpt := congrArg (fun x : EuclideanSpace ℝ {j : Fin 13 // lemma1CexPart j = 0} ↦ x.ofLp col)
      hadj
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq] at hpt
    have hval_cast : (Fin.cast hc.symm (Fin.castLE hd_col t) : ℕ) = (t : ℕ) := rfl
    have hW_col : W0 col t = (v (Fin.cast hc.symm (Fin.castLE hd_col t))).ofLp col := by
      simp [W0, topRightSingularCols_def, v]
    have hpt' : ((Matrix.toEuclideanLin V0).singularValues t) * W0 col t =
        ∑ i : Fin 5, V0 i col *
          (V0.toEuclideanLin.leftSingularVector
            (Fin.cast hc.symm (Fin.castLE hd_col t))).ofLp i := by
      rw [hW_col]
      conv_lhs => rw [← hval_cast]
      exact hpt.symm
    rw [hpt', Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin 5)]
    · ring
    · intro row _ hne
      rw [hleft_row t row hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨fun col hge ↦ ?_, fun col h2 h3 ↦ ?_⟩
  · have hmul := hW_eq 0 col
    have hV0_zero : V0 ⟨0, by omega⟩ col = 0 := by
      simp only [V0, clusterMatrix_apply]
      have hcol10 : (col.1 : ℕ) < 10 := by
        by_contra hnot
        have h1 : lemma1CexPart col.1 = 1 := by simp [lemma1CexPart_def, hnot]
        have h0 := col.2
        rw [h0] at h1
        exact absurd h1 (by decide)
      rcases col with ⟨c1, hc_part⟩
      fin_cases c1 <;> simp_all [lemma1CexMatrix_def]
    dsimp only [Fin.val_zero] at hmul
    rw [hV0_zero, mul_zero, mul_eq_zero] at hmul
    rcases hmul with hσz | hwz
    · exfalso
      have hpos : (0 : ℝ) < (Matrix.toEuclideanLin V0).singularValues (0 : Fin 2) := by
        change (0 : ℝ) < (Matrix.toEuclideanLin V0).singularValues 0
        rw [hσ0]; positivity
      exact hpos.ne' hσz
    · exact hwz
  · have hmul := hW_eq 1 col
    have hV0_zero : V0 ⟨1, by omega⟩ col = 0 := by
      simp only [V0, clusterMatrix_apply]
      have hcol10 : (col.1 : ℕ) < 10 := by
        by_contra hnot
        have h1 : lemma1CexPart col.1 = 1 := by simp [lemma1CexPart_def, hnot]
        have h0 := col.2
        rw [h0] at h1
        exact absurd h1 (by decide)
      rcases col with ⟨c1, hc_part⟩
      fin_cases c1 <;> simp_all [lemma1CexMatrix_def]
    dsimp only [Fin.val_one] at hmul
    rw [hV0_zero, mul_zero, mul_eq_zero] at hmul
    rcases hmul with hσz | hwz
    · exfalso
      have hpos : (0 : ℝ) < (Matrix.toEuclideanLin V0).singularValues (1 : Fin 2) := by
        change (0 : ℝ) < (Matrix.toEuclideanLin V0).singularValues 1
        rw [hσ1]; positivity
      exact hpos.ne' hσz
    · exact hwz

private lemma sortOrderByRank_cexRanks : sortOrderByRank lemma1CexRanks = Equiv.refl (Fin 2) := by
  ext i
  have h01 : (sortOrderByRank lemma1CexRanks).symm 0 < (sortOrderByRank lemma1CexRanks).symm 1 := by
    rw [sortOrderByRank_symm_apply, sortOrderByRank_symm_apply]
    refine (rankSortOrderIso lemma1CexRanks).symm.strictMono (Subtype.mk_lt_mk.mpr ?_)
    rw [rankSortKey_def, rankSortKey_def, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by decide⟩
  have h00 : (sortOrderByRank lemma1CexRanks).symm 0 = 0 := by
    generalize hx : (sortOrderByRank lemma1CexRanks).symm 0 = x at h01 ⊢
    fin_cases x
    · rfl
    · exfalso
      exact absurd h01 (not_lt_of_ge (Fin.le_last _))
  have h11 : (sortOrderByRank lemma1CexRanks).symm 1 = 1 := by
    generalize hx : (sortOrderByRank lemma1CexRanks).symm 1 = x at h01 ⊢
    fin_cases x
    · exfalso
      have hne : (0 : Fin 2) ≠ 1 := by decide
      exact hne ((sortOrderByRank lemma1CexRanks).symm.injective (h00.trans hx.symm))
    · rfl
  fin_cases i
  · dsimp only
    have h0 : sortOrderByRank lemma1CexRanks 0 = 0 := by
      simpa [h00] using (sortOrderByRank lemma1CexRanks).apply_symm_apply 0
    exact congrArg Fin.val h0
  · dsimp only
    have h1 : sortOrderByRank lemma1CexRanks 1 = 1 := by
      simpa [h11] using (sortOrderByRank lemma1CexRanks).apply_symm_apply 1
    exact congrArg Fin.val h1

private lemma cexStep0_span_e0_e1 :
    let C1 :=
      partitionedDeimBlock lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_card 0
    (∀ row : Fin 5, (row = 2 ∨ row = 3 ∨ row = 4) → ∀ t : Fin 2, C1 row t = 0) ∧
      C1.rank = 2 := by
  classical
  intro C1
  have : Nonempty {j : Fin 13 // lemma1CexPart j = 0} := ⟨⟨0, by simp [lemma1CexPart_def]⟩⟩
  let hd_col : 2 ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 0} := lemma1CexRanks_le_card 0
  let V0 := clusterMatrix lemma1CexMatrix lemma1CexPart 0
  let W0 := topRightSingularCols V0 hd_col
  let idx := Matrix.deimIndices W0
  have hC1_eq : C1 = V0.submatrix id idx := by
    have hblock : ∀ (s : ℕ) (hs : s ≤ 2), s = 0 →
        deimBlockSelect lemma1CexMatrix lemma1CexPart 0
          ((partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
            lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) s hs).2 *
            (partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
            lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) s hs).2.pinv)
          (lemma1CexRanks 0) (lemma1CexRanks_le_card 0) = V0.submatrix id idx := by
      rintro s hs rfl
      rw [partitionedDeimPrefix_zero, Matrix.zero_mul, deimBlockSelect_def]
      simp only [lemma1CexRanks_def, Nat.ofNat_pos, ↓reduceDIte, sub_zero, Matrix.one_mul,
        V0, W0, idx]
    have hsymm0 : (sortOrderByRank lemma1CexRanks).symm 0 = 0 := by
      rw [sortOrderByRank_cexRanks]; rfl
    exact hblock _ _ (congrArg Fin.val hsymm0)
  have hsupp0 : (idx 0).1.1 < 2 := by
    have hne : (fun col ↦ W0 col 0) ≠ 0 := fun hz ↦ by
      have := congrFun (congrFun (transpose_topRightSingularCols_mul_self V0 hd_col) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      have hzero : (∑ x : {j : Fin 13 // lemma1CexPart j = 0}, W0 x 0 * W0 x 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hzx : W0 x 0 = 0 := congrFun hz x
          rw [hzx, mul_zero]
      linarith
    have hargmax : W0 (Matrix.deimArgmax (fun col ↦ W0 col 0)) 0 ≠ 0 :=
      Matrix.deimArgmax_apply_ne_zero hne
    have hidx0 : idx 0 = Matrix.deimArgmax (fun col ↦ W0 col 0) := by
      dsimp only [idx]
      rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ, Matrix.deimIndicesPrefix_succ,
        Matrix.deimIndicesPrefix_zero, Matrix.deimGreedyStep_def, Matrix.deimGreedyStep_def]
      simp [Fin.snoc, Matrix.deimResidual_def, Matrix.deimSelectionMatrix_def]
    rw [← hidx0] at hargmax
    by_contra hge
    exact hargmax ((lemma1Cex_block0_cols_zero_outside).1 (idx 0) (not_lt.mp hge))
  have hsupp1 : (idx 1).1.1 = 2 ∨ (idx 1).1.1 = 3 := by
    let u1 : {j : Fin 13 // lemma1CexPart j = 0} → ℝ := fun col ↦ W0 col 1
    let p0 : Fin 1 → {j : Fin 13 // lemma1CexPart j = 0} := fun _ ↦ idx 0
    let U0 := Matrix.deimPrefixMatrix W0 1 (by norm_num)
    let res := Matrix.deimResidual U0 p0 u1
    have hW0_1_nonzero : u1 ≠ 0 := fun hz ↦ by
      have := congrFun (congrFun (transpose_topRightSingularCols_mul_self V0 hd_col) 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      have hzero : (∑ x : {j : Fin 13 // lemma1CexPart j = 0}, W0 x 1 * W0 x 1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hzx : W0 x 1 = 0 := congrFun hz x
          rw [hzx, mul_zero]
      linarith
    have hEp_u1 : (Matrix.deimSelectionMatrix p0)ᵀ *ᵥ u1 = 0 := by
      ext a
      rw [Matrix.transpose_deimSelectionMatrix_mulVec]
      exact (lemma1Cex_block0_cols_zero_outside).2 (idx 0) (by omega) (by omega)
    have hres_eq : res = u1 := by
      simp [res, Matrix.deimResidual_def, hEp_u1]
    have hidx1 : idx 1 = Matrix.deimArgmax res := by
      have heq : idx 1 =
          Matrix.deimGreedyStep U0 (Matrix.deimIndicesPrefix W0 1 (by norm_num)) u1 1 := by
        dsimp only [idx, U0, u1]
        rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ]
        rfl
      rw [heq, Matrix.deimGreedyStep_def]
      change Fin.snoc _ _ (Fin.last 1) = _
      rw [Fin.snoc_last]
      congr 2
      ext a; fin_cases a
      dsimp only [p0, idx]
      rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ, Matrix.deimIndicesPrefix_succ,
        Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Matrix.deimGreedyStep_def]
      simp [Fin.snoc]
    have hargmax : res (idx 1) ≠ 0 :=
      hidx1 ▸ Matrix.deimArgmax_apply_ne_zero (hres_eq ▸ hW0_1_nonzero)
    rw [hres_eq] at hargmax
    by_contra hnot
    push Not at hnot
    exact hargmax ((lemma1Cex_block0_cols_zero_outside).2 (idx 1) hnot.1 hnot.2)
  have hzeros : ∀ row : Fin 5, (row = 2 ∨ row = 3 ∨ row = 4) → ∀ t : Fin 2, C1 row t = 0 := by
    intro row hrow t
    rw [hC1_eq, Matrix.submatrix_apply, id_eq]
    dsimp only [V0]
    rw [clusterMatrix_apply]
    fin_cases t
    · rcases hidx0_eq : idx 0 with ⟨c0, hc0⟩
      have hc0_lt : (c0 : ℕ) < 2 := by simpa [hidx0_eq] using hsupp0
      rcases hrow with rfl | rfl | rfl <;> fin_cases c0 <;>
        simp_all [lemma1CexMatrix_def]
    · rcases hidx1_eq : idx 1 with ⟨c1, hc1⟩
      have hc1_eq : (c1 : ℕ) = 2 ∨ (c1 : ℕ) = 3 := by simpa [hidx1_eq] using hsupp1
      rcases hrow with rfl | rfl | rfl <;> fin_cases c1 <;>
        simp_all [lemma1CexMatrix_def]
  have hrank : C1.rank = 2 := by
    rw [hC1_eq]
    have hV0_rank : 2 ≤ V0.rank := by
      have hsub : ∀ v : Fin 2 → ℝ,
          (fun row : Fin 5 ↦ if row = 0 then v 0 else if row = 1 then v 1 else 0) ∈
            LinearMap.range V0.mulVecLin := by
        intro v
        refine ⟨fun col ↦
            if (col.1 : ℕ) = 0 then v 0 / 10 else if (col.1 : ℕ) = 2 then v 1 / 5 else 0,
          funext fun row ↦ ?_⟩
        simp only [V0, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, clusterMatrix_apply]
        rw [sum_cexPart_zero (fun j ↦ lemma1CexMatrix row j *
          (if (j : ℕ) = 0 then v 0 / 10 else if (j : ℕ) = 2 then v 1 / 5 else 0))]
        fin_cases row <;>
          simp [lemma1CexMatrix_def, Fin.sum_univ_succ, Finset.sum_filter] <;> ring
      let inj : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
        { toFun := fun v row ↦ if row = 0 then v 0 else if row = 1 then v 1 else 0
          map_add' := fun u v ↦ funext fun r ↦ by fin_cases r <;> simp
          map_smul' := fun a v ↦ funext fun r ↦ by fin_cases r <;> simp }
      have hinj : Function.Injective inj := fun u v huv ↦ funext fun i ↦ by
        fin_cases i
        · simpa [inj] using congrFun huv 0
        · simpa [inj] using congrFun huv 1
      have hle_r : LinearMap.range inj ≤ LinearMap.range V0.mulVecLin := by
        rintro _ ⟨v, rfl⟩
        exact hsub v
      have hfin := LinearMap.finrank_range_of_inj hinj ▸ Submodule.finrank_mono hle_r
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
      exact hfin
    exact fullColRank_submatrixCols_deim_topRightSingularCols V0 hV0_rank
  exact ⟨hzeros, hrank⟩

private noncomputable def cexBlock0 : Matrix (Fin 5) (Fin 2) ℝ :=
  deimBlockSelect lemma1CexMatrix lemma1CexPart 0
    ((0 : Matrix (Fin 5) (Fin 0) ℝ) * (0 : Matrix (Fin 5) (Fin 0) ℝ).pinv)
    2 (lemma1CexRanks_le_card 0)

private noncomputable def cexBlock1 : Matrix (Fin 5) (Fin 2) ℝ :=
  let prev1 := appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) cexBlock0
  deimBlockSelect lemma1CexMatrix lemma1CexPart 1 (prev1 * prev1.pinv)
    2 (lemma1CexRanks_le_card 1)

/-- **Formal counterexample to literal `\label{lemma1}`**: for the full-row-rank `5 × 13`
matrix `lemma1CexMatrix` (`rank = 5`), target rank `r = 4 < 5`, and VQPCA fixed-point partition
`(lemma1CexPart, lemma1CexRanks)` (also a fixed point of adaptive VQPCA):

1. Fixed-width `partitionedDeim` returns a `5 × 4` column-subset matrix `C` whose column rank is
   strictly less than `4` (`C.rank ≤ 3 < 4`).
2. Rank-clamped `adaptivePartitionedDeim` selects strictly fewer than `4` columns
   (`C_adapt.1 ≤ 3 < 4`). -/
theorem lemma1_counterexample_vqpca :
    let A := lemma1CexMatrix
    let part := lemma1CexPart
    let d := lemma1CexRanks
    let C := (partitionedDeim A part d lemma1CexRanks_le_card).2
    let C_adapt := adaptivePartitionedDeim A part d
    A.rank = 5 ∧ (∑ i : Fin 2, d i = 4) ∧
      C.rank < 4 ∧ C_adapt.1 < 4 := by
  classical
  dsimp only
  have hsum : ∑ i : Fin 2, lemma1CexRanks i = 4 := by
    rw [Fin.sum_univ_two, lemma1CexRanks_def, lemma1CexRanks_def]
  have hord : sortOrderByRank lemma1CexRanks = Equiv.refl (Fin 2) := sortOrderByRank_cexRanks
  have hstep0 := cexStep0_span_e0_e1
  have hpd_eq :
      partitionedDeim lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_card =
      ⟨4, appendCols (appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) cexBlock0) cexBlock1⟩ := by
    rw [partitionedDeim_def, hord, partitionedDeimPrefix_succ, partitionedDeimPrefix_succ,
      partitionedDeimPrefix_zero]
    rfl
  generalize hpd :
      partitionedDeim lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_card = pd
      at hpd_eq ⊢
  cases hpd_eq
  dsimp only
  let C := appendCols (appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) cexBlock0) cexBlock1
  have hC_rows34 : ∀ row : Fin 5, (row = 3 ∨ row = 4) → ∀ t : Fin 4, C row t = 0 := by
    intro row hrow t
    have hC1_zero : ∀ s : Fin 2, cexBlock0 row s = 0 := by
      intro s
      have h := hstep0.1 row (Or.inr hrow) s
      have hblock : ∀ (u : ℕ) (hu : u ≤ 2), u = 0 →
          deimBlockSelect lemma1CexMatrix lemma1CexPart 0
            ((partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
              lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) u hu).2 *
              (partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
              lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) u hu).2.pinv)
            (lemma1CexRanks 0) (lemma1CexRanks_le_card 0) row s = cexBlock0 row s := by
        rintro u hu rfl
        rfl
      have hsymm : (sortOrderByRank lemma1CexRanks).symm 0 = 0 := by rw [hord]; rfl
      exact (hblock _ _ (congrArg Fin.val hsymm)).symm.trans h
    have hC2_zero : ∀ s : Fin 2, cexBlock1 row s = 0 := by
      intro s
      have hmem := deimBlockSelect_col_mem_range lemma1CexMatrix lemma1CexPart 1
        ((appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) cexBlock0) *
          (appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) cexBlock0).pinv)
        2 (lemma1CexRanks_le_card 1)
      have hcol : cexBlock1 *ᵥ Pi.single s 1 ∈
          LinearMap.range (clusterMatrix lemma1CexMatrix lemma1CexPart 1).mulVecLin :=
        hmem ⟨Pi.single s 1, rfl⟩
      rcases hcol with ⟨v, hv⟩
      have hval := congrFun hv row
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, clusterMatrix_apply] at hval
      have hsum_zero : ∑ j : {j : Fin 13 // lemma1CexPart j = 1},
          lemma1CexMatrix row j.1 * v j = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rcases lemma1CexMatrix_row3_row4_zero_of_part1 j.1 j.2 with ⟨h3, h4⟩
        rcases hrow with rfl | rfl <;> simp [h3, h4]
      rw [hsum_zero] at hval
      have hcol_s :
          (∑ j : Fin 2, cexBlock1 row j * (Pi.single s (1 : ℝ) : Fin 2 → ℝ) j) =
            cexBlock1 row s := by
        fin_cases s <;> simp
      rw [hcol_s] at hval
      exact hval.symm
    dsimp only [C]
    rw [appendCols_def, appendCols_def]
    by_cases ht2 : (t : ℕ) < 2
    · simp only [ht2, ↓reduceDIte, Matrix.of_apply]
      have h0_lt : ¬ ((⟨t, ht2⟩ : Fin 2) : ℕ) < 0 := by omega
      simp only [h0_lt, ↓reduceDIte, tsub_zero]
      exact hC1_zero ⟨t, ht2⟩
    · simp only [ht2, ↓reduceDIte, Matrix.of_apply]
      exact hC2_zero _
  have hC_rank_lt : C.rank < 4 := by
    let P : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
      { toFun := fun v row ↦ if h : (row : ℕ) < 3 then v ⟨row, h⟩ else 0
        map_add' := fun u v ↦ funext fun r ↦ by by_cases hlt : (r : ℕ) < 3 <;> simp [hlt]
        map_smul' := fun a v ↦ funext fun r ↦ by by_cases hlt : (r : ℕ) < 3 <;> simp [hlt] }
    have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range P := by
      rintro _ ⟨w, rfl⟩
      refine ⟨fun i : Fin 3 ↦ (C *ᵥ w) (Fin.castAdd 2 i), funext fun row ↦ ?_⟩
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      split_ifs with hlt
      · rfl
      · have hrow : row = 3 ∨ row = 4 := by fin_cases row <;> omega
        simp only [Matrix.mulVec, dotProduct]
        exact (Finset.sum_eq_zero fun t _ ↦ by rw [hC_rows34 row hrow t, zero_mul]).symm
    have hfin := Submodule.finrank_mono hle |>.trans (LinearMap.finrank_range_le P)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
    exact lt_of_le_of_lt hfin (by norm_num)
  have hCadapt_lt :
      (adaptivePartitionedDeim lemma1CexMatrix lemma1CexPart lemma1CexRanks).1 < 4 := by
    rw [adaptivePartitionedDeim_def, adaptivePartitionedDeimPrefix_succ,
      adaptivePartitionedDeimPrefix_succ, adaptivePartitionedDeimPrefix_zero]
    dsimp only
    rw [hord]
    have h0_eq : (Equiv.refl (Fin 2)) ⟨0, by norm_num⟩ = 0 := rfl
    have h1_eq : (Equiv.refl (Fin 2)) ⟨1, by norm_num⟩ = 1 := rfl
    rw [h0_eq, h1_eq]
    have hrank0 : ((1 - (0 : Matrix (Fin 5) (Fin 0) ℝ) *
        (0 : Matrix (Fin 5) (Fin 0) ℝ).pinv) *
        clusterMatrix lemma1CexMatrix lemma1CexPart 0).rank = 5 := by
      rw [Matrix.zero_mul, sub_zero, Matrix.one_mul]
      refine le_antisymm ?_ ?_
      · simpa using (clusterMatrix lemma1CexMatrix lemma1CexPart 0).rank_le_card_height
      · have hsurj :
            Function.Surjective (clusterMatrix lemma1CexMatrix lemma1CexPart 0).mulVecLin :=
          fun y ↦ by
          let v : {j : Fin 13 // lemma1CexPart j = 0} → ℝ := fun j ↦
            if (j.1 : ℕ) = 0 then y 0 / 10
            else if (j.1 : ℕ) = 2 then y 1 / 5
            else if (j.1 : ℕ) = 4 then y 2 / 2
            else if (j.1 : ℕ) = 6 then y 3
            else if (j.1 : ℕ) = 8 then y 4 else 0
          refine ⟨v, funext fun row ↦ ?_⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, clusterMatrix_apply]
          rw [sum_cexPart_zero (fun j ↦ lemma1CexMatrix row j *
            (if (j : ℕ) = 0 then y 0 / 10
              else if (j : ℕ) = 2 then y 1 / 5
              else if (j : ℕ) = 4 then y 2 / 2
              else if (j : ℕ) = 6 then y 3
              else if (j : ℕ) = 8 then y 4 else 0))]
          fin_cases row <;>
            simp [lemma1CexMatrix_def, Fin.sum_univ_succ, Finset.sum_filter] <;>
            ring
        rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
        simp
    have hd_eff0 : min (lemma1CexRanks 0)
        ((1 - (0 : Matrix (Fin 5) (Fin 0) ℝ) * (0 : Matrix (Fin 5) (Fin 0) ℝ).pinv) *
          clusterMatrix lemma1CexMatrix lemma1CexPart 0).rank = 2 := by
      rw [lemma1CexRanks_def, hrank0]; norm_num
    let P0_empty : Matrix (Fin 5) (Fin 5) ℝ :=
      (0 : Matrix (Fin 5) (Fin 0) ℝ) * (0 : Matrix (Fin 5) (Fin 0) ℝ).pinv
    let d0 := min (lemma1CexRanks 0)
      ((1 - P0_empty) * clusterMatrix lemma1CexMatrix lemma1CexPart 0).rank
    let C1_adapt := deimBlockSelect lemma1CexMatrix lemma1CexPart 0 P0_empty d0
      ((min_le_right _ _).trans ((1 - P0_empty) *
        clusterMatrix lemma1CexMatrix lemma1CexPart 0).rank_le_card_width)
    let prev1 := appendCols (0 : Matrix (Fin 5) (Fin 0) ℝ) C1_adapt
    -- `prev1` has `range prev1.mulVecLin = span {e0, e1}`:
    let inj : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
      { toFun := fun v i ↦ if i = 0 then v 0 else if i = 1 then v 1 else 0
        map_add' := fun u v ↦ funext fun r ↦ by fin_cases r <;> simp
        map_smul' := fun a v ↦ funext fun r ↦ by fin_cases r <;> simp }
    let C1 :=
      partitionedDeimBlock lemma1CexMatrix lemma1CexPart lemma1CexRanks lemma1CexRanks_le_card 0
    have hdeim_congr : ∀ (P₁ P₂ : Matrix (Fin 5) (Fin 5) ℝ) (k₁ k₂ : ℕ)
        (hk₁ : k₁ ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 0})
        (hk₂ : k₂ ≤ Fintype.card {j : Fin 13 // lemma1CexPart j = 0}),
        P₁ = P₂ → k₁ = k₂ →
        LinearMap.range (deimBlockSelect lemma1CexMatrix lemma1CexPart 0 P₁ k₁ hk₁).mulVecLin =
          LinearMap.range
            (deimBlockSelect lemma1CexMatrix lemma1CexPart 0 P₂ k₂ hk₂).mulVecLin := by
      rintro P₁ P₂ k₁ k₂ hk₁ hk₂ rfl rfl
      rfl
    have hP_eq : P0_empty =
        ((partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
          lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks)
          ((sortOrderByRank lemma1CexRanks).symm 0).1
          (Nat.le_of_lt ((sortOrderByRank lemma1CexRanks).symm 0).isLt)).2 *
          (partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
          lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks)
          ((sortOrderByRank lemma1CexRanks).symm 0).1
          (Nat.le_of_lt ((sortOrderByRank lemma1CexRanks).symm 0).isLt)).2.pinv) := by
      have hsymm0 : (sortOrderByRank lemma1CexRanks).symm 0 = 0 := by rw [hord]; rfl
      have hpref : ∀ (s : ℕ) (hs : s ≤ 2), s = 0 →
          P0_empty =
            (partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
              lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) s hs).2 *
              (partitionedDeimPrefix lemma1CexMatrix lemma1CexPart lemma1CexRanks
              lemma1CexRanks_le_card (sortOrderByRank lemma1CexRanks) s hs).2.pinv := by
        rintro s hs rfl
        rfl
      exact hpref _ _ (congrArg Fin.val hsymm0)
    have hran_eq : LinearMap.range C1_adapt.mulVecLin = LinearMap.range C1.mulVecLin :=
      hdeim_congr _ _ _ _ _ _ hP_eq hd_eff0
    have hC1_zero_row :
        ∀ row : Fin 5, (row = 2 ∨ row = 3 ∨ row = 4) → ∀ t : Fin 2, C1 row t = 0 := hstep0.1
    have hC1_le_inj : LinearMap.range C1.mulVecLin ≤ LinearMap.range inj := by
      rintro _ ⟨w, rfl⟩
      refine ⟨fun t ↦ (C1 *ᵥ w) ⟨t.1, by omega⟩, funext fun row ↦ ?_⟩
      fin_cases row <;> simp only [inj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      · rfl
      · rfl
      · simp only [Matrix.mulVec, dotProduct]
        have hz2 : ∀ t, C1 ⟨2, by decide⟩ t = 0 := hC1_zero_row 2 (Or.inl rfl)
        exact (Finset.sum_eq_zero fun t _ ↦ by rw [hz2 t, zero_mul]).symm
      · simp only [Matrix.mulVec, dotProduct]
        have hz3 : ∀ t, C1 ⟨3, by decide⟩ t = 0 := hC1_zero_row 3 (Or.inr (Or.inl rfl))
        exact (Finset.sum_eq_zero fun t _ ↦ by rw [hz3 t, zero_mul]).symm
      · simp only [Matrix.mulVec, dotProduct]
        have hz4 : ∀ t, C1 ⟨4, by decide⟩ t = 0 := hC1_zero_row 4 (Or.inr (Or.inr rfl))
        exact (Finset.sum_eq_zero fun t _ ↦ by rw [hz4 t, zero_mul]).symm
    have hfin_inj : Module.finrank ℝ (LinearMap.range inj) = 2 := by
      have hinj : Function.Injective inj := fun u v huv ↦ funext fun i ↦ by
        fin_cases i
        · simpa [inj] using congrFun huv 0
        · simpa [inj] using congrFun huv 1
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hC1_eq_inj : LinearMap.range C1.mulVecLin = LinearMap.range inj :=
      Submodule.eq_of_le_of_finrank_eq hC1_le_inj (by rw [← Matrix.rank, hstep0.2, hfin_inj])
    have hprev1_le_inj : LinearMap.range prev1.mulVecLin ≤ LinearMap.range inj := by
      rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, mulVec_appendCols_split]
      have hzero_vec : (0 : Matrix (Fin 5) (Fin 0) ℝ) *ᵥ
          (fun t : Fin 0 ↦ w (Fin.castAdd d0 t)) = 0 := Matrix.zero_mulVec _
      rw [hzero_vec, zero_add]
      exact hC1_eq_inj ▸ hran_eq ▸ ⟨fun t : Fin d0 ↦ w (Fin.natAdd 0 t), rfl⟩
    have hinj_le_prev1 : LinearMap.range inj ≤ LinearMap.range prev1.mulVecLin :=
      hC1_eq_inj ▸ hran_eq ▸ range_right_le_appendCols _ _
    have hprev1_eq_inj : LinearMap.range prev1.mulVecLin = LinearMap.range inj :=
      le_antisymm hprev1_le_inj hinj_le_prev1
    -- Every column `v` of `V1` lies in `span {e0, e1, e2}`, so
    -- `(1 - prev1 * prev1.pinv) *ᵥ v = (v 2) * ((1 - prev1 * prev1.pinv) *ᵥ e2)`.
    have hV1_proj_rank : ((1 - prev1 * prev1.pinv) *
        clusterMatrix lemma1CexMatrix lemma1CexPart 1).rank ≤ 1 := by
      let e2 : Fin 5 → ℝ := fun row ↦ if row = 2 then 1 else 0
      let line : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
        { toFun := fun a ↦ a 0 • ((1 - prev1 * prev1.pinv) *ᵥ e2)
          map_add' := fun a b ↦ by simp [add_smul]
          map_smul' := fun c a ↦ by simp [smul_smul] }
      have hker01 : ∀ (c0 c1 : ℝ), (1 - prev1 * prev1.pinv) *ᵥ
          (fun row : Fin 5 ↦ if row = 0 then c0 else if row = 1 then c1 else 0) = 0 := by
        intro c0 c1
        have hmem : (fun row : Fin 5 ↦ if row = 0 then c0 else if row = 1 then c1 else 0) ∈
            LinearMap.range prev1.mulVecLin := by
          rw [hprev1_eq_inj]
          exact ⟨![c0, c1], funext fun row ↦ by fin_cases row <;> simp [inj]⟩
        rcases hmem with ⟨w, hw⟩
        rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mulVec]
      have hle_line : LinearMap.range ((1 - prev1 * prev1.pinv) *
          clusterMatrix lemma1CexMatrix lemma1CexPart 1).mulVecLin ≤ LinearMap.range line := by
        rintro _ ⟨w, rfl⟩
        let z := clusterMatrix lemma1CexMatrix lemma1CexPart 1 *ᵥ w
        have hz34 : z 3 = 0 ∧ z 4 = 0 := by
          simp only [z, Matrix.mulVec, dotProduct, clusterMatrix_apply]
          constructor <;> exact Finset.sum_eq_zero fun j _ ↦ by
            have hz := lemma1CexMatrix_row3_row4_zero_of_part1 j.1 j.2
            simp [hz.1, hz.2]
        have hz_split : z = (fun row ↦ if row = 0 then z 0 else if row = 1 then z 1 else 0) +
            z 2 • e2 := by
          ext row
          fin_cases row <;> simp [e2, hz34.1, hz34.2]
        have hmul_z : (1 - prev1 * prev1.pinv) *ᵥ z =
            z 2 • ((1 - prev1 * prev1.pinv) *ᵥ e2) := by
          conv_lhs => rw [hz_split]
          rw [Matrix.mulVec_add, hker01, zero_add, Matrix.mulVec_smul]
        refine ⟨fun _ ↦ z 2, ?_⟩
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
        exact hmul_z.symm
      have hfin := Submodule.finrank_mono hle_line |>.trans (LinearMap.finrank_range_le line)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
      exact hfin
    have hd_eff1 : min (lemma1CexRanks 1)
        ((1 - prev1 * prev1.pinv) *
          clusterMatrix lemma1CexMatrix lemma1CexPart 1).rank ≤ 1 :=
      (min_le_right _ _).trans hV1_proj_rank
    change 0 + d0 + min (lemma1CexRanks 1)
      ((1 - prev1 * prev1.pinv) *
        clusterMatrix lemma1CexMatrix lemma1CexPart 1).rank < 4
    omega
  exact ⟨lemma1CexMatrix_rank, hsum, hC_rank_lt, hCadapt_lt⟩

end Lemma1Counterexample

end Papers.arxiv_2402_07325
