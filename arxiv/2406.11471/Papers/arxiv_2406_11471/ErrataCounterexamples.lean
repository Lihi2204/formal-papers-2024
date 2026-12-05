module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471, https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Papers.arxiv_2406_11471.Decompositions
public import Papers.arxiv_2406_11471.Extrapolation
public import Papers.arxiv_2406_11471.NonnegFactorization
public import Papers.arxiv_2406_11471.Preliminaries
public import Papers.arxiv_2406_11471.Uniqueness
public import Papers.arxiv_2406_11471.UnmixingOptimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compiling Counterexamples for Compiled Source Discrepancies

This module provides explicit, compiling counterexamples on genuine tensor and matrix carriers for
the compiled statement discrepancies in `arXiv:2406.11471v1`, complementing the sharp repaired
theorems proved in `Preliminaries`, `Decompositions`, `Uniqueness`, `UnmixingOptimization`, and
`Extrapolation`.

## Main declarations

- `Papers.«arxiv-2406.11471».exists_einsteinProd_matToTensor_ne_firstModeProd_transpose`:
  counterexample to `B *_1 A = A ×_1 B^T` (Section 2, line 174), showing `B *_1 A ≠ A ×_1 B^T`
  for non-symmetric `2 × 2` matrices while `B *_1 A = A ×_1 B` holds.
- `Papers.«arxiv-2406.11471».exists_not_isMinOn_subproblemF_multUpdateX`: counterexample to the
  one-step closed-form optimality claim in Theorem 4.1 (Section 4, lines 559–566), showing that a
  single multiplicative update `multUpdateX` from strictly positive inputs need not minimize
  `subproblemF`.
- `Papers.«arxiv-2406.11471».exists_unclipped_prox_not_isMinOn_subproblemP`: counterexample to the
  unclipped proximal formula `( |Y| - λ_s / λ_Y ) .* sgn(Y)` in Equation (4.7) (Section 4,
  line 609), showing it yields negative entries and strictly suboptimal objective value when
  `0 < Y < λ_s / λ_Y`.
- `Papers.«arxiv-2406.11471».compiled_errata_counterexamples_summary`: joint bundle collecting all
  compiling counterexamples across Section 2 (line 174, Theorem 2.5, Definition 2.6), Section 3
  (Definition 3.7, Lemma 3.9, Theorem 3.10), Section 4 (Theorem 4.1, Equation (4.7)), and Section 5
  (TET right-hand side vector).

## Source correspondence

- Section 2, line 174: `exists_einsteinProd_matToTensor_ne_firstModeProd_transpose`.
- Section 2, Theorem 2.5 (lines 225–243): `exists_not_exists_tensor_svd_isModeDiagonalTensor`
  (in `Decompositions.lean`).
- Section 2, Definition 2.6 (line 253): `exists_einsteinRank_eq_prefix_not_hasRightTensorInverse`
  (in `Decompositions.lean`).
- Section 3, Definition 3.7 (line 422), Lemma 3.9 (lines 467, 480, 484, 488), Theorem 3.10
  (line 495): `exists_isExactENTF_posMonomial_not_untransposed_lastModeProd` (in `Uniqueness.lean`).
- Section 3, Lemma 3.9 (lines 465–466) and Theorem 3.10 (line 493):
  `exists_isExactENTF_einsteinRank_left_eq_not_exists_isUnit_lastModeProd` (in `Uniqueness.lean`).
- Section 4, Theorem 4.1 (lines 559–566): `exists_not_isMinOn_subproblemF_multUpdateX`.
- Section 4, Equation (4.7) (line 609): `exists_unclipped_prox_not_isMinOn_subproblemP`.
- Section 5, lines 714–718: `tetHankelMatrix_mulVec_single_zero` (in `Extrapolation.lean`).
-/

@[expose] public section
open scoped Matrix

namespace Papers.arxiv_2406_11471

/-- Counterexample to `B *_1 A = A ×_1 B^T` (Section 2, line 174): for `B = !![0, 1; 0, 0]` and
`A = matToTensor (1 : Matrix (Fin 2) (Fin 2) ℝ)`, `B *_1 A = firstModeProd A B` differs from
`firstModeProd A Bᵀ`. -/
theorem exists_einsteinProd_matToTensor_ne_firstModeProd_transpose :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (A : Tensor (Fin.append ![2] ![2])),
      einsteinProd (matToTensor B) A = firstModeProd A B ∧
      einsteinProd (matToTensor B) A ≠ firstModeProd A Bᵀ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let A : Tensor (Fin.append ![2] ![2]) := matToTensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨B, A, matToTensor_einsteinProd_eq_firstModeProd B A, fun h ↦ ?_⟩
  rw [firstModeProd_eq_matToTensor_einsteinProd] at h
  dsimp only [A] at h
  rw [einsteinProd_matToTensor, einsteinProd_matToTensor, Matrix.mul_one, Matrix.mul_one] at h
  have h01 := congrFun (congrFun (matToTensor.injective h) 0) 1
  simp [B] at h01

/-- Counterexample to one-step closed-form optimality of `multUpdateX` for `subproblemF` (Section 4,
Theorem 4.1, lines 559–566): starting from strictly positive `(A, X₀, Y, Q)` and `0 < lamX`, a
single step `multUpdateX A Y Q lamX X₀` does not minimize `subproblemF A Y Q lamX` on `Set.univ`. -/
theorem exists_not_isMinOn_subproblemF_multUpdateX :
    ∃ (A : HyperspectralTensor 1 1 1) (X₀ Q : EndmemberTensor 1 1)
      (Y : AbundanceTensor 1 1 1) (lamX : ℝ),
      0 < lamX ∧
      (∀ idx, 0 < A idx) ∧ (∀ idx, 0 < X₀ idx) ∧ (∀ idx, 0 < Y idx) ∧ (∀ idx, 0 < Q idx) ∧
      ¬ IsMinOn (subproblemF A Y Q lamX) Set.univ (multUpdateX A Y Q lamX X₀) := by
  let A : HyperspectralTensor 1 1 1 := fun _ ↦ 3
  let X₀ : EndmemberTensor 1 1 := fun _ ↦ 3
  let Q : EndmemberTensor 1 1 := fun _ ↦ 1
  let Y : AbundanceTensor 1 1 1 := fun _ ↦ 1
  let idx0 : MultiIdx ![1] := (singleIdxEquiv 1).symm 0
  let idx00 : MultiIdx ![1, 1] := (lexIdxEquiv ![1, 1]).symm ⟨0, by decide⟩
  let idxX : MultiIdx (Fin.append ![1] ![1]) := joinIdx idx0 idx0
  have h1 (x : MultiIdx ![1]) : x = idx0 :=
    (singleIdxEquiv 1).injective (Subsingleton.elim _ _)
  have h11 (x : MultiIdx ![1, 1]) : x = idx00 := by
    apply (lexIdxEquiv ![1, 1]).injective
    ext
    have hlt := ((lexIdxEquiv ![1, 1]) x).isLt
    simp only [idx00, Equiv.apply_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.mul_one] at hlt ⊢
    omega
  refine ⟨A, X₀, Q, Y, 1, zero_lt_one,
    fun _ ↦ by norm_num [A], fun _ ↦ by norm_num [X₀],
    fun _ ↦ by norm_num [Y], fun _ ↦ by norm_num [Q], fun hmin ↦ ?_⟩
  have hgrad := (isMinOn_subproblemF_univ_iff A Y Q zero_le_one (multUpdateX A Y Q 1 X₀)).mp hmin
  have h0 := congrFun hgrad idxX
  have hAY : einsteinProd A (einsteinTranspose Y) idxX = 3 := by
    dsimp only [idxX]
    rw [einsteinProd_apply_joinIdx, Finset.sum_eq_single idx00]
    · simp [A, Y, einsteinTranspose_apply_joinIdx]
    · intro x _ hx; exact absurd (h11 x) hx
    · intro hmem; exact absurd (Finset.mem_univ idx00) hmem
  have hXYY : einsteinProd (einsteinProd X₀ Y) (einsteinTranspose Y) idxX = 3 := by
    dsimp only [idxX]
    rw [einsteinProd_apply_joinIdx, Finset.sum_eq_single idx00]
    · rw [einsteinProd_apply_joinIdx, Finset.sum_eq_single idx0]
      · simp [X₀, Y, einsteinTranspose_apply_joinIdx]
      · intro x _ hx; exact absurd (h1 x) hx
      · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
    · intro x _ hx; exact absurd (h11 x) hx
    · intro hmem; exact absurd (Finset.mem_univ idx00) hmem
  have hX₁ : multUpdateX A Y Q 1 X₀ idxX = 9 / 5 := by
    rw [multUpdateX_def]
    simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      hAY, hXYY]
    norm_num [X₀, Q]
  have hX₁YY : einsteinProd (einsteinProd (multUpdateX A Y Q 1 X₀) Y) (einsteinTranspose Y) idxX =
      9 / 5 := by
    dsimp only [idxX]
    rw [einsteinProd_apply_joinIdx, Finset.sum_eq_single idx00]
    · rw [einsteinProd_apply_joinIdx, Finset.sum_eq_single idx0]
      · simp only [einsteinTranspose_apply_joinIdx, Y, mul_one]
        exact hX₁
      · intro x _ hx; exact absurd (h1 x) hx
      · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
    · intro x _ hx; exact absurd (h11 x) hx
    · intro hmem; exact absurd (Finset.mem_univ idx00) hmem
  rw [gradSubproblemF_def] at h0
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
    hX₁] at h0
  rw [sub_einsteinProd, Pi.sub_apply, hAY, hX₁YY] at h0
  norm_num [Q] at h0

/-- Counterexample to the unclipped proximal formula `( |Y| - λ_s / λ_Y ) .* sgn(Y)` in Equation
(4.7) (Section 4, line 609): when `0 < Y idx < λ_s / λ_Y`, the unclipped expression has negative
entries and strictly larger `subproblemP` objective than `softThresholdTensor (λ_s / λ_Y) Y`. -/
theorem exists_unclipped_prox_not_isMinOn_subproblemP :
    ∃ (Y : AbundanceTensor 1 1 1) (lamY lamS : ℝ),
      0 < lamY ∧ 0 < lamS ∧ (∀ idx, 0 < Y idx) ∧
      let P_unclipped : AbundanceTensor 1 1 1 :=
        fun idx ↦ (|Y idx| - lamS / lamY) * realSign (Y idx)
      (∀ idx, P_unclipped idx < 0) ∧
      subproblemP Y lamY lamS (softThresholdTensor (lamS / lamY) Y) <
        subproblemP Y lamY lamS P_unclipped ∧
      ¬ IsMinOn (subproblemP Y lamY lamS) Set.univ P_unclipped := by
  let Y : AbundanceTensor 1 1 1 := fun _ ↦ 1
  let P_unclipped : AbundanceTensor 1 1 1 :=
    fun idx ↦ (|Y idx| - (2 : ℝ) / 1) * realSign (Y idx)
  let idx0 : MultiIdx ![1] := (singleIdxEquiv 1).symm 0
  let idxY : MultiIdx (Fin.append ![1] ![1, 1]) :=
    joinIdx idx0 ((lexIdxEquiv ![1, 1]).symm ⟨0, by decide⟩)
  have hneg : ∀ idx, P_unclipped idx < 0 := by
    intro idx
    dsimp [P_unclipped, Y]
    rw [abs_of_pos zero_lt_one, realSign_of_pos zero_lt_one]
    norm_num
  have hne : P_unclipped ≠ softThresholdTensor ((2 : ℝ) / 1) Y := by
    intro heq
    have h0 := congrFun heq idxY
    have hlt := hneg idxY
    have hge : 0 ≤ softThresholdTensor ((2 : ℝ) / 1) Y idxY :=
      softThresholdTensor_nonneg ((2 : ℝ) / 1) (fun _ ↦ zero_le_one) idxY
    linarith
  have hstrict : subproblemP Y 1 2 (softThresholdTensor ((2 : ℝ) / 1) Y) <
      subproblemP Y 1 2 P_unclipped := by
    simpa [subproblemP_def] using
      subproblemP_softThresholdTensor_lt_of_ne Y zero_lt_one (by norm_num : (0 : ℝ) ≤ 2) hne
  refine ⟨Y, 1, 2, zero_lt_one, by norm_num, fun _ ↦ zero_lt_one, hneg, hstrict, fun hmin ↦ ?_⟩
  exact not_le_of_gt hstrict (isMinOn_univ_iff.mp hmin (softThresholdTensor ((2 : ℝ) / 1) Y))

/-- Joint summary bundling compiling genuine-carrier counterexamples for all compiled statement
discrepancies in `arXiv:2406.11471v1`. -/
theorem compiled_errata_counterexamples_summary :
    (∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (A : Tensor (Fin.append ![2] ![2])),
      einsteinProd (matToTensor B) A = firstModeProd A B ∧
      einsteinProd (matToTensor B) A ≠ firstModeProd A Bᵀ) ∧
    (∃ A : Tensor (Fin.append ![2, 2] ![3]),
      0 ≤ A ∧ einsteinRank A = 3 ∧
      (¬ ∃ (U : Tensor (Fin.append ![2, 2] ![2, 2])) (S : Tensor (Fin.append ![2, 2] ![3]))
          (V : Tensor (Fin.append ![3] ![3])),
        IsModeDiagonalTensor S ∧ A = einsteinProd (einsteinProd U S) (einsteinTranspose V)) ∧
      (¬ ∃ (μ : Fin 2 → ℝ) (u : Fin 2 → Tensor ![2, 2]) (v : Fin 2 → Tensor ![3]),
        A = ∑ k : Fin 2, μ k • tensorOuterProd (u k) (v k))) ∧
    (∃ A : Tensor (Fin.append ![2, 2] ![4]),
      0 ≤ A ∧ (∏ a : Fin 2, (![2, 2] : Fin 2 → ℕ) a) ≤ (∏ b : Fin 1, (![4] : Fin 1 → ℕ) b) ∧
      einsteinRank A = (∏ b : Fin 1, (![2, 2] : Fin 2 → ℕ) (Fin.castLE (by decide) b)) ∧
      ¬ HasRightTensorInverse A) ∧
    (∃ (X' Y' : Tensor (Fin.append ![2] ![2])),
      IsUniqueENTF (einsteinId ![2]) (einsteinId ![2]) (einsteinId ![2]) ∧
      IsExactENTF (einsteinId ![2]) X' Y' ∧
      ¬ ∃ (σ : Equiv.Perm (Fin 2)) (d : Fin 2 → ℝ), (∀ i, 0 < d i) ∧
        X' = lastModeProd (einsteinId ![2]) (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ) ∧
        Y' = firstModeProd (einsteinId ![2]) (σ.permMatrix ℝ * Matrix.diagonal d⁻¹)) ∧
    (∃ (A X X' Y Y' : Tensor (Fin.append ![2] ![2])),
      (∀ idx, 0 < A idx) ∧ (∀ idx, 0 < X idx) ∧ (∀ idx, 0 < Y idx) ∧
      (∀ idx, 0 < X' idx) ∧ (∀ idx, 0 < Y' idx) ∧
      IsExactENTF A X Y ∧ IsExactENTF A X' Y' ∧ einsteinRank X = 2 ∧
      ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit Q ∧ (X' = lastModeProd X Qᵀ ∨ X' = lastModeProd X Q)) ∧
    (∃ (A : HyperspectralTensor 1 1 1) (X₀ Q : EndmemberTensor 1 1)
      (Y : AbundanceTensor 1 1 1) (lamX : ℝ),
      0 < lamX ∧
      (∀ idx, 0 < A idx) ∧ (∀ idx, 0 < X₀ idx) ∧ (∀ idx, 0 < Y idx) ∧ (∀ idx, 0 < Q idx) ∧
      ¬ IsMinOn (subproblemF A Y Q lamX) Set.univ (multUpdateX A Y Q lamX X₀)) ∧
    (∃ (Y : AbundanceTensor 1 1 1) (lamY lamS : ℝ),
      0 < lamY ∧ 0 < lamS ∧ (∀ idx, 0 < Y idx) ∧
      let P_unclipped : AbundanceTensor 1 1 1 :=
        fun idx ↦ (|Y idx| - lamS / lamY) * realSign (Y idx)
      (∀ idx, P_unclipped idx < 0) ∧
      subproblemP Y lamY lamS (softThresholdTensor (lamS / lamY) Y) <
        subproblemP Y lamY lamS P_unclipped ∧
      ¬ IsMinOn (subproblemP Y lamY lamS) Set.univ P_unclipped) :=
  ⟨exists_einsteinProd_matToTensor_ne_firstModeProd_transpose,
   exists_not_exists_tensor_svd_isModeDiagonalTensor,
   exists_einsteinRank_eq_prefix_not_hasRightTensorInverse,
   exists_isExactENTF_posMonomial_not_untransposed_lastModeProd,
   exists_isExactENTF_einsteinRank_left_eq_not_exists_isUnit_lastModeProd,
   exists_not_isMinOn_subproblemF_multUpdateX,
   exists_unclipped_prox_not_isMinOn_subproblemP⟩

end Papers.arxiv_2406_11471
