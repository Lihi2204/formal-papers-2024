module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delin Chu, Volker Mehrmann, "Asymptotic
   Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback",
   arXiv:2406.08994 (v3), https://arxiv.org/abs/2406.08994v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08994.PortHamiltonianSystem
public import Papers.arxiv_2406_08994.Section2Lemmas

/-!
# Asymptotic Stabilization and Index Reduction via Structure-Preserving State Feedback

This module formalizes Theorem 3.1 of Delin Chu and Volker Mehrmann,
*Asymptotic Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State
Feedback* (`arXiv:2406.08994v3`): a necessary and sufficient rank characterization for the
existence of a proportional state feedback $u = F x + v$ that preserves the port-Hamiltonian
descriptor structure while making the closed-loop pencil $s E - (\tilde{J} - \tilde{R})$ regular,
of index at most one, and asymptotically stable (all finite eigenvalues in $\mathbb{C}_-$),
together with an explicit closed-form feedback construction.

## Main declarations

- `Papers.arxiv_2406_08994.theorem1StabilizingFeedback`: explicit closed-form state feedback
  matrix achieving closed-loop port-Hamiltonian structure, regularity, index at most one, and
  asymptotic stability.
- `Papers.arxiv_2406_08994.theorem1StabilizingFeedback_isClosedLoopPH`: structure preservation for
  `theorem1StabilizingFeedback`.
- `Papers.arxiv_2406_08994.theorem1StabilizingFeedback_rank_closedLoopR`: rank-matching identity
  $\mathrm{rank}(\tilde{R}) = \mathrm{rank}[R, B_1, B_3]$ for `theorem1StabilizingFeedback`.
- `Papers.arxiv_2406_08994.theorem1StabilizingFeedback_spec`: full sufficiency verification for
  `theorem1StabilizingFeedback` under `\eqref{con1}` and `\eqref{con1-2}`.
- `Papers.arxiv_2406_08994.theorem1_stabilization_iff`: necessary and sufficient characterization
  for structure-preserving asymptotic stabilization.

## Source correspondence

- `main.tex` (`arXiv:2406.08994v3`), Section ,
  Theorem  (`\eqref{con1}`, `\eqref{con1-2}`, lines 643–938):
  `theorem1StabilizingFeedback`, `theorem1StabilizingFeedback_isClosedLoopPH`,
  `theorem1StabilizingFeedback_rank_closedLoopR`, `theorem1StabilizingFeedback_spec`, and
  `theorem1_stabilization_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2406_08994

/-! ### 1. Rank and projection helpers for effective input channels -/

section Helpers

private lemma rank_fromCols_assoc {K p q₁ q₂ q₃ : Type*} [Field K]
    [Fintype q₁] [Fintype q₂] [Fintype q₃]
    (A : Matrix p q₁ K) (B : Matrix p q₂ K) (C : Matrix p q₃ K) :
    (Matrix.fromCols A (Matrix.fromCols B C)).rank =
      (Matrix.fromCols (Matrix.fromCols A B) C).rank := by
  apply rank_eq_of_range_eq
  rw [range_mulVecLin_fromCols, range_mulVecLin_fromCols,
    range_mulVecLin_fromCols, range_mulVecLin_fromCols, sup_assoc]

private lemma rank_fromCols_left_add_mul_eq {K p q r : Type*} [Field K]
    [Fintype q] [Fintype r]
    (A : Matrix p q K) (B : Matrix p r K) (M : Matrix r q K) :
    (Matrix.fromCols (A + B * M) B).rank = (Matrix.fromCols A B).rank := by
  apply rank_eq_of_range_eq
  rw [range_mulVecLin_fromCols, range_mulVecLin_fromCols]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨M *ᵥ x, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    have heq : A *ᵥ x = (A + B * M) *ᵥ x + B *ᵥ (-(M *ᵥ x)) := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
      abel
    rw [Matrix.mulVecLin_apply, heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨-(M *ᵥ x), rfl⟩)

private lemma rank_fromCols_le_of_range_le {K p q₁ q₂ : Type*} [Field K]
    [Fintype q₁] [Fintype q₂]
    (A : Matrix p q₁ K) (B : Matrix p q₂ K) (C : Matrix p q₂ K)
    (hBC : LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin) :
    (Matrix.fromCols A B).rank ≤ (Matrix.fromCols A C).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_fromCols, range_mulVecLin_fromCols]
  exact Submodule.finrank_mono (sup_le le_sup_left (hBC.trans le_sup_right))

private lemma rank_fromCols_ge_left {K p q₁ q₂ : Type*} [Field K]
    [Fintype q₁] [Fintype q₂]
    (A : Matrix p q₁ K) (B : Matrix p q₂ K) :
    A.rank ≤ (Matrix.fromCols A B).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_fromCols]
  exact Submodule.finrank_mono le_sup_left

private lemma rank_le_card_rows {K p q : Type*} [Field K]
    [Fintype p] [Fintype q] (A : Matrix p q K) :
    A.rank ≤ Fintype.card p := by
  rw [Matrix.rank]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)

private lemma rank_fromCols_eq_card_rows_of_left_isUnit {K p q : Type*} [Field K]
    [Fintype p] [DecidableEq p] [Fintype q]
    {A : Matrix p p K} (hA : IsUnit A) (B : Matrix p q K) :
    (Matrix.fromCols A B).rank = Fintype.card p := by
  refine le_antisymm (rank_le_card_rows _) ?_
  calc Fintype.card p = A.rank := (Matrix.rank_of_isUnit A hA).symm
    _ ≤ (Matrix.fromCols A B).rank := rank_fromCols_ge_left A B

private lemma matrix_eq_of_mulVec_eq {p q : Type*} [Fintype q]
    {A B : Matrix p q ℝ} (h : ∀ v : q → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

private lemma rangeBasis_mul_transpose_mul_self_of_transpose_eq {m : Type*} [Fintype m]
    (S : Matrix m m ℝ) :
    rangeBasis S * (rangeBasis S)ᵀ * S = S := by
  refine matrix_eq_of_mulVec_eq fun v ↦ ?_
  have hv : S *ᵥ v ∈ LinearMap.range (rangeBasis S).mulVecLin := by
    rw [range_rangeBasis]
    exact ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := hv
  rw [Matrix.mulVecLin_apply] at hc
  calc (rangeBasis S * (rangeBasis S)ᵀ * S) *ᵥ v
      = (rangeBasis S * (rangeBasis S)ᵀ) *ᵥ (S *ᵥ v) :=
          (Matrix.mulVec_mulVec v (rangeBasis S * (rangeBasis S)ᵀ) S).symm
    _ = (rangeBasis S * (rangeBasis S)ᵀ) *ᵥ (rangeBasis S *ᵥ c) := by rw [← hc]
    _ = rangeBasis S *ᵥ (((rangeBasis S)ᵀ * rangeBasis S) *ᵥ c) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = rangeBasis S *ᵥ c := by rw [transpose_mul_rangeBasis, Matrix.one_mulVec]
    _ = S *ᵥ v := hc

private lemma self_mul_rangeBasis_mul_transpose_of_transpose_eq {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : Sᵀ = S) :
    S * rangeBasis S * (rangeBasis S)ᵀ = S := by
  calc S * rangeBasis S * (rangeBasis S)ᵀ
      = (rangeBasis S * (rangeBasis S)ᵀ * S)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
            Matrix.mul_assoc]
    _ = Sᵀ := by rw [rangeBasis_mul_transpose_mul_self_of_transpose_eq S]
    _ = S := hS

private lemma offDiag_mul_rangeBasis_mul_transpose_of_posSemidef {n m : Type*}
    [Finite n] [Fintype m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) :
    P * rangeBasis S * (rangeBasis S)ᵀ = P := by
  have := Fintype.ofFinite n
  have hT : rangeBasis S * (rangeBasis S)ᵀ * Pᵀ = Pᵀ := by
    refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    have hx : Pᵀ *ᵥ x ∈ LinearMap.range (rangeBasis S).mulVecLin := by
      rw [range_rangeBasis]
      exact transpose_offDiag_mulVec_mem_range_of_posSemidef hW x
    obtain ⟨c, hc⟩ := hx
    rw [Matrix.mulVecLin_apply] at hc
    calc (rangeBasis S * (rangeBasis S)ᵀ * Pᵀ) *ᵥ x
        = (rangeBasis S * (rangeBasis S)ᵀ) *ᵥ (Pᵀ *ᵥ x) :=
            (Matrix.mulVec_mulVec x (rangeBasis S * (rangeBasis S)ᵀ) Pᵀ).symm
      _ = (rangeBasis S * (rangeBasis S)ᵀ) *ᵥ (rangeBasis S *ᵥ c) := by rw [← hc]
      _ = rangeBasis S *ᵥ (((rangeBasis S)ᵀ * rangeBasis S) *ᵥ c) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = rangeBasis S *ᵥ c := by rw [transpose_mul_rangeBasis, Matrix.one_mulVec]
      _ = Pᵀ *ᵥ x := hc
  calc P * rangeBasis S * (rangeBasis S)ᵀ
      = (rangeBasis S * (rangeBasis S)ᵀ * Pᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = P := by rw [hT, Matrix.transpose_transpose]

private lemma add_mul_pinv_mul_rangeBasis_of_posSemidef_skewSymm {m : Type*} [Fintype m]
    {S N : Matrix m m ℝ} (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    (S + N) * (S + N).pinv * rangeBasis S = rangeBasis S := by
  refine matrix_eq_of_mulVec_eq fun c ↦ ?_
  have hc : rangeBasis S *ᵥ c ∈ LinearMap.range S.mulVecLin :=
    (SetLike.ext_iff.mp (range_rangeBasis S) (rangeBasis S *ᵥ c)).mp ⟨c, rfl⟩
  obtain ⟨v, hv⟩ := hc
  rw [Matrix.mulVecLin_apply] at hv
  calc ((S + N) * (S + N).pinv * rangeBasis S) *ᵥ c
      = ((S + N) * (S + N).pinv) *ᵥ (rangeBasis S *ᵥ c) :=
          (Matrix.mulVec_mulVec c ((S + N) * (S + N).pinv) (rangeBasis S)).symm
    _ = ((S + N) * (S + N).pinv) *ᵥ (S *ᵥ v) := by rw [← hv]
    _ = ((S + N) * (S + N).pinv * S) *ᵥ v :=
          Matrix.mulVec_mulVec v ((S + N) * (S + N).pinv) S
    _ = S *ᵥ v := by rw [mul_pinv_mul_self_of_posSemidef_skewSymm hS hN]
    _ = rangeBasis S *ᵥ c := hv

private lemma posDef_transpose_rangeBasis_mul_self_mul_rangeBasis {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    ((rangeBasis S)ᵀ * S * rangeBasis S).PosDef := by
  have hSsym : Sᵀ = S := hS.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSsym,
      Matrix.mul_assoc]
  · let v : m → ℝ := rangeBasis S *ᵥ c
    have hv_ne : v ≠ 0 := fun hv0 ↦
      hc ((isRangeBasis_rangeBasis S).1.mulVec_injective (hv0.trans (Matrix.mulVec_zero _).symm))
    have hv_mem : v ∈ LinearMap.range S.mulVecLin := by
      rw [← range_rangeBasis]
      exact ⟨c, rfl⟩
    have hquad : star c ⬝ᵥ (((rangeBasis S)ᵀ * S * rangeBasis S) *ᵥ c) = v ⬝ᵥ (S *ᵥ v) := by
      calc star c ⬝ᵥ (((rangeBasis S)ᵀ * S * rangeBasis S) *ᵥ c)
          = c ⬝ᵥ ((rangeBasis S)ᵀ *ᵥ (S *ᵥ v)) := by
              simp only [star_trivial, v]
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (c ᵥ* (rangeBasis S)ᵀ) ⬝ᵥ (S *ᵥ v) :=
              Matrix.dotProduct_mulVec c (rangeBasis S)ᵀ (S *ᵥ v)
        _ = v ⬝ᵥ (S *ᵥ v) := by rw [Matrix.vecMul_transpose]
    rw [hquad]
    have hnonneg : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v
    refine lt_of_le_of_ne hnonneg (fun h0 ↦ hv_ne ?_)
    have hSv : S *ᵥ v = 0 := (posSemidef_mulVec_eq_zero_iff hS v).mpr h0.symm
    obtain ⟨y, hy⟩ := hv_mem
    rw [Matrix.mulVecLin_apply] at hy
    have hvv : v ⬝ᵥ v = 0 := by
      calc v ⬝ᵥ v = (S *ᵥ y) ⬝ᵥ v := by rw [← hy]
        _ = (y ᵥ* Sᵀ) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = y ⬝ᵥ (Sᵀ *ᵥ v) := (Matrix.dotProduct_mulVec y Sᵀ v).symm
        _ = 0 := by rw [hSsym, hSv, dotProduct_zero]
    ext i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (v k))).mp hvv
    exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

private lemma dotProduct_mulVec_eq_zero_of_add_three_posSemidef {n : Type*} [Fintype n]
    {A B C : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    {x : n → ℝ} (hx : (A + B + C) *ᵥ x = 0) :
    x ⬝ᵥ (A *ᵥ x) = 0 ∧ x ⬝ᵥ (B *ᵥ x) = 0 ∧ x ⬝ᵥ (C *ᵥ x) = 0 := by
  have ha : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  have hb : 0 ≤ x ⬝ᵥ (B *ᵥ x) := by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg x
  have hc : 0 ≤ x ⬝ᵥ (C *ᵥ x) := by simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg x
  have hsum : x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ x) + x ⬝ᵥ (C *ᵥ x) = 0 := by
    have h0 : x ⬝ᵥ ((A + B + C) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add] at h0
    exact h0
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma transpose_mul_transpose {n k : Type*} [Fintype k] (A B : Matrix n k ℝ) :
    (A * Bᵀ)ᵀ = B * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma transpose_mul_symm_mul_transpose {n k : Type*} [Fintype k] (M : Matrix n k ℝ)
    {A : Matrix k k ℝ} (hA : Aᵀ = A) : (M * A * Mᵀ)ᵀ = M * A * Mᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

private lemma eq_zero_of_dotProduct_self_eq_zero {k : Type*} [Fintype k] {v : k → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  have hsum : ∑ i : k, v i * v i = 0 := hv
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))).mp hsum
  ext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma dotProduct_mul_transpose_mulVec {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) (B : Matrix n k ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((A * Bᵀ) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
  calc x ⬝ᵥ ((A * Bᵀ) *ᵥ x)
      = (x ᵥ* A) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = (Aᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]

private lemma dotProduct_mul_mul_transpose {n k : Type*} [Fintype n] [Fintype k]
    (M : Matrix n k ℝ) (A : Matrix k k ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
  have hxM : x ᵥ* M = Mᵀ *ᵥ x := by
    simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Mᵀ x
  calc x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x)
      = (x ᵥ* (M * A)) ⬝ᵥ (Mᵀ *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = ((x ᵥ* M) ᵥ* A) ⬝ᵥ (Mᵀ *ᵥ x) := by rw [Matrix.vecMul_vecMul]
    _ = ((Mᵀ *ᵥ x) ᵥ* A) ⬝ᵥ (Mᵀ *ᵥ x) := by rw [hxM]
    _ = (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) :=
          (Matrix.dotProduct_mulVec (Mᵀ *ᵥ x) A (Mᵀ *ᵥ x)).symm

private lemma posSemidef_mul_transpose {n k : Type*} [Finite n] [Fintype k]
    (M : Matrix n k ℝ) : (M * Mᵀ).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · simp only [star_trivial]
    have hq : x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
      simpa using dotProduct_mul_mul_transpose M 1 x
    rw [hq]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

private lemma dotProduct_mulVec_transpose_mulVec {n m k : Type*} [Fintype n] [Fintype m]
    [Fintype k] (B₁ : Matrix n k ℝ) (U₁ : Matrix m k ℝ) (S : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u) = x ⬝ᵥ ((B₁ * U₁ᵀ * S) *ᵥ u) := by
  calc (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u)
      = ((B₁ᵀ *ᵥ x) ᵥ* U₁ᵀ) ⬝ᵥ (S *ᵥ u) := by rw [Matrix.vecMul_transpose]
    _ = (B₁ᵀ *ᵥ x) ⬝ᵥ (U₁ᵀ *ᵥ (S *ᵥ u)) :=
          (Matrix.dotProduct_mulVec (B₁ᵀ *ᵥ x) U₁ᵀ (S *ᵥ u)).symm
    _ = (x ᵥ* B₁) ⬝ᵥ (U₁ᵀ *ᵥ (S *ᵥ u)) := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = x ⬝ᵥ ((B₁ * U₁ᵀ * S) *ᵥ u) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]

end Helpers

/-! ### 2. Explicit closed-form stabilizing feedback and Theorem 3.1 -/

section Theorem1

variable {n m : Type*} [Fintype m]

/-- Explicit closed-form proportional state feedback matrix
$$F = -(2 : \mathbb{R}) \cdot (S + N)^{(+)} \mathcal{R}(S)
  \bigl((G - P)(S + N)^{(+)}\mathcal{R}(S)\mathcal{R}(S)^\top S \mathcal{R}(S) +
  P \mathcal{R}(S)\bigr)^\top -
  \mathcal{S}_\infty(S + N) \bigl((G - P)\mathcal{S}_\infty(S + N)\bigr)^\top$$
achieving closed-loop port-Hamiltonian structure, regularity, index at most one, and asymptotic
stability in Theorem 3.1. -/
noncomputable def theorem1StabilizingFeedback
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) : Matrix m n ℝ :=
  let U₁ := rangeBasis S
  let U₃ := rightNullBasis (S + N)
  let B₁ := (G - P) * (S + N).pinv * U₁
  let B₃ := (G - P) * U₃
  let P₁ := P * U₁
  let S₁₁ := U₁ᵀ * S * U₁
  let F₁ := -(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ
  let F₃ := -B₃ᵀ
  (S + N).pinv * U₁ * F₁ + U₃ * F₃

/-- Definitional unfolding of `theorem1StabilizingFeedback`. -/
theorem theorem1StabilizingFeedback_def
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    theorem1StabilizingFeedback G P S N =
      let U₁ := rangeBasis S
      let U₃ := rightNullBasis (S + N)
      let B₁ := (G - P) * (S + N).pinv * U₁
      let B₃ := (G - P) * U₃
      let P₁ := P * U₁
      let S₁₁ := U₁ᵀ * S * U₁
      let F₁ := -(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ
      let F₃ := -B₃ᵀ
      (S + N).pinv * U₁ * F₁ + U₃ * F₃ := rfl

/-- Entrywise evaluation of `theorem1StabilizingFeedback`. -/
@[simp, grind =] theorem theorem1StabilizingFeedback_apply
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (i : m) (j : n) :
    theorem1StabilizingFeedback G P S N i j =
      (((S + N).pinv * rangeBasis S *
          (-(2 : ℝ) • ((G - P) * (S + N).pinv * rangeBasis S *
            ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ)) +
        rightNullBasis (S + N) * (-((G - P) * rightNullBasis (S + N))ᵀ)) i j := rfl

private lemma sub_mul_theorem1StabilizingFeedback
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    (G - P) * theorem1StabilizingFeedback G P S N =
      ((G - P) * (S + N).pinv * rangeBasis S) *
        (-(2 : ℝ) • ((G - P) * (S + N).pinv * rangeBasis S *
          ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ) +
      ((G - P) * rightNullBasis (S + N)) * (-((G - P) * rightNullBasis (S + N))ᵀ) := by
  simp only [theorem1StabilizingFeedback, Matrix.mul_add, Matrix.mul_assoc]

variable [Finite n]

private lemma add_mul_theorem1StabilizingFeedback
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (S + N) * theorem1StabilizingFeedback G P S N =
      rangeBasis S *
        (-(2 : ℝ) • ((G - P) * (S + N).pinv * rangeBasis S *
          ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ) := by
  calc (S + N) * theorem1StabilizingFeedback G P S N
      = ((S + N) * (S + N).pinv * rangeBasis S) *
          (-(2 : ℝ) • ((G - P) * (S + N).pinv * rangeBasis S *
            ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ) +
        ((S + N) * rightNullBasis (S + N)) * (-((G - P) * rightNullBasis (S + N))ᵀ) := by
          simp only [theorem1StabilizingFeedback, Matrix.mul_add, Matrix.mul_assoc]
    _ = rangeBasis S *
          (-(2 : ℝ) • ((G - P) * (S + N).pinv * rangeBasis S *
            ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ) := by
          rw [add_mul_pinv_mul_rangeBasis_of_posSemidef_skewSymm hsys.posSemidef_S hsys.skewSymm_N,
            mul_rightNullBasis, Matrix.zero_mul, add_zero]

private lemma closedLoopP_theorem1StabilizingFeedback
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    closedLoopP P S N (theorem1StabilizingFeedback G P S N) =
      -((G - P) * (S + N).pinv * rangeBasis S) * (rangeBasis S)ᵀ * S := by
  let U₁ := rangeBasis S
  let B₁ := (G - P) * (S + N).pinv * U₁
  let P₁ := P * U₁
  let S₁₁ := U₁ᵀ * S * U₁
  have hP₁U₁ : P₁ * U₁ᵀ = P :=
    offDiag_mul_rangeBasis_mul_transpose_of_posSemidef hsys.posSemidef_W
  have hS₁₁U₁ : S₁₁ * U₁ᵀ = U₁ᵀ * S := by
    calc S₁₁ * U₁ᵀ = U₁ᵀ * (S * U₁ * U₁ᵀ) := by simp only [S₁₁, Matrix.mul_assoc]
      _ = U₁ᵀ * S := by rw [self_mul_rangeBasis_mul_transpose_of_transpose_eq hsys.transpose_S]
  have hadd_mul : (S + N) * theorem1StabilizingFeedback G P S N =
      U₁ * (-(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ) :=
    add_mul_theorem1StabilizingFeedback hsys
  apply Matrix.transpose_injective
  rw [transpose_closedLoopP, hadd_mul]
  change Pᵀ + (1 / 2 : ℝ) • (U₁ * (-(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ)) = (-B₁ * U₁ᵀ * S)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_neg, hsys.transpose_S, Matrix.mul_neg]
  calc Pᵀ + (1 / 2 : ℝ) • (U₁ * (-(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ))
      = Pᵀ - U₁ * (B₁ * S₁₁ + P₁)ᵀ := by
          rw [Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * (-(2 : ℝ)) = -1 by norm_num,
            neg_one_smul, ← sub_eq_add_neg]
    _ = Pᵀ - (U₁ * S₁₁ᵀ * B₁ᵀ + U₁ * P₁ᵀ) := by
          rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = Pᵀ - ((S₁₁ * U₁ᵀ)ᵀ * B₁ᵀ + (P₁ * U₁ᵀ)ᵀ) := by
          rw [Matrix.transpose_mul S₁₁ U₁ᵀ, Matrix.transpose_transpose,
            Matrix.transpose_mul P₁ U₁ᵀ, Matrix.transpose_transpose]
    _ = Pᵀ - (S * U₁ * B₁ᵀ + Pᵀ) := by
          rw [hS₁₁U₁, hP₁U₁, Matrix.transpose_mul, Matrix.transpose_transpose, hsys.transpose_S]
    _ = S * -(U₁ * B₁ᵀ) := by
          rw [Matrix.mul_assoc S U₁ B₁ᵀ, Matrix.mul_neg]; abel

omit [Finite n] in
private lemma closedLoopR_theorem1StabilizingFeedback
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    closedLoopR R G P (theorem1StabilizingFeedback G P S N) =
      (R + ((G - P) * (S + N).pinv * rangeBasis S) * (P * rangeBasis S)ᵀ +
          (P * rangeBasis S) * ((G - P) * (S + N).pinv * rangeBasis S)ᵀ +
          ((G - P) * (S + N).pinv * rangeBasis S) *
            ((rangeBasis S)ᵀ * S * rangeBasis S) *
            ((G - P) * (S + N).pinv * rangeBasis S)ᵀ) +
        ((G - P) * (S + N).pinv * rangeBasis S) *
          ((rangeBasis S)ᵀ * S * rangeBasis S) *
          ((G - P) * (S + N).pinv * rangeBasis S)ᵀ +
        ((G - P) * rightNullBasis (S + N)) * ((G - P) * rightNullBasis (S + N))ᵀ := by
  let U₁ := rangeBasis S
  let B₁ := (G - P) * (S + N).pinv * U₁
  let B₃ := (G - P) * rightNullBasis (S + N)
  let P₁ := P * U₁
  let S₁₁ := U₁ᵀ * S * U₁
  have hS₁₁sym : S₁₁ᵀ = S₁₁ := by
    simpa only [S₁₁, Matrix.transpose_transpose] using
      transpose_mul_symm_mul_transpose U₁ᵀ hsys.transpose_S
  have hBF : (G - P) * theorem1StabilizingFeedback G P S N =
      -(2 : ℝ) • (B₁ * S₁₁ * B₁ᵀ + B₁ * P₁ᵀ) - B₃ * B₃ᵀ := by
    calc (G - P) * theorem1StabilizingFeedback G P S N
        = B₁ * (-(2 : ℝ) • (B₁ * S₁₁ + P₁)ᵀ) + B₃ * (-B₃ᵀ) :=
            sub_mul_theorem1StabilizingFeedback G P S N
      _ = -(2 : ℝ) • (B₁ * (S₁₁ᵀ * B₁ᵀ + P₁ᵀ)) - B₃ * B₃ᵀ := by
            rw [Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_mul,
              Matrix.mul_neg, ← sub_eq_add_neg]
      _ = -(2 : ℝ) • (B₁ * S₁₁ * B₁ᵀ + B₁ * P₁ᵀ) - B₃ * B₃ᵀ := by
            rw [hS₁₁sym, Matrix.mul_add, Matrix.mul_assoc B₁ S₁₁ B₁ᵀ]
  have hBFT : (-(2 : ℝ) • (B₁ * S₁₁ * B₁ᵀ + B₁ * P₁ᵀ) - B₃ * B₃ᵀ)ᵀ =
      -(2 : ℝ) • (B₁ * S₁₁ * B₁ᵀ + P₁ * B₁ᵀ) - B₃ * B₃ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      transpose_mul_symm_mul_transpose B₁ hS₁₁sym, transpose_mul_transpose B₁ P₁,
      transpose_mul_transpose B₃ B₃]
  rw [closedLoopR_def, ← Matrix.transpose_mul (G - P)]
  change R - (1 / 2 : ℝ) • ((G - P) * theorem1StabilizingFeedback G P S N +
      ((G - P) * theorem1StabilizingFeedback G P S N)ᵀ) =
    (R + B₁ * P₁ᵀ + P₁ * B₁ᵀ + B₁ * S₁₁ * B₁ᵀ) + B₁ * S₁₁ * B₁ᵀ + B₃ * B₃ᵀ
  rw [hBF, hBFT]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma posSemidef_R0_of_isPHDescriptorSystem
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (R + ((G - P) * (S + N).pinv * rangeBasis S) * (P * rangeBasis S)ᵀ +
        (P * rangeBasis S) * ((G - P) * (S + N).pinv * rangeBasis S)ᵀ +
        ((G - P) * (S + N).pinv * rangeBasis S) *
          ((rangeBasis S)ᵀ * S * rangeBasis S) *
          ((G - P) * (S + N).pinv * rangeBasis S)ᵀ).PosSemidef := by
  have := Fintype.ofFinite n
  let U₁ := rangeBasis S
  let B₁ := (G - P) * (S + N).pinv * U₁
  let P₁ := P * U₁
  let S₁₁ := U₁ᵀ * S * U₁
  have hS₁₁sym : S₁₁ᵀ = S₁₁ := by
    simpa only [S₁₁, Matrix.transpose_transpose] using
      transpose_mul_symm_mul_transpose U₁ᵀ hsys.transpose_S
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (R + B₁ * P₁ᵀ + P₁ * B₁ᵀ + B₁ * S₁₁ * B₁ᵀ)ᵀ =
      R + B₁ * P₁ᵀ + P₁ * B₁ᵀ + B₁ * S₁₁ * B₁ᵀ
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, hsys.transpose_R,
      transpose_mul_transpose B₁ P₁, transpose_mul_transpose P₁ B₁,
      transpose_mul_symm_mul_transpose B₁ hS₁₁sym]
    ext i j
    simp only [Matrix.add_apply]
    ring
  · let u : m → ℝ := U₁ *ᵥ (B₁ᵀ *ᵥ x)
    have hquad : star x ⬝ᵥ
        ((R + B₁ * P₁ᵀ + P₁ * B₁ᵀ + B₁ * S₁₁ * B₁ᵀ) *ᵥ x) =
        Sum.elim x u ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim x u := by
      simp only [star_trivial, dotProduct_phDissipationMatrix_mulVec, Matrix.add_mulVec,
        dotProduct_add]
      have h2 : x ⬝ᵥ ((P₁ * B₁ᵀ) *ᵥ x) = x ⬝ᵥ (P *ᵥ u) := by
        dsimp only [P₁, u]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : x ⬝ᵥ ((B₁ * P₁ᵀ) *ᵥ x) = x ⬝ᵥ (P *ᵥ u) := by
        calc x ⬝ᵥ ((B₁ * P₁ᵀ) *ᵥ x)
            = (B₁ᵀ *ᵥ x) ⬝ᵥ (P₁ᵀ *ᵥ x) := dotProduct_mul_transpose_mulVec B₁ P₁ x
          _ = ((B₁ᵀ *ᵥ x) ᵥ* P₁ᵀ) ⬝ᵥ x := Matrix.dotProduct_mulVec (B₁ᵀ *ᵥ x) P₁ᵀ x
          _ = (P₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ (P₁ *ᵥ (B₁ᵀ *ᵥ x)) := dotProduct_comm _ _
          _ = x ⬝ᵥ (P *ᵥ u) := by
                dsimp only [P₁, u]
                rw [← Matrix.mulVec_mulVec]
      have h3 : x ⬝ᵥ ((B₁ * S₁₁ * B₁ᵀ) *ᵥ x) = u ⬝ᵥ (S *ᵥ u) := by
        calc x ⬝ᵥ ((B₁ * S₁₁ * B₁ᵀ) *ᵥ x)
            = (B₁ᵀ *ᵥ x) ⬝ᵥ (S₁₁ *ᵥ (B₁ᵀ *ᵥ x)) := dotProduct_mul_mul_transpose B₁ S₁₁ x
          _ = (B₁ᵀ *ᵥ x) ⬝ᵥ (U₁ᵀ *ᵥ (S *ᵥ u)) := by
                dsimp only [S₁₁, u]
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = ((B₁ᵀ *ᵥ x) ᵥ* U₁ᵀ) ⬝ᵥ (S *ᵥ u) :=
                Matrix.dotProduct_mulVec (B₁ᵀ *ᵥ x) U₁ᵀ (S *ᵥ u)
          _ = u ⬝ᵥ (S *ᵥ u) := by
                dsimp only [u]
                rw [Matrix.vecMul_transpose]
      rw [h1, h2, h3]
      ring
    rw [hquad]
    simpa only [star_trivial] using hsys.posSemidef_W.dotProduct_mulVec_nonneg (Sum.elim x u)

/-- The explicit feedback `theorem1StabilizingFeedback G P S N` preserves the port-Hamiltonian
descriptor structure for every open-loop port-Hamiltonian descriptor system. -/
theorem theorem1StabilizingFeedback_isClosedLoopPH
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    IsClosedLoopPH E J R G P S N (theorem1StabilizingFeedback G P S N) := by
  have := Fintype.ofFinite n
  rw [isClosedLoopPH_iff_posSemidef_closedLoopW hsys]
  let U₁ := rangeBasis S
  let B₁ := (G - P) * (S + N).pinv * U₁
  let B₃ := (G - P) * rightNullBasis (S + N)
  let R₀ := R + B₁ * (P * U₁)ᵀ + (P * U₁) * B₁ᵀ + B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ
  have hR₀_psd : R₀.PosSemidef := posSemidef_R0_of_isPHDescriptorSystem hsys
  have hB₃_psd : (B₃ * B₃ᵀ).PosSemidef := posSemidef_mul_transpose B₃
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, closedLoopW_def,
      transpose_phDissipationMatrix_eq_self_iff, transpose_closedLoopR_eq_self_iff]
    exact ⟨hsys.transpose_R, hsys.transpose_S⟩
  · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (_ | _) <;> rfl
    let x : n → ℝ := z ∘ Sum.inl
    let u : m → ℝ := z ∘ Sum.inr
    let w : m → ℝ := u - U₁ *ᵥ (B₁ᵀ *ᵥ x)
    have hquad : star z ⬝ᵥ (closedLoopW R G P S N (theorem1StabilizingFeedback G P S N) *ᵥ z) =
        x ⬝ᵥ (R₀ *ᵥ x) + x ⬝ᵥ ((B₃ * B₃ᵀ) *ᵥ x) + w ⬝ᵥ (S *ᵥ w) := by
      rw [hz]
      simp only [star_trivial, closedLoopW_def, dotProduct_phDissipationMatrix_mulVec,
        closedLoopR_theorem1StabilizingFeedback hsys,
        closedLoopP_theorem1StabilizingFeedback hsys, Matrix.add_mulVec, dotProduct_add]
      have hcross₁ : (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u) =
          -(x ⬝ᵥ ((-B₁ * U₁ᵀ * S) *ᵥ u)) := by
        rw [dotProduct_mulVec_transpose_mulVec, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      have hcross₂ : u ⬝ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x))) =
          -(x ⬝ᵥ ((-B₁ * U₁ᵀ * S) *ᵥ u)) := by
        calc u ⬝ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x)))
            = (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x))) ⬝ᵥ u := dotProduct_comm _ _
          _ = ((U₁ *ᵥ (B₁ᵀ *ᵥ x)) ᵥ* Sᵀ) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
          _ = (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (Sᵀ *ᵥ u) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u) := by rw [hsys.transpose_S]
          _ = -(x ⬝ᵥ ((-B₁ * U₁ᵀ * S) *ᵥ u)) := hcross₁
      have hdiag : (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x))) =
          x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) := by
        calc (U₁ *ᵥ (B₁ᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x)))
            = ((B₁ᵀ *ᵥ x) ᵥ* U₁ᵀ) ⬝ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x))) := by
                rw [Matrix.vecMul_transpose]
          _ = (B₁ᵀ *ᵥ x) ⬝ᵥ (U₁ᵀ *ᵥ (S *ᵥ (U₁ *ᵥ (B₁ᵀ *ᵥ x)))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = (B₁ᵀ *ᵥ x) ⬝ᵥ ((U₁ᵀ * S * U₁) *ᵥ (B₁ᵀ *ᵥ x)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) :=
                (dotProduct_mul_mul_transpose B₁ (U₁ᵀ * S * U₁) x).symm
      have hwS : w ⬝ᵥ (S *ᵥ w) =
          u ⬝ᵥ (S *ᵥ u) + 2 * (x ⬝ᵥ ((-B₁ * U₁ᵀ * S) *ᵥ u)) +
            x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) := by
        dsimp only [w]
        rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross₁, hcross₂,
          hdiag]
        ring
      have hR₀x : x ⬝ᵥ (R₀ *ᵥ x) =
          x ⬝ᵥ (R *ᵥ x) + x ⬝ᵥ ((B₁ * (P * U₁)ᵀ) *ᵥ x) + x ⬝ᵥ (((P * U₁) * B₁ᵀ) *ᵥ x) +
            x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) := by
        dsimp only [R₀]
        simp only [Matrix.add_mulVec, dotProduct_add]
      change x ⬝ᵥ (R *ᵥ x) + x ⬝ᵥ ((B₁ * (P * U₁)ᵀ) *ᵥ x) + x ⬝ᵥ (((P * U₁) * B₁ᵀ) *ᵥ x) +
          x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) + x ⬝ᵥ ((B₁ * (U₁ᵀ * S * U₁) * B₁ᵀ) *ᵥ x) +
          x ⬝ᵥ ((B₃ * B₃ᵀ) *ᵥ x) + 2 * (x ⬝ᵥ ((-B₁ * U₁ᵀ * S) *ᵥ u)) + u ⬝ᵥ (S *ᵥ u) =
        x ⬝ᵥ (R₀ *ᵥ x) + x ⬝ᵥ ((B₃ * B₃ᵀ) *ᵥ x) + w ⬝ᵥ (S *ᵥ w)
      rw [hR₀x, hwS]
      ring
    rw [hquad]
    have h1 : 0 ≤ x ⬝ᵥ (R₀ *ᵥ x) := by
      simpa only [star_trivial] using hR₀_psd.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ x ⬝ᵥ ((B₃ * B₃ᵀ) *ᵥ x) := by
      simpa only [star_trivial] using hB₃_psd.dotProduct_mulVec_nonneg x
    have h3 : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
      simpa only [star_trivial] using hsys.posSemidef_S.dotProduct_mulVec_nonneg w
    linarith

end Theorem1

section Theorem1RankAndSpec

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Rank-matching identity for `theorem1StabilizingFeedback`:
$\mathrm{rank}(\tilde{R}) = \mathrm{rank}[R, B_1, B_3]$. -/
theorem theorem1StabilizingFeedback_rank_closedLoopR
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (closedLoopR R G P (theorem1StabilizingFeedback G P S N)).rank =
      (Matrix.fromCols R
        (Matrix.fromCols ((G - P) * (S + N).pinv * rangeBasis S)
          ((G - P) * rightNullBasis (S + N)))).rank := by
  let U₁ := rangeBasis S
  let B₁ := (G - P) * (S + N).pinv * U₁
  let B₃ := (G - P) * rightNullBasis (S + N)
  let S₁₁ := U₁ᵀ * S * U₁
  let R₀ := R + B₁ * (P * U₁)ᵀ + (P * U₁) * B₁ᵀ + B₁ * S₁₁ * B₁ᵀ
  let tildeR := closedLoopR R G P (theorem1StabilizingFeedback G P S N)
  have hR₀_psd : R₀.PosSemidef := posSemidef_R0_of_isPHDescriptorSystem hsys
  have hS₁₁_pd : S₁₁.PosDef := posDef_transpose_rangeBasis_mul_self_mul_rangeBasis hsys.posSemidef_S
  have hB₁_psd : (B₁ * S₁₁ * B₁ᵀ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact transpose_mul_symm_mul_transpose B₁ hS₁₁_pd.isHermitian
    · simp only [star_trivial, dotProduct_mul_mul_transpose]
      simpa only [star_trivial] using hS₁₁_pd.posSemidef.dotProduct_mulVec_nonneg (B₁ᵀ *ᵥ x)
  have hB₃_psd : (B₃ * B₃ᵀ).PosSemidef := posSemidef_mul_transpose B₃
  have hsplit : tildeR = R₀ + B₁ * S₁₁ * B₁ᵀ + B₃ * B₃ᵀ :=
    closedLoopR_theorem1StabilizingFeedback hsys
  have hker : LinearMap.ker tildeR.mulVecLin =
      LinearMap.ker (Matrix.fromCols R (Matrix.fromCols B₁ B₃))ᵀ.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.transpose_fromCols,
      hsys.transpose_R, Matrix.fromRows_mulVec]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hsplit] at hx
      obtain ⟨h0, h1, h3⟩ := dotProduct_mulVec_eq_zero_of_add_three_posSemidef
        hR₀_psd hB₁_psd hB₃_psd hx
      have hB₃x : B₃ᵀ *ᵥ x = 0 := by
        have hdot : (B₃ᵀ *ᵥ x) ⬝ᵥ (B₃ᵀ *ᵥ x) = 0 := by
          have hq : x ⬝ᵥ ((B₃ * B₃ᵀ) *ᵥ x) = (B₃ᵀ *ᵥ x) ⬝ᵥ (B₃ᵀ *ᵥ x) := by
            simpa using dotProduct_mul_mul_transpose B₃ 1 x
          rw [← hq]; exact h3
        exact eq_zero_of_dotProduct_self_eq_zero hdot
      have hB₁x : B₁ᵀ *ᵥ x = 0 := by
        by_contra hne
        have hpos := hS₁₁_pd.dotProduct_mulVec_pos hne
        simp only [star_trivial] at hpos
        rw [dotProduct_mul_mul_transpose] at h1
        linarith
      have hRx_quad : x ⬝ᵥ (R *ᵥ x) = 0 := by
        have hP₁x : (P * U₁) *ᵥ (B₁ᵀ *ᵥ x) = 0 := by rw [hB₁x, Matrix.mulVec_zero]
        have hSB₁x : (B₁ * S₁₁ * B₁ᵀ) *ᵥ x = 0 := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB₁x,
            Matrix.mulVec_zero, Matrix.mulVec_zero]
        have hBP₁x : x ⬝ᵥ ((B₁ * (P * U₁)ᵀ) *ᵥ x) = 0 := by
          calc x ⬝ᵥ ((B₁ * (P * U₁)ᵀ) *ᵥ x)
              = (x ᵥ* B₁) ⬝ᵥ ((P * U₁)ᵀ *ᵥ x) := by
                  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            _ = (B₁ᵀ *ᵥ x) ⬝ᵥ ((P * U₁)ᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
            _ = 0 := by rw [hB₁x, zero_dotProduct]
        have hP₁Bx : x ⬝ᵥ (((P * U₁) * B₁ᵀ) *ᵥ x) = 0 := by
          rw [← Matrix.mulVec_mulVec, hB₁x, Matrix.mulVec_zero, dotProduct_zero]
        have h0' : x ⬝ᵥ (R *ᵥ x) + x ⬝ᵥ ((B₁ * (P * U₁)ᵀ) *ᵥ x) +
            x ⬝ᵥ (((P * U₁) * B₁ᵀ) *ᵥ x) + x ⬝ᵥ ((B₁ * S₁₁ * B₁ᵀ) *ᵥ x) = 0 := by
          simpa only [R₀, Matrix.add_mulVec, dotProduct_add] using h0
        linarith
      have hRx : R *ᵥ x = 0 := (posSemidef_mulVec_eq_zero_iff hsys.posSemidef_R x).mpr hRx_quad
      rw [hRx, hB₁x, hB₃x]
      ext (_ | (_ | _)) <;> rfl
    · have hRx : R *ᵥ x = 0 := funext fun i ↦ by
        simpa using congrFun hx (Sum.inl i)
      have hB₁x : B₁ᵀ *ᵥ x = 0 := funext fun j ↦ by
        simpa using congrFun hx (Sum.inr (Sum.inl j))
      have hB₃x : B₃ᵀ *ᵥ x = 0 := funext fun j ↦ by
        simpa using congrFun hx (Sum.inr (Sum.inr j))
      have hPx : Pᵀ *ᵥ x = 0 :=
        transpose_offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix hsys.posSemidef_W hRx
      have hP₁x : (P * U₁)ᵀ *ᵥ x = 0 := by
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hPx, Matrix.mulVec_zero]
      rw [hsplit]
      dsimp only [R₀]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hRx, hP₁x, hB₁x,
        hB₃x, Matrix.mulVec_zero, add_zero]
  have hfin_tilde :
      tildeR.rank + Module.finrank ℝ (LinearMap.ker tildeR.mulVecLin) = Fintype.card n := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker tildeR.mulVecLin
  have hfin_rhs :
      (Matrix.fromCols R (Matrix.fromCols B₁ B₃)).rank +
        Module.finrank ℝ (LinearMap.ker (Matrix.fromCols R (Matrix.fromCols B₁ B₃))ᵀ.mulVecLin) =
        Fintype.card n := by
    rw [← Matrix.rank_transpose]
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker
        (Matrix.fromCols R (Matrix.fromCols B₁ B₃))ᵀ.mulVecLin
  rw [hker] at hfin_tilde
  exact Nat.add_right_cancel (hfin_tilde.trans hfin_rhs.symm)

/-- **Sufficiency of Theorem 3.1**: under the rank conditions `\eqref{con1}` and
`\eqref{con1-2}`, the explicit feedback `F := theorem1StabilizingFeedback G P S N` yields a
port-Hamiltonian closed-loop system whose pencil $s E - (\tilde{J} - \tilde{R})$ is regular, of
index at most one, and has all finite eigenvalues in `openLHP`. -/
theorem theorem1StabilizingFeedback_spec
    [DecidableEq n]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N)
    (hstab : ∀ s ∈ imagAxis,
      (Matrix.fromCols (pencilEval E (J - R) s)
        (Matrix.fromCols (toComplexMatrix ((G - P) * (S + N).pinv * rangeBasis S))
          (toComplexMatrix ((G - P) * rightNullBasis (S + N))))).rank = Fintype.card n)
    (hind : (Matrix.fromCols E
      (Matrix.fromCols ((J - R) * rightNullBasis E)
        (Matrix.fromCols ((G - P) * (S + N).pinv * rangeBasis S)
          ((G - P) * rightNullBasis (S + N))))).rank = Fintype.card n) :
    let F := theorem1StabilizingFeedback G P S N
    IsClosedLoopPH E J R G P S N F ∧
      IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) ∧
      IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) ∧
      HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F) := by
  intro F
  have hcl : IsClosedLoopPH E J R G P S N F :=
    theorem1StabilizingFeedback_isClosedLoopPH hsys
  set B₁ := (G - P) * (S + N).pinv * rangeBasis S
  set B₃ := (G - P) * rightNullBasis (S + N)
  set Beff := Matrix.fromCols B₁ B₃
  let Fhat := Matrix.fromRows
    (-(2 : ℝ) • (B₁ * ((rangeBasis S)ᵀ * S * rangeBasis S) + P * rangeBasis S)ᵀ)
    (-B₃ᵀ)
  have hBeffFhat : Beff * Fhat = (G - P) * F := by
    dsimp only [Beff, Fhat]
    rw [Matrix.fromCols_mul_fromRows]
    exact (sub_mul_theorem1StabilizingFeedback G P S N).symm
  have hFhatTBeffT : Fhatᵀ * Beffᵀ = Fᵀ * (G - P)ᵀ := by
    rw [← Matrix.transpose_mul, hBeffFhat, Matrix.transpose_mul]
  have hRtilde_psd : (R - (1 / 2 : ℝ) • (Beff * Fhat + Fhatᵀ * Beffᵀ)).PosSemidef := by
    rw [hBeffFhat, hFhatTBeffT, ← closedLoopR_def]
    exact (isClosedLoopPH_iff.mp hcl).posSemidef_R
  have hRtilde_rank :
      (R - (1 / 2 : ℝ) • (Beff * Fhat + Fhatᵀ * Beffᵀ)).rank =
        (Matrix.fromCols R Beff).rank := by
    rw [hBeffFhat, hFhatTBeffT, ← closedLoopR_def]
    exact theorem1StabilizingFeedback_rank_closedLoopR hsys
  have hstab' : ∀ s ∈ imagAxis,
      (Matrix.fromCols (pencilEval E (J - R) s) (toComplexMatrix Beff)).rank = Fintype.card n := by
    intro s hs
    simpa only [Beff, toComplexMatrix_fromCols] using hstab s hs
  have hlhp : HasFiniteEigenvaluesInOpenLHP E (J - R + Beff * Fhat) :=
    lemma2_finiteEigenvalues_in_openLHP hsys.posSemidef_E hsys.posSemidef_R hsys.skewSymm_J
      hstab' hRtilde_psd hRtilde_rank
  have hreg_idx : IsRegularPencil E (J - R + Beff * Fhat) ∧
      IsIndexAtMostOne E (J - R + Beff * Fhat) :=
    lemma3_regular_and_indexAtMostOne hsys.posSemidef_E hsys.posSemidef_R hsys.skewSymm_J
      hind hRtilde_psd hRtilde_rank
  rw [hBeffFhat, ← closedLoopJ_sub_closedLoopR] at hlhp hreg_idx
  exact ⟨hcl, hreg_idx.1, hreg_idx.2, hlhp⟩

private lemma theorem1_necessity_ranks
    [DecidableEq n]
    {k : Type*} [Fintype k]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {F : Matrix m n ℝ}
    (Beff : Matrix n k ℝ)
    (hrange_le : LinearMap.range ((G - P) * F).mulVecLin ≤ LinearMap.range Beff.mulVecLin)
    (hidx : IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F))
    (hlhp : HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F)) :
    (∀ s ∈ imagAxis,
      (Matrix.fromCols (pencilEval E (J - R) s) (toComplexMatrix Beff)).rank = Fintype.card n) ∧
    (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) Beff)).rank =
      Fintype.card n := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hunit : IsUnit (pencilEval E (J - R + (G - P) * F) s) := by
      rw [← closedLoopJ_sub_closedLoopR]
      exact hlhp.isUnit_pencilEval_of_mem_imagAxis hs
    have hcrange : LinearMap.range (toComplexMatrix ((G - P) * F)).mulVecLin ≤
        LinearMap.range (toComplexMatrix Beff).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hre : ((G - P) * F) *ᵥ (fun i ↦ (x i).re) ∈ LinearMap.range Beff.mulVecLin :=
        hrange_le ⟨fun i ↦ (x i).re, rfl⟩
      have him : ((G - P) * F) *ᵥ (fun i ↦ (x i).im) ∈ LinearMap.range Beff.mulVecLin :=
        hrange_le ⟨fun i ↦ (x i).im, rfl⟩
      obtain ⟨c₁, hc₁⟩ := hre
      obtain ⟨c₂, hc₂⟩ := him
      rw [Matrix.mulVecLin_apply] at hc₁ hc₂
      refine ⟨fun j ↦ (c₁ j : ℂ) + Complex.I * (c₂ j : ℂ), ?_⟩
      ext i
      have h1 := congrFun hc₁ i
      have h2 := congrFun hc₂ i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        toComplexMatrix_apply] at h1 h2 ⊢
      apply Complex.ext
      · simp [Complex.add_re, Complex.mul_re, ← h1]
      · simp [Complex.add_im, Complex.mul_im, ← h2]
    have hrank_eq : (Matrix.fromCols (pencilEval E (J - R) s) (toComplexMatrix Beff)).rank =
        (Matrix.fromCols (pencilEval E (J - R + (G - P) * F) s) (toComplexMatrix Beff)).rank := by
      apply rank_eq_of_range_eq
      rw [range_mulVecLin_fromCols, range_mulVecLin_fromCols]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rintro _ ⟨x, rfl⟩
        have heq : pencilEval E (J - R) s *ᵥ x =
            pencilEval E (J - R + (G - P) * F) s *ᵥ x + toComplexMatrix ((G - P) * F) *ᵥ x := by
          simp only [pencilEval_def, toComplexMatrix_add, toComplexMatrix_sub,
            Matrix.add_mulVec, Matrix.sub_mulVec]
          abel
        rw [Matrix.mulVecLin_apply, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
          (Submodule.mem_sup_right (hcrange ⟨x, rfl⟩))
      · rintro _ ⟨x, rfl⟩
        have heq : pencilEval E (J - R + (G - P) * F) s *ᵥ x =
            pencilEval E (J - R) s *ᵥ x + toComplexMatrix ((G - P) * F) *ᵥ (-x) := by
          simp only [pencilEval_def, toComplexMatrix_add, toComplexMatrix_sub,
            Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_neg]
          abel
        rw [Matrix.mulVecLin_apply, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
          (Submodule.mem_sup_right (hcrange ⟨-x, rfl⟩))
    rw [hrank_eq]
    exact rank_fromCols_eq_card_rows_of_left_isUnit hunit _
  · have hidx_rank :
        (Matrix.fromCols E ((J - R + (G - P) * F) * rightNullBasis E)).rank = Fintype.card n := by
      rw [← closedLoopJ_sub_closedLoopR]
      exact isIndexAtMostOne_iff_rank_fromCols_rightNullBasis.mp hidx
    have hrange_eq :
        LinearMap.range
            (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) Beff)).mulVecLin =
          LinearMap.range
            (Matrix.fromCols E
              (Matrix.fromCols ((J - R + (G - P) * F) * rightNullBasis E) Beff)).mulVecLin := by
      rw [range_mulVecLin_fromCols, range_mulVecLin_fromCols,
        range_mulVecLin_fromCols, range_mulVecLin_fromCols]
      refine le_antisymm (sup_le le_sup_left (sup_le ?_ (le_sup_right.trans le_sup_right)))
        (sup_le le_sup_left (sup_le ?_ (le_sup_right.trans le_sup_right)))
      · rintro _ ⟨y, rfl⟩
        have heq : ((J - R) * rightNullBasis E) *ᵥ y =
            ((J - R + (G - P) * F) * rightNullBasis E) *ᵥ y +
              ((G - P) * F) *ᵥ (-(rightNullBasis E *ᵥ y)) := by
          calc ((J - R) * rightNullBasis E) *ᵥ y
              = ((J - R) * rightNullBasis E) *ᵥ y +
                  (((G - P) * F) *ᵥ (rightNullBasis E *ᵥ y) +
                    ((G - P) * F) *ᵥ (-(rightNullBasis E *ᵥ y))) := by
                  rw [Matrix.mulVec_neg, add_neg_cancel, add_zero]
            _ = (((J - R) * rightNullBasis E) *ᵥ y +
                  ((G - P) * F * rightNullBasis E) *ᵥ y) +
                  ((G - P) * F) *ᵥ (-(rightNullBasis E *ᵥ y)) := by
                  rw [Matrix.mulVec_mulVec, ← add_assoc]
            _ = ((J - R + (G - P) * F) * rightNullBasis E) *ᵥ y +
                  ((G - P) * F) *ᵥ (-(rightNullBasis E *ᵥ y)) := by
                  rw [Matrix.add_mul, Matrix.add_mulVec]
        rw [Matrix.mulVecLin_apply, heq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨y, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_sup_right
            (hrange_le ⟨-(rightNullBasis E *ᵥ y), rfl⟩)))
      · rintro _ ⟨y, rfl⟩
        have heq : ((J - R + (G - P) * F) * rightNullBasis E) *ᵥ y =
            ((J - R) * rightNullBasis E) *ᵥ y + ((G - P) * F) *ᵥ (rightNullBasis E *ᵥ y) := by
          rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.mulVecLin_apply, heq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨y, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_sup_right
            (hrange_le ⟨rightNullBasis E *ᵥ y, rfl⟩)))
    refine le_antisymm (rank_le_card_rows _) ?_
    calc Fintype.card n
        = (Matrix.fromCols E ((J - R + (G - P) * F) * rightNullBasis E)).rank := hidx_rank.symm
      _ ≤ (Matrix.fromCols (Matrix.fromCols E ((J - R + (G - P) * F) * rightNullBasis E))
            Beff).rank := rank_fromCols_ge_left _ _
      _ = (Matrix.fromCols E
            (Matrix.fromCols ((J - R + (G - P) * F) * rightNullBasis E) Beff)).rank :=
          (rank_fromCols_assoc _ _ _).symm
      _ = (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) Beff)).rank :=
          (rank_eq_of_range_eq hrange_eq).symm

/-- **Theorem 3.1**: for a linear port-Hamiltonian descriptor system
`(E, J, R, G, P, S, N)`, there exists a state feedback matrix `F` such that the closed-loop system
is port-Hamiltonian and the closed-loop pencil $s E - (\tilde{J} - \tilde{R})$ is regular, of
index at most one, and has all its finite eigenvalues in `openLHP` if and only if `\eqref{con1}`
and `\eqref{con1-2}` hold. -/
theorem theorem1_stabilization_iff
    [DecidableEq n]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (∃ F : Matrix m n ℝ,
      IsClosedLoopPH E J R G P S N F ∧
        IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F)) ↔
      (∀ s ∈ imagAxis,
        (Matrix.fromCols (pencilEval E (J - R) s)
          (Matrix.fromCols (toComplexMatrix ((G - P) * (S + N).pinv * rangeBasis S))
            (toComplexMatrix ((G - P) * rightNullBasis (S + N))))).rank = Fintype.card n) ∧
      (Matrix.fromCols E
        (Matrix.fromCols ((J - R) * rightNullBasis E)
          (Matrix.fromCols ((G - P) * (S + N).pinv * rangeBasis S)
            ((G - P) * rightNullBasis (S + N))))).rank = Fintype.card n := by
  refine ⟨?_, fun ⟨hstab, hind⟩ ↦
    ⟨theorem1StabilizingFeedback G P S N, theorem1StabilizingFeedback_spec hsys hstab hind⟩⟩
  rintro ⟨F, hcl, _, hidx, hlhp⟩
  let B₁ := (G - P) * (S + N).pinv * rangeBasis S
  let B₃ := (G - P) * rightNullBasis (S + N)
  let Beff := Matrix.fromCols B₁ B₃
  have hB₁_range : LinearMap.range B₁.mulVecLin =
      (LinearMap.range S.mulVecLin).map ((G - P) * (S + N).pinv).mulVecLin := by
    dsimp only [B₁]
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, range_rangeBasis]
  have hB₃_range : LinearMap.range B₃.mulVecLin =
      (LinearMap.ker (S + N).mulVecLin).map (G - P).mulVecLin := by
    dsimp only [B₃]
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, range_rightNullBasis]
  have hrange_le : LinearMap.range ((G - P) * F).mulVecLin ≤ LinearMap.range Beff.mulVecLin := by
    have hsub := range_sub_mul_feedback_le_of_closedLoopPH hsys hcl
    have hBeff_range : LinearMap.range Beff.mulVecLin =
        (LinearMap.range S.mulVecLin).map ((G - P) * (S + N).pinv).mulVecLin ⊔
          (LinearMap.ker (S + N).mulVecLin).map (G - P).mulVecLin := by
      dsimp only [Beff]
      rw [range_mulVecLin_fromCols, hB₁_range, hB₃_range]
    rwa [hBeff_range]
  obtain ⟨hstab, hind⟩ := theorem1_necessity_ranks Beff hrange_le hidx hlhp
  refine ⟨fun s hs ↦ ?_, hind⟩
  simpa only [Beff, toComplexMatrix_fromCols] using hstab s hs

end Theorem1RankAndSpec

end Papers.arxiv_2406_08994
