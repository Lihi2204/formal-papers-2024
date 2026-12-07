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

public import Papers.arxiv_2406_08994.Preliminaries

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dissipative Hamiltonian Preliminary Lemmas

This module formalizes Section 2 (Lemmas 2.1, 2.2, and 2.3) under standard Lean axioms for
Delin Chu and Volker Mehrmann, *Asymptotic Stability and Strict Passivity of Port-Hamiltonian
Descriptor Systems via State Feedback* (`arXiv:2406.08994v3`):

* Block imaginary-axis rank criterion for open-left-half-plane stability and nonsingularity under
  partial positive-definite dissipation (`lemma1_finiteEigenvalues_in_openLHP_iff`,
  `lemma1_isUnit_sub_iff`, `lemma1_char`).
* Asymptotic stabilization via dissipative state feedback
  (`lemma2_finiteEigenvalues_in_openLHP`).
* Regularity and index at most one via dissipative state feedback
  (`lemma3_regular_and_indexAtMostOne`).

## Main declarations

* `Papers.arxiv_2406_08994.lemma1_finiteEigenvalues_in_openLHP_iff`
* `Papers.arxiv_2406_08994.lemma1_isUnit_sub_iff`
* `Papers.arxiv_2406_08994.lemma1_char`
* `Papers.arxiv_2406_08994.lemma2_finiteEigenvalues_in_openLHP`
* `Papers.arxiv_2406_08994.lemma3_regular_and_indexAtMostOne`

## Source correspondence

* Section 2 (, lines 354–380 of `main.tex`):
  `lemma1_finiteEigenvalues_in_openLHP_iff`, `lemma1_isUnit_sub_iff`, and `lemma1_char`.
* Section 2 (, lines 384–397 of `main.tex`):
  `lemma2_finiteEigenvalues_in_openLHP`.
* Section 2 (, lines 486–498 of `main.tex`):
  `lemma3_regular_and_indexAtMostOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_08994

open Matrix
open scoped ComplexOrder

private lemma re_dotProduct_toComplexMatrix_eq_re_add_im {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ (toComplexMatrix M *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, toComplexMatrix_apply, Complex.re_sum,
    Finset.mul_sum, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_toComplexMatrix {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (toComplexMatrix M).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, toComplexMatrix_conjTranspose, show Mᵀ = M from hM.isHermitian]
  · rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, re_dotProduct_toComplexMatrix_eq_re_add_im]
      have h1 := hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).re)
      have h2 := hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
      simp only [star_trivial] at h1 h2
      linarith
    · have him : (star z ⬝ᵥ (toComplexMatrix M *ᵥ z)).im = 0 := by
        have hconj : star (star z ⬝ᵥ (toComplexMatrix M *ᵥ z)) =
            star z ⬝ᵥ (toComplexMatrix M *ᵥ z) := by
          calc star (star z ⬝ᵥ (toComplexMatrix M *ᵥ z))
              = star (toComplexMatrix M *ᵥ z) ⬝ᵥ z := by rw [Matrix.star_dotProduct, star_star]
            _ = (star z ᵥ* (toComplexMatrix M)ᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec]
            _ = star z ⬝ᵥ ((toComplexMatrix M)ᴴ *ᵥ z) :=
                (Matrix.dotProduct_mulVec (star z) (toComplexMatrix M)ᴴ z).symm
            _ = star z ⬝ᵥ (toComplexMatrix M *ᵥ z) := by
                rw [toComplexMatrix_conjTranspose, show Mᵀ = M from hM.isHermitian]
        have him0 := congrArg Complex.im hconj
        simp only [RCLike.star_def, Complex.conj_im] at him0
        linarith
      simp [him]

private lemma posDef_toComplexMatrix {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : (toComplexMatrix M).PosDef := by
  have := Fintype.ofFinite n
  have hpsd : (toComplexMatrix M).PosSemidef := posSemidef_toComplexMatrix hM.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun z hz ↦ ?_
  rw [Complex.lt_def]
  refine ⟨?_, (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg z)).2⟩
  rw [Complex.zero_re, re_dotProduct_toComplexMatrix_eq_re_add_im]
  by_cases hre_z : (fun i ↦ (z i).re) = 0
  · have him_z : (fun i ↦ (z i).im) ≠ 0 := fun him0 ↦
      hz (funext fun i ↦ Complex.ext (congrFun hre_z i) (congrFun him0 i))
    have hpos := hM.dotProduct_mulVec_pos him_z
    simp only [star_trivial] at hpos
    rw [hre_z]; simpa using hpos
  · have hpos := hM.dotProduct_mulVec_pos hre_z
    have hnonneg := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
    simp only [star_trivial] at hpos hnonneg
    linarith

private lemma re_dotProduct_toComplexMatrix_of_skew {n : Type*} [Fintype n]
    {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (z : n → ℂ) :
    (star z ⬝ᵥ (toComplexMatrix J *ᵥ z)).re = 0 := by
  have hconj : star (star z ⬝ᵥ (toComplexMatrix J *ᵥ z)) =
      -(star z ⬝ᵥ (toComplexMatrix J *ᵥ z)) := by
    calc star (star z ⬝ᵥ (toComplexMatrix J *ᵥ z))
        = star (toComplexMatrix J *ᵥ z) ⬝ᵥ z := by rw [Matrix.star_dotProduct, star_star]
      _ = (star z ᵥ* (toComplexMatrix J)ᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec]
      _ = star z ⬝ᵥ ((toComplexMatrix J)ᴴ *ᵥ z) :=
          (Matrix.dotProduct_mulVec (star z) (toComplexMatrix J)ᴴ z).symm
      _ = -(star z ⬝ᵥ (toComplexMatrix J *ᵥ z)) := by
          rw [toComplexMatrix_conjTranspose, hJ, toComplexMatrix_neg, Matrix.neg_mulVec,
            dotProduct_neg]
  have hre := congrArg Complex.re hconj
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma toComplexMatrix_mulVec_eq_zero_of_re_dotProduct_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {z : n → ℂ}
    (hz : (star z ⬝ᵥ (toComplexMatrix M *ᵥ z)).re = 0) :
    toComplexMatrix M *ᵥ z = 0 := by
  have hpsd := posSemidef_toComplexMatrix hM
  have h0 : star z ⬝ᵥ (toComplexMatrix M *ᵥ z) = 0 :=
    Complex.ext (by simpa using hz) (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg z)).2.symm
  exact hpsd.dotProduct_mulVec_zero_iff.mp h0

private lemma skew_dotProduct_self_eq_zero {n : Type*} [Fintype n]
    {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (x : n → ℝ) :
    x ⬝ᵥ (J *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (J *ᵥ x) = -(x ⬝ᵥ (J *ᵥ x)) := by
    calc x ⬝ᵥ (J *ᵥ x) = (J *ᵥ x) ⬝ᵥ x := dotProduct_comm _ _
      _ = (x ᵥ* Jᵀ) ⬝ᵥ x := by rw [← Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Jᵀ *ᵥ x) := (Matrix.dotProduct_mulVec x Jᵀ x).symm
      _ = -(x ⬝ᵥ (J *ᵥ x)) := by rw [hJ, Matrix.neg_mulVec, dotProduct_neg]
  linarith

private lemma rank_eq_card_height_iff_ker_conjTranspose_eq_bot
    {K p q : Type*} [RCLike K] [Fintype p] [Fintype q] (M : Matrix p q K) :
    M.rank = Fintype.card p ↔ LinearMap.ker Mᴴ.mulVecLin = ⊥ := by
  have hker := LinearMap.finrank_range_add_finrank_ker Mᴴ.mulVecLin
  change Mᴴ.rank + Module.finrank K (LinearMap.ker Mᴴ.mulVecLin) =
    Module.finrank K (p → K) at hker
  rw [Matrix.rank_conjTranspose, Module.finrank_fintype_fun_eq_card] at hker
  rw [← Submodule.finrank_eq_zero]
  omega

/-- Block rank criterion on the imaginary axis for all finite eigenvalues of a dissipative
Hamiltonian pencil with partial positive-definite dissipation $R_{11} > 0$ to lie in `openLHP`. -/
theorem lemma1_finiteEigenvalues_in_openLHP_iff
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {E₁₁ : Matrix n₁ n₁ ℝ} {E₁₂ : Matrix n₁ n₂ ℝ} {E₂₂ : Matrix n₂ n₂ ℝ}
    {R₁₁ : Matrix n₁ n₁ ℝ}
    {J₁₁ : Matrix n₁ n₁ ℝ} {J₁₂ : Matrix n₁ n₂ ℝ} {J₂₂ : Matrix n₂ n₂ ℝ}
    (hE : (Matrix.fromBlocks E₁₁ E₁₂ E₁₂ᵀ E₂₂).PosSemidef)
    (hJ : (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)ᵀ =
      -Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)
    (hR₁₁ : R₁₁.PosDef) :
    HasFiniteEigenvaluesInOpenLHP
      (Matrix.fromBlocks E₁₁ E₁₂ E₁₂ᵀ E₂₂)
      (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂ - Matrix.fromBlocks R₁₁ 0 0 0) ↔
      ∀ s ∈ imagAxis,
        (Matrix.fromCols (s • toComplexMatrix E₁₂ᵀ + toComplexMatrix J₁₂ᵀ)
          (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂)).rank = Fintype.card n₂ := by
  set E := Matrix.fromBlocks E₁₁ E₁₂ E₁₂ᵀ E₂₂
  set J := Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂
  set R := Matrix.fromBlocks R₁₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) (0 : Matrix n₂ n₂ ℝ)
  have hJ₂₂ : J₂₂ᵀ = -J₂₂ := by
    have h22 := congrArg Matrix.toBlocks₂₂ hJ
    simpa [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg] using h22
  have himag_iff (s : ℂ) (hs : s ∈ imagAxis) :
      (Matrix.fromCols (s • toComplexMatrix E₁₂ᵀ + toComplexMatrix J₁₂ᵀ)
        (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂)).rank = Fintype.card n₂ ↔
      IsUnit (pencilEval E (J - R) s) := by
    have hstar : star s = -s := star_eq_neg_of_mem_imagAxis hs
    set M_s := Matrix.fromCols (s • toComplexMatrix E₁₂ᵀ + toComplexMatrix J₁₂ᵀ)
      (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂)
    rw [rank_eq_card_height_iff_ker_conjTranspose_eq_bot,
      isUnit_iff_mulVec_injective_field, ← Matrix.coe_mulVecLin,
      injective_iff_map_eq_zero, Submodule.eq_bot_iff]
    have hMs_adj (z₂ : n₂ → ℂ) :
        M_sᴴ *ᵥ z₂ = 0 ↔
          (s • toComplexMatrix E₁₂ - toComplexMatrix J₁₂) *ᵥ z₂ = 0 ∧
          (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂) *ᵥ z₂ = 0 := by
      have hMH : M_sᴴ = Matrix.fromRows
          (-(s • toComplexMatrix E₁₂ - toComplexMatrix J₁₂))
          (-(s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂)) := by
        have hE₂₂_symm : E₂₂ᵀ = E₂₂ := by
          have h22 := congrArg Matrix.toBlocks₂₂ hE.isHermitian
          simpa [E, Matrix.fromBlocks_transpose] using h22
        dsimp only [M_s]
        rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
        congr 1
        · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstar,
            toComplexMatrix_conjTranspose, toComplexMatrix_conjTranspose, transpose_transpose,
            transpose_transpose, neg_smul]
          abel
        · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hstar,
            toComplexMatrix_conjTranspose, toComplexMatrix_conjTranspose, hE₂₂_symm, hJ₂₂,
            toComplexMatrix_neg, neg_smul]
          abel
      rw [hMH, Matrix.fromRows_mulVec]
      refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have h1' : -(s • toComplexMatrix E₁₂ - toComplexMatrix J₁₂) *ᵥ z₂ = 0 :=
          congrArg (· ∘ Sum.inl) h0
        have h2' : -(s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂) *ᵥ z₂ = 0 :=
          congrArg (· ∘ Sum.inr) h0
        rw [Matrix.neg_mulVec, neg_eq_zero] at h1' h2'
        exact ⟨h1', h2'⟩
      · rw [Matrix.neg_mulVec, Matrix.neg_mulVec, h1, h2, neg_zero, neg_zero]
        ext (_ | _) <;> rfl
    have hblk : pencilEval E (J - R) s =
        Matrix.fromBlocks
          (s • toComplexMatrix E₁₁ - (toComplexMatrix J₁₁ - toComplexMatrix R₁₁))
          (s • toComplexMatrix E₁₂ - toComplexMatrix J₁₂)
          (s • toComplexMatrix E₁₂ᵀ + toComplexMatrix J₁₂ᵀ)
          (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂) := by
      ext (_ | _) (_ | _) <;> simp [E, J, R]
    refine ⟨fun hker z hz ↦ ?_, fun hinj z₂ hz₂ ↦ ?_⟩
    · rw [Matrix.mulVecLin_apply] at hz
      have hquad : (star z ⬝ᵥ (pencilEval E (J - R) s *ᵥ z)).re = 0 := by
        rw [hz, dotProduct_zero, Complex.zero_re]
      have hexp : pencilEval E (J - R) s *ᵥ z =
          s • (toComplexMatrix E *ᵥ z) - toComplexMatrix J *ᵥ z + toComplexMatrix R *ᵥ z := by
        simp only [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
        abel
      rw [hexp, dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
        re_dotProduct_toComplexMatrix_of_skew hJ, sub_zero] at hquad
      have hsre : s.re = 0 := mem_imagAxis_iff.mp hs
      have hEs : (s * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z))).re = 0 := by
        have hEim : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).im = 0 :=
          (Complex.le_def.mp ((posSemidef_toComplexMatrix hE).dotProduct_mulVec_nonneg z)).2.symm
        simp [Complex.mul_re, hsre, hEim]
      rw [smul_eq_mul, hEs, zero_add] at hquad
      let z₁ : n₁ → ℂ := z ∘ Sum.inl
      let z₂ : n₂ → ℂ := z ∘ Sum.inr
      have hz_sum : z = Sum.elim z₁ z₂ := by ext (_ | _) <;> rfl
      have hRz : (star z ⬝ᵥ (toComplexMatrix R *ᵥ z)).re =
          (star z₁ ⬝ᵥ (toComplexMatrix R₁₁ *ᵥ z₁)).re := by
        rw [hz_sum]
        simp [R, toComplexMatrix_fromBlocks, Matrix.fromBlocks_mulVec,
          Matrix.dotProduct_block, Function.star_sumElim]
      rw [hRz] at hquad
      have hz₁ : z₁ = 0 := by
        by_contra hz₁_ne
        have hpos := (posDef_toComplexMatrix hR₁₁).dotProduct_mulVec_pos hz₁_ne
        have hgt : 0 < (star z₁ ⬝ᵥ (toComplexMatrix R₁₁ *ᵥ z₁)).re := (Complex.lt_def.mp hpos).1
        linarith
      have hz₂_blk : M_sᴴ *ᵥ z₂ = 0 := by
        rw [hMs_adj]
        rw [hz_sum, hz₁, hblk, Matrix.fromBlocks_mulVec] at hz
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add] at hz
        exact ⟨by simpa using congrArg (· ∘ Sum.inl) hz,
          by simpa using congrArg (· ∘ Sum.inr) hz⟩
      have hz₂ : z₂ = 0 := hker z₂ (LinearMap.mem_ker.mpr hz₂_blk)
      rw [hz_sum, hz₁, hz₂]; ext (_ | _) <;> rfl
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMs_adj] at hz₂
      have hz0 : (pencilEval E (J - R) s).mulVecLin (Sum.elim 0 z₂) = 0 := by
        rw [Matrix.mulVecLin_apply, hblk, Matrix.fromBlocks_mulVec]; simp [hz₂.1, hz₂.2]
      simpa using congrArg (· ∘ Sum.inr) (hinj (Sum.elim 0 z₂) hz0)
  refine ⟨fun hLHP s hs ↦ (himag_iff s hs).mpr (hLHP.isUnit_pencilEval_of_mem_imagAxis hs),
    fun hrk s hs_eig ↦ ?_⟩
  rw [mem_openLHP_iff]
  by_contra hs_ge
  push Not at hs_ge
  rcases eq_or_lt_of_le hs_ge with hs_eq | hs_pos
  · exact hs_eig ((himag_iff s (mem_imagAxis_iff.mpr hs_eq.symm)).mp
      (hrk s (mem_imagAxis_iff.mpr hs_eq.symm)))
  · obtain ⟨z, hz_ne, hz⟩ := isFiniteEigenvalue_iff_exists_mulVec_eq_zero.mp hs_eig
    have hquad : (star z ⬝ᵥ (pencilEval E (J - R) s *ᵥ z)).re = 0 := by
      rw [hz, dotProduct_zero, Complex.zero_re]
    have hexp : pencilEval E (J - R) s *ᵥ z =
        s • (toComplexMatrix E *ᵥ z) - toComplexMatrix J *ᵥ z + toComplexMatrix R *ᵥ z := by
      simp only [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
      abel
    rw [hexp, dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
      re_dotProduct_toComplexMatrix_of_skew hJ, sub_zero, smul_eq_mul] at hquad
    have hE_psd := posSemidef_toComplexMatrix hE
    have hE_im : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).im = 0 :=
      (Complex.le_def.mp (hE_psd.dotProduct_mulVec_nonneg z)).2.symm
    have hEs : (s * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z))).re =
        s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re := by simp [Complex.mul_re, hE_im]
    let z₁ : n₁ → ℂ := z ∘ Sum.inl
    let z₂ : n₂ → ℂ := z ∘ Sum.inr
    have hz_sum : z = Sum.elim z₁ z₂ := by ext (_ | _) <;> rfl
    have hRz : (star z ⬝ᵥ (toComplexMatrix R *ᵥ z)).re =
        (star z₁ ⬝ᵥ (toComplexMatrix R₁₁ *ᵥ z₁)).re := by
      rw [hz_sum]
      simp [R, toComplexMatrix_fromBlocks, Matrix.fromBlocks_mulVec,
        Matrix.dotProduct_block, Function.star_sumElim]
    have hR₁₁_nonneg : 0 ≤ (star z₁ ⬝ᵥ (toComplexMatrix R₁₁ *ᵥ z₁)).re :=
      (Complex.le_def.mp
        ((posSemidef_toComplexMatrix hR₁₁.posSemidef).dotProduct_mulVec_nonneg z₁)).1
    have hprod_nonneg : 0 ≤ s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re :=
      mul_nonneg hs_pos.le (Complex.le_def.mp (hE_psd.dotProduct_mulVec_nonneg z)).1
    rw [hEs, hRz] at hquad
    have hE_re_zero : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re = 0 :=
      (mul_eq_zero.mp (by linarith : s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re = 0)
        |>.resolve_left hs_pos.ne')
    have hEz_zero : toComplexMatrix E *ᵥ z = 0 :=
      toComplexMatrix_mulVec_eq_zero_of_re_dotProduct_eq_zero hE hE_re_zero
    have hz_sub : toComplexMatrix (J - R) *ᵥ z = 0 := by
      rw [pencilEval_def, Matrix.sub_mulVec, Matrix.smul_mulVec, hEz_zero, smul_zero, zero_sub,
        neg_eq_zero] at hz
      exact hz
    have hz0 : pencilEval E (J - R) 0 *ᵥ z = 0 := by
      rw [pencilEval_zero, Matrix.neg_mulVec, hz_sub, neg_zero]
    have hu0 : IsUnit (pencilEval E (J - R) 0) :=
      (himag_iff 0 zero_mem_imagAxis).mp (hrk 0 zero_mem_imagAxis)
    exact hz_ne (Matrix.mulVec_injective_of_isUnit hu0 (by rw [hz0, Matrix.mulVec_zero]))

/-- Block rank criterion for nonsingularity of $J - R$ under partial positive-definite dissipation
$R_{11} > 0$. -/
theorem lemma1_isUnit_sub_iff
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {R₁₁ : Matrix n₁ n₁ ℝ}
    {J₁₁ : Matrix n₁ n₁ ℝ} {J₁₂ : Matrix n₁ n₂ ℝ} {J₂₂ : Matrix n₂ n₂ ℝ}
    (hJ : (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)ᵀ =
      -Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)
    (hR₁₁ : R₁₁.PosDef) :
    IsUnit (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂ - Matrix.fromBlocks R₁₁ 0 0 0) ↔
      (Matrix.fromCols (-J₁₂ᵀ) J₂₂).rank = Fintype.card n₂ := by
  set J := Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂
  set R := Matrix.fromBlocks R₁₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) (0 : Matrix n₂ n₂ ℝ)
  have hJ₂₂ : J₂₂ᵀ = -J₂₂ := by
    have h22 := congrArg Matrix.toBlocks₂₂ hJ
    simpa [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg] using h22
  rw [rank_eq_card_height_iff_ker_conjTranspose_eq_bot,
    isUnit_iff_mulVec_injective_field, ← Matrix.coe_mulVecLin,
    injective_iff_map_eq_zero, Submodule.eq_bot_iff]
  have hMH : (Matrix.fromCols (-J₁₂ᵀ) J₂₂)ᴴ = Matrix.fromRows (-J₁₂) (-J₂₂) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      transpose_neg, transpose_transpose, hJ₂₂]
  have hblk : J - R = Matrix.fromBlocks (J₁₁ - R₁₁) J₁₂ (-J₁₂ᵀ) J₂₂ := by
    ext (_ | _) (_ | _) <;> simp [J, R]
  refine ⟨fun hinj x₂ hx₂ ↦ ?_, fun hker x hx ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMH, Matrix.fromRows_mulVec] at hx₂
    have hx₂1 : J₁₂ *ᵥ x₂ = 0 := by simpa [Matrix.neg_mulVec] using congrArg (· ∘ Sum.inl) hx₂
    have hx₂2 : J₂₂ *ᵥ x₂ = 0 := by simpa [Matrix.neg_mulVec] using congrArg (· ∘ Sum.inr) hx₂
    have h0 : (J - R).mulVecLin (Sum.elim 0 x₂) = 0 := by
      rw [Matrix.mulVecLin_apply, hblk, Matrix.fromBlocks_mulVec]; simp [hx₂1, hx₂2]
    simpa using congrArg (· ∘ Sum.inr) (hinj (Sum.elim 0 x₂) h0)
  · rw [Matrix.mulVecLin_apply] at hx
    have hquad : x ⬝ᵥ ((J - R) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [Matrix.sub_mulVec, dotProduct_sub, skew_dotProduct_self_eq_zero hJ, zero_sub,
      neg_eq_zero] at hquad
    let x₁ : n₁ → ℝ := x ∘ Sum.inl
    let x₂ : n₂ → ℝ := x ∘ Sum.inr
    have hx_sum : x = Sum.elim x₁ x₂ := by ext (_ | _) <;> rfl
    have hRx : x ⬝ᵥ (R *ᵥ x) = x₁ ⬝ᵥ (R₁₁ *ᵥ x₁) := by
      rw [hx_sum]; simp [R, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    rw [hRx] at hquad
    have hx₁ : x₁ = 0 := by
      by_contra hx₁_ne
      have hpos := hR₁₁.dotProduct_mulVec_pos hx₁_ne
      simp only [star_trivial] at hpos
      linarith
    have hx₂_ker : x₂ ∈ LinearMap.ker (Matrix.fromCols (-J₁₂ᵀ) J₂₂)ᴴ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMH, Matrix.fromRows_mulVec]
      rw [hx_sum, hx₁, hblk, Matrix.fromBlocks_mulVec] at hx
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add] at hx
      have h1 : J₁₂ *ᵥ x₂ = 0 := by simpa using congrArg (· ∘ Sum.inl) hx
      have h2 : J₂₂ *ᵥ x₂ = 0 := by simpa using congrArg (· ∘ Sum.inr) hx
      rw [Matrix.neg_mulVec, Matrix.neg_mulVec, h1, h2, neg_zero, neg_zero]
      ext (_ | _) <;> rfl
    have hx₂ : x₂ = 0 := hker x₂ hx₂_ker
    rw [hx_sum, hx₁, hx₂]; ext (_ | _) <;> rfl

/-- Combined characterization of open-left-half-plane stability and nonsingularity under partial
positive-definite dissipation $R_{11} > 0$. -/
theorem lemma1_char
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {E₁₁ : Matrix n₁ n₁ ℝ} {E₁₂ : Matrix n₁ n₂ ℝ} {E₂₂ : Matrix n₂ n₂ ℝ}
    {R₁₁ : Matrix n₁ n₁ ℝ}
    {J₁₁ : Matrix n₁ n₁ ℝ} {J₁₂ : Matrix n₁ n₂ ℝ} {J₂₂ : Matrix n₂ n₂ ℝ}
    (hE : (Matrix.fromBlocks E₁₁ E₁₂ E₁₂ᵀ E₂₂).PosSemidef)
    (hJ : (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)ᵀ =
      -Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂)
    (hR₁₁ : R₁₁.PosDef) :
    (HasFiniteEigenvaluesInOpenLHP
      (Matrix.fromBlocks E₁₁ E₁₂ E₁₂ᵀ E₂₂)
      (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂ - Matrix.fromBlocks R₁₁ 0 0 0) ↔
      ∀ s ∈ imagAxis,
        (Matrix.fromCols (s • toComplexMatrix E₁₂ᵀ + toComplexMatrix J₁₂ᵀ)
          (s • toComplexMatrix E₂₂ - toComplexMatrix J₂₂)).rank = Fintype.card n₂) ∧
    (IsUnit (Matrix.fromBlocks J₁₁ J₁₂ (-J₁₂ᵀ) J₂₂ - Matrix.fromBlocks R₁₁ 0 0 0) ↔
      (Matrix.fromCols (-J₁₂ᵀ) J₂₂).rank = Fintype.card n₂) :=
  ⟨lemma1_finiteEigenvalues_in_openLHP_iff hE hJ hR₁₁, lemma1_isUnit_sub_iff hJ hR₁₁⟩

private lemma ker_tildeR_eq_ker_inf_ker
    {n m : Type*} [Fintype n] [Fintype m]
    {R : Matrix n n ℝ} {B : Matrix n m ℝ} {F : Matrix m n ℝ}
    (hR : R.PosSemidef)
    (hRtilde : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).PosSemidef)
    (hrank : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).rank = (Matrix.fromCols R B).rank) :
    LinearMap.ker (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).mulVecLin =
      LinearMap.ker R.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin := by
  set tildeR := R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)
  have hle : LinearMap.ker R.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin ≤
      LinearMap.ker tildeR.mulVecLin := by
    intro w hw
    obtain ⟨hwR, hwB⟩ := Submodule.mem_inf.mp hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwR hwB ⊢
    have hBFw : w ⬝ᵥ ((B * F) *ᵥ w) = 0 := by
      calc w ⬝ᵥ ((B * F) *ᵥ w)
          = w ⬝ᵥ (B *ᵥ (F *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
        _ = (w ᵥ* B) ⬝ᵥ (F *ᵥ w) := Matrix.dotProduct_mulVec w B (F *ᵥ w)
        _ = (Bᵀ *ᵥ w) ⬝ᵥ (F *ᵥ w) := by rw [← Matrix.mulVec_transpose]
        _ = 0 := by rw [hwB, zero_dotProduct]
    have hFBw : w ⬝ᵥ ((Fᵀ * Bᵀ) *ᵥ w) = 0 := by
      rw [← Matrix.mulVec_mulVec, hwB, Matrix.mulVec_zero, dotProduct_zero]
    have hquad : star w ⬝ᵥ (tildeR *ᵥ w) = 0 := by
      simp only [tildeR, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, hwR, hBFw, hFBw, dotProduct_zero,
        add_zero, smul_zero, sub_self]
    exact hRtilde.dotProduct_mulVec_zero_iff.mp hquad
  have hker_RB : LinearMap.ker (Matrix.fromCols R B)ᵀ.mulVecLin =
      LinearMap.ker R.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin := by
    have hRsymm : Rᵀ = R := hR.isHermitian
    ext w
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.transpose_fromCols, hRsymm, Matrix.fromRows_mulVec]
    refine ⟨fun hw ↦ ?_, fun ⟨hw1, hw2⟩ ↦ by simp [hw1, hw2]⟩
    exact ⟨by simpa using congrArg (· ∘ Sum.inl) hw,
      by simpa using congrArg (· ∘ Sum.inr) hw⟩
  have hfin_eq :
      Module.finrank ℝ ↥(LinearMap.ker R.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin) =
        Module.finrank ℝ ↥(LinearMap.ker tildeR.mulVecLin) := by
    rw [← hker_RB]
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.fromCols R B)ᵀ.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker tildeR.mulVecLin
    change (Matrix.fromCols R B)ᵀ.rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.fromCols R B)ᵀ.mulVecLin) =
      Module.finrank ℝ (n → ℝ) at h1
    change tildeR.rank + Module.finrank ℝ (LinearMap.ker tildeR.mulVecLin) =
      Module.finrank ℝ (n → ℝ) at h2
    rw [Matrix.rank_transpose] at h1
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm

private lemma mul_feedback_mulVec_eq_zero_of_tildeR_mulVec_eq_zero
    {n m : Type*} [Fintype n] [Fintype m]
    {R : Matrix n n ℝ} {B : Matrix n m ℝ} {F : Matrix m n ℝ}
    (hR : R.PosSemidef)
    (hRtilde : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).PosSemidef)
    (hrank : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).rank = (Matrix.fromCols R B).rank)
    {w : n → ℝ} (hw : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)) *ᵥ w = 0) :
    R *ᵥ w = 0 ∧ Bᵀ *ᵥ w = 0 ∧ (B * F) *ᵥ w = 0 := by
  have hmem : w ∈ LinearMap.ker R.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin := by
    rw [← ker_tildeR_eq_ker_inf_ker hR hRtilde hrank]
    exact LinearMap.mem_ker.mpr hw
  obtain ⟨hwR, hwB⟩ := Submodule.mem_inf.mp hmem
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwR hwB
  refine ⟨hwR, hwB, ?_⟩
  have hFBw : (Fᵀ * Bᵀ) *ᵥ w = 0 := by rw [← Matrix.mulVec_mulVec, hwB, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, hwR, hFBw, add_zero, zero_sub,
    neg_eq_zero, smul_eq_zero] at hw
  exact hw.resolve_left (by norm_num)

/-- **Asymptotic stabilization via dissipative state feedback**: if $[s E - (J - R), B]$ has full
row rank on `imagAxis` and $\tilde R = R - \frac{1}{2}(B F + F^\top B^\top) \ge 0$ satisfies
$\mathrm{rank}(\tilde R) = \mathrm{rank}[R, B]$, then all finite eigenvalues of
$s E - (J - R + B F)$ lie in `openLHP`. -/
theorem lemma2_finiteEigenvalues_in_openLHP
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E J R : Matrix n n ℝ} {B : Matrix n m ℝ} {F : Matrix m n ℝ}
    (hE : E.PosSemidef) (hR : R.PosSemidef) (hJ : Jᵀ = -J)
    (hstab : ∀ s ∈ imagAxis,
      (Matrix.fromCols (pencilEval E (J - R) s) (toComplexMatrix B)).rank = Fintype.card n)
    (hRtilde : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).PosSemidef)
    (hrank : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).rank = (Matrix.fromCols R B).rank) :
    HasFiniteEigenvaluesInOpenLHP E (J - R + B * F) := by
  set tildeR := R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)
  set tildeJ := J + (1 / 2 : ℝ) • (B * F - Fᵀ * Bᵀ)
  have htildeJ_skew : tildeJᵀ = -tildeJ := by
    simp only [tildeJ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_mul, transpose_transpose, hJ]
    ext; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hsplit : J - R + B * F = tildeJ - tildeR := by
    ext; simp only [tildeJ, tildeR, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  intro s hs_eig
  rw [mem_openLHP_iff]
  by_contra hs_ge
  push Not at hs_ge
  obtain ⟨z, hz_ne, hz⟩ := isFiniteEigenvalue_iff_exists_mulVec_eq_zero.mp hs_eig
  have hquad : (star z ⬝ᵥ (pencilEval E (J - R + B * F) s *ᵥ z)).re = 0 := by
    rw [hz, dotProduct_zero, Complex.zero_re]
  have hexp : pencilEval E (J - R + B * F) s *ᵥ z =
      s • (toComplexMatrix E *ᵥ z) - toComplexMatrix tildeJ *ᵥ z +
        toComplexMatrix tildeR *ᵥ z := by
    rw [hsplit]
    simp only [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
    abel
  rw [hexp, dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
    re_dotProduct_toComplexMatrix_of_skew htildeJ_skew, sub_zero, smul_eq_mul] at hquad
  have hE_psd := posSemidef_toComplexMatrix hE
  have hE_im : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).im = 0 :=
    (Complex.le_def.mp (hE_psd.dotProduct_mulVec_nonneg z)).2.symm
  have hEs : (s * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z))).re =
      s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re := by simp [Complex.mul_re, hE_im]
  have hR_psd := posSemidef_toComplexMatrix hRtilde
  have hR_re_nonneg : 0 ≤ (star z ⬝ᵥ (toComplexMatrix tildeR *ᵥ z)).re :=
    (Complex.le_def.mp (hR_psd.dotProduct_mulVec_nonneg z)).1
  have hprod_nonneg : 0 ≤ s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re :=
    mul_nonneg hs_ge (Complex.le_def.mp (hE_psd.dotProduct_mulVec_nonneg z)).1
  rw [hEs] at hquad
  have htildeRz_zero : toComplexMatrix tildeR *ᵥ z = 0 :=
    toComplexMatrix_mulVec_eq_zero_of_re_dotProduct_eq_zero hRtilde (by linarith)
  let z_re : n → ℝ := fun i ↦ (z i).re
  let z_im : n → ℝ := fun i ↦ (z i).im
  have hre_tR : tildeR *ᵥ z_re = 0 := funext fun i ↦ by
    simpa [z_re, Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun htildeRz_zero i)
  have him_tR : tildeR *ᵥ z_im = 0 := funext fun i ↦ by
    simpa [z_im, Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun htildeRz_zero i)
  obtain ⟨hR_re, hB_re, hBF_re⟩ :=
    mul_feedback_mulVec_eq_zero_of_tildeR_mulVec_eq_zero hR hRtilde hrank hre_tR
  obtain ⟨hR_im, hB_im, hBF_im⟩ :=
    mul_feedback_mulVec_eq_zero_of_tildeR_mulVec_eq_zero hR hRtilde hrank him_tR
  have hRz : toComplexMatrix R *ᵥ z = 0 := funext fun i ↦ Complex.ext
    (by simpa [z_re, Matrix.mulVec, dotProduct, Complex.re_sum] using congrFun hR_re i)
    (by simpa [z_im, Matrix.mulVec, dotProduct, Complex.im_sum] using congrFun hR_im i)
  have hBTz : (toComplexMatrix B)ᴴ *ᵥ z = 0 := by
    rw [toComplexMatrix_conjTranspose]
    exact funext fun j ↦ Complex.ext
      (by simpa [z_re, Matrix.mulVec, dotProduct, Complex.re_sum] using congrFun hB_re j)
      (by simpa [z_im, Matrix.mulVec, dotProduct, Complex.im_sum] using congrFun hB_im j)
  have hBFz : toComplexMatrix (B * F) *ᵥ z = 0 := funext fun i ↦ Complex.ext
    (by simpa [z_re, Matrix.mulVec, dotProduct, Complex.re_sum] using congrFun hBF_re i)
    (by simpa [z_im, Matrix.mulVec, dotProduct, Complex.im_sum] using congrFun hBF_im i)
  have hpencil_open : pencilEval E (J - R) s *ᵥ z = 0 := by
    have heq : pencilEval E (J - R + B * F) s *ᵥ z =
        pencilEval E (J - R) s *ᵥ z - toComplexMatrix (B * F) *ᵥ z := by
      simp only [pencilEval_def, toComplexMatrix_add, Matrix.sub_mulVec, Matrix.add_mulVec]; abel
    rwa [heq, hBFz, sub_zero] at hz
  have hexists_imag : ∃ s₀ ∈ imagAxis, (pencilEval E (J - R) s₀)ᴴ *ᵥ z = 0 := by
    rcases eq_or_lt_of_le hs_ge with hs_eq | hs_pos
    · refine ⟨s, mem_imagAxis_iff.mpr hs_eq.symm, ?_⟩
      have hstar : star s = -s := star_eq_neg_of_mem_imagAxis (mem_imagAxis_iff.mpr hs_eq.symm)
      have hadj : (pencilEval E (J - R) s)ᴴ =
          -(s • toComplexMatrix E) + toComplexMatrix J + toComplexMatrix R := by
        rw [pencilEval_def, toComplexMatrix_sub, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_sub,
          toComplexMatrix_conjTranspose, toComplexMatrix_conjTranspose,
          toComplexMatrix_conjTranspose, show Eᵀ = E from hE.isHermitian, hJ,
          show Rᵀ = R from hR.isHermitian, toComplexMatrix_neg, neg_smul]
        abel
      have hp0 : s • (toComplexMatrix E *ᵥ z) = toComplexMatrix J *ᵥ z := by
        apply sub_eq_zero.mp
        simpa [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, hRz]
          using hpencil_open
      rw [hadj, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
        hRz, add_zero, hp0, neg_add_cancel]
    · have hE_re_zero : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re = 0 :=
        (mul_eq_zero.mp (by linarith : s.re * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).re = 0)
          |>.resolve_left hs_pos.ne')
      have hEz : toComplexMatrix E *ᵥ z = 0 :=
        toComplexMatrix_mulVec_eq_zero_of_re_dotProduct_eq_zero hE hE_re_zero
      have hJz : toComplexMatrix J *ᵥ z = 0 := by
        rw [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, hEz, hRz, smul_zero, sub_zero, zero_sub, neg_eq_zero] at hpencil_open
        exact hpencil_open
      refine ⟨0, zero_mem_imagAxis, ?_⟩
      rw [pencilEval_zero, Matrix.conjTranspose_neg, toComplexMatrix_conjTranspose,
        Matrix.transpose_sub, hJ, show Rᵀ = R from hR.isHermitian, toComplexMatrix_sub,
        toComplexMatrix_neg, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, hJz, hRz,
        neg_zero, sub_zero, neg_zero]
  obtain ⟨s₀, hs₀_mem, hs₀_adj⟩ := hexists_imag
  have hker_s₀ : z ∈ LinearMap.ker
      (Matrix.fromCols (pencilEval E (J - R) s₀) (toComplexMatrix B))ᴴ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mulVec,
      hs₀_adj, hBTz]
    ext (_ | _) <;> rfl
  have hbot := (rank_eq_card_height_iff_ker_conjTranspose_eq_bot
    (Matrix.fromCols (pencilEval E (J - R) s₀) (toComplexMatrix B))).mp (hstab s₀ hs₀_mem)
  rw [hbot, Submodule.mem_bot] at hker_s₀
  exact hz_ne hker_s₀

/-- **Regularity and index at most one via dissipative state feedback**: if
$[E, (J - R)\mathcal{S}_\infty(E), B]$ has full row rank and
$\tilde R = R - \frac{1}{2}(B F + F^\top B^\top) \ge 0$ satisfies
$\mathrm{rank}(\tilde R) = \mathrm{rank}[R, B]$, then $s E - (J - R + B F)$ is regular and of index
at most one. -/
theorem lemma3_regular_and_indexAtMostOne
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E J R : Matrix n n ℝ} {B : Matrix n m ℝ} {F : Matrix m n ℝ}
    (hE : E.PosSemidef) (hR : R.PosSemidef) (hJ : Jᵀ = -J)
    (hind : (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) B)).rank =
      Fintype.card n)
    (hRtilde : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).PosSemidef)
    (hrank : (R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)).rank = (Matrix.fromCols R B).rank) :
    IsRegularPencil E (J - R + B * F) ∧ IsIndexAtMostOne E (J - R + B * F) := by
  suffices hidx : IsIndexAtMostOne E (J - R + B * F) from ⟨hidx.isRegularPencil, hidx⟩
  rw [isIndexAtMostOne_iff_rank_fromCols_rightNullBasis,
    rank_eq_card_height_iff_ker_conjTranspose_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_fromCols, Matrix.fromRows_mulVec] at hw
  have hETw : Eᵀ *ᵥ w = 0 := by simpa using congrArg (· ∘ Sum.inl) hw
  have hAKw : ((J - R + B * F) * rightNullBasis E)ᵀ *ᵥ w = 0 := by
    simpa using congrArg (· ∘ Sum.inr) hw
  have hEw : E *ᵥ w = 0 := by rwa [← (show Eᵀ = E from hE.isHermitian)]
  have hw_range : w ∈ LinearMap.range (rightNullBasis E).mulVecLin := by
    rw [range_rightNullBasis]; exact hEw
  obtain ⟨c, hc⟩ := hw_range
  rw [Matrix.mulVecLin_apply] at hc
  have hw_quad : w ⬝ᵥ ((J - R + B * F) *ᵥ w) = 0 := by
    calc w ⬝ᵥ ((J - R + B * F) *ᵥ w)
        = w ⬝ᵥ (((J - R + B * F) * rightNullBasis E) *ᵥ c) := by
            rw [← hc, Matrix.mulVec_mulVec]
      _ = (w ᵥ* ((J - R + B * F) * rightNullBasis E)) ⬝ᵥ c :=
            Matrix.dotProduct_mulVec _ _ _
      _ = (((J - R + B * F) * rightNullBasis E)ᵀ *ᵥ w) ⬝ᵥ c := by
            rw [← Matrix.mulVec_transpose]
      _ = 0 := by rw [hAKw, zero_dotProduct]
  set tildeR := R - (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ)
  set tildeJ := J + (1 / 2 : ℝ) • (B * F - Fᵀ * Bᵀ)
  have htildeJ_skew : tildeJᵀ = -tildeJ := by
    simp only [tildeJ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_mul, transpose_transpose, hJ]
    ext; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hsplit : J - R + B * F = tildeJ - tildeR := by
    ext; simp only [tildeJ, tildeR, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [hsplit, Matrix.sub_mulVec, dotProduct_sub, skew_dotProduct_self_eq_zero htildeJ_skew,
    zero_sub, neg_eq_zero] at hw_quad
  have htildeR_w : tildeR *ᵥ w = 0 :=
    hRtilde.dotProduct_mulVec_zero_iff.mp (by simpa using hw_quad)
  obtain ⟨_, hBTw, _⟩ :=
    mul_feedback_mulVec_eq_zero_of_tildeR_mulVec_eq_zero hR hRtilde hrank htildeR_w
  have hBF_transpose_w : ((B * F) * rightNullBasis E)ᵀ *ᵥ w = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hBTw, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hJR_w : ((J - R) * rightNullBasis E)ᵀ *ᵥ w = 0 := by
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.add_mulVec, hBF_transpose_w, add_zero] at hAKw
    exact hAKw
  have hw_full : w ∈ LinearMap.ker
      (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) B))ᴴ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
      Matrix.fromRows_mulVec, hETw, hJR_w, hBTw]
    ext (_ | (_ | _)) <;> rfl
  have hbot := (rank_eq_card_height_iff_ker_conjTranspose_eq_bot
    (Matrix.fromCols E (Matrix.fromCols ((J - R) * rightNullBasis E) B))).mp hind
  rwa [hbot, Submodule.mem_bot] at hw_full

end Papers.arxiv_2406_08994
