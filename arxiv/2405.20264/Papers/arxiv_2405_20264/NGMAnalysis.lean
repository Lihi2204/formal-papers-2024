module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.Defs
public import PaperLib.LinearAlgebra.Matrix.Metzler

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Next-Generation Matrix Identities and Appendix A Normal-Form Counterexamples

This module formalizes Section 2.3 and Appendix A of:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v1`, DOI `10.1007/s11538-025-01469-3`.

Specifically, we prove:
1. Matrix inverse identities `WMatrix_mul_WInvMatrix`, `WInvMatrix_mul_WMatrix`,
   `WMatrix_isUnit`, and `WInvMatrix_eq_inv`.
2. Block upper-triangular form and entrywise nonnegativity of `GMatrix p * WInvMatrix p`
   and `BvMatrix p v`.
3. Basic reproduction number decompositions `R0_eq_sup_R0v` (`eq:R0-multi-scpeies`),
   `R0v_eq_sup_R0pv_of_decoupled`, `R0_eq_sup_R0p_of_decoupled` (`eq:single_R0p`), and
   `R0pv_le_R0v`, `R0v_le_R0`.
4. Explicit finite-type counterexample refuting the decoupled `2 × 2` block-diagonal normal
   form claims `eq:A22-block-diag-form` and `eq:DF_block` in Appendix A
   (`appendixA_block_diag_counterexample`).

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open scoped Matrix

public section

/-! ### 1. Index Summation Helpers -/

section IndexHelpers

/-- Decomposition of a sum over `CompIdx σ ν` into `S`, `L`, `I`, and `R` blocks. -/
lemma sum_compIdx {σ ν M : Type*} [Fintype σ] [Fintype ν] [AddCommMonoid M]
    (f : CompIdx σ ν → M) :
    ∑ c : CompIdx σ ν, f c =
      (∑ q : σ, f (CompIdx.S q)) + (∑ q : σ, ∑ v : ν, f (CompIdx.L q v)) +
        (∑ q : σ, ∑ v : ν, f (CompIdx.I q v)) + (∑ q : σ, f (CompIdx.R q)) := by
  rw [Fintype.sum_equiv (compIdxEquiv σ ν) f
    (fun x ↦ match x with
      | Sum.inl q => f (CompIdx.S q)
      | Sum.inr (Sum.inl qv) => f (CompIdx.L qv.1 qv.2)
      | Sum.inr (Sum.inr (Sum.inl qv)) => f (CompIdx.I qv.1 qv.2)
      | Sum.inr (Sum.inr (Sum.inr q)) => f (CompIdx.R q))]
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  · intro c; cases c <;> rfl

/-- Decomposition of a sum over `InfIdx σ ν` into latent `Sum.inl` and infectious `Sum.inr`
blocks. -/
lemma sum_infIdx {σ ν M : Type*} [Fintype σ] [Fintype ν] [AddCommMonoid M]
    (f : InfIdx σ ν → M) :
    ∑ i : InfIdx σ ν, f i =
      (∑ q : σ, ∑ v : ν, f (Sum.inl (q, v))) +
        (∑ q : σ, ∑ v : ν, f (Sum.inr (q, v))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]

end IndexHelpers

/-! ### 2. Next-Generation Matrix Identities (Section 2.3) -/

section NGMIdentities

/-- Right inverse identity `W * W⁻¹ = 1` for the transition block matrix `W`. -/
theorem WMatrix_mul_WInvMatrix {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    WMatrix p * WInvMatrix p = 1 := by
  rw [WMatrix_def, WInvMatrix_def, W11Matrix_def, W21Matrix_def, W22Matrix_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
    Matrix.neg_mul]
  have h11 : (Matrix.diagonal fun pv : σ × ν ↦
      (p.ε pv.1 pv.2 + p.d pv.1) * (p.ε pv.1 pv.2 + p.d pv.1)⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext pv
    exact mul_inv_cancel₀ (add_pos (p.hε pv.1 pv.2) (p.hd pv.1)).ne'
  have h22 : (Matrix.diagonal fun pv : σ × ν ↦
      (p.γ pv.1 pv.2 + p.d pv.1) * (p.γ pv.1 pv.2 + p.d pv.1)⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext pv
    exact mul_inv_cancel₀ (add_pos (p.hγ pv.1 pv.2) (p.hd pv.1)).ne'
  have h21 : -(Matrix.diagonal fun pv : σ × ν ↦
        p.ε pv.1 pv.2 * (p.ε pv.1 pv.2 + p.d pv.1)⁻¹) +
      (Matrix.diagonal fun pv : σ × ν ↦
        (p.γ pv.1 pv.2 + p.d pv.1) *
          (p.ε pv.1 pv.2 / ((p.ε pv.1 pv.2 + p.d pv.1) * (p.γ pv.1 pv.2 + p.d pv.1)))) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      have hγ : p.γ a.1 a.2 + p.d a.1 ≠ 0 := (add_pos (p.hγ a.1 a.2) (p.hd a.1)).ne'
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      field_simp [hγ]
      ring
    · simp [hab]
  rw [h11, h22, h21, Matrix.fromBlocks_one]

/-- Left inverse identity `W⁻¹ * W = 1` for the transition block matrix `W`. -/
theorem WInvMatrix_mul_WMatrix {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    WInvMatrix p * WMatrix p = 1 := by
  rw [WMatrix_def, WInvMatrix_def, W11Matrix_def, W21Matrix_def, W22Matrix_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
    Matrix.mul_neg]
  have h11 : (Matrix.diagonal fun pv : σ × ν ↦
      (p.ε pv.1 pv.2 + p.d pv.1)⁻¹ * (p.ε pv.1 pv.2 + p.d pv.1)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext pv
    exact inv_mul_cancel₀ (add_pos (p.hε pv.1 pv.2) (p.hd pv.1)).ne'
  have h22 : (Matrix.diagonal fun pv : σ × ν ↦
      (p.γ pv.1 pv.2 + p.d pv.1)⁻¹ * (p.γ pv.1 pv.2 + p.d pv.1)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext pv
    exact inv_mul_cancel₀ (add_pos (p.hγ pv.1 pv.2) (p.hd pv.1)).ne'
  have h21 : (Matrix.diagonal fun pv : σ × ν ↦
        p.ε pv.1 pv.2 / ((p.ε pv.1 pv.2 + p.d pv.1) * (p.γ pv.1 pv.2 + p.d pv.1)) *
          (p.ε pv.1 pv.2 + p.d pv.1)) +
      -(Matrix.diagonal fun pv : σ × ν ↦
        (p.γ pv.1 pv.2 + p.d pv.1)⁻¹ * p.ε pv.1 pv.2) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      have hε : p.ε a.1 a.2 + p.d a.1 ≠ 0 := (add_pos (p.hε a.1 a.2) (p.hd a.1)).ne'
      have hγ : p.γ a.1 a.2 + p.d a.1 ≠ 0 := (add_pos (p.hγ a.1 a.2) (p.hd a.1)).ne'
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      field_simp [hε, hγ]
      ring
    · simp [hab]
  rw [h11, h22, h21, neg_zero, add_zero, Matrix.fromBlocks_one]

/-- The transition matrix `W` is a unit in the matrix ring. -/
theorem WMatrix_isUnit {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    IsUnit (WMatrix p) :=
  ⟨⟨WMatrix p, WInvMatrix p, WMatrix_mul_WInvMatrix p, WInvMatrix_mul_WMatrix p⟩, rfl⟩

/-- Explicit inverse `W⁻¹` agrees with Mathlib's matrix inverse `(WMatrix p)⁻¹`. -/
theorem WInvMatrix_eq_inv {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    WInvMatrix p = (WMatrix p)⁻¹ :=
  (Matrix.inv_eq_right_inv (WMatrix_mul_WInvMatrix p)).symm

/-- Block upper-triangular form of the next-generation matrix `G * W⁻¹`. -/
theorem GMatrix_mul_WInvMatrix_eq_fromBlocks {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    GMatrix p * WInvMatrix p =
      Matrix.fromBlocks
        (G12Matrix p *
          Matrix.diagonal (fun pv : σ × ν ↦ (p.γ pv.1 pv.2 + p.d pv.1)⁻¹) *
          W21Matrix p *
          Matrix.diagonal (fun pv : σ × ν ↦ (p.ε pv.1 pv.2 + p.d pv.1)⁻¹))
        (G12Matrix p *
          Matrix.diagonal (fun pv : σ × ν ↦ (p.γ pv.1 pv.2 + p.d pv.1)⁻¹))
        0 0 := by
  rw [GMatrix_def, WInvMatrix_def, W21Matrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add]
  congr 1
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  funext pv
  have hε : p.ε pv.1 pv.2 + p.d pv.1 ≠ 0 := (add_pos (p.hε pv.1 pv.2) (p.hd pv.1)).ne'
  have hγ : p.γ pv.1 pv.2 + p.d pv.1 ≠ 0 := (add_pos (p.hγ pv.1 pv.2) (p.hd pv.1)).ne'
  field_simp [hε, hγ]

/-- Upper-left `(q, v), (r, w)` entry of `G * W⁻¹` equals `B_v[q, r]` when `v = w` and `0`
otherwise. -/
@[simp] theorem GMatrix_mul_WInvMatrix_inl_inl {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (q r : σ) (v w : ν) :
    (GMatrix p * WInvMatrix p) (Sum.inl (q, v)) (Sum.inl (r, w)) =
      if v = w then BvMatrix p v q r else 0 := by
  rw [GMatrix_def, WInvMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, zero_add, Matrix.fromBlocks_apply₁₁, Matrix.mul_diagonal]
  by_cases hvw : v = w
  · subst hvw
    simp only [G12Matrix_apply, ↓reduceIte, BvMatrix_apply]
    ring
  · simp [G12Matrix_apply, hvw]

/-- Every species-coupling matrix `B_v` is entrywise nonnegative. -/
theorem BvMatrix_isEntrywiseNonneg {σ ν : Type*} (p : ModelParams σ ν) (v : ν) :
    (BvMatrix p v).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  intro q r
  rw [BvMatrix_apply]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (p.hβ q r v) (p.hε r v).le) (S0_pos p q).le)
    (mul_pos (add_pos (p.hε r v) (p.hd r)) (add_pos (p.hγ r v) (p.hd r))).le

/-- Entrywise nonnegativity helper for `BvMatrix p v`. -/
lemma BvMatrix_nonneg {σ ν : Type*} (p : ModelParams σ ν) (v : ν) (q r : σ) :
    0 ≤ BvMatrix p v q r :=
  (BvMatrix_isEntrywiseNonneg p v).apply q r

/-- The next-generation matrix `G * W⁻¹` is entrywise nonnegative. -/
theorem GMatrix_mul_WInvMatrix_isEntrywiseNonneg {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    (GMatrix p * WInvMatrix p).IsEntrywiseNonneg := by
  rw [GMatrix_def, WInvMatrix_def, Matrix.fromBlocks_multiply, Matrix.isEntrywiseNonneg_iff]
  rintro (⟨q, v⟩ | ⟨q, v⟩) (⟨r, w⟩ | ⟨r, w⟩)
  · simp only [Matrix.zero_mul, zero_add, Matrix.fromBlocks_apply₁₁, Matrix.mul_diagonal,
      G12Matrix_apply]
    split_ifs with hvw
    · have hβ : 0 ≤ S0 p q * p.β q r v := mul_nonneg (S0_pos p q).le (p.hβ q r v)
      have hε : 0 ≤ p.ε r w / ((p.ε r w + p.d r) * (p.γ r w + p.d r)) :=
        div_nonneg (p.hε r w).le
          (mul_pos (add_pos (p.hε r w) (p.hd r)) (add_pos (p.hγ r w) (p.hd r))).le
      exact mul_nonneg hβ hε
    · exact zero_mul _ |>.ge
  · simp only [Matrix.zero_mul, zero_add, Matrix.fromBlocks_apply₁₂, Matrix.mul_diagonal,
      G12Matrix_apply]
    split_ifs with hvw
    · exact mul_nonneg (mul_nonneg (S0_pos p q).le (p.hβ q r v))
        (inv_nonneg.mpr (add_pos (p.hγ r w) (p.hd r)).le)
    · exact zero_mul _ |>.ge
  · simp
  · simp

private lemma perronRoot_fromBlocks_top {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {U : Matrix α α ℝ} {R : Matrix α β ℝ}
    (hU : U.IsEntrywiseNonneg) (hR : R.IsEntrywiseNonneg) :
    Matrix.perronRoot (Matrix.fromBlocks U R (0 : Matrix β α ℝ) 0) =
      Matrix.perronRoot U := by
  classical
  let M : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks U R 0 0
  have hM : ∀ i j, 0 ≤ M i j := by
    rintro (a | b) (a' | b')
    · exact hU.apply a a'
    · exact hR.apply a b'
    · exact le_rfl
    · exact le_rfl
  apply le_antisymm
  · obtain ⟨r, hr0, hspec, v, hv0, hvne, hMv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg hM
    have hMr : Matrix.perronRoot M = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hMr]
    rcases hr0.eq_or_lt with rfl | hr_pos
    · exact Matrix.perronRoot_nonneg U
    · have hv_inr : ∀ b : β, v (Sum.inr b) = 0 := fun b ↦ by
        have hcoord := congrFun hMv (Sum.inr b)
        have hzero : (M *ᵥ v) (Sum.inr b) = 0 := by simp [M, Matrix.mulVec, dotProduct]
        rw [hzero] at hcoord
        have hmul : r * v (Sum.inr b) = 0 := by
          simpa [Pi.smul_apply, smul_eq_mul] using hcoord.symm
        exact (mul_eq_zero.mp hmul).resolve_left hr_pos.ne'
      let u : α → ℝ := fun a ↦ v (Sum.inl a)
      have hu0 : 0 ≤ u := fun a ↦ hv0 (Sum.inl a)
      have hune : u ≠ 0 := fun hu ↦ hvne (funext fun x ↦ by
        cases x with
        | inl a => exact congrFun hu a
        | inr b => exact hv_inr b)
      have hUu : r • u ≤ U *ᵥ u := fun a ↦ by
        have hcoord := congrFun hMv (Sum.inl a)
        have hsum : (M *ᵥ v) (Sum.inl a) = (U *ᵥ u) a := by
          simp [M, u, Matrix.mulVec, dotProduct, hv_inr]
        rw [hsum] at hcoord
        exact hcoord.ge
      have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec (hU.apply) hu0 hune hUu
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
      exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg U)).mp hrad
  · obtain ⟨r, hr0, hspec, u, hu0, hune, hUu⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (hU.apply)
    have hUr : Matrix.perronRoot U = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hUr]
    let y : α ⊕ β → ℝ := Sum.elim u 0
    have hy0 : 0 ≤ y := fun x ↦ by
      cases x with | inl a => exact hu0 a | inr b => exact le_rfl
    have hyne : y ≠ 0 := fun hy ↦ hune (funext fun a ↦ by
      simpa [y] using congrFun hy (Sum.inl a))
    have hMy : r • y ≤ M *ᵥ y := fun x ↦ by
      cases x with
      | inl a =>
        have hsum : (M *ᵥ y) (Sum.inl a) = (U *ᵥ u) a := by
          simp [M, y, Matrix.mulVec, dotProduct]
        rw [hsum, hUu]
        simp [y]
      | inr b =>
        simp [M, y, Matrix.mulVec, dotProduct]
    have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM hy0 hyne hMy
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg M)).mp hrad

private lemma perronRoot_blockDiag {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (B : ν → Matrix σ σ ℝ) (hB : ∀ v q r, 0 ≤ B v q r) :
    Matrix.perronRoot (fun qv rw : σ × ν ↦ if qv.2 = rw.2 then B qv.2 qv.1 rw.1 else 0) =
      Finset.univ.sup' Finset.univ_nonempty (fun v ↦ Matrix.perronRoot (B v)) := by
  let U : Matrix (σ × ν) (σ × ν) ℝ := fun qv rw ↦
    if qv.2 = rw.2 then B qv.2 qv.1 rw.1 else 0
  have hU : ∀ i j, 0 ≤ U i j := fun i j ↦ by
    dsimp [U]
    split_ifs
    · exact hB i.2 i.1 j.1
    · exact le_rfl
  apply le_antisymm
  · obtain ⟨r, hr0, hspec, y, hy0, hyne, hUy⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg hU
    have hUr : Matrix.perronRoot U = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hUr]
    obtain ⟨⟨q₀, v₀⟩, hqv₀⟩ := Function.ne_iff.mp hyne
    let u : σ → ℝ := fun q ↦ y (q, v₀)
    have hu0 : 0 ≤ u := fun q ↦ hy0 (q, v₀)
    have hune : u ≠ 0 := fun hu ↦ hqv₀ (congrFun hu q₀)
    have hBu : r • u ≤ B v₀ *ᵥ u := fun q ↦ by
      have hcoord := congrFun hUy (q, v₀)
      have hsum : (U *ᵥ y) (q, v₀) = (B v₀ *ᵥ u) q := by
        simp only [U, u, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single v₀]
        · simp
        · intro w _ hw
          simp [Ne.symm hw]
        · intro hv₀
          exact absurd (Finset.mem_univ v₀) hv₀
      rw [hsum] at hcoord
      exact hcoord.ge
    have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec (hB v₀) hu0 hune hBu
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
    have hr_le : r ≤ Matrix.perronRoot (B v₀) :=
      (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg (B v₀))).mp hrad
    exact hr_le.trans (Finset.le_sup' (fun v ↦ Matrix.perronRoot (B v)) (Finset.mem_univ v₀))
  · refine Finset.sup'_le _ _ fun v₀ _ ↦ ?_
    obtain ⟨r, hr0, hspec, u, hu0, hune, hBu⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (hB v₀)
    have hBr : Matrix.perronRoot (B v₀) = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hBr]
    let y : σ × ν → ℝ := fun qv ↦ if qv.2 = v₀ then u qv.1 else 0
    have hy0 : 0 ≤ y := fun qv ↦ by
      dsimp [y]; split_ifs
      · exact hu0 qv.1
      · exact le_rfl
    have hyne : y ≠ 0 := by
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hune
      intro hy
      exact hq₀ (by simpa [y] using congrFun hy (q₀, v₀))
    have hUy : r • y ≤ U *ᵥ y := fun ⟨q, v⟩ ↦ by
      have hsum : (U *ᵥ y) (q, v) = if v = v₀ then (B v₀ *ᵥ u) q else 0 := by
        simp only [U, y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          rw [Finset.sum_comm, Finset.sum_eq_single v]
          · simp
          · intro w _ hw
            simp [Ne.symm hw]
          · intro hv
            exact absurd (Finset.mem_univ v) hv
        · simp only [hvv₀, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
          split_ifs with h1 h2
          · exact absurd (h1.trans h2) hvv₀
          · simp
          · simp
          · simp
      rw [hsum]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, y]
        rw [hBu]
        rfl
      · simp [y, hvv₀]
    have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hU hy0 hyne hUy
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg U)).mp hrad

/-- Full next-generation basic reproduction number decomposition `R_0 = max_v R_0^v`
(`eq:R0-multi-scpeies`). -/
theorem R0_eq_sup_R0v {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) :
    R0 p = Finset.univ.sup' Finset.univ_nonempty (R0v p) := by
  rw [R0_def]
  let U : Matrix (σ × ν) (σ × ν) ℝ := fun qv rw ↦
    if qv.2 = rw.2 then BvMatrix p qv.2 qv.1 rw.1 else 0
  let R : Matrix (σ × ν) (σ × ν) ℝ :=
    G12Matrix p * Matrix.diagonal (fun pv : σ × ν ↦ (p.γ pv.1 pv.2 + p.d pv.1)⁻¹)
  have hGW : GMatrix p * WInvMatrix p = Matrix.fromBlocks U R 0 0 := by
    ext (⟨q, v⟩ | ⟨q, v⟩) (⟨r, w⟩ | ⟨r, w⟩)
    · rw [GMatrix_mul_WInvMatrix_inl_inl]
      rfl
    · rw [GMatrix_mul_WInvMatrix_eq_fromBlocks]
      rfl
    · rw [GMatrix_mul_WInvMatrix_eq_fromBlocks]
      rfl
    · rw [GMatrix_mul_WInvMatrix_eq_fromBlocks]
      rfl
  have hU_nn : U.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro qv rw
    dsimp [U]
    split_ifs
    · exact (BvMatrix_isEntrywiseNonneg p qv.2).apply qv.1 rw.1
    · exact le_rfl
  have hR_nn : R.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro qv rw
    dsimp [R]
    rw [Matrix.mul_diagonal]
    simp only [G12Matrix_apply]
    split_ifs
    · exact mul_nonneg (mul_nonneg (S0_pos p qv.1).le (p.hβ qv.1 rw.1 qv.2))
        (inv_nonneg.mpr (add_pos (p.hγ rw.1 rw.2) (p.hd rw.1)).le)
    · exact (zero_mul _).ge
  rw [hGW, perronRoot_fromBlocks_top hU_nn hR_nn]
  simpa only [R0v_def] using perronRoot_blockDiag (BvMatrix p) (fun v q r ↦
    (BvMatrix_isEntrywiseNonneg p v).apply q r)

/-- Each single-species reproduction number `R_{0q}^v` is bounded above by `R_0^v`. -/
theorem R0pv_le_R0v {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    R0pv p q v ≤ R0v p v := by
  classical
  have : Nonempty σ := ⟨q⟩
  let y : σ → ℝ := Pi.single q 1
  have hy0 : 0 ≤ y := fun r ↦ by by_cases h : r = q <;> simp [y, h]
  have hyne : y ≠ 0 := fun hy ↦ by
    have := congrFun hy q
    simp [y] at this
  have hBy : R0pv p q v • y ≤ BvMatrix p v *ᵥ y := fun r ↦ by
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsum : (∑ s : σ, BvMatrix p v r s * y s) = BvMatrix p v r q := by
      rw [Finset.sum_eq_single q]
      · simp [y]
      · intro s _ hs; simp [y, hs]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [hsum]
    by_cases hrq : r = q
    · subst hrq; simp [y, R0pv_apply]
    · simp only [y, Pi.single_eq_of_ne hrq, mul_zero]
      exact BvMatrix_nonneg p v r q
  have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec (BvMatrix_nonneg p v) hy0 hyne hBy
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← R0v_def] at hrad
  exact (ENNReal.ofReal_le_ofReal_iff (by rw [R0v_def]; exact Matrix.perronRoot_nonneg _)).mp hrad

/-- Each pathogen reproduction number `R_0^v` is bounded above by `R_0`. -/
theorem R0v_le_R0 {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] (p : ModelParams σ ν) (v : ν) :
    R0v p v ≤ R0 p := by
  have : Nonempty ν := ⟨v⟩
  rw [R0_eq_sup_R0v]
  exact Finset.le_sup' (R0v p) (Finset.mem_univ v)

private lemma perronRoot_diagonal_nonneg {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (d : σ → ℝ) (hd : ∀ q, 0 ≤ d q) :
    Matrix.perronRoot (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  have hD : ∀ q r, 0 ≤ Matrix.diagonal d q r := fun q r ↦ by
    by_cases h : q = r
    · subst h; simpa using hd q
    · simp [h]
  apply le_antisymm
  · obtain ⟨r, hr0, hspec, y, -, hyne, hDy⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg hD
    have hDr : Matrix.perronRoot (Matrix.diagonal d) = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hDr]
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hyne
    have hcoord := congrFun hDy q₀
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    have hr_eq : r = d q₀ := mul_right_cancel₀ hq₀ hcoord.symm
    rw [hr_eq]
    exact Finset.le_sup' d (Finset.mem_univ q₀)
  · refine Finset.sup'_le _ _ fun q₀ _ ↦ ?_
    let y : σ → ℝ := Pi.single q₀ 1
    have hy0 : 0 ≤ y := fun q ↦ by
      by_cases h : q = q₀ <;> simp [y, h]
    have hyne : y ≠ 0 := fun hy ↦ by
      have := congrFun hy q₀
      simp [y] at this
    have hDy : d q₀ • y ≤ Matrix.diagonal d *ᵥ y := fun q ↦ by
      by_cases h : q = q₀
      · subst h; simp [y]
      · simp [y, h]
    have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hD hy0 hyne hDy
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg _)).mp hrad

/-- In the absence of inter-species transmission, `R_0^v = max_p R_{0p}^v` for each pathogen
`v`. -/
theorem R0v_eq_sup_R0pv_of_decoupled {σ ν : Type*} [Fintype σ] [Nonempty σ]
    (p : ModelParams σ ν) (hdec : ∀ q r v, q ≠ r → p.β q r v = 0) (v : ν) :
    R0v p v = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ R0pv p q v) := by
  classical
  rw [R0v_def]
  have hdiag : BvMatrix p v = Matrix.diagonal (fun q ↦ R0pv p q v) := by
    ext q r
    by_cases hqr : q = r
    · subst hqr; simp [R0pv_apply]
    · simp [BvMatrix_apply, hdec q r v hqr, hqr]
  rw [hdiag]
  exact perronRoot_diagonal_nonneg (fun q ↦ R0pv p q v) fun q ↦ by
    rw [R0pv_apply]
    exact BvMatrix_nonneg p v q q

/-- In the absence of inter-species transmission, `R_0 = max_p R_{0p}` (`eq:single_R0p`). -/
theorem R0_eq_sup_R0p_of_decoupled {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) (hdec : ∀ q r v, q ≠ r → p.β q r v = 0) :
    R0 p = Finset.univ.sup' Finset.univ_nonempty (R0p p) := by
  rw [R0_eq_sup_R0v]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v _ ↦ ?_
    rw [R0v_eq_sup_R0pv_of_decoupled p hdec v]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    have hv : R0pv p q v ≤ R0p p q := by
      rw [R0p_def]
      exact Finset.le_sup' (fun w ↦ R0pv p q w) (Finset.mem_univ v)
    exact hv.trans (Finset.le_sup' (R0p p) (Finset.mem_univ q))
  · refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [R0p_def]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    have hq : R0pv p q v ≤ R0v p v := by
      rw [R0v_eq_sup_R0pv_of_decoupled p hdec v]
      exact Finset.le_sup' (fun r ↦ R0pv p r v) (Finset.mem_univ q)
    exact hq.trans (Finset.le_sup' (R0v p) (Finset.mem_univ v))

end NGMIdentities

/-! ### 3. Appendix A Normal-Form Counterexamples -/

section AppendixANormalForm

/-- Literal `2 × 2` block-diagonal right-hand side claimed for `Π A₂₂ Πᵀ` in Appendix A `(25)`
(`eq:A22-block-diag-form`, `main.tex:1478-1485`). -/
def literalAppAA22 {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (S : σ → ℝ) :
    Matrix ((σ × ν) × Fin 2) ((σ × ν) × Fin 2) ℝ :=
  fun a b ↦
    if a.1 = b.1 then
      if a.2 = 0 then
        if b.2 = 0 then -(p.ε a.1.1 a.1.2 + p.d a.1.1)
        else ∑ q : σ, p.β q a.1.1 a.1.2 * S q
      else if b.2 = 0 then p.ε a.1.1 a.1.2 else -(p.γ a.1.1 a.1.2 + p.d a.1.1)
    else 0

/-- Definitional expansion of `literalAppAA22`. -/
lemma literalAppAA22_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (S : σ → ℝ) :
    literalAppAA22 p S = fun a b ↦
      if a.1 = b.1 then
        if a.2 = 0 then
          if b.2 = 0 then -(p.ε a.1.1 a.1.2 + p.d a.1.1)
          else ∑ q : σ, p.β q a.1.1 a.1.2 * S q
        else if b.2 = 0 then p.ε a.1.1 a.1.2 else -(p.γ a.1.1 a.1.2 + p.d a.1.1)
      else 0 := by rfl

/-- Literal `2 × 2` block-diagonal right-hand side claimed for `Π D F(u^ℓ, u^i) Πᵀ` in Appendix A
`(26)` (`eq:DF_block`, `main.tex:1487-1495`), taking `q₀` for the unbound species index `q`. -/
def literalAppADF {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (q₀ : σ) (u : InfIdx σ ν → ℝ) :
    Matrix ((σ × ν) × Fin 2) ((σ × ν) × Fin 2) ℝ :=
  fun a b ↦
    if a.1 = b.1 then
      if a.2 = 0 then
        if b.2 = 0 then 0 else p.ε a.1.1 a.1.2 / (p.ε a.1.1 a.1.2 + p.d a.1.1)
      else if b.2 = 0 then
        S0 p a.1.1 * (p.β a.1.1 q₀ a.1.2 * u (Sum.inr a.1) / literalLambda p a.1.1 a.1.2)
      else (∑ q : σ, S0 p q * u (Sum.inl (q, a.1.2))) / literalLambda p a.1.1 a.1.2
    else 0

/-- Definitional expansion of `literalAppADF`. -/
lemma literalAppADF_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (q₀ : σ) (u : InfIdx σ ν → ℝ) :
    literalAppADF p q₀ u = fun a b ↦
      if a.1 = b.1 then
        if a.2 = 0 then
          if b.2 = 0 then 0 else p.ε a.1.1 a.1.2 / (p.ε a.1.1 a.1.2 + p.d a.1.1)
        else if b.2 = 0 then
          S0 p a.1.1 * (p.β a.1.1 q₀ a.1.2 * u (Sum.inr a.1) / literalLambda p a.1.1 a.1.2)
        else (∑ q : σ, S0 p q * u (Sum.inl (q, a.1.2))) / literalLambda p a.1.1 a.1.2
      else 0 := by rfl

/-- Literal block matrix `D F(u^ℓ, u^i)` written in Appendix C `(35)` (`eq:DF`,
`main.tex:1635-1653`). -/
def literalAppCDF {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) :
    Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl (q, v), Sum.inr (r, w) =>
      if (q, v) = (r, w) then p.ε q v / (p.ε q v + p.d q) else 0
  | Sum.inr (q, v), Sum.inl (r, w) =>
      if v = w then S0 p r * (p.β q r v * u (Sum.inr (q, v)) / literalLambda p q v) else 0
  | Sum.inr (q, v), Sum.inr (r, w) =>
      if (q, v) = (r, w) then
        (∑ s : σ, S0 p s * u (Sum.inl (s, v))) / literalLambda p q v
      else 0

/-- Definitional expansion of `literalAppCDF`. -/
lemma literalAppCDF_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] [Fintype σ]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) (a b : InfIdx σ ν) :
    literalAppCDF p u a b = match a, b with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl (q, v), Sum.inr (r, w) =>
          if (q, v) = (r, w) then p.ε q v / (p.ε q v + p.d q) else 0
      | Sum.inr (q, v), Sum.inl (r, w) =>
          if v = w then S0 p r * (p.β q r v * u (Sum.inr (q, v)) / literalLambda p q v) else 0
      | Sum.inr (q, v), Sum.inr (r, w) =>
          if (q, v) = (r, w) then
            (∑ s : σ, S0 p s * u (Sum.inl (s, v))) / literalLambda p q v
          else 0 := by
  cases a <;> cases b <;> rfl

private lemma sum_mul_transpose_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (π : α ≃ β) :
    ∑ a : α, ∑ b : α, M.submatrix π π a b * M.submatrix π π b a =
      ∑ x : β, ∑ y : β, M x y * M y x := by
  simp only [Matrix.submatrix_apply]
  rw [Fintype.sum_equiv π _ (fun x ↦ ∑ b : α, M x (π b) * M (π b) x) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact Fintype.sum_equiv π _ (fun y ↦ M x y * M y x) (fun _ ↦ rfl)

/-- Explicit counterexample refuting the Appendix A block-diagonal normal-form identities `(25)`
(`eq:A22-block-diag-form`) and `(26)` (`eq:DF_block`): with `σ = Fin 2`, `ν = Fin 1`, and
pure cross-species transmission (`β 0 1 0 = β 1 0 0 = 1`, `β 0 0 0 = β 1 1 0 = 0`), no
coordinate permutation conjugates `G - W` to `literalAppAA22` (`tr(M²) = 16 ≠ 20`), nor
`literalAppCDF` to `literalAppADF` (`tr(M²) = 8/9 ≠ 11/9` for every `q₀`). -/
theorem appendixA_block_diag_counterexample :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      (∀ π : ((Fin 2 × Fin 1) × Fin 2) ≃ InfIdx (Fin 2) (Fin 1),
        (GMatrix p - WMatrix p).submatrix π π ≠ literalAppAA22 p (S0 p)) ∧
      (∀ q₀ : Fin 2, ∀ π : ((Fin 2 × Fin 1) × Fin 2) ≃ InfIdx (Fin 2) (Fin 1),
        (literalAppCDF p (fun _ ↦ 1)).submatrix π π ≠ literalAppADF p q₀ (fun _ ↦ 1)) := by
  let p : ModelParams (Fin 2) (Fin 1) :=
    { b := fun _ ↦ 1
      d := fun _ ↦ 1
      ε := fun _ _ ↦ 1
      γ := fun _ _ ↦ 1
      β := fun q r _ ↦ if q = r then 0 else 1
      hb := fun _ ↦ zero_lt_one
      hd := fun _ ↦ zero_lt_one
      hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one
      hβ := fun q r _ ↦ by split_ifs <;> norm_num }
  refine ⟨p, ?_, ?_⟩
  · intro π heq
    have htr : ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
          (GMatrix p - WMatrix p).submatrix π π a b *
            (GMatrix p - WMatrix p).submatrix π π b a =
        ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
          literalAppAA22 p (S0 p) a b * literalAppAA22 p (S0 p) b a := by
      rw [heq]
    rw [sum_mul_transpose_submatrix] at htr
    have hLHS : ∑ x : InfIdx (Fin 2) (Fin 1), ∑ y : InfIdx (Fin 2) (Fin 1),
        (GMatrix p - WMatrix p) x y * (GMatrix p - WMatrix p) y x = 16 := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [p, Matrix.sub_apply, S0_apply]
      norm_num
    have hRHS : ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
        literalAppAA22 p (S0 p) a b * literalAppAA22 p (S0 p) b a = 20 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [literalAppAA22_def, p, S0_apply]
      norm_num
    rw [hLHS, hRHS] at htr
    norm_num at htr
  · intro q₀ π heq
    have htr : ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
          (literalAppCDF p (fun _ ↦ 1)).submatrix π π a b *
            (literalAppCDF p (fun _ ↦ 1)).submatrix π π b a =
        ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
          literalAppADF p q₀ (fun _ ↦ 1) a b * literalAppADF p q₀ (fun _ ↦ 1) b a := by
      rw [heq]
    rw [sum_mul_transpose_submatrix] at htr
    have hLHS : ∑ x : InfIdx (Fin 2) (Fin 1), ∑ y : InfIdx (Fin 2) (Fin 1),
        literalAppCDF p (fun _ ↦ 1) x y * literalAppCDF p (fun _ ↦ 1) y x = 8 / 9 := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [literalAppCDF_def, p, S0_apply, literalLambda_def]
      norm_num
    have hRHS : ∑ a : (Fin 2 × Fin 1) × Fin 2, ∑ b : (Fin 2 × Fin 1) × Fin 2,
        literalAppADF p q₀ (fun _ ↦ 1) a b * literalAppADF p q₀ (fun _ ↦ 1) b a = 11 / 9 := by
      fin_cases q₀ <;>
        (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
         simp [literalAppADF_def, p, S0_apply, literalLambda_def]
         norm_num)
    rw [hLHS, hRHS] at htr
    norm_num at htr

end AppendixANormalForm

end

end Papers.arxiv_2405_20264
