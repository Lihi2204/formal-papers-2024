module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Section5Cond

import Papers.arxiv_2403_10372.FiniteFieldTables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Projective Symmetries of `4 × 4` Representative MDS Matrices and Table 1 for $\mathbb{F}_{2^3}$

This module establishes the seven projective and Frobenius symmetries `g0..g6` (`rowGen`,
`pairGen`) preserving `4 × 4` representative MDS completions over any finite field of
characteristic `2`, characterizes `IsMDSMatrix (repMatrix (rows3 r0 r1 r2))` via pairwise
`ValidTwoRows` conditions plus five `3 × 3` determinants, and proves the Table 1 counts (`720`
and `7^7 × 720`) for $\mathbb{F}_{2^3}$.
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Projective and Frobenius Symmetries (`g0..g6`) -/

section RepMDS4Symmetries

private lemma forall_fin_three_iff' {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma eq_of_add_two_mul {F : Type*} [CommRing F] [CharP F 2] {x y : F} (d : F)
    (h : x = y + 2 * d) : x = y := by
  rw [CharTwo.two_eq_zero, zero_mul, add_zero] at h
  exact h

private lemma repMatrix_apply_eq {F : Type*} [One F] (R : Matrix (Fin 3) (Fin 3) F) (i j : Fin 4) :
    repMatrix R i j = match i.1, j.1 with
      | 0, _ => 1 | _, 0 => 1
      | 1, 1 => R 0 0 | 1, 2 => R 0 1 | 1, 3 => R 0 2
      | 2, 1 => R 1 0 | 2, 2 => R 1 1 | 2, 3 => R 1 2
      | _, 1 => R 2 0 | _, 2 => R 2 1 | _, _ => R 2 2 := by
  cases i using Fin.cases with
  | zero => exact repMatrix_zero_left R j
  | succ i' =>
    cases j using Fin.cases with
    | zero => fin_cases i' <;> exact repMatrix_zero_right R _
    | succ j' =>
      rw [repMatrix_succ_succ]
      fin_cases i' <;> fin_cases j' <;> rfl

/-- Assemble three rows `(r0, r1, r2)` (each a triple of elements of `F`) into a `3 × 3` matrix. -/
@[expose] def rows3 {F : Type*} (r0 r1 r2 : F × F × F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j : Fin 3 ↦
    let r := match i.1 with | 0 => r0 | 1 => r1 | _ => r2
    match j.1 with | 0 => r.1 | 1 => r.2.1 | _ => r.2.2

/-- A `3 × 3` matrix `R` is uniquely reconstructed from its three rows via `rows3`. -/
theorem rows3_eq_self {F : Type*} (R : Matrix (Fin 3) (Fin 3) F) :
    rows3 (R 0 0, R 0 1, R 0 2) (R 1 0, R 1 1, R 1 2) (R 2 0, R 2 1, R 2 2) = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Elementary row-level projective/Frobenius generators `g0, g1, g2, g3, g6` on `F × F × F`. -/
@[expose] def rowGen {F : Type*} [Field F] (k : Fin 5) (r : F × F × F) : F × F × F :=
  match k.1 with
  | 0 => (r.2.1, r.1, r.2.2)
  | 1 => (r.1, r.2.2, r.2.1)
  | 2 => (r.1 + 1, r.2.1 + 1, r.2.2 + 1)
  | 3 => (r.1⁻¹, r.2.1 * r.1⁻¹, r.2.2 * r.1⁻¹)
  | _ => (r.1 ^ 2, r.2.1 ^ 2, r.2.2 ^ 2)

/-- The seven generators `g0..g6` acting on a pair of first two rows `(r0, r1)` of `R`:
`g0..g3` (column/shift symmetries), `g4` (swap rows `0 ↔ 1`), `g5` (swap row `0` with all-ones
row and renormalize columns), and `g6` (Frobenius `x ↦ x^2`). -/
@[expose] def pairGen {F : Type*} [Field F] (k : Fin 7) (p : (F × F × F) × (F × F × F)) :
    (F × F × F) × (F × F × F) :=
  match k.1 with
  | 0 => (rowGen 0 p.1, rowGen 0 p.2)
  | 1 => (rowGen 1 p.1, rowGen 1 p.2)
  | 2 => (rowGen 2 p.1, rowGen 2 p.2)
  | 3 => (rowGen 3 p.1, rowGen 3 p.2)
  | 4 => (p.2, p.1)
  | 5 => ((p.1.1⁻¹, p.1.2.1⁻¹, p.1.2.2⁻¹),
      (p.2.1 * p.1.1⁻¹, p.2.2.1 * p.1.2.1⁻¹, p.2.2.2 * p.1.2.2⁻¹))
  | _ => (rowGen 4 p.1, rowGen 4 p.2)

/-- Action of `g2` (`R ↦ R + allOnesMatrix 3 F`) preserves `IsMDSMatrix (repMatrix R)` over any
field of characteristic `2`. -/
theorem isMDSMatrix_repMatrix_add_allOnes_iff {F : Type*} [Field F] [CharP F 2]
    (R : Matrix (Fin 3) (Fin 3) F) :
    IsMDSMatrix (repMatrix (R + allOnesMatrix 3 F)) ↔ IsMDSMatrix (repMatrix R) := by
  have hfwd : ∀ S : Matrix (Fin 3) (Fin 3) F,
      IsMDSMatrix (repMatrix S) → IsMDSMatrix (repMatrix (S + allOnesMatrix 3 F)) := by
    intro S hS
    have hcond : SatisfiesRepConditions S := hS.satisfiesRepConditions
    rw [isMDSMatrix_repMatrix_iff_four]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hadd_cancel : S + allOnesMatrix 3 F - allOnesMatrix 3 F = S := by
      ext i j
      simp [CharTwo.sub_eq_add, add_assoc, CharTwo.add_self_eq_zero]
    have hU : ∀ i j, (S + allOnesMatrix 3 F) i j = S i j + 1 := fun i j ↦ by
      simp [allOnesMatrix_apply]
    have hdet_2x2 : ∀ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (S i₁ j₁ + 1) * (S i₂ j₂ + 1) - (S i₁ j₂ + 1) * (S i₂ j₁ + 1) ≠ 0 := by
      intro i₁ i₂ j₁ j₂ hi hj
      have h3 := hS 3 ![0, i₁.succ, i₂.succ] ![0, j₁.succ, j₂.succ]
        (fun a b h ↦ by
          fin_cases a <;> fin_cases b <;>
            simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, (Fin.succ_injective 3).eq_iff])
        (fun a b h ↦ by
          fin_cases a <;> fin_cases b <;>
            simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, (Fin.succ_injective 3).eq_iff])
      rw [det_fin_three_char_two] at h3
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, repMatrix_zero_left,
        repMatrix_zero_right, repMatrix_succ_succ, one_mul, mul_one] at h3
      rw [CharTwo.sub_eq_add]
      have heq : (S i₁ j₁ + 1) * (S i₂ j₂ + 1) + (S i₁ j₂ + 1) * (S i₂ j₁ + 1) =
          S i₁ j₁ * S i₂ j₂ + S i₁ j₂ * S i₂ j₁ + S i₂ j₂ + S i₂ j₁ + S i₁ j₂ + S i₁ j₁ + 2 := by
        ring
      rw [heq, h2, add_zero]
      exact fun h0 ↦ h3 (by rw [← h0]; ring)
    have hMDS_SU : IsMDSMatrix (S + allOnesMatrix 3 F) := by
      intro s f g hf hg
      have hsle : s ≤ 3 := by simpa using Fintype.card_le_of_injective f hf
      have hs03 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hs03 with rfl | rfl | rfl | rfl
      · simp
      · rw [Matrix.det_fin_one, Matrix.submatrix_apply, hU]
        exact fun h0 ↦ hcond.entry_ne_one (f 0) (g 0) (CharTwo.add_eq_zero.mp h0)
      · rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, hU]
        exact hdet_2x2 (f 0) (f 1) (g 0) (g 1)
          (fun h ↦ by have := hf h; omega) (fun h ↦ by have := hg h; omega)
      · have hfbij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
        have hgbij : Function.Bijective g :=
          (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
        let ef : Fin 3 ≃ Fin 3 := Equiv.ofBijective f hfbij
        let eg : Fin 3 ≃ Fin 3 := Equiv.ofBijective g hgbij
        have hsub_eq : ((S + allOnesMatrix 3 F).submatrix f g).det =
            Equiv.Perm.sign ef * Equiv.Perm.sign eg * (S + allOnesMatrix 3 F).det := by
          have h1 : (S + allOnesMatrix 3 F).submatrix f g =
              ((S + allOnesMatrix 3 F).submatrix ef id).submatrix id eg := by
            ext i j; rfl
          rw [h1, Matrix.det_permute', Matrix.det_permute]
          ring
        rw [hsub_eq]
        have hSU_det : (S + allOnesMatrix 3 F).det ≠ 0 := by
          have := hcond.det_sub_allOnes_ne_zero
          rwa [show S - allOnesMatrix 3 F = S + allOnesMatrix 3 F by
            ext i j; simp [CharTwo.sub_eq_add]] at this
        exact mul_ne_zero
          (mul_ne_zero
            (by rcases Int.units_eq_one_or (Equiv.Perm.sign ef) with h | h <;> simp [h])
            (by rcases Int.units_eq_one_or (Equiv.Perm.sign eg) with h | h <;> simp [h])) hSU_det
    have h6 : (6 : F) = 0 := by
      calc (6 : F) = 3 * 2 := by ring
        _ = 0 := by rw [h2, mul_zero]
    have hdet_row : ∀ i : Fin 3, (replaceRowOnes (S + allOnesMatrix 3 F) i).det ≠ 0 := fun i ↦ by
      have hne := hcond.det_replaceRowOnes_ne_zero i
      have heq : (replaceRowOnes (S + allOnesMatrix 3 F) i).det = (replaceRowOnes S i).det := by
        fin_cases i <;>
          (rw [det_fin_three_char_two, det_fin_three_char_two]
           simp only [replaceRowOnes_apply, hU, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
           rw [← sub_eq_zero]; ring_nf
           simp only [h2, h6, mul_zero, add_zero])
      rwa [heq]
    have hdet_col : ∀ j : Fin 3, (replaceColOnes (S + allOnesMatrix 3 F) j).det ≠ 0 := fun j ↦ by
      have hne := hcond.det_replaceColOnes_ne_zero j
      have heq : (replaceColOnes (S + allOnesMatrix 3 F) j).det = (replaceColOnes S j).det := by
        fin_cases j <;>
          (rw [det_fin_three_char_two, det_fin_three_char_two]
           simp only [replaceColOnes_apply, hU, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
           rw [← sub_eq_zero]; ring_nf
           simp only [h2, h6, mul_zero, add_zero])
      rwa [heq]
    have hdet_rc : ∀ i j : Fin 3, (replaceRowColOnes (S + allOnesMatrix 3 F) i j).det ≠ 0 := by
      intro i j
      have hne : (S.submatrix i.succAbove j.succAbove).det ≠ 0 :=
        hcond.isMDS 2 i.succAbove j.succAbove
          (Fin.succAbove_right_injective) (Fin.succAbove_right_injective)
      have heq : (replaceRowColOnes (S + allOnesMatrix 3 F) i j).det =
          (S.submatrix i.succAbove j.succAbove).det := by
        fin_cases i <;> fin_cases j <;>
          (rw [det_fin_three_char_two, Matrix.det_fin_two]
           simp only [replaceRowColOnes_apply, Matrix.submatrix_apply, hU, Fin.zero_eta,
             Fin.mk_one, Fin.reduceFinMk, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
             Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ↓reduceIte, zero_ne_one, one_ne_zero,
             Fin.reduceEq, Fin.reduceLT, or_self, or_true, true_or, one_mul, mul_one]
           rw [← sub_eq_zero]; ring_nf
           simp only [h2, h6, mul_zero, add_zero])
      rwa [heq]
    exact
      { isMDS := hMDS_SU
        det_replaceRowOnes_ne_zero := hdet_row
        det_replaceColOnes_ne_zero := hdet_col
        det_replaceRowColOnes_ne_zero := hdet_rc
        entry_ne_one := fun i j h ↦
          hcond.isMDS.entry_ne_zero i j (by simpa [hU] using h)
        row_injective := fun i j₁ j₂ h ↦
          hcond.row_injective i (by simpa [hU] using h)
        col_injective := fun j i₁ i₂ h ↦
          hcond.col_injective j (by simpa [hU] using h)
        det_sub_allOnes_ne_zero := by rw [hadd_cancel]; exact hcond.isMDS.det_ne_zero }
  constructor
  · intro h
    have h' := hfwd _ h
    have hcancel : R + allOnesMatrix 3 F + allOnesMatrix 3 F = R := by
      ext i j; simp [add_assoc, CharTwo.add_self_eq_zero]
    rwa [hcancel] at h'
  · exact hfwd R

/-- Number of valid third rows `r2` completing `(r0, r1)` to a `4 × 4` representative MDS matrix. -/
noncomputable def repMDS4Count3 {F : Type*} [Field F] (r0 r1 : F × F × F) : ℕ :=
  Nat.card { r2 : F × F × F // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) }

/-- Cardinality characterization of `repMDS4Count3`. -/
theorem repMDS4Count3_eq_card {F : Type*} [Field F] (r0 r1 : F × F × F) :
    repMDS4Count3 r0 r1 =
      Nat.card { r2 : F × F × F // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } := by
  rw [repMDS4Count3]

/-- Number of valid `(r1, r2)` pairs completing `r0` to a `4 × 4` representative MDS matrix. -/
noncomputable def repMDS4Count23 {F : Type*} [Field F] (r0 : F × F × F) : ℕ :=
  Nat.card { p : (F × F × F) × (F × F × F) // IsMDSMatrix (repMatrix (rows3 r0 p.1 p.2)) }

/-- Cardinality characterization of `repMDS4Count23`. -/
theorem repMDS4Count23_eq_card {F : Type*} [Field F] (r0 : F × F × F) :
    repMDS4Count23 r0 =
      Nat.card { p : (F × F × F) × (F × F × F) // IsMDSMatrix (repMatrix (rows3 r0 p.1 p.2)) } := by
  rw [repMDS4Count23]

/-- Each of the five row-level generators `rowGen 0..4` (`g0, g1, g2, g3, g6`) preserves
`IsMDSMatrix (repMatrix (rows3 r0 r1 r2))` (when first entries are nonzero for `g3`). -/
theorem isMDSMatrix_repMatrix_rowGen_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    (k : Fin 5) (r0 r1 r2 : F × F × F)
    (h3 : k.1 = 3 → r0.1 ≠ 0 ∧ r1.1 ≠ 0 ∧ r2.1 ≠ 0) :
    IsMDSMatrix (repMatrix (rows3 (rowGen k r0) (rowGen k r1) (rowGen k r2))) ↔
      IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have heq : repMatrix (rows3 (rowGen 0 r0) (rowGen 0 r1) (rowGen 0 r2)) =
        (repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (1 : Fin 4) 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, Equiv.swap_apply_def, repMatrix_apply_eq, rows3, rowGen]
    rw [heq]
    constructor
    · intro h
      have h' := h.submatrix Function.injective_id (Equiv.swap (1 : Fin 4) 2).injective
      have hback : ((repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (1 : Fin 4) 2)).submatrix
          id (Equiv.swap (1 : Fin 4) 2) = repMatrix (rows3 r0 r1 r2) := by ext i j; simp
      rwa [hback] at h'
    · intro h
      exact h.submatrix Function.injective_id (Equiv.swap (1 : Fin 4) 2).injective
  · have heq : repMatrix (rows3 (rowGen 1 r0) (rowGen 1 r1) (rowGen 1 r2)) =
        (repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (2 : Fin 4) 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, Equiv.swap_apply_def, repMatrix_apply_eq, rows3, rowGen]
    rw [heq]
    constructor
    · intro h
      have h' := h.submatrix Function.injective_id (Equiv.swap (2 : Fin 4) 3).injective
      have hback : ((repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (2 : Fin 4) 3)).submatrix
          id (Equiv.swap (2 : Fin 4) 3) = repMatrix (rows3 r0 r1 r2) := by ext i j; simp
      rwa [hback] at h'
    · intro h
      exact h.submatrix Function.injective_id (Equiv.swap (2 : Fin 4) 3).injective
  · have heq : rows3 (rowGen 2 r0) (rowGen 2 r1) (rowGen 2 r2) =
        rows3 r0 r1 r2 + allOnesMatrix 3 F := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rows3, rowGen, allOnesMatrix_apply]
    rw [heq]
    exact isMDSMatrix_repMatrix_add_allOnes_iff _
  · obtain ⟨hr0, hr1, hr2⟩ := h3 rfl
    let d : Fin 4 → F := ![1, r0.1⁻¹, r1.1⁻¹, r2.1⁻¹]
    have hd : ∀ i, d i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp [d, inv_ne_zero hr0, inv_ne_zero hr1, inv_ne_zero hr2]
    have heq : repMatrix (rows3 (rowGen 3 r0) (rowGen 3 r1) (rowGen 3 r2)) =
        Matrix.diagonal d * ((repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (0 : Fin 4) 1)) *
          Matrix.diagonal (fun _ ↦ (1 : F)) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i <;> fin_cases j <;>
        simp [d, Matrix.submatrix_apply, Equiv.swap_apply_def, repMatrix_apply_eq, rows3, rowGen,
          inv_mul_cancel₀ hr0, inv_mul_cancel₀ hr1, inv_mul_cancel₀ hr2, mul_comm]
    rw [heq, isMDSMatrix_diagonal_mul_mul_diagonal_iff _ hd (fun _ ↦ one_ne_zero)]
    constructor
    · intro h
      have h' := h.submatrix Function.injective_id (Equiv.swap (0 : Fin 4) 1).injective
      have hback : ((repMatrix (rows3 r0 r1 r2)).submatrix id (Equiv.swap (0 : Fin 4) 1)).submatrix
          id (Equiv.swap (0 : Fin 4) 1) = repMatrix (rows3 r0 r1 r2) := by ext i j; simp
      rwa [hback] at h'
    · intro h
      exact h.submatrix Function.injective_id (Equiv.swap (0 : Fin 4) 1).injective
  · have heq : repMatrix (rows3 (rowGen 4 r0) (rowGen 4 r1) (rowGen 4 r2)) =
        (repMatrix (rows3 r0 r1 r2)).map (frobEquiv (F := F)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.map_apply, repMatrix_apply_eq, rows3, rowGen, frobEquiv_apply]
    rw [heq]
    exact isMDSMatrix_map_ringEquiv_iff (frobEquiv (F := F)) _

/-- Each row-level generator `rowGen k` (`k ∈ 0..4`) preserves `repMDS4Count23 r0` whenever
`r0.1 ≠ 0` (for `k = 3`). -/
theorem repMDS4Count23_rowGen {F : Type*} [Field F] [Finite F] [CharP F 2]
    (k : Fin 5) (r0 : F × F × F) (hk3 : k.1 = 3 → r0.1 ≠ 0) :
    repMDS4Count23 (rowGen k r0) = repMDS4Count23 r0 := by
  classical
  have hrow_bij : ∀ r : F × F × F,
      (k.1 = 3 → r.1 ≠ 0) →
      rowGen k (rowGen k r) = r ∨ k.1 = 4 := by
    intro r hr
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · left; rfl
    · left; rfl
    · left; simp [rowGen, add_assoc, CharTwo.add_self_eq_zero]
    · left
      have h0 : r.1 ≠ 0 := hr rfl
      simp [rowGen, inv_inv, mul_assoc, inv_mul_cancel₀ h0]
    · right; trivial
  have hnz_of_mds : ∀ {u v w : F × F × F}, IsMDSMatrix (repMatrix (rows3 u v w)) →
      u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ w.1 ≠ 0 := fun h ↦
    ⟨by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 1 1,
     by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 2 1,
     by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 3 1⟩
  by_cases hk4 : k.1 = 4
  · have hk_eq : k = 4 := Fin.ext hk4
    subst hk_eq
    let f := frobEquiv (F := F)
    let frow : F × F × F ≃ F × F × F :=
      Equiv.prodCongr f.toEquiv (Equiv.prodCongr f.toEquiv f.toEquiv)
    have hf_eq : ∀ r, frow r = rowGen 4 r := fun ⟨a, b, c⟩ ↦ by
      change (f a, f b, f c) = (a ^ 2, b ^ 2, c ^ 2)
      simp only [f, frobEquiv_apply]
    let e : { p : (F × F × F) × (F × F × F) // IsMDSMatrix (repMatrix (rows3 r0 p.1 p.2)) } ≃
        { p : (F × F × F) × (F × F × F) //
          IsMDSMatrix (repMatrix (rows3 (rowGen 4 r0) p.1 p.2)) } :=
      (Equiv.prodCongr frow frow).subtypeEquiv fun p ↦ by
        change IsMDSMatrix (repMatrix (rows3 r0 p.1 p.2)) ↔
          IsMDSMatrix (repMatrix (rows3 (rowGen 4 r0) (frow p.1) (frow p.2)))
        rw [hf_eq, hf_eq]
        exact (isMDSMatrix_repMatrix_rowGen_iff 4 r0 p.1 p.2 (by simp)).symm
    exact (Nat.card_congr e).symm
  · let e : { p : (F × F × F) × (F × F × F) // IsMDSMatrix (repMatrix (rows3 r0 p.1 p.2)) } ≃
        { p : (F × F × F) × (F × F × F) //
          IsMDSMatrix (repMatrix (rows3 (rowGen k r0) p.1 p.2)) } :=
      { toFun := fun ⟨⟨r1, r2⟩, h⟩ ↦
          have hnz := hnz_of_mds h
          ⟨(rowGen k r1, rowGen k r2),
            (isMDSMatrix_repMatrix_rowGen_iff k r0 r1 r2 (fun _ ↦ hnz)).mpr h⟩
        invFun := fun ⟨⟨r1, r2⟩, h⟩ ↦
          have hnz := hnz_of_mds h
          have hr0' : rowGen k (rowGen k r0) = r0 := (hrow_bij r0 hk3).resolve_right hk4
          ⟨(rowGen k r1, rowGen k r2),
            hr0' ▸ (isMDSMatrix_repMatrix_rowGen_iff k (rowGen k r0) r1 r2 (fun _ ↦ hnz)).mpr h⟩
        left_inv := fun ⟨⟨r1, r2⟩, h⟩ ↦ by
          have hnz := hnz_of_mds h
          apply Subtype.ext; apply Prod.ext
          · exact (hrow_bij r1 (fun _ ↦ hnz.2.1)).resolve_right hk4
          · exact (hrow_bij r2 (fun _ ↦ hnz.2.2)).resolve_right hk4
        right_inv := fun ⟨⟨r1, r2⟩, h⟩ ↦ by
          have hnz := hnz_of_mds h
          apply Subtype.ext; apply Prod.ext
          · exact (hrow_bij r1 (fun _ ↦ hnz.2.1)).resolve_right hk4
          · exact (hrow_bij r2 (fun _ ↦ hnz.2.2)).resolve_right hk4 }
    exact (Nat.card_congr e).symm

/-- Every one of the seven generators `pairGen 0..6` preserves `repMDS4Count3 (r0, r1)` whenever
all entries of `r0` and `r1.1` are nonzero. -/
theorem repMDS4Count3_pairGen {F : Type*} [Field F] [Finite F] [CharP F 2]
    (k : Fin 7) (r0 r1 : F × F × F)
    (hr0 : r0.1 ≠ 0 ∧ r0.2.1 ≠ 0 ∧ r0.2.2 ≠ 0) (hr1 : r1.1 ≠ 0) :
    repMDS4Count3 (pairGen k (r0, r1)).1 (pairGen k (r0, r1)).2 = repMDS4Count3 r0 r1 := by
  classical
  have hnz_w : ∀ {u v w : F × F × F}, IsMDSMatrix (repMatrix (rows3 u v w)) →
      u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ w.1 ≠ 0 := fun h ↦
    ⟨by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 1 1,
     by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 2 1,
     by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 3 1⟩
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · let e : { r2 // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } ≃
        { r2 // IsMDSMatrix (repMatrix (rows3 (rowGen 0 r0) (rowGen 0 r1) r2)) } :=
      { toFun := fun ⟨r2, h⟩ ↦
          ⟨rowGen 0 r2, (isMDSMatrix_repMatrix_rowGen_iff 0 _ _ _ (by simp)).mpr h⟩
        invFun := fun ⟨r2, h⟩ ↦
          ⟨rowGen 0 r2, (isMDSMatrix_repMatrix_rowGen_iff 0 _ _ _ (by simp)).mpr h⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr e).symm
  · let e : { r2 // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } ≃
        { r2 // IsMDSMatrix (repMatrix (rows3 (rowGen 1 r0) (rowGen 1 r1) r2)) } :=
      { toFun := fun ⟨r2, h⟩ ↦
          ⟨rowGen 1 r2, (isMDSMatrix_repMatrix_rowGen_iff 1 _ _ _ (by simp)).mpr h⟩
        invFun := fun ⟨r2, h⟩ ↦
          ⟨rowGen 1 r2, (isMDSMatrix_repMatrix_rowGen_iff 1 _ _ _ (by simp)).mpr h⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr e).symm
  · have hinv2 : ∀ r : F × F × F, rowGen 2 (rowGen 2 r) = r := fun r ↦ by
      simp [rowGen, add_assoc, CharTwo.add_self_eq_zero]
    let e : { r2 // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } ≃
        { r2 // IsMDSMatrix (repMatrix (rows3 (rowGen 2 r0) (rowGen 2 r1) r2)) } :=
      { toFun := fun ⟨r2, h⟩ ↦
          ⟨rowGen 2 r2, (isMDSMatrix_repMatrix_rowGen_iff 2 _ _ _ (by simp)).mpr h⟩
        invFun := fun ⟨r2, h⟩ ↦ ⟨rowGen 2 r2, by
          have h' := (isMDSMatrix_repMatrix_rowGen_iff 2 _ _ _ (by simp)).mpr h
          rwa [hinv2 r0, hinv2 r1] at h'⟩
        left_inv := fun ⟨r2, _⟩ ↦ Subtype.ext (hinv2 r2)
        right_inv := fun ⟨r2, _⟩ ↦ Subtype.ext (hinv2 r2) }
    exact (Nat.card_congr e).symm
  · have hinv3 : ∀ r : F × F × F, r.1 ≠ 0 → rowGen 3 (rowGen 3 r) = r := fun r hr ↦ by
      simp [rowGen, inv_inv, mul_assoc, inv_mul_cancel₀ hr]
    let e : { r2 // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } ≃
        { r2 // IsMDSMatrix (repMatrix (rows3 (rowGen 3 r0) (rowGen 3 r1) r2)) } :=
      { toFun := fun ⟨r2, h⟩ ↦
          have hnz := hnz_w h
          ⟨rowGen 3 r2, (isMDSMatrix_repMatrix_rowGen_iff 3 r0 r1 r2 (fun _ ↦ hnz)).mpr h⟩
        invFun := fun ⟨r2, h⟩ ↦
          have hnz := hnz_w h
          ⟨rowGen 3 r2, by
            have h' := (isMDSMatrix_repMatrix_rowGen_iff 3 _ _ _ (fun _ ↦ hnz)).mpr h
            rwa [hinv3 r0 hr0.1, hinv3 r1 hr1] at h'⟩
        left_inv := fun ⟨r2, h⟩ ↦ Subtype.ext (hinv3 r2 (hnz_w h).2.2)
        right_inv := fun ⟨r2, h⟩ ↦ Subtype.ext (hinv3 r2 (hnz_w h).2.2) }
    exact (Nat.card_congr e).symm
  · have hswap : ∀ r2 : F × F × F,
        IsMDSMatrix (repMatrix (rows3 r1 r0 r2)) ↔ IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) := by
      intro r2
      have heq : repMatrix (rows3 r1 r0 r2) =
          (repMatrix (rows3 r0 r1 r2)).submatrix (Equiv.swap (1 : Fin 4) 2) id := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.submatrix_apply, Equiv.swap_apply_def, repMatrix_apply_eq, rows3]
      rw [heq]
      constructor
      · intro h
        have h' := h.submatrix (Equiv.swap (1 : Fin 4) 2).injective Function.injective_id
        have hback : ((repMatrix (rows3 r0 r1 r2)).submatrix
            (Equiv.swap (1 : Fin 4) 2) id).submatrix
            (Equiv.swap (1 : Fin 4) 2) id = repMatrix (rows3 r0 r1 r2) := by ext i j; simp
        rwa [hback] at h'
      · intro h; exact h.submatrix (Equiv.swap (1 : Fin 4) 2).injective Function.injective_id
    exact Nat.card_congr (Equiv.subtypeEquivRight hswap)
  · let r0' : F × F × F := (r0.1⁻¹, r0.2.1⁻¹, r0.2.2⁻¹)
    let r1' : F × F × F := (r1.1 * r0.1⁻¹, r1.2.1 * r0.2.1⁻¹, r1.2.2 * r0.2.2⁻¹)
    let scale : F × F × F ≃ F × F × F :=
      { toFun := fun r ↦ (r.1 * r0.1⁻¹, r.2.1 * r0.2.1⁻¹, r.2.2 * r0.2.2⁻¹)
        invFun := fun r ↦ (r.1 * r0.1, r.2.1 * r0.2.1, r.2.2 * r0.2.2)
        left_inv := fun r ↦ by
          simp [inv_mul_cancel_right₀ hr0.1, inv_mul_cancel_right₀ hr0.2.1,
            inv_mul_cancel_right₀ hr0.2.2]
        right_inv := fun r ↦ by
          simp [mul_inv_cancel_right₀ hr0.1, mul_inv_cancel_right₀ hr0.2.1,
            mul_inv_cancel_right₀ hr0.2.2] }
    have hiff : ∀ r2 : F × F × F,
        IsMDSMatrix (repMatrix (rows3 r0' r1' (scale r2))) ↔
          IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) := by
      intro r2
      let d : Fin 4 → F := ![1, r0.1⁻¹, r0.2.1⁻¹, r0.2.2⁻¹]
      have hd : ∀ j, d j ≠ 0 := fun j ↦ by
        fin_cases j <;> simp [d, inv_ne_zero hr0.1, inv_ne_zero hr0.2.1, inv_ne_zero hr0.2.2]
      have heq : repMatrix (rows3 r0' r1' (scale r2)) =
          Matrix.diagonal (fun _ ↦ (1 : F)) *
            ((repMatrix (rows3 r0 r1 r2)).submatrix (Equiv.swap (0 : Fin 4) 1) id) *
            Matrix.diagonal d := by
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        fin_cases i <;> fin_cases j <;>
          simp [d, Matrix.submatrix_apply, Equiv.swap_apply_def, repMatrix_apply_eq, rows3,
            r0', r1', scale, mul_inv_cancel₀ hr0.1, mul_inv_cancel₀ hr0.2.1,
            mul_inv_cancel₀ hr0.2.2]
      rw [heq, isMDSMatrix_diagonal_mul_mul_diagonal_iff _ (fun _ ↦ one_ne_zero) hd]
      constructor
      · intro h
        have h' := h.submatrix (Equiv.swap (0 : Fin 4) 1).injective Function.injective_id
        have hback : ((repMatrix (rows3 r0 r1 r2)).submatrix
            (Equiv.swap (0 : Fin 4) 1) id).submatrix
            (Equiv.swap (0 : Fin 4) 1) id = repMatrix (rows3 r0 r1 r2) := by ext i j; simp
        rwa [hback] at h'
      · intro h; exact h.submatrix (Equiv.swap (0 : Fin 4) 1).injective Function.injective_id
    exact (Nat.card_congr (scale.subtypeEquiv fun r2 ↦ (hiff r2).symm)).symm
  · let f := frobEquiv (F := F)
    let frow : F × F × F ≃ F × F × F :=
      Equiv.prodCongr f.toEquiv (Equiv.prodCongr f.toEquiv f.toEquiv)
    have hf_eq : ∀ r, frow r = rowGen 4 r := fun ⟨a, b, c⟩ ↦ by
      change (f a, f b, f c) = (a ^ 2, b ^ 2, c ^ 2)
      simp only [f, frobEquiv_apply]
    let e : { r2 // IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) } ≃
        { r2 // IsMDSMatrix (repMatrix (rows3 (rowGen 4 r0) (rowGen 4 r1) r2)) } :=
      frow.subtypeEquiv fun r2 ↦ by
        rw [hf_eq]
        exact (isMDSMatrix_repMatrix_rowGen_iff 4 r0 r1 r2 (by simp)).symm
    exact (Nat.card_congr e).symm

/-- Splitting total `4 × 4` representative MDS count as a sum of `repMDS4Count23` over all rows
`r0`. -/
theorem card_repMDS_four_eq_sum_count23 {F : Type*} [Field F] [Fintype F] :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } =
      ∑ r0 : F × F × F, repMDS4Count23 r0 := by
  classical
  let e : { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } ≃
      { t : (F × F × F) × ((F × F × F) × (F × F × F)) //
        IsMDSMatrix (repMatrix (rows3 t.1 t.2.1 t.2.2)) } :=
    { toFun := fun ⟨M, hrep, hmds⟩ ↦
        let R : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ M i.succ j.succ
        have hMeq : M = repMatrix R := by
          ext i j
          cases i using Fin.cases with
          | zero => rw [hrep.zero_left, repMatrix_zero_left]
          | succ i' =>
            cases j using Fin.cases with
            | zero => rw [hrep.zero_right, repMatrix_zero_right]
            | succ j' => rw [repMatrix_succ_succ]; rfl
        have hrows :
            rows3 (R 0 0, R 0 1, R 0 2) (R 1 0, R 1 1, R 1 2) (R 2 0, R 2 1, R 2 2) = R :=
          rows3_eq_self R
        ⟨((R 0 0, R 0 1, R 0 2), ((R 1 0, R 1 1, R 1 2), (R 2 0, R 2 1, R 2 2))),
          by rw [hrows, ← hMeq]; exact hmds⟩
      invFun := fun ⟨⟨r0, r1, r2⟩, hmds⟩ ↦
        ⟨repMatrix (rows3 r0 r1 r2),
          (isRepMatrix_repMatrix_iff _).mpr hmds.satisfiesRepConditions.isMDS.hasAllNonzeroEntries,
          hmds⟩
      left_inv := fun ⟨M, hrep, _⟩ ↦ by
        apply Subtype.ext
        ext i j
        dsimp only
        cases i using Fin.cases with
        | zero => rw [repMatrix_zero_left, hrep.zero_left]
        | succ i' =>
          cases j using Fin.cases with
          | zero => rw [repMatrix_zero_right, hrep.zero_right]
          | succ j' =>
            rw [repMatrix_succ_succ]
            fin_cases i' <;> fin_cases j' <;> rfl
      right_inv := fun ⟨⟨r0, r1, r2⟩, _⟩ ↦ by
        apply Subtype.ext
        simp [repMatrix_succ_succ, rows3] }
  rw [Nat.card_congr e]
  simp only [repMDS4Count23, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
  · intro ⟨r0, p⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨r0, p⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
    exact ⟨(r0, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩

/-- Splitting `repMDS4Count23 r0` as a sum of `repMDS4Count3 r0 r1` over all rows `r1`. -/
theorem repMDS4Count23_eq_sum_count3 {F : Type*} [Field F] [Fintype F] (r0 : F × F × F) :
    repMDS4Count23 r0 = ∑ r1 : F × F × F, repMDS4Count3 r0 r1 := by
  classical
  simp only [repMDS4Count23, repMDS4Count3, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
  · intro ⟨r1, r2⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨r1, r2⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
    exact ⟨(r1, r2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩

/-- Elementwise inversion `(a, b, c) ↦ (a⁻¹, b⁻¹, c⁻¹)` preserves `repMDS4Count23` whenever all
entries of `r0` are nonzero. -/
theorem repMDS4Count23_inv {F : Type*} [Field F] [Finite F] [CharP F 2]
    (r0 : F × F × F) (hr0 : r0.1 ≠ 0 ∧ r0.2.1 ≠ 0 ∧ r0.2.2 ≠ 0) :
    repMDS4Count23 (r0.1⁻¹, r0.2.1⁻¹, r0.2.2⁻¹) = repMDS4Count23 r0 := by
  cases nonempty_fintype F
  rw [repMDS4Count23_eq_sum_count3, repMDS4Count23_eq_sum_count3]
  let scale : F × F × F ≃ F × F × F :=
    { toFun := fun r ↦ (r.1 * r0.1⁻¹, r.2.1 * r0.2.1⁻¹, r.2.2 * r0.2.2⁻¹)
      invFun := fun r ↦ (r.1 * r0.1, r.2.1 * r0.2.1, r.2.2 * r0.2.2)
      left_inv := fun r ↦ by
        simp [inv_mul_cancel_right₀ hr0.1, inv_mul_cancel_right₀ hr0.2.1,
          inv_mul_cancel_right₀ hr0.2.2]
      right_inv := fun r ↦ by
        simp [mul_inv_cancel_right₀ hr0.1, mul_inv_cancel_right₀ hr0.2.1,
          mul_inv_cancel_right₀ hr0.2.2] }
  symm
  refine Fintype.sum_equiv scale _ _ fun r1 ↦ ?_
  by_cases hr1 : r1.1 = 0
  · have h1 : repMDS4Count3 r0 r1 = 0 := by
      rw [repMDS4Count3_eq_card, Nat.card_eq_zero]
      exact Or.inl ⟨fun ⟨r2, h⟩ ↦
        (by simpa [repMatrix_apply_eq, rows3] using h.entry_ne_zero 2 1 : r1.1 ≠ 0) hr1⟩
    have h2 : repMDS4Count3 (r0.1⁻¹, r0.2.1⁻¹, r0.2.2⁻¹) (scale r1) = 0 := by
      rw [repMDS4Count3_eq_card, Nat.card_eq_zero]
      exact Or.inl ⟨fun ⟨r2, h⟩ ↦
        (by simpa [repMatrix_apply_eq, rows3, scale, hr1] using h.entry_ne_zero 2 1)⟩
    rw [h1, h2]
  · exact (repMDS4Count3_pairGen 5 r0 r1 hr0 hr1).symm

/-- Necessary condition for a single row `r` of a `4 × 4` representative MDS core. -/
@[expose] def ValidRow {F : Type*} [Field F] (r : F × F × F) : Prop :=
  r.1 ≠ 0 ∧ r.1 ≠ 1 ∧ r.2.1 ≠ 0 ∧ r.2.1 ≠ 1 ∧ r.2.2 ≠ 0 ∧ r.2.2 ≠ 1 ∧
  r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2

/-- Necessary condition for two rows `(r0, r1)` of a `4 × 4` representative MDS core over a field
of characteristic `2`. -/
@[expose] def ValidTwoRows {F : Type*} [Field F] (r0 r1 : F × F × F) : Prop :=
  ValidRow r0 ∧ ValidRow r1 ∧
  r0.1 ≠ r1.1 ∧ r0.2.1 ≠ r1.2.1 ∧ r0.2.2 ≠ r1.2.2 ∧
  r0.1 * r1.2.1 ≠ r0.2.1 * r1.1 ∧
  r0.1 * r1.2.2 ≠ r0.2.2 * r1.1 ∧
  r0.2.1 * r1.2.2 ≠ r0.2.2 * r1.2.1 ∧
  (r0.1 + 1) * (r1.2.1 + 1) ≠ (r0.2.1 + 1) * (r1.1 + 1) ∧
  (r0.1 + 1) * (r1.2.2 + 1) ≠ (r0.2.2 + 1) * (r1.1 + 1) ∧
  (r0.2.1 + 1) * (r1.2.2 + 1) ≠ (r0.2.2 + 1) * (r1.2.1 + 1) ∧
  r0.2.1 * r1.2.2 + r0.2.2 * r1.2.1 + r0.1 * r1.2.2 + r0.2.2 * r1.1 +
    r0.1 * r1.2.1 + r0.2.1 * r1.1 ≠ 0

/-- Exact characterization of `IsMDSMatrix (repMatrix (rows3 r0 r1 r2))` in characteristic `2` via
pairwise `ValidTwoRows` conditions plus the five `3 × 3` full-row determinants. -/
theorem isMDSMatrix_repMatrix_rows3_iff {F : Type*} [Field F] [CharP F 2]
    (r0 r1 r2 : F × F × F) :
    IsMDSMatrix (repMatrix (rows3 r0 r1 r2)) ↔
      ValidTwoRows r0 r1 ∧ ValidTwoRows r0 r2 ∧ ValidTwoRows r1 r2 ∧
      (replaceColOnes (rows3 r0 r1 r2) 0).det ≠ 0 ∧
      (replaceColOnes (rows3 r0 r1 r2) 1).det ≠ 0 ∧
      (replaceColOnes (rows3 r0 r1 r2) 2).det ≠ 0 ∧
      (rows3 r0 r1 r2).det ≠ 0 ∧
      (rows3 r0 r1 r2 - allOnesMatrix 3 F).det ≠ 0 := by
  let R := rows3 r0 r1 r2
  have hpair : ∀ (i₁ i₂ : Fin 3) (hi : i₁ < i₂),
      let a := match i₁.1 with | 0 => r0 | 1 => r1 | _ => r2
      let b := match i₂.1 with | 0 => r0 | 1 => r1 | _ => r2
      (a.1 * b.2.1 ≠ a.2.1 * b.1 ∧ a.1 * b.2.2 ≠ a.2.2 * b.1 ∧ a.2.1 * b.2.2 ≠ a.2.2 * b.2.1 ∧
        (a.1 + 1) * (b.2.1 + 1) ≠ (a.2.1 + 1) * (b.1 + 1) ∧
        (a.1 + 1) * (b.2.2 + 1) ≠ (a.2.2 + 1) * (b.1 + 1) ∧
        (a.2.1 + 1) * (b.2.2 + 1) ≠ (a.2.2 + 1) * (b.2.1 + 1) ∧
        a.2.1 * b.2.2 + a.2.2 * b.2.1 + a.1 * b.2.2 + a.2.2 * b.1 +
          a.1 * b.2.1 + a.2.1 * b.1 ≠ 0) ↔
      ((∀ j₁ j₂ : Fin 3, j₁ < j₂ → R i₁ j₁ * R i₂ j₂ - R i₁ j₂ * R i₂ j₁ ≠ 0) ∧
        (let i₃ : Fin 3 := ⟨3 - i₁.1 - i₂.1, by have : i₁.1 < i₂.1 := hi; omega⟩
         (replaceRowOnes R i₃).det ≠ 0 ∧
         (replaceRowColOnes R i₃ 0).det ≠ 0 ∧
         (replaceRowColOnes R i₃ 1).det ≠ 0 ∧
         (replaceRowColOnes R i₃ 2).det ≠ 0)) := by
    intro i₁ i₂ hi
    fin_cases i₁ <;> fin_cases i₂ <;> try exact absurd hi (by decide)
    · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hdet_r : (replaceRowOnes R 2).det =
          r0.2.1 * r1.2.2 + r0.2.2 * r1.2.1 + r0.1 * r1.2.2 + r0.2.2 * r1.1 +
            r0.1 * r1.2.1 + r0.2.1 * r1.1 := by
        rw [det_fin_three_char_two]; simp [R, rows3, replaceRowOnes_apply]; ring
      have hdet_0 : (replaceRowColOnes R 2 0).det =
          (r0.2.1 + 1) * (r1.2.2 + 1) + (r0.2.2 + 1) * (r1.2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_1 : (replaceRowColOnes R 2 1).det =
          (r0.1 + 1) * (r1.2.2 + 1) + (r0.2.2 + 1) * (r1.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_2 : (replaceRowColOnes R 2 2).det =
          (r0.1 + 1) * (r1.2.1 + 1) + (r0.2.1 + 1) * (r1.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          ↓reduceIte, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      rw [show (⟨3 - 0 - 1, _⟩ : Fin 3) = 2 from rfl, hdet_r, hdet_0, hdet_1, hdet_2]
      simp only [forall_fin_three_iff', sub_ne_zero, ne_eq, CharTwo.add_eq_zero, R, rows3,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor
      · rintro ⟨m01, m02, m12, c01, c02, c12, h123⟩
        refine ⟨⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ m01, fun _ ↦ m02⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ m12⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
            fun h ↦ absurd h (by decide)⟩⟩,
          h123, c12, c02, c01⟩
      · rintro ⟨⟨⟨_, m01, m02⟩, ⟨_, _, m12⟩, _⟩, h123, c12, c02, c01⟩
        exact ⟨m01 (by decide), m02 (by decide), m12 (by decide), c01, c02, c12, h123⟩
    · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hdet_r : (replaceRowOnes R 1).det =
          r0.2.1 * r2.2.2 + r0.2.2 * r2.2.1 + r0.1 * r2.2.2 + r0.2.2 * r2.1 +
            r0.1 * r2.2.1 + r0.2.1 * r2.1 := by
        rw [det_fin_three_char_two]; simp [R, rows3, replaceRowOnes_apply]; ring
      have hdet_0 : (replaceRowColOnes R 1 0).det =
          (r0.2.1 + 1) * (r2.2.2 + 1) + (r0.2.2 + 1) * (r2.2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, or_self, or_true,
          true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_1 : (replaceRowColOnes R 1 1).det =
          (r0.1 + 1) * (r2.2.2 + 1) + (r0.2.2 + 1) * (r2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero,
          Fin.val_two, ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_2 : (replaceRowColOnes R 1 2).det =
          (r0.1 + 1) * (r2.2.1 + 1) + (r0.2.1 + 1) * (r2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      rw [show (⟨3 - 0 - 2, _⟩ : Fin 3) = 1 from rfl, hdet_r, hdet_0, hdet_1, hdet_2]
      simp only [forall_fin_three_iff', sub_ne_zero, ne_eq, CharTwo.add_eq_zero, R, rows3,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor
      · rintro ⟨m01, m02, m12, c01, c02, c12, h123⟩
        refine ⟨⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ m01, fun _ ↦ m02⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ m12⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
            fun h ↦ absurd h (by decide)⟩⟩,
          h123, c12, c02, c01⟩
      · rintro ⟨⟨⟨_, m01, m02⟩, ⟨_, _, m12⟩, _⟩, h123, c12, c02, c01⟩
        exact ⟨m01 (by decide), m02 (by decide), m12 (by decide), c01, c02, c12, h123⟩
    · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hdet_r : (replaceRowOnes R 0).det =
          r1.2.1 * r2.2.2 + r1.2.2 * r2.2.1 + r1.1 * r2.2.2 + r1.2.2 * r2.1 +
            r1.1 * r2.2.1 + r1.2.1 * r2.1 := by
        rw [det_fin_three_char_two]; simp [R, rows3, replaceRowOnes_apply]
      have hdet_0 : (replaceRowColOnes R 0 0).det =
          (r1.2.1 + 1) * (r2.2.2 + 1) + (r1.2.2 + 1) * (r2.2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_one,
          Fin.val_two, ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_1 : (replaceRowColOnes R 0 1).det =
          (r1.1 + 1) * (r2.2.2 + 1) + (r1.2.2 + 1) * (r2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, or_self, or_true,
          true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      have hdet_2 : (replaceRowColOnes R 0 2).det =
          (r1.1 + 1) * (r2.2.1 + 1) + (r1.2.1 + 1) * (r2.1 + 1) := by
        rw [det_fin_three_char_two]
        simp only [R, rows3, replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
        exact eq_of_add_two_mul (-1) (by ring)
      rw [show (⟨3 - 1 - 2, _⟩ : Fin 3) = 0 from rfl, hdet_r, hdet_0, hdet_1, hdet_2]
      simp only [forall_fin_three_iff', sub_ne_zero, ne_eq, CharTwo.add_eq_zero, R, rows3,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor
      · rintro ⟨m01, m02, m12, c01, c02, c12, h123⟩
        refine ⟨⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ m01, fun _ ↦ m02⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ m12⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
            fun h ↦ absurd h (by decide)⟩⟩,
          h123, c12, c02, c01⟩
      · rintro ⟨⟨⟨_, m01, m02⟩, ⟨_, _, m12⟩, _⟩, h123, c12, c02, c01⟩
        exact ⟨m01 (by decide), m02 (by decide), m12 (by decide), c01, c02, c12, h123⟩
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  rw [isMDSMatrix_repMatrix_iff_four]
  have hmdsR_iff : IsMDSMatrix R ↔
      (∀ i j : Fin 3, R i j ≠ 0) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 3, i₁ < i₂ → j₁ < j₂ → R i₁ j₁ * R i₂ j₂ - R i₁ j₂ * R i₂ j₁ ≠ 0) ∧
      R.det ≠ 0 := by
    constructor
    · intro h
      refine ⟨fun i j ↦ h.entry_ne_zero i j, fun i₁ i₂ j₁ j₂ hi hj ↦ ?_, h.det_ne_zero⟩
      have h2 := h 2 ![i₁, i₂] ![j₁, j₂]
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt hi, ne_of_gt hi])
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt hj, ne_of_gt hj])
      rwa [Matrix.det_fin_two] at h2
    · rintro ⟨h1, h2, h3⟩ s f g hf hg
      have hsle : s ≤ 3 := by simpa using Fintype.card_le_of_injective f hf
      have hs03 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hs03 with rfl | rfl | rfl | rfl
      · simp
      · rw [Matrix.det_fin_one, Matrix.submatrix_apply]; exact h1 (f 0) (g 0)
      · rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply]
        have hf01 : f 0 ≠ f 1 := fun h ↦ by have := hf h; omega
        have hg01 : g 0 ≠ g 1 := fun h ↦ by have := hg h; omega
        rcases lt_or_gt_of_ne hf01 with hflt | hfgt <;>
          rcases lt_or_gt_of_ne hg01 with hglt | hggt
        · exact h2 _ _ _ _ hflt hglt
        · have := h2 _ _ _ _ hflt hggt; exact fun h ↦ this (by
            have := sub_eq_zero.mp h; rw [sub_eq_zero]; linear_combination -this)
        · have := h2 _ _ _ _ hfgt hglt; exact fun h ↦ this (by
            have := sub_eq_zero.mp h; rw [sub_eq_zero]; linear_combination -this)
        · have := h2 _ _ _ _ hfgt hggt; exact fun h ↦ this (by
            have := sub_eq_zero.mp h; rw [sub_eq_zero]; linear_combination this)
      · have hfbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
        have hgbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
        let ef := Equiv.ofBijective f hfbij
        let eg := Equiv.ofBijective g hgbij
        have hsub : (R.submatrix f g).det = Equiv.Perm.sign ef * Equiv.Perm.sign eg * R.det := by
          have h1' : R.submatrix f g = (R.submatrix ef id).submatrix id eg := by ext i j; rfl
          rw [h1', Matrix.det_permute', Matrix.det_permute]; ring
        rw [hsub]
        exact mul_ne_zero
          (mul_ne_zero
            (by rcases Int.units_eq_one_or (Equiv.Perm.sign ef) with h | h <;> simp [h])
            (by rcases Int.units_eq_one_or (Equiv.Perm.sign eg) with h | h <;> simp [h])) h3
  have hinj3 : ∀ f : Fin 3 → F, Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
    intro f; constructor
    · intro hf; exact ⟨fun h ↦ absurd (hf h) (by decide), fun h ↦ absurd (hf h) (by decide),
        fun h ↦ absurd (hf h) (by decide)⟩
    · rintro ⟨a, b, c⟩ x y hxy
      fin_cases x <;> fin_cases y <;>
        first | rfl | exact absurd hxy a | exact absurd hxy.symm a |
          exact absurd hxy b | exact absurd hxy.symm b |
          exact absurd hxy c | exact absurd hxy.symm c
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := hmdsR_iff.mp h.isMDS
    have h01' := h01.mpr ⟨fun j₁ j₂ hj ↦ h2 0 1 j₁ j₂ (by decide) hj,
      h.det_replaceRowOnes_ne_zero 2, h.det_replaceRowColOnes_ne_zero 2 0,
      h.det_replaceRowColOnes_ne_zero 2 1, h.det_replaceRowColOnes_ne_zero 2 2⟩
    have h02' := h02.mpr ⟨fun j₁ j₂ hj ↦ h2 0 2 j₁ j₂ (by decide) hj,
      h.det_replaceRowOnes_ne_zero 1, h.det_replaceRowColOnes_ne_zero 1 0,
      h.det_replaceRowColOnes_ne_zero 1 1, h.det_replaceRowColOnes_ne_zero 1 2⟩
    have h12' := h12.mpr ⟨fun j₁ j₂ hj ↦ h2 1 2 j₁ j₂ (by decide) hj,
      h.det_replaceRowOnes_ne_zero 0, h.det_replaceRowColOnes_ne_zero 0 0,
      h.det_replaceRowColOnes_ne_zero 0 1, h.det_replaceRowColOnes_ne_zero 0 2⟩
    have hri := fun i ↦ (hinj3 _).mp (h.row_injective i)
    have hci := fun j ↦ (hinj3 _).mp (h.col_injective j)
    have hr0v : ValidRow r0 :=
      ⟨h1 0 0, h.entry_ne_one 0 0, h1 0 1, h.entry_ne_one 0 1, h1 0 2, h.entry_ne_one 0 2,
        (hri 0).1, (hri 0).2.1, (hri 0).2.2⟩
    have hr1v : ValidRow r1 :=
      ⟨h1 1 0, h.entry_ne_one 1 0, h1 1 1, h.entry_ne_one 1 1, h1 1 2, h.entry_ne_one 1 2,
        (hri 1).1, (hri 1).2.1, (hri 1).2.2⟩
    have hr2v : ValidRow r2 :=
      ⟨h1 2 0, h.entry_ne_one 2 0, h1 2 1, h.entry_ne_one 2 1, h1 2 2, h.entry_ne_one 2 2,
        (hri 2).1, (hri 2).2.1, (hri 2).2.2⟩
    exact ⟨⟨hr0v, hr1v, (hci 0).1, (hci 1).1, (hci 2).1, h01'⟩,
      ⟨hr0v, hr2v, (hci 0).2.1, (hci 1).2.1, (hci 2).2.1, h02'⟩,
      ⟨hr1v, hr2v, (hci 0).2.2, (hci 1).2.2, (hci 2).2.2, h12'⟩,
      h.det_replaceColOnes_ne_zero 0, h.det_replaceColOnes_ne_zero 1,
      h.det_replaceColOnes_ne_zero 2, h3, h.det_sub_allOnes_ne_zero⟩
  · rintro ⟨hv01, hv02, hv12, hc0, hc1, hc2, hdetR, hdetRU⟩
    have h01' := h01.mp hv01.2.2.2.2.2
    have h02' := h02.mp hv02.2.2.2.2.2
    have h12' := h12.mp hv12.2.2.2.2.2
    refine
      { isMDS := hmdsR_iff.mpr ⟨fun i j ↦ ?_, fun i₁ i₂ j₁ j₂ hi hj ↦ ?_, hdetR⟩
        det_replaceRowOnes_ne_zero := fun i ↦ by
          fin_cases i
          · exact h12'.2.1
          · exact h02'.2.1
          · exact h01'.2.1
        det_replaceColOnes_ne_zero := fun j ↦ by
          fin_cases j <;> assumption
        det_replaceRowColOnes_ne_zero := fun i j ↦ by
          fin_cases i <;> fin_cases j
          · exact h12'.2.2.1
          · exact h12'.2.2.2.1
          · exact h12'.2.2.2.2
          · exact h02'.2.2.1
          · exact h02'.2.2.2.1
          · exact h02'.2.2.2.2
          · exact h01'.2.2.1
          · exact h01'.2.2.2.1
          · exact h01'.2.2.2.2
        entry_ne_one := fun i j ↦ by
          fin_cases i <;> fin_cases j
          · exact hv01.1.2.1
          · exact hv01.1.2.2.2.1
          · exact hv01.1.2.2.2.2.2.1
          · exact hv01.2.1.2.1
          · exact hv01.2.1.2.2.2.1
          · exact hv01.2.1.2.2.2.2.2.1
          · exact hv02.2.1.2.1
          · exact hv02.2.1.2.2.2.1
          · exact hv02.2.1.2.2.2.2.2.1
        row_injective := fun i ↦ (hinj3 _).mpr (by
          fin_cases i
          · exact ⟨hv01.1.2.2.2.2.2.2.1, hv01.1.2.2.2.2.2.2.2.1, hv01.1.2.2.2.2.2.2.2.2⟩
          · exact ⟨hv01.2.1.2.2.2.2.2.2.1, hv01.2.1.2.2.2.2.2.2.2.1, hv01.2.1.2.2.2.2.2.2.2.2⟩
          · exact ⟨hv02.2.1.2.2.2.2.2.2.1, hv02.2.1.2.2.2.2.2.2.2.1, hv02.2.1.2.2.2.2.2.2.2.2⟩)
        col_injective := fun j ↦ (hinj3 _).mpr (by
          fin_cases j
          · exact ⟨hv01.2.2.1, hv02.2.2.1, hv12.2.2.1⟩
          · exact ⟨hv01.2.2.2.1, hv02.2.2.2.1, hv12.2.2.2.1⟩
          · exact ⟨hv01.2.2.2.2.1, hv02.2.2.2.2.1, hv12.2.2.2.2.1⟩)
        det_sub_allOnes_ne_zero := hdetRU }
    · fin_cases i <;> fin_cases j
      · exact hv01.1.1
      · exact hv01.1.2.2.1
      · exact hv01.1.2.2.2.2.1
      · exact hv01.2.1.1
      · exact hv01.2.1.2.2.1
      · exact hv01.2.1.2.2.2.2.1
      · exact hv02.2.1.1
      · exact hv02.2.1.2.2.1
      · exact hv02.2.1.2.2.2.2.1
    · fin_cases i₁ <;> fin_cases i₂ <;> try exact absurd hi (by decide)
      · exact h01'.1 j₁ j₂ hj
      · exact h02'.1 j₁ j₂ hj
      · exact h12'.1 j₁ j₂ hj

end RepMDS4Symmetries

/-! ### Table 1 for $\mathbb{F}_{2^3}$ (`card = 8`: `720` and `7^7 × 720`) -/

section Table1GF8

private def e8Ne (a b : E8) : Bool := !E8.beq a b

private lemma e8Ne_eq_true_iff (a b : E8) : e8Ne a b = true ↔ a ≠ b := by
  rw [e8Ne, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (E8.beq_eq_true_iff a b)

private def e8RowToGF8 (r : E8 × E8 × E8) : GF8 × GF8 × GF8 :=
  (r.1.toGF8, r.2.1.toGF8, r.2.2.toGF8)

private def e8RowBeq (u v : E8 × E8 × E8) : Bool :=
  E8.beq u.1 v.1 && E8.beq u.2.1 v.2.1 && E8.beq u.2.2 v.2.2

private lemma e8RowBeq_eq_true_iff (u v : E8 × E8 × E8) : e8RowBeq u v = true ↔ u = v := by
  rcases u with ⟨a, b, c⟩; rcases v with ⟨x, y, z⟩
  simp [e8RowBeq, E8.beq_eq_true_iff, and_assoc]

private def e8RowGen (k : Fin 5) (r : E8 × E8 × E8) : E8 × E8 × E8 :=
  match k.1 with
  | 0 => (r.2.1, r.1, r.2.2)
  | 1 => (r.1, r.2.2, r.2.1)
  | 2 => (E8.add r.1 .e1, E8.add r.2.1 .e1, E8.add r.2.2 .e1)
  | 3 => (E8.inv r.1, E8.mul r.2.1 (E8.inv r.1), E8.mul r.2.2 (E8.inv r.1))
  | _ => (E8.sq r.1, E8.sq r.2.1, E8.sq r.2.2)

private lemma e8RowToGF8_rowGen (k : Fin 5) (r : E8 × E8 × E8) :
    e8RowToGF8 (e8RowGen k r) = rowGen k (e8RowToGF8 r) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [e8RowToGF8, e8RowGen, rowGen, E8.toGF8_add, E8.toGF8_mul, E8.toGF8_inv,
      E8.toGF8_sq, E8.toGF8_e1]

private def e8ValidRowB (r : E8 × E8 × E8) : Bool :=
  e8Ne r.1 .e0 && e8Ne r.1 .e1 && e8Ne r.2.1 .e0 && e8Ne r.2.1 .e1 &&
  e8Ne r.2.2 .e0 && e8Ne r.2.2 .e1 &&
  e8Ne r.1 r.2.1 && e8Ne r.1 r.2.2 && e8Ne r.2.1 r.2.2

private lemma e8ValidRowB_eq_true_iff (r : E8 × E8 × E8) :
    e8ValidRowB r = true ↔ ValidRow (e8RowToGF8 r) := by
  simp only [e8ValidRowB, ValidRow, e8RowToGF8, Bool.and_eq_true, e8Ne_eq_true_iff, and_assoc]
  have h0 : ∀ x : E8, x ≠ .e0 ↔ x.toGF8 ≠ 0 := fun x ↦ by
    rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne_iff.symm
  have h1 : ∀ x : E8, x ≠ .e1 ↔ x.toGF8 ≠ 1 := fun x ↦ by
    rw [← E8.toGF8_e1]; exact E8.toGF8_injective.ne_iff.symm
  have hne : ∀ x y : E8, x ≠ y ↔ x.toGF8 ≠ y.toGF8 := fun x y ↦ E8.toGF8_injective.ne_iff.symm
  simp only [h0, h1, hne]

private def e8ValidTwoB (r0 r1 : E8 × E8 × E8) : Bool :=
  e8ValidRowB r0 && e8ValidRowB r1 &&
  e8Ne r0.1 r1.1 && e8Ne r0.2.1 r1.2.1 && e8Ne r0.2.2 r1.2.2 &&
  e8Ne (E8.mul r0.1 r1.2.1) (E8.mul r0.2.1 r1.1) &&
  e8Ne (E8.mul r0.1 r1.2.2) (E8.mul r0.2.2 r1.1) &&
  e8Ne (E8.mul r0.2.1 r1.2.2) (E8.mul r0.2.2 r1.2.1) &&
  e8Ne (E8.mul (E8.add r0.1 .e1) (E8.add r1.2.1 .e1))
    (E8.mul (E8.add r0.2.1 .e1) (E8.add r1.1 .e1)) &&
  e8Ne (E8.mul (E8.add r0.1 .e1) (E8.add r1.2.2 .e1))
    (E8.mul (E8.add r0.2.2 .e1) (E8.add r1.1 .e1)) &&
  e8Ne (E8.mul (E8.add r0.2.1 .e1) (E8.add r1.2.2 .e1))
    (E8.mul (E8.add r0.2.2 .e1) (E8.add r1.2.1 .e1)) &&
  e8Ne (E8.add (E8.add (E8.add (E8.add (E8.add (E8.mul r0.2.1 r1.2.2) (E8.mul r0.2.2 r1.2.1))
    (E8.mul r0.1 r1.2.2)) (E8.mul r0.2.2 r1.1)) (E8.mul r0.1 r1.2.1)) (E8.mul r0.2.1 r1.1)) .e0

private lemma e8ValidTwoB_eq_true_iff (r0 r1 : E8 × E8 × E8) :
    e8ValidTwoB r0 r1 = true ↔ ValidTwoRows (e8RowToGF8 r0) (e8RowToGF8 r1) := by
  simp only [e8ValidTwoB, ValidTwoRows, Bool.and_eq_true, e8ValidRowB_eq_true_iff,
    e8Ne_eq_true_iff, and_assoc]
  have h0 : ∀ x : E8, x ≠ .e0 ↔ x.toGF8 ≠ 0 := fun x ↦ by
    rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne_iff.symm
  have hne : ∀ x y : E8, x ≠ y ↔ x.toGF8 ≠ y.toGF8 := fun x y ↦ E8.toGF8_injective.ne_iff.symm
  simp only [h0, hne, E8.toGF8_add, E8.toGF8_mul, E8.toGF8_e1, e8RowToGF8]

private def e8Det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : E8) : E8 :=
  E8.add (E8.add
    (E8.mul a1 (E8.add (E8.mul b2 c3) (E8.mul b3 c2)))
    (E8.mul a2 (E8.add (E8.mul b1 c3) (E8.mul b3 c1))))
    (E8.mul a3 (E8.add (E8.mul b1 c2) (E8.mul b2 c1)))

private lemma e8Det3_toGF8 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : E8) :
    (e8Det3 a1 a2 a3 b1 b2 b3 c1 c2 c3).toGF8 =
      a1.toGF8 * (b2.toGF8 * c3.toGF8 + b3.toGF8 * c2.toGF8) +
      a2.toGF8 * (b1.toGF8 * c3.toGF8 + b3.toGF8 * c1.toGF8) +
      a3.toGF8 * (b1.toGF8 * c2.toGF8 + b2.toGF8 * c1.toGF8) := by
  simp [e8Det3, E8.toGF8_add, E8.toGF8_mul]

private def e8Check3 (r0 r1 r2 : E8 × E8 × E8) : Bool :=
  e8ValidTwoB r0 r1 && e8ValidTwoB r0 r2 && e8ValidTwoB r1 r2 &&
  e8Ne (e8Det3 .e1 r0.2.1 r0.2.2 .e1 r1.2.1 r1.2.2 .e1 r2.2.1 r2.2.2) .e0 &&
  e8Ne (e8Det3 r0.1 .e1 r0.2.2 r1.1 .e1 r1.2.2 r2.1 .e1 r2.2.2) .e0 &&
  e8Ne (e8Det3 r0.1 r0.2.1 .e1 r1.1 r1.2.1 .e1 r2.1 r2.2.1 .e1) .e0 &&
  e8Ne (e8Det3 r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2) .e0 &&
  e8Ne (e8Det3 (E8.add r0.1 .e1) (E8.add r0.2.1 .e1) (E8.add r0.2.2 .e1)
    (E8.add r1.1 .e1) (E8.add r1.2.1 .e1) (E8.add r1.2.2 .e1)
    (E8.add r2.1 .e1) (E8.add r2.2.1 .e1) (E8.add r2.2.2 .e1)) .e0

private lemma e8Check3_eq_true_iff (r0 r1 r2 : E8 × E8 × E8) :
    e8Check3 r0 r1 r2 = true ↔
      IsMDSMatrix (repMatrix (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2))) := by
  rw [isMDSMatrix_repMatrix_rows3_iff]
  have h0 : ∀ x : E8, x ≠ .e0 ↔ x.toGF8 ≠ 0 := fun x ↦ by
    rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne_iff.symm
  have hdet0 : (replaceColOnes (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2)) 0).det =
      (e8Det3 .e1 r0.2.1 r0.2.2 .e1 r1.2.1 r1.2.2 .e1 r2.2.1 r2.2.2).toGF8 := by
    rw [det_fin_three_char_two, e8Det3_toGF8]
    simp [rows3, e8RowToGF8, replaceColOnes_apply, E8.toGF8_e1]; ring
  have hdet1 : (replaceColOnes (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2)) 1).det =
      (e8Det3 r0.1 .e1 r0.2.2 r1.1 .e1 r1.2.2 r2.1 .e1 r2.2.2).toGF8 := by
    rw [det_fin_three_char_two, e8Det3_toGF8]
    simp [rows3, e8RowToGF8, replaceColOnes_apply, E8.toGF8_e1]; ring
  have hdet2 : (replaceColOnes (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2)) 2).det =
      (e8Det3 r0.1 r0.2.1 .e1 r1.1 r1.2.1 .e1 r2.1 r2.2.1 .e1).toGF8 := by
    rw [det_fin_three_char_two, e8Det3_toGF8]
    simp [rows3, e8RowToGF8, replaceColOnes_apply, E8.toGF8_e1]; ring
  have hdetR : (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2)).det =
      (e8Det3 r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2).toGF8 := by
    rw [det_fin_three_char_two, e8Det3_toGF8]
    simp [rows3, e8RowToGF8]; ring
  have hdetRU :
      (rows3 (e8RowToGF8 r0) (e8RowToGF8 r1) (e8RowToGF8 r2) - allOnesMatrix 3 GF8).det =
      (e8Det3 (E8.add r0.1 .e1) (E8.add r0.2.1 .e1) (E8.add r0.2.2 .e1)
        (E8.add r1.1 .e1) (E8.add r1.2.1 .e1) (E8.add r1.2.2 .e1)
        (E8.add r2.1 .e1) (E8.add r2.2.1 .e1) (E8.add r2.2.2 .e1)).toGF8 := by
    rw [det_fin_three_char_two, e8Det3_toGF8]
    simp [rows3, e8RowToGF8, allOnesMatrix_apply, CharTwo.sub_eq_add, E8.toGF8_add, E8.toGF8_e1]
    ring
  rw [hdet0, hdet1, hdet2, hdetR, hdetRU]
  simp only [e8Check3, Bool.and_eq_true, e8ValidTwoB_eq_true_iff, e8Ne_eq_true_iff, h0, and_assoc]

private def e8Nz01 : List E8 := [.e2, .e3, .e4, .e5, .e6, .e7]

private def e8ValidRowsFor (a : E8) : List (E8 × E8 × E8) :=
  e8Nz01.flatMap fun b ↦
    if E8.beq b a then [] else
    e8Nz01.filterMap fun c ↦ if E8.beq c a || E8.beq c b then none else some (a, b, c)

private def e8ValidRows : List (E8 × E8 × E8) :=
  e8Nz01.flatMap e8ValidRowsFor

private def e8BaseRow : E8 × E8 × E8 := (.e2, .e3, .e4)

private def e8BaseR2s : List (E8 × E8 × E8) :=
  e8ValidRows.filter (e8ValidTwoB e8BaseRow)

private lemma e8_base_count23_fast :
    (e8BaseR2s.map fun r1 ↦ (e8BaseR2s.filter fun r2 ↦ e8Check3 e8BaseRow r1 r2).length).sum =
      6 := rfl

private def e8RowKey (u : E8 × E8 × E8) : ℕ :=
  u.1.toNat * 64 + u.2.1.toNat * 8 + u.2.2.toNat

private def e8Sort3 (u : E8 × E8 × E8) : E8 × E8 × E8 :=
  let u1 := if E8.blt u.2.1 u.1 then e8RowGen 0 u else u
  let u2 := if E8.blt u1.2.2 u1.2.1 then e8RowGen 1 u1 else u1
  if E8.blt u2.2.1 u2.1 then e8RowGen 0 u2 else u2

private def e8StepOnce (u : E8 × E8 × E8) : E8 × E8 × E8 :=
  let u0 := e8Sort3 u
  let c1 := e8Sort3 (e8RowGen 2 u0)
  let c2 := e8Sort3 (e8RowGen 3 u0)
  let c3 := e8Sort3 (e8RowGen 3 (e8RowGen 0 u0))
  let c4 := e8Sort3 (e8RowGen 3 (e8RowGen 0 (e8RowGen 1 u0)))
  let c5 := e8Sort3 (e8RowGen 4 u0)
  [c1, c2, c3, c4, c5].foldl (fun best v ↦ if e8RowKey v < e8RowKey best then v else best) u0

private def e8StepToBase (r : E8 × E8 × E8) : E8 × E8 × E8 :=
  let u1 := e8StepOnce (e8StepOnce (e8StepOnce r))
  let u2 := if e8RowBeq u1 (.e2, .e4, .e7) then e8StepOnce (e8RowGen 2 u1) else u1
  if e8RowBeq u2 (.e2, .e3, .e6) then e8StepOnce (e8RowGen 4 u2) else u2

private lemma repMDS4Count23_e8StepToBase (r : E8 × E8 × E8) (hr : ValidRow (e8RowToGF8 r)) :
    repMDS4Count23 (e8RowToGF8 (e8StepToBase r)) = repMDS4Count23 (e8RowToGF8 r) := by
  have hvalid_gen : ∀ (k : Fin 5) (u : E8 × E8 × E8),
      ValidRow (e8RowToGF8 u) → ValidRow (e8RowToGF8 (e8RowGen k u)) := by
    intro k u hu
    rw [e8RowToGF8_rowGen]
    rcases hu with ⟨h10, h11, h20, h21, h30, h31, h12, h13, h23⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨h20, h21, h10, h11, h30, h31, h12.symm, h23, h13⟩
    · exact ⟨h10, h11, h30, h31, h20, h21, h13, h12, h23.symm⟩
    · dsimp only [rowGen]
      refine ⟨fun h ↦ h11 (CharTwo.add_eq_zero.mp h), fun h ↦ h10 (by simpa using h),
        fun h ↦ h21 (CharTwo.add_eq_zero.mp h), fun h ↦ h20 (by simpa using h),
        fun h ↦ h31 (CharTwo.add_eq_zero.mp h), fun h ↦ h30 (by simpa using h),
        fun h ↦ h12 (add_right_cancel h), fun h ↦ h13 (add_right_cancel h),
        fun h ↦ h23 (add_right_cancel h)⟩
    · dsimp only [rowGen]
      refine ⟨inv_ne_zero h10, fun h ↦ h11 (by simpa using congrArg Inv.inv h),
        mul_ne_zero h20 (inv_ne_zero h10),
        fun h ↦ h12 ((mul_inv_eq_one₀ h10).mp h).symm,
        mul_ne_zero h30 (inv_ne_zero h10),
        fun h ↦ h13 ((mul_inv_eq_one₀ h10).mp h).symm,
        fun h ↦ h21 (mul_right_cancel₀ (inv_ne_zero h10) (by simpa using h)).symm,
        fun h ↦ h31 (mul_right_cancel₀ (inv_ne_zero h10) (by simpa using h)).symm,
        fun h ↦ h23 (mul_right_cancel₀ (inv_ne_zero h10) h)⟩
    · dsimp only [rowGen]
      have hsq : ∀ x y : GF8, x ^ 2 = y ^ 2 → x = y := fun x y h ↦
        (frobEquiv (F := GF8)).injective (by simpa only [frobEquiv_apply] using h)
      refine ⟨pow_ne_zero 2 h10, fun h ↦ h11 (hsq _ _ (by simpa using h)),
        pow_ne_zero 2 h20, fun h ↦ h21 (hsq _ _ (by simpa using h)),
        pow_ne_zero 2 h30, fun h ↦ h31 (hsq _ _ (by simpa using h)),
        fun h ↦ h12 (hsq _ _ h), fun h ↦ h13 (hsq _ _ h), fun h ↦ h23 (hsq _ _ h)⟩
  have hcnt_gen : ∀ (k : Fin 5) (u : E8 × E8 × E8), ValidRow (e8RowToGF8 u) →
      repMDS4Count23 (e8RowToGF8 (e8RowGen k u)) = repMDS4Count23 (e8RowToGF8 u) := by
    intro k u hu
    rw [e8RowToGF8_rowGen]
    exact repMDS4Count23_rowGen k (e8RowToGF8 u) fun _ ↦ hu.1
  have hsort : ∀ u, ValidRow (e8RowToGF8 u) →
      ValidRow (e8RowToGF8 (e8Sort3 u)) ∧
        repMDS4Count23 (e8RowToGF8 (e8Sort3 u)) = repMDS4Count23 (e8RowToGF8 u) := by
    intro u hu
    dsimp only [e8Sort3]
    set u1 := if E8.blt u.2.1 u.1 then e8RowGen 0 u else u
    have h1 : ValidRow (e8RowToGF8 u1) ∧
        repMDS4Count23 (e8RowToGF8 u1) = repMDS4Count23 (e8RowToGF8 u) := by
      dsimp only [u1]; split_ifs
      · exact ⟨hvalid_gen 0 u hu, hcnt_gen 0 u hu⟩
      · exact ⟨hu, rfl⟩
    set u2 := if E8.blt u1.2.2 u1.2.1 then e8RowGen 1 u1 else u1
    have h2 : ValidRow (e8RowToGF8 u2) ∧
        repMDS4Count23 (e8RowToGF8 u2) = repMDS4Count23 (e8RowToGF8 u) := by
      dsimp only [u2]; split_ifs
      · exact ⟨hvalid_gen 1 u1 h1.1, (hcnt_gen 1 u1 h1.1).trans h1.2⟩
      · exact h1
    change ValidRow (e8RowToGF8 (if E8.blt u2.2.1 u2.1 then e8RowGen 0 u2 else u2)) ∧
      repMDS4Count23 (e8RowToGF8 (if E8.blt u2.2.1 u2.1 then e8RowGen 0 u2 else u2)) =
        repMDS4Count23 (e8RowToGF8 u)
    split_ifs
    · exact ⟨hvalid_gen 0 u2 h2.1, (hcnt_gen 0 u2 h2.1).trans h2.2⟩
    · exact h2
  have hstep : ∀ u, ValidRow (e8RowToGF8 u) →
      ValidRow (e8RowToGF8 (e8StepOnce u)) ∧
        repMDS4Count23 (e8RowToGF8 (e8StepOnce u)) = repMDS4Count23 (e8RowToGF8 u) := by
    intro u hu
    unfold e8StepOnce
    have hu0 := hsort u hu
    set u0 := e8Sort3 u
    have hc1 := hsort (e8RowGen 2 u0) (hvalid_gen 2 u0 hu0.1)
    have hc1e := hc1.2.trans ((hcnt_gen 2 u0 hu0.1).trans hu0.2)
    have hc2 := hsort (e8RowGen 3 u0) (hvalid_gen 3 u0 hu0.1)
    have hc2e := hc2.2.trans ((hcnt_gen 3 u0 hu0.1).trans hu0.2)
    have hu00 := hvalid_gen 0 u0 hu0.1
    have hc3 := hsort (e8RowGen 3 (e8RowGen 0 u0)) (hvalid_gen 3 _ hu00)
    have hc3e := hc3.2.trans ((hcnt_gen 3 _ hu00).trans ((hcnt_gen 0 u0 hu0.1).trans hu0.2))
    have hu01a := hvalid_gen 1 u0 hu0.1
    have hu01 := hvalid_gen 0 (e8RowGen 1 u0) hu01a
    have hc4 := hsort (e8RowGen 3 (e8RowGen 0 (e8RowGen 1 u0))) (hvalid_gen 3 _ hu01)
    have hc4e := hc4.2.trans ((hcnt_gen 3 _ hu01).trans
      ((hcnt_gen 0 _ hu01a).trans ((hcnt_gen 1 u0 hu0.1).trans hu0.2)))
    have hc5 := hsort (e8RowGen 4 u0) (hvalid_gen 4 u0 hu0.1)
    have hc5e := hc5.2.trans ((hcnt_gen 4 u0 hu0.1).trans hu0.2)
    have hfold : ∀ (l : List (E8 × E8 × E8)) (b : E8 × E8 × E8),
        (ValidRow (e8RowToGF8 b) ∧ repMDS4Count23 (e8RowToGF8 b) = repMDS4Count23 (e8RowToGF8 u)) →
        (∀ v ∈ l, ValidRow (e8RowToGF8 v) ∧
          repMDS4Count23 (e8RowToGF8 v) = repMDS4Count23 (e8RowToGF8 u)) →
        let res := l.foldl (fun best v ↦ if e8RowKey v < e8RowKey best then v else best) b
        ValidRow (e8RowToGF8 res) ∧
          repMDS4Count23 (e8RowToGF8 res) = repMDS4Count23 (e8RowToGF8 u) := by
      intro l; induction l with
      | nil => intro b hb _; exact hb
      | cons v vs ih =>
        intro b hb hl
        simp only [List.foldl_cons]
        split_ifs
        · exact ih v (hl v List.mem_cons_self) fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
        · exact ih b hb fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
    refine hfold _ u0 hu0 fun v hv ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc1.1, hc1e⟩
    · exact ⟨hc2.1, hc2e⟩
    · exact ⟨hc3.1, hc3e⟩
    · exact ⟨hc4.1, hc4e⟩
    · exact ⟨hc5.1, hc5e⟩
  have h1 := hstep r hr
  have h2 := hstep (e8StepOnce r) h1.1
  have h3 := hstep (e8StepOnce (e8StepOnce r)) h2.1
  dsimp only [e8StepToBase]
  set u1 := e8StepOnce (e8StepOnce (e8StepOnce r))
  have hu1 : ValidRow (e8RowToGF8 u1) ∧
      repMDS4Count23 (e8RowToGF8 u1) = repMDS4Count23 (e8RowToGF8 r) :=
    ⟨h3.1, h3.2.trans (h2.2.trans h1.2)⟩
  set u2 := if e8RowBeq u1 (.e2, .e4, .e7) then e8StepOnce (e8RowGen 2 u1) else u1
  have hu2 : ValidRow (e8RowToGF8 u2) ∧
      repMDS4Count23 (e8RowToGF8 u2) = repMDS4Count23 (e8RowToGF8 r) := by
    dsimp only [u2]; split_ifs
    · have ha := hstep (e8RowGen 2 u1) (hvalid_gen 2 u1 hu1.1)
      exact ⟨ha.1, ha.2.trans ((hcnt_gen 2 u1 hu1.1).trans hu1.2)⟩
    · exact hu1
  change repMDS4Count23 (e8RowToGF8
    (if e8RowBeq u2 (.e2, .e3, .e6) then e8StepOnce (e8RowGen 4 u2) else u2)) = _
  split_ifs
  · have hb := hstep (e8RowGen 4 u2) (hvalid_gen 4 u2 hu2.1)
    exact hb.2.trans ((hcnt_gen 4 u2 hu2.1).trans hu2.2)
  · exact hu2.2

private lemma e8ValidRowsFor_step_e2 :
    (e8ValidRowsFor .e2).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl
private lemma e8ValidRowsFor_step_e3 :
    (e8ValidRowsFor .e3).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl
private lemma e8ValidRowsFor_step_e4 :
    (e8ValidRowsFor .e4).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl
private lemma e8ValidRowsFor_step_e5 :
    (e8ValidRowsFor .e5).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl
private lemma e8ValidRowsFor_step_e6 :
    (e8ValidRowsFor .e6).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl
private lemma e8ValidRowsFor_step_e7 :
    (e8ValidRowsFor .e7).all (fun r ↦ e8RowBeq (e8StepToBase r) e8BaseRow) = true := rfl

private lemma e8ValidRows_all_stepToBase :
    ∀ r ∈ e8ValidRows, e8RowBeq (e8StepToBase r) e8BaseRow = true := by
  intro r hr
  rw [e8ValidRows, List.mem_flatMap] at hr
  rcases hr with ⟨a, ha, hra⟩
  simp only [e8Nz01, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e2 r hra
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e3 r hra
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e4 r hra
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e5 r hra
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e6 r hra
  · exact List.all_eq_true.mp e8ValidRowsFor_step_e7 r hra

private lemma e8ValidRows_length : e8ValidRows.length = 120 := rfl

private lemma e8ValidRows_nodup : e8ValidRows.Nodup := by decide

private lemma mem_e8ValidRows_of_valid (r : E8 × E8 × E8) (hr : ValidRow (e8RowToGF8 r)) :
    r ∈ e8ValidRows := by
  have hmem_nn : ∀ x : E8, x.toGF8 ≠ 0 → x.toGF8 ≠ 1 → x ∈ e8Nz01 := fun x hx0 hx1 ↦ by
    cases x
    · exact absurd E8.toGF8_e0 hx0
    · exact absurd E8.toGF8_e1 hx1
    all_goals simp [e8Nz01]
  rcases hr with ⟨h10, h11, h20, h21, h30, h31, h12, h13, h23⟩
  have hb_ne_a : E8.beq r.2.1 r.1 = false := Bool.eq_false_iff.mpr fun h ↦
    h12 (congrArg E8.toGF8 ((E8.beq_eq_true_iff _ _).mp h).symm)
  have hc_ne_a : E8.beq r.2.2 r.1 = false := Bool.eq_false_iff.mpr fun h ↦
    h13 (congrArg E8.toGF8 ((E8.beq_eq_true_iff _ _).mp h).symm)
  have hc_ne_b : E8.beq r.2.2 r.2.1 = false := Bool.eq_false_iff.mpr fun h ↦
    h23 (congrArg E8.toGF8 ((E8.beq_eq_true_iff _ _).mp h).symm)
  simp only [e8ValidRows, e8ValidRowsFor, List.mem_flatMap]
  refine ⟨r.1, hmem_nn r.1 h10 h11, r.2.1, hmem_nn r.2.1 h20 h21, ?_⟩
  simp only [hb_ne_a, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
  exact ⟨r.2.2, hmem_nn r.2.2 h30 h31, by simp [hc_ne_a, hc_ne_b]⟩

private lemma valid_of_mem_e8ValidRows (r : E8 × E8 × E8) (hr : r ∈ e8ValidRows) :
    ValidRow (e8RowToGF8 r) := by
  have hnn : ∀ x ∈ e8Nz01, x ≠ .e0 ∧ x ≠ .e1 := by
    intro x hx
    simp only [e8Nz01, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [e8ValidRows, e8ValidRowsFor, List.mem_flatMap] at hr
  rcases hr with ⟨a, ha, b, hb, hr⟩
  split_ifs at hr with hba
  · simp at hr
  · simp only [List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq,
      Bool.or_eq_true, E8.beq_eq_true_iff] at hr
    rcases hr with ⟨c, hc, hcab, rfl⟩
    push Not at hcab
    have h0 : ∀ x : E8, x ≠ .e0 → x.toGF8 ≠ 0 := fun x hx ↦ by
      rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne hx
    have h1 : ∀ x : E8, x ≠ .e1 → x.toGF8 ≠ 1 := fun x hx ↦ by
      rw [← E8.toGF8_e1]; exact E8.toGF8_injective.ne hx
    have hba' : a ≠ b := fun he ↦ hba ((E8.beq_eq_true_iff b a).mpr he.symm)
    exact ⟨h0 a (hnn a ha).1, h1 a (hnn a ha).2, h0 b (hnn b hb).1, h1 b (hnn b hb).2,
      h0 c (hnn c hc).1, h1 c (hnn c hc).2, E8.toGF8_injective.ne hba',
      E8.toGF8_injective.ne hcab.1.symm, E8.toGF8_injective.ne hcab.2.symm⟩

private lemma e8_repMDS4Count23_base : repMDS4Count23 (e8RowToGF8 e8BaseRow) = 6 := by
  classical
  rw [repMDS4Count23_eq_sum_count3]
  let eqv3 : (E8 × E8 × E8) ≃ (GF8 × GF8 × GF8) :=
    { toFun := e8RowToGF8
      invFun := fun ⟨a, b, c⟩ ↦ (E8.ofGF8 a, E8.ofGF8 b, E8.ofGF8 c)
      left_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.ofGF8_toGF8 a) (Prod.ext (E8.ofGF8_toGF8 b) (E8.ofGF8_toGF8 c))
      right_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.toGF8_ofGF8 a) (Prod.ext (E8.toGF8_ofGF8 b) (E8.toGF8_ofGF8 c)) }
  have hsum_e8 : ∑ r1 : GF8 × GF8 × GF8, repMDS4Count3 (e8RowToGF8 e8BaseRow) r1 =
      ∑ r1 : E8 × E8 × E8, repMDS4Count3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) := by
    symm; exact Fintype.sum_equiv eqv3 _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum_e8]
  have hnodup_r2 : e8BaseR2s.Nodup := e8ValidRows_nodup.filter _
  have hmem_r2 : ∀ r : E8 × E8 × E8,
      ValidTwoRows (e8RowToGF8 e8BaseRow) (e8RowToGF8 r) → r ∈ e8BaseR2s := fun r hr ↦
    List.mem_filter.mpr ⟨mem_e8ValidRows_of_valid r hr.2.1, (e8ValidTwoB_eq_true_iff _ _).mpr hr⟩
  have hsum_restrict : ∑ r1 : E8 × E8 × E8, repMDS4Count3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) =
      ∑ r1 ∈ e8BaseR2s.toFinset, repMDS4Count3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r1 _ hr1 ↦ ?_
    rw [repMDS4Count3, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro r2 _ hmds
    exact hr1 (List.mem_toFinset.mpr
      (hmem_r2 r1 ((isMDSMatrix_repMatrix_rows3_iff (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) r2).mp
        hmds).1))
  rw [hsum_restrict, List.sum_toFinset _ hnodup_r2]
  have hinner : ∀ r1 ∈ e8BaseR2s,
      repMDS4Count3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) =
        (e8BaseR2s.filter fun r2 ↦ e8Check3 e8BaseRow r1 r2).length := by
    intro r1 _
    rw [repMDS4Count3]
    let eqv : { r2 : E8 × E8 × E8 //
          IsMDSMatrix (repMatrix (rows3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) (e8RowToGF8 r2))) } ≃
        { r2 : GF8 × GF8 × GF8 //
          IsMDSMatrix (repMatrix (rows3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) r2)) } :=
      { toFun := fun ⟨r2, h⟩ ↦ ⟨e8RowToGF8 r2, h⟩
        invFun := fun ⟨r2, h⟩ ↦ ⟨eqv3.symm r2, by
          have : e8RowToGF8 (eqv3.symm r2) = r2 := eqv3.right_inv r2
          rwa [this]⟩
        left_inv := fun ⟨r2, _⟩ ↦ Subtype.ext (eqv3.left_inv r2)
        right_inv := fun ⟨r2, _⟩ ↦ Subtype.ext (eqv3.right_inv r2) }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hnodup_f : (e8BaseR2s.filter fun r2 ↦ e8Check3 e8BaseRow r1 r2).Nodup :=
      hnodup_r2.filter _
    rw [← List.toFinset_card_of_nodup hnodup_f]
    have hset : (Finset.univ.filter fun r2 : E8 × E8 × E8 ↦
          IsMDSMatrix (repMatrix (rows3 (e8RowToGF8 e8BaseRow) (e8RowToGF8 r1) (e8RowToGF8 r2)))) =
        (e8BaseR2s.filter fun r2 ↦ e8Check3 e8BaseRow r1 r2).toFinset := by
      ext r2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        e8Check3_eq_true_iff]
      exact ⟨fun h ↦ ⟨hmem_r2 r2 ((isMDSMatrix_repMatrix_rows3_iff _ _ _).mp h).2.1, h⟩,
        fun h ↦ h.2⟩
    exact congrArg Finset.card hset
  rw [List.map_congr_left hinner, e8_base_count23_fast]

/-- **Table 1 ($\mathbb{F}_{2^3}$)** (`main.tex:818, 827`): over any finite field `F` of cardinality
`8`, there are `720` representative MDS matrices of order `4`. -/
theorem card_repMDS_four_card_eight {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 8) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } = 720 := by
  classical
  rw [card_repMDS_eq_of_card_eq (L := GF8) (hcard.trans card_gf8.symm),
    card_repMDS_four_eq_sum_count23]
  let eqv3 : (E8 × E8 × E8) ≃ (GF8 × GF8 × GF8) :=
    { toFun := e8RowToGF8
      invFun := fun ⟨a, b, c⟩ ↦ (E8.ofGF8 a, E8.ofGF8 b, E8.ofGF8 c)
      left_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.ofGF8_toGF8 a) (Prod.ext (E8.ofGF8_toGF8 b) (E8.ofGF8_toGF8 c))
      right_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.toGF8_ofGF8 a) (Prod.ext (E8.toGF8_ofGF8 b) (E8.toGF8_ofGF8 c)) }
  have hsum_e8 : ∑ r0 : GF8 × GF8 × GF8, repMDS4Count23 r0 =
      ∑ r0 : E8 × E8 × E8, repMDS4Count23 (e8RowToGF8 r0) := by
    symm; exact Fintype.sum_equiv eqv3 _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum_e8]
  have hsum_restrict : ∑ r0 : E8 × E8 × E8, repMDS4Count23 (e8RowToGF8 r0) =
      ∑ r0 ∈ e8ValidRows.toFinset, repMDS4Count23 (e8RowToGF8 r0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r0 _ hr0 ↦ ?_
    rw [repMDS4Count23, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hmds
    exact hr0 (List.mem_toFinset.mpr
      (mem_e8ValidRows_of_valid r0
        ((isMDSMatrix_repMatrix_rows3_iff (e8RowToGF8 r0) p.1 p.2).mp hmds).1.1))
  rw [hsum_restrict]
  have hconst : ∀ r0 ∈ e8ValidRows.toFinset, repMDS4Count23 (e8RowToGF8 r0) = 6 := by
    intro r0 hr0
    have hr0' : r0 ∈ e8ValidRows := List.mem_toFinset.mp hr0
    have hstep_eq : e8StepToBase r0 = e8BaseRow :=
      (e8RowBeq_eq_true_iff _ _).mp (e8ValidRows_all_stepToBase r0 hr0')
    rw [← repMDS4Count23_e8StepToBase r0 (valid_of_mem_e8ValidRows r0 hr0'), hstep_eq,
      e8_repMDS4Count23_base]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    List.toFinset_card_of_nodup e8ValidRows_nodup, e8ValidRows_length]

/-- **Table 1 ($\mathbb{F}_{2^3}$)** (`main.tex:818, 827`): over any finite field `F` of cardinality
`8`, there are `7^7 × 720` MDS matrices of order `4`. -/
theorem card_mds_four_card_eight {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 8) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsMDSMatrix M } = 7 ^ 7 * 720 := by
  rw [card_mdsMatrix_eq_pow_mul_card_repMDS, card_repMDS_four_card_eight hcard, hcard]

end Table1GF8

end

end Papers.arxiv_2403_10372
