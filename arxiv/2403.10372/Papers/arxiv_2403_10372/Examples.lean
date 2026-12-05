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

public import Papers.arxiv_2403_10372.Counting3

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Binary Fields, Examples 1–2, Remark 2 Disproof, and Non-Vacuity Witnesses

This module provides:
- Jacobi's complementary-minor criterion for involutory MDS matrices
  (`isMDSMatrix_of_isInvolutory_of_le_half`, `isMDSMatrix_of_isInvolutory_le_five`);
- `RingEquiv` invariance and finite-field cardinality transfer lemmas for MDS, representative MDS,
  and involutory MDS counts;
- explicit decidable models `GF8` ($\mathbb{F}_2[\alpha]/(\alpha^3 + \alpha + 1)$) and
  `GF16` ($\mathbb{F}_2[\beta]/(\beta^4 + \beta + 1)$) with `Field`, `Fintype`, and `CharP _ 2`
  instances;
- **Example 1** (`exm:1`, `main.tex:465-489`) and **Example 2** (`exm:2`, `main.tex:544-579`);
- a disproof of the general claim in **Remark 2** (`Remark:M1_not_involutory`,
  `main.tex:221-223`) via an explicit `5 × 5` involutory representative MDS matrix over
  $\mathbb{F}_{2^4}$ (`exists_isRepMatrix_and_isInvolutory_and_isMDSMatrix_five`); and
- non-degenerate joint non-vacuity witnesses for the main predicates of the paper.
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Jacobi Complementary-Minor Criterion for Involutory Matrices -/

section JacobiCriterion

private lemma exists_equiv_sum_inl {n s : ℕ} (f : Fin s → Fin n) (hf : Function.Injective f) :
    ∃ e : Fin s ⊕ Fin (n - s) ≃ Fin n, ∀ i : Fin s, e (Sum.inl i) = f i := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsle : s ≤ n := by simpa using Fintype.card_le_of_injective f hf
  have hcomp_card : Fintype.card (Fin (n - s)) = Fintype.card { x : Fin n // x ∉ S } := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hScard, Fintype.card_fin]
  let g : Fin (n - s) ≃ { x : Fin n // x ∉ S } := Fintype.equivOfCardEq hcomp_card
  let toFun : Fin s ⊕ Fin (n - s) → Fin n := Sum.elim f (fun j ↦ (g j).1)
  have hinj : Function.Injective toFun := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hf h)
    · exfalso
      change f i₁ = (g j₂).1 at h
      exact (g j₂).2 (h ▸ Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)
    · exfalso
      change (g j₁).1 = f i₂ at h
      exact (g j₁).2 (h.symm ▸ Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))
  have hcard_eq : Fintype.card (Fin s ⊕ Fin (n - s)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard_eq⟩
  exact ⟨Equiv.ofBijective toFun hbij, fun i ↦ rfl⟩

/-- **Jacobi complementary-minor criterion for involutory matrices**: if `M` is an `n × n`
involutory matrix over a field `F`, then `M` is MDS if and only if every square submatrix of `M` of
order at most `n / 2` is nonsingular. -/
theorem isMDSMatrix_of_isInvolutory_of_le_half {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hinv : IsInvolutory M)
    (h : ∀ s ≤ n / 2, ∀ (f g : Fin s → Fin n),
      Function.Injective f → Function.Injective g → (M.submatrix f g).det ≠ 0) :
    IsMDSMatrix M := by
  intro s f g hf hg
  have hsle : s ≤ n := by simpa using Fintype.card_le_of_injective f hf
  by_cases hhalf : s ≤ n / 2
  · exact h s hhalf f g hf hg
  · have hcomp_le : n - s ≤ n / 2 := by omega
    obtain ⟨eR, heR⟩ := exists_equiv_sum_inl f hf
    obtain ⟨eC, heC⟩ := exists_equiv_sum_inl g hg
    let M' : Matrix (Fin s ⊕ Fin (n - s)) (Fin s ⊕ Fin (n - s)) F := M.submatrix eR eC
    let N' : Matrix (Fin s ⊕ Fin (n - s)) (Fin s ⊕ Fin (n - s)) F := M.submatrix eC eR
    have hMN : M' * N' = 1 := by
      ext x y
      rw [Matrix.mul_apply]
      calc
        ∑ z, M (eR x) (eC z) * M (eC z) (eR y)
          = ∑ k : Fin n, M (eR x) k * M k (eR y) :=
            Equiv.sum_comp eC (fun k ↦ M (eR x) k * M k (eR y))
        _ = (M * M) (eR x) (eR y) := by rw [Matrix.mul_apply]
        _ = (1 : Matrix (Fin n) (Fin n) F) (eR x) (eR y) := by rw [hinv.mul_self]
        _ = (1 : Matrix (Fin s ⊕ Fin (n - s)) (Fin s ⊕ Fin (n - s)) F) x y := by
            simp only [Matrix.one_apply, eR.injective.eq_iff]
    have hM'det : M'.det ≠ 0 := by
      have hdet1 : M'.det * N'.det = 1 := by
        rw [← Matrix.det_mul, hMN, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hdet1
    let A := M'.toBlocks₁₁
    let B := M'.toBlocks₁₂
    let C := M'.toBlocks₂₁
    let D := M'.toBlocks₂₂
    let E := N'.toBlocks₁₁
    let Fb := N'.toBlocks₁₂
    let G := N'.toBlocks₂₁
    let H := N'.toBlocks₂₂
    have hM'eq : M' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M').symm
    have hN'eq : N' = Matrix.fromBlocks E Fb G H := (Matrix.fromBlocks_toBlocks N').symm
    have hblocks : A * Fb + B * H = 0 ∧ C * Fb + D * H = 1 := by
      have hprod : Matrix.fromBlocks (A * E + B * G) (A * Fb + B * H)
          (C * E + D * G) (C * Fb + D * H) =
          Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) F) 0 0 1 := by
        calc
          Matrix.fromBlocks (A * E + B * G) (A * Fb + B * H)
              (C * E + D * G) (C * Fb + D * H)
            = Matrix.fromBlocks A B C D * Matrix.fromBlocks E Fb G H :=
              (Matrix.fromBlocks_multiply A B C D E Fb G H).symm
          _ = M' * N' := by rw [← hM'eq, ← hN'eq]
          _ = 1 := hMN
          _ = Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
      exact ⟨by
        have := congrArg Matrix.toBlocks₁₂ hprod
        simp only [Matrix.toBlocks_fromBlocks₁₂] at this
        exact this, by
        have := congrArg Matrix.toBlocks₂₂ hprod
        simp only [Matrix.toBlocks_fromBlocks₂₂] at this
        exact this⟩
    have htri : M' * Matrix.fromBlocks 1 Fb 0 H = Matrix.fromBlocks A 0 C 1 := by
      rw [hM'eq, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hblocks.1, hblocks.2]
    have hdet_eq : M'.det * H.det = A.det := by
      have := congrArg Matrix.det htri
      simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, one_mul, mul_one] at this
      exact this
    have hA_eq : A = M.submatrix f g := by
      ext i j
      simp only [A, M', Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, heR, heC]
    have hH_eq : H = M.submatrix (fun j ↦ eC (Sum.inr j)) (fun i ↦ eR (Sum.inr i)) := by
      ext j i
      simp only [H, N', Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    have hHdet : H.det ≠ 0 := by
      rw [hH_eq]
      exact h (n - s) hcomp_le (fun j ↦ eC (Sum.inr j)) (fun i ↦ eR (Sum.inr i))
        (eC.injective.comp Sum.inr_injective) (eR.injective.comp Sum.inr_injective)
    rw [← hA_eq, ← hdet_eq]
    exact mul_ne_zero hM'det hHdet

/-- Specialization of `isMDSMatrix_of_isInvolutory_of_le_half` to orders `n ≤ 5`: an involutory
matrix `M` of order `n ≤ 5` is MDS if all `1 × 1` entries and all ordered `2 × 2` minors are
nonzero. -/
theorem isMDSMatrix_of_isInvolutory_le_five {n : ℕ} (hn : n ≤ 5) {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hinv : IsInvolutory M)
    (h1 : ∀ i j : Fin n, M i j ≠ 0)
    (h2 : ∀ i₁ i₂ j₁ j₂ : Fin n, i₁ < i₂ → j₁ < j₂ →
      M i₁ j₁ * M i₂ j₂ ≠ M i₁ j₂ * M i₂ j₁) :
    IsMDSMatrix M := by
  refine isMDSMatrix_of_isInvolutory_of_le_half hinv fun s hs f g hf hg ↦ ?_
  have hs2 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs2 with rfl | rfl | rfl
  · simp
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    exact h1 (f 0) (g 0)
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    have hf01 : f 0 ≠ f 1 := fun h ↦ by have := hf h; omega
    have hg01 : g 0 ≠ g 1 := fun h ↦ by have := hg h; omega
    refine sub_ne_zero.mpr ?_
    rcases lt_or_gt_of_ne hf01 with hf_lt | hf_gt <;>
      rcases lt_or_gt_of_ne hg01 with hg_lt | hg_gt
    · exact h2 (f 0) (f 1) (g 0) (g 1) hf_lt hg_lt
    · exact fun h ↦ h2 (f 0) (f 1) (g 1) (g 0) hf_lt hg_gt
        (by simpa [mul_comm] using h.symm)
    · exact fun h ↦ h2 (f 1) (f 0) (g 0) (g 1) hf_gt hg_lt
        (by simpa [mul_comm] using h.symm)
    · exact fun h ↦ h2 (f 1) (f 0) (g 1) (g 0) hf_gt hg_gt
        (by simpa [mul_comm] using h)

end JacobiCriterion

/-! ### `RingEquiv` Invariance and Finite-Field Cardinality Transfer -/

section RingEquivTransfer

variable {K L : Type*} [Field K] [Field L]

/-- Applying a ring equivalence entrywise preserves the MDS matrix property. -/
theorem isMDSMatrix_map_ringEquiv_iff {n : ℕ} (e : K ≃+* L) (M : Matrix (Fin n) (Fin n) K) :
    IsMDSMatrix (M.map e) ↔ IsMDSMatrix M := by
  constructor
  · intro h s f g hf hg
    have hdet := h s f g hf hg
    have heq : ((M.map e).submatrix f g).det = e (M.submatrix f g).det := by
      change ((M.submatrix f g).map e.toRingHom).det = _
      exact (RingHom.map_det e.toRingHom (M.submatrix f g)).symm
    rw [heq] at hdet
    exact fun h0 ↦ hdet (by rw [h0, map_zero])
  · intro h s f g hf hg
    have hdet := h s f g hf hg
    have heq : ((M.map e).submatrix f g).det = e (M.submatrix f g).det := by
      change ((M.submatrix f g).map e.toRingHom).det = _
      exact (RingHom.map_det e.toRingHom (M.submatrix f g)).symm
    rw [heq]
    exact fun h0 ↦ hdet (e.injective (by simpa using h0))

/-- Applying a ring equivalence entrywise preserves representative matrices. -/
theorem isRepMatrix_map_ringEquiv_iff {n : ℕ} (e : K ≃+* L)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    IsRepMatrix (M.map e) ↔ IsRepMatrix M := by
  simp only [isRepMatrix_iff, hasAllNonzeroEntries_iff, Matrix.map_apply]
  constructor
  · rintro ⟨hnz, hrow, hcol⟩
    refine ⟨fun i j h0 ↦ hnz i j (by rw [h0, map_zero]),
      fun j ↦ e.injective (by simpa using hrow j),
      fun i ↦ e.injective (by simpa using hcol i)⟩
  · rintro ⟨hnz, hrow, hcol⟩
    refine ⟨fun i j h0 ↦ hnz i j (e.injective (by simpa using h0)),
      fun j ↦ by rw [hrow j, map_one],
      fun i ↦ by rw [hcol i, map_one]⟩

/-- Applying a ring equivalence entrywise preserves the involutory property. -/
theorem isInvolutory_map_ringEquiv_iff {n : ℕ} (e : K ≃+* L) (M : Matrix (Fin n) (Fin n) K) :
    IsInvolutory (M.map e) ↔ IsInvolutory M := by
  simp only [isInvolutory_iff_mul_self]
  have hmul : M.map e * M.map e = (M * M).map e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hone : (1 : Matrix (Fin n) (Fin n) L) = (1 : Matrix (Fin n) (Fin n) K).map e := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmul, hone]
  constructor
  · intro h
    ext i j
    exact e.injective (congrFun (congrFun h i) j)
  · intro h
    rw [h]

/-- Applying a ring equivalence entrywise preserves involutory-liftability of representative
matrices. -/
theorem isRepInvolutoryLiftable_map_ringEquiv_iff {n : ℕ} (e : K ≃+* L)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    IsRepInvolutoryLiftable (M.map e) ↔ IsRepInvolutoryLiftable M := by
  have hdet_eq : (M.map e).det = e M.det := (RingHom.map_det e.toRingHom M).symm
  have hinv_eq : ∀ (hdet : M.det ≠ 0), (M.map e)⁻¹ = M⁻¹.map e := by
    intro hdet
    have hdet' : (M.map e).det ≠ 0 := by
      rw [hdet_eq]
      exact fun h0 ↦ hdet (e.injective (by simpa using h0))
    have hmul : M.map e * M⁻¹.map e = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      calc
        ∑ k, e (M i k) * e (M⁻¹ k j) = e ((M * M⁻¹) i j) := by
          simp only [Matrix.mul_apply, map_sum, map_mul]
        _ = e ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
        _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L) i j := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have h := congrArg ((M.map e)⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  simp only [isRepInvolutoryLiftable_iff]
  constructor
  · rintro ⟨hdet', α, hα, hmat⟩
    have hdet : M.det ≠ 0 := fun h0 ↦ hdet' (by rw [hdet_eq, h0, map_zero])
    refine ⟨hdet, fun i ↦ e.symm (α i),
      fun i h0 ↦ hα i (e.symm.injective (by simpa using h0)), fun i j ↦ ?_⟩
    have hij := hmat i j
    rw [hinv_eq hdet] at hij
    apply e.injective
    simpa [Matrix.map_apply, map_mul] using hij
  · rintro ⟨hdet, α, hα, hmat⟩
    have hdet' : (M.map e).det ≠ 0 := by
      rw [hdet_eq]
      exact fun h0 ↦ hdet (e.injective (by simpa using h0))
    refine ⟨hdet', fun i ↦ e (α i),
      fun i h0 ↦ hα i (e.injective (by simpa using h0)), fun i j ↦ ?_⟩
    rw [hinv_eq hdet]
    simpa [Matrix.map_apply, map_mul] using congrArg e (hmat i j)

private def mapMatrixEquiv {n : ℕ} (e : K ≃+* L) :
    Matrix (Fin n) (Fin n) K ≃ Matrix (Fin n) (Fin n) L where
  toFun M := M.map e
  invFun N := N.map e.symm
  left_inv M := by ext i j; simp
  right_inv N := by ext i j; simp

/-- Two finite fields of equal cardinality have the same number of `(n + 1) × (n + 1)`
representative MDS matrices. -/
theorem card_repMDS_eq_of_card_eq [Fintype K] [Fintype L] {n : ℕ}
    (hcard : Fintype.card K = Fintype.card L) :
    Nat.card { M : Matrix (Fin (n + 1)) (Fin (n + 1)) K // IsRepMatrix M ∧ IsMDSMatrix M } =
      Nat.card { M : Matrix (Fin (n + 1)) (Fin (n + 1)) L // IsRepMatrix M ∧ IsMDSMatrix M } := by
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  refine Nat.card_congr ((mapMatrixEquiv e).subtypeEquiv fun M ↦ ?_)
  exact and_congr (isRepMatrix_map_ringEquiv_iff e M).symm (isMDSMatrix_map_ringEquiv_iff e M).symm

/-- Two finite fields of equal cardinality have the same number of `n × n` MDS matrices. -/
theorem card_mds_eq_of_card_eq [Fintype K] [Fintype L] {n : ℕ}
    (hcard : Fintype.card K = Fintype.card L) :
    Nat.card { M : Matrix (Fin n) (Fin n) K // IsMDSMatrix M } =
      Nat.card { M : Matrix (Fin n) (Fin n) L // IsMDSMatrix M } := by
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  refine Nat.card_congr ((mapMatrixEquiv e).subtypeEquiv fun M ↦ ?_)
  exact (isMDSMatrix_map_ringEquiv_iff e M).symm

/-- Two finite fields of equal cardinality have the same number of involutory-liftable
`(n + 1) × (n + 1)` representative MDS matrices. -/
theorem card_repInvolutoryMDS_eq_of_card_eq [Fintype K] [Fintype L] {n : ℕ}
    (hcard : Fintype.card K = Fintype.card L) :
    Nat.card { M : Matrix (Fin (n + 1)) (Fin (n + 1)) K //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } =
      Nat.card { M : Matrix (Fin (n + 1)) (Fin (n + 1)) L //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } := by
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  refine Nat.card_congr ((mapMatrixEquiv e).subtypeEquiv fun M ↦ ?_)
  exact and_congr (isRepMatrix_map_ringEquiv_iff e M).symm
    (and_congr (isMDSMatrix_map_ringEquiv_iff e M).symm
      (isRepInvolutoryLiftable_map_ringEquiv_iff e M).symm)

/-- Two finite fields of equal cardinality have the same number of `n × n` involutory MDS
matrices. -/
theorem card_involutoryMDS_eq_of_card_eq [Fintype K] [Fintype L] {n : ℕ}
    (hcard : Fintype.card K = Fintype.card L) :
    Nat.card { M : Matrix (Fin n) (Fin n) K // IsInvolutory M ∧ IsMDSMatrix M } =
      Nat.card { M : Matrix (Fin n) (Fin n) L // IsInvolutory M ∧ IsMDSMatrix M } := by
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  refine Nat.card_congr ((mapMatrixEquiv e).subtypeEquiv fun M ↦ ?_)
  exact and_congr (isInvolutory_map_ringEquiv_iff e M).symm (isMDSMatrix_map_ringEquiv_iff e M).symm

end RingEquivTransfer

/-! ### Explicit Binary Finite Field `GF8` ($\mathbb{F}_2[\alpha]/(\alpha^3 + \alpha + 1)$) -/

section ConcreteGF8

/-- Explicit model of $\mathbb{F}_{2^3} \cong \mathbb{F}_2[\alpha]/(\alpha^3 + \alpha + 1)$
represented by its three binary polynomial coordinates `(b0, b1, b2)` for
`b0 + b1·α + b2·α²`. -/
@[ext]
structure GF8 where
  /-- Constant coefficient (coefficient of `1`). -/
  b0 : Bool
  /-- Linear coefficient (coefficient of `α`). -/
  b1 : Bool
  /-- Quadratic coefficient (coefficient of `α²`). -/
  b2 : Bool
  deriving DecidableEq, Repr

/-- Convert an element of `GF8` to its 3-bit integer encoding in `Fin 8`. -/
@[expose] def GF8.toFin (x : GF8) : Fin 8 :=
  ⟨(if x.b0 then 1 else 0) + (if x.b1 then 2 else 0) + (if x.b2 then 4 else 0), by
    cases x.b0 <;> cases x.b1 <;> cases x.b2 <;> decide⟩

/-- Convert a 3-bit index in `Fin 8` to the corresponding element of `GF8`. -/
@[expose] def GF8.ofFin (n : Fin 8) : GF8 :=
  ⟨n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1⟩

/-- Equivalence between `GF8` and `Fin 8`. -/
def GF8.equivFin : GF8 ≃ Fin 8 where
  toFun := GF8.toFin
  invFun := GF8.ofFin
  left_inv x := by
    rcases x with ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;> rfl
  right_inv n := by
    fin_cases n <;> rfl

instance instFintypeGF8 : Fintype GF8 := Fintype.ofEquiv (Fin 8) GF8.equivFin.symm

/-- Cardinality of `GF8` is `8`. -/
theorem card_gf8 : Fintype.card GF8 = 8 := by
  simpa using Fintype.card_congr GF8.equivFin

/-- Zero element of `GF8`. -/
@[expose] def GF8.zero' : GF8 := ⟨false, false, false⟩
/-- Multiplicative identity of `GF8`. -/
@[expose] def GF8.one' : GF8 := ⟨true, false, false⟩

/-- The primitive root `α` of `x^3 + x + 1` in `GF8`. -/
@[expose] def gf8Alpha : GF8 := ⟨false, true, false⟩

/-- Addition on `GF8` (coordinatewise XOR). -/
@[expose] def GF8.add' (x y : GF8) : GF8 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2⟩

private def GF8.mulAlpha (x : GF8) : GF8 :=
  ⟨x.b2, xor x.b0 x.b2, x.b1⟩

/-- Discrete exponential `k ↦ α^k` on `GF8`. -/
@[expose] def GF8.exp (k : Fin 7) : GF8 :=
  match k.1 with
  | 0 => GF8.ofFin 1
  | 1 => GF8.ofFin 2
  | 2 => GF8.ofFin 4
  | 3 => GF8.ofFin 3
  | 4 => GF8.ofFin 6
  | 5 => GF8.ofFin 7
  | _ => GF8.ofFin 5

/-- Discrete logarithm base `α` on `GF8` (`0` maps to `0`). -/
@[expose] def GF8.log (x : GF8) : Fin 7 :=
  match x.toFin.1 with
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 3 => 3
  | 6 => 4
  | 7 => 5
  | 5 => 6
  | _ => 0

/-- Multiplication on `GF8` via discrete logarithms modulo `x^3 + x + 1`. -/
@[expose] def GF8.mul' (x y : GF8) : GF8 :=
  if x = GF8.zero' ∨ y = GF8.zero' then GF8.zero'
  else GF8.exp ⟨((GF8.log x).1 + (GF8.log y).1) % 7, Nat.mod_lt _ (by decide)⟩

/-- Multiplicative inverse on `GF8` (`0⁻¹ = 0`). -/
@[expose] def GF8.inv' (x : GF8) : GF8 :=
  if x = GF8.zero' then GF8.zero'
  else GF8.exp ⟨(7 - (GF8.log x).1) % 7, Nat.mod_lt _ (by decide)⟩

private lemma GF8.exp_ne_zero (k : Fin 7) : GF8.exp k ≠ GF8.zero' := by
  fin_cases k <;> decide

private lemma GF8.log_exp (k : Fin 7) : GF8.log (GF8.exp k) = k := by
  fin_cases k <;> rfl

private lemma GF8.exp_log (x : GF8) (hx : x ≠ GF8.zero') : GF8.exp (GF8.log x) = x := by
  rcases x with ⟨b0, b1, b2⟩
  cases b0 <;> cases b1 <;> cases b2 <;> first | exact absurd rfl hx | rfl

private lemma GF8.mulAlpha_zero : GF8.mulAlpha GF8.zero' = GF8.zero' := rfl

private lemma GF8.mulAlpha_add (x y : GF8) :
    GF8.mulAlpha (GF8.add' x y) = GF8.add' (GF8.mulAlpha x) (GF8.mulAlpha y) := by
  rcases x with ⟨x0, x1, x2⟩
  rcases y with ⟨y0, y1, y2⟩
  apply GF8.ext
  · rfl
  · cases x0 <;> cases y0 <;> cases x2 <;> cases y2 <;> rfl
  · rfl

private lemma GF8.mulAlpha_iter_add (n : ℕ) (x y : GF8) :
    GF8.mulAlpha^[n] (GF8.add' x y) = GF8.add' (GF8.mulAlpha^[n] x) (GF8.mulAlpha^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, GF8.mulAlpha_add]

private lemma GF8.mulAlpha_iter_zero (n : ℕ) : GF8.mulAlpha^[n] GF8.zero' = GF8.zero' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, GF8.mulAlpha_zero]

private lemma GF8.mulAlpha_exp (k : Fin 7) :
    GF8.mulAlpha (GF8.exp k) = GF8.exp ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases k <;> rfl

private lemma GF8.mulAlpha_iter_exp (n : ℕ) (k : Fin 7) :
    GF8.mulAlpha^[n] (GF8.exp k) = GF8.exp ⟨(k.1 + n) % 7, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt k.2).symm
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, GF8.mulAlpha_exp]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private lemma GF8.mul'_eq_iterate (x y : GF8) (hx : x ≠ GF8.zero') :
    GF8.mul' x y = GF8.mulAlpha^[(GF8.log x).1] y := by
  by_cases hy : y = GF8.zero'
  · subst hy
    simp [GF8.mul', GF8.mulAlpha_iter_zero]
  · simp only [GF8.mul', hx, hy, or_self, ↓reduceIte]
    conv_rhs => rw [← GF8.exp_log y hy]
    rw [GF8.mulAlpha_iter_exp]
    congr 1
    apply Fin.ext
    dsimp only
    omega

instance instFieldGF8 : Field GF8 where
  zero := GF8.zero'
  one := GF8.one'
  add := GF8.add'
  neg := id
  sub := GF8.add'
  mul := GF8.mul'
  inv := GF8.inv'
  nsmul := @nsmulRec _ ⟨GF8.zero'⟩ ⟨GF8.add'⟩
  zsmul := @zsmulRec _ ⟨GF8.zero'⟩ ⟨GF8.add'⟩ ⟨id⟩ (@nsmulRec _ ⟨GF8.zero'⟩ ⟨GF8.add'⟩)
  nnqsmul := _
  qsmul := _
  add_assoc a b c := by
    change GF8.add' (GF8.add' a b) c = GF8.add' a (GF8.add' b c)
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    apply GF8.ext <;> simp [GF8.add']
  zero_add a := by
    change GF8.add' GF8.zero' a = a
    rcases a with ⟨a0, a1, a2⟩; apply GF8.ext <;> simp [GF8.add', GF8.zero']
  add_zero a := by
    change GF8.add' a GF8.zero' = a
    rcases a with ⟨a0, a1, a2⟩; apply GF8.ext <;> simp [GF8.add', GF8.zero']
  add_comm a b := by
    change GF8.add' a b = GF8.add' b a
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    apply GF8.ext <;> simp [GF8.add', Bool.xor_comm]
  neg_add_cancel a := by
    change GF8.add' a a = GF8.zero'
    rcases a with ⟨a0, a1, a2⟩; apply GF8.ext <;> simp [GF8.add', GF8.zero']
  sub_eq_add_neg _ _ := rfl
  zero_mul a := by change GF8.mul' GF8.zero' a = GF8.zero'; simp [GF8.mul']
  mul_zero a := by change GF8.mul' a GF8.zero' = GF8.zero'; simp [GF8.mul']
  one_mul a := by
    change GF8.mul' GF8.one' a = a
    by_cases ha : a = GF8.zero'
    · subst ha; simp [GF8.mul']
    · have h1 : GF8.one' ≠ GF8.zero' := by decide
      have hlog1 : (GF8.log GF8.one').1 = 0 := rfl
      simp only [GF8.mul', h1, ha, or_self, ↓reduceIte, hlog1, zero_add]
      have hmod : (GF8.log a).1 % 7 = (GF8.log a).1 := Nat.mod_eq_of_lt (GF8.log a).2
      have hfin : (⟨(GF8.log a).1 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = GF8.log a :=
        Fin.ext hmod
      rw [hfin, GF8.exp_log a ha]
  mul_one a := by
    change GF8.mul' a GF8.one' = a
    by_cases ha : a = GF8.zero'
    · subst ha; simp [GF8.mul']
    · have h1 : GF8.one' ≠ GF8.zero' := by decide
      have hlog1 : (GF8.log GF8.one').1 = 0 := rfl
      simp only [GF8.mul', h1, ha, or_self, ↓reduceIte, hlog1, add_zero]
      have hmod : (GF8.log a).1 % 7 = (GF8.log a).1 := Nat.mod_eq_of_lt (GF8.log a).2
      have hfin : (⟨(GF8.log a).1 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = GF8.log a :=
        Fin.ext hmod
      rw [hfin, GF8.exp_log a ha]
  mul_comm a b := by
    change GF8.mul' a b = GF8.mul' b a
    by_cases ha : a = GF8.zero'
    · subst ha; simp [GF8.mul']
    · by_cases hb : b = GF8.zero'
      · subst hb; simp [GF8.mul']
      · simp only [GF8.mul', ha, hb, or_self, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
  mul_assoc a b c := by
    change GF8.mul' (GF8.mul' a b) c = GF8.mul' a (GF8.mul' b c)
    by_cases ha : a = GF8.zero'
    · subst ha; simp [GF8.mul']
    · by_cases hb : b = GF8.zero'
      · subst hb; simp [GF8.mul']
      · by_cases hc : c = GF8.zero'
        · subst hc; simp [GF8.mul']
        · simp only [GF8.mul', ha, hb, hc, GF8.exp_ne_zero, or_self, ↓reduceIte, GF8.log_exp]
          congr 1; apply Fin.ext; dsimp only; omega
  left_distrib a b c := by
    change GF8.mul' a (GF8.add' b c) = GF8.add' (GF8.mul' a b) (GF8.mul' a c)
    by_cases ha : a = GF8.zero'
    · subst ha; simp [GF8.mul', GF8.add', GF8.zero']
    · rw [GF8.mul'_eq_iterate a (GF8.add' b c) ha, GF8.mul'_eq_iterate a b ha,
        GF8.mul'_eq_iterate a c ha, GF8.mulAlpha_iter_add]
  right_distrib a b c := by
    change GF8.mul' (GF8.add' a b) c = GF8.add' (GF8.mul' a c) (GF8.mul' b c)
    by_cases hc : c = GF8.zero'
    · subst hc; simp [GF8.mul', GF8.add', GF8.zero']
    · have hcomm : ∀ x, GF8.mul' x c = GF8.mul' c x := fun x ↦ by
        by_cases hx : x = GF8.zero'
        · subst hx; simp [GF8.mul']
        · simp only [GF8.mul', hx, hc, or_self, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
      rw [hcomm (GF8.add' a b), hcomm a, hcomm b,
        GF8.mul'_eq_iterate c (GF8.add' a b) hc, GF8.mul'_eq_iterate c a hc,
        GF8.mul'_eq_iterate c b hc, GF8.mulAlpha_iter_add]
  exists_pair_ne := ⟨GF8.zero', GF8.one', by decide⟩
  inv_zero := by change GF8.inv' GF8.zero' = GF8.zero'; simp [GF8.inv']
  mul_inv_cancel a ha := by
    have ha' : a ≠ GF8.zero' := ha
    change GF8.mul' a (GF8.inv' a) = GF8.one'
    simp only [GF8.mul', GF8.inv', ha', GF8.exp_ne_zero, or_self, ↓reduceIte, GF8.log_exp]
    have h0 : ((GF8.log a).1 + (7 - (GF8.log a).1) % 7) % 7 = 0 := by
      have hlt := (GF8.log a).2
      omega
    have hfin : (⟨((GF8.log a).1 + (7 - (GF8.log a).1) % 7) % 7,
        Nat.mod_lt _ (by decide)⟩ : Fin 7) = 0 := Fin.ext h0
    rw [hfin]
    rfl

instance instCharPGF8 : CharP GF8 2 :=
  (charP_two_of_card_eq_two_pow (m := 3) card_gf8).1

/-- `gf8Alpha` satisfies the primitive polynomial `x^3 + x + 1 = 0`. -/
theorem gf8Alpha_primitive : gf8Alpha ^ 3 + gf8Alpha + 1 = 0 := by decide

/-- Explicit coordinate formula for addition on `GF8`. -/
theorem gf8_add_coords (x y : GF8) :
    x + y = ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2⟩ := by rfl

/-- Explicit `ofFin`/`log`/`exp` formula for multiplication on `GF8`. -/
theorem gf8_mul_eq (x y : GF8) : x * y = GF8.mul' x y := by rfl

/-- `GF8.ofFin` preserves `0` and `1`. -/
theorem gf8_ofFin_zero : GF8.ofFin 0 = 0 := by rfl

/-- `GF8.ofFin` maps `1` to `1`. -/
theorem gf8_ofFin_one : GF8.ofFin 1 = 1 := by rfl

/-- `GF8.ofFin` maps `2` to `gf8Alpha`. -/
theorem gf8_ofFin_two : GF8.ofFin 2 = gf8Alpha := by rfl

end ConcreteGF8

/-! ### Explicit Binary Finite Field `GF16` ($\mathbb{F}_2[\beta]/(\beta^4 + \beta + 1)$) -/

section ConcreteGF16

/-- Explicit model of $\mathbb{F}_{2^4} \cong \mathbb{F}_2[\beta]/(\beta^4 + \beta + 1)$
represented by its four binary polynomial coordinates `(b0, b1, b2, b3)` for
`b0 + b1·β + b2·β² + b3·β³`. -/
@[ext]
structure GF16 where
  /-- Constant coefficient (coefficient of `1`). -/
  b0 : Bool
  /-- Linear coefficient (coefficient of `β`). -/
  b1 : Bool
  /-- Quadratic coefficient (coefficient of `β²`). -/
  b2 : Bool
  /-- Cubic coefficient (coefficient of `β³`). -/
  b3 : Bool
  deriving DecidableEq, Repr

/-- Convert an element of `GF16` to its 4-bit integer encoding in `Fin 16`. -/
@[expose] def GF16.toFin (x : GF16) : Fin 16 :=
  ⟨(if x.b0 then 1 else 0) + (if x.b1 then 2 else 0) +
    (if x.b2 then 4 else 0) + (if x.b3 then 8 else 0), by
    cases x.b0 <;> cases x.b1 <;> cases x.b2 <;> cases x.b3 <;> decide⟩

/-- Convert a 4-bit index in `Fin 16` to the corresponding element of `GF16`. -/
@[expose] def GF16.ofFin (n : Fin 16) : GF16 :=
  ⟨n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1, (n.1 / 8) % 2 == 1⟩

/-- Equivalence between `GF16` and `Fin 16`. -/
def GF16.equivFin : GF16 ≃ Fin 16 where
  toFun := GF16.toFin
  invFun := GF16.ofFin
  left_inv x := by
    rcases x with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  right_inv n := by
    fin_cases n <;> rfl

instance instFintypeGF16 : Fintype GF16 := Fintype.ofEquiv (Fin 16) GF16.equivFin.symm

/-- Cardinality of `GF16` is `16`. -/
theorem card_gf16 : Fintype.card GF16 = 16 := by
  simpa using Fintype.card_congr GF16.equivFin

/-- Zero element of `GF16`. -/
@[expose] def GF16.zero' : GF16 := ⟨false, false, false, false⟩
/-- Multiplicative identity of `GF16`. -/
@[expose] def GF16.one' : GF16 := ⟨true, false, false, false⟩

/-- The primitive root `β` of `x^4 + x + 1` in `GF16` (used in Examples 1 and 2). -/
@[expose] def gf16Beta : GF16 := ⟨false, true, false, false⟩

/-- Addition on `GF16` (coordinatewise XOR). -/
@[expose] def GF16.add' (x y : GF16) : GF16 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3⟩

private def GF16.mulBeta (x : GF16) : GF16 :=
  ⟨x.b3, xor x.b0 x.b3, x.b1, x.b2⟩

/-- Discrete exponential `k ↦ β^k` on `GF16`. -/
@[expose] def GF16.exp (k : Fin 15) : GF16 :=
  match k.1 with
  | 0 => GF16.ofFin 1
  | 1 => GF16.ofFin 2
  | 2 => GF16.ofFin 4
  | 3 => GF16.ofFin 8
  | 4 => GF16.ofFin 3
  | 5 => GF16.ofFin 6
  | 6 => GF16.ofFin 12
  | 7 => GF16.ofFin 11
  | 8 => GF16.ofFin 5
  | 9 => GF16.ofFin 10
  | 10 => GF16.ofFin 7
  | 11 => GF16.ofFin 14
  | 12 => GF16.ofFin 15
  | 13 => GF16.ofFin 13
  | _ => GF16.ofFin 9

/-- Discrete logarithm base `β` on `GF16` (`0` maps to `0`). -/
@[expose] def GF16.log (x : GF16) : Fin 15 :=
  match x.toFin.1 with
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 8 => 3
  | 3 => 4
  | 6 => 5
  | 12 => 6
  | 11 => 7
  | 5 => 8
  | 10 => 9
  | 7 => 10
  | 14 => 11
  | 15 => 12
  | 13 => 13
  | 9 => 14
  | _ => 0

/-- Multiplication on `GF16` via discrete logarithms modulo `x^4 + x + 1`. -/
@[expose] def GF16.mul' (x y : GF16) : GF16 :=
  if x = GF16.zero' ∨ y = GF16.zero' then GF16.zero'
  else GF16.exp ⟨((GF16.log x).1 + (GF16.log y).1) % 15, Nat.mod_lt _ (by decide)⟩

/-- Multiplicative inverse on `GF16` (`0⁻¹ = 0`). -/
@[expose] def GF16.inv' (x : GF16) : GF16 :=
  if x = GF16.zero' then GF16.zero'
  else GF16.exp ⟨(15 - (GF16.log x).1) % 15, Nat.mod_lt _ (by decide)⟩

private lemma GF16.exp_ne_zero (k : Fin 15) : GF16.exp k ≠ GF16.zero' := by
  fin_cases k <;> decide

private lemma GF16.log_exp (k : Fin 15) : GF16.log (GF16.exp k) = k := by
  fin_cases k <;> rfl

private lemma GF16.exp_log (x : GF16) (hx : x ≠ GF16.zero') : GF16.exp (GF16.log x) = x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> first | exact absurd rfl hx | rfl

private lemma GF16.mulBeta_zero : GF16.mulBeta GF16.zero' = GF16.zero' := rfl

private lemma GF16.mulBeta_add (x y : GF16) :
    GF16.mulBeta (GF16.add' x y) = GF16.add' (GF16.mulBeta x) (GF16.mulBeta y) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  apply GF16.ext
  · rfl
  · cases x0 <;> cases y0 <;> cases x3 <;> cases y3 <;> rfl
  · rfl
  · rfl

private lemma GF16.mulBeta_iter_add (n : ℕ) (x y : GF16) :
    GF16.mulBeta^[n] (GF16.add' x y) = GF16.add' (GF16.mulBeta^[n] x) (GF16.mulBeta^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, GF16.mulBeta_add]

private lemma GF16.mulBeta_iter_zero (n : ℕ) : GF16.mulBeta^[n] GF16.zero' = GF16.zero' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, GF16.mulBeta_zero]

private lemma GF16.mulBeta_exp (k : Fin 15) :
    GF16.mulBeta (GF16.exp k) = GF16.exp ⟨(k.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases k <;> rfl

private lemma GF16.mulBeta_iter_exp (n : ℕ) (k : Fin 15) :
    GF16.mulBeta^[n] (GF16.exp k) = GF16.exp ⟨(k.1 + n) % 15, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt k.2).symm
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, GF16.mulBeta_exp]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private lemma GF16.mul'_eq_iterate (x y : GF16) (hx : x ≠ GF16.zero') :
    GF16.mul' x y = GF16.mulBeta^[(GF16.log x).1] y := by
  by_cases hy : y = GF16.zero'
  · subst hy
    simp [GF16.mul', GF16.mulBeta_iter_zero]
  · simp only [GF16.mul', hx, hy, or_self, ↓reduceIte]
    conv_rhs => rw [← GF16.exp_log y hy]
    rw [GF16.mulBeta_iter_exp]
    congr 1
    apply Fin.ext
    dsimp only
    omega

instance instFieldGF16 : Field GF16 where
  zero := GF16.zero'
  one := GF16.one'
  add := GF16.add'
  neg := id
  sub := GF16.add'
  mul := GF16.mul'
  inv := GF16.inv'
  nsmul := @nsmulRec _ ⟨GF16.zero'⟩ ⟨GF16.add'⟩
  zsmul := @zsmulRec _ ⟨GF16.zero'⟩ ⟨GF16.add'⟩ ⟨id⟩ (@nsmulRec _ ⟨GF16.zero'⟩ ⟨GF16.add'⟩)
  nnqsmul := _
  qsmul := _
  add_assoc a b c := by
    change GF16.add' (GF16.add' a b) c = GF16.add' a (GF16.add' b c)
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    rcases c with ⟨c0, c1, c2, c3⟩
    apply GF16.ext <;> simp [GF16.add']
  zero_add a := by
    change GF16.add' GF16.zero' a = a
    rcases a with ⟨a0, a1, a2, a3⟩; apply GF16.ext <;> simp [GF16.add', GF16.zero']
  add_zero a := by
    change GF16.add' a GF16.zero' = a
    rcases a with ⟨a0, a1, a2, a3⟩; apply GF16.ext <;> simp [GF16.add', GF16.zero']
  add_comm a b := by
    change GF16.add' a b = GF16.add' b a
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    apply GF16.ext <;> simp [GF16.add', Bool.xor_comm]
  neg_add_cancel a := by
    change GF16.add' a a = GF16.zero'
    rcases a with ⟨a0, a1, a2, a3⟩; apply GF16.ext <;> simp [GF16.add', GF16.zero']
  sub_eq_add_neg _ _ := rfl
  zero_mul a := by change GF16.mul' GF16.zero' a = GF16.zero'; simp [GF16.mul']
  mul_zero a := by change GF16.mul' a GF16.zero' = GF16.zero'; simp [GF16.mul']
  one_mul a := by
    change GF16.mul' GF16.one' a = a
    by_cases ha : a = GF16.zero'
    · subst ha; simp [GF16.mul']
    · have h1 : GF16.one' ≠ GF16.zero' := by decide
      have hlog1 : (GF16.log GF16.one').1 = 0 := rfl
      simp only [GF16.mul', h1, ha, or_self, ↓reduceIte, hlog1, zero_add]
      have hmod : (GF16.log a).1 % 15 = (GF16.log a).1 := Nat.mod_eq_of_lt (GF16.log a).2
      have hfin : (⟨(GF16.log a).1 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = GF16.log a :=
        Fin.ext hmod
      rw [hfin, GF16.exp_log a ha]
  mul_one a := by
    change GF16.mul' a GF16.one' = a
    by_cases ha : a = GF16.zero'
    · subst ha; simp [GF16.mul']
    · have h1 : GF16.one' ≠ GF16.zero' := by decide
      have hlog1 : (GF16.log GF16.one').1 = 0 := rfl
      simp only [GF16.mul', h1, ha, or_self, ↓reduceIte, hlog1, add_zero]
      have hmod : (GF16.log a).1 % 15 = (GF16.log a).1 := Nat.mod_eq_of_lt (GF16.log a).2
      have hfin : (⟨(GF16.log a).1 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = GF16.log a :=
        Fin.ext hmod
      rw [hfin, GF16.exp_log a ha]
  mul_comm a b := by
    change GF16.mul' a b = GF16.mul' b a
    by_cases ha : a = GF16.zero'
    · subst ha; simp [GF16.mul']
    · by_cases hb : b = GF16.zero'
      · subst hb; simp [GF16.mul']
      · simp only [GF16.mul', ha, hb, or_self, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
  mul_assoc a b c := by
    change GF16.mul' (GF16.mul' a b) c = GF16.mul' a (GF16.mul' b c)
    by_cases ha : a = GF16.zero'
    · subst ha; simp [GF16.mul']
    · by_cases hb : b = GF16.zero'
      · subst hb; simp [GF16.mul']
      · by_cases hc : c = GF16.zero'
        · subst hc; simp [GF16.mul']
        · simp only [GF16.mul', ha, hb, hc, GF16.exp_ne_zero, or_self, ↓reduceIte, GF16.log_exp]
          congr 1; apply Fin.ext; dsimp only; omega
  left_distrib a b c := by
    change GF16.mul' a (GF16.add' b c) = GF16.add' (GF16.mul' a b) (GF16.mul' a c)
    by_cases ha : a = GF16.zero'
    · subst ha; simp [GF16.mul', GF16.add', GF16.zero']
    · rw [GF16.mul'_eq_iterate a (GF16.add' b c) ha, GF16.mul'_eq_iterate a b ha,
        GF16.mul'_eq_iterate a c ha, GF16.mulBeta_iter_add]
  right_distrib a b c := by
    change GF16.mul' (GF16.add' a b) c = GF16.add' (GF16.mul' a c) (GF16.mul' b c)
    by_cases hc : c = GF16.zero'
    · subst hc; simp [GF16.mul', GF16.add', GF16.zero']
    · have hcomm : ∀ x, GF16.mul' x c = GF16.mul' c x := fun x ↦ by
        by_cases hx : x = GF16.zero'
        · subst hx; simp [GF16.mul']
        · simp only [GF16.mul', hx, hc, or_self, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
      rw [hcomm (GF16.add' a b), hcomm a, hcomm b,
        GF16.mul'_eq_iterate c (GF16.add' a b) hc, GF16.mul'_eq_iterate c a hc,
        GF16.mul'_eq_iterate c b hc, GF16.mulBeta_iter_add]
  exists_pair_ne := ⟨GF16.zero', GF16.one', by decide⟩
  inv_zero := by change GF16.inv' GF16.zero' = GF16.zero'; simp [GF16.inv']
  mul_inv_cancel a ha := by
    have ha' : a ≠ GF16.zero' := ha
    change GF16.mul' a (GF16.inv' a) = GF16.one'
    simp only [GF16.mul', GF16.inv', ha', GF16.exp_ne_zero, or_self, ↓reduceIte, GF16.log_exp]
    have h0 : ((GF16.log a).1 + (15 - (GF16.log a).1) % 15) % 15 = 0 := by
      have hlt := (GF16.log a).2
      omega
    have hfin : (⟨((GF16.log a).1 + (15 - (GF16.log a).1) % 15) % 15,
        Nat.mod_lt _ (by decide)⟩ : Fin 15) = 0 := Fin.ext h0
    rw [hfin]
    rfl

instance instCharPGF16 : CharP GF16 2 :=
  (charP_two_of_card_eq_two_pow (m := 4) card_gf16).1

/-- `gf16Beta` satisfies the primitive polynomial `x^4 + x + 1 = 0`. -/
theorem gf16Beta_primitive : gf16Beta ^ 4 + gf16Beta + 1 = 0 := by decide

/-- Explicit coordinate formula for addition on `GF16`. -/
theorem gf16_add_coords (x y : GF16) :
    x + y = ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3⟩ := by rfl

/-- Explicit `log`/`exp` formula for multiplication on `GF16`. -/
theorem gf16_mul_eq (x y : GF16) : x * y = GF16.mul' x y := by rfl

/-- `GF16.ofFin` maps `0` to `0`. -/
theorem gf16_ofFin_zero : GF16.ofFin 0 = 0 := by rfl

/-- `GF16.ofFin` maps `1` to `1`. -/
theorem gf16_ofFin_one : GF16.ofFin 1 = 1 := by rfl

/-- `GF16.ofFin` maps `2` to `gf16Beta`. -/
theorem gf16_ofFin_two : GF16.ofFin 2 = gf16Beta := by rfl

end ConcreteGF16

/-! ### Examples 1 and 2 (`exm:1` and `exm:2`, `main.tex:465-579`) -/

section Examples1And2

/-- The `3 × 3` core matrix `R` shared by the representative MDS matrix `M₁` of Examples 1 and 2
(`main.tex:477-482, 557-562`) over `GF16`. -/
@[expose] def ex12R : Matrix (Fin 3) (Fin 3) GF16 :=
  let β := gf16Beta
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => β ^ 3 + β ^ 2
    | 0, 1 => β ^ 3 + β ^ 2 + 1
    | 0, 2 => β ^ 2 + 1
    | 1, 0 => β ^ 3 + β ^ 2 + 1
    | 1, 1 => β ^ 2 + 1
    | 1, 2 => β ^ 2 + β + 1
    | _, 0 => β ^ 2 + 1
    | _, 1 => β ^ 2 + β + 1
    | _, _ => β ^ 3

/-- The `4 × 4` representative MDS matrix `M₁` of Examples 1 and 2 (`main.tex:477-482, 557-562`). -/
@[expose] def ex12M₁ : Matrix (Fin 4) (Fin 4) GF16 := repMatrix ex12R

/-- The `4 × 4` MDS matrix `M` of **Example 1** (`exm:1`, `main.tex:468-473`). -/
@[expose] def ex1M : Matrix (Fin 4) (Fin 4) GF16 :=
  let β := gf16Beta
  let a := β ^ 3 + β ^ 2 + 1
  let b := β ^ 2 + β + 1
  let c := β ^ 3 + β
  let d := β + 1
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 0, 3 => d
    | 1, 0 => b | 1, 1 => a | 1, 2 => d | 1, 3 => c
    | 2, 0 => c | 2, 1 => d | 2, 2 => a | 2, 3 => b
    | _, 0 => d | _, 1 => c | _, 2 => b | _, _ => a

/-- Left diagonal entries `λ₁, λ₂, λ₃, λ₄` of **Example 1** (`main.tex:485`). -/
@[expose] def ex1Lambda : Fin 4 → GF16 :=
  let β := gf16Beta
  ![β ^ 3 + β ^ 2 + 1, β ^ 2 + β + 1, β ^ 3 + β, β + 1]

/-- Right diagonal entries `1, θ₂, θ₃, θ₄` of **Example 1** (`main.tex:486`). -/
@[expose] def ex1Theta : Fin 4 → GF16 :=
  let β := gf16Beta
  ![1, β ^ 3 + β ^ 2 + β + 1, β ^ 3 + β ^ 2 + β, β ^ 3 + β ^ 2]

/-- The `4 × 4` involutory MDS matrix `M` of **Example 2** (`exm:2`, `main.tex:547-552`). -/
@[expose] def ex2M : Matrix (Fin 4) (Fin 4) GF16 :=
  let β := gf16Beta
  let a := β ^ 3 + β
  let b := β ^ 3 + β ^ 2
  let c := β ^ 2 + β
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 0, 3 => 1
    | 1, 0 => b | 1, 1 => a | 1, 2 => 1 | 1, 3 => c
    | 2, 0 => c | 2, 1 => 1 | 2, 2 => a | 2, 3 => b
    | _, 0 => 1 | _, 1 => c | _, 2 => b | _, _ => a

/-- The explicit inverse `M₁⁻¹` reported in **Example 2** (`main.tex:565-570`). -/
@[expose] def ex2M₁Inv : Matrix (Fin 4) (Fin 4) GF16 :=
  let β := gf16Beta
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => β ^ 3
    | 0, 1 => β ^ 3 + β ^ 2 + β + 1
    | 0, 2 => β ^ 2 + β + 1
    | 0, 3 => 1
    | 1, 0 => β ^ 3 + β ^ 2 + β + 1
    | 1, 1 => β ^ 3 + β ^ 2 + β + 1
    | 1, 2 => β ^ 2
    | 1, 3 => β ^ 2
    | 2, 0 => β ^ 2 + β + 1
    | 2, 1 => β ^ 2
    | 2, 2 => β ^ 2 + β + 1
    | 2, 3 => β ^ 2
    | _, 0 => 1
    | _, 1 => β ^ 2
    | _, 2 => β ^ 2
    | _, _ => 1

/-- The `α_i` vector of **Example 2** (`main.tex:576`). -/
@[expose] def ex2Alpha : Fin 4 → GF16 :=
  let β := gf16Beta
  ![β ^ 3 + β, β ^ 3, β, β ^ 3 + β ^ 2]

/-- Left diagonal entries `D₁` of **Example 2** (`main.tex:578`). -/
@[expose] def ex2Lambda : Fin 4 → GF16 :=
  let β := gf16Beta
  ![β ^ 3 + β, β ^ 3 + β ^ 2, β ^ 2 + β, 1]

/-- Right diagonal entries `D₂` of **Example 2** (`main.tex:578`). -/
@[expose] def ex2Theta : Fin 4 → GF16 :=
  let β := gf16Beta
  ![1, β ^ 3 + β ^ 2 + β + 1, β ^ 3 + β ^ 2 + β, β ^ 3 + β ^ 2]

private def ex12M₁Explicit : Matrix (Fin 4) (Fin 4) GF16 :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, _ => 1
    | _, 0 => 1
    | 1, 1 => GF16.ofFin 12 | 1, 2 => GF16.ofFin 13 | 1, 3 => GF16.ofFin 5
    | 2, 1 => GF16.ofFin 13 | 2, 2 => GF16.ofFin 5  | 2, 3 => GF16.ofFin 7
    | _, 1 => GF16.ofFin 5  | _, 2 => GF16.ofFin 7  | _, _ => GF16.ofFin 8

private lemma ex12M₁_eq_explicit : ex12M₁ = ex12M₁Explicit := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero =>
    rw [ex12M₁, repMatrix_zero_left]
    fin_cases j <;> rfl
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      rw [ex12M₁, repMatrix_zero_right]
      fin_cases i' <;> rfl
    | succ j' =>
      rw [ex12M₁, repMatrix_succ_succ]
      fin_cases i' <;> fin_cases j' <;> decide

/-- **Example 2** (`exm:2`, `main.tex:547-552`): `ex2M` is involutory (`ex2M * ex2M = 1`). -/
theorem ex2M_isInvolutory : IsInvolutory ex2M := by
  rw [isInvolutory_iff_mul_self]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide

/-- **Example 2** (`exm:2`, `main.tex:547-552`): `ex2M` is an MDS matrix. -/
theorem ex2M_isMDSMatrix : IsMDSMatrix ex2M := by
  refine isMDSMatrix_of_isInvolutory_le_five (by decide) ex2M_isInvolutory ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i₁ i₂ j₁ j₂ hi hj
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide

/-- **Example 2** (`main.tex:578`): `ex2M = Diag(ex2Lambda) * ex12M₁ * Diag(ex2Theta)`. -/
theorem ex2M_eq_phiMap :
    ex2M = Matrix.diagonal ex2Lambda * ex12M₁ * Matrix.diagonal ex2Theta := by
  rw [ex12M₁_eq_explicit]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> decide

/-- **Example 2** (`main.tex:572-578`): `ex2Theta` equals `1, α₂/λ₂, α₃/λ₃, α₄/λ₄`. -/
theorem ex2Theta_eq_alpha_div_lambda :
    ∀ i : Fin 4, ex2Theta i = ex2Alpha i / ex2Lambda i := by
  intro i
  fin_cases i <;> decide

/-- **Example 2** (`main.tex:565-570`): `ex2M₁Inv` is the inverse of `ex12M₁`. -/
theorem ex12M₁_mul_ex2M₁Inv : ex12M₁ * ex2M₁Inv = 1 := by
  rw [ex12M₁_eq_explicit]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide

/-- **Example 2** (`main.tex:575-576`): `ex2M₁Inv i j = ex2Alpha i * ex2Alpha j * ex12M₁ i j`
for all `i, j : Fin 4`. -/
theorem ex2M₁Inv_entry_eq :
    ∀ i j : Fin 4, ex2M₁Inv i j = ex2Alpha i * ex2Alpha j * ex12M₁ i j := by
  rw [ex12M₁_eq_explicit]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Examples 1 & 2** (`main.tex:477-482`): `ex12M₁` is a representative matrix. -/
theorem ex12M₁_isRepMatrix : IsRepMatrix ex12M₁ := by
  rw [ex12M₁, isRepMatrix_repMatrix_iff, hasAllNonzeroEntries_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Examples 1 & 2** (`main.tex:477-482`): `ex12M₁` is a representative MDS matrix. -/
theorem ex12M₁_isMDSMatrix : IsMDSMatrix ex12M₁ := by
  have h1 : ∀ i : Fin 4, ex2Lambda i ≠ 0 := by intro i; fin_cases i <;> decide
  have h2 : ∀ j : Fin 4, ex2Theta j ≠ 0 := by intro j; fin_cases j <;> decide
  exact (isMDSMatrix_diagonal_mul_mul_diagonal_iff ex12M₁ h1 h2).mp
    (ex2M_eq_phiMap ▸ ex2M_isMDSMatrix)

/-- **Example 2**: `ex12M₁` is involutory-liftable (`IsRepInvolutoryLiftable`). -/
theorem ex12M₁_isRepInvolutoryLiftable : IsRepInvolutoryLiftable ex12M₁ := by
  rw [isRepInvolutoryLiftable_iff]
  have hdet : ex12M₁.det ≠ 0 := ex12M₁_isMDSMatrix.det_ne_zero
  have hinv_eq : ex12M₁⁻¹ = ex2M₁Inv := by
    have h := congrArg (ex12M₁⁻¹ * ·) ex12M₁_mul_ex2M₁Inv
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  refine ⟨hdet, ex2Alpha, fun i ↦ by fin_cases i <;> decide, fun i j ↦ ?_⟩
  rw [hinv_eq]
  exact ex2M₁Inv_entry_eq i j

/-- **Example 1** (`exm:1`, `main.tex:474, 488`):
`ex1M = Diag(ex1Lambda) * ex12M₁ * Diag(ex1Theta)`. -/
theorem ex1M_eq_phiMap :
    ex1M = Matrix.diagonal ex1Lambda * ex12M₁ * Matrix.diagonal ex1Theta := by
  rw [ex12M₁_eq_explicit]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> decide

/-- **Example 1** (`exm:1`, `main.tex:468-473`): `ex1M` is an MDS matrix. -/
theorem ex1M_isMDSMatrix : IsMDSMatrix ex1M := by
  have h1 : ∀ i : Fin 4, ex1Lambda i ≠ 0 := by intro i; fin_cases i <;> decide
  have h2 : ∀ j : Fin 4, ex1Theta j ≠ 0 := by intro j; fin_cases j <;> decide
  rw [ex1M_eq_phiMap]
  exact (isMDSMatrix_diagonal_mul_mul_diagonal_iff ex12M₁ h1 h2).mpr ex12M₁_isMDSMatrix

end Examples1And2

/-! ### Disproof of Remark 2 (`Remark:M1_not_involutory`, `main.tex:221-223`) -/

section Remark2Disproof

/-- The `4 × 4` core matrix `R` over `GF16` whose bordered `5 × 5` representative matrix
`repMatrix remark2CounterexampleR` is both **involutory** and **MDS**, refuting the unrestricted
claim in **Remark 2** (`Remark:M1_not_involutory`, `main.tex:221-223`). -/
@[expose] def remark2CounterexampleR : Matrix (Fin 4) (Fin 4) GF16 :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => GF16.ofFin 8  | 0, 1 => GF16.ofFin 12
    | 0, 2 => GF16.ofFin 14 | 0, 3 => GF16.ofFin 11
    | 1, 0 => GF16.ofFin 10 | 1, 1 => GF16.ofFin 14
    | 1, 2 => GF16.ofFin 13 | 1, 3 => GF16.ofFin 8
    | 2, 0 => GF16.ofFin 14 | 2, 1 => GF16.ofFin 11
    | 2, 2 => GF16.ofFin 8  | 2, 3 => GF16.ofFin 12
    | _, 0 => GF16.ofFin 13 | _, 1 => GF16.ofFin 8
    | _, 2 => GF16.ofFin 10 | _, _ => GF16.ofFin 14

/-- The `5 × 5` involutory representative MDS matrix over `GF16`. -/
@[expose] def remark2CounterexampleM₁ : Matrix (Fin 5) (Fin 5) GF16 :=
  repMatrix remark2CounterexampleR

private def remark2CounterexampleExplicit : Matrix (Fin 5) (Fin 5) GF16 :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, _ => 1
    | _, 0 => 1
    | 1, 1 => GF16.ofFin 8  | 1, 2 => GF16.ofFin 12
    | 1, 3 => GF16.ofFin 14 | 1, 4 => GF16.ofFin 11
    | 2, 1 => GF16.ofFin 10 | 2, 2 => GF16.ofFin 14
    | 2, 3 => GF16.ofFin 13 | 2, 4 => GF16.ofFin 8
    | 3, 1 => GF16.ofFin 14 | 3, 2 => GF16.ofFin 11
    | 3, 3 => GF16.ofFin 8  | 3, 4 => GF16.ofFin 12
    | _, 1 => GF16.ofFin 13 | _, 2 => GF16.ofFin 8
    | _, 3 => GF16.ofFin 10 | _, _ => GF16.ofFin 14

private lemma remark2CounterexampleM₁_eq_explicit :
    remark2CounterexampleM₁ = remark2CounterexampleExplicit := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero =>
    rw [remark2CounterexampleM₁, repMatrix_zero_left]
    fin_cases j <;> rfl
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      rw [remark2CounterexampleM₁, repMatrix_zero_right]
      fin_cases i' <;> rfl
    | succ j' =>
      rw [remark2CounterexampleM₁, repMatrix_succ_succ]
      fin_cases i' <;> fin_cases j' <;> rfl

/-- `remark2CounterexampleM₁` is a representative matrix (form (1) of `main.tex`). -/
theorem remark2Counterexample_isRepMatrix : IsRepMatrix remark2CounterexampleM₁ := by
  rw [remark2CounterexampleM₁, isRepMatrix_repMatrix_iff, hasAllNonzeroEntries_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Every entry of the `4 × 4` core block `remark2CounterexampleR` is distinct from both `0` and
`1`. -/
theorem remark2CounterexampleR_entries_ne_zero_one :
    ∀ i j : Fin 4, remark2CounterexampleR i j ≠ 0 ∧ remark2CounterexampleR i j ≠ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- `remark2CounterexampleM₁` is involutory (`M₁ * M₁ = 1`). -/
theorem remark2Counterexample_isInvolutory : IsInvolutory remark2CounterexampleM₁ := by
  rw [remark2CounterexampleM₁_eq_explicit, isInvolutory_iff_mul_self]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> decide

/-- `remark2CounterexampleM₁` is an MDS matrix (verified via Jacobi's complementary-minor
criterion from its `25` entries and `100` ordered `2 × 2` minors). -/
theorem remark2Counterexample_isMDSMatrix : IsMDSMatrix remark2CounterexampleM₁ := by
  have hinv := remark2Counterexample_isInvolutory
  rw [remark2CounterexampleM₁_eq_explicit] at hinv ⊢
  refine isMDSMatrix_of_isInvolutory_le_five (by decide) hinv ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i₁ i₂ j₁ j₂ hi hj
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide

/-- **Disproof of Remark 2** (`Remark:M1_not_involutory`, `main.tex:221-223`): over every finite
field `F` of cardinality `16` (i.e., $\mathbb{F}_{2^4}$), there exists a `5 × 5` matrix of
representative form (1) that is **both involutory and MDS** (with all core entries in
`F \ {0, 1}`). Contrast with the positive cases proved in `Characterization.lean` (`n = 2`,
`n = 3`, and even `n` in characteristic `2`). -/
theorem exists_isRepMatrix_and_isInvolutory_and_isMDSMatrix_five {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    ∃ M : Matrix (Fin 5) (Fin 5) F, IsRepMatrix M ∧ IsInvolutory M ∧ IsMDSMatrix M := by
  let e : GF16 ≃+* F := FiniteField.ringEquivOfCardEq (card_gf16.trans hcard.symm)
  exact ⟨remark2CounterexampleM₁.map e,
    (isRepMatrix_map_ringEquiv_iff e _).mpr remark2Counterexample_isRepMatrix,
    (isInvolutory_map_ringEquiv_iff e _).mpr remark2Counterexample_isInvolutory,
    (isMDSMatrix_map_ringEquiv_iff e _).mpr remark2Counterexample_isMDSMatrix⟩

end Remark2Disproof

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate joint witness showing `SatisfiesRepConditions` and `IsRepInvolutoryLiftable`
are jointly inhabited on a genuine `4 × 4` representative MDS matrix over `GF16`. -/
theorem nonvacuous_repMDS_and_liftable_four :
    ∃ R : Matrix (Fin 3) (Fin 3) GF16,
      SatisfiesRepConditions R ∧ IsRepMatrix (repMatrix R) ∧
        IsMDSMatrix (repMatrix R) ∧ IsRepInvolutoryLiftable (repMatrix R) :=
  ⟨ex12R, ex12M₁_isMDSMatrix.satisfiesRepConditions, ex12M₁_isRepMatrix,
    ex12M₁_isMDSMatrix, ex12M₁_isRepInvolutoryLiftable⟩

/-- Non-degenerate joint witness showing `RepMDS3Cond` and `IsRepInvolutoryLiftable` are jointly
inhabited for `3 × 3` representative MDS matrices over `GF8`. -/
theorem nonvacuous_repMDS3_gf8 :
    ∃ a b c d : GF8, RepMDS3Cond a b c d ∧
      IsMDSMatrix (repMatrix (mat2 a b c d)) ∧
      IsRepInvolutoryLiftable (repMatrix (mat2 a b c d)) := by
  refine ⟨GF8.ofFin 2, GF8.ofFin 3, GF8.ofFin 3, GF8.ofFin 6, ?_, ?_, ?_⟩
  · rw [repMDS3Cond_iff]
    decide
  · rw [isMDSMatrix_repMatrix_mat2_iff, repMDS3Cond_iff]
    decide
  · have hmds : IsMDSMatrix (repMatrix (mat2 (GF8.ofFin 2) (GF8.ofFin 3)
        (GF8.ofFin 3) (GF8.ofFin 6))) := by
      rw [isMDSMatrix_repMatrix_mat2_iff, repMDS3Cond_iff]; decide
    have hdet := hmds.det_ne_zero
    rw [isRepInvolutoryLiftable_iff]
    refine ⟨hdet, ![GF8.ofFin 4, GF8.ofFin 1, GF8.ofFin 2],
      fun i ↦ by fin_cases i <;> decide, ?_⟩
    set M₁ := repMatrix (mat2 (GF8.ofFin 2) (GF8.ofFin 3) (GF8.ofFin 3) (GF8.ofFin 6))
    let B : Matrix (Fin 3) (Fin 3) GF8 := Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => GF8.ofFin 6 | 0, 1 => GF8.ofFin 4 | 0, 2 => GF8.ofFin 3
      | 1, 0 => GF8.ofFin 4 | 1, 1 => GF8.ofFin 2 | 1, 2 => GF8.ofFin 6
      | _, 0 => GF8.ofFin 3 | _, 1 => GF8.ofFin 6 | _, _ => GF8.ofFin 5
    have hinv : M₁⁻¹ = B := by
      have hmul : M₁ * B = 1 := by
        apply Matrix.ext
        intro i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;>
          simp only [M₁, B, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            repMatrix_zero_left, repMatrix_zero_right, repMatrix_mat2_11, repMatrix_mat2_12,
            repMatrix_mat2_21, repMatrix_mat2_22] <;>
          decide
      have h := congrArg (M₁⁻¹ * ·) hmul
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mul, Matrix.mul_one] at h
      exact h.symm
    change ∀ i j, M₁⁻¹ i j = _
    rw [hinv]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [M₁, B, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        repMatrix_zero_left, repMatrix_zero_right, repMatrix_mat2_11, repMatrix_mat2_12,
        repMatrix_mat2_21, repMatrix_mat2_22] <;>
      decide

end NonVacuityWitnesses

end

end Papers.arxiv_2403_10372
