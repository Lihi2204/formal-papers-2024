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

public import Papers.arxiv_2403_10372.Characterization

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact Counting of `3 × 3` MDS and Involutory MDS Matrices over `𝔽_{2^m}` (Section 4)

This module formalizes Section 4 (`Sec:Counting_3_MDS`, `main.tex:581-765`) of Kumar, Mishra,
Samanta, Gupta, and Gaur, *"Construction of all MDS and involutory MDS matrices"*
(`arXiv:2403.10372`, DOI `10.3934/amc.2024033`), including an unconditional proof of Lemma 3
(cited from Güzel–Sakallı–Akleylek–Rijmen–Çengellenmiş 2019) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2403_10372.mat2`: explicit `2 × 2` matrix `[[a, b], [c, d]]`.
* `Papers.arxiv_2403_10372.RepMDS3Cond`: the explicit tuple conditions of Lemma 2
  (`Lemma_count_3_MDS`) characterizing `3 × 3` representative MDS matrices over `𝔽_{2^m}`.

## Main results

* `isMDSMatrix_repMatrix_mat2_iff`: Lemma 2 (`Lemma_count_3_MDS`, `main.tex:584-612`).
* `card_repMDS_three_char_two`: Theorem 6 (`Th_count_3_MDS`, `main.tex:615-746`), proving that
  the number of `3 × 3` representative MDS matrices over `𝔽_{2^m}` is
  `(2^m - 2)(2^m - 3)(2^{2m} - 9·2^m + 21)`.
* `card_mds_three_char_two`: Corollary 3 (`cor:MDS_Count`, `main.tex:750-752`), proving that
  the number of all `3 × 3` MDS matrices over `𝔽_{2^m}` is
  `(2^m - 1)^5(2^m - 2)(2^m - 3)(2^{2m} - 9·2^m + 21)`.
* `card_repInvolutoryMDS_three_char_two` and `card_involutoryMDS_three_char_two`: Lemma 3
  (`lemma:inv_3_MDS_count`, `main.tex:756-758`), proving unconditionally that the number of all
  `3 × 3` involutory MDS matrices over `𝔽_{2^m}` is `(2^m - 1)^2(2^m - 2)(2^m - 4)`.
* `card_nonInvolutoryMDS_three_char_two`: Corollary 4 (`main.tex:762-764`), proving that the
  number of all `3 × 3` non-involutory MDS matrices over `𝔽_{2^m}` is
  `(2^m - 1)^2(2^m - 2)(2^{6m} - 15·2^{5m} + 87·2^{4m} - 244·2^{3m} + 345·2^{2m} - 238·2^m + 67)`.
* `card_mds_three_card_eight` and `card_mds_three_card_sixteen`: explicit specializations
  `6554730` over `𝔽_{2^3}` and `18381431250` over `𝔽_{2^4}` (`main.tex:818`).
-/

public section

namespace Papers.arxiv_2403_10372

open scoped Matrix

/-! ### Helper lemmas for characteristic-2 finite fields and `2 × 2` blocks -/

section Helpers

/-- Construct a `2 × 2` matrix `[[a, b], [c, d]]`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a
    | 0, _ => b
    | _, 0 => c
    | _, _ => d

@[simp] theorem mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by rfl

@[simp] theorem repMatrix_mat2_11 {R : Type*} [One R] (a b c d : R) :
    repMatrix (mat2 a b c d) 1 1 = a := by
  simpa using repMatrix_succ_succ (mat2 a b c d) 0 0

@[simp] theorem repMatrix_mat2_12 {R : Type*} [One R] (a b c d : R) :
    repMatrix (mat2 a b c d) 1 2 = b := by
  simpa using repMatrix_succ_succ (mat2 a b c d) 0 1

@[simp] theorem repMatrix_mat2_21 {R : Type*} [One R] (a b c d : R) :
    repMatrix (mat2 a b c d) 2 1 = c := by
  simpa using repMatrix_succ_succ (mat2 a b c d) 1 0

@[simp] theorem repMatrix_mat2_22 {R : Type*} [One R] (a b c d : R) :
    repMatrix (mat2 a b c d) 2 2 = d := by
  simpa using repMatrix_succ_succ (mat2 a b c d) 1 1

/-- Any finite field of cardinality `2^m` has characteristic `2` and satisfies `1 ≤ m`. -/
theorem charP_two_of_card_eq_two_pow {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) : CharP F 2 ∧ 1 ≤ m := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    omega
  obtain ⟨p, hcharp, k, hp, hk⟩ := FiniteField.card' F
  have hdiv : p ∣ 2 ^ m := by
    rw [← hcard, hk]
    exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp k.2)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
  subst hp2
  exact ⟨hcharp, hm⟩

private lemma add_one_add_one {F : Type*} [Ring F] [CharP F 2] (x : F) :
    (x + 1) + 1 = x := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma one_add_add_one {F : Type*} [Ring F] [CharP F 2] (x : F) :
    (1 + x) + 1 = x := by
  rw [add_comm 1 x, add_one_add_one]

/-- In a finite field of characteristic `2`, squaring `x ↦ x^2` is a bijection. -/
private lemma bijective_sq_char_two {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Bijective (fun x : F ↦ x ^ 2) := by
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  have h0 : (x + y) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hxy, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)

end Helpers

/-! ### Lemma 2 (`Lemma_count_3_MDS`): Characterization of `3 × 3` representative MDS matrices -/

section Lemma2

/-- The explicit tuple conditions of **Lemma 2** (`Lemma_count_3_MDS`, `main.tex:584-597`) for a
`3 × 3` representative matrix `repMatrix (mat2 a b c d)` over a field of characteristic `2`. -/
def RepMDS3Cond {F : Type*} [Field F] (a b c d : F) : Prop :=
  a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧ d ≠ 0 ∧ d ≠ 1 ∧
  b ≠ a ∧ c ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ a⁻¹ * b * c ∧
  d + 1 ≠ (a + 1)⁻¹ * (b + 1) * (c + 1)

/-- Characterization of `RepMDS3Cond`. -/
theorem repMDS3Cond_iff {F : Type*} [Field F] (a b c d : F) :
    RepMDS3Cond a b c d ↔
      a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧ d ≠ 0 ∧ d ≠ 1 ∧
      b ≠ a ∧ c ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ a⁻¹ * b * c ∧
      d + 1 ≠ (a + 1)⁻¹ * (b + 1) * (c + 1) :=
  Iff.rfl

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
private lemma isMDSMatrix_mat2_iff (a b c d : F) :
    IsMDSMatrix (mat2 a b c d) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a * d ≠ b * c := by
  constructor
  · intro h
    refine ⟨h.entry_ne_zero 0 0, h.entry_ne_zero 0 1, h.entry_ne_zero 1 0,
      h.entry_ne_zero 1 1, ?_⟩
    have hdet := h.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    exact sub_ne_zero.mp hdet
  · rintro ⟨ha, hb, hc, hd, hdet⟩ s f g hf hg
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · have hs_le : s ≤ 2 := by simpa using Fintype.card_le_of_injective f hf
      have hs12 : s = 1 ∨ s = 2 := by omega
      rcases hs12 with rfl | rfl
      · rw [Matrix.det_fin_one, Matrix.submatrix_apply]
        generalize f 0 = r
        generalize g 0 = col
        fin_cases r <;> fin_cases col <;> simp [ha, hb, hc, hd]
      · rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply]
        have hf01 : f 0 ≠ f 1 := fun h ↦ by have := hf h; omega
        have hg01 : g 0 ≠ g 1 := fun h ↦ by have := hg h; omega
        generalize f 0 = r0 at hf01 ⊢
        generalize f 1 = r1 at hf01 ⊢
        generalize g 0 = c0 at hg01 ⊢
        generalize g 1 = c1 at hg01 ⊢
        fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;>
          simp_all [sub_eq_zero, mul_comm, ne_comm]

/-- **Lemma 2** (`Lemma_count_3_MDS`, `main.tex:584-612`): over a field of characteristic `2`, the
`3 × 3` representative matrix `repMatrix (mat2 a b c d)` is MDS if and only if `RepMDS3Cond a b c d`
holds. -/
theorem isMDSMatrix_repMatrix_mat2_iff (a b c d : F) :
    IsMDSMatrix (repMatrix (mat2 a b c d)) ↔ RepMDS3Cond a b c d := by
  rw [isMDSMatrix_repMatrix_iff_three, repMDS3Cond_iff]
  constructor
  · intro h
    obtain ⟨ha, hb, hc, hd, hadbc⟩ := (isMDSMatrix_mat2_iff a b c d).mp h.isMDS
    have ha1 : a ≠ 1 := h.entry_ne_one 0 0
    have hb1 : b ≠ 1 := h.entry_ne_one 0 1
    have hc1 : c ≠ 1 := h.entry_ne_one 1 0
    have hd1 : d ≠ 1 := h.entry_ne_one 1 1
    have hba : b ≠ a := fun h' ↦ absurd
      (h.row_injective 0 (show mat2 a b c d 0 0 = mat2 a b c d 0 1 from h'.symm)) (by decide)
    have hca : c ≠ a := fun h' ↦ absurd
      (h.col_injective 0 (show mat2 a b c d 0 0 = mat2 a b c d 1 0 from h'.symm)) (by decide)
    have hdb : d ≠ b := fun h' ↦ absurd
      (h.col_injective 1 (show mat2 a b c d 0 1 = mat2 a b c d 1 1 from h'.symm)) (by decide)
    have hdc : d ≠ c := fun h' ↦ absurd
      (h.row_injective 1 (show mat2 a b c d 1 0 = mat2 a b c d 1 1 from h'.symm)) (by decide)
    have hd_abc : d ≠ a⁻¹ * b * c := fun h' ↦ hadbc (by
      rw [h']
      field_simp)
    have hsub := h.det_sub_allOnes_ne_zero
    rw [Matrix.det_fin_two] at hsub
    simp only [Matrix.sub_apply, mat2_00, mat2_01, mat2_10, mat2_11, allOnesMatrix_apply,
      CharTwo.sub_eq_add] at hsub
    have ha1' : a + 1 ≠ 0 := fun h' ↦ ha1 (CharTwo.add_eq_zero.mp h')
    have hd_add : d + 1 ≠ (a + 1)⁻¹ * (b + 1) * (c + 1) := fun h' ↦ hsub (by
      rw [h']
      have hmul : (a + 1) * ((a + 1)⁻¹ * (b + 1) * (c + 1)) = (b + 1) * (c + 1) := by
        field_simp
      rw [hmul, CharTwo.add_self_eq_zero])
    exact ⟨ha, ha1, hb, hb1, hc, hc1, hd, hd1, hba, hca, hdb, hdc, hd_abc, hd_add⟩
  · rintro ⟨ha, ha1, hb, hb1, hc, hc1, hd, hd1, hba, hca, hdb, hdc, hd_abc, hd_add⟩
    have hadbc : a * d ≠ b * c := fun h' ↦ hd_abc (by
      calc
        d = a⁻¹ * (a * d) := (inv_mul_cancel_left₀ ha d).symm
        _ = a⁻¹ * (b * c) := by rw [h']
        _ = a⁻¹ * b * c := (mul_assoc _ _ _).symm)
    have ha1' : a + 1 ≠ 0 := fun h' ↦ ha1 (CharTwo.add_eq_zero.mp h')
    refine
      { isMDS := (isMDSMatrix_mat2_iff a b c d).mpr ⟨ha, hb, hc, hd, hadbc⟩
        det_replaceRowOnes_ne_zero := fun i ↦ by
          rw [Matrix.det_fin_two]
          fin_cases i
          · simp [replaceRowOnes_apply, sub_ne_zero, hdc]
          · simp [replaceRowOnes_apply, sub_ne_zero, hba.symm]
        det_replaceColOnes_ne_zero := fun j ↦ by
          rw [Matrix.det_fin_two]
          fin_cases j
          · simp [replaceColOnes_apply, sub_ne_zero, hdb]
          · simp [replaceColOnes_apply, sub_ne_zero, hca.symm]
        det_replaceRowColOnes_ne_zero := fun i j ↦ by
          rw [Matrix.det_fin_two]
          fin_cases i <;> fin_cases j
          · simp [replaceRowColOnes_apply, sub_ne_zero, hd1]
          · simp [replaceRowColOnes_apply, sub_ne_zero, hc1.symm]
          · simp [replaceRowColOnes_apply, sub_ne_zero, hb1.symm]
          · simp [replaceRowColOnes_apply, sub_ne_zero, ha1]
        entry_ne_one := fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [ha1, hb1, hc1, hd1]
        row_injective := fun i j₁ j₂ h ↦ by
          fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
            simp_all [hba.symm, hdc.symm]
        col_injective := fun j i₁ i₂ h ↦ by
          fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
            simp_all [hca.symm, hdb.symm]
        det_sub_allOnes_ne_zero := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.sub_apply, mat2_00, mat2_01, mat2_10, mat2_11, allOnesMatrix_apply,
            CharTwo.sub_eq_add]
          intro h0
          have heq : (a + 1) * (d + 1) = (b + 1) * (c + 1) := CharTwo.add_eq_zero.mp h0
          exact hd_add (by
            calc
              d + 1 = (a + 1)⁻¹ * ((a + 1) * (d + 1)) := (inv_mul_cancel_left₀ ha1' _).symm
              _ = (a + 1)⁻¹ * ((b + 1) * (c + 1)) := by rw [heq]
              _ = (a + 1)⁻¹ * (b + 1) * (c + 1) := (mul_assoc _ _ _).symm) }

end Lemma2

/-! ### Theorem 6 (`Th_count_3_MDS`) and Corollary 3 (`cor:MDS_Count`) -/

section Theorem6AndCorollary3

private lemma card_repMDS3_fiber {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {a b : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hba : b ≠ a) :
    (Nat.card { p : F × F // RepMDS3Cond a b p.1 p.2 } : ℤ) =
      (Fintype.card F : ℤ) ^ 2 - 9 * (Fintype.card F : ℤ) + 21 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set q : ℕ := Fintype.card F
  have ha1' : a + 1 ≠ 0 := fun h ↦ ha1 (CharTwo.add_eq_zero.mp h)
  have hb1' : b + 1 ≠ 0 := fun h ↦ hb1 (CharTwo.add_eq_zero.mp h)
  have hq4 : 4 ≤ q := by
    have hcard4 : ({0, 1, a, b} : Finset F).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hba.symm]
      · simp [ha1.symm, hb1.symm]
      · simp [zero_ne_one, ha0.symm, hb0.symm]
    exact hcard4 ▸ Finset.card_le_univ _
  let C : Finset F := Finset.univ.filter fun c : F ↦ c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a
  have hC_eq : C = Finset.univ \ ({0, 1, a} : Finset F) := by
    ext c
    simp [C]
  have h3card : ({0, 1, a} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ha1.symm]
    · simp [zero_ne_one, ha0.symm]
  have hC_card : C.card = q - 3 := by
    rw [hC_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3card]
  let e1 : F → F := fun c ↦ a⁻¹ * b * c
  let e2 : F → F := fun c ↦ 1 + (a + 1)⁻¹ * (b + 1) * (c + 1)
  let T : F → Finset F := fun c ↦ {0, 1, b, c, e1 c}
  let U : F → Finset F := fun c ↦ insert (e2 c) (T c)
  have hfilter_eq : (Finset.univ.filter fun p : F × F ↦ RepMDS3Cond a b p.1 p.2) =
      (C.sigma fun c ↦ Finset.univ \ U c).map
        ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
    ext ⟨c, d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_sdiff, Sigma.exists]
    constructor
    · intro h
      rw [repMDS3Cond_iff] at h
      rcases h with ⟨_, _, _, _, hc0, hc1, hd0, hd1, _, hca, hdb, hdc, hd_e1, hd_add⟩
      refine ⟨c, d, ⟨by simp [C, hc0, hc1, hca], ?_⟩, rfl⟩
      simp only [U, T, e1, e2, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun hde2 ↦ hd_add ?_, hd0, hd1, hdb, hdc, hd_e1⟩
      rw [hde2, one_add_add_one]
    · rintro ⟨c', d', ⟨hc', hd'⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      simp only [U, T, e1, e2, Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
      rw [repMDS3Cond_iff]
      refine ⟨ha0, ha1, hb0, hb1, hc'.1, hc'.2.1, hd'.2.1, hd'.2.2.1, hba, hc'.2.2,
        hd'.2.2.2.1, hd'.2.2.2.2.1, hd'.2.2.2.2.2, fun h' ↦ hd'.1 ?_⟩
      calc
        d' = (d' + 1) + 1 := (add_one_add_one d').symm
        _ = (a + 1)⁻¹ * (b + 1) * (c' + 1) + 1 := by rw [h']
        _ = 1 + (a + 1)⁻¹ * (b + 1) * (c' + 1) := add_comm _ _
  rw [hfilter_eq, Finset.card_map, Finset.card_sigma]
  let c0 : F := 1 + (a + 1) * (b + 1)⁻¹
  have hc0_mem : c0 ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, c0]
    refine ⟨fun h ↦ hba ?_, fun h ↦ ha1' ?_, fun h ↦ hb0 ?_⟩
    · have h1 : (a + 1) * (b + 1)⁻¹ = 1 := (CharTwo.add_eq_zero.mp h).symm
      have h2 : a + 1 = b + 1 := by
        calc
          a + 1 = (a + 1) * (b + 1)⁻¹ * (b + 1) := (inv_mul_cancel_right₀ hb1' _).symm
          _ = 1 * (b + 1) := by rw [h1]
          _ = b + 1 := one_mul _
      exact (add_right_cancel h2).symm
    · have h1 : (a + 1) * (b + 1)⁻¹ = 0 := by
        have := congrArg (· + 1) h
        simpa [one_add_add_one, CharTwo.add_self_eq_zero] using this
      exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hb1')
    · have h1 : (a + 1) * (b + 1)⁻¹ = a + 1 := by
        have := congrArg (· + 1) h
        simpa [one_add_add_one] using this
      have h2 : (b + 1)⁻¹ = 1 := mul_left_cancel₀ ha1' (by simpa using h1)
      have h3 : b + 1 = 1 := by simpa using congrArg Inv.inv h2
      simpa using add_right_cancel (by simpa using h3 : b + 1 = 0 + 1)
  have he2_mem_T_iff : ∀ c ∈ C, e2 c ∈ T c ↔ c = c0 := by
    intro c hc
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨hc0, hc1, hca⟩
    have hc1' : c + 1 ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h)
    have he2_0 : e2 c = 0 ↔ c = c0 := by
      simp only [e2, c0]
      constructor
      · intro h
        have h1 : (a + 1)⁻¹ * (b + 1) * (c + 1) = 1 := (CharTwo.add_eq_zero.mp h).symm
        have h2 : c + 1 = (a + 1) * (b + 1)⁻¹ := by
          have := congrArg ((a + 1) * (b + 1)⁻¹ * ·) h1
          have hcancel : (a + 1) * (b + 1)⁻¹ * ((a + 1)⁻¹ * (b + 1) * (c + 1)) = c + 1 := by
            field_simp
          rw [hcancel, mul_one] at this
          exact this
        calc
          c = (c + 1) + 1 := (add_one_add_one c).symm
          _ = (a + 1) * (b + 1)⁻¹ + 1 := by rw [h2]
          _ = 1 + (a + 1) * (b + 1)⁻¹ := add_comm _ _
      · intro h
        rw [h, one_add_add_one]
        have h2 : (a + 1)⁻¹ * (b + 1) * ((a + 1) * (b + 1)⁻¹) = 1 := by field_simp
        rw [h2, CharTwo.add_self_eq_zero]
    have he2_ne_1 : e2 c ≠ 1 := by
      intro h
      have h0 : (a + 1)⁻¹ * (b + 1) * (c + 1) = 0 := by
        have h' := congrArg (· + 1) h
        dsimp only [e2] at h'
        rwa [one_add_add_one, CharTwo.add_self_eq_zero] at h'
      have hne : (a + 1)⁻¹ * (b + 1) * (c + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero ha1') hb1') hc1'
      exact hne h0
    have he2_ne_b : e2 c ≠ b := by
      intro h
      have h1 : (a + 1)⁻¹ * (b + 1) * (c + 1) = b + 1 := by
        have := congrArg (· + 1) h
        simpa [e2, one_add_add_one] using this
      have h2 : (a + 1)⁻¹ * (c + 1) = 1 :=
        mul_right_cancel₀ hb1' (by
          calc
            (a + 1)⁻¹ * (c + 1) * (b + 1) = (a + 1)⁻¹ * (b + 1) * (c + 1) := by ring
            _ = 1 * (b + 1) := by rw [h1, one_mul])
      have h3 : c + 1 = a + 1 := by
        calc
          c + 1 = (a + 1) * ((a + 1)⁻¹ * (c + 1)) := (mul_inv_cancel_left₀ ha1' _).symm
          _ = a + 1 := by rw [h2, mul_one]
      exact hca (add_right_cancel h3)
    have he2_ne_c : e2 c ≠ c := by
      intro h
      have h1 : (a + 1)⁻¹ * (b + 1) * (c + 1) = c + 1 := by
        have := congrArg (· + 1) h
        simpa [e2, one_add_add_one] using this
      have h2 : (a + 1)⁻¹ * (b + 1) = 1 := mul_right_cancel₀ hc1' (by simpa using h1)
      have h3 : b + 1 = a + 1 := by
        calc
          b + 1 = (a + 1) * ((a + 1)⁻¹ * (b + 1)) := (mul_inv_cancel_left₀ ha1' _).symm
          _ = a + 1 := by rw [h2, mul_one]
      exact hba (add_right_cancel h3)
    have he2_ne_e1 : e2 c ≠ e1 c := by
      intro h
      have hmul : a * (a + 1) * e2 c = a * (a + 1) * e1 c := congrArg (a * (a + 1) * ·) h
      have hlhs : a * (a + 1) * e2 c = a * (a + 1) + a * (b + 1) * (c + 1) := by
        simp only [e2]
        field_simp
      have hrhs : a * (a + 1) * e1 c = (a + 1) * b * c := by
        simp only [e1]
        field_simp
      rw [hlhs, hrhs] at hmul
      have hfac : (a + b) * (a + c) = 0 := by
        have hzero : a * (a + 1) + a * (b + 1) * (c + 1) + (a + 1) * b * c = 0 :=
          CharTwo.add_eq_zero.mpr hmul
        have hpoly : a * (a + 1) + a * (b + 1) * (c + 1) + (a + 1) * b * c =
            (a + b) * (a + c) + 2 * (a + a * b * c) := by ring
        rw [hpoly, CharTwo.two_eq_zero, zero_mul, add_zero] at hzero
        exact hzero
      rcases mul_eq_zero.mp hfac with hab | hac
      · exact hba (CharTwo.add_eq_zero.mp hab).symm
      · exact hca (CharTwo.add_eq_zero.mp hac).symm
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h | h)
      · exact he2_0.mp h
      · exact (he2_ne_1 h).elim
      · exact (he2_ne_b h).elim
      · exact (he2_ne_c h).elim
      · exact (he2_ne_e1 h).elim
    · intro h
      exact Or.inl (he2_0.mpr h)
  have hsum_U : ((∑ c ∈ C, (Finset.univ \ U c).card : ℕ) : ℤ) =
      (∑ c ∈ C, ((q : ℤ) - ((T c).card : ℤ))) - ((q : ℤ) - 4) := by
    have hstep : ∀ c ∈ C, (((Finset.univ \ U c).card : ℕ) : ℤ) =
        ((q : ℤ) - ((T c).card : ℤ)) - (if c = c0 then 0 else 1) := by
      intro c hc
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hle : (U c).card ≤ q := Finset.card_le_univ _
      rw [Nat.cast_sub hle]
      by_cases hcc0 : c = c0
      · have hmem : e2 c ∈ T c := (he2_mem_T_iff c hc).mpr hcc0
        have hUeq : U c = T c := Finset.insert_eq_of_mem hmem
        rw [hUeq]
        simp [hcc0]
      · have hnmem : e2 c ∉ T c := fun h ↦ hcc0 ((he2_mem_T_iff c hc).mp h)
        have hUcard : (U c).card = (T c).card + 1 := Finset.card_insert_of_notMem hnmem
        simp only [hUcard, hcc0, ite_false, Nat.cast_add, Nat.cast_one]
        ring
    rw [Nat.cast_sum, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
    have hsum_ind : (∑ c ∈ C, (if c = c0 then (0 : ℤ) else 1)) = (q : ℤ) - 4 := by
      have h1 : (∑ c ∈ C, (if c = c0 then (0 : ℤ) else 1)) =
          (∑ c ∈ C, (1 : ℤ)) - ∑ c ∈ C, (if c = c0 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq' C c0, hC_card]
      simp only [hc0_mem, ite_true]
      omega
    rw [hsum_ind]
  have hT_card : ∀ c ∈ C,
      ((T c).card : ℤ) =
        5 - (if c = b then 1 else 0) - (if c = a * b⁻¹ then 1 else 0) := by
    intro c hc
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨hc0, hc1, hca⟩
    have he1_ne0 : e1 c ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero ha0) hb0) hc0
    have he1_neb : e1 c ≠ b := fun h ↦ hca (by
      have h1 : a⁻¹ * c = 1 := mul_right_cancel₀ hb0 (by
        calc
          a⁻¹ * c * b = a⁻¹ * b * c := by ring
          _ = 1 * b := by rw [one_mul]; exact h)
      calc
        c = a * (a⁻¹ * c) := (mul_inv_cancel_left₀ ha0 c).symm
        _ = a := by rw [h1, mul_one])
    have he1_nec : e1 c ≠ c := fun h ↦ hba (by
      have h1 : a⁻¹ * b = 1 := mul_right_cancel₀ hc0 (by simpa [e1] using h)
      calc
        b = a * (a⁻¹ * b) := (mul_inv_cancel_left₀ ha0 b).symm
        _ = a := by rw [h1, mul_one])
    have he1_eq1 : e1 c = 1 ↔ c = a * b⁻¹ := by
      simp only [e1]
      constructor
      · intro h
        have := congrArg (a * b⁻¹ * ·) h
        have hl : a * b⁻¹ * (a⁻¹ * b * c) = c := by field_simp
        rw [hl, mul_one] at this
        exact this
      · intro h
        rw [h]
        field_simp
    have h01b : ({0, 1, b} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hb1.symm]
      · simp [zero_ne_one, hb0.symm]
    have h01bc : (({0, 1, b, c} : Finset F).card : ℤ) = 4 - (if c = b then 1 else 0) := by
      have hswap : ({0, 1, b, c} : Finset F) = insert c {0, 1, b} := by
        ext x; simp [or_comm, or_left_comm, or_assoc]
      rw [hswap]
      by_cases hcb : c = b
      · rw [Finset.insert_eq_of_mem (by simp [hcb]), h01b]; simp [hcb]
      · rw [Finset.card_insert_of_notMem (by simp [hc0, hc1, hcb]), h01b]; simp [hcb]
    have hTswap : T c = insert (e1 c) {0, 1, b, c} := by
      ext x; simp [T, or_comm, or_left_comm, or_assoc]
    rw [hTswap]
    by_cases hcab : c = a * b⁻¹
    · have h1 : e1 c = 1 := he1_eq1.mpr hcab
      rw [Finset.insert_eq_of_mem (by simp [h1]), h01bc]
      simp only [hcab, ite_true]
      ring
    · have h1 : e1 c ≠ 1 := fun h ↦ hcab (he1_eq1.mp h)
      have hnmem : e1 c ∉ ({0, 1, b, c} : Finset F) := by
        simp [he1_ne0, h1, he1_neb, he1_nec]
      rw [Finset.card_insert_of_notMem hnmem, Nat.cast_add, Nat.cast_one, h01bc]
      simp only [hcab, ite_false]
      ring
  have hb_mem : b ∈ C := by simp [C, hb0, hb1, hba]
  have hab_mem : a * b⁻¹ ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mul_ne_zero ha0 (inv_ne_zero hb0), fun h ↦ hba ?_, fun h ↦ hb1 ?_⟩
    · calc
        b = 1 * b := (one_mul b).symm
        _ = a * b⁻¹ * b := by rw [h]
        _ = a := inv_mul_cancel_right₀ hb0 a
    · have h1 : b⁻¹ = 1 := mul_left_cancel₀ ha0 (by simpa using h)
      simpa using congrArg Inv.inv h1
  rw [hsum_U]
  have hsum_T : (∑ c ∈ C, ((q : ℤ) - ((T c).card : ℤ))) =
      ((q : ℤ) - 3) * ((q : ℤ) - 5) + 2 := by
    have hcongr : ∀ c ∈ C, ((q : ℤ) - ((T c).card : ℤ)) =
        ((q : ℤ) - 5) + (if c = b then (1 : ℤ) else 0) +
          (if c = a * b⁻¹ then (1 : ℤ) else 0) := by
      intro c hc
      rw [hT_card c hc]
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' C b,
      Finset.sum_ite_eq' C (a * b⁻¹), hC_card]
    simp only [hb_mem, hab_mem, ite_true]
    have hq3 : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by omega
    rw [hq3]
    ring
  rw [hsum_T]
  ring

private lemma isRepMatrix_three_eq {F : Type*} [Field F] {M : Matrix (Fin 3) (Fin 3) F}
    (hrep : IsRepMatrix M) :
    M = repMatrix (mat2 (M 1 1) (M 1 2) (M 2 1) (M 2 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hrep.zero_left, hrep.zero_right]

/-- **Theorem 6** (`Th_count_3_MDS`, `main.tex:615-746`): over any finite field `F` of cardinality
`2^m`, the count of all `3 × 3` representative MDS matrices is
`(2^m - 2)(2^m - 3)(2^{2m} - 9·2^m + 21)`. -/
theorem card_repMDS_three_char_two {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) :
    (Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsRepMatrix M ∧ IsMDSMatrix M } : ℤ) =
      ((2 ^ m : ℤ) - 2) * ((2 ^ m : ℤ) - 3) * ((2 ^ (2 * m) : ℤ) - 9 * (2 ^ m : ℤ) + 21) := by
  classical
  obtain ⟨hchar, hm⟩ := charP_two_of_card_eq_two_pow hcard
  let e : { M : Matrix (Fin 3) (Fin 3) F // IsRepMatrix M ∧ IsMDSMatrix M } ≃
      { t : (F × F) × (F × F) // RepMDS3Cond t.1.1 t.1.2 t.2.1 t.2.2 } :=
    { toFun := fun M ↦
        ⟨((M.1 1 1, M.1 1 2), (M.1 2 1, M.1 2 2)),
          (isMDSMatrix_repMatrix_mat2_iff _ _ _ _).mp (isRepMatrix_three_eq M.2.1 ▸ M.2.2)⟩
      invFun := fun t ↦
        ⟨repMatrix (mat2 t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2), by
          have hmds : IsMDSMatrix (repMatrix (mat2 t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2)) :=
            (isMDSMatrix_repMatrix_mat2_iff _ _ _ _).mpr t.2
          have hnz : HasAllNonzeroEntries (mat2 t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2) :=
            hmds.satisfiesRepConditions.isMDS.hasAllNonzeroEntries
          exact ⟨(isRepMatrix_repMatrix_iff _).mpr hnz, hmds⟩⟩
      left_inv := fun M ↦ Subtype.ext (isRepMatrix_three_eq M.2.1).symm
      right_inv := fun t ↦ by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set q : ℕ := Fintype.card F
  have hpow2 : (2 ^ (2 * m) : ℤ) = (2 ^ m : ℤ) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hqZ : (2 ^ m : ℤ) = (q : ℤ) := by exact_mod_cast hcard.symm
  rw [hpow2, hqZ]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hq2 : q = 2 := by simpa [q] using hcard
    have h0 : (Finset.univ.filter fun t : (F × F) × (F × F) ↦
        RepMDS3Cond t.1.1 t.1.2 t.2.1 t.2.2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ht
      rw [repMDS3Cond_iff] at ht
      have hcard3 : ({0, 1, t.1.1} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ht.2.1.symm]
        · simp [zero_ne_one, ht.1.symm]
      have hle : 3 ≤ q := hcard3 ▸ Finset.card_le_univ _
      omega
    rw [h0, hq2]
    norm_num
  · have hq4 : 4 ≤ q := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    let A : Finset F := Finset.univ \ ({0, 1} : Finset F)
    have hA_card : A.card = q - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)]
    let AB : Finset (F × F) :=
      Finset.univ.filter fun ab : F × F ↦ ab.1 ≠ 0 ∧ ab.1 ≠ 1 ∧ ab.2 ≠ 0 ∧ ab.2 ≠ 1 ∧ ab.2 ≠ ab.1
    have hAB_card : (AB.card : ℤ) = ((q : ℤ) - 2) * ((q : ℤ) - 3) := by
      have hbij : AB = (A.sigma fun a ↦ Finset.univ \ ({0, 1, a} : Finset F)).map
          ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
        ext ⟨a, b⟩
        simp only [AB, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
          Sigma.exists]
        constructor
        · rintro ⟨ha0, ha1, hb0, hb1, hba⟩
          exact ⟨a, b, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1, hba⟩⟩, rfl⟩
        · rintro ⟨a', b', ⟨⟨ha0, ha1⟩, ⟨hb0, hb1, hba⟩⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨ha0, ha1, hb0, hb1, hba⟩
      rw [hbij, Finset.card_map, Finset.card_sigma]
      have hinner : ∀ a ∈ A, (Finset.univ \ ({0, 1, a} : Finset F)).card = q - 3 := by
        intro a ha
        simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at ha
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm ha.2]
        · simp [zero_ne_one, Ne.symm ha.1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hA_card]
      have h2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have h3 : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by omega
      rw [Nat.cast_mul, h2, h3]
    have hsplit : (Finset.univ.filter fun t : (F × F) × (F × F) ↦
        RepMDS3Cond t.1.1 t.1.2 t.2.1 t.2.2).card =
        ∑ ab ∈ AB, (Finset.univ.filter fun cd : F × F ↦
          RepMDS3Cond ab.1 ab.2 cd.1 cd.2).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
      · intro ⟨ab, cd⟩ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hab : ab ∈ AB := by
          rw [repMDS3Cond_iff] at ht
          simp [AB, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.2.2.2.2.1]
        exact Finset.mem_sigma.mpr ⟨hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      · intro ⟨ab1, cd1⟩ _ ⟨ab2, cd2⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨ab, cd⟩ h
        rcases Finset.mem_sigma.mp h with ⟨_, h2⟩
        exact ⟨(ab, cd),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩, rfl⟩
    rw [hsplit, Nat.cast_sum]
    have hconst : ∀ ab ∈ AB,
        ((Finset.univ.filter fun cd : F × F ↦ RepMDS3Cond ab.1 ab.2 cd.1 cd.2).card : ℤ) =
          (q : ℤ) ^ 2 - 9 * (q : ℤ) + 21 := by
      intro ab hab
      simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have hfib := card_repMDS3_fiber hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfib
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hAB_card]

/-- **Corollary 3** (`cor:MDS_Count`, `main.tex:750-752`): over any finite field `F` of cardinality
`2^m`, the count of all `3 × 3` MDS matrices is
`(2^m - 1)^5(2^m - 2)(2^m - 3)(2^{2m} - 9·2^m + 21)`. -/
theorem card_mds_three_char_two {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) :
    (Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsMDSMatrix M } : ℤ) =
      ((2 ^ m : ℤ) - 1) ^ 5 * ((2 ^ m : ℤ) - 2) * ((2 ^ m : ℤ) - 3) *
        ((2 ^ (2 * m) : ℤ) - 9 * (2 ^ m : ℤ) + 21) := by
  have hm : 1 ≤ m := (charP_two_of_card_eq_two_pow hcard).2
  have h1le : 1 ≤ Fintype.card F := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [card_mdsMatrix_eq_pow_mul_card_repMDS, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub h1le, Nat.cast_one, hcard, Nat.cast_pow, Nat.cast_ofNat,
    card_repMDS_three_char_two hcard]
  ring

/-- Numerical specialization (`main.tex:818`): there are `6554730` MDS matrices of order `3` over
`𝔽_{2^3}`. -/
theorem card_mds_three_card_eight {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 8) :
    Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsMDSMatrix M } = 6554730 := by
  have h := card_mds_three_char_two (m := 3) (by simpa using hcard)
  norm_num at h
  exact_mod_cast h

/-- Numerical specialization (`main.tex:818`): there are `18381431250` MDS matrices of order `3`
over `𝔽_{2^4}`. -/
theorem card_mds_three_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsMDSMatrix M } = 18381431250 := by
  have h := card_mds_three_char_two (m := 4) (by simpa using hcard)
  norm_num at h
  exact_mod_cast h

end Theorem6AndCorollary3

/-! ### Lemma 3 (`lemma:inv_3_MDS_count`) and Corollary 4: Involutory & Non-involutory `3 × 3` -/

section Lemma3AndCorollary4

private lemma inv_repMatrix_mat2_char_two {F : Type*} [Field F] [CharP F 2]
    {a b c d : F} (hdet : (repMatrix (mat2 a b c d)).det ≠ 0) :
    let M₁ := repMatrix (mat2 a b c d)
    let Δ := M₁.det
    M₁⁻¹ = Δ⁻¹ • Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => a * d + b * c | 0, 1 => c + d | 0, 2 => a + b
      | 1, 0 => b + d         | 1, 1 => d + 1 | 1, 2 => b + 1
      | _, 0 => a + c         | _, 1 => c + 1 | _, _ => a + 1 := by
  intro M₁ Δ
  have hΔ : Δ ≠ 0 := hdet
  have hdet_eq : Δ = a * d + b * c + a + b + c + d := by
    change (repMatrix (mat2 a b c d)).det = _
    rw [det_repMatrix_eq_det_sub_allOnes, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, mat2_00, mat2_01, mat2_10, mat2_11, allOnesMatrix_apply,
      CharTwo.sub_eq_add]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    calc
      (a + 1) * (d + 1) + (b + 1) * (c + 1)
        = (a * d + b * c + a + b + c + d) + 2 := by ring
      _ = a * d + b * c + a + b + c + d := by rw [h2, add_zero]
  let A : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => a * d + b * c | 0, 1 => c + d | 0, 2 => a + b
    | 1, 0 => b + d         | 1, 1 => d + 1 | 1, 2 => b + 1
    | _, 0 => a + c         | _, 1 => c + 1 | _, _ => a + 1
  have hmulA : M₁ * A = Δ • (1 : Matrix (Fin 3) (Fin 3) F) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    fin_cases i <;> fin_cases j <;>
      simp only [M₁, A, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one, Fin.val_two, repMatrix_zero_left, repMatrix_zero_right,
        repMatrix_mat2_11, repMatrix_mat2_12, repMatrix_mat2_21, repMatrix_mat2_22,
        Matrix.one_apply, ↓reduceIte, Fin.reduceEq, zero_ne_one, one_ne_zero, one_mul, mul_one,
        mul_zero]
    · rw [hdet_eq]; ring
    · calc
        c + d + (d + 1) + (c + 1) = 2 * (c + d + 1) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · calc
        a + b + (b + 1) + (a + 1) = 2 * (a + b + 1) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · calc
        a * d + b * c + a * (b + d) + b * (a + c) = 2 * (a * b + a * d + b * c) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · rw [hdet_eq]; ring
    · calc
        a + b + a * (b + 1) + b * (a + 1) = 2 * (a + b + a * b) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · calc
        a * d + b * c + c * (b + d) + d * (a + c) = 2 * (a * d + b * c + c * d) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · calc
        c + d + c * (d + 1) + d * (c + 1) = 2 * (c + d + c * d) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · rw [hdet_eq]; ring
  have hmul : M₁ * (Δ⁻¹ • A) = 1 := by
    rw [Matrix.mul_smul, hmulA, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  have h := congrArg (M₁⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

private lemma isRepInvolutoryLiftable_mat2_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {a b c d : F} (hmds : IsMDSMatrix (repMatrix (mat2 a b c d))) :
    IsRepInvolutoryLiftable (repMatrix (mat2 a b c d)) ↔
      c = b ∧ b ^ 2 * (a + d + 1) = a * d := by
  set M₁ := repMatrix (mat2 a b c d)
  set Δ := M₁.det
  have hdet : Δ ≠ 0 := hmds.det_ne_zero
  have hcond := (isMDSMatrix_repMatrix_mat2_iff a b c d).mp hmds
  rw [repMDS3Cond_iff] at hcond
  rcases hcond with ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1, hba, hca, hdb, hdc, hd_abc, _⟩
  have hinv := inv_repMatrix_mat2_char_two hdet
  have hM00 : M₁ 0 0 = 1 := repMatrix_zero_left _ 0
  have hM01 : M₁ 0 1 = 1 := repMatrix_zero_left _ 1
  have hM02 : M₁ 0 2 = 1 := repMatrix_zero_left _ 2
  have hM10 : M₁ 1 0 = 1 := repMatrix_zero_right _ 1
  have hM20 : M₁ 2 0 = 1 := repMatrix_zero_right _ 2
  have hM11 : M₁ 1 1 = a := repMatrix_mat2_11 a b c d
  have hM12 : M₁ 1 2 = b := repMatrix_mat2_12 a b c d
  have hM21 : M₁ 2 1 = c := repMatrix_mat2_21 a b c d
  have hM22 : M₁ 2 2 = d := repMatrix_mat2_22 a b c d
  have hI00 : M₁⁻¹ 0 0 = Δ⁻¹ * (a * d + b * c) := by
    simpa [M₁, Δ] using congrFun (congrFun hinv 0) 0
  have hI01 : M₁⁻¹ 0 1 = Δ⁻¹ * (c + d) := by simpa [M₁, Δ] using congrFun (congrFun hinv 0) 1
  have hI02 : M₁⁻¹ 0 2 = Δ⁻¹ * (a + b) := by simpa [M₁, Δ] using congrFun (congrFun hinv 0) 2
  have hI10 : M₁⁻¹ 1 0 = Δ⁻¹ * (b + d) := by simpa [M₁, Δ] using congrFun (congrFun hinv 1) 0
  have hI11 : M₁⁻¹ 1 1 = Δ⁻¹ * (d + 1) := by simpa [M₁, Δ] using congrFun (congrFun hinv 1) 1
  have hI12 : M₁⁻¹ 1 2 = Δ⁻¹ * (b + 1) := by simpa [M₁, Δ] using congrFun (congrFun hinv 1) 2
  have hI20 : M₁⁻¹ 2 0 = Δ⁻¹ * (a + c) := by simpa [M₁, Δ] using congrFun (congrFun hinv 2) 0
  have hI21 : M₁⁻¹ 2 1 = Δ⁻¹ * (c + 1) := by simpa [M₁, Δ] using congrFun (congrFun hinv 2) 1
  have hI22 : M₁⁻¹ 2 2 = Δ⁻¹ * (a + 1) := by simpa [M₁, Δ] using congrFun (congrFun hinv 2) 2
  have h2z : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [isRepInvolutoryLiftable_iff]
  constructor
  · rintro ⟨-, α, hα, hmat⟩
    have h01_10 : M₁⁻¹ 0 1 = M₁⁻¹ 1 0 := by
      rw [hmat 0 1, hmat 1 0, hM01, hM10, mul_comm (α 0) (α 1)]
    rw [hI01, hI10] at h01_10
    have hcd_bd : c + d = b + d := mul_left_cancel₀ (inv_ne_zero hdet) h01_10
    have hcb : c = b := add_right_cancel hcd_bd
    refine ⟨hcb, ?_⟩
    have hα0sq : α 0 ^ 2 = Δ⁻¹ * (a * d + b ^ 2) := by
      have := hmat 0 0; rw [hI00, hM00, mul_one, hcb] at this; simpa [sq] using this.symm
    have hα1sq : α 1 ^ 2 = Δ⁻¹ * (d + 1) * a⁻¹ := by
      have := hmat 1 1; rw [hI11, hM11] at this
      have hsq : α 1 ^ 2 * a = Δ⁻¹ * (d + 1) := by simpa [sq] using this.symm
      calc
        α 1 ^ 2 = α 1 ^ 2 * a * a⁻¹ := (mul_inv_cancel_right₀ ha0 _).symm
        _ = Δ⁻¹ * (d + 1) * a⁻¹ := by rw [hsq]
    have hα01 : α 0 * α 1 = Δ⁻¹ * (b + d) := by
      have := hmat 1 0; rw [hI10, hM10, mul_one, mul_comm (α 1) (α 0)] at this; exact this.symm
    have hcomp : (α 0 * α 1) ^ 2 = α 0 ^ 2 * α 1 ^ 2 := by ring
    rw [hα01, hα0sq, hα1sq] at hcomp
    have hmul := congrArg (Δ ^ 2 * a * ·) hcomp
    have hl : Δ ^ 2 * a * (Δ⁻¹ * (b + d)) ^ 2 = a * (b ^ 2 + d ^ 2) := by
      have : (b + d) ^ 2 = b ^ 2 + d ^ 2 := CharTwo.add_sq b d
      rw [mul_pow, this]
      field_simp
    have hr : Δ ^ 2 * a * (Δ⁻¹ * (a * d + b ^ 2) * (Δ⁻¹ * (d + 1) * a⁻¹)) =
        (a * d + b ^ 2) * (d + 1) := by
      field_simp
    rw [hl, hr] at hmul
    have h0 : b ^ 2 * (a + d + 1) + a * d = 0 := by
      have hsub := CharTwo.add_eq_zero.mpr hmul
      have hpoly : a * (b ^ 2 + d ^ 2) + (a * d + b ^ 2) * (d + 1) =
          b ^ 2 * (a + d + 1) + a * d + 2 * (a * d ^ 2) := by ring
      rw [hpoly, h2z, zero_mul, add_zero] at hsub
      exact hsub
    exact CharTwo.add_eq_zero.mp h0
  · rintro ⟨hcb, hbeq⟩
    have hbij := bijective_sq_char_two (F := F)
    have h_ad_b2 : a * d + b ^ 2 ≠ 0 := by
      intro h0
      have heq : a * d = b ^ 2 := CharTwo.add_eq_zero.mp h0
      exact hd_abc (by
        rw [hcb]
        calc
          d = a⁻¹ * (a * d) := (inv_mul_cancel_left₀ ha0 d).symm
          _ = a⁻¹ * b ^ 2 := by rw [heq]
          _ = a⁻¹ * b * b := by ring)
    have hd1' : d + 1 ≠ 0 := fun h ↦ hd1 (CharTwo.add_eq_zero.mp h)
    have ha1' : a + 1 ≠ 0 := fun h ↦ ha1 (CharTwo.add_eq_zero.mp h)
    obtain ⟨α0, hα0sq⟩ := hbij.2 (Δ⁻¹ * (a * d + b ^ 2))
    obtain ⟨α1, hα1sq⟩ := hbij.2 (Δ⁻¹ * (d + 1) * a⁻¹)
    obtain ⟨α2, hα2sq⟩ := hbij.2 (Δ⁻¹ * (a + 1) * d⁻¹)
    dsimp only at hα0sq hα1sq hα2sq
    have hα0 : α0 ≠ 0 := fun h0 ↦
      mul_ne_zero (inv_ne_zero hdet) h_ad_b2 (by simpa [h0] using hα0sq.symm)
    have hα1 : α1 ≠ 0 := fun h0 ↦
      mul_ne_zero (mul_ne_zero (inv_ne_zero hdet) hd1') (inv_ne_zero ha0)
        (by simpa [h0] using hα1sq.symm)
    have hα2 : α2 ≠ 0 := fun h0 ↦
      mul_ne_zero (mul_ne_zero (inv_ne_zero hdet) ha1') (inv_ne_zero hd0)
        (by simpa [h0] using hα2sq.symm)
    have h01 : α0 * α1 = Δ⁻¹ * (b + d) := by
      apply hbij.1
      dsimp only
      rw [mul_pow, hα0sq, hα1sq, mul_pow, CharTwo.add_sq]
      field_simp
      have hzero : (a * d + b ^ 2) * (d + 1) + a * (b ^ 2 + d ^ 2) = 0 := by
        have h1 : (a * d + b ^ 2) * (d + 1) + a * (b ^ 2 + d ^ 2) =
            (b ^ 2 * (a + d + 1) + a * d) + 2 * (a * d ^ 2) := by ring
        rw [h1, hbeq, CharTwo.add_self_eq_zero, h2z, zero_mul, add_zero]
      exact CharTwo.add_eq_zero.mp hzero
    have h02 : α0 * α2 = Δ⁻¹ * (a + b) := by
      apply hbij.1
      dsimp only
      rw [mul_pow, hα0sq, hα2sq, mul_pow, CharTwo.add_sq]
      field_simp
      have hzero : (a * d + b ^ 2) * (a + 1) + d * (a ^ 2 + b ^ 2) = 0 := by
        have h1 : (a * d + b ^ 2) * (a + 1) + d * (a ^ 2 + b ^ 2) =
            (b ^ 2 * (a + d + 1) + a * d) + 2 * (a ^ 2 * d) := by ring
        rw [h1, hbeq, CharTwo.add_self_eq_zero, h2z, zero_mul, add_zero]
      exact CharTwo.add_eq_zero.mp hzero
    have h12 : α1 * α2 * b = Δ⁻¹ * (b + 1) := by
      apply hbij.1
      dsimp only
      rw [mul_pow, mul_pow, hα1sq, hα2sq, mul_pow, CharTwo.add_sq, one_pow]
      field_simp
      have hzero : (d + 1) * (a + 1) * b ^ 2 + d * a * (b ^ 2 + 1) = 0 := by
        have h1 : (d + 1) * (a + 1) * b ^ 2 + d * a * (b ^ 2 + 1) =
            (b ^ 2 * (a + d + 1) + a * d) + 2 * (a * d * b ^ 2) := by ring
        rw [h1, hbeq, CharTwo.add_self_eq_zero, h2z, zero_mul, add_zero]
      exact CharTwo.add_eq_zero.mp hzero
    let α : Fin 3 → F := ![α0, α1, α2]
    refine ⟨hdet, α, fun i ↦ by fin_cases i <;> simp [α, hα0, hα1, hα2], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hI00, hM00, hcb]; simpa [α, sq] using hα0sq.symm
    · rw [hI01, hM01, hcb]; simpa [α] using h01.symm
    · rw [hI02, hM02]; simpa [α] using h02.symm
    · rw [hI10, hM10]; simpa [α, mul_comm] using h01.symm
    · rw [hI11, hM11]; change Δ⁻¹ * (d + 1) = α1 * α1 * a
      rw [← sq, hα1sq, inv_mul_cancel_right₀ ha0]
    · rw [hI12, hM12]; simpa [α] using h12.symm
    · rw [hI20, hM20, hcb]; simpa [α, mul_comm] using h02.symm
    · rw [hI21, hM21, hcb]; simpa [α, mul_comm α2 α1] using h12.symm
    · rw [hI22, hM22]; change Δ⁻¹ * (a + 1) = α2 * α2 * d
      rw [← sq, hα2sq, inv_mul_cancel_right₀ hd0]

/-- Count of involutory-liftable `3 × 3` representative MDS matrices over `𝔽_{2^m}` is
`(2^m - 2)(2^m - 4)`. -/
theorem card_repInvolutoryMDS_three_char_two {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) :
    (Nat.card { M : Matrix (Fin 3) (Fin 3) F //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } : ℤ) =
      ((2 ^ m : ℤ) - 2) * ((2 ^ m : ℤ) - 4) := by
  classical
  obtain ⟨hchar, hm⟩ := charP_two_of_card_eq_two_pow hcard
  have hbij := bijective_sq_char_two (F := F)
  let sqEquiv : F ≃ F := Equiv.ofBijective (fun x : F ↦ x ^ 2) hbij
  have hsq_symm_sq : ∀ x : F, (sqEquiv.symm x) ^ 2 = x := fun x ↦ sqEquiv.apply_symm_apply x
  let AD := { p : F × F // p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1 }
  let e : { M : Matrix (Fin 3) (Fin 3) F //
      IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } ≃ AD :=
    { toFun := fun M ↦
        have hrep : M.1 = repMatrix (mat2 (M.1 1 1) (M.1 1 2) (M.1 2 1) (M.1 2 2)) :=
          isRepMatrix_three_eq M.2.1
        have hmds : IsMDSMatrix (repMatrix (mat2 (M.1 1 1) (M.1 1 2) (M.1 2 1) (M.1 2 2))) :=
          hrep ▸ M.2.2.1
        have hcond := (isMDSMatrix_repMatrix_mat2_iff _ _ _ _).mp hmds
        have hlift := (isRepInvolutoryLiftable_mat2_iff hmds).mp (hrep ▸ M.2.2.2)
        ⟨(M.1 1 1, M.1 2 2), by
          rw [repMDS3Cond_iff] at hcond
          rcases hcond with ⟨ha0, ha1, hb0, hb1, _, _, hd0, hd1, hba, _, hdb, _, _, _⟩
          have hda : M.1 2 2 ≠ M.1 1 1 := fun heq ↦ by
            have h1 : M.1 1 1 + M.1 2 2 + 1 = 1 := by
              rw [heq, CharTwo.add_self_eq_zero, zero_add]
            have hsq : M.1 1 2 ^ 2 = M.1 1 1 ^ 2 := by
              have hb2 := hlift.2
              rw [h1, mul_one, heq] at hb2
              simpa [sq] using hb2
            exact hba (hbij.1 hsq)
          have hda1 : M.1 2 2 ≠ M.1 1 1 + 1 := fun heq ↦ by
            have h0 : M.1 1 1 + M.1 2 2 + 1 = 0 := by
              rw [heq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]
            have hmul0 : M.1 1 1 * M.1 2 2 = 0 := by
              simpa [h0] using hlift.2.symm
            exact mul_ne_zero ha0 hd0 hmul0
          exact ⟨ha0, ha1, hd0, hd1, hda, hda1⟩⟩
      invFun := fun ⟨⟨a, d⟩, ha0, ha1, hd0, hd1, hda, hda1⟩ ↦
        have had1 : a + d + 1 ≠ 0 := fun h0 ↦ hda1 (by
          have := CharTwo.add_eq_zero.mp (show d + (a + 1) = 0 by
            simpa [add_comm, add_left_comm, add_assoc] using h0)
          exact this)
        let b : F := sqEquiv.symm (a * d * (a + d + 1)⁻¹)
        have hb2 : b ^ 2 = a * d * (a + d + 1)⁻¹ := hsq_symm_sq _
        have hbeq : b ^ 2 * (a + d + 1) = a * d := by
          rw [hb2, inv_mul_cancel_right₀ had1]
        have hb0 : b ≠ 0 := fun h0 ↦ by
          have : a * d = 0 := by simpa [h0] using hbeq.symm
          exact mul_ne_zero ha0 hd0 this
        have hb1 : b ≠ 1 := fun h1 ↦ by
          have hmul : a + d + 1 = a * d := by simpa [h1] using hbeq
          have hprod : (a + 1) * (d + 1) = 0 := by
            have : (a + 1) * (d + 1) = a * d + (a + d + 1) := by ring
            rw [this, hmul, CharTwo.add_self_eq_zero]
          rcases mul_eq_zero.mp hprod with h | h
          · exact ha1 (CharTwo.add_eq_zero.mp h)
          · exact hd1 (CharTwo.add_eq_zero.mp h)
        have hba : b ≠ a := fun h ↦ by
          have hmul : a ^ 2 * (a + d + 1) = a * d := by simpa [h] using hbeq
          have hprod : a * (a + 1) * (a + d) = 0 := by
            have h0 := CharTwo.add_eq_zero.mpr hmul
            have hpoly : a ^ 2 * (a + d + 1) + a * d = a * (a + 1) * (a + d) := by ring
            rwa [hpoly] at h0
          rcases mul_eq_zero.mp hprod with h' | h'
          · rcases mul_eq_zero.mp h' with ha' | ha1'
            · exact ha0 ha'
            · exact ha1 (CharTwo.add_eq_zero.mp ha1')
          · exact hda (CharTwo.add_eq_zero.mp h').symm
        have hdb : d ≠ b := fun h ↦ by
          have hmul : d ^ 2 * (a + d + 1) = a * d := by simpa [← h] using hbeq
          have hprod : d * (d + 1) * (d + a) = 0 := by
            have h0 := CharTwo.add_eq_zero.mpr hmul
            have hpoly : d ^ 2 * (a + d + 1) + a * d = d * (d + 1) * (d + a) := by ring
            rwa [hpoly] at h0
          rcases mul_eq_zero.mp hprod with h' | h'
          · rcases mul_eq_zero.mp h' with hd' | hd1'
            · exact hd0 hd'
            · exact hd1 (CharTwo.add_eq_zero.mp hd1')
          · exact hda (CharTwo.add_eq_zero.mp h')
        have had_ne1 : a + d + 1 ≠ 1 := fun h ↦ hda (by
          have h0 : a + d = 0 := by
            have h' := congrArg (· + 1) h
            rwa [add_one_add_one, CharTwo.add_self_eq_zero] at h'
          exact (CharTwo.add_eq_zero.mp h0).symm)
        have hd_abc : d ≠ a⁻¹ * b * b := fun h ↦ had_ne1 (by
          have h1 : a * d = b ^ 2 := by
            calc
              a * d = a * (a⁻¹ * b * b) := by rw [h]
              _ = (a * a⁻¹) * (b * b) := by ring
              _ = b ^ 2 := by rw [mul_inv_cancel₀ ha0, one_mul, sq]
          have hb2ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
          exact mul_left_cancel₀ hb2ne (by rw [hbeq, h1, mul_one]))
        have ha1' : a + 1 ≠ 0 := fun h ↦ ha1 (CharTwo.add_eq_zero.mp h)
        have hd1' : d + 1 ≠ 0 := fun h ↦ hd1 (CharTwo.add_eq_zero.mp h)
        have hd_add : d + 1 ≠ (a + 1)⁻¹ * (b + 1) * (b + 1) := fun h ↦ had_ne1 (by
          have h1 : (a + 1) * (d + 1) = (b + 1) ^ 2 := by
            calc
              (a + 1) * (d + 1) = (a + 1) * ((a + 1)⁻¹ * (b + 1) * (b + 1)) := by rw [h]
              _ = ((a + 1) * (a + 1)⁻¹) * ((b + 1) * (b + 1)) := by ring
              _ = (b + 1) ^ 2 := by rw [mul_inv_cancel₀ ha1', one_mul, sq]
          have h2 : (b + 1) ^ 2 * (a + d + 1) = (a + 1) * (d + 1) := by
            rw [CharTwo.add_sq, one_pow, add_mul, one_mul, hbeq]
            ring
          rw [← h1] at h2
          exact mul_left_cancel₀ (mul_ne_zero ha1' hd1') (by simpa using h2))
        have hmds : IsMDSMatrix (repMatrix (mat2 a b b d)) :=
          (isMDSMatrix_repMatrix_mat2_iff a b b d).mpr
            ⟨ha0, ha1, hb0, hb1, hb0, hb1, hd0, hd1, hba, hba, hdb, hdb, hd_abc, hd_add⟩
        have hrep : IsRepMatrix (repMatrix (mat2 a b b d)) :=
          (isRepMatrix_repMatrix_iff _).mpr hmds.satisfiesRepConditions.isMDS.hasAllNonzeroEntries
        have hlift : IsRepInvolutoryLiftable (repMatrix (mat2 a b b d)) :=
          (isRepInvolutoryLiftable_mat2_iff hmds).mpr ⟨rfl, hbeq⟩
        ⟨repMatrix (mat2 a b b d), hrep, hmds, hlift⟩
      left_inv := fun M ↦ by
        apply Subtype.ext
        have hrep : M.1 = repMatrix (mat2 (M.1 1 1) (M.1 1 2) (M.1 2 1) (M.1 2 2)) :=
          isRepMatrix_three_eq M.2.1
        have hmds : IsMDSMatrix (repMatrix (mat2 (M.1 1 1) (M.1 1 2) (M.1 2 1) (M.1 2 2))) :=
          hrep ▸ M.2.2.1
        have hlift := (isRepInvolutoryLiftable_mat2_iff hmds).mp (hrep ▸ M.2.2.2)
        have had1 : M.1 1 1 + M.1 2 2 + 1 ≠ 0 := fun h0 ↦ by
          have hm0 : M.1 1 1 * M.1 2 2 = 0 := by simpa [h0] using hlift.2.symm
          exact mul_ne_zero (M.2.1.entry_ne_zero 1 1) (M.2.1.entry_ne_zero 2 2) hm0
        have hb_eq : sqEquiv.symm (M.1 1 1 * M.1 2 2 * (M.1 1 1 + M.1 2 2 + 1)⁻¹) = M.1 1 2 := by
          apply hbij.1
          dsimp only
          rw [hsq_symm_sq]
          exact ((eq_mul_inv_iff_mul_eq₀ had1).mpr hlift.2).symm
        calc
          repMatrix (mat2 (M.1 1 1)
              (sqEquiv.symm (M.1 1 1 * M.1 2 2 * (M.1 1 1 + M.1 2 2 + 1)⁻¹))
              (sqEquiv.symm (M.1 1 1 * M.1 2 2 * (M.1 1 1 + M.1 2 2 + 1)⁻¹)) (M.1 2 2))
            = repMatrix (mat2 (M.1 1 1) (M.1 1 2) (M.1 2 1) (M.1 2 2)) := by
              rw [hb_eq, hlift.1]
          _ = M.1 := hrep.symm
      right_inv := fun ⟨⟨a, d⟩, _⟩ ↦ by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set q : ℕ := Fintype.card F
  have hqZ : (2 ^ m : ℤ) = (q : ℤ) := by exact_mod_cast hcard.symm
  rw [hqZ]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hq2 : q = 2 := by simpa [q] using hcard
    have h0 : (Finset.univ.filter fun p : F × F ↦
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have hcard3 : ({0, 1, p.1} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hp.2.1.symm]
        · simp [zero_ne_one, hp.1.symm]
      have hle : 3 ≤ q := hcard3 ▸ Finset.card_le_univ _
      omega
    rw [h0, hq2]
    norm_num
  · have hq4 : 4 ≤ q := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    let A : Finset F := Finset.univ \ ({0, 1} : Finset F)
    have hA_card : A.card = q - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)]
    have hbij_fin : (Finset.univ.filter fun p : F × F ↦
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1) =
        (A.sigma fun a ↦ Finset.univ \ ({0, 1, a, a + 1} : Finset F)).map
          ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
      ext ⟨a, d⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
        Sigma.exists]
      constructor
      · rintro ⟨ha0, ha1, hd0, hd1, hda, hda1⟩
        exact ⟨a, d, ⟨⟨ha0, ha1⟩, ⟨hd0, hd1, hda, hda1⟩⟩, rfl⟩
      · rintro ⟨a', d', ⟨⟨ha0, ha1⟩, ⟨hd0, hd1, hda, hda1⟩⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨ha0, ha1, hd0, hd1, hda, hda1⟩
    rw [hbij_fin, Finset.card_map, Finset.card_sigma]
    have hinner : ∀ a ∈ A, (Finset.univ \ ({0, 1, a, a + 1} : Finset F)).card = q - 4 := by
      intro a ha
      simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at ha
      have ha1_ne0 : a + 1 ≠ 0 := fun h ↦ ha.2 (CharTwo.add_eq_zero.mp h)
      have ha1_ne1 : a + 1 ≠ 1 := fun h ↦ ha.1 (by simpa using h)
      have ha1_nea : a + 1 ≠ a := fun h ↦ by simp at h
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm ha1_nea]
      · simp [Ne.symm ha.2, Ne.symm ha1_ne1]
      · simp [zero_ne_one, Ne.symm ha.1, Ne.symm ha1_ne0]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hA_card]
    have h2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    have h4 : ((q - 4 : ℕ) : ℤ) = (q : ℤ) - 4 := by omega
    rw [Nat.cast_mul, h2, h4]

/-- **Lemma 3** (`lemma:inv_3_MDS_count`, `main.tex:756-758`; proved unconditionally under standard
Lean axioms): over any finite field `F` of cardinality `2^m`, the number of all `3 × 3` involutory
MDS matrices is `(2^m - 1)^2(2^m - 2)(2^m - 4)`. -/
theorem card_involutoryMDS_three_char_two {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) :
    (Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsInvolutory M ∧ IsMDSMatrix M } : ℤ) =
      ((2 ^ m : ℤ) - 1) ^ 2 * ((2 ^ m : ℤ) - 2) * ((2 ^ m : ℤ) - 4) := by
  obtain ⟨hchar, hm⟩ := charP_two_of_card_eq_two_pow hcard
  have h1le : 1 ≤ Fintype.card F := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub h1le, Nat.cast_one, hcard, Nat.cast_pow, Nat.cast_ofNat,
    card_repInvolutoryMDS_three_char_two hcard]
  ring

/-- **Corollary 4** (`main.tex:762-764`): over any finite field `F` of cardinality `2^m`, the
number of all `3 × 3` non-involutory MDS matrices is
`(2^m - 1)^2(2^m - 2)(2^{6m} - 15·2^{5m} + 87·2^{4m} - 244·2^{3m} + 345·2^{2m} - 238·2^m + 67)`.
-/
theorem card_nonInvolutoryMDS_three_char_two {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) :
    (Nat.card { M : Matrix (Fin 3) (Fin 3) F // ¬ IsInvolutory M ∧ IsMDSMatrix M } : ℤ) =
      ((2 ^ m : ℤ) - 1) ^ 2 * ((2 ^ m : ℤ) - 2) *
        ((2 ^ (6 * m) : ℤ) - 15 * (2 ^ (5 * m) : ℤ) + 87 * (2 ^ (4 * m) : ℤ) -
          244 * (2 ^ (3 * m) : ℤ) + 345 * (2 ^ (2 * m) : ℤ) - 238 * (2 ^ m : ℤ) + 67) := by
  classical
  have hpart :
      Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsInvolutory M ∧ IsMDSMatrix M } +
      Nat.card { M : Matrix (Fin 3) (Fin 3) F // ¬ IsInvolutory M ∧ IsMDSMatrix M } =
      Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsMDSMatrix M } := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint
        (Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) F ↦ IsInvolutory M ∧ IsMDSMatrix M)
        (Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) F ↦ ¬ IsInvolutory M ∧ IsMDSMatrix M) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext M
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hpartZ :
      (Nat.card { M : Matrix (Fin 3) (Fin 3) F // ¬ IsInvolutory M ∧ IsMDSMatrix M } : ℤ) =
        (Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsMDSMatrix M } : ℤ) -
        (Nat.card { M : Matrix (Fin 3) (Fin 3) F // IsInvolutory M ∧ IsMDSMatrix M } : ℤ) := by
    omega
  rw [hpartZ, card_mds_three_char_two hcard, card_involutoryMDS_three_char_two hcard]
  have hp2 : (2 ^ (2 * m) : ℤ) = (2 ^ m : ℤ) ^ 2 := by rw [mul_comm, pow_mul]
  have hp3 : (2 ^ (3 * m) : ℤ) = (2 ^ m : ℤ) ^ 3 := by rw [mul_comm, pow_mul]
  have hp4 : (2 ^ (4 * m) : ℤ) = (2 ^ m : ℤ) ^ 4 := by rw [mul_comm, pow_mul]
  have hp5 : (2 ^ (5 * m) : ℤ) = (2 ^ m : ℤ) ^ 5 := by rw [mul_comm, pow_mul]
  have hp6 : (2 ^ (6 * m) : ℤ) = (2 ^ m : ℤ) ^ 6 := by rw [mul_comm, pow_mul]
  rw [hp2, hp3, hp4, hp5, hp6]
  ring

end Lemma3AndCorollary4

end Papers.arxiv_2403_10372
