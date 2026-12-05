module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_13339.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.SourourFactorization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.SL2Commutators
import Papers.arxiv_2409_13339.UnipotentPrelims
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Commutators of `U_2`-Matrices in `SL_2(F)` over Fields of Size at Least Four

Formalizes the Section 3.2 results (`prop:perfsq`, `-1perfectsquare`, `thm:SL2`, `thm:-I_2`,
`cor:SL2`) of Dela Rosa and Santos (`arXiv:2409.13339`): every matrix in `SL_2(F)` for
`|F| ≥ 4` is a product of at most three commutators of `U_2`-matrices, and at most two in
characteristic `2` or in characteristic `≠ 2` precisely when `-1` is a sum of two nonzero squares.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups Polynomial

private lemma isProdAtMostCommutators_one_of_comm {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentCommutator 2 A) :
    IsProdAtMostCommutators 2 1 A :=
  isProdAtMostCommutators_iff.mpr ⟨1, le_rfl, isProdOfCommutators_one_iff.mpr hA⟩

/-! ### 1. Field cardinality, squares, and `-I_2` (`prop:perfsq`, `-1perfectsquare`) -/

section FieldCardinalityAndSquares

private lemma fintype_card_ne_four_of_two_ne_zero {F : Type*} [Field F] [Fintype F]
    (hchar : (2 : F) ≠ 0) : Fintype.card F ≠ 4 := by
  intro hcard
  obtain ⟨p, hcharp, n, hp, hpow⟩ := FiniteField.card' (K := F)
  have hp_dvd : p ∣ 2 ^ 2 := by
    have h4 : p ^ (n : ℕ) = 2 ^ 2 := by rw [← hpow, hcard]; norm_num
    rw [← h4]
    exact dvd_pow_self p n.pos.ne'
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 |>.resolve_left hp.ne_one
  have hchar2 : CharP F 2 := hp2 ▸ hcharp
  have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  exact hchar h2zero

private lemma five_le_card_of_four_le_of_two_ne_zero {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (hchar : (2 : F) ≠ 0) : 5 ≤ ENat.card F := by
  by_contra hlt
  push Not at hlt
  have hlt_top : ENat.card F < ⊤ := lt_trans hlt (by decide)
  have hfin : Finite F := ENat.card_lt_top.mp hlt_top
  let := Fintype.ofFinite F
  rw [ENat.card_eq_coe_fintype_card] at h4 hlt
  have h4n : 4 ≤ Fintype.card F := Nat.cast_le.mp h4
  have h5n : Fintype.card F < 5 := Nat.cast_lt.mp hlt
  have hfc : Fintype.card F = 4 := by omega
  exact fintype_card_ne_four_of_two_ne_zero hchar hfc

private lemma card_eq_five_props {F : Type*} [Field F] (h5 : ENat.card F = 5) :
    (2 : F) ≠ 0 ∧ (5 : F) = 0 ∧ (-1 : F) = (2 : F) ^ 2 := by
  have hlt : ENat.card F < ⊤ := by rw [h5]; decide
  have hfin : Finite F := ENat.card_lt_top.mp hlt
  let := Fintype.ofFinite F
  have hfc : Fintype.card F = 5 := by
    have h := ENat.card_eq_coe_fintype_card (α := F)
    rw [h5] at h
    exact Nat.cast_injective h.symm
  let e : ZMod 5 ≃+* F := ZMod.ringEquivOfPrime F (by decide : Nat.Prime 5) hfc
  have h2e : e (2 : ZMod 5) = (2 : F) := map_ofNat e 2
  have h5e : e (5 : ZMod 5) = (5 : F) := map_ofNat e 5
  have hneg1e : e (-1 : ZMod 5) = (-1 : F) := by rw [map_neg, map_one]
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hz : (2 : ZMod 5) = 0 := e.injective (by rw [h2e, e.map_zero, h2])
    exact absurd hz (by decide)
  have h5z : (5 : F) = 0 := by
    have h := congrArg e (by decide : (5 : ZMod 5) = 0)
    rwa [h5e, e.map_zero] at h
  have hneg1 : (-1 : F) = (2 : F) ^ 2 := by
    have h := congrArg e (by decide : (-1 : ZMod 5) = (2 : ZMod 5) ^ 2)
    rwa [hneg1e, map_pow, h2e] at h
  exact ⟨h2ne, h5z, hneg1⟩

/-- **Lemma `prop:perfsq`**: if `|F| ∉ {2, 3, 5}`, then there exists `b : F` with `b ≠ 0` and
`b ^ 2 ≠ (b ^ 2)⁻¹`. -/
theorem exists_sq_ne_sq_inv {F : Type*} [Field F]
    (h2 : ENat.card F ≠ 2) (h3 : ENat.card F ≠ 3) (h5 : ENat.card F ≠ 5) :
    ∃ b : F, b ≠ 0 ∧ b ^ 2 ≠ (b ^ 2)⁻¹ := by
  classical
  by_contra hcon
  push Not at hcon
  have hpow4 : ∀ x : F, x ≠ 0 → x ^ 4 = 1 := by
    intro x hx
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 * (x ^ 2)⁻¹ := by nth_rw 2 [hcon x hx]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hx)
  let p : F[X] := (Polynomial.X : F[X]) ^ 4 - Polynomial.C 1
  have hp_deg : 0 < ((Polynomial.X : F[X]) ^ 4).degree := by
    rw [Polynomial.degree_X_pow]
    exact by decide
  have hx_mem : ∀ x : F, x ≠ 0 → x ∈ p.roots := fun x hx ↦
    (Polynomial.mem_roots_sub_C hp_deg).mpr (by simpa using hpow4 x hx)
  let f : F → Option {x : F // x ∈ p.roots.toFinset} :=
    fun x ↦ if hx : x = 0 then none else some ⟨x, Multiset.mem_toFinset.mpr (hx_mem x hx)⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · rw [hx, hy]
    · simp [f, hx, hy] at hxy
    · simp [f, hx, hy] at hxy
    · simp only [f, hx, hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hxy
      exact hxy
  have hfin : Finite F := Finite.of_injective f hf_inj
  let := Fintype.ofFinite F
  have hcard_roots : Multiset.card p.roots ≤ 4 :=
    Polynomial.card_roots_X_pow_sub_C (R := F) (by decide : 0 < 4) (1 : F)
  have hcard_le5 : Fintype.card F ≤ 5 := by
    have hle := Fintype.card_le_of_injective f hf_inj
    have hopt : Fintype.card (Option {x : F // x ∈ p.roots.toFinset}) =
        p.roots.toFinset.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hfinset : p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    omega
  by_cases hchar : (2 : F) = 0
  · have hx01 : ∀ x : F, x = 0 ∨ x = 1 := by
      intro x
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have h1 : x ^ 4 - 1 = 0 := sub_eq_zero.mpr (hpow4 x hx)
        have hsub4 : ((x - 1) ^ 2) ^ 2 = 0 := by
          have hid : ((x - 1) ^ 2) ^ 2 =
              (x ^ 4 - 1) + 2 * (-2 * x ^ 3 + 3 * x ^ 2 - 2 * x + 1) := by ring
          rw [hid, h1, hchar, zero_mul, zero_add]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hsub4))
    have hle2 : Fintype.card F ≤ 2 := by
      have huniv : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ by
        rcases hx01 x with rfl | rfl <;> simp
      calc
        Fintype.card F = (Finset.univ : Finset F).card := rfl
        _ ≤ ({0, 1} : Finset F).card := Finset.card_le_card huniv
        _ ≤ 2 := Finset.card_le_two
    have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    have hfc : Fintype.card F = 2 := by omega
    have he : ENat.card F = 2 := by rw [ENat.card_eq_coe_fintype_card, hfc]; rfl
    exact h2 he
  · have hge3 : 3 ≤ Fintype.card F := by
      have hn1_ne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have h1_ne_n1 : (1 : F) ≠ -1 := fun h ↦
        hchar (by linear_combination h)
      let s : Finset F := insert 0 (insert 1 {-1})
      have hs_card : s.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h1_ne_n1
        · simp [hn1_ne0.symm]
      calc
        3 = s.card := hs_card.symm
        _ ≤ (Finset.univ : Finset F).card := Finset.card_le_univ s
        _ = Fintype.card F := rfl
    have hne4 : Fintype.card F ≠ 4 := fintype_card_ne_four_of_two_ne_zero hchar
    have h35 : Fintype.card F = 3 ∨ Fintype.card F = 5 := by omega
    rcases h35 with hfc | hfc
    · exact h3 (by rw [ENat.card_eq_coe_fintype_card, hfc]; rfl)
    · exact h5 (by rw [ENat.card_eq_coe_fintype_card, hfc]; rfl)

/-- **Proposition `-1perfectsquare`**: if `|F| ∉ {2, 3, 5}` and `-1` is a square in `F`, then
`-I_2` is a product of at most two commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_neg_one_of_isSquare {F : Type*} [Field F]
    (h2 : ENat.card F ≠ 2) (h3 : ENat.card F ≠ 3) (h5 : ENat.card F ≠ 5)
    (hsq : ∃ a : F, (-1 : F) = a ^ 2) :
    IsProdAtMostCommutators 2 2 (-1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨a, ha⟩ := hsq
  obtain ⟨b, hb0, hb2⟩ := exists_sq_ne_sq_inv h2 h3 h5
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, sq, mul_zero] at ha
    exact one_ne_zero (by linear_combination -ha)
  have hb2_ne0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hb2_ne1 : b ^ 2 ≠ 1 := fun h ↦ hb2 (by rw [h, inv_one])
  have hb2_nen1 : b ^ 2 ≠ -1 := fun h ↦ hb2 (by rw [h, inv_neg, inv_one])
  have hc1 : IsUnipotentCommutator 2 (Matrix.diagonal ![b ^ 2, (b ^ 2)⁻¹]) :=
    (isUnipotentCommutator_two_diagonal_fin_two_iff hb2_ne0 hb2_ne1 hb2_nen1).mpr ⟨b, rfl⟩
  let c : F := a * b⁻¹
  have hc_eq : c ^ 2 = -(b ^ 2)⁻¹ := by
    calc
      (a * b⁻¹) ^ 2 = a ^ 2 * (b ^ 2)⁻¹ := by ring
      _ = (-1) * (b ^ 2)⁻¹ := by rw [← ha]
      _ = -(b ^ 2)⁻¹ := by ring
  have hc2_ne0 : c ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero ha0 (inv_ne_zero hb0))
  have hc2_ne1 : c ^ 2 ≠ 1 := by
    intro h
    rw [hc_eq] at h
    have hinv : (b ^ 2)⁻¹ = -1 := by linear_combination -h
    exact hb2_nen1 (by rw [← inv_inv (b ^ 2), hinv, inv_neg, inv_one])
  have hc2_nen1 : c ^ 2 ≠ -1 := by
    intro h
    rw [hc_eq] at h
    have hinv : (b ^ 2)⁻¹ = 1 := by linear_combination -h
    exact hb2_ne1 (by rw [← inv_inv (b ^ 2), hinv, inv_one])
  have hc2 : IsUnipotentCommutator 2 (Matrix.diagonal ![c ^ 2, (c ^ 2)⁻¹]) :=
    (isUnipotentCommutator_two_diagonal_fin_two_iff hc2_ne0 hc2_ne1 hc2_nen1).mpr ⟨c, rfl⟩
  have hprod : Matrix.diagonal ![b ^ 2, (b ^ 2)⁻¹] * Matrix.diagonal ![c ^ 2, (c ^ 2)⁻¹] =
      (-1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc_eq, hb2_ne0]
  rw [← hprod]
  exact isProdAtMostCommutators_mul
    (isProdAtMostCommutators_one_of_comm hc1) (isProdAtMostCommutators_one_of_comm hc2)

end FieldCardinalityAndSquares

/-! ### 2. Nonscalar matrices and `-I_2` (`thm:SL2`, `thm:-I_2`) -/

section NonscalarAndNegId

private lemma jordan_two_one_two_commutators_of_card_five {F : Type*} [Field F]
    (h5 : ENat.card F = 5) :
    IsProdAtMostCommutators 2 2 (upperJordanBlock 2 (1 : F)) := by
  obtain ⟨h2ne, h5z, _⟩ := card_eq_five_props h5
  let D : Matrix (Fin 2) (Fin 2) F := mat2 (-1) 2 0 (-1)
  have hDdet : D.det = 1 := by rw [mat2_det]; ring
  have hDns : D ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [mat2_mem_range_scalar_iff]
    exact fun ⟨h01, _⟩ ↦ h2ne h01
  have hDtr : D.trace = 2 + (1 : F) ^ 2 := by
    rw [mat2_trace]
    linear_combination -h5z
  have hDc : IsUnipotentCommutator 2 D :=
    (isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hDdet hDns).mpr
      ⟨1, one_ne_zero, hDtr⟩
  have hD2c : IsProdAtMostCommutators 2 2 (D ^ 2) := by
    rw [sq]
    exact isProdAtMostCommutators_mul
      (isProdAtMostCommutators_one_of_comm hDc) (isProdAtMostCommutators_one_of_comm hDc)
  have hD2_eq : D ^ 2 = mat2 1 (-4) 0 1 := by
    rw [sq, mat2_mul, mat2_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hD2tri : (D ^ 2).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hD2_eq] at hij ⊢
  have hD2diag : ∀ i, (D ^ 2) i i = 1 := fun i ↦ by
    fin_cases i <;> simp [hD2_eq]
  have hD2sup : ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 → (D ^ 2) i j = -4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [hD2_eq]
  have h4ne : (-4 : F) ≠ 0 := by
    have h4 : (-4 : F) = -(2 * 2) := by ring
    rw [h4]
    exact neg_ne_zero.mpr (mul_ne_zero h2ne h2ne)
  have hsim : IsSimilar (D ^ 2) (upperJordanBlock 2 (1 : F)) :=
    Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero (D ^ 2) hD2tri 1 (-4)
      hD2diag hD2sup h4ne
  exact isProdAtMostCommutators_of_isSimilar hsim hD2c

private lemma neg_jordan_two_neg_one_two_commutators_of_card_five {F : Type*} [Field F]
    (h5 : ENat.card F = 5) :
    IsProdAtMostCommutators 2 2 (-upperJordanBlock 2 (-1 : F)) := by
  let J1 : SL(2, F) := ⟨upperJordanBlock 2 (1 : F), by
    rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]; ring⟩
  have hJ1 : IsProdAtMostCommutators 2 2 (J1 : Matrix (Fin 2) (Fin 2) F) :=
    jordan_two_one_two_commutators_of_card_five h5
  have hJ1inv : ((J1⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      -upperJordanBlock 2 (-1 : F) := by
    have hmul : (J1 : Matrix (Fin 2) (Fin 2) F) * (-upperJordanBlock 2 (-1 : F)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J1, Matrix.mul_apply, Fin.sum_univ_two, upperJordanBlock_apply]
    have hcoei : ((J1⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
        (J1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    calc
      ((J1⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
          ((J1⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
            ((J1 : Matrix (Fin 2) (Fin 2) F) * (-upperJordanBlock 2 (-1 : F))) := by
        rw [hmul, mul_one]
      _ = (((J1⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
            (J1 : Matrix (Fin 2) (Fin 2) F)) * (-upperJordanBlock 2 (-1 : F)) :=
        (mul_assoc _ _ _).symm
      _ = -upperJordanBlock 2 (-1 : F) := by rw [hcoei, one_mul]
  rw [← hJ1inv]
  have hinv : IsProdAtMostCommutators 2 2 ((SpecialLinearGroup.toGL J1)⁻¹ : GL (Fin 2) F).val :=
    (isProdAtMostCommutators_inv_iff (SpecialLinearGroup.toGL J1)).mpr hJ1
  simpa [← map_inv] using hinv

private lemma factor_case_of_card_five {F : Type*} [Field F]
    {M U : Matrix (Fin 2) (Fin 2) F} (hsim : IsSimilar M U) (hUtri : U.IsUpperTriangular)
    (hUdiag : ∀ i, U i i = -1) :
    M = -1 ∨ IsSimilar M (upperJordanBlock 2 (-1 : F)) := by
  by_cases h01 : U 0 1 = 0
  · left
    have hU : U = -1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using hUdiag 0
      · simp [h01]
      · simpa using hUtri (by decide : (0 : Fin 2) < 1)
      · simpa using hUdiag 1
    obtain ⟨P, hP⟩ := hsim
    rw [hU] at hP
    calc
      M = P.inv * (P.val * M * P.inv) * P.val := by
        simp [Matrix.mul_assoc]
      _ = P.inv * (-1) * P.val := by rw [hP]
      _ = -1 := by simp
  · right
    have hUsup : ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 → U i j = U 0 1 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      rfl
    exact hsim.trans
      (Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero U hUtri (-1) (U 0 1)
        hUdiag hUsup h01)

/-- **Proposition `thm:SL2`**: if `4 ≤ |F|`, then every nonscalar matrix in `SL_2(F)` is a
product of at most two commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_not_scalar {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) {A : SL(2, F)}
    (hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  by_cases h5 : ENat.card F = 5
  · obtain ⟨h2ne, _, hneg1⟩ := card_eq_five_props h5
    let d : Fin 2 → F := ![-1, -1]
    have hd : ∀ i, d i ≠ 0 := fun i ↦ by fin_cases i <;> simp [d]
    have hdet : (∏ i : Fin 2, d i * d i) = (A : Matrix (Fin 2) (Fin 2) F).det := by
      rw [A.det_coe, Fin.prod_univ_two]
      simp [d]
    obtain ⟨B, C, hBC, ⟨U, hUtri, hUdiag, hBsim⟩, ⟨V, hVtri, hVdiag, hCsim⟩⟩ :=
      Matrix.sourour_factorization (le_rfl : 2 ≤ 2) hns hd hd hdet
    have hUdiag' : ∀ i, U i i = -1 := fun i ↦ by fin_cases i <;> simp [hUdiag, d]
    have hVdiag' : ∀ i, V i i = -1 := fun i ↦ by fin_cases i <;> simp [hVdiag, d]
    have hJcomm : IsUnipotentCommutator 2 (upperJordanBlock 2 (-1 : F)) :=
      (isUnipotentCommutator_two_upperJordanBlock_two_neg_one_iff h2ne).mpr ⟨2, hneg1⟩
    rcases factor_case_of_card_five hBsim hUtri hUdiag' with hBneg1 | hBsimJ <;>
      rcases factor_case_of_card_five hCsim hVtri hVdiag' with hCneg1 | hCsimJ
    · exfalso
      apply hns
      refine ⟨1, ?_⟩
      rw [hBC, hBneg1, hCneg1, neg_mul_neg, one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    · have hA_eq : (A : Matrix (Fin 2) (Fin 2) F) = -C := by rw [hBC, hBneg1, neg_mul, one_mul]
      obtain ⟨P, hP⟩ := hCsimJ
      have hAsim : IsSimilar (A : Matrix (Fin 2) (Fin 2) F) (-upperJordanBlock 2 (-1 : F)) :=
        ⟨P, by rw [hA_eq, Matrix.mul_neg, Matrix.neg_mul, hP]⟩
      exact isProdAtMostCommutators_of_isSimilar hAsim.symm
        (neg_jordan_two_neg_one_two_commutators_of_card_five h5)
    · have hA_eq : (A : Matrix (Fin 2) (Fin 2) F) = -B := by rw [hBC, hCneg1, mul_neg, mul_one]
      obtain ⟨P, hP⟩ := hBsimJ
      have hAsim : IsSimilar (A : Matrix (Fin 2) (Fin 2) F) (-upperJordanBlock 2 (-1 : F)) :=
        ⟨P, by rw [hA_eq, Matrix.mul_neg, Matrix.neg_mul, hP]⟩
      exact isProdAtMostCommutators_of_isSimilar hAsim.symm
        (neg_jordan_two_neg_one_two_commutators_of_card_five h5)
    · have hBc : IsUnipotentCommutator 2 B := hJcomm.of_isSimilar hBsimJ.symm
      have hCc : IsUnipotentCommutator 2 C := hJcomm.of_isSimilar hCsimJ.symm
      rw [hBC]
      exact isProdAtMostCommutators_mul
        (isProdAtMostCommutators_one_of_comm hBc) (isProdAtMostCommutators_one_of_comm hCc)
  · have h2 : ENat.card F ≠ 2 := by intro h; rw [h] at h4; contradiction
    have h3 : ENat.card F ≠ 3 := by intro h; rw [h] at h4; contradiction
    obtain ⟨b, hb0, hb2⟩ := exists_sq_ne_sq_inv h2 h3 h5
    let d : Fin 2 → F := ![b ^ 2, (b ^ 2)⁻¹]
    have hd : ∀ i, d i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact pow_ne_zero 2 hb0
      · exact inv_ne_zero (pow_ne_zero 2 hb0)
    have hdet : (∏ i : Fin 2, d i * d i) = (A : Matrix (Fin 2) (Fin 2) F).det := by
      rw [A.det_coe, Fin.prod_univ_two]
      simp [d]
      field_simp [pow_ne_zero 2 hb0]
    obtain ⟨B, C, hBC, ⟨U, hUtri, hUdiag, hBsim⟩, ⟨V, hVtri, hVdiag, hCsim⟩⟩ :=
      Matrix.sourour_factorization (le_rfl : 2 ≤ 2) hns hd hd hdet
    have hinj : Function.Injective d := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hb2
      · exact absurd hij.symm hb2
      · rfl
    have hBdiag : IsSimilar B (Matrix.diagonal d) :=
      Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective hBsim hUtri hUdiag hinj
    have hCdiag : IsSimilar C (Matrix.diagonal d) :=
      Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective hCsim hVtri hVdiag hinj
    have hb2_ne0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    have hb2_ne1 : b ^ 2 ≠ 1 := fun h ↦ hb2 (by rw [h, inv_one])
    have hb2_nen1 : b ^ 2 ≠ -1 := fun h ↦ hb2 (by rw [h, inv_neg, inv_one])
    have hDcomm : IsUnipotentCommutator 2 (Matrix.diagonal d) :=
      (isUnipotentCommutator_two_diagonal_fin_two_iff hb2_ne0 hb2_ne1 hb2_nen1).mpr ⟨b, rfl⟩
    have hBc : IsUnipotentCommutator 2 B := hDcomm.of_isSimilar hBdiag.symm
    have hCc : IsUnipotentCommutator 2 C := hDcomm.of_isSimilar hCdiag.symm
    rw [hBC]
    exact isProdAtMostCommutators_mul
      (isProdAtMostCommutators_one_of_comm hBc) (isProdAtMostCommutators_one_of_comm hCc)

/-- **Proposition `thm:-I_2`**: if `5 ≤ |F|` and `char(F) ≠ 2`, then `-I_2` is a product of at
most three commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_three_neg_one {F : Type*} [Field F]
    (h5 : 5 ≤ ENat.card F) (hchar : (2 : F) ≠ 0) :
    IsProdAtMostCommutators 2 3 (-1 : Matrix (Fin 2) (Fin 2) F) := by
  have h4 : 4 ≤ ENat.card F := le_trans (by decide) h5
  by_cases h5eq : ENat.card F = 5
  · obtain ⟨_, _, hneg1⟩ := card_eq_five_props h5eq
    have hJn1 : IsUnipotentCommutator 2 (upperJordanBlock 2 (-1 : F)) :=
      (isUnipotentCommutator_two_upperJordanBlock_two_neg_one_iff hchar).mpr ⟨2, hneg1⟩
    let J1 : SL(2, F) := ⟨upperJordanBlock 2 (1 : F), by
      rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]; ring⟩
    have hJ1ns : (J1 : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]
      intro ⟨h01, _⟩
      have h1 : (J1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 1 :=
        upperJordanBlock_apply_superdiag 2 (1 : F) rfl
      exact one_ne_zero (h1.symm.trans h01)
    have hJ1c : IsProdAtMostCommutators 2 2 (J1 : Matrix (Fin 2) (Fin 2) F) :=
      isProdAtMostCommutators_two_of_not_scalar h4 hJ1ns
    have hmul : upperJordanBlock 2 (-1 : F) * (J1 : Matrix (Fin 2) (Fin 2) F) =
        (-1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J1, Matrix.mul_apply, Fin.sum_univ_two, upperJordanBlock_apply]
    rw [← hmul]
    exact isProdAtMostCommutators_mul (isProdAtMostCommutators_one_of_comm hJn1) hJ1c
  · have h2 : ENat.card F ≠ 2 := by intro h; rw [h] at h5; contradiction
    have h3 : ENat.card F ≠ 3 := by intro h; rw [h] at h5; contradiction
    obtain ⟨b, hb0, hb2⟩ := exists_sq_ne_sq_inv h2 h3 h5eq
    have hb2_ne0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    have hb2_ne1 : b ^ 2 ≠ 1 := fun h ↦ hb2 (by rw [h, inv_one])
    have hb2_nen1 : b ^ 2 ≠ -1 := fun h ↦ hb2 (by rw [h, inv_neg, inv_one])
    let D : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![b ^ 2, (b ^ 2)⁻¹]
    have hDc : IsUnipotentCommutator 2 D :=
      (isUnipotentCommutator_two_diagonal_fin_two_iff hb2_ne0 hb2_ne1 hb2_nen1).mpr ⟨b, rfl⟩
    let M : SL(2, F) := ⟨Matrix.diagonal ![-(b ^ 2)⁻¹, -(b ^ 2)], by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp [mul_comm, mul_inv_cancel₀ hb2_ne0]⟩
    have hMns : (M : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]
      intro ⟨_, _, h01⟩
      simp only [M, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      exact hb2 (neg_inj.mp h01).symm
    have hMc : IsProdAtMostCommutators 2 2 (M : Matrix (Fin 2) (Fin 2) F) :=
      isProdAtMostCommutators_two_of_not_scalar h4 hMns
    have hmul : D * (M : Matrix (Fin 2) (Fin 2) F) = (-1 : Matrix (Fin 2) (Fin 2) F) := by
      change Matrix.diagonal ![b ^ 2, (b ^ 2)⁻¹] * Matrix.diagonal ![-(b ^ 2)⁻¹, -(b ^ 2)] = -1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb2_ne0]
    rw [← hmul]
    exact isProdAtMostCommutators_mul (isProdAtMostCommutators_one_of_comm hDc) hMc

end NonscalarAndNegId

/-! ### 3. Main classification for `SL_2(F)` with `|F| ≥ 4` (`cor:SL2`) -/

section SL2Classification

private lemma eq_one_or_neg_one_of_sl2_mem_scalar {F : Type*} [Field F] {A : SL(2, F)}
    (hscal : (A : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2))) :
    (A : Matrix (Fin 2) (Fin 2) F) = 1 ∨
      (A : Matrix (Fin 2) (Fin 2) F) = -1 := by
  obtain ⟨lam, hlam⟩ := hscal
  have hdet : lam ^ 2 = 1 := by
    have h1 := A.det_coe
    have hsc : Matrix.scalar (Fin 2) lam = Matrix.diagonal ![lam, lam] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    rw [← hlam, hsc, Matrix.det_diagonal, Fin.prod_univ_two] at h1
    simpa [sq] using h1
  have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have hl : lam = 1 := sub_eq_zero.mp h
    rw [← hlam, hl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · right
    have hl : lam = -1 := eq_neg_of_add_eq_zero_left h
    rw [← hlam, hl, show Matrix.scalar (Fin 2) (-1 : F) = -1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]]

/-- **Theorem `cor:SL2` (general bound)**: if `4 ≤ |F|`, then every matrix in `SL_2(F)` is a
product of at most three commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_three_of_sl2 {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (A : SL(2, F)) :
    IsProdAtMostCommutators 2 3 (A : Matrix (Fin 2) (Fin 2) F) := by
  by_cases hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))
  · exact isProdAtMostCommutators_mono (by decide)
      (isProdAtMostCommutators_two_of_not_scalar h4 hns)
  · rw [not_not] at hns
    rcases eq_one_or_neg_one_of_sl2_mem_scalar hns with h1 | hn1
    · rw [h1]
      exact one_isProdAtMostCommutators 2 3
    · rw [hn1]
      by_cases hchar : (2 : F) = 0
      · have hneg1_eq_one : (-1 : F) = 1 :=
          neg_eq_iff_add_eq_zero.mpr (by linear_combination hchar)
        have hmat : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hneg1_eq_one]
        rw [hmat]
        exact one_isProdAtMostCommutators 2 3
      · exact isProdAtMostCommutators_three_neg_one
          (five_le_card_of_four_le_of_two_ne_zero h4 hchar) hchar

/-- **Theorem `cor:SL2` (characteristic `2`)**: if `4 ≤ |F|` and `char(F) = 2`, then every
matrix in `SL_2(F)` is a product of at most two commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_sl2_of_char_two {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (hchar : (2 : F) = 0) (A : SL(2, F)) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  by_cases hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))
  · exact isProdAtMostCommutators_two_of_not_scalar h4 hns
  · rw [not_not] at hns
    rcases eq_one_or_neg_one_of_sl2_mem_scalar hns with h1 | hn1
    · rw [h1]
      exact one_isProdAtMostCommutators 2 2
    · rw [hn1]
      have hneg1_eq_one : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr (by linear_combination hchar)
      have hmat : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hneg1_eq_one]
      rw [hmat]
      exact one_isProdAtMostCommutators 2 2

/-- **Theorem `cor:SL2` (characteristic `≠ 2`)**: if `4 ≤ |F|` and `char(F) ≠ 2`, then every
matrix in `SL_2(F)` is a product of at most two commutators of `U_2`-matrices if and only if
`-1 = a ^ 2 + b ^ 2` for some nonzero `a, b : F`. -/
theorem forall_sl2_isProdAtMostCommutators_two_iff {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (hchar : (2 : F) ≠ 0) :
    (∀ A : SL(2, F), IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F)) ↔
      ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ (-1 : F) = a ^ 2 + b ^ 2 := by
  constructor
  · intro hall
    let negOne : SL(2, F) := ⟨(-1 : Matrix (Fin 2) (Fin 2) F), by rw [Matrix.det_fin_two]; simp⟩
    have hneg1 := hall negOne
    exact (isProdAtMostCommutators_neg_one_fin_two_iff hchar).mp hneg1
  · intro hsum A
    by_cases hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))
    · exact isProdAtMostCommutators_two_of_not_scalar h4 hns
    · rw [not_not] at hns
      rcases eq_one_or_neg_one_of_sl2_mem_scalar hns with h1 | hn1
      · rw [h1]
        exact one_isProdAtMostCommutators 2 2
      · rw [hn1]
        exact (isProdAtMostCommutators_neg_one_fin_two_iff hchar).mpr hsum

/-- **Theorem `cor:SL2`**: full commutator-length classification for `SL_2(F)` with
`4 ≤ |F|`. -/
theorem sl2_isProdAtMostCommutators_classification {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) :
    (∀ A : SL(2, F), IsProdAtMostCommutators 2 3 (A : Matrix (Fin 2) (Fin 2) F)) ∧
      ((2 : F) = 0 →
        ∀ A : SL(2, F), IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F)) ∧
      ((2 : F) ≠ 0 →
        ((∀ A : SL(2, F), IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F)) ↔
          ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ (-1 : F) = a ^ 2 + b ^ 2)) :=
  ⟨isProdAtMostCommutators_three_of_sl2 h4,
    fun hchar ↦ isProdAtMostCommutators_two_of_sl2_of_char_two h4 hchar,
    fun hchar ↦ forall_sl2_isProdAtMostCommutators_two_iff h4 hchar⟩

end SL2Classification

end Papers.arxiv_2409_13339
