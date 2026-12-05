module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2408_05509.CodimOneAndEigen

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2408_05509.CharpolyPermSum

/-!
# Rank-Two LCED Classification, Characteristic-Zero and Finite-Field Applications, and Codim-Two

Formalizes the remaining Section 3 results of `arXiv:2408.05509v1` on canonical `TauCeti.LinearCode`
and `Matrix.permMatrixHom` carriers, together with intended-domain non-vacuity witnesses.

## Main declarations

* `allOnes_mem_inf_euclideanDual_of_standardForm_implies`: standard-form to code bridge.
* `rowSum_zero_and_colSum_one_of_char_two_three_six`,
  `allOnes_mem_inf_euclideanDual_of_char_two_fin_six_finrank_three`: `Corollary \ref{gu2}`.
* `isLCED_of_charZero_not_isSquare`: `Corollary \ref{char=0}`.
* `not_isSquare_algebraMap_of_odd_finrank`, `isLCED_of_prime_lt_not_isSquare_zmod`,
  `isLCED_of_example_legendre_cases`, `isLCED_of_example_legendre_cases_fintype`: Example
  (L941–956).
* `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two`,
  `allOnes_mem_inf_euclideanDual_of_finrank_two`: `Theorem \ref{k=2}`.
* `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_codim_two`,
  `allOnes_mem_inf_euclideanDual_of_codim_two`: Corollary (L1037–1039).
* `nonvacuity_char_two_three_six`, `nonvacuity_char_two_rank_two`,
  `nonvacuity_charZero_and_legendre`: joint intended-domain non-vacuity checks.

## Source correspondence (`main.tex`, `arXiv:2408.05509v1`)

* `\label{gu2}` (L806–810): `rowSum_zero_and_colSum_one_of_char_two_three_six`,
  `allOnes_mem_inf_euclideanDual_of_char_two_fin_six_finrank_three`
* `\label{char=0}` (L927–934): `isLCED_of_charZero_not_isSquare`
* Example (L941–956): `not_isSquare_algebraMap_of_odd_finrank`,
  `isLCED_of_prime_lt_not_isSquare_zmod`, `isLCED_of_example_legendre_cases`,
  `isLCED_of_example_legendre_cases_fintype`
* `\label{k=2}` (L979–1035): `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two`,
  `allOnes_mem_inf_euclideanDual_of_finrank_two`
* Corollary (L1037–1039): `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_codim_two`,
  `allOnes_mem_inf_euclideanDual_of_codim_two`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### Standard-form bridge, Corollary `\ref{gu2}`, and Corollary `\ref{char=0}` -/

section BridgeAndApplications

variable {F : Type*} [Field F]

/-- Reusable bridge: if every non-LCED standard-form matrix `(I_k | A)` of size `k × (k + m)` has
all row sums `0` and all column sums `1`, then every non-LCED `[k + m, k]` linear code `C` contains
the all-ones vector in `C ⊓ C.euclideanDual`. -/
theorem allOnes_mem_inf_euclideanDual_of_standardForm_implies
    {n k m : ℕ} {C : LinearCode F (Fin n)}
    (hdim : Module.finrank F C = k) (hn : n = k + m) (hnot : ¬ IsLCED C)
    (hStd : ∀ A : Matrix (Fin k) (Fin m) F,
      ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A) →
        (∀ i : Fin k, ∑ c : Fin k ⊕ Fin m,
          Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 0) ∧
        (∀ c : Fin k ⊕ Fin m, ∑ i : Fin k,
          Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 1)) :
    allOnes F (Fin n) ∈ C ⊓ C.euclideanDual := by
  subst hdim
  have hm : m = Fintype.card (Fin n) - Fintype.card (Fin (Module.finrank F C)) := by simp; omega
  subst hm
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  obtain ⟨E, hE, A, e, hstd⟩ := exists_standardForm_of_linearIndependent hli
  have hAnot : ¬ IsLCEDMatrix (Matrix.fromCols
      (1 : Matrix (Fin (Module.finrank F C)) (Fin (Module.finrank F C)) F) A) := by
    rwa [← hstd, ← isLCEDMatrix_iff_standardForm hE e,
      ← isLCED_iff_exists_perm_isUnit_mul_transpose hG hli]
  obtain ⟨hrow, hcol⟩ := hStd A hAnot
  have hone : allOnes F _ ∈ (Matrix.fromCols (1 : Matrix (Fin (Module.finrank F C))
      (Fin (Module.finrank F C)) F) A).generatedBy :=
    (allOnes_mem_generatedBy_fromCols_one_iff_colSum_one A).mpr
      ((colSum_fromCols_one_eq_one_iff A).mp hcol)
  have hEG : (E * G).generatedBy = C := by
    rw [Matrix.generatedBy_mul_eq_of_isUnit E G hE, (LinearCode.isGeneratorMatrix_def C G).mp hG]
  rw [← hstd, Matrix.generatedBy_submatrix_equiv, hEG, Submodule.mem_map_equiv] at hone
  have hmemC : allOnes F (Fin n) ∈ C :=
    (show (LinearEquiv.funCongrLeft F F e).symm (allOnes F _) = allOnes F (Fin n) from rfl) ▸ hone
  have hmemD : allOnes F (Fin n) ∈ C.euclideanDual := by
    rw [← hEG, allOnes_mem_euclideanDual_iff_rowSum_zero]
    intro r; have hr := hrow r; rw [← hstd] at hr; simpa [e.sum_comp] using hr
  exact ⟨hmemC, hmemD⟩

private theorem exists_not_isLCEDMatrix_standardForm_of_not_isLCED
    {n k : ℕ} {C : LinearCode F (Fin n)} (hdim : Module.finrank F C = k) (hnot : ¬ IsLCED C) :
    ∃ A : Matrix (Fin k) (Fin (n - k)) F,
      ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A) := by
  subst hdim
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  obtain ⟨E, hE, A, e, hstd⟩ := exists_standardForm_of_linearIndependent hli
  have hAnot : ¬ IsLCEDMatrix (Matrix.fromCols
      (1 : Matrix (Fin (Module.finrank F C)) (Fin (Module.finrank F C)) F) A) := by
    rwa [← hstd, ← isLCEDMatrix_iff_standardForm hE e,
      ← isLCED_iff_exists_perm_isUnit_mul_transpose hG hli]
  rw [show n - Module.finrank F C =
    Fintype.card (Fin n) - Fintype.card (Fin (Module.finrank F C)) by simp]
  exact ⟨A, hAnot⟩

/-- Over a field of characteristic `2`, if `(I_3 | A)` is a non-LCED `3 × 6` matrix, then every
row sums to `0` and every column sums to `1`. -/
theorem rowSum_zero_and_colSum_one_of_char_two_three_six
    [CharP F 2] {A : Matrix (Fin 3) (Fin 3) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) F) A)) :
    (∀ i : Fin 3, ∑ c : Fin 3 ⊕ Fin 3,
      Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) F) A i c = 0) ∧
    (∀ c : Fin 3 ⊕ Fin 3, ∑ i : Fin 3,
      Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) F) A i c = 1) := by
  have hPi : PiCondition F 3 := piCondition_three_of_char_two F
  obtain ⟨hrowA, hcolA⟩ :=
    rowSum_and_colSum_eq_one_of_char_two_odd (by decide : Odd 3) (by decide : Odd 3) hPi hPi hnot
  refine ⟨fun i ↦ ?_, (colSum_fromCols_one_eq_one_iff A).mpr hcolA⟩
  simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrowA i]; exact CharTwo.add_self_eq_zero (1 : F)

/-- Over a field of characteristic `2`, every non-LCED `[6, 3]` linear code `C` satisfies
`allOnes ∈ C ⊓ C.euclideanDual`. -/
theorem allOnes_mem_inf_euclideanDual_of_char_two_fin_six_finrank_three
    [CharP F 2] {C : LinearCode F (Fin 6)} (hdim : Module.finrank F C = 3) (hnot : ¬ IsLCED C) :
    allOnes F (Fin 6) ∈ C ⊓ C.euclideanDual :=
  allOnes_mem_inf_euclideanDual_of_standardForm_implies hdim rfl hnot
    fun _ h ↦ rowSum_zero_and_colSum_one_of_char_two_three_six h

/-- Over a field `F` of characteristic `0`, if `-k / (n - k)` is not a square in `F`, then every
`[n, k]` linear code over `F` is LCED. -/
theorem isLCED_of_charZero_not_isSquare
    [CharZero F] {n k : ℕ} (C : LinearCode F (Fin n)) (hdim : Module.finrank F C = k)
    (hsq : ¬ IsSquare (-(k : F) / ((n - k : ℕ) : F))) :
    IsLCED C := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact (Submodule.finrank_eq_zero.mp hdim).symm ▸ isLCED_bot
  · by_cases hnk : n ≤ k
    · have hle : Module.finrank F C ≤ n := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
      have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
      exact htop ▸ isLCED_top
    · by_contra hnot
      obtain ⟨A, hAnot⟩ := exists_not_isLCEDMatrix_standardForm_of_not_isLCED hdim hnot
      obtain ⟨β, hβsq, -⟩ := exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition hAnot
        (piCondition_of_char_zero_or_le_char F
          (Or.inl ((CharP.ringChar_zero_iff_CharZero F).mpr inferInstance)))
      refine hsq ⟨β, ?_⟩
      rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), ← sq, mul_comm]; exact hβsq.symm

end BridgeAndApplications

/-! ### Odd-degree extensions and Legendre-symbol LCED families (Example, lines 941–956) -/

section LegendreExamples

/-- An element that is not a square in a field `K` remains a non-square in every finite extension
`L / K` of odd degree. -/
theorem not_isSquare_algebraMap_of_odd_finrank
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (hodd : Odd (Module.finrank K L)) {a : K} (ha : ¬ IsSquare a) :
    ¬ IsSquare (algebraMap K L a) := by
  rintro ⟨b, hb⟩
  let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.C a
  have hint : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hdeg_le : (minpoly K b).natDegree ≤ 2 := by
    simpa [f, Polynomial.natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd
      (minpoly.dvd K b (by simp [sq, hb]))
      (Polynomial.monic_X_pow_sub_C a (by decide : 2 ≠ 0)).ne_zero
  have hdeg_pos : 0 < (minpoly K b).natDegree := minpoly.natDegree_pos hint
  have hdeg_dvd : (minpoly K b).natDegree ∣ Module.finrank K L := minpoly.degree_dvd hint
  have hne2 : (minpoly K b).natDegree ≠ 2 := fun h2 ↦ by
    rw [h2] at hdeg_dvd; rcases hodd with ⟨q, hq⟩; rcases hdeg_dvd with ⟨r, hr⟩; omega
  have hfin1 : Module.finrank K (IntermediateField.adjoin K ({b} : Set L)) = 1 := by
    rw [IntermediateField.adjoin.finrank hint]; omega
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp hfin1)
  exact ha ⟨c, (algebraMap K L).injective (by rw [map_mul, hc, hb])⟩

/-- General odd-degree finite-field extension criterion: if `k < p`, `[F : ZMod p]` is odd, and
`((t * k - k) : ZMod p) * β ^ 2 = -(k : ZMod p)` has no solution in `ZMod p`, then every
`[t * k, k]` linear code over `F` is LCED. -/
theorem isLCED_of_prime_lt_not_isSquare_zmod
    {p t k : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    [Module.Finite (ZMod p) F] (hodd : Odd (Module.finrank (ZMod p) F)) (hkp : k < p)
    (C : LinearCode F (Fin (t * k))) (hdim : Module.finrank F C = k)
    (hnsq : ¬ ∃ β : ZMod p, ((t * k - k : ℕ) : ZMod p) * β ^ 2 = -(k : ZMod p)) :
    IsLCED C := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact (Submodule.finrank_eq_zero.mp hdim).symm ▸ isLCED_bot
  · by_contra hnot
    have hcharP : CharP F p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    have hring : ringChar F = p := ringChar.eq_iff.mpr hcharP
    obtain ⟨A, hAnot⟩ := exists_not_isLCEDMatrix_standardForm_of_not_isLCED hdim hnot
    obtain ⟨β, hβsq, -⟩ := exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition hAnot
      (piCondition_of_char_zero_or_le_char F (Or.inr (by omega)))
    by_cases hm0 : ((t * k - k : ℕ) : ZMod p) = 0
    · have hmF : ((t * k - k : ℕ) : F) = 0 := by
        rw [← map_natCast (algebraMap (ZMod p) F), hm0, map_zero]
      rw [hmF, zero_mul, eq_comm, neg_eq_zero] at hβsq
      exact absurd (Nat.le_of_dvd hkpos ((CharP.cast_eq_zero_iff F p k).mp hβsq)) (by omega)
    · let c : ZMod p := -(k : ZMod p) / ((t * k - k : ℕ) : ZMod p)
      have hmF : ((t * k - k : ℕ) : F) ≠ 0 := fun h0 ↦ hm0 <|
        (algebraMap (ZMod p) F).injective (by rw [map_natCast, map_zero, h0])
      have hsqL : IsSquare (algebraMap (ZMod p) F c) := ⟨β, by
        simp only [c, map_div₀, map_neg, map_natCast]
        rw [div_eq_iff hmF, ← sq, mul_comm]; exact hβsq.symm⟩
      obtain ⟨r, hr⟩ : IsSquare c :=
        by_contra fun hc ↦ not_isSquare_algebraMap_of_odd_finrank hodd hc hsqL
      exact hnsq ⟨r, by rw [sq, ← hr]; exact mul_div_cancel₀ _ hm0⟩

private theorem legendreSym_neg_three_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 11 ∨ p % 12 = 5) : legendreSym p (-3) = -1 := by
  have hleg3 : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % (3 : ℕ) = 2 by omega, legendreSym.eq_neg_one_iff]
    decide
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    simpa using legendreSym.mul p (-1) 3
  rcases hp with hp11 | hp5
  · have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.exists_sq_eq_neg_one_iff] using (by omega : p % 4 = 3)
    have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) (by omega) rfl
    push_cast at hrec; rw [hmul, hneg1]; linarith
  · have hneg1 : legendreSym p (-1) = 1 := by
      rw [legendreSym.eq_one_iff _ (by simp)]
      simpa [ZMod.exists_sq_eq_neg_one_iff] using (by omega : p % 4 ≠ 3)
    have hrec :=
      legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) (by omega) (by decide)
    push_cast at hrec; rw [hmul, hneg1]; linarith

/-- Over an odd-degree extension `F` of `ZMod p` with `2 ≤ k < p`, every `[t * k, k]` linear
code over `F` is LCED in each of the three Legendre-symbol congruence families:
1. `t = 3` and `p % 8 ∈ {5, 7}` (`p ≡ -1, -3 mod 8`);
2. `t = 4` and `p % 12 ∈ {5, 9, 11}` (`p ≡ -1, -3, -7 mod 12`);
3. `p % 4 = 3` (`p ≡ -1 mod 4`) and `t ≡ a^2 + 1 (mod p)` for some `a : ℤ` with `p ∤ a`. -/
theorem isLCED_of_example_legendre_cases
    {p t k : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    [Module.Finite (ZMod p) F] (hodd : Odd (Module.finrank (ZMod p) F)) (hk2 : 2 ≤ k) (hkp : k < p)
    (C : LinearCode F (Fin (t * k))) (hdim : Module.finrank F C = k)
    (hcase : (t = 3 ∧ (p % 8 = 7 ∨ p % 8 = 5)) ∨
      (t = 4 ∧ (p % 12 = 11 ∨ p % 12 = 9 ∨ p % 12 = 5)) ∨
      (p % 4 = 3 ∧ ∃ a : ℤ, ¬ ((p : ℤ) ∣ a) ∧ (t : ZMod p) = (a : ZMod p) ^ 2 + 1)) :
    IsLCED C := by
  refine isLCED_of_prime_lt_not_isSquare_zmod hodd hkp C hdim ?_
  rintro ⟨β, hβ⟩
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)) (by omega)
  rcases hcase with ⟨rfl, hp8⟩ | ⟨rfl, hp12⟩ | ⟨hp4, a, -, ht⟩
  · rw [show 3 * k - k = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat] at hβ
    have h2β : (2 : ZMod p) * β ^ 2 = -1 := mul_right_cancel₀ hk_ne (by linear_combination hβ)
    have hmod := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp
      ⟨2 * β, by linear_combination -2 * h2β⟩
    omega
  · have hp511 : p % 12 = 11 ∨ p % 12 = 5 := by
      rcases hp12 with h11 | h9 | h5
      · exact Or.inl h11
      · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp
          ⟨4 * (p / 12) + 3, by omega⟩).symm
        omega
      · exact Or.inr h5
    rw [show 4 * k - k = 3 * k by omega, Nat.cast_mul, Nat.cast_ofNat] at hβ
    have h3β : (3 : ZMod p) * β ^ 2 = -1 := mul_right_cancel₀ hk_ne (by linear_combination hβ)
    exact (legendreSym.eq_neg_one_iff p).mp (legendreSym_neg_three_eq_neg_one hp511)
      ⟨3 * β, by push_cast; linear_combination -3 * h3β⟩
  · have ht_pos : 1 ≤ t := by
      by_contra ht0
      have ht0' : t = 0 := by omega
      subst ht0'
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(a : ZMod p), by
        simp only [Nat.cast_zero] at ht; linear_combination ht⟩) hp4
    rw [show t * k - k = (t - 1) * k by rw [Nat.sub_mul, one_mul],
      Nat.cast_mul, Nat.cast_sub ht_pos, Nat.cast_one, ht, add_sub_cancel_right] at hβ
    have haβ : (a : ZMod p) ^ 2 * β ^ 2 = -1 := mul_right_cancel₀ hk_ne (by linear_combination hβ)
    exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(a : ZMod p) * β, by linear_combination -haβ⟩) hp4

/-- For any finite field `F` of order `p ^ m` with `p` prime, `m` odd, and `2 ≤ k < p`, every
`[t * k, k]` linear code over `F` is LCED in each of the three Legendre-symbol congruence
families. -/
theorem isLCED_of_example_legendre_cases_fintype
    {p m t k : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ m) (hodd : Odd m) (hk2 : 2 ≤ k) (hkp : k < p)
    (C : LinearCode F (Fin (t * k))) (hdim : Module.finrank F C = k)
    (hcase : (t = 3 ∧ (p % 8 = 7 ∨ p % 8 = 5)) ∨
      (t = 4 ∧ (p % 12 = 11 ∨ p % 12 = 9 ∨ p % 12 = 5)) ∨
      (p % 4 = 3 ∧ ∃ a : ℤ, ¬ ((p : ℤ) ∣ a) ∧ (t : ZMod p) = (a : ZMod p) ^ 2 + 1)) :
    IsLCED C := by
  obtain ⟨q, hcharq, n, hqprime, hcardq⟩ := FiniteField.card' F
  have hm_ne : m ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq Fact.out hqprime).mp <|
    (Fact.out : p.Prime).dvd_of_dvd_pow ((hcard.symm.trans hcardq) ▸ dvd_pow_self p hm_ne)
  have : CharP F p := hpq.symm ▸ hcharq
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  have hcard_fin : Fintype.card F = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) F :=
    Module.card_eq_pow_finrank
  rw [ZMod.card, hcard] at hcard_fin
  have hfin : Module.finrank (ZMod p) F = m :=
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard_fin).symm
  exact isLCED_of_example_legendre_cases (hfin.symm ▸ hodd) hk2 hkp C hdim hcase

end LegendreExamples

/-! ### Theorem `\ref{k=2}` and codimension-two corollary (lines 979–1039) -/

section RankAndCodimTwo

variable {F : Type*} [Field F]

private theorem mul_perm_mul_transpose_fromCols_two_apply {m : ℕ}
    (A : Matrix (Fin 2) (Fin m) F) (σ : Equiv.Perm (Fin 2 ⊕ Fin m)) (r s : Fin 2) :
    (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F) σ *
        (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ) r s =
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A r (σ (Sum.inl s)) +
        ∑ j : Fin m,
          Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A r (σ (Sum.inr j)) * A s j := by
  rw [mul_permMatrixHom_eq_submatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Unified determinant identity for `σ = swap (inl 0) (inr j₁) * swap (inl 1) (inr j₂) * (1 ⊕ τ)`
where `τ : Perm (Fin m)` fixes `j₁ ≠ j₂`. -/
private theorem det_swap_pair_tail_eq_zero {m : ℕ} {A : Matrix (Fin 2) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) {τ : Equiv.Perm (Fin m)}
    (hτ1 : τ j₁ = j₁) (hτ2 : τ j₂ = j₂) :
    let S : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
    (2 * A 0 j₁ + ∑ j ∈ S, A 0 (τ j) * A 0 j) * (2 * A 1 j₂ + ∑ j ∈ S, A 1 (τ j) * A 1 j) -
      (A 1 j₁ + A 0 j₂ + ∑ j ∈ S, A 0 (τ j) * A 1 j) *
      (A 1 j₁ + A 0 j₂ + ∑ j ∈ S, A 1 (τ j) * A 0 j) = 0 := by
  dsimp only
  let S : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
  let σ : Equiv.Perm (Fin 2 ⊕ Fin m) :=
    Equiv.swap (Sum.inl 0) (Sum.inr j₁) * Equiv.swap (Sum.inl 1) (Sum.inr j₂) *
      Equiv.sumCongr (1 : Equiv.Perm (Fin 2)) τ
  have hB : ∀ r s : Fin 2,
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F) σ *
        (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ) r s =
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A r (σ (Sum.inl s)) +
        ((1 : Matrix (Fin 2) (Fin 2) F) r 0 * A s j₁ +
          ((1 : Matrix (Fin 2) (Fin 2) F) r 1 * A s j₂ + ∑ j ∈ S, A r (τ j) * A s j)) := by
    intro r s
    rw [mul_perm_mul_transpose_fromCols_two_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      show σ (Sum.inr j₁) = Sum.inl 0 by
        simp [σ, Equiv.Perm.mul_apply, hτ1, Equiv.swap_apply_of_ne_of_ne, hne],
      show σ (Sum.inr j₂) = Sum.inl 1 by
        simp [σ, Equiv.Perm.mul_apply, hτ2, Equiv.swap_apply_of_ne_of_ne]]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hj
    have h1 : τ j ≠ j₁ := fun h ↦ hj.2 (τ.injective (h.trans hτ1.symm))
    have h2 : τ j ≠ j₂ := fun h ↦ hj.1 (τ.injective (h.trans hτ2.symm))
    rw [show σ (Sum.inr j) = Sum.inr (τ j) by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2]]; rfl
  have hdet0 : (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F) σ *
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ).det = 0 :=
    by_contra fun hne' ↦ hnot (isLCEDMatrix_iff_det_ne_zero.mpr ⟨σ, hne'⟩)
  rw [Matrix.det_fin_two, hB 0 0, hB 1 1, hB 0 1, hB 1 0,
    show σ (Sum.inl 0) = Sum.inr j₁ by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne],
    show σ (Sum.inl 1) = Sum.inr j₂ by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne.symm]] at hdet0
  simp only [Matrix.fromCols_apply_inr, Matrix.one_apply, ↓reduceIte, one_mul, Fin.isValue,
    zero_ne_one, one_ne_zero, zero_mul, zero_add] at hdet0
  linear_combination hdet0

/-- For even `m ≥ 2` and `j₁ ≠ j₂ : Fin m`, constructs an involution `τ` of `Fin m` fixing `j₁`
and `j₂` and having no other fixed points. -/
private theorem exists_tail_involution_of_even {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    ∃ τ : Equiv.Perm (Fin m),
      τ j₁ = j₁ ∧ τ j₂ = j₂ ∧ (∀ j, τ (τ j) = j) ∧ (∀ j, j ≠ j₁ → j ≠ j₂ → τ j ≠ j) := by
  rcases heven with ⟨q, hq⟩
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let e₁ : Equiv.Perm (Fin m) := Equiv.swap i₀ j₁
  have hne01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  have hne02 : i₀ ≠ e₁.symm j₂ := fun h ↦ hne (by simpa [e₁] using congrArg e₁ h)
  let e : Equiv.Perm (Fin m) := e₁ * Equiv.swap i₁ (e₁.symm j₂)
  have he0 : e i₀ = j₁ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne01 hne02]
    exact Equiv.swap_apply_left _ _
  have he1 : e i₁ = j₂ := by simp [e, Equiv.Perm.mul_apply]
  let f : Fin m → Fin m := fun x ↦
    if hx : x.val < 2 then x
    else if hmod : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
  have hff : ∀ x : Fin m, f (f x) = x := fun x ↦ by
    by_cases hx : x.val < 2
    · simp only [f, hx, ↓reduceDIte]
    · by_cases hmod : x.val % 2 = 0
      · apply Fin.ext; simp only [f, hx, ↓reduceDIte, hmod, show ¬ (x.val + 1 < 2) by omega,
          show ¬ ((x.val + 1) % 2 = 0) by omega]; omega
      · apply Fin.ext; simp only [f, hx, ↓reduceDIte, hmod, show ¬ (x.val - 1 < 2) by omega,
          show (x.val - 1) % 2 = 0 by omega]; omega
  let pTail : Equiv.Perm (Fin m) := ⟨f, f, hff, hff⟩
  let τ : Equiv.Perm (Fin m) := e * pTail * e⁻¹
  refine ⟨τ, by simp [τ, Equiv.Perm.mul_apply, show e⁻¹ j₁ = i₀ by rw [← he0]; simp, pTail, f, i₀,
      he0],
    by simp [τ, Equiv.Perm.mul_apply, show e⁻¹ j₂ = i₁ by rw [← he1]; simp, pTail, f, i₁, he1],
    fun j ↦ ?_, fun j hj1 hj2 hfix ↦ ?_⟩
  · simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    change e (f (f (e.symm j))) = j; rw [hff, Equiv.apply_symm_apply]
  · have hx : pTail (e⁻¹ j) = e⁻¹ j := e.injective (by simpa [τ, Equiv.Perm.mul_apply] using hfix)
    have hval : (e⁻¹ j).val < 2 := by
      by_contra hge
      have hval_eq := congrArg Fin.val hx
      by_cases hmod : (e⁻¹ j).val % 2 = 0 <;>
        (simp only [pTail, Equiv.coe_fn_mk, f, hge, ↓reduceDIte, hmod] at hval_eq; omega)
    rcases (by omega : (e⁻¹ j).val = 0 ∨ (e⁻¹ j).val = 1) with hv0 | hv1
    · exact hj1 (by simpa [he0, i₀] using congrArg e (Fin.ext hv0 : e⁻¹ j = i₀))
    · exact hj2 (by simpa [he1, i₁] using congrArg e (Fin.ext hv1 : e⁻¹ j = i₁))

/-- Characteristic-2 branch showing `β = 1` for a non-LCED `2 × (2 + m)` standard-form matrix. -/
private theorem beta_eq_one_of_rank_two_char_two {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin 2) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A))
    (h2 : (2 : F) = 0) {α β : F} (hα : ∑ j : Fin m, A 0 j = α) (hαβ : β * α = -1)
    (hmβ : (m : F) * β ^ 2 = -(2 : F)) (hcol : ∀ j : Fin m, A 0 j + A 1 j = β) : β = 1 := by
  have : CharP F 2 := ringChar.of_eq <| by
    have hdvd : ringChar F ∣ 2 := ringChar.dvd h2
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    · rw [h0, zero_dvd_iff] at hdvd; exact absurd hdvd (by decide)
  have hβ_ne : β ≠ 0 := by
    rintro rfl; rw [zero_mul] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have heven : Even m := even_iff_two_dvd.mpr <| (CharP.cast_eq_zero_iff F 2 m).mp <| by
    rw [h2, neg_zero] at hmβ; exact (mul_eq_zero.mp hmβ).resolve_right (pow_ne_zero 2 hβ_ne)
  have hpair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (β + 1) * (A 0 j₁ + A 0 j₂ + 1) = 0 := by
    intro j₁ j₂ hne
    obtain ⟨τ, hτ1, hτ2, hτinv, hτne⟩ := exists_tail_involution_of_even heven hm hne
    have hdet := det_swap_pair_tail_eq_zero hnot hne hτ1 hτ2; dsimp only at hdet
    set S : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
    have hτ_mem : ∀ j ∈ S, τ j ∈ S := fun j hj ↦ by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact ⟨fun h ↦ hj.1 (τ.injective (h.trans hτ2.symm)),
        fun h ↦ hj.2 (τ.injective (h.trans hτ1.symm))⟩
    have hbij : ∀ g : Fin m → F, ∑ j ∈ S, g (τ j) = ∑ j ∈ S, g j := fun g ↦
      Finset.sum_bij (fun j _ ↦ τ j) hτ_mem (fun _ _ _ _ h ↦ τ.injective h)
        (fun y hy ↦ ⟨τ y, hτ_mem y hy, hτinv y⟩) (fun _ _ ↦ rfl)
    have hsum_zero : ∀ g : Fin m → F, ∑ j ∈ S, g (τ j) * g j = 0 := fun g ↦ by
      rw [← Finset.sum_coe_sort S]
      refine sum_eq_zero_of_involution_neg (fun x : S ↦ g (τ x.1) * g x.1)
        (fun x : S ↦ ⟨τ x.1, hτ_mem x.1 x.2⟩) (fun x ↦ Subtype.ext (hτinv x.1))
        (fun x h ↦ by
          have hx := x.2; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hx
          exact hτne x.1 hx.2 hx.1 (congrArg Subtype.val h))
        (fun x ↦ by dsimp only; rw [hτinv x.1, CharTwo.neg_eq, mul_comm])
    have hsum_S : ∑ j ∈ S, A 0 j = α + A 0 j₁ + A 0 j₂ := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ A 0 j) (Finset.mem_univ j₁)
      have h2' := Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ A 0 j)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
      rw [hα] at h1; rw [← h2'] at h1
      linear_combination h1 - CharTwo.add_self_eq_zero (A 0 j₁) - CharTwo.add_self_eq_zero (A 0 j₂)
    have hb_eq : ∀ j : Fin m, A 1 j = β + A 0 j := fun j ↦ by
      linear_combination hcol j - CharTwo.add_self_eq_zero (A 0 j)
    have hsum_ab : ∑ j ∈ S, A 0 (τ j) * A 1 j = 1 + β * A 0 j₁ + β * A 0 j₂ := by
      have h1 : ∑ j ∈ S, A 0 (τ j) * A 1 j =
          β * (∑ j ∈ S, A 0 (τ j)) + ∑ j ∈ S, A 0 (τ j) * A 0 j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hb_eq j]; ring
      rw [h1, hbij (A 0), hsum_S, hsum_zero (A 0), add_zero]
      rw [CharTwo.neg_eq] at hαβ; linear_combination hαβ
    have hsum_ba : ∑ j ∈ S, A 1 (τ j) * A 0 j = ∑ j ∈ S, A 0 (τ j) * A 1 j := by
      simpa only [hτinv, mul_comm] using hbij (fun j ↦ A 1 j * A 0 (τ j))
    rw [h2, zero_mul, zero_mul, hsum_zero (A 0), hsum_zero (A 1), hsum_ba, hsum_ab, hb_eq j₁]
      at hdet
    exact sq_eq_zero_iff.mp
      (by linear_combination -hdet : ((β + 1) * (A 0 j₁ + A 0 j₂ + 1)) ^ 2 = 0)
  by_contra hβ1
  have hsum1 : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → A 0 j₁ + A 0 j₂ = 1 := fun j₁ j₂ hne ↦
    CharTwo.add_eq_zero.mp ((mul_eq_zero.mp (hpair j₁ j₂ hne)).resolve_left
      (fun h ↦ hβ1 (CharTwo.add_eq_zero.mp h)))
  by_cases hm2 : m = 2
  · subst hm2
    rw [show α = 1 by rw [← hα, Fin.sum_univ_two]; exact hsum1 0 1 (by decide),
      mul_one, CharTwo.neg_eq] at hαβ
    exact hβ1 hαβ
  · let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
    let i₂ : Fin m := ⟨2, by omega⟩
    have e01 := hsum1 i₀ i₁ (by simp [Fin.ext_iff, i₀, i₁])
    have e02 := hsum1 i₀ i₂ (by simp [Fin.ext_iff, i₀, i₂])
    have e12 := hsum1 i₁ i₂ (by simp [Fin.ext_iff, i₁, i₂])
    exact one_ne_zero (by linear_combination -e01 - e02 - e12 + (A 0 i₀ + A 0 i₁ + A 0 i₂ - 1) * h2)

/-- Characteristic `≠ 2` branch showing `β = 1` for a non-LCED `2 × (2 + m)` standard-form matrix.
-/
private theorem beta_eq_one_of_rank_two_char_ne_two {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin 2) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A))
    (h2 : (2 : F) ≠ 0) {α β : F}
    (hα0 : ∑ j : Fin m, A 0 j = α) (hα1 : ∑ j : Fin m, A 1 j = α) (hαβ : β * α = -1)
    (hmβ : (m : F) * β ^ 2 = -(2 : F)) (hcol : ∀ j : Fin m, A 0 j + A 1 j = β) : β = 1 := by
  by_cases h4 : 4 * β + ((m : F) - 2) * β ^ 2 = 0
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linear_combination h4 - hmβ : -(2 : F) * (β - 1) ^ 2 = 0)).resolve_left
      (neg_ne_zero.mpr h2)))
  · have ha_const : ∀ j₁ j₂ : Fin m, A 0 j₁ = A 0 j₂ := fun j₁ j₂ ↦ by
      by_cases hne : j₁ = j₂
      · exact congrArg (A 0) hne
      · have eq1 := det_swap_pair_tail_eq_zero hnot hne (τ := 1) rfl rfl
        have eq2 := det_swap_pair_tail_eq_zero hnot (Ne.symm hne) (τ := 1) rfl rfl
        dsimp only at eq1 eq2; rw [Finset.erase_right_comm] at eq2
        set S : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
        have hsym : ∑ j ∈ S, A 1 j * A 0 j = ∑ j ∈ S, A 0 j * A 1 j :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        simp only [Equiv.Perm.one_apply, hsym] at eq1 eq2
        have hScard : (S.card : F) = (m : F) - 2 := by
          rw [show S.card = m - 2 by
            simp only [S, Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
            omega, Nat.cast_sub hm, Nat.cast_ofNat]
        have eq6 : (∑ j ∈ S, A 0 j * A 0 j) + (∑ j ∈ S, A 1 j * A 1 j) +
            2 * (∑ j ∈ S, A 0 j * A 1 j) = ((m : F) - 2) * β ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            Finset.sum_congr rfl fun j _ ↦ show A 0 j * A 0 j + A 1 j * A 1 j +
              2 * (A 0 j * A 1 j) = β ^ 2 by linear_combination (A 0 j + A 1 j + β) * hcol j,
            Finset.sum_const, nsmul_eq_mul, hScard]
        rw [show A 1 j₁ = β - A 0 j₁ by linear_combination hcol j₁,
          show A 1 j₂ = β - A 0 j₂ by linear_combination hcol j₂] at eq1 eq2
        have hprod : 2 * (A 0 j₁ - A 0 j₂) * (4 * β + ((m : F) - 2) * β ^ 2) = 0 := by
          linear_combination eq1 - eq2 - 2 * (A 0 j₁ - A 0 j₂) * eq6
        exact sub_eq_zero.mp ((mul_eq_zero.mp
          ((mul_eq_zero.mp hprod).resolve_right h4)).resolve_left h2)
    let j₀ : Fin m := ⟨0, by omega⟩; let c : F := A 0 j₀
    have ha_c : ∀ j : Fin m, A 0 j = c := fun j ↦ ha_const j j₀
    have hb_eq : ∀ j : Fin m, A 1 j = β - c := fun j ↦ by linear_combination hcol j - ha_c j
    have hm_ne : (m : F) ≠ 0 := fun hm0 ↦ by
      rw [hm0, zero_mul] at hmβ; exact neg_ne_zero.mpr h2 hmβ.symm
    have hconst : ∀ (g : Fin m → F) (v : F), (∀ j, g j = v) → ∑ j : Fin m, g j = (m : F) * v :=
      fun g v hg ↦ by rw [Finset.sum_congr rfl fun j _ ↦ hg j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hα_mc : α = (m : F) * c := hα0.symm.trans (hconst (A 0) c ha_c)
    have hβ2c : β = 2 * c := by
      have hc_eq : c = β - c :=
        mul_left_cancel₀ hm_ne (hα_mc.symm.trans (hα1.symm.trans (hconst (A 1) (β - c) hb_eq)))
      linear_combination -hc_eq
    have hb_c : ∀ j : Fin m, A 1 j = c := fun j ↦ by linear_combination hb_eq j + hβ2c
    have h2mc2 : 2 * (m : F) * c ^ 2 = -1 := by rw [hβ2c, hα_mc] at hαβ; linear_combination hαβ
    let σ₀ : Equiv.Perm (Fin 2 ⊕ Fin m) := Equiv.swap (Sum.inl 0) (Sum.inr j₀)
    have hB₀ : ∀ r s : Fin 2,
        (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F) σ₀ *
          (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ) r s =
        Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A r (σ₀ (Sum.inl s)) +
          ((1 : Matrix (Fin 2) (Fin 2) F) r 0 * c + ((m : F) - 1) * c ^ 2) := fun r s ↦ by
      rw [mul_perm_mul_transpose_fromCols_two_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        Finset.sum_congr rfl fun j hj ↦ show Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A r
            (σ₀ (Sum.inr j)) * A s j = c ^ 2 by
          rw [show σ₀ (Sum.inr j) = Sum.inr j from
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [(Finset.mem_erase.mp hj).1]),
            Matrix.fromCols_apply_inr]
          fin_cases r <;> fin_cases s <;> simp [ha_c, hb_c, sq],
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
        show σ₀ (Sum.inr j₀) = Sum.inl 0 from Equiv.swap_apply_right _ _, Matrix.fromCols_apply_inl]
      fin_cases s <;> simp [ha_c, hb_c]
    have hdet0 : (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F)
        σ₀ * (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ).det = 0 :=
      by_contra fun hne ↦ hnot (isLCEDMatrix_iff_det_ne_zero.mpr ⟨σ₀, hne⟩)
    rw [Matrix.det_fin_two, hB₀ 0 0, hB₀ 1 1, hB₀ 0 1, hB₀ 1 0,
      show σ₀ (Sum.inl 1) = Sum.inl 1 from Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      at hdet0
    simp only [σ₀, Equiv.swap_apply_left, Matrix.fromCols_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.one_apply, ↓reduceIte, one_mul, Fin.isValue, zero_ne_one, one_ne_zero, zero_mul,
      zero_add, ha_c, hb_c] at hdet0
    exact hβ2c.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp
      (by linear_combination 2 * hdet0 - h2mc2 : -(2 * c - 1) ^ 2 = 0))))

/-- If `G = (I_2 | A)` is a non-LCED `2 × (2 + m)` matrix over an arbitrary field `F`, then every
row of `G` sums to `0` and every column of `G` sums to `1`. -/
theorem rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two
    {m : ℕ} {A : Matrix (Fin 2) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)) :
    (∀ i : Fin 2, ∑ c : Fin 2 ⊕ Fin m,
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A i c = 0) ∧
    (∀ c : Fin 2 ⊕ Fin m, ∑ i : Fin 2,
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A i c = 1) := by
  match m with
  | 0 =>
    exfalso; apply hnot; rw [isLCEDMatrix_def]; refine ⟨1, ?_⟩
    rw [show Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A * Matrix.permMatrixHom (R := F) 1 *
        (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) A)ᵀ = (1 : Matrix (Fin 2) (Fin 2) F) by
      ext i j; simp [map_one, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]]
    exact isUnit_one
  | 1 =>
    have hA : A = colMat (fun i : Fin 2 ↦ A i 0) := by ext i j; rw [Subsingleton.elim j 0]; rfl
    rw [hA] at hnot ⊢
    exact rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_col hnot
  | m' + 2 =>
    let m := m' + 2
    obtain ⟨β, hmβ, hcol_sum⟩ :=
      exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition hnot (piCondition_two F)
    have hcol : ∀ j : Fin m, A 0 j + A 1 j = β := fun j ↦ by
      simpa [Fin.sum_univ_two] using hcol_sum j
    let M : Matrix (Fin 2) (Fin 2) F := A * Aᵀ
    obtain ⟨hM11, hM01, hM10⟩ := symm_two_eq_of_forall_perm_hasEigenvalue_neg_one (M := M)
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])
      (fun σ ↦ by simpa only [M, map_one, Matrix.mul_one] using
        hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix hnot (1 : Equiv.Perm (Fin m)) σ)
    have hβ_row : ∀ r : Fin 2, β * (∑ j : Fin m, A r j) = -1 := fun r ↦ by
      have hsum : M r 0 + M r 1 = -1 := by
        fin_cases r
        · change M 0 0 + M 0 1 = -1; linear_combination hM01
        · change M 1 0 + M 1 1 = -1; linear_combination hM10 + hM11
      have hfac : M r 0 + M r 1 = β * (∑ j : Fin m, A r j) := by
        simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by linear_combination A r j * hcol j
      exact hfac.symm.trans hsum
    have hβa := hβ_row 0; have hβb := hβ_row 1
    have hβ_ne : β ≠ 0 := by
      rintro rfl; rw [zero_mul] at hβa; exact one_ne_zero (neg_eq_zero.mp hβa.symm)
    let α : F := ∑ j : Fin m, A 0 j
    have hα1 : ∑ j : Fin m, A 1 j = α := mul_left_cancel₀ hβ_ne (hβb.trans hβa.symm)
    have hβ1 : β = 1 := by
      by_cases h2 : (2 : F) = 0
      · exact beta_eq_one_of_rank_two_char_two (by omega) hnot h2 rfl hβa hmβ hcol
      · exact beta_eq_one_of_rank_two_char_ne_two (by omega) hnot h2 rfl hα1 hβa hmβ hcol
    have hα_neg1 : α = -1 := by simpa [hβ1] using hβa
    refine ⟨fun i ↦ ?_, (colSum_fromCols_one_eq_one_iff A).mpr fun j ↦ (hcol_sum j).trans hβ1⟩
    simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    fin_cases i
    · change 1 + α = 0; rw [hα_neg1, add_neg_cancel]
    · change 1 + ∑ j : Fin m, A 1 j = 0; rw [hα1, hα_neg1, add_neg_cancel]

/-- Over an arbitrary field `F`, every non-LCED linear code `C` of dimension `2` satisfies
`allOnes ∈ C ⊓ C.euclideanDual`. -/
theorem allOnes_mem_inf_euclideanDual_of_finrank_two
    {n : ℕ} {C : LinearCode F (Fin n)} (hdim : Module.finrank F C = 2) (hnot : ¬ IsLCED C) :
    allOnes F (Fin n) ∈ C ⊓ C.euclideanDual := by
  have hle : 2 ≤ n := by
    rw [← hdim]; simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  exact allOnes_mem_inf_euclideanDual_of_standardForm_implies hdim (by omega : n = 2 + (n - 2))
    hnot fun _ h ↦ rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two h

/-- If `G = (I_k | A)` is a non-LCED `k × (k + 2)` matrix over an arbitrary field `F`, then every
row of `G` sums to `0` and every column of `G` sums to `1`. -/
theorem rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_codim_two
    {k : ℕ} {A : Matrix (Fin k) (Fin 2) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A)) :
    (∀ i : Fin k, ∑ c : Fin k ⊕ Fin 2,
      Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 0) ∧
    (∀ c : Fin k ⊕ Fin 2, ∑ i : Fin k,
      Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 1) := by
  obtain ⟨hrow', hcol'⟩ := rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two
    ((isLCEDMatrix_fromCols_one_iff_neg_transpose A).not.mp hnot)
  refine ⟨fun i ↦ ?_, (colSum_fromCols_one_eq_one_iff A).mpr fun j ↦ ?_⟩
  · have hi := hcol' (Sum.inr i)
    simp only [Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.transpose_apply,
      Finset.sum_neg_distrib] at hi
    simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linear_combination -hi
  · have hj := hrow' j
    simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.neg_apply,
      Matrix.transpose_apply, Finset.sum_neg_distrib] at hj
    linear_combination -hj

/-- Over an arbitrary field `F`, every non-LCED `[k + 2, k]` linear code `C` satisfies
`allOnes ∈ C ⊓ C.euclideanDual`. -/
theorem allOnes_mem_inf_euclideanDual_of_codim_two
    {k : ℕ} {C : LinearCode F (Fin (k + 2))} (hdim : Module.finrank F C = k) (hnot : ¬ IsLCED C) :
    allOnes F (Fin (k + 2)) ∈ C ⊓ C.euclideanDual :=
  allOnes_mem_inf_euclideanDual_of_standardForm_implies hdim rfl hnot
    fun _ h ↦ rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_codim_two h

end RankAndCodimTwo

/-! ### Joint intended-domain non-vacuity checks -/

section NonVacuity

/-- Local primality witness for `5`, scoped to the non-vacuity section of this module. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem finrank_generatedBy_fromCols_one_submatrix {F : Type*} [Field F] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) F) :
    Module.finrank F ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix id
      (finSumFinEquiv (m := k) (n := m)).symm).generatedBy = k := by
  let G0 := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A
  have hli : LinearIndependent F (G0.submatrix id (finSumFinEquiv (m := k) (n := m)).symm).row :=
    (Matrix.linearIndependent_row_one_fromCols A).map'
      (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := k) (n := m)).symm).toLinearMap
      (LinearEquiv.ker _)
  rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- Non-vacuity witness for characteristic-`2` `[6, 3]` and odd-parameter results: the `3 × 6`
binary matrix `(I_3 | J_3)` over `ZMod 2` (where `J_3` is the `3 × 3` all-ones matrix) is
non-LCED, with all row sums `0` and all column sums `1`. -/
theorem nonvacuity_char_two_three_six :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) A) ∧
      (∀ i : Fin 3, ∑ c : Fin 3 ⊕ Fin 3,
        Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) A i c = 0) ∧
      (∀ c : Fin 3 ⊕ Fin 3, ∑ i : Fin 3,
        Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) A i c = 1) := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) A) :=
    not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem (fun i ↦ by fin_cases i <;> decide)
      ((allOnes_mem_generatedBy_fromCols_one_iff_colSum_one A).mpr
        (fun j ↦ by fin_cases j <;> decide))
  exact ⟨hnot, rowSum_zero_and_colSum_one_of_char_two_three_six hnot⟩

/-- Non-vacuity witness for rank-`2` and codimension-`2` non-LCED matrices in characteristic `2`:
the `2 × 4` binary matrix `(I_2 | A)` with `A i j = if i = j then 0 else 1` is non-LCED, with all
row sums `0` and all column sums `1`. -/
theorem nonvacuity_char_two_rank_two :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
    ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) A) ∧
      (∀ i : Fin 2, ∑ c : Fin 2 ⊕ Fin 2,
        Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) A i c = 0) ∧
      (∀ c : Fin 2 ⊕ Fin 2, ∑ i : Fin 2,
        Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) A i c = 1) := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) A) :=
    not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem (fun i ↦ by fin_cases i <;> decide)
      ((allOnes_mem_generatedBy_fromCols_one_iff_colSum_one A).mpr
        (fun j ↦ by fin_cases j <;> decide))
  exact ⟨hnot, rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two hnot⟩

/-- Non-vacuity witnesses for characteristic-`0` and odd-degree Legendre-symbol LCED criteria:
1. A concrete `[4, 2]` code over `ℚ` satisfying `¬ IsSquare (-2 / (4 - 2))` is LCED;
2. A concrete `[6, 2]` code over `ZMod 5` (`p = 5`, `m = 1`, `t = 3`, `k = 2`) satisfies Case 1 of
   the Legendre-symbol family and is LCED. -/
theorem nonvacuity_charZero_and_legendre :
    (∃ C : LinearCode ℚ (Fin 4),
      Module.finrank ℚ C = 2 ∧ ¬ IsSquare (-(2 : ℚ) / ((4 - 2 : ℕ) : ℚ)) ∧ IsLCED C) ∧
    (∃ C : LinearCode (ZMod 5) (Fin (3 * 2)), Module.finrank (ZMod 5) C = 2 ∧ IsLCED C) := by
  refine ⟨?_, ?_⟩
  · let G : Matrix (Fin 2) (Fin 4) ℚ :=
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ)).submatrix id
        (finSumFinEquiv (m := 2) (n := 2)).symm
    have hdim := finrank_generatedBy_fromCols_one_submatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
    have hnsq : ¬ IsSquare (-(2 : ℚ) / ((4 - 2 : ℕ) : ℚ)) := by
      rintro ⟨r, hr⟩; norm_num at hr; nlinarith [mul_self_nonneg r]
    exact ⟨G.generatedBy, hdim, hnsq, isLCED_of_charZero_not_isSquare G.generatedBy hdim hnsq⟩
  · let G : Matrix (Fin 2) (Fin (3 * 2)) (ZMod 5) :=
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
        (0 : Matrix (Fin 2) (Fin 4) (ZMod 5))).submatrix id (finSumFinEquiv (m := 2) (n := 4)).symm
    have hdim := finrank_generatedBy_fromCols_one_submatrix (0 : Matrix (Fin 2) (Fin 4) (ZMod 5))
    exact ⟨G.generatedBy, hdim, isLCED_of_example_legendre_cases_fintype (p := 5) (m := 1) (t := 3)
      (k := 2) (by simp) ⟨0, rfl⟩ le_rfl (by decide) G.generatedBy hdim (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

end NonVacuity

end Papers.arxiv_2408_05509
