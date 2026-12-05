module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.SingleClass
public import Papers.arxiv_2405_04106.ClassSizes
public import Papers.arxiv_2405_04106.SQR
public import Papers.arxiv_2405_04106.SQD
public import Papers.arxiv_2405_04106.LModuleTheory
public import Papers.arxiv_2405_04106.LModuleCounts
public import Mathlib.Algebra.Field.ZMod

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Enumeration of core subsets of `M_2(F_2)` (`Example \ref{M_2(2) example}`)

This module formalizes the minimal polynomial classification, `Table \ref{M_2(2) class table}`,
the purely core count `10400`, and the three-case enumeration of core non-purely-core subsets in
`Example \ref{M_2(2) example}` (`54 + 54 + 1944 = 2052`, total `12452`) for `M_2(ZMod 2)` from
Rissner and Werner (`arXiv:2405.04106`), working under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.m2_2_minpolys_nodup` and
  `Papers.arxiv_2405_04106.m2_2_minpolys_exhaust`: distinctness and exhaustion of the six
  minimal polynomials `X`, `X + 1`, `X^2 + X + 1`, `X^2`, `(X + 1)^2`, and `X * (X + 1)` over
  `ZMod 2`.
* `Papers.arxiv_2405_04106.table_M2_2`: class sizes, core counts, and noncore counts of
  `Table \ref{M_2(2) class table}`.
* `Papers.arxiv_2405_04106.m2_2_natCard_isPurelyCore`: `10400` purely core subsets in
  `M_2(ZMod 2)`.
* `Papers.arxiv_2405_04106.m2_2_nonSQDClass` and
  `Papers.arxiv_2405_04106.m2_2_decomp_of_isCore_not_isPurelyCore`: decomposition `S = S₀ ∪ T`
  and divisibility `X ∣ φ₀ ∨ X + 1 ∣ φ₀`.
* `Papers.arxiv_2405_04106.m2_2_natCard_case1`, `m2_2_natCard_case2`, `m2_2_natCard_case3`:
  the three cases (`54`, `54`, `1944`) of `Example \ref{M_2(2) example}`.
* `Papers.arxiv_2405_04106.m2_2_natCard_core_not_purelyCore` and
  `Papers.arxiv_2405_04106.m2_2_natCard_core`: totals `2052` and `12452`.

## Source correspondence

* `section-examples.tex:59-74`: `Fact \ref{fact:Phi}` (imported from `Defs.lean`).
* `section-examples.tex:77-176`: `Table \ref{M_2(2) class table}` and
  `Example \ref{M_2(2) example}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

local instance instFactPrimeTwoM22 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance instFiniteSetM22 {α : Type*} [Finite α] : Finite (Set α) := by
  classical
  exact Finite.of_equiv (α → Bool)
    { toFun := fun f => { a | f a = true }
      invFun := fun S a => decide (a ∈ S)
      left_inv := fun f => funext fun a => by cases h : f a <;> simp [h]
      right_inv := fun S => Set.ext fun a => by simp }

section MinimalPolynomialsM22

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

private lemma zmod_two_X_sub_C_one : (X - C (1 : ZMod 2)) = X + 1 := by
  have h1 : -(1 : ZMod 2) = 1 := by decide
  rw [sub_eq_add_neg, ← C_neg, h1, C_1]

private lemma zmod_two_X_add_one_sq : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + C (2 : ZMod 2) * X + 1 := by rw [map_ofNat]; ring
    _ = X ^ 2 + 1 := by rw [h2, C_0, zero_mul, add_zero]

private lemma zmod_two_sqd_poly_eq :
    (X : (ZMod 2)[X]) * (X + 1) = (X - C 0) * (X - C 1) := by
  rw [C_0, sub_zero, zmod_two_X_sub_C_one]

private lemma zmod_two_sqd_poly_eq_of_ne {a b : ZMod 2} (hab : a ≠ b) :
    (X - C a) * (X - C b) = X * (X + 1) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · exact absurd rfl hab
  · exact zmod_two_sqd_poly_eq.symm
  · rw [mul_comm]; exact zmod_two_sqd_poly_eq.symm
  · exact absurd rfl hab

private lemma eq_X_sq_add_C_mul_X_add_C_f2 {m : (ZMod 2)[X]} (hm : m.Monic)
    (hdeg : m.natDegree = 2) :
    m = X ^ 2 + C (m.coeff 1) * X + C (m.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_C]
  · simp [coeff_C]
  · by_cases hk : k = 0
    · subst hk
      have hlc : m.leadingCoeff = 1 := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      simp [hlc]
    · have hk2 : m.natDegree < k + 2 := by rw [hdeg]; omega
      have hm0 : m.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk2
      have hX2 : ((X : (ZMod 2)[X]) ^ 2).coeff (k + 2) = 0 := by
        rw [coeff_X_pow]; simp [hk]
      simp [hm0, hX2]

/-- `X` is a monic linear polynomial over `ZMod 2`. -/
theorem m2_2_isLin_X : IsLin (X : (ZMod 2)[X]) :=
  isLin_iff_exists_X_sub_C.mpr ⟨0, by simp⟩

/-- `X + 1` is a monic linear polynomial over `ZMod 2`. -/
theorem m2_2_isLin_X_add_one : IsLin (X + 1 : (ZMod 2)[X]) :=
  isLin_iff_exists_X_sub_C.mpr ⟨1, zmod_two_X_sub_C_one.symm⟩

/-- `X ^ 2` is an SQR polynomial over `ZMod 2`. -/
theorem m2_2_isSQR_X_sq : IsSQR (X ^ 2 : (ZMod 2)[X]) :=
  isSQR_iff.mpr ⟨0, by simp⟩

/-- `(X + 1) ^ 2` is an SQR polynomial over `ZMod 2`. -/
theorem m2_2_isSQR_X_add_one_sq : IsSQR ((X + 1) ^ 2 : (ZMod 2)[X]) :=
  isSQR_iff.mpr ⟨1, by rw [zmod_two_X_sub_C_one]⟩

/-- `X * (X + 1)` is an SQD polynomial over `ZMod 2`. -/
theorem m2_2_isSQD : IsSQD (X * (X + 1) : (ZMod 2)[X]) :=
  isSQD_iff.mpr ⟨0, 1, zero_ne_one, zmod_two_sqd_poly_eq⟩

private lemma natDegree_X_add_one_f2 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
  rw [← zmod_two_X_sub_C_one, natDegree_X_sub_C]

/-- `X ^ 2 + X + 1` is a monic irreducible quadratic polynomial over `ZMod 2`. -/
theorem m2_2_isIRR : IsIRR (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg_lt : (X + 1 : (ZMod 2)[X]).natDegree < ((X : (ZMod 2)[X]) ^ 2).natDegree := by
    rw [natDegree_X_add_one_f2, natDegree_X_pow]; omega
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hmon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    rw [add_assoc]
    exact (monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hdeg_lt)
  have hev0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval 0 ≠ 0 := by simp
  have hev1 : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval 1 ≠ 0 := by
    simp only [eval_add, eval_pow, eval_X, eval_one]; decide
  rcases quad_monic_trichotomy hmon hdeg with hirr | hsqr | hsqd
  · exact hirr
  · exfalso; obtain ⟨a, ha⟩ := isSQR_iff.mp hsqr
    have hroot : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval a = 0 := by rw [ha]; simp
    rcases zmod_two_cases a with rfl | rfl <;> contradiction
  · exfalso; obtain ⟨a, _, _, ha⟩ := isSQD_iff.mp hsqd
    have hroot : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval a = 0 := by rw [ha]; simp
    rcases zmod_two_cases a with rfl | rfl <;> contradiction

theorem m2_2_isLin_iff {m : (ZMod 2)[X]} : IsLin m ↔ m = X ∨ m = X + 1 := by
  rw [isLin_iff_exists_X_sub_C]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩
  · rcases zmod_two_cases a with rfl | rfl
    · exact .inl (by simpa using ha)
    · exact .inr (ha.trans zmod_two_X_sub_C_one)
  · rcases h with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, zmod_two_X_sub_C_one.symm⟩

theorem m2_2_isSQR_iff {m : (ZMod 2)[X]} : IsSQR m ↔ m = X ^ 2 ∨ m = (X + 1) ^ 2 := by
  rw [isSQR_iff]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩
  · rcases zmod_two_cases a with rfl | rfl
    · exact .inl (by simpa using ha)
    · rw [zmod_two_X_sub_C_one] at ha; exact .inr ha
  · rcases h with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [zmod_two_X_sub_C_one]⟩

theorem m2_2_isSQD_iff {m : (ZMod 2)[X]} : IsSQD m ↔ m = X * (X + 1) := by
  rw [isSQD_iff]
  refine ⟨fun ⟨a, b, hab, hm⟩ => hm.trans (zmod_two_sqd_poly_eq_of_ne hab),
    fun hm => ⟨0, 1, zero_ne_one, hm.trans zmod_two_sqd_poly_eq⟩⟩

theorem m2_2_isIRR_iff {m : (ZMod 2)[X]} : IsIRR m ↔ m = X ^ 2 + X + 1 := by
  refine ⟨fun hm => ?_, fun h => h ▸ m2_2_isIRR⟩
  have heq := eq_X_sq_add_C_mul_X_add_C_f2 hm.monic hm.natDegree_eq
  rcases zmod_two_cases (m.coeff 1) with h1 | h1 <;>
    rcases zmod_two_cases (m.coeff 0) with h0 | h0 <;> rw [h1, h0] at heq
  · exact absurd hm ((by simpa using heq : m = X ^ 2) ▸ not_isIRR_of_isSQR m2_2_isSQR_X_sq)
  · exact absurd hm ((by rw [zmod_two_X_add_one_sq]; simpa using heq : m = (X + 1) ^ 2) ▸
      not_isIRR_of_isSQR m2_2_isSQR_X_add_one_sq)
  · exact absurd hm ((by calc
      m = X ^ 2 + X := by simpa using heq
      _ = X * (X + 1) := by ring) ▸ not_isIRR_of_isSQD m2_2_isSQD)
  · simpa [add_assoc] using heq

/-- The six minimal polynomials of `M_2(ZMod 2)` are pairwise distinct. -/
theorem m2_2_minpolys_nodup :
    ([X, X + 1, X ^ 2 + X + 1, X ^ 2, (X + 1) ^ 2, X * (X + 1)] :
      List (ZMod 2)[X]).Nodup := by
  let sig : (ZMod 2)[X] → ℕ × ZMod 2 × ZMod 2 := fun p => (p.natDegree, p.eval 0, p.eval 1)
  have hsig :
      ([X, X + 1, X ^ 2 + X + 1, X ^ 2, (X + 1) ^ 2, X * (X + 1)] :
        List (ZMod 2)[X]).map sig =
        [(1, 0, 1), (1, 1, 0), (2, 1, 1), (2, 0, 1), (2, 1, 0), (2, 0, 0)] := by
    simp only [List.map_cons, List.map_nil, sig]
    have h0 : ((X : (ZMod 2)[X]) + 1).eval 1 = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h1 : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval 1 = 1 := by
      simp only [eval_add, eval_pow, eval_X, eval_one]; decide
    have h2 : ((X + 1 : (ZMod 2)[X]) ^ 2).eval 1 = 0 := by
      simp only [eval_pow, eval_add, eval_X, eval_one]; decide
    have h3 : ((X : (ZMod 2)[X]) * (X + 1)).eval 1 = 0 := by
      simp only [eval_mul, eval_add, eval_X, eval_one]; decide
    simp [h0, h1, h2, h3, m2_2_isIRR.natDegree_eq, m2_2_isSQR_X_add_one_sq.natDegree_eq,
      m2_2_isSQD.natDegree_eq]
  refine List.Nodup.of_map sig ?_
  rw [hsig]; decide

/-- The six polynomials `X`, `X + 1`, `X^2 + X + 1`, `X^2`, `(X + 1)^2`, and `X * (X + 1)`
exhaust all LIN, IRR, SQR, and SQD polynomials over `ZMod 2`. -/
theorem m2_2_minpolys_exhaust :
    { m : (ZMod 2)[X] | IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m } =
      {X, X + 1, X ^ 2 + X + 1, X ^ 2, (X + 1) ^ 2, X * (X + 1)} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    m2_2_isLin_iff, m2_2_isIRR_iff, m2_2_isSQR_iff, m2_2_isSQD_iff]
  tauto

/-- Every matrix in `M_2(ZMod 2)` has minimal polynomial of type LIN, IRR, SQR, or SQD. -/
theorem m2_2_minpoly_mem (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    IsLin (minpoly (ZMod 2) A) ∨ IsIRR (minpoly (ZMod 2) A) ∨
      IsSQR (minpoly (ZMod 2) A) ∨ IsSQD (minpoly (ZMod 2) A) := by
  have hmon : (minpoly (ZMod 2) A).Monic := minpoly.monic (Matrix.isIntegral A)
  have hpos : 0 < (minpoly (ZMod 2) A).natDegree := minpoly.natDegree_pos (Matrix.isIntegral A)
  have hle : (minpoly (ZMod 2) A).natDegree ≤ 2 := by
    have hd := Matrix.minpoly_dvd_charpoly A
    have := Polynomial.natDegree_le_of_dvd hd (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  by_cases h1 : (minpoly (ZMod 2) A).natDegree = 1
  · exact .inl (isLin_iff.mpr ⟨hmon, h1⟩)
  · exact .inr (quad_monic_trichotomy hmon (by omega))

end MinimalPolynomialsM22

section TableM22

/-- `Table \ref{M_2(2) class table}`: class sizes, core subset counts, and noncore subset counts
for all six minimal polynomial classes of `M_2(ZMod 2)`. -/
theorem table_M2_2 :
    ((minpolyClass (ZMod 2) X).ncard = 1 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) X ∧ IsCore S } = 2 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) X ∧ ¬ IsCore S } = 0) ∧
    ((minpolyClass (ZMod 2) (X + 1)).ncard = 1 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X + 1) ∧ IsCore S } = 2 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X + 1) ∧ ¬ IsCore S } = 0) ∧
    ((minpolyClass (ZMod 2) (X ^ 2 + X + 1)).ncard = 2 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧ IsCore S } = 2 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧ ¬ IsCore S } = 2) ∧
    ((minpolyClass (ZMod 2) (X ^ 2)).ncard = 3 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X ^ 2) ∧ IsCore S } = 5 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X ^ 2) ∧ ¬ IsCore S } = 3) ∧
    ((minpolyClass (ZMod 2) ((X + 1) ^ 2)).ncard = 3 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) ((X + 1) ^ 2) ∧ IsCore S } = 5 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) ((X + 1) ^ 2) ∧ ¬ IsCore S } = 3) ∧
    ((minpolyClass (ZMod 2) (X * (X + 1))).ncard = 6 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ IsCore S } = 52 ∧
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ ¬ IsCore S } = 12) := by
  have hc2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨⟨ncard_minpolyClass_isLin m2_2_isLin_X,
        natCard_core_subsets_isLin m2_2_isLin_X,
        natCard_noncore_subsets_isLin m2_2_isLin_X⟩,
      ⟨ncard_minpolyClass_isLin m2_2_isLin_X_add_one,
        natCard_core_subsets_isLin m2_2_isLin_X_add_one,
        natCard_noncore_subsets_isLin m2_2_isLin_X_add_one⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [ncard_minpolyClass_isIRR m2_2_isIRR, hc2]; norm_num
  · rw [natCard_core_subsets_isIRR m2_2_isIRR, hc2]; norm_num
  · rw [natCard_noncore_subsets_isIRR m2_2_isIRR, hc2]; norm_num
  · rw [ncard_minpolyClass_isSQR m2_2_isSQR_X_sq, hc2]; norm_num
  · rw [natCard_core_subsets_isSQR m2_2_isSQR_X_sq, hc2]; norm_num
  · rw [natCard_noncore_subsets_isSQR m2_2_isSQR_X_sq, hc2]; norm_num
  · rw [ncard_minpolyClass_isSQR m2_2_isSQR_X_add_one_sq, hc2]; norm_num
  · rw [natCard_core_subsets_isSQR m2_2_isSQR_X_add_one_sq, hc2]; norm_num
  · rw [natCard_noncore_subsets_isSQR m2_2_isSQR_X_add_one_sq, hc2]; norm_num
  · rw [ncard_minpolyClass_isSQD m2_2_isSQD, hc2]; norm_num
  · rw [natCard_core_subsets_isSQD m2_2_isSQD, hc2]; norm_num
  · rw [natCard_noncore_subsets_isSQD m2_2_isSQD, hc2]; norm_num

end TableM22

section PartitionHelpers

/-- The union `C₀` of all non-SQD minimal polynomial classes in `M_2(ZMod 2)`. -/
noncomputable def m2_2_nonSQDClass : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  minpolyClass (ZMod 2) X ∪ minpolyClass (ZMod 2) (X + 1) ∪
    minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∪
    minpolyClass (ZMod 2) (X ^ 2) ∪ minpolyClass (ZMod 2) ((X + 1) ^ 2)

theorem m2_2_nonSQDClass_def :
    m2_2_nonSQDClass =
      minpolyClass (ZMod 2) X ∪ minpolyClass (ZMod 2) (X + 1) ∪
        minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∪
        minpolyClass (ZMod 2) (X ^ 2) ∪ minpolyClass (ZMod 2) ((X + 1) ^ 2) := by
  rw [m2_2_nonSQDClass]

theorem mem_m2_2_nonSQDClass_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    A ∈ m2_2_nonSQDClass ↔
      minpoly (ZMod 2) A = X ∨ minpoly (ZMod 2) A = X + 1 ∨
        minpoly (ZMod 2) A = X ^ 2 + X + 1 ∨
        minpoly (ZMod 2) A = X ^ 2 ∨ minpoly (ZMod 2) A = (X + 1) ^ 2 := by
  simp only [m2_2_nonSQDClass_def, Set.mem_union, mem_minpolyClass_iff, or_assoc]

theorem mem_m2_2_nonSQDClass_iff_notMem_sqd {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    A ∈ m2_2_nonSQDClass ↔ A ∉ minpolyClass (ZMod 2) (X * (X + 1)) := by
  have hnodup := m2_2_minpolys_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  have hex : minpoly (ZMod 2) A ∈
      ({X, X + 1, X ^ 2 + X + 1, X ^ 2, (X + 1) ^ 2, X * (X + 1)} : Set (ZMod 2)[X]) :=
    m2_2_minpolys_exhaust ▸ m2_2_minpoly_mem A
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hex
  rw [mem_m2_2_nonSQDClass_iff, mem_minpolyClass_iff]
  rcases hnodup with ⟨⟨_, _, _, _, h5⟩, ⟨_, _, _, h9⟩, ⟨_, _, h12⟩, ⟨_, h14⟩, ⟨h15, _⟩⟩
  refine ⟨fun h => ?_, fun hne => ?_⟩
  · rcases h with hm | hm | hm | hm | hm <;> rw [hm]
    · exact h5
    · exact h9
    · exact h12
    · exact h14
    · exact h15
  · rcases hex with hm | hm | hm | hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (.inl hm))
    · exact .inr (.inr (.inr (.inl hm)))
    · exact .inr (.inr (.inr (.inr hm)))
    · exact absurd hm hne

private lemma disjoint_m2_2_nonSQDClass_sqd :
    Disjoint m2_2_nonSQDClass (minpolyClass (ZMod 2) (X * (X + 1))) :=
  Set.disjoint_left.mpr fun _ hA => mem_m2_2_nonSQDClass_iff_notMem_sqd.mp hA

private lemma m2_2_nonSQDClass_union_sqd :
    m2_2_nonSQDClass ∪ minpolyClass (ZMod 2) (X * (X + 1)) = Set.univ := by
  ext A
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_m2_2_nonSQDClass_iff_notMem_sqd]
  exact em' _

private noncomputable def m2_2_zeroPart : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  minpolyClass (ZMod 2) X ∪ minpolyClass (ZMod 2) (X ^ 2)

private noncomputable def m2_2_onePart : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  minpolyClass (ZMod 2) (X + 1) ∪ minpolyClass (ZMod 2) ((X + 1) ^ 2)

private lemma m2_2_nonSQDClass_eq_parts :
    m2_2_nonSQDClass =
      (m2_2_zeroPart ∪ m2_2_onePart) ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) := by
  ext A; simp only [mem_m2_2_nonSQDClass_iff, Set.mem_union, m2_2_zeroPart, m2_2_onePart,
    mem_minpolyClass_iff]; tauto

private lemma disjoint_minpolyClass_of_ne {m₁ m₂ : (ZMod 2)[X]} (hne : m₁ ≠ m₂) :
    Disjoint (minpolyClass (ZMod 2) m₁) (minpolyClass (ZMod 2) m₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 =>
    hne ((mem_minpolyClass_iff.mp h1).symm.trans (mem_minpolyClass_iff.mp h2))

private lemma m2_2_parts_disjoint :
    Disjoint m2_2_zeroPart m2_2_onePart ∧
      Disjoint (m2_2_zeroPart ∪ m2_2_onePart) (minpolyClass (ZMod 2) (X ^ 2 + X + 1)) ∧
      Disjoint (minpolyClass (ZMod 2) X) (minpolyClass (ZMod 2) (X ^ 2)) ∧
      Disjoint (minpolyClass (ZMod 2) (X + 1)) (minpolyClass (ZMod 2) ((X + 1) ^ 2)) := by
  have hnodup := m2_2_minpolys_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14, h15, _⟩, ⟨h23, h24, h25, _⟩, ⟨h34, h35, _⟩,
    ⟨h45, _⟩, _⟩
  refine ⟨?_, ?_, disjoint_minpolyClass_of_ne h14, disjoint_minpolyClass_of_ne h25⟩
  · exact Disjoint.union_left
      (Disjoint.union_right (disjoint_minpolyClass_of_ne h12) (disjoint_minpolyClass_of_ne h15))
      (Disjoint.union_right (disjoint_minpolyClass_of_ne (Ne.symm h24))
        (disjoint_minpolyClass_of_ne h45))
  · exact Disjoint.union_left
      (Disjoint.union_left (disjoint_minpolyClass_of_ne h13)
        (disjoint_minpolyClass_of_ne (Ne.symm h34)))
      (Disjoint.union_left (disjoint_minpolyClass_of_ne h23)
        (disjoint_minpolyClass_of_ne (Ne.symm h35)))

private def IsClassUnion (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) : Prop :=
  ∀ m : (ZMod 2)[X], U ∩ minpolyClass (ZMod 2) m = ∅ ∨ minpolyClass (ZMod 2) m ⊆ U

private lemma isClassUnion_minpolyClass (m : (ZMod 2)[X]) :
    IsClassUnion (minpolyClass (ZMod 2) m) := fun m' => by
  by_cases hm : m' = m
  · subst hm; exact .inr Set.Subset.rfl
  · exact .inl (Set.disjoint_iff_inter_eq_empty.mp (disjoint_minpolyClass_of_ne (Ne.symm hm)))

private lemma IsClassUnion.union {U V : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hU : IsClassUnion U) (hV : IsClassUnion V) : IsClassUnion (U ∪ V) := fun m => by
  rcases hU m with hu | hu <;> rcases hV m with hv | hv
  · exact .inl (by rw [Set.union_inter_distrib_right, hu, hv, Set.empty_union])
  · exact .inr (hv.trans Set.subset_union_right)
  · exact .inr (hu.trans Set.subset_union_left)
  · exact .inr (hu.trans Set.subset_union_left)

private lemma isPurelyCore_inter_of_isClassUnion {U S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hU : IsClassUnion U) (hS : IsPurelyCore S) : IsPurelyCore (S ∩ U) := by
  rw [isPurelyCore_def] at hS ⊢
  intro m
  rcases hU m with hu | hu
  · have : (S ∩ U) ∩ minpolyClass (ZMod 2) m = ∅ := by
      rw [Set.inter_assoc, hu, Set.inter_empty]
    rw [this]; exact isCore_empty
  · have : (S ∩ U) ∩ minpolyClass (ZMod 2) m = S ∩ minpolyClass (ZMod 2) m := by
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hu]
    rw [this]; exact hS m

private lemma isPurelyCore_iff_on_classUnion {U V : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hU : IsClassUnion U) (hV : IsClassUnion V)
    {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))} (hS : S ⊆ U ∪ V) :
    IsPurelyCore S ↔ IsPurelyCore (S ∩ U) ∧ IsPurelyCore (S ∩ V) := by
  refine ⟨fun h => ⟨isPurelyCore_inter_of_isClassUnion hU h,
      isPurelyCore_inter_of_isClassUnion hV h⟩,
    fun ⟨h1, h2⟩ => (isPurelyCore_def S).mpr fun m => ?_⟩
  rw [isPurelyCore_def] at h1 h2
  have heq : S ∩ minpolyClass (ZMod 2) m =
      ((S ∩ U) ∩ minpolyClass (ZMod 2) m) ∪ ((S ∩ V) ∩ minpolyClass (ZMod 2) m) := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨hA, hAm⟩ => (hS hA).elim (fun hu => .inl ⟨⟨hA, hu⟩, hAm⟩)
      (fun hv => .inr ⟨⟨hA, hv⟩, hAm⟩),
      fun h => h.elim (fun ⟨⟨hA, _⟩, hAm⟩ => ⟨hA, hAm⟩) (fun ⟨⟨hA, _⟩, hAm⟩ => ⟨hA, hAm⟩)⟩
  rw [heq]; exact isCore_union (h1 m) (h2 m)

private lemma isPurelyCore_iff_isCore_of_subset_class {m : (ZMod 2)[X]}
    {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))} (hS : S ⊆ minpolyClass (ZMod 2) m) :
    IsPurelyCore S ↔ IsCore S := by
  refine ⟨isCore_of_isPurelyCore, fun hcore => (isPurelyCore_def S).mpr fun m' => ?_⟩
  by_cases hm : m' = m
  · subst hm; rwa [Set.inter_eq_left.mpr hS]
  · have hem : S ∩ minpolyClass (ZMod 2) m' = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp
        ((disjoint_minpolyClass_of_ne (Ne.symm hm)).mono_left hS)
    rw [hem]; exact isCore_empty

private lemma m2_2_isClassUnion_parts :
    IsClassUnion m2_2_zeroPart ∧ IsClassUnion m2_2_onePart ∧ IsClassUnion m2_2_nonSQDClass := by
  have hz : IsClassUnion m2_2_zeroPart :=
    (isClassUnion_minpolyClass X).union (isClassUnion_minpolyClass (X ^ 2))
  have ho : IsClassUnion m2_2_onePart :=
    (isClassUnion_minpolyClass (X + 1)).union (isClassUnion_minpolyClass ((X + 1) ^ 2))
  refine ⟨hz, ho, m2_2_nonSQDClass_eq_parts ▸
    ((hz.union ho).union (isClassUnion_minpolyClass (X ^ 2 + X + 1)))⟩

private lemma m2_2_nonSQDClass_isCore_iff_isPurelyCore
    {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))} (hS : S ⊆ m2_2_nonSQDClass) :
    IsCore S ↔ IsPurelyCore S := by
  have hiu : S ⊆ ⋃ m ∈ ({X, X + 1, X ^ 2 + X + 1, X ^ 2, (X + 1) ^ 2} : Set (ZMod 2)[X]),
      minpolyClass (ZMod 2) m := by
    intro A hA
    have hm := mem_m2_2_nonSQDClass_iff.mp (hS hA)
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, mem_minpolyClass_iff]
    rcases hm with hm | hm | hm | hm | hm
    · exact ⟨X, .inl rfl, hm⟩
    · exact ⟨X + 1, .inr (.inl rfl), hm⟩
    · exact ⟨X ^ 2 + X + 1, .inr (.inr (.inl rfl)), hm⟩
    · exact ⟨X ^ 2, .inr (.inr (.inr (.inl rfl))), hm⟩
    · exact ⟨(X + 1) ^ 2, .inr (.inr (.inr (.inr rfl))), hm⟩
  refine isCore_iff_isPurelyCore_of_subset_iUnion_nonSQD ?_ hiu
  intro m hm
  have hnodup := m2_2_minpolys_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rw [m2_2_isSQD_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hnodup with ⟨⟨_, _, _, _, h1⟩, ⟨_, _, _, h2⟩, ⟨_, _, h3⟩, ⟨_, h4⟩, ⟨h5, _⟩⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption

private noncomputable def subsetUnionPropEquiv {α : Type*} {U V : Set α} (hUV : Disjoint U V)
    {P PU PV : Set α → Prop}
    (hiff : ∀ {S}, S ⊆ U ∪ V → (P S ↔ PU (S ∩ U) ∧ PV (S ∩ V))) :
    { S : Set α // S ⊆ U ∪ V ∧ P S } ≃
      { A : Set α // A ⊆ U ∧ PU A } × { B : Set α // B ⊆ V ∧ PV B } where
  toFun S :=
    ⟨⟨S.1 ∩ U, Set.inter_subset_right, ((hiff S.2.1).mp S.2.2).1⟩,
     ⟨S.1 ∩ V, Set.inter_subset_right, ((hiff S.2.1).mp S.2.2).2⟩⟩
  invFun p :=
    let S := p.1.1 ∪ p.2.1
    have hS : S ⊆ U ∪ V :=
      Set.union_subset (p.1.2.1.trans Set.subset_union_left)
        (p.2.2.1.trans Set.subset_union_right)
    have hSU : S ∩ U = p.1.1 := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr p.1.2.1,
        Set.disjoint_iff_inter_eq_empty.mp (hUV.symm.mono_left p.2.2.1), Set.union_empty]
    have hSV : S ∩ V = p.2.1 := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr p.2.2.1,
        Set.disjoint_iff_inter_eq_empty.mp (hUV.mono_left p.1.2.1), Set.empty_union]
    ⟨S, hS, (hiff hS).mpr ⟨hSU ▸ p.1.2.2, hSV ▸ p.2.2.2⟩⟩
  left_inv S := Subtype.ext (by
    change (S.1 ∩ U) ∪ (S.1 ∩ V) = S.1
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr S.2.1])
  right_inv p := Prod.ext
    (Subtype.ext (by
      change (p.1.1 ∪ p.2.1) ∩ U = p.1.1
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr p.1.2.1,
        Set.disjoint_iff_inter_eq_empty.mp (hUV.symm.mono_left p.2.2.1), Set.union_empty]))
    (Subtype.ext (by
      change (p.1.1 ∪ p.2.1) ∩ V = p.2.1
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr p.2.2.1,
        Set.disjoint_iff_inter_eq_empty.mp (hUV.mono_left p.1.2.1), Set.empty_union]))

private lemma natCard_core_two_classes {m₁ m₂ : (ZMod 2)[X]}
    (hdisj : Disjoint (minpolyClass (ZMod 2) m₁) (minpolyClass (ZMod 2) m₂))
    (hsub : minpolyClass (ZMod 2) m₁ ∪ minpolyClass (ZMod 2) m₂ ⊆ m2_2_nonSQDClass) :
    Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      A ⊆ minpolyClass (ZMod 2) m₁ ∪ minpolyClass (ZMod 2) m₂ ∧ IsCore A } =
      Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        A ⊆ minpolyClass (ZMod 2) m₁ ∧ IsCore A } *
      Nat.card { B : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        B ⊆ minpolyClass (ZMod 2) m₂ ∧ IsCore B } := by
  have hiff : ∀ {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      S ⊆ minpolyClass (ZMod 2) m₁ ∪ minpolyClass (ZMod 2) m₂ →
      (IsCore S ↔ IsCore (S ∩ minpolyClass (ZMod 2) m₁) ∧
        IsCore (S ∩ minpolyClass (ZMod 2) m₂)) := fun {S} hS => by
    rw [m2_2_nonSQDClass_isCore_iff_isPurelyCore (hS.trans hsub),
      isPurelyCore_iff_on_classUnion (isClassUnion_minpolyClass m₁)
        (isClassUnion_minpolyClass m₂) hS,
      isPurelyCore_iff_isCore_of_subset_class Set.inter_subset_right,
      isPurelyCore_iff_isCore_of_subset_class Set.inter_subset_right]
  rw [Nat.card_congr (subsetUnionPropEquiv hdisj hiff), Nat.card_prod]

private lemma natCard_core_zeroPart :
    Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      A ⊆ m2_2_zeroPart ∧ IsCore A } = 10 := by
  have hsub : m2_2_zeroPart ⊆ m2_2_nonSQDClass := by
    rw [m2_2_nonSQDClass_eq_parts]
    exact Set.Subset.trans Set.subset_union_left Set.subset_union_left
  change Nat.card { A // A ⊆ minpolyClass (ZMod 2) X ∪ minpolyClass (ZMod 2) (X ^ 2) ∧
    IsCore A } = 10
  rw [natCard_core_two_classes m2_2_parts_disjoint.2.2.1 hsub,
    table_M2_2.1.2.1, table_M2_2.2.2.2.1.2.1]

private lemma natCard_core_onePart :
    Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      A ⊆ m2_2_onePart ∧ IsCore A } = 10 := by
  have hsub : m2_2_onePart ⊆ m2_2_nonSQDClass := by
    rw [m2_2_nonSQDClass_eq_parts]
    exact Set.Subset.trans Set.subset_union_right Set.subset_union_left
  change Nat.card { A // A ⊆ minpolyClass (ZMod 2) (X + 1) ∪
    minpolyClass (ZMod 2) ((X + 1) ^ 2) ∧ IsCore A } = 10
  rw [natCard_core_two_classes m2_2_parts_disjoint.2.2.2 hsub,
    table_M2_2.2.1.2.1, table_M2_2.2.2.2.2.1.2.1]

private lemma natCard_nonempty_core_of_part (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))
    (hcard : Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // A ⊆ U ∧ IsCore A } = 10) :
    Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      A ⊆ U ∧ IsCore A ∧ A.Nonempty } = 9 := by
  classical
  let e : { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // A ⊆ U ∧ IsCore A } ≃
      { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // A ⊆ U ∧ IsCore A ∧ A.Nonempty } ⊕ Unit :=
    { toFun := fun ⟨A, hA, hc⟩ => if hne : A.Nonempty then .inl ⟨A, hA, hc, hne⟩ else .inr ()
      invFun := Sum.elim (fun ⟨A, hA, hc, _⟩ => ⟨A, hA, hc⟩)
        (fun _ => ⟨∅, Set.empty_subset _, isCore_empty⟩)
      left_inv := fun ⟨A, _, _⟩ => by
        dsimp only; split_ifs with hne
        · rfl
        · exact Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hne).symm
      right_inv := fun
        | .inl ⟨_, _, _, hne⟩ => by simp [hne]
        | .inr () => by simp }
  have hsum := Nat.card_congr e
  rw [hcard, Nat.card_sum, Nat.card_unique (α := Unit)] at hsum
  omega

end PartitionHelpers

section PurelyCoreCountM22

/-- `M_2(ZMod 2)` contains exactly `10400` purely core subsets (`2 ^ 3 * 5 ^ 2 * 52`). -/
theorem m2_2_natCard_isPurelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsPurelyCore S } = 10400 := by
  have hz := m2_2_isClassUnion_parts.1
  have ho := m2_2_isClassUnion_parts.2.1
  have hn := m2_2_isClassUnion_parts.2.2
  have hi := isClassUnion_minpolyClass (X ^ 2 + X + 1)
  have hs := isClassUnion_minpolyClass (X * (X + 1))
  have h1 : Nat.card { A : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      A ⊆ m2_2_nonSQDClass ∧ IsCore A } = 200 := by
    let e0 : { A // A ⊆ m2_2_nonSQDClass ∧ IsCore A } ≃
        { A // A ⊆ (m2_2_zeroPart ∪ m2_2_onePart) ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧
          IsPurelyCore A } :=
      { toFun := fun ⟨A, hA, hc⟩ =>
          ⟨A, m2_2_nonSQDClass_eq_parts ▸ hA, (m2_2_nonSQDClass_isCore_iff_isPurelyCore hA).mp hc⟩
        invFun := fun ⟨A, hA, hp⟩ =>
          ⟨A, m2_2_nonSQDClass_eq_parts.symm ▸ hA, isCore_of_isPurelyCore hp⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have e1 := subsetUnionPropEquiv m2_2_parts_disjoint.2.1 (fun hS =>
      isPurelyCore_iff_on_classUnion (hz.union ho) hi hS)
    have e2 := subsetUnionPropEquiv m2_2_parts_disjoint.1 (fun hS =>
      isPurelyCore_iff_on_classUnion hz ho hS)
    have eZ : { A // A ⊆ m2_2_zeroPart ∧ IsPurelyCore A } ≃
        { A // A ⊆ m2_2_zeroPart ∧ IsCore A } :=
      Equiv.subtypeEquivRight fun _ => and_congr_right fun hA =>
        (m2_2_nonSQDClass_isCore_iff_isPurelyCore (hA.trans (by
          rw [m2_2_nonSQDClass_eq_parts]
          exact Set.Subset.trans Set.subset_union_left Set.subset_union_left))).symm
    have eO : { A // A ⊆ m2_2_onePart ∧ IsPurelyCore A } ≃
        { A // A ⊆ m2_2_onePart ∧ IsCore A } :=
      Equiv.subtypeEquivRight fun _ => and_congr_right fun hA =>
        (m2_2_nonSQDClass_isCore_iff_isPurelyCore (hA.trans (by
          rw [m2_2_nonSQDClass_eq_parts]
          exact Set.Subset.trans Set.subset_union_right Set.subset_union_left))).symm
    have eI : { A // A ⊆ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧ IsPurelyCore A } ≃
        { A // A ⊆ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧ IsCore A } :=
      Equiv.subtypeEquivRight fun _ => and_congr_right isPurelyCore_iff_isCore_of_subset_class
    rw [Nat.card_congr (e0.trans e1), Nat.card_prod, Nat.card_congr e2, Nat.card_prod,
      Nat.card_congr eZ, Nat.card_congr eO, Nat.card_congr eI,
      natCard_core_zeroPart, natCard_core_onePart, table_M2_2.2.2.1.2.1]
  let eAll : { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsPurelyCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        S ⊆ m2_2_nonSQDClass ∪ minpolyClass (ZMod 2) (X * (X + 1)) ∧ IsPurelyCore S } :=
    { toFun := fun ⟨S, hS⟩ => ⟨S, m2_2_nonSQDClass_union_sqd.symm ▸ Set.subset_univ S, hS⟩
      invFun := fun ⟨S, _, hS⟩ => ⟨S, hS⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have eSplit := subsetUnionPropEquiv disjoint_m2_2_nonSQDClass_sqd
    (fun hS => isPurelyCore_iff_on_classUnion hn hs hS)
  have eN : { A // A ⊆ m2_2_nonSQDClass ∧ IsPurelyCore A } ≃
      { A // A ⊆ m2_2_nonSQDClass ∧ IsCore A } :=
    Equiv.subtypeEquivRight fun _ => and_congr_right fun hA =>
      (m2_2_nonSQDClass_isCore_iff_isPurelyCore hA).symm
  have eS : { B // B ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ IsPurelyCore B } ≃
      { B // B ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ IsCore B } :=
    Equiv.subtypeEquivRight fun _ => and_congr_right isPurelyCore_iff_isCore_of_subset_class
  rw [Nat.card_congr (eAll.trans eSplit), Nat.card_prod, Nat.card_congr eN, Nat.card_congr eS,
    h1, table_M2_2.2.2.2.2.2.2.1]

end PurelyCoreCountM22

section NonPurelyCoreM22

private lemma dvd_X_phiPoly_iff_nonempty {S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hS₀ : S₀ ⊆ m2_2_nonSQDClass) :
    X ∣ phiPoly (ZMod 2) S₀ ↔ (S₀ ∩ m2_2_zeroPart).Nonempty := by
  refine ⟨fun hdvd => ?_, fun ⟨A, hAS, hAz⟩ => ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hd_all : phiPoly (ZMod 2) S₀ ∣ (X + 1) ^ 2 * (X ^ 2 + X + 1) := by
      rw [phiPoly_dvd_iff]
      intro A hA
      have hAnz : A ∉ m2_2_zeroPart := fun hz =>
        Set.eq_empty_iff_forall_notMem.mp hne A ⟨hA, hz⟩
      rcases mem_m2_2_nonSQDClass_iff.mp (hS₀ hA) with hm | hm | hm | hm | hm
      · exact absurd (Set.mem_union_left _ (mem_minpolyClass_iff.mpr hm)) hAnz
      · rw [hm]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _
      · rw [hm]; exact dvd_mul_left _ _
      · exact absurd (Set.mem_union_right _ (mem_minpolyClass_iff.mpr hm)) hAnz
      · rw [hm]; exact dvd_mul_right _ _
    obtain ⟨q, hq⟩ := hdvd.trans hd_all
    have hev := congrArg (fun p : (ZMod 2)[X] => p.eval 0) hq
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, zero_add, one_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one,
      zero_mul] at hev
    exact one_ne_zero hev
  · have hd : minpoly (ZMod 2) A ∣ phiPoly (ZMod 2) S₀ := minpoly_dvd_phiPoly hAS
    rcases hAz with hAX | hAX2
    · rwa [mem_minpolyClass_iff.mp hAX] at hd
    · rw [mem_minpolyClass_iff.mp hAX2] at hd; exact (dvd_pow_self _ (by norm_num)).trans hd

private lemma dvd_X_add_one_phiPoly_iff_nonempty {S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hS₀ : S₀ ⊆ m2_2_nonSQDClass) :
    X + 1 ∣ phiPoly (ZMod 2) S₀ ↔ (S₀ ∩ m2_2_onePart).Nonempty := by
  refine ⟨fun hdvd => ?_, fun ⟨A, hAS, hAo⟩ => ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hd_all : phiPoly (ZMod 2) S₀ ∣ X ^ 2 * (X ^ 2 + X + 1) := by
      rw [phiPoly_dvd_iff]
      intro A hA
      have hAno : A ∉ m2_2_onePart := fun ho =>
        Set.eq_empty_iff_forall_notMem.mp hne A ⟨hA, ho⟩
      rcases mem_m2_2_nonSQDClass_iff.mp (hS₀ hA) with hm | hm | hm | hm | hm
      · rw [hm]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _
      · exact absurd (Set.mem_union_left _ (mem_minpolyClass_iff.mpr hm)) hAno
      · rw [hm]; exact dvd_mul_left _ _
      · rw [hm]; exact dvd_mul_right _ _
      · exact absurd (Set.mem_union_right _ (mem_minpolyClass_iff.mpr hm)) hAno
    obtain ⟨q, hq⟩ := hdvd.trans hd_all
    have hev := congrArg (fun p : (ZMod 2)[X] => p.eval 1) hq
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one] at hev
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    have h3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    rw [one_pow, one_mul, h3, h1, zero_mul] at hev
    exact one_ne_zero hev
  · have hd : minpoly (ZMod 2) A ∣ phiPoly (ZMod 2) S₀ := minpoly_dvd_phiPoly hAS
    rcases hAo with hAX | hAX2
    · rwa [mem_minpolyClass_iff.mp hAX] at hd
    · rw [mem_minpolyClass_iff.mp hAX2] at hd; exact (dvd_pow_self _ (by norm_num)).trans hd

private lemma isCoprime_of_irreducible_of_not_dvd {p q : (ZMod 2)[X]}
    (hp : Irreducible p) (hnd : ¬ p ∣ q) : IsCoprime p q := by
  classical
  set g := EuclideanDomain.gcd p q
  have hgu : IsUnit g := (hp.dvd_iff.mp (EuclideanDomain.gcd_dvd_left p q)).resolve_right
    fun ha => hnd (ha.dvd.trans (EuclideanDomain.gcd_dvd_right p q))
  obtain ⟨u, hu⟩ := hgu
  refine ⟨EuclideanDomain.gcdA p q * ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]),
    EuclideanDomain.gcdB p q * ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]), ?_⟩
  have hbez := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  calc
    EuclideanDomain.gcdA p q * ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]) * p +
        EuclideanDomain.gcdB p q * ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]) * q =
        (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) *
          ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]) := by ring
    _ = g * ((u⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X]) := by rw [hbez]
    _ = 1 := by rw [← hu]; simp

private lemma natDegree_le_of_scalarPoly_dvd {p : (ZMod 2)[X]} (hp : p.Monic)
    {f : (Matrix (Fin 2) (Fin 2) (ZMod 2))[X]} (hf : f ≠ 0)
    (hdvd : scalarPoly (Fin 2) p ∣ f) : p.natDegree ≤ f.natDegree := by
  obtain ⟨g, rfl⟩ := hdvd
  have hg0 : g ≠ 0 := fun h => hf (by rw [h, mul_zero])
  rw [(scalarPoly_monic (Fin 2) hp).natDegree_mul' hg0, scalarPoly_natDegree]
  omega

private lemma dvd_scalarPoly_of_dvd {p q : (ZMod 2)[X]} (h : p ∣ q) :
    scalarPoly (Fin 2) p ∣ scalarPoly (Fin 2) q := by
  obtain ⟨r, rfl⟩ := h; exact ⟨scalarPoly (Fin 2) r, scalarPoly_mul _ _ _⟩

/-- Structural decomposition of any core, non-purely-core subset `S ⊆ M_2(ZMod 2)` as
`S = S₀ ∪ T` with `S₀ ⊆ C₀` nonempty and core, `T ⊆ C(X * (X + 1))` noncore, and
`X ∣ phiPoly (ZMod 2) S₀ ∨ X + 1 ∣ phiPoly (ZMod 2) S₀` (`Example \ref{M_2(2) example}`). -/
theorem m2_2_decomp_of_isCore_not_isPurelyCore {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hcore : IsCore S) (hnp : ¬ IsPurelyCore S) :
    let S₀ := S ∩ m2_2_nonSQDClass
    let T := S ∩ minpolyClass (ZMod 2) (X * (X + 1))
    S = S₀ ∪ T ∧ S₀.Nonempty ∧ IsCore S₀ ∧ ¬ IsCore T ∧
      (X ∣ phiPoly (ZMod 2) S₀ ∨ X + 1 ∣ phiPoly (ZMod 2) S₀) := by
  intro S₀ T
  have hS : S = S₀ ∪ T := by
    rw [← Set.inter_union_distrib_left, m2_2_nonSQDClass_union_sqd, Set.inter_univ]
  have hS₀_core : IsCore S₀ := by
    rw [m2_2_nonSQDClass_isCore_iff_isPurelyCore Set.inter_subset_right, isPurelyCore_def]
    intro m
    by_cases hm : m = X * (X + 1)
    · have hem : S₀ ∩ minpolyClass (ZMod 2) m = ∅ := by
        rw [hm]
        exact Set.disjoint_iff_inter_eq_empty.mp
          (disjoint_m2_2_nonSQDClass_sqd.mono_left Set.inter_subset_right)
      rw [hem]; exact isCore_empty
    · have heq : S₀ ∩ minpolyClass (ZMod 2) m = S ∩ minpolyClass (ZMod 2) m := by
        ext A
        simp only [S₀, Set.mem_inter_iff, mem_m2_2_nonSQDClass_iff_notMem_sqd]
        refine ⟨fun ⟨⟨hA, _⟩, hAm⟩ => ⟨hA, hAm⟩, fun ⟨hA, hAm⟩ => ⟨⟨hA, ?_⟩, hAm⟩⟩
        intro hsqd
        exact hm ((mem_minpolyClass_iff.mp hAm).symm.trans (mem_minpolyClass_iff.mp hsqd))
      rw [heq]
      exact isCore_inter_minpolyClass_of_isCore_of_not_isSQD hcore (by rwa [m2_2_isSQD_iff])
  have hT_nc : ¬ IsCore T := fun hTc => hnp ((isPurelyCore_def S).mpr fun m => by
    by_cases hm : m = X * (X + 1)
    · exact hm ▸ hTc
    · exact isCore_inter_minpolyClass_of_isCore_of_not_isSQD hcore (by rwa [m2_2_isSQD_iff]))
  have hS₀_ne : S₀.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.empty_union] at hS
    exact hT_nc (hS ▸ hcore)
  have hdvd_or : X ∣ phiPoly (ZMod 2) S₀ ∨ X + 1 ∣ phiPoly (ZMod 2) S₀ := by
    by_contra! hnot
    have hz0 : S₀ ∩ m2_2_zeroPart = ∅ := Set.not_nonempty_iff_eq_empty.mp
      ((dvd_X_phiPoly_iff_nonempty Set.inter_subset_right).not.mp hnot.1)
    have ho0 : S₀ ∩ m2_2_onePart = ∅ := Set.not_nonempty_iff_eq_empty.mp
      ((dvd_X_add_one_phiPoly_iff_nonempty Set.inter_subset_right).not.mp hnot.2)
    have hS₀_irr : S₀ ⊆ minpolyClass (ZMod 2) (X ^ 2 + X + 1) := fun A hA => by
      have hm := Set.inter_subset_right hA
      rw [m2_2_nonSQDClass_eq_parts] at hm
      rcases hm with (hz | ho) | hirr
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hz0 A ⟨hA, hz⟩)
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp ho0 A ⟨hA, ho⟩)
      · exact hirr
    have hphi0 : phiPoly (ZMod 2) S₀ = X ^ 2 + X + 1 :=
      phiPoly_eq_of_subset_minpolyClass m2_2_isIRR.monic hS₀_irr hS₀_ne
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Set.not_nonempty_iff_eq_empty.mp hTe] at hT_nc
      exact hT_nc isCore_empty
    have hphiS : phiPoly (ZMod 2) S = X * (X + 1) * (X ^ 2 + X + 1) := by
      apply Polynomial.eq_of_monic_of_associated (phiPoly_monic S)
        (m2_2_isSQD.monic.mul m2_2_isIRR.monic)
      rw [← dvd_dvd_iff_associated]
      refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
      · rcases (hS ▸ hA) with hA0 | hAT
        · rw [mem_minpolyClass_iff.mp (hS₀_irr hA0)]; exact dvd_mul_left _ _
        · rw [mem_minpolyClass_iff.mp (Set.inter_subset_right hAT)]; exact dvd_mul_right _ _
      · obtain ⟨A₀, hA₀⟩ := hS₀_ne
        obtain ⟨B₀, hB₀⟩ := hT_ne
        have hd1 : X ^ 2 + X + 1 ∣ phiPoly (ZMod 2) S := by
          have hm := minpoly_dvd_phiPoly (S := S) (Set.inter_subset_left hA₀)
          rwa [mem_minpolyClass_iff.mp (hS₀_irr hA₀)] at hm
        have hd2 : X * (X + 1) ∣ phiPoly (ZMod 2) S := by
          have hm := minpoly_dvd_phiPoly (S := S) (Set.inter_subset_left hB₀)
          rwa [mem_minpolyClass_iff.mp (Set.inter_subset_right hB₀)] at hm
        have hnd : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X * (X + 1) := fun h => by
          have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le m2_2_isIRR.monic
            m2_2_isSQD.monic h (by rw [m2_2_isSQD.natDegree_eq, m2_2_isIRR.natDegree_eq])
          have hev := congrArg (fun p : (ZMod 2)[X] => p.eval 0) heq
          simp only [eval_add, eval_pow, eval_X, eval_one, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, zero_add, eval_mul, zero_mul] at hev
          exact one_ne_zero hev.symm
        exact (isCoprime_of_irreducible_of_not_dvd m2_2_isIRR.irreducible hnd).symm.mul_dvd
          hd2 hd1
    obtain ⟨f, hfT, hf1⟩ := (not_isCore_iff_exists_natDegree_eq_one m2_2_isSQD.monic
      m2_2_isSQD.natDegree_eq Set.inter_subset_right hT_ne).mp hT_nc
    let g := f * scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀)
    have hgS : g ∈ nullIdeal S := by
      rw [hS, nullIdeal_union, Ideal.mem_inf]
      refine ⟨Ideal.mul_mem_left (nullIdeal S₀) f (scalarPoly_phiPoly_mem_nullIdeal S₀), ?_⟩
      dsimp only [g]
      rw [(commute_scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀) f).eq.symm]
      exact Ideal.mul_mem_left (nullIdeal T) _ hfT
    have hf0 : f ≠ 0 := fun h => by simp [h] at hf1
    have hcomm : g = scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀) * f :=
      (commute_scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀) f).eq.symm
    have hg0 : g ≠ 0 := fun h0 => by
      have h0' : scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀) * f =
          scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀) * 0 := by rw [← hcomm, h0, mul_zero]
      exact hf0 ((scalarPoly_monic (Fin 2) (phiPoly_monic S₀)).isRegular.left h0')
    have hgdeg : g.natDegree = 3 := by
      rw [hcomm, (scalarPoly_monic (Fin 2) (phiPoly_monic S₀)).natDegree_mul' hf0,
        scalarPoly_natDegree, hphi0, m2_2_isIRR.natDegree_eq, hf1]
    have hphi_deg : (phiPoly (ZMod 2) S).natDegree = 4 := by
      rw [hphiS, natDegree_mul m2_2_isSQD.monic.ne_zero m2_2_isIRR.monic.ne_zero,
        m2_2_isSQD.natDegree_eq, m2_2_isIRR.natDegree_eq]
    have hge := (isCore_iff_forall_natDegree_ge S).mp hcore g hgS hg0
    omega
  exact ⟨hS, hS₀_ne, hS₀_core, hT_nc, hdvd_or⟩

private lemma natCard_nonSQD_single_part
    {U V : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hUV : Disjoint U V) (hUI : Disjoint U (minpolyClass (ZMod 2) (X ^ 2 + X + 1)))
    (hVI : Disjoint V (minpolyClass (ZMod 2) (X ^ 2 + X + 1)))
    (hUcu : IsClassUnion U) (hEq : (U ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1)) ∪ V =
      m2_2_nonSQDClass)
    (hcard : Nat.card { A // A ⊆ U ∧ IsCore A ∧ A.Nonempty } = 9) :
    Nat.card { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        (S₀ ∩ U).Nonempty ∧ ¬ (S₀ ∩ V).Nonempty } = 18 := by
  let e0 : { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
      (S₀ ∩ U).Nonempty ∧ ¬ (S₀ ∩ V).Nonempty } ≃
      { S₀ // S₀ ⊆ U ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧
        IsCore S₀ ∧ S₀.Nonempty ∧ (S₀ ∩ U).Nonempty } :=
    { toFun := fun ⟨S₀, hS₀, hcore, hneU, hneV⟩ =>
        have hV0 : S₀ ∩ V = ∅ := Set.not_nonempty_iff_eq_empty.mp hneV
        have hsub : S₀ ⊆ U ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) := fun A hA => by
          have hm := hEq ▸ hS₀ hA
          rcases hm with (hu | hi) | hv
          · exact .inl hu
          · exact .inr hi
          · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hV0 A ⟨hA, hv⟩)
        ⟨S₀, hsub, hcore, hneU.mono Set.inter_subset_left, hneU⟩
      invFun := fun ⟨S₀, hsub, hcore, _, hneU⟩ =>
        have hS₀ : S₀ ⊆ m2_2_nonSQDClass := hsub.trans (hEq ▸ Set.subset_union_left)
        have hneV : ¬ (S₀ ∩ V).Nonempty := by
          rintro ⟨A, hAS, hAV⟩
          rcases hsub hAS with hAU | hAI
          · exact Set.disjoint_left.mp hUV hAU hAV
          · exact Set.disjoint_left.mp hVI hAV hAI
        ⟨S₀, hS₀, hcore, hneU, hneV⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  have hiff : ∀ {S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      S₀ ⊆ U ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) →
      (IsCore S₀ ∧ S₀.Nonempty ∧ (S₀ ∩ U).Nonempty ↔
        (IsCore (S₀ ∩ U) ∧ (S₀ ∩ U).Nonempty) ∧
        IsCore (S₀ ∩ minpolyClass (ZMod 2) (X ^ 2 + X + 1))) := fun {S₀} hS₀ => by
    have hS₀' : S₀ ⊆ m2_2_nonSQDClass := hS₀.trans (hEq ▸ Set.subset_union_left)
    have hU' : U ⊆ m2_2_nonSQDClass :=
      Set.subset_union_left.trans (hEq ▸ Set.subset_union_left)
    have hc : IsCore S₀ ↔ IsCore (S₀ ∩ U) ∧
        IsCore (S₀ ∩ minpolyClass (ZMod 2) (X ^ 2 + X + 1)) := by
      rw [m2_2_nonSQDClass_isCore_iff_isPurelyCore hS₀',
        isPurelyCore_iff_on_classUnion hUcu (isClassUnion_minpolyClass (X ^ 2 + X + 1)) hS₀,
        m2_2_nonSQDClass_isCore_iff_isPurelyCore (Set.inter_subset_right.trans hU'),
        isPurelyCore_iff_isCore_of_subset_class Set.inter_subset_right]
    rw [hc]
    exact ⟨fun ⟨⟨c1, c2⟩, _, hne⟩ => ⟨⟨c1, hne⟩, c2⟩,
      fun ⟨⟨c1, hne⟩, c2⟩ => ⟨⟨c1, c2⟩, hne.mono Set.inter_subset_left, hne⟩⟩
  rw [Nat.card_congr (e0.trans (subsetUnionPropEquiv hUI
      (PU := fun A => IsCore A ∧ A.Nonempty) (PV := IsCore) hiff)),
    Nat.card_prod, hcard, table_M2_2.2.2.1.2.1]

/-- In Case 1 (`X ∣ φ₀` and `¬ (X + 1 ∣ φ₀)`), there are `18` choices for
`S₀ ⊆ m2_2_nonSQDClass`. -/
theorem m2_2_natCard_nonSQD_case1 :
    Nat.card { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        X ∣ phiPoly (ZMod 2) S₀ ∧ ¬ (X + 1 ∣ phiPoly (ZMod 2) S₀) } = 18 := by
  have e : { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
      X ∣ phiPoly (ZMod 2) S₀ ∧ ¬ (X + 1 ∣ phiPoly (ZMod 2) S₀) } ≃
      { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        (S₀ ∩ m2_2_zeroPart).Nonempty ∧ ¬ (S₀ ∩ m2_2_onePart).Nonempty } :=
    Equiv.subtypeEquivRight fun S₀ => and_congr_right fun hS₀ => and_congr_right fun _ =>
      and_congr (dvd_X_phiPoly_iff_nonempty hS₀)
        (not_congr (dvd_X_add_one_phiPoly_iff_nonempty hS₀))
  have hEq : (m2_2_zeroPart ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1)) ∪ m2_2_onePart =
      m2_2_nonSQDClass := by
    rw [m2_2_nonSQDClass_eq_parts]; ext A; simp only [Set.mem_union]; tauto
  rw [Nat.card_congr e]
  exact natCard_nonSQD_single_part m2_2_parts_disjoint.1
    (m2_2_parts_disjoint.2.1.mono_left Set.subset_union_left)
    (m2_2_parts_disjoint.2.1.mono_left Set.subset_union_right)
    m2_2_isClassUnion_parts.1 hEq
    (natCard_nonempty_core_of_part m2_2_zeroPart natCard_core_zeroPart)

/-- In Case 2 (`¬ (X ∣ φ₀)` and `X + 1 ∣ φ₀`), there are `18` choices for
`S₀ ⊆ m2_2_nonSQDClass`. -/
theorem m2_2_natCard_nonSQD_case2 :
    Nat.card { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        ¬ (X ∣ phiPoly (ZMod 2) S₀) ∧ X + 1 ∣ phiPoly (ZMod 2) S₀ } = 18 := by
  have e : { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
      ¬ (X ∣ phiPoly (ZMod 2) S₀) ∧ X + 1 ∣ phiPoly (ZMod 2) S₀ } ≃
      { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        (S₀ ∩ m2_2_onePart).Nonempty ∧ ¬ (S₀ ∩ m2_2_zeroPart).Nonempty } :=
    Equiv.subtypeEquivRight fun S₀ => and_congr_right fun hS₀ => and_congr_right fun _ =>
      (and_comm).trans (and_congr (dvd_X_add_one_phiPoly_iff_nonempty hS₀)
        (not_congr (dvd_X_phiPoly_iff_nonempty hS₀)))
  have hEq : (m2_2_onePart ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1)) ∪ m2_2_zeroPart =
      m2_2_nonSQDClass := by
    rw [m2_2_nonSQDClass_eq_parts]; ext A; simp only [Set.mem_union]; tauto
  rw [Nat.card_congr e]
  exact natCard_nonSQD_single_part m2_2_parts_disjoint.1.symm
    (m2_2_parts_disjoint.2.1.mono_left Set.subset_union_right)
    (m2_2_parts_disjoint.2.1.mono_left Set.subset_union_left)
    m2_2_isClassUnion_parts.2.1 hEq
    (natCard_nonempty_core_of_part m2_2_onePart natCard_core_onePart)

/-- In Case 3 (`X ∣ φ₀` and `X + 1 ∣ φ₀`), there are `162` choices for
`S₀ ⊆ m2_2_nonSQDClass`. -/
theorem m2_2_natCard_nonSQD_case3 :
    Nat.card { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
        X ∣ phiPoly (ZMod 2) S₀ ∧ X + 1 ∣ phiPoly (ZMod 2) S₀ } = 162 := by
  let e0 : { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ IsCore S₀ ∧
      X ∣ phiPoly (ZMod 2) S₀ ∧ X + 1 ∣ phiPoly (ZMod 2) S₀ } ≃
      { S₀ // S₀ ⊆ (m2_2_zeroPart ∪ m2_2_onePart) ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) ∧
        IsCore S₀ ∧ (S₀ ∩ m2_2_zeroPart).Nonempty ∧ (S₀ ∩ m2_2_onePart).Nonempty } :=
    { toFun := fun ⟨S₀, hS₀, hc, hd0, hd1⟩ =>
        ⟨S₀, m2_2_nonSQDClass_eq_parts ▸ hS₀, hc,
          (dvd_X_phiPoly_iff_nonempty hS₀).mp hd0,
          (dvd_X_add_one_phiPoly_iff_nonempty hS₀).mp hd1⟩
      invFun := fun ⟨S₀, hsub, hc, h0, h1⟩ =>
        have hS₀ : S₀ ⊆ m2_2_nonSQDClass := m2_2_nonSQDClass_eq_parts.symm ▸ hsub
        ⟨S₀, hS₀, hc, (dvd_X_phiPoly_iff_nonempty hS₀).mpr h0,
          (dvd_X_add_one_phiPoly_iff_nonempty hS₀).mpr h1⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  have hz := m2_2_isClassUnion_parts.1
  have ho := m2_2_isClassUnion_parts.2.1
  have hi := isClassUnion_minpolyClass (X ^ 2 + X + 1)
  have hiff1 : ∀ {S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      S₀ ⊆ (m2_2_zeroPart ∪ m2_2_onePart) ∪ minpolyClass (ZMod 2) (X ^ 2 + X + 1) →
      (IsCore S₀ ∧ (S₀ ∩ m2_2_zeroPart).Nonempty ∧ (S₀ ∩ m2_2_onePart).Nonempty ↔
        (IsCore (S₀ ∩ (m2_2_zeroPart ∪ m2_2_onePart)) ∧
          ((S₀ ∩ (m2_2_zeroPart ∪ m2_2_onePart)) ∩ m2_2_zeroPart).Nonempty ∧
          ((S₀ ∩ (m2_2_zeroPart ∪ m2_2_onePart)) ∩ m2_2_onePart).Nonempty) ∧
        IsCore (S₀ ∩ minpolyClass (ZMod 2) (X ^ 2 + X + 1))) := fun {S₀} hS₀ => by
    have hc : IsCore S₀ ↔ IsCore (S₀ ∩ (m2_2_zeroPart ∪ m2_2_onePart)) ∧
        IsCore (S₀ ∩ minpolyClass (ZMod 2) (X ^ 2 + X + 1)) := by
      rw [m2_2_nonSQDClass_isCore_iff_isPurelyCore (m2_2_nonSQDClass_eq_parts.symm ▸ hS₀),
        isPurelyCore_iff_on_classUnion (hz.union ho) hi hS₀,
        m2_2_nonSQDClass_isCore_iff_isPurelyCore (Set.inter_subset_right.trans (by
          rw [m2_2_nonSQDClass_eq_parts]; exact Set.subset_union_left)),
        isPurelyCore_iff_isCore_of_subset_class Set.inter_subset_right]
    rw [hc, Set.inter_assoc, Set.inter_eq_right.mpr Set.subset_union_left,
      Set.inter_assoc, Set.inter_eq_right.mpr Set.subset_union_right]
    tauto
  have hiff2 : ∀ {S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      S₀ ⊆ m2_2_zeroPart ∪ m2_2_onePart →
      (IsCore S₀ ∧ (S₀ ∩ m2_2_zeroPart).Nonempty ∧ (S₀ ∩ m2_2_onePart).Nonempty ↔
        (IsCore (S₀ ∩ m2_2_zeroPart) ∧ (S₀ ∩ m2_2_zeroPart).Nonempty) ∧
        (IsCore (S₀ ∩ m2_2_onePart) ∧ (S₀ ∩ m2_2_onePart).Nonempty)) := fun {S₀} hS₀ => by
    have hc : IsCore S₀ ↔ IsCore (S₀ ∩ m2_2_zeroPart) ∧ IsCore (S₀ ∩ m2_2_onePart) := by
      rw [m2_2_nonSQDClass_isCore_iff_isPurelyCore (hS₀.trans (by
          rw [m2_2_nonSQDClass_eq_parts]; exact Set.subset_union_left)),
        isPurelyCore_iff_on_classUnion hz ho hS₀,
        m2_2_nonSQDClass_isCore_iff_isPurelyCore (Set.inter_subset_right.trans (by
          rw [m2_2_nonSQDClass_eq_parts]
          exact Set.Subset.trans Set.subset_union_left Set.subset_union_left)),
        m2_2_nonSQDClass_isCore_iff_isPurelyCore (Set.inter_subset_right.trans (by
          rw [m2_2_nonSQDClass_eq_parts]
          exact Set.Subset.trans Set.subset_union_right Set.subset_union_left))]
    rw [hc]; tauto
  rw [Nat.card_congr (e0.trans (subsetUnionPropEquiv m2_2_parts_disjoint.2.1
      (PU := fun A => IsCore A ∧ (A ∩ m2_2_zeroPart).Nonempty ∧ (A ∩ m2_2_onePart).Nonempty)
      (PV := IsCore) hiff1)),
    Nat.card_prod, Nat.card_congr (subsetUnionPropEquiv m2_2_parts_disjoint.1
      (PU := fun A => IsCore A ∧ A.Nonempty)
      (PV := fun B => IsCore B ∧ B.Nonempty) hiff2),
    Nat.card_prod, natCard_nonempty_core_of_part m2_2_zeroPart natCard_core_zeroPart,
    natCard_nonempty_core_of_part m2_2_onePart natCard_core_onePart, table_M2_2.2.2.1.2.1]

private lemma case_single_root_iff {a b : ZMod 2} (hab : a ≠ b)
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    (IsCore S ∧ ¬ IsPurelyCore S ∧
      X - C a ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
      ¬ (X - C b ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass))) ↔
    (IsCore (S ∩ m2_2_nonSQDClass) ∧
      X - C a ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
      ¬ (X - C b ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass))) ∧
    (lModule (S ∩ minpolyClass (ZMod 2) (X * (X + 1))) a = ⊥ ∧
      lModule (S ∩ minpolyClass (ZMod 2) (X * (X + 1))) b ≠ ⊥) := by
  let S₀ := S ∩ m2_2_nonSQDClass
  let T := S ∩ minpolyClass (ZMod 2) (X * (X + 1))
  have hS : S = S₀ ∪ T := by
    rw [← Set.inter_union_distrib_left, m2_2_nonSQDClass_union_sqd, Set.inter_univ]
  have hsqd_eq : (X : (ZMod 2)[X]) * (X + 1) = (X - C a) * (X - C b) :=
    (zmod_two_sqd_poly_eq_of_ne hab).symm
  have hT_sqd : T ⊆ minpolyClass (ZMod 2) ((X - C a) * (X - C b)) := by
    rw [← hsqd_eq]; exact Set.inter_subset_right
  refine ⟨fun ⟨hcore, hnp, hda, hndb⟩ => ?_, fun ⟨⟨hS₀_core, hda, hndb⟩, hLa, hLb⟩ => ?_⟩
  · obtain ⟨_, _, hS₀_core, hT_nc, _⟩ := m2_2_decomp_of_isCore_not_isPurelyCore hcore hnp
    refine ⟨⟨hS₀_core, hda, hndb⟩, ?_⟩
    have hT_ne : T.Nonempty := by
      by_contra hTe
      change ¬ IsCore T at hT_nc
      rw [Set.not_nonempty_iff_eq_empty.mp hTe] at hT_nc
      exact hT_nc isCore_empty
    have hnot : ¬ (lModule T a = ⊥ ∧ lModule T b = ⊥) :=
      (isCore_iff_lModule_eq_bot_of_isSQD hab hT_sqd hT_ne).not.mp hT_nc
    have hLa : lModule T a = ⊥ := by
      by_contra hLane
      obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hLane
      let f := C α * scalarPoly (Fin 2) (phiPoly (ZMod 2) S₀)
      have hfS : f ∈ nullIdeal S := by
        rw [hS, nullIdeal_union, Ideal.mem_inf]
        exact ⟨Ideal.mul_mem_left (nullIdeal S₀) _ (scalarPoly_phiPoly_mem_nullIdeal S₀),
          C_mul_scalarPoly_mem_nullIdeal_of_lModule hα hda⟩
      obtain ⟨hf0, hfdeg⟩ := natDegree_C_mul_scalarPoly (n := Fin 2) hα0 (phiPoly_monic S₀)
      have hd_phi0 : phiPoly (ZMod 2) S₀ ∣ phiPoly (ZMod 2) S :=
        phiPoly_dvd_iff.mpr fun A hA => minpoly_dvd_phiPoly (Set.inter_subset_left hA)
      have hd_Xb : X - C b ∣ phiPoly (ZMod 2) S := by
        obtain ⟨B, hB⟩ := hT_ne
        have hm := minpoly_dvd_phiPoly (S := S) (Set.inter_subset_left hB)
        rw [mem_minpolyClass_iff.mp (Set.inter_subset_right hB), hsqd_eq] at hm
        exact (dvd_mul_left _ _).trans hm
      have hcop : IsCoprime (phiPoly (ZMod 2) S₀) (X - C b) :=
        (isCoprime_of_irreducible_of_not_dvd (Polynomial.irreducible_X_sub_C b) hndb).symm
      have hdeg_le : (phiPoly (ZMod 2) S₀ * (X - C b)).natDegree ≤
          (phiPoly (ZMod 2) S).natDegree :=
        Polynomial.natDegree_le_of_dvd (hcop.mul_dvd hd_phi0 hd_Xb) (phiPoly_ne_zero S)
      rw [natDegree_mul (phiPoly_ne_zero S₀) (monic_X_sub_C b).ne_zero, natDegree_X_sub_C]
        at hdeg_le
      have hge := (isCore_iff_forall_natDegree_ge S).mp hcore f hfS hf0
      rw [hfdeg] at hge; omega
    exact ⟨hLa, fun hLb => hnot ⟨hLa, hLb⟩⟩
  · have hT_ne : T.Nonempty := lModule_eq_bot_nonempty hLa
    have hT_nc : ¬ IsCore T := fun hTc =>
      hLb ((isCore_iff_lModule_eq_bot_of_isSQD hab hT_sqd hT_ne).mp hTc).2
    have hnp : ¬ IsPurelyCore S := fun hp => hT_nc (((isPurelyCore_def S).mp hp) (X * (X + 1)))
    have hcore : IsCore S := by
      rw [isCore_iff_forall_natDegree_ge]
      intro f hf hf0
      have hd1 := scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.inter_subset_left hS₀_core hf
      have hd2 := scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot hab hT_sqd hLa
        (nullIdeal_antitone Set.inter_subset_left hf)
      have hcop : IsCoprime (phiPoly (ZMod 2) S₀) (X - C b) :=
        (isCoprime_of_irreducible_of_not_dvd (Polynomial.irreducible_X_sub_C b) hndb).symm
      have hd_mul := scalarPoly_mul_dvd_of_isCoprime hcop hd1 hd2
      have hd_phiS : phiPoly (ZMod 2) S ∣ phiPoly (ZMod 2) S₀ * (X - C b) := by
        rw [phiPoly_dvd_iff]
        intro A hA
        rcases (hS ▸ hA) with hA0 | hAT
        · exact (minpoly_dvd_phiPoly hA0).trans (dvd_mul_right _ _)
        · rw [mem_minpolyClass_iff.mp (Set.inter_subset_right hAT), hsqd_eq]
          exact mul_dvd_mul hda dvd_rfl
      exact natDegree_le_of_scalarPoly_dvd (phiPoly_monic S) hf0
        ((dvd_scalarPoly_of_dvd hd_phiS).trans hd_mul)
    exact ⟨hcore, hnp, hda, hndb⟩

private lemma case3_iff_parts (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    (IsCore S ∧ ¬ IsPurelyCore S ∧
      X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
      X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ↔
    (IsCore (S ∩ m2_2_nonSQDClass) ∧
      X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
      X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ∧
    ¬ IsCore (S ∩ minpolyClass (ZMod 2) (X * (X + 1))) := by
  let S₀ := S ∩ m2_2_nonSQDClass
  let T := S ∩ minpolyClass (ZMod 2) (X * (X + 1))
  have hS : S = S₀ ∪ T := by
    rw [← Set.inter_union_distrib_left, m2_2_nonSQDClass_union_sqd, Set.inter_univ]
  refine ⟨fun ⟨hcore, hnp, hd0, hd1⟩ => ?_, fun ⟨⟨hS₀_core, hd0, hd1⟩, hT_nc⟩ => ?_⟩
  · obtain ⟨_, _, hS₀_core, hT_nc, _⟩ := m2_2_decomp_of_isCore_not_isPurelyCore hcore hnp
    exact ⟨⟨hS₀_core, hd0, hd1⟩, hT_nc⟩
  · have hnp : ¬ IsPurelyCore S := fun hp => hT_nc (((isPurelyCore_def S).mp hp) (X * (X + 1)))
    have hcore : IsCore S := by
      rw [isCore_iff_forall_natDegree_ge]
      intro f hf hf0
      have hcop : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩
      have hd_sqd : X * (X + 1) ∣ phiPoly (ZMod 2) S₀ := hcop.mul_dvd hd0 hd1
      have hd_phiS : phiPoly (ZMod 2) S ∣ phiPoly (ZMod 2) S₀ := by
        rw [phiPoly_dvd_iff]
        intro A hA
        rcases (hS ▸ hA) with hA0 | hAT
        · exact minpoly_dvd_phiPoly hA0
        · rw [mem_minpolyClass_iff.mp (Set.inter_subset_right hAT)]; exact hd_sqd
      have hdeg_le := Polynomial.natDegree_le_of_dvd hd_phiS (phiPoly_ne_zero S₀)
      have hge := (isCore_iff_forall_natDegree_ge S₀).mp hS₀_core f
        (nullIdeal_antitone Set.inter_subset_left hf) hf0
      omega
    exact ⟨hcore, hnp, hd0, hd1⟩

private noncomputable def univSplitEquiv
    {P : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop}
    (P₀ PT : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop)
    (hiff : ∀ S, P S ↔
      P₀ (S ∩ m2_2_nonSQDClass) ∧ PT (S ∩ minpolyClass (ZMod 2) (X * (X + 1)))) :
    { S // P S } ≃
      { S₀ // S₀ ⊆ m2_2_nonSQDClass ∧ P₀ S₀ } ×
      { T // T ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ PT T } :=
  let eAll : { S // P S } ≃
      { S // S ⊆ m2_2_nonSQDClass ∪ minpolyClass (ZMod 2) (X * (X + 1)) ∧ P S } :=
    { toFun := fun ⟨S, h⟩ => ⟨S, m2_2_nonSQDClass_union_sqd.symm ▸ Set.subset_univ S, h⟩
      invFun := fun ⟨S, _, h⟩ => ⟨S, h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  eAll.trans (subsetUnionPropEquiv disjoint_m2_2_nonSQDClass_sqd
    (PU := P₀) (PV := PT) fun {S} _ => hiff S)

/-- Case 1 of `Example \ref{M_2(2) example}`: there are `18 * 3 = 54` core, non-purely-core
subsets `S` with `X ∣ φ₀` and `¬ (X + 1 ∣ φ₀)`. -/
theorem m2_2_natCard_case1 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      IsCore S ∧ ¬ IsPurelyCore S ∧
        X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
        ¬ (X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) } = 54 := by
  let P₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop :=
    fun S₀ => IsCore S₀ ∧ X ∣ phiPoly (ZMod 2) S₀ ∧ ¬ (X + 1 ∣ phiPoly (ZMod 2) S₀)
  let PT : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop :=
    fun T => lModule T 0 = ⊥ ∧ lModule T 1 ≠ ⊥
  have hiff : ∀ S, (IsCore S ∧ ¬ IsPurelyCore S ∧
        X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
        ¬ (X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass))) ↔
      P₀ (S ∩ m2_2_nonSQDClass) ∧ PT (S ∩ minpolyClass (ZMod 2) (X * (X + 1))) := fun S => by
    have h := case_single_root_iff zero_ne_one S
    rwa [C_0, sub_zero, zmod_two_X_sub_C_one] at h
  have eT : { T // T ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ PT T } ≃
      { T // T ⊆ minpolyClass (ZMod 2) ((X - C 0) * (X - C 1)) ∧
        lModule T 0 = ⊥ ∧ lModule T 1 ≠ ⊥ } :=
    Equiv.subtypeEquivRight fun T => by rw [zmod_two_sqd_poly_eq]
  rw [Nat.card_congr (univSplitEquiv P₀ PT hiff), Nat.card_prod, m2_2_natCard_nonSQD_case1,
    Nat.card_congr eT, natCard_subsets_lModule_fst_eq_bot_snd_ne_bot zero_ne_one, ZMod.card 2]
  norm_num

/-- Case 2 of `Example \ref{M_2(2) example}`: there are `18 * 3 = 54` core, non-purely-core
subsets `S` with `¬ (X ∣ φ₀)` and `X + 1 ∣ φ₀`. -/
theorem m2_2_natCard_case2 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      IsCore S ∧ ¬ IsPurelyCore S ∧
        ¬ (X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ∧
        X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) } = 54 := by
  let P₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop :=
    fun S₀ => IsCore S₀ ∧ ¬ (X ∣ phiPoly (ZMod 2) S₀) ∧ X + 1 ∣ phiPoly (ZMod 2) S₀
  let PT : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop :=
    fun T => lModule T 1 = ⊥ ∧ lModule T 0 ≠ ⊥
  have hiff : ∀ S, (IsCore S ∧ ¬ IsPurelyCore S ∧
        ¬ (X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ∧
        X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ↔
      P₀ (S ∩ m2_2_nonSQDClass) ∧ PT (S ∩ minpolyClass (ZMod 2) (X * (X + 1))) := fun S => by
    have h := case_single_root_iff (a := (1 : ZMod 2)) (b := 0) one_ne_zero S
    rw [C_0, sub_zero, zmod_two_X_sub_C_one] at h
    exact (and_congr_right fun _ => and_congr_right fun _ => and_comm).trans
      (h.trans (and_congr_left fun _ => and_congr_right fun _ => and_comm))
  have eT : { T // T ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ PT T } ≃
      { T // T ⊆ minpolyClass (ZMod 2) ((X - C 0) * (X - C 1)) ∧
        lModule T 1 = ⊥ ∧ lModule T 0 ≠ ⊥ } :=
    Equiv.subtypeEquivRight fun T => by rw [zmod_two_sqd_poly_eq]
  rw [Nat.card_congr (univSplitEquiv P₀ PT hiff), Nat.card_prod, m2_2_natCard_nonSQD_case2,
    Nat.card_congr eT, natCard_subsets_lModule_snd_eq_bot_fst_ne_bot zero_ne_one, ZMod.card 2]
  norm_num

/-- Case 3 of `Example \ref{M_2(2) example}`: there are `162 * 12 = 1944` core, non-purely-core
subsets `S` with `X ∣ φ₀` and `X + 1 ∣ φ₀`. -/
theorem m2_2_natCard_case3 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      IsCore S ∧ ¬ IsPurelyCore S ∧
        X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
        X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) } = 1944 := by
  let P₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop :=
    fun S₀ => IsCore S₀ ∧ X ∣ phiPoly (ZMod 2) S₀ ∧ X + 1 ∣ phiPoly (ZMod 2) S₀
  let PT : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) → Prop := fun T => ¬ IsCore T
  rw [Nat.card_congr (univSplitEquiv P₀ PT case3_iff_parts), Nat.card_prod,
    m2_2_natCard_nonSQD_case3, table_M2_2.2.2.2.2.2.2.2]

/-- Total count of core, non-purely-core subsets in `M_2(ZMod 2)`: `54 + 54 + 1944 = 2052`
(`Example \ref{M_2(2) example}`). -/
theorem m2_2_natCard_core_not_purelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      IsCore S ∧ ¬ IsPurelyCore S } = 2052 := by
  classical
  let e : { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsCore S ∧ ¬ IsPurelyCore S } ≃
      ({ S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
          IsCore S ∧ ¬ IsPurelyCore S ∧
            X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
            ¬ (X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) } ⊕
       { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
          IsCore S ∧ ¬ IsPurelyCore S ∧
            ¬ (X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass)) ∧
            X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) }) ⊕
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
        IsCore S ∧ ¬ IsPurelyCore S ∧
          X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) ∧
          X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) } :=
    { toFun := fun ⟨S, hc, hnp⟩ =>
        if h0 : X ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) then
          if h1 : X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) then
            .inr ⟨S, hc, hnp, h0, h1⟩
          else .inl (.inl ⟨S, hc, hnp, h0, h1⟩)
        else
          have h1 : X + 1 ∣ phiPoly (ZMod 2) (S ∩ m2_2_nonSQDClass) :=
            (m2_2_decomp_of_isCore_not_isPurelyCore hc hnp).2.2.2.2.resolve_left h0
          .inl (.inr ⟨S, hc, hnp, h0, h1⟩)
      invFun := fun
        | .inl (.inl ⟨S, hc, hnp, _, _⟩) => ⟨S, hc, hnp⟩
        | .inl (.inr ⟨S, hc, hnp, _, _⟩) => ⟨S, hc, hnp⟩
        | .inr ⟨S, hc, hnp, _, _⟩ => ⟨S, hc, hnp⟩
      left_inv := fun ⟨_, _, _⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | .inl (.inl ⟨_, _, _, h0, h1⟩) => by simp [h0, h1]
        | .inl (.inr ⟨_, _, _, h0, _⟩) => by simp [h0]
        | .inr ⟨_, _, _, h0, h1⟩ => by simp [h0, h1] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, m2_2_natCard_case1,
    m2_2_natCard_case2, m2_2_natCard_case3]

/-- Total count of core subsets in `M_2(ZMod 2)`: `10400 + 2052 = 12452`
(`Example \ref{M_2(2) example}`). -/
theorem m2_2_natCard_core :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsCore S } = 12452 := by
  classical
  let e : { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsPurelyCore S } ⊕
        { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) // IsCore S ∧ ¬ IsPurelyCore S } :=
    { toFun := fun ⟨S, hc⟩ =>
        if hp : IsPurelyCore S then .inl ⟨S, hp⟩ else .inr ⟨S, hc, hp⟩
      invFun := Sum.elim (fun ⟨S, hp⟩ => ⟨S, isCore_of_isPurelyCore hp⟩)
        (fun ⟨S, hc, _⟩ => ⟨S, hc⟩)
      left_inv := fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | .inl ⟨_, hp⟩ => by simp [hp]
        | .inr ⟨_, _, hp⟩ => by simp [hp] }
  rw [Nat.card_congr e, Nat.card_sum, m2_2_natCard_isPurelyCore,
    m2_2_natCard_core_not_purelyCore]

end NonPurelyCoreM22

end Papers.arxiv_2405_04106
