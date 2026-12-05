module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_21158.PropositionOne
public import Papers.arxiv_2410_21158.PerturbationDegree

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Proof of Conjecture 2 for Positive Indices (`arXiv:2410.21158`, Section 4)

Formalization under standard Lean axioms of Section 4 (positive-index proof of Conjecture 2 /
Conjecture 20 of Louboutin) of Jinwoo Choi and Dohyeong Kim, *On a weak form of Ennola's conjecture
about certain cubic number fields* (`arXiv:2410.21158`, *Research in Number Theory*, 2025, DOI
`10.1007/s40993-025-00627-9`), plus the strict-`< m` perturbation theorem for `m ≥ a^2 + a*b + b^2`.

## Main declarations

* **Table 3 closed form**: `Ennola.tableThreeG`, `Ennola.tableThreeG_def`,
  `Ennola.tableThreeG_case1`, `Ennola.tableThreeG_case2`, `Ennola.tableThreeG_case3`,
  `Ennola.aeval_tableOneF_laurentR`, `Ennola.tableThreeG_degree_le`,
  `Ennola.tableThreeG_coeff_neg_min_sq`, `Ennola.tableThreeG_degree_eq`.
* **Leading terms of `laurentR` and `laurentE`**: `Ennola.laurentR_pos_degree_le`,
  `Ennola.laurentR_pos_coeff_add`, `Ennola.laurentR_neg_pos_degree_le`,
  `Ennola.laurentR_neg_pos_coeff_of_gt`, `Ennola.laurentR_neg_pos_coeff_of_lt`,
  `Ennola.laurentE_pos_degree_le`, `Ennola.laurentE_pos_coeff_add`,
  `Ennola.laurentE_neg_pos_degree_le`, `Ennola.laurentE_neg_pos_coeff_of_gt`,
  `Ennola.laurentE_neg_pos_coeff_of_lt`.
* **Perturbed `G_{a,b,m}(T)` and Section 4 leading coefficients**: `Ennola.tableOneG`,
  `Ennola.tableOneG_def`, `Ennola.tableOneG_sub_tableThreeG_degree_le`,
  `Ennola.tableOneG_coeff_case1_gt`, `Ennola.tableOneG_coeff_case1_lt`,
  `Ennola.tableOneG_coeff_case2_gt`, `Ennola.tableOneG_coeff_case2_lt`,
  `Ennola.tableOneG_coeff_case3_gt`, `Ennola.tableOneG_coeff_case3_lt`,
  `Ennola.tableOneG_coeff_neg_min_sq_eq`, `Ennola.tableOneG_degree_eq_neg_min_sq`.
* **Conjecture 2 and non-power consequence**: `Ennola.odd_quadForm_iff`, `Ennola.conj2_pos`,
  `Ennola.tableOneG_degree_eq_of_ge`, `Ennola.not_isPow_field_of_pos_ne`,
  `Ennola.not_isPow_of_pos_ne`.

## Source correspondence

* `ennola_conjecture.tex`, `\section{Proof of Conjecture 2}`:
  * Table 3: `Ennola.tableThreeG`, `Ennola.aeval_tableOneF_laurentR`.
  * Sections 4.1–4.3 (Subcases 4.1.1–4.3.2): `Ennola.tableOneG_coeff_case1_gt`,
    `Ennola.tableOneG_coeff_case1_lt`, `Ennola.tableOneG_coeff_case2_gt`,
    `Ennola.tableOneG_coeff_case2_lt`, `Ennola.tableOneG_coeff_case3_gt`,
    `Ennola.tableOneG_coeff_case3_lt`.
  * Conjecture 2 (`\label{conj2}`, Table 2 `\label{table:2}`):
    `Ennola.tableOneG_degree_eq_neg_min_sq`, `Ennola.conj2_pos`.

## Formalization Notes

None. (In Subcase 4.3.2 the display of `α_{-a^2}(G_{a,b,m})` prints `-1` on the first line before
immediately using `+1` from `G_{a,b}(T) = T^{-a^2} + T^{-b^2} - T^{-c^2}` on the next line.)
-/

public section

noncomputable section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial NumberField

namespace Ennola

/-! ### 1. Basic Laurent Coefficient Helpers and Table 3 Closed Form -/

section TableThree

private lemma laurent_coeff_C_mul_T (q : ℚ) (n k : ℤ) :
    (LaurentPolynomial.C q * LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k =
      if n = k then q else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_coeff_T (n k : ℤ) :
    (LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k = if n = k then 1 else 0 := by
  rw [show (LaurentPolynomial.T n : ℚ[T;T⁻¹]) = LaurentPolynomial.C 1 * LaurentPolynomial.T n by
    simp, laurent_coeff_C_mul_T]

private lemma laurent_degree_T_le (n : ℤ) :
    (LaurentPolynomial.T n : ℚ[T;T⁻¹]).degree ≤ (n : WithBot ℤ) := by
  rw [laurent_degree_le_iff]; intro k hk; rw [laurent_coeff_T, ite_eq_right_iff]; intro; omega

private lemma laurent_coeff_add (f g : ℚ[T;T⁻¹]) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma laurent_coeff_sub (f g : ℚ[T;T⁻¹]) (k : ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  rw [sub_eq_add_neg, laurent_coeff_add, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    sub_eq_add_neg]

private lemma laurent_coeff_neg (f : ℚ[T;T⁻¹]) (k : ℤ) : (-f).coeff k = -f.coeff k := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

private lemma neg_one_zpow_neg_nat_add (a b : ℕ) :
    (-1 : ℚ) ^ (-(a : ℤ) + -(b : ℤ)) = (-1 : ℚ) ^ (a + b) := by
  rw [show -(a : ℤ) + -(b : ℤ) = -((a + b : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rcases Nat.even_or_odd (a + b) with he | ho
  · rw [he.neg_one_pow, inv_one]
  · rw [ho.neg_one_pow, inv_neg, inv_one]

/-- The Table 3 closed-form Laurent polynomial `G_{a,b}(T) = F_{a,b}(R_{a,b}(T), R_{-a,-b}(T))`
for positive indices `(a, b)` not both even. -/
def tableThreeG (a b : ℕ) : ℚ[T;T⁻¹] :=
  if a % 2 = 1 ∧ b % 2 = 1 then
    LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
      LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
      LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b))
  else if a % 2 = 1 ∧ b % 2 = 0 then
    -LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) +
      LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
      LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b))
  else
    LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
      LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2))

/-- Definitional unfolding of `Ennola.tableThreeG`. -/
theorem tableThreeG_def (a b : ℕ) :
    tableThreeG a b =
      if a % 2 = 1 ∧ b % 2 = 1 then
        LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
          LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
          LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b))
      else if a % 2 = 1 ∧ b % 2 = 0 then
        -LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) +
          LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
          LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b))
      else
        LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
          LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) := by
  rw [tableThreeG]

/-- Explicit formula for `Ennola.tableThreeG a b` in Case 1 (`a` odd, `b` odd). -/
theorem tableThreeG_case1 {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    tableThreeG a b =
      LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
        LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
        LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b)) := by
  rw [tableThreeG_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.odd_iff.mp ha, Nat.odd_iff.mp hb⟩ h]

/-- Explicit formula for `Ennola.tableThreeG a b` in Case 2 (`a` odd, `b` even). -/
theorem tableThreeG_case2 {a b : ℕ} (ha : Odd a) (hb : Even b) :
    tableThreeG a b =
      -LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) +
        LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) +
        LaurentPolynomial.C 2 * LaurentPolynomial.T (-((a : ℤ) * b)) := by
  have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hb0 : b % 2 = 0 := Nat.even_iff.mp hb
  rw [tableThreeG_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb0⟩ h]

/-- Explicit formula for `Ennola.tableThreeG a b` in Case 3 (`a` even, `b` odd). -/
theorem tableThreeG_case3 {a b : ℕ} (ha : Even a) (hb : Odd b) :
    tableThreeG a b =
      LaurentPolynomial.T (-((a : ℤ) ^ 2)) + LaurentPolynomial.T (-((b : ℤ) ^ 2)) -
        LaurentPolynomial.T (-(((a + b : ℕ) : ℤ) ^ 2)) := by
  have ha0 : a % 2 = 0 := Nat.even_iff.mp ha
  have hb1 : b % 2 = 1 := Nat.odd_iff.mp hb
  rw [tableThreeG_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma laurent_aeval_tableOneF_case1 {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![y, x] (louboutinPoly a) - aeval ![y, x] (louboutinPoly b) +
        aeval ![x, y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case1 ha hb, map_add, map_sub, map_neg, aeval_bind₁, aeval_bind₁,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(X 1 : MvPolynomial (Fin 2) ℤ), X 0] i)) =
      ![y, x] by funext i; fin_cases i <;> simp]

private lemma laurent_aeval_tableOneF_case2 {a b : ℕ} (ha : Odd a) (hb : Even b)
    (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![-y, -x] (louboutinPoly a) - aeval ![-y, -x] (louboutinPoly b) +
        aeval ![-x, -y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case2 ha hb, map_add, map_sub, map_neg, aeval_bind₁, aeval_bind₁, aeval_bind₁,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] i)) =
      ![-y, -x] by funext i; fin_cases i <;> simp,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] i)) =
      ![-x, -y] by funext i; fin_cases i <;> simp]

private lemma laurent_aeval_tableOneF_case3 {a b : ℕ} (ha : Even a) (hb : Odd b)
    (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![-y, -x] (louboutinPoly a) - aeval ![-y, -x] (louboutinPoly b) -
        aeval ![-x, -y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case3 ha hb, map_sub, map_sub, map_neg, aeval_bind₁, aeval_bind₁, aeval_bind₁,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] i)) =
      ![-y, -x] by funext i; fin_cases i <;> simp,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] i)) =
      ![-x, -y] by funext i; fin_cases i <;> simp]

private lemma aeval_louboutinPoly_laurentR_signed {a b d : ℕ} (s : ℚ)
    (hs : s = (-1 : ℚ) ^ (a + b)) (hd : 1 ≤ d) :
    aeval ![LaurentPolynomial.C s * laurentR (-(a : ℤ)) (-(b : ℤ)),
        LaurentPolynomial.C s * laurentR (a : ℤ) (b : ℤ)] (louboutinPoly d) =
      -(LaurentPolynomial.C (s ^ d) * LaurentPolynomial.T (-((d : ℤ) * a)) +
        LaurentPolynomial.T (-((d : ℤ) * b)) +
        LaurentPolynomial.C (s ^ d) * LaurentPolynomial.T ((d : ℤ) * ((a : ℤ) + b))) ∧
    aeval ![LaurentPolynomial.C s * laurentR (a : ℤ) (b : ℤ),
        LaurentPolynomial.C s * laurentR (-(a : ℤ)) (-(b : ℤ))] (louboutinPoly d) =
      -(LaurentPolynomial.C (s ^ d) * LaurentPolynomial.T ((d : ℤ) * a) +
        LaurentPolynomial.T ((d : ℤ) * b) +
        LaurentPolynomial.C (s ^ d) * LaurentPolynomial.T (-((d : ℤ) * ((a : ℤ) + b)))) := by
  have hs2 : s ^ 2 = 1 := by rw [hs, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hs_mul : s * (-1 : ℚ) ^ (a + b) = 1 := by rw [← hs, ← sq, hs2]
  have hR : LaurentPolynomial.C s * laurentR (a : ℤ) (b : ℤ) =
      LaurentPolynomial.C s * LaurentPolynomial.T (-(a : ℤ)) +
        LaurentPolynomial.C 1 * LaurentPolynomial.T (-(b : ℤ)) +
        LaurentPolynomial.C s * LaurentPolynomial.T ((a : ℤ) + b) := by
    rw [laurentR_def, show (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      mul_add, mul_add, ← mul_assoc, ← map_mul, hs_mul]
  have hRn : LaurentPolynomial.C s * laurentR (-(a : ℤ)) (-(b : ℤ)) =
      LaurentPolynomial.C s * LaurentPolynomial.T (a : ℤ) +
        LaurentPolynomial.C 1 * LaurentPolynomial.T (b : ℤ) +
        LaurentPolynomial.C s * LaurentPolynomial.T (-((a : ℤ) + b)) := by
    rw [laurentR_def, neg_one_zpow_neg_nat_add, neg_neg, neg_neg,
      show -(a : ℤ) + -(b : ℤ) = -((a : ℤ) + b) by ring, mul_add, mul_add, ← mul_assoc,
      ← map_mul, hs_mul]
  constructor
  · have h := aeval_louboutinPoly_three_terms (e₁ := (a : ℤ)) (e₂ := (b : ℤ))
      (e₃ := -((a : ℤ) + b)) (by ring) hs2 (by norm_num : (1 : ℚ) ^ 2 = 1) hs2
      (by rw [mul_one, ← sq, hs2]) hd
    rw [neg_neg, ← hRn, ← hR] at h
    rw [h]; simp only [one_pow, map_one, one_mul, neg_mul, mul_neg, neg_neg]
  · have h := aeval_louboutinPoly_three_terms (e₁ := -(a : ℤ)) (e₂ := -(b : ℤ))
      (e₃ := (a : ℤ) + b) (by ring) hs2 (by norm_num : (1 : ℚ) ^ 2 = 1) hs2
      (by rw [mul_one, ← sq, hs2]) hd
    rw [neg_neg, neg_neg, ← hR, ← hRn] at h
    rw [h]; simp only [one_pow, map_one, one_mul, neg_mul, mul_neg, neg_neg]

/-- Exact Table 3 identity: for positive `a, b ≥ 1` not both even, evaluating `Ennola.tableOneF a b`
at `(R_{a,b}(T), R_{-a,-b}(T))` produces `Ennola.tableThreeG a b`. -/
theorem aeval_tableOneF_laurentR {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    aeval ![laurentR (a : ℤ) (b : ℤ), laurentR (-(a : ℤ)) (-(b : ℤ))] (tableOneF a b) =
      tableThreeG a b := by
  have h2 : (LaurentPolynomial.C 2 : ℚ[T;T⁻¹]) = 2 := by
    simpa using (map_ofNat (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) 2)
  have hba : -((b : ℤ) * a) = -((a : ℤ) * b) := by ring
  have ha2 : -((a : ℤ) * a) = -((a : ℤ) ^ 2) := by ring
  have hb2 : -((b : ℤ) * b) = -((b : ℤ) ^ 2) := by ring
  have hab2 : -(((a + b : ℕ) : ℤ) * ((a : ℤ) + b)) = -(((a + b : ℕ) : ℤ) ^ 2) := by
    push_cast; ring
  have haab : ((a + b : ℕ) : ℤ) * a = (a : ℤ) * ((a : ℤ) + b) := by push_cast; ring
  have hbab : ((a + b : ℕ) : ℤ) * b = (b : ℤ) * ((a : ℤ) + b) := by push_cast; ring
  have hCneg (f : ℚ[T;T⁻¹]) : LaurentPolynomial.C (-1) * f = -f := by simp
  have hCone (f : ℚ[T;T⁻¹]) : LaurentPolynomial.C 1 * f = f := by simp
  rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
  · exact absurd ⟨hae, hbe⟩ hpar
  · have hodd : Odd (a + b) := hae.add_odd hbo
    have hPa := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm ha).1
    have hPb := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm hb).1
    have hPc := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm
      (by omega : 1 ≤ a + b)).2
    simp only [hCneg] at hPa hPb hPc
    rw [laurent_aeval_tableOneF_case3 hae hbo, tableThreeG_case3 hae hbo, hPa, hPb, hPc,
      hae.neg_one_pow, hbo.neg_one_pow, hodd.neg_one_pow, map_one, map_neg, map_one,
      hba, ha2, hb2, hab2, haab, hbab]; ring
  · have hodd : Odd (a + b) := hao.add_even hbe
    have hPa := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm ha).1
    have hPb := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm hb).1
    have hPc := (aeval_louboutinPoly_laurentR_signed (-1) hodd.neg_one_pow.symm
      (by omega : 1 ≤ a + b)).2
    simp only [hCneg] at hPa hPb hPc
    rw [laurent_aeval_tableOneF_case2 hao hbe, tableThreeG_case2 hao hbe, hPa, hPb, hPc,
      hao.neg_one_pow, hbe.neg_one_pow, hodd.neg_one_pow, map_one, map_neg, map_one, h2,
      hba, ha2, hb2, hab2, haab, hbab]; ring
  · have heven : Even (a + b) := hao.add_odd hbo
    have hPa := (aeval_louboutinPoly_laurentR_signed 1 heven.neg_one_pow.symm ha).1
    have hPb := (aeval_louboutinPoly_laurentR_signed 1 heven.neg_one_pow.symm hb).1
    have hPc := (aeval_louboutinPoly_laurentR_signed 1 heven.neg_one_pow.symm
      (by omega : 1 ≤ a + b)).2
    simp only [one_pow, map_one, one_mul] at hPa hPb hPc
    rw [laurent_aeval_tableOneF_case1 hao hbo, tableThreeG_case1 hao hbo, hPa, hPb, hPc,
      h2, hba, ha2, hb2, hab2, haab, hbab]; ring

/-- Upper bound `(tableThreeG a b).degree ≤ -(min a b)^2` for all `a, b : ℕ`. -/
theorem tableThreeG_degree_le (a b : ℕ) :
    (tableThreeG a b).degree ≤ ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  have hle_sq (k : ℕ) (hk : min a b ≤ k) : -((k : ℤ) ^ 2) ≤ -((min a b : ℤ) ^ 2) := by
    have hk' : (min a b : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have h0 : (0 : ℤ) ≤ (min a b : ℤ) := le_min (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    nlinarith
  have hTa := (laurent_degree_T_le (-((a : ℤ) ^ 2))).trans
    (WithBot.coe_le_coe.mpr (hle_sq a (min_le_left a b)))
  have hTb := (laurent_degree_T_le (-((b : ℤ) ^ 2))).trans
    (WithBot.coe_le_coe.mpr (hle_sq b (min_le_right a b)))
  have hTc := (laurent_degree_T_le (-(((a + b : ℕ) : ℤ) ^ 2))).trans
    (WithBot.coe_le_coe.mpr (hle_sq (a + b) ((min_le_left a b).trans (Nat.le_add_right a b))))
  have hTab := laurent_degree_C_mul_le 2 ((laurent_degree_T_le (-((a : ℤ) * b))).trans
    (WithBot.coe_le_coe.mpr (show -((a : ℤ) * b) ≤ -((min a b : ℤ) ^ 2) by
      have h1 : (min a b : ℤ) ≤ (a : ℤ) := by exact_mod_cast min_le_left a b
      have h2 : (min a b : ℤ) ≤ (b : ℤ) := by exact_mod_cast min_le_right a b
      have h0 : (0 : ℤ) ≤ (min a b : ℤ) := le_min (Int.natCast_nonneg a) (Int.natCast_nonneg b)
      nlinarith)))
  rw [tableThreeG_def]
  split_ifs
  · exact laurent_degree_add_le (laurent_degree_sub_le (laurent_degree_add_le hTa hTb) hTc) hTab
  · exact laurent_degree_add_le
      (laurent_degree_add_le (laurent_degree_add_le (by rwa [laurent_degree_neg]) hTb) hTc) hTab
  · exact laurent_degree_sub_le (laurent_degree_add_le hTa hTb) hTc

/-- Leading coefficient of `Ennola.tableThreeG a b` at degree `-(min a b)^2` when `a ≠ b`:
it is `-1` if `a < b`, `a` is odd, and `b` is even, and `1` in all other cases. -/
theorem tableThreeG_coeff_neg_min_sq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    (tableThreeG a b).coeff (-((min a b : ℤ) ^ 2)) =
      if a < b ∧ a % 2 = 1 ∧ b % 2 = 0 then -1 else 1 := by
  have hcoeff_T_eq (n : ℤ) : (LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff n = 1 := by
    rw [laurent_coeff_T, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hcoeff_T_ne {n k : ℤ} (hne : n ≠ k) : (LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k = 0 := by
    rw [laurent_coeff_T, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hcoeff_C_T_ne (q : ℚ) {n k : ℤ} (hne : n ≠ k) :
      (LaurentPolynomial.C q * LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k = 0 := by
    rw [laurent_coeff_C_mul_T, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hmin : (min a b : ℤ) = (a : ℤ) := by exact_mod_cast min_eq_left hlt.le
    have hta := hcoeff_T_eq (-((a : ℤ) ^ 2))
    have htb := hcoeff_T_ne (by nlinarith : -((b : ℤ) ^ 2) ≠ -((a : ℤ) ^ 2))
    have htc := hcoeff_T_ne (by push_cast; nlinarith : -(((a + b : ℕ) : ℤ) ^ 2) ≠ -((a : ℤ) ^ 2))
    have htab := hcoeff_C_T_ne 2 (by nlinarith : -((a : ℤ) * b) ≠ -((a : ℤ) ^ 2))
    rw [hmin, tableThreeG_def]
    by_cases hpar2 : a % 2 = 1 ∧ b % 2 = 0
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hpar2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlt, hpar2.1, hpar2.2⟩ h)]
      simp only [laurent_coeff_add, laurent_coeff_neg, hta, htb, htc, htab]; norm_num
    · have hnot : ¬ (a < b ∧ a % 2 = 1 ∧ b % 2 = 0) := fun h ↦ hpar2 ⟨h.2.1, h.2.2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      by_cases hpar1 : a % 2 = 1 ∧ b % 2 = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar1 h)]
        simp only [laurent_coeff_add, laurent_coeff_sub, hta, htb, htc, htab]; norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpar2)]
        simp only [laurent_coeff_add, laurent_coeff_sub, hta, htb, htc]; norm_num
  · have hmin : (min a b : ℤ) = (b : ℤ) := by exact_mod_cast min_eq_right hgt.le
    have hta := hcoeff_T_ne (by nlinarith : -((a : ℤ) ^ 2) ≠ -((b : ℤ) ^ 2))
    have htb := hcoeff_T_eq (-((b : ℤ) ^ 2))
    have htc := hcoeff_T_ne (by push_cast; nlinarith : -(((a + b : ℕ) : ℤ) ^ 2) ≠ -((b : ℤ) ^ 2))
    have htab := hcoeff_C_T_ne 2 (by nlinarith : -((a : ℤ) * b) ≠ -((b : ℤ) ^ 2))
    have hnot : ¬ (a < b ∧ a % 2 = 1 ∧ b % 2 = 0) := by omega
    rw [hmin, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), tableThreeG_def]
    split_ifs <;>
      simp only [laurent_coeff_add, laurent_coeff_sub, laurent_coeff_neg, hta, htb, htc, htab] <;>
      norm_num

/-- Exact degree `(tableThreeG a b).degree = -(min a b)^2` for distinct positive `a, b ≥ 1`. -/
theorem tableThreeG_degree_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    (tableThreeG a b).degree = ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  refine laurent_degree_eq_of_le_of_coeff_ne_zero (tableThreeG_degree_le a b) ?_
  rw [tableThreeG_coeff_neg_min_sq ha hb hab]
  split_ifs <;> norm_num

end TableThree

/-! ### 2. Degree and Leading-Coefficient Helpers for `laurentR` and `laurentE` -/

section LeadingTerms

private lemma laurent_degree_shift_le {f : ℚ[T;T⁻¹]} {d m : ℤ} (hf : f.degree ≤ d) :
    (LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) * f).degree ≤
      ((d - m : ℤ) : WithBot ℤ) := by
  have hmul := laurent_degree_mul_le (m := -m) (n := d)
    (laurent_degree_C_mul_le ((m : ℚ)⁻¹) (laurent_degree_T_le (-m))) hf
  rwa [show -m + d = d - m by ring] at hmul

private lemma laurent_coeff_shift (f : ℚ[T;T⁻¹]) (d m : ℤ) :
    (LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) * f).coeff (d - m) =
      f.coeff d / (m : ℚ) := by
  rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul,
    show d - m - -m = d by ring, div_eq_inv_mul]

/-- Degree bound `(laurentR a b).degree ≤ a + b` for positive `a, b ≥ 1`. -/
theorem laurentR_pos_degree_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentR (a : ℤ) (b : ℤ)).degree ≤ (((a : ℤ) + b : ℤ) : WithBot ℤ) := by
  rw [laurentR_def]
  exact laurent_degree_add_le
    (laurent_degree_add_le
      ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega)))
      (laurent_degree_C_mul_le _
        ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega)))))
    (laurent_degree_T_le _)

/-- Top-degree coefficient `(laurentR a b).coeff (a + b) = 1` for positive `a, b ≥ 1`. -/
theorem laurentR_pos_coeff_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentR (a : ℤ) (b : ℤ)).coeff ((a : ℤ) + b) = 1 := by
  rw [laurentR_def, laurent_coeff_add, laurent_coeff_add, laurent_coeff_T,
    laurent_coeff_C_mul_T, laurent_coeff_T, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

/-- Degree bound `(laurentR (-a) (-b)).degree ≤ max a b` for positive `a, b ≥ 1`. -/
theorem laurentR_neg_pos_degree_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentR (-(a : ℤ)) (-(b : ℤ))).degree ≤ ((max a b : ℕ) : ℤ) := by
  rw [laurentR_def, neg_neg, neg_neg]
  exact laurent_degree_add_le
    (laurent_degree_add_le
      ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by exact_mod_cast le_max_left a b)))
      (laurent_degree_C_mul_le _ ((laurent_degree_T_le _).trans
        (WithBot.coe_le_coe.mpr (by exact_mod_cast le_max_right a b)))))
    ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega)))

/-- Top-degree coefficient `(laurentR (-a) (-b)).coeff a = 1` when `1 ≤ b < a`. -/
theorem laurentR_neg_pos_coeff_of_gt {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a) :
    (laurentR (-(a : ℤ)) (-(b : ℤ))).coeff (a : ℤ) = 1 := by
  rw [laurentR_def, neg_neg, neg_neg, laurent_coeff_add, laurent_coeff_add, laurent_coeff_T,
    laurent_coeff_C_mul_T, laurent_coeff_T, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  ring

/-- Top-degree coefficient `(laurentR (-a) (-b)).coeff b = (-1)^(a+b)` when `1 ≤ a < b`. -/
theorem laurentR_neg_pos_coeff_of_lt {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) :
    (laurentR (-(a : ℤ)) (-(b : ℤ))).coeff (b : ℤ) = (-1 : ℚ) ^ (a + b) := by
  rw [laurentR_def, neg_neg, neg_neg, neg_one_zpow_neg_nat_add, laurent_coeff_add,
    laurent_coeff_add, laurent_coeff_T, laurent_coeff_C_mul_T, laurent_coeff_T,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (by omega)]
  ring

/-- Degree bound `(laurentE a b).degree ≤ a + b` for positive `a, b ≥ 1`. -/
theorem laurentE_pos_degree_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentE (a : ℤ) (b : ℤ)).degree ≤ (((a : ℤ) + b : ℤ) : WithBot ℤ) := by
  rw [laurentE_def]
  exact laurent_degree_add_le
    (laurent_degree_add_le
      (laurent_degree_C_mul_le _
        ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega))))
      (laurent_degree_C_mul_le _
        ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega)))))
    (laurent_degree_C_mul_le _ (laurent_degree_T_le _))

/-- Top-degree coefficient `(laurentE a b).coeff (a + b) = b` for positive `a, b ≥ 1`. -/
theorem laurentE_pos_coeff_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentE (a : ℤ) (b : ℤ)).coeff ((a : ℤ) + b) = (b : ℚ) := by
  rw [laurentE_def, laurent_coeff_add, laurent_coeff_add, laurent_coeff_C_mul_T,
    laurent_coeff_C_mul_T, laurent_coeff_C_mul_T, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp

/-- Degree bound `(laurentE (-a) (-b)).degree ≤ max a b` for positive `a, b ≥ 1`. -/
theorem laurentE_neg_pos_degree_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (laurentE (-(a : ℤ)) (-(b : ℤ))).degree ≤ ((max a b : ℕ) : ℤ) := by
  rw [laurentE_def, neg_neg, neg_neg]
  exact laurent_degree_add_le
    (laurent_degree_add_le
      (laurent_degree_C_mul_le _ ((laurent_degree_T_le _).trans
        (WithBot.coe_le_coe.mpr (by exact_mod_cast le_max_left a b))))
      (laurent_degree_C_mul_le _ ((laurent_degree_T_le _).trans
        (WithBot.coe_le_coe.mpr (by exact_mod_cast le_max_right a b)))))
    (laurent_degree_C_mul_le _ ((laurent_degree_T_le _).trans (WithBot.coe_le_coe.mpr (by omega))))

/-- Top-degree coefficient `(laurentE (-a) (-b)).coeff a = a - b` when `1 ≤ b < a`. -/
theorem laurentE_neg_pos_coeff_of_gt {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a) :
    (laurentE (-(a : ℤ)) (-(b : ℤ))).coeff (a : ℤ) = (a : ℚ) - (b : ℚ) := by
  rw [laurentE_def, neg_neg, neg_neg, laurent_coeff_add, laurent_coeff_add,
    laurent_coeff_C_mul_T, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  push_cast; ring

/-- Top-degree coefficient `(laurentE (-a) (-b)).coeff b = (-1)^(a+b) * (2b - a)` when
`1 ≤ a < b`. -/
theorem laurentE_neg_pos_coeff_of_lt {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) :
    (laurentE (-(a : ℤ)) (-(b : ℤ))).coeff (b : ℤ) =
      (-1 : ℚ) ^ (a + b) * (2 * (b : ℚ) - (a : ℚ)) := by
  rw [laurentE_def, neg_neg, neg_neg, neg_one_zpow_neg_nat_add, laurent_coeff_add,
    laurent_coeff_add, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (by omega)]
  push_cast; ring

end LeadingTerms

/-! ### 3. Perturbed Laurent Polynomial `tableOneG` and Section 4 Leading Coefficients -/

section TableOneG

/-- The perturbed Table 1 Laurent polynomial
`G_{a,b,m}(T) = F_{a,b}(R_{a,b,m}(T), R_{-a,-b,m}(T)) ∈ ℚ[T;T⁻¹]`. -/
def tableOneG (a b m : ℕ) : ℚ[T;T⁻¹] :=
  aeval ![laurentRm (a : ℤ) (b : ℤ) (m : ℤ), laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)]
    (tableOneF a b)

/-- Definitional unfolding of `Ennola.tableOneG`. -/
theorem tableOneG_def (a b m : ℕ) :
    tableOneG a b m =
      aeval ![laurentRm (a : ℤ) (b : ℤ) (m : ℤ), laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)]
        (tableOneF a b) := by
  rw [tableOneG]

private lemma tableTwoM_add_min_sq (a b : ℕ) :
    tableTwoM a b + min a b ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  rw [tableTwoM_def]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

private lemma delta_swap_degree_le (neg : Bool) {a b m d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    aeval ![s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)), s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ))]
        (louboutinPoly d) -
      aeval ![s (laurentR (-(a : ℤ)) (-(b : ℤ))), s (laurentR (a : ℤ) (b : ℤ))]
        (louboutinPoly d)).degree ≤
      (((d : ℤ) * ((a : ℤ) + b) - (m : ℤ) : ℤ) : WithBot ℤ) := by
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, id_eq,
    laurentRm_eq_add_laurentE]
  · exact aeval_louboutinPoly_sub_degree_le (d₁ := ((max a b : ℕ) : ℤ)) (d₂ := (a : ℤ) + b)
      (m := (m : ℤ)) (by omega) (by omega) (Nat.cast_nonneg m)
      (laurentR_neg_pos_degree_le ha hb) (laurentR_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb)) d
  · exact aeval_louboutinPoly_neg_sub_degree_le (d₁ := ((max a b : ℕ) : ℤ)) (d₂ := (a : ℤ) + b)
      (m := (m : ℤ)) (by omega) (by omega) (Nat.cast_nonneg m)
      (laurentR_neg_pos_degree_le ha hb) (laurentR_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb)) d

private lemma delta_direct_degree_le (neg : Bool) {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    aeval ![s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ)), s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ))]
        (louboutinPoly (a + b)) -
      aeval ![s (laurentR (a : ℤ) (b : ℤ)), s (laurentR (-(a : ℤ)) (-(b : ℤ)))]
        (louboutinPoly (a + b))).degree ≤
      (((tableTwoM a b : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) := by
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, id_eq,
    laurentRm_eq_add_laurentE, tableTwoM_def]
  · have h := aeval_louboutinPoly_sub_degree_le (d₁ := (a : ℤ) + b) (d₂ := ((max a b : ℕ) : ℤ))
      (m := (m : ℤ)) (by omega) (by omega) (Nat.cast_nonneg m)
      (laurentR_pos_degree_le ha hb) (laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb)) (a + b)
    convert h using 2; push_cast; ring
  · have h := aeval_louboutinPoly_neg_sub_degree_le (d₁ := (a : ℤ) + b)
      (d₂ := ((max a b : ℕ) : ℤ)) (m := (m : ℤ)) (by omega) (by omega) (Nat.cast_nonneg m)
      (laurentR_pos_degree_le ha hb) (laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb)) (a + b)
    convert h using 2; push_cast; ring

private lemma delta_swap_coeff (neg : Bool) {a b m d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    aeval ![s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)), s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ))]
        (louboutinPoly d) -
      aeval ![s (laurentR (-(a : ℤ)) (-(b : ℤ))), s (laurentR (a : ℤ) (b : ℤ))]
        (louboutinPoly d)).coeff ((d : ℤ) * ((a : ℤ) + b) - (m : ℤ)) =
      -(if neg then (-1 : ℚ) ^ d else 1) * (d : ℚ) * (b : ℚ) / (m : ℚ) := by
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, id_eq, laurentRm_eq_add_laurentE]
  · rw [aeval_louboutinPoly_perturbation_coeff (d₁ := ((max a b : ℕ) : ℤ)) (d₂ := (a : ℤ) + b)
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_neg_pos_degree_le ha hb) (laurentR_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb)) hd,
      laurentR_pos_coeff_add ha hb, one_pow, mul_one, laurent_coeff_shift,
      laurentE_pos_coeff_add ha hb]; push_cast; ring
  · rw [aeval_louboutinPoly_neg_perturbation_coeff (d₁ := ((max a b : ℕ) : ℤ)) (d₂ := (a : ℤ) + b)
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_neg_pos_degree_le ha hb) (laurentR_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_neg_pos_degree_le ha hb))
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb)) hd,
      laurentR_pos_coeff_add ha hb, one_pow, mul_one, laurent_coeff_shift,
      laurentE_pos_coeff_add ha hb]; push_cast; ring

private lemma delta_direct_coeff_of_gt (neg : Bool) {a b m : ℕ} (hb : 1 ≤ b) (hgt : b < a)
    (hm : 1 ≤ m) :
    (let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    aeval ![s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ)), s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ))]
        (louboutinPoly (a + b)) -
      aeval ![s (laurentR (a : ℤ) (b : ℤ)), s (laurentR (-(a : ℤ)) (-(b : ℤ)))]
        (louboutinPoly (a + b))).coeff (((a + b : ℕ) : ℤ) * (a : ℤ) - (m : ℤ)) =
      -(if neg then (-1 : ℚ) ^ (a + b) else 1) * (((a : ℚ) + b) * ((a : ℚ) - b)) / (m : ℚ) := by
  have ha : 1 ≤ a := by omega
  have hmax : ((max a b : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast max_eq_left hgt.le
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, id_eq, laurentRm_eq_add_laurentE]
  · rw [aeval_louboutinPoly_perturbation_coeff (d₁ := (a : ℤ) + b) (d₂ := (a : ℤ))
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_pos_degree_le ha hb) (hmax ▸ laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (hmax ▸ laurentE_neg_pos_degree_le ha hb)) (by omega),
      laurentR_neg_pos_coeff_of_gt hb hgt, one_pow, mul_one, laurent_coeff_shift,
      laurentE_neg_pos_coeff_of_gt hb hgt]; push_cast; ring
  · rw [aeval_louboutinPoly_neg_perturbation_coeff (d₁ := (a : ℤ) + b) (d₂ := (a : ℤ))
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_pos_degree_le ha hb) (hmax ▸ laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (hmax ▸ laurentE_neg_pos_degree_le ha hb)) (by omega),
      laurentR_neg_pos_coeff_of_gt hb hgt, one_pow, mul_one, laurent_coeff_shift,
      laurentE_neg_pos_coeff_of_gt hb hgt]; push_cast; ring

private lemma delta_direct_coeff_of_lt (neg : Bool) {a b m : ℕ} (ha : 1 ≤ a) (hlt : a < b)
    (hm : 1 ≤ m) (hpar : if neg then Odd (a + b) else Even (a + b)) :
    (let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    aeval ![s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ)), s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ))]
        (louboutinPoly (a + b)) -
      aeval ![s (laurentR (a : ℤ) (b : ℤ)), s (laurentR (-(a : ℤ)) (-(b : ℤ)))]
        (louboutinPoly (a + b))).coeff (((a + b : ℕ) : ℤ) * (b : ℤ) - (m : ℤ)) =
      (((a : ℚ) + b) * ((a : ℚ) - 2 * b)) / (m : ℚ) := by
  have hb : 1 ≤ b := by omega
  have hmax : ((max a b : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast max_eq_right hlt.le
  cases neg <;>
    simp only [Bool.false_eq_true, ↓reduceIte, id_eq, laurentRm_eq_add_laurentE] at hpar ⊢
  · rw [aeval_louboutinPoly_perturbation_coeff (d₁ := (a : ℤ) + b) (d₂ := (b : ℤ))
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_pos_degree_le ha hb) (hmax ▸ laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (hmax ▸ laurentE_neg_pos_degree_le ha hb)) (by omega),
      laurentR_neg_pos_coeff_of_lt ha hlt, laurent_coeff_shift,
      laurentE_neg_pos_coeff_of_lt ha hlt, hpar.neg_one_pow, one_pow]; push_cast; ring
  · have hsub_even : Even (a + b - 1) := by obtain ⟨k, hk⟩ := hpar; exact ⟨k, by omega⟩
    rw [aeval_louboutinPoly_neg_perturbation_coeff (d₁ := (a : ℤ) + b) (d₂ := (b : ℤ))
      (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (laurentR_pos_degree_le ha hb) (hmax ▸ laurentR_neg_pos_degree_le ha hb)
      (laurent_degree_shift_le (laurentE_pos_degree_le ha hb))
      (laurent_degree_shift_le (hmax ▸ laurentE_neg_pos_degree_le ha hb)) (by omega),
      laurentR_neg_pos_coeff_of_lt ha hlt, laurent_coeff_shift,
      laurentE_neg_pos_coeff_of_lt ha hlt, hpar.neg_one_pow, hsub_even.neg_one_pow]
    push_cast; ring

private lemma tableOneG_sub_tableThreeG_eq {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    let neg : Bool := decide (¬ (Odd a ∧ Odd b))
    let s : ℚ[T;T⁻¹] → ℚ[T;T⁻¹] := if neg then Neg.neg else id
    let σ : ℚ[T;T⁻¹] := if Even a ∧ Odd b then -1 else 1
    tableOneG a b m - tableThreeG a b =
      -(aeval ![s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)), s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ))]
          (louboutinPoly a) -
        aeval ![s (laurentR (-(a : ℤ)) (-(b : ℤ))), s (laurentR (a : ℤ) (b : ℤ))]
          (louboutinPoly a)) -
      (aeval ![s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)), s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ))]
          (louboutinPoly b) -
        aeval ![s (laurentR (-(a : ℤ)) (-(b : ℤ))), s (laurentR (a : ℤ) (b : ℤ))]
          (louboutinPoly b)) +
      σ * (aeval ![s (laurentRm (a : ℤ) (b : ℤ) (m : ℤ)),
            s (laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ))] (louboutinPoly (a + b)) -
        aeval ![s (laurentR (a : ℤ) (b : ℤ)), s (laurentR (-(a : ℤ)) (-(b : ℤ)))]
          (louboutinPoly (a + b))) := by
  dsimp only
  rw [tableOneG_def, ← aeval_tableOneF_laurentR ha hb hpar]
  rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
  · exact absurd ⟨hae, hbe⟩ hpar
  · have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.1) hae
    have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
    rw [hdec, ite_eq_left rfl, ite_eq_left ⟨hae, hbo⟩,
      laurent_aeval_tableOneF_case3 hae hbo, laurent_aeval_tableOneF_case3 hae hbo]
    ring
  · have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.2) hbe
    have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr hao) h.1
    have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
    rw [hdec, ite_eq_left rfl, ite_eq_right hne,
      laurent_aeval_tableOneF_case2 hao hbe, laurent_aeval_tableOneF_case2 hao hbe]
    ring
  · have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr hao) h.1
    have hno : ¬ ¬ (Odd a ∧ Odd b) := not_not.mpr ⟨hao, hbo⟩
    have hdec : decide (¬ (Odd a ∧ Odd b)) = false := decide_eq_false hno
    rw [hdec, ite_eq_right Bool.false_ne_true, ite_eq_right hne]
    simp only [id_eq, laurent_aeval_tableOneF_case1 hao hbo]
    ring

/-- General perturbation degree bound: for positive `a, b ≥ 1` not both even and any `m : ℕ`,
`(tableOneG a b m - tableThreeG a b).degree ≤ tableTwoM a b - m`. -/
theorem tableOneG_sub_tableThreeG_degree_le {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    (tableOneG a b m - tableThreeG a b).degree ≤
      (((tableTwoM a b : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) := by
  have hle_k (k : ℕ) (hk : k ≤ max a b) :
      (k : ℤ) * ((a : ℤ) + b) - (m : ℤ) ≤ (tableTwoM a b : ℤ) - (m : ℤ) := by
    rw [tableTwoM_def]; push_cast
    have hk' : (k : ℤ) ≤ ((max a b : ℕ) : ℤ) := by exact_mod_cast hk
    nlinarith
  rw [tableOneG_sub_tableThreeG_eq ha hb hpar]
  refine laurent_degree_add_le (laurent_degree_sub_le ?_ ?_) ?_
  · rw [laurent_degree_neg]
    exact (delta_swap_degree_le _ (d := a) ha hb).trans
      (WithBot.coe_le_coe.mpr (hle_k a (le_max_left a b)))
  · exact (delta_swap_degree_le _ (d := b) ha hb).trans
      (WithBot.coe_le_coe.mpr (hle_k b (le_max_right a b)))
  · by_cases h3 : Even a ∧ Odd b
    · rw [ite_eq_left h3, neg_one_mul, laurent_degree_neg]; exact delta_direct_degree_le _ ha hb
    · rw [ite_eq_right h3, one_mul]; exact delta_direct_degree_le _ ha hb

private lemma tableOneG_coeff_gt_formula {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a)
    (hpar : ¬ (Even a ∧ Even b)) :
    let m : ℕ := a ^ 2 + a * b + b ^ 2
    let neg : Bool := decide (¬ (Odd a ∧ Odd b))
    let σc : ℚ := if Even a ∧ Odd b then -1 else 1
    (tableOneG a b m).coeff (-((b : ℤ) ^ 2)) =
      1 + ((if neg then (-1 : ℚ) ^ a else 1) * (a : ℚ) * b -
        σc * (if neg then (-1 : ℚ) ^ (a + b) else 1) * (((a : ℚ) + b) * ((a : ℚ) - b))) /
        ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  intro m neg σc
  have ha : 1 ≤ a := by omega
  have hm : 1 ≤ m := by dsimp only [m]; nlinarith
  have hG3 : (tableThreeG a b).coeff (-((b : ℤ) ^ 2)) = 1 := by
    have h := tableThreeG_coeff_neg_min_sq ha hb (by omega)
    rwa [show (min a b : ℤ) = (b : ℤ) by exact_mod_cast min_eq_right hgt.le,
      ite_eq_right_iff.mpr (by omega)] at h
  have heq_a : -((b : ℤ) ^ 2) = (a : ℤ) * ((a : ℤ) + b) - (m : ℤ) := by
    simp only [m]; push_cast; ring
  have heq_c : -((b : ℤ) ^ 2) = ((a + b : ℕ) : ℤ) * (a : ℤ) - (m : ℤ) := by
    simp only [m]; push_cast; ring
  have hlt_b : (b : ℤ) * ((a : ℤ) + b) - (m : ℤ) < -((b : ℤ) ^ 2) := by
    simp only [m]; push_cast; nlinarith
  have hca := delta_swap_coeff neg (m := m) (d := a) ha hb hm ha
  rw [← heq_a] at hca
  have hcc := delta_direct_coeff_of_gt neg (m := m) hb hgt hm
  rw [← heq_c] at hcc
  have hzero_b := laurent_coeff_eq_zero_of_degree_lt
    ((delta_swap_degree_le neg (m := m) (d := b) ha hb).trans_lt (WithBot.coe_lt_coe.mpr hlt_b))
  have hm_eq : (m : ℚ) = (a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2 := by simp only [m]; push_cast; rfl
  rw [show tableOneG a b m = tableThreeG a b + (tableOneG a b m - tableThreeG a b) by ring,
    laurent_coeff_add, hG3, tableOneG_sub_tableThreeG_eq ha hb hpar,
    laurent_coeff_add, laurent_coeff_sub, laurent_coeff_neg, hzero_b, sub_zero, hca]
  by_cases h3 : Even a ∧ Odd b
  · rw [ite_eq_left h3, neg_one_mul, laurent_coeff_neg]
    dsimp only [σc]; rw [ite_eq_left h3, hcc, hm_eq]; ring
  · rw [ite_eq_right h3, one_mul]
    dsimp only [σc]; rw [ite_eq_right h3, hcc, hm_eq]; ring

private lemma tableOneG_coeff_lt_formula {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b)
    (hpar : ¬ (Even a ∧ Even b)) :
    let m : ℕ := a ^ 2 + a * b + b ^ 2
    let neg : Bool := decide (¬ (Odd a ∧ Odd b))
    let σc : ℚ := if Even a ∧ Odd b then -1 else 1
    let g0 : ℚ := if a % 2 = 1 ∧ b % 2 = 0 then -1 else 1
    (tableOneG a b m).coeff (-((a : ℤ) ^ 2)) =
      g0 + ((if neg then (-1 : ℚ) ^ b else 1) * (b : ℚ) ^ 2 +
        σc * (((a : ℚ) + b) * ((a : ℚ) - 2 * b))) /
        ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  intro m neg σc g0
  have hb : 1 ≤ b := by omega
  have hm : 1 ≤ m := by dsimp only [m]; nlinarith
  have hG3 : (tableThreeG a b).coeff (-((a : ℤ) ^ 2)) = g0 := by
    have h := tableThreeG_coeff_neg_min_sq ha hb (by omega)
    rw [show (min a b : ℤ) = (a : ℤ) by exact_mod_cast min_eq_left hlt.le] at h
    rw [h]; simp only [g0, hlt, true_and]
  have heq_b : -((a : ℤ) ^ 2) = (b : ℤ) * ((a : ℤ) + b) - (m : ℤ) := by
    simp only [m]; push_cast; ring
  have heq_c : -((a : ℤ) ^ 2) = ((a + b : ℕ) : ℤ) * (b : ℤ) - (m : ℤ) := by
    simp only [m]; push_cast; ring
  have hlt_a : (a : ℤ) * ((a : ℤ) + b) - (m : ℤ) < -((a : ℤ) ^ 2) := by
    simp only [m]; push_cast; nlinarith
  have hpar_neg : if neg then Odd (a + b) else Even (a + b) := by
    rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
    · exact absurd ⟨hae, hbe⟩ hpar
    · have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.1) hae
      have hdec : neg = true := decide_eq_true hno
      rw [hdec, ite_eq_left rfl]; exact hae.add_odd hbo
    · have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.2) hbe
      have hdec : neg = true := decide_eq_true hno
      rw [hdec, ite_eq_left rfl]; exact hao.add_even hbe
    · have hno : ¬ ¬ (Odd a ∧ Odd b) := not_not.mpr ⟨hao, hbo⟩
      have hdec : neg = false := decide_eq_false hno
      rw [hdec, ite_eq_right Bool.false_ne_true]; exact hao.add_odd hbo
  have hcb := delta_swap_coeff neg (m := m) (d := b) ha hb hm hb
  rw [← heq_b] at hcb
  have hcc := delta_direct_coeff_of_lt neg (m := m) ha hlt hm hpar_neg
  rw [← heq_c] at hcc
  have hzero_a := laurent_coeff_eq_zero_of_degree_lt
    ((delta_swap_degree_le neg (m := m) (d := a) ha hb).trans_lt (WithBot.coe_lt_coe.mpr hlt_a))
  have hm_eq : (m : ℚ) = (a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2 := by simp only [m]; push_cast; rfl
  rw [show tableOneG a b m = tableThreeG a b + (tableOneG a b m - tableThreeG a b) by ring,
    laurent_coeff_add, hG3, tableOneG_sub_tableThreeG_eq ha hb hpar,
    laurent_coeff_add, laurent_coeff_sub, laurent_coeff_neg, hzero_a, neg_zero, zero_sub, hcb]
  by_cases h3 : Even a ∧ Odd b
  · rw [ite_eq_left h3, neg_one_mul, laurent_coeff_neg]
    dsimp only [σc]; rw [ite_eq_left h3, hcc, hm_eq]; ring
  · rw [ite_eq_right h3, one_mul]
    dsimp only [σc]; rw [ite_eq_right h3, hcc, hm_eq]; ring

private lemma quadForm_rat_ne_zero {a b : ℕ} (ha : 1 ≤ a) :
    ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) ≠ 0 := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  positivity

/-- Subcase 4.1.1 leading coefficient: for odd `a, b` with `1 ≤ b < a` and `m = a^2 + a*b + b^2`,
`(tableOneG a b m).coeff (-b^2) = 2b(a + b) / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case1_gt {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a) (ha_odd : Odd a)
    (hb_odd : Odd b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((b : ℤ) ^ 2)) =
      (2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hdec : decide (¬ (Odd a ∧ Odd b)) = false := decide_eq_false (not_not.mpr ⟨ha_odd, hb_odd⟩)
  rw [tableOneG_coeff_gt_formula hb hgt hpar]
  rw [hdec, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right hne]
  have hm0 := quadForm_rat_ne_zero (b := b) (by omega : 1 ≤ a)
  field_simp [hm0]; ring

/-- Subcase 4.1.2 leading coefficient: for odd `a, b` with `1 ≤ a < b` and `m = a^2 + a*b + b^2`,
`(tableOneG a b m).coeff (-a^2) = 2a^2 / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case1_lt {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) (ha_odd : Odd a)
    (hb_odd : Odd b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((a : ℤ) ^ 2)) =
      (2 * (a : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hb1 : b % 2 = 1 := Nat.odd_iff.mp hb_odd
  have hdec : decide (¬ (Odd a ∧ Odd b)) = false := decide_eq_false (not_not.mpr ⟨ha_odd, hb_odd⟩)
  rw [tableOneG_coeff_lt_formula ha hlt hpar]
  rw [hdec, ite_eq_right Bool.false_ne_true, ite_eq_right hne,
    ite_eq_right (by omega : ¬ (a % 2 = 1 ∧ b % 2 = 0))]
  have hm0 := quadForm_rat_ne_zero (b := b) ha
  field_simp [hm0]; ring

/-- Subcase 4.2.1 leading coefficient: for odd `a`, even `b` with `1 ≤ b < a` and
`m = a^2 + a*b + b^2`, `(tableOneG a b m).coeff (-b^2) = 2a^2 / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case2_gt {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a) (ha_odd : Odd a)
    (hb_even : Even b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((b : ℤ) ^ 2)) =
      (2 * (a : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.2) hb_even
  have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
  rw [tableOneG_coeff_gt_formula hb hgt hpar]
  rw [hdec, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, ha_odd.neg_one_pow,
    (ha_odd.add_even hb_even).neg_one_pow]
  have hm0 := quadForm_rat_ne_zero (b := b) (by omega : 1 ≤ a)
  field_simp [hm0]; ring

/-- Subcase 4.2.2 leading coefficient: for odd `a`, even `b` with `1 ≤ a < b` and
`m = a^2 + a*b + b^2`, `(tableOneG a b m).coeff (-a^2) = -2b(a + b) / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case2_lt {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) (ha_odd : Odd a)
    (hb_even : Even b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((a : ℤ) ^ 2)) =
      -(2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.2) hb_even
  have hne : ¬ (Even a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr ha_odd) h.1
  have h2 : a % 2 = 1 ∧ b % 2 = 0 := ⟨Nat.odd_iff.mp ha_odd, Nat.even_iff.mp hb_even⟩
  have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
  rw [tableOneG_coeff_lt_formula ha hlt hpar]
  rw [hdec, ite_eq_left rfl, ite_eq_right hne, ite_eq_left h2, hb_even.neg_one_pow]
  have hm0 := quadForm_rat_ne_zero (b := b) ha
  field_simp [hm0]; ring

/-- Subcase 4.3.1 leading coefficient: for even `a`, odd `b` with `1 ≤ b < a` and
`m = a^2 + a*b + b^2`, `(tableOneG a b m).coeff (-b^2) = 2b(a + b) / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case3_gt {a b : ℕ} (hb : 1 ≤ b) (hgt : b < a) (ha_even : Even a)
    (hb_odd : Odd b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((b : ℤ) ^ 2)) =
      (2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr hb_odd) h.2
  have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.1) ha_even
  have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
  rw [tableOneG_coeff_gt_formula hb hgt hpar]
  rw [hdec, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨ha_even, hb_odd⟩, ha_even.neg_one_pow,
    (ha_even.add_odd hb_odd).neg_one_pow]
  have hm0 := quadForm_rat_ne_zero (b := b) (by omega : 1 ≤ a)
  field_simp [hm0]; ring

/-- Subcase 4.3.2 leading coefficient: for even `a`, odd `b` with `1 ≤ a < b` and
`m = a^2 + a*b + b^2`, `(tableOneG a b m).coeff (-a^2) = 2b(a + b) / (a^2 + ab + b^2)`. -/
theorem tableOneG_coeff_case3_lt {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) (ha_even : Even a)
    (hb_odd : Odd b) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((a : ℤ) ^ 2)) =
      (2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  have hpar : ¬ (Even a ∧ Even b) := fun h ↦ (Nat.not_even_iff_odd.mpr hb_odd) h.2
  have hno : ¬ (Odd a ∧ Odd b) := fun h ↦ (Nat.not_even_iff_odd.mpr h.1) ha_even
  have ha0 : a % 2 = 0 := Nat.even_iff.mp ha_even
  have hdec : decide (¬ (Odd a ∧ Odd b)) = true := decide_eq_true hno
  rw [tableOneG_coeff_lt_formula ha hlt hpar]
  rw [hdec, ite_eq_left rfl, ite_eq_right (by omega : ¬ (a % 2 = 1 ∧ b % 2 = 0)),
    ite_eq_left ⟨ha_even, hb_odd⟩, hb_odd.neg_one_pow]
  have hm0 := quadForm_rat_ne_zero (b := b) ha
  field_simp [hm0]; ring

/-- Unified formula for the leading coefficient of `Ennola.tableOneG a b (a ^ 2 + a * b + b ^ 2)`
at degree `-(min a b)^2` across all six cases of Section 4. -/
theorem tableOneG_coeff_neg_min_sq_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).coeff (-((min a b : ℤ) ^ 2)) =
      if a % 2 = 1 ∧ b % 2 = 1 then
        if b < a then (2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2)
        else (2 * (a : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2)
      else if a % 2 = 1 ∧ b % 2 = 0 then
        if b < a then (2 * (a : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2)
        else -(2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2)
      else
        (2 * (b : ℚ) * ((a : ℚ) + b)) / ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2) := by
  rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
  · exact absurd ⟨hae, hbe⟩ hpar
  · have ha0 : a % 2 = 0 := Nat.even_iff.mp hae
    have hb1 : b % 2 = 1 := Nat.odd_iff.mp hbo
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [show (min a b : ℤ) = (a : ℤ) by exact_mod_cast min_eq_left hlt.le]
      exact tableOneG_coeff_case3_lt ha hlt hae hbo
    · rw [show (min a b : ℤ) = (b : ℤ) by exact_mod_cast min_eq_right hgt.le]
      exact tableOneG_coeff_case3_gt hb hgt hae hbo
  · have ha1 : a % 2 = 1 := Nat.odd_iff.mp hao
    have hb0 : b % 2 = 0 := Nat.even_iff.mp hbe
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb0⟩ h]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [show (min a b : ℤ) = (a : ℤ) by exact_mod_cast min_eq_left hlt.le,
        ite_eq_right_iff.mpr (by omega)]
      exact tableOneG_coeff_case2_lt ha hlt hao hbe
    · rw [show (min a b : ℤ) = (b : ℤ) by exact_mod_cast min_eq_right hgt.le,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      exact tableOneG_coeff_case2_gt hb hgt hao hbe
  · have ha1 : a % 2 = 1 := Nat.odd_iff.mp hao
    have hb1 : b % 2 = 1 := Nat.odd_iff.mp hbo
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb1⟩ h]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [show (min a b : ℤ) = (a : ℤ) by exact_mod_cast min_eq_left hlt.le,
        ite_eq_right_iff.mpr (by omega)]
      exact tableOneG_coeff_case1_lt ha hlt hao hbo
    · rw [show (min a b : ℤ) = (b : ℤ) by exact_mod_cast min_eq_right hgt.le,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      exact tableOneG_coeff_case1_gt hb hgt hao hbo

/-- Exact degree of `Ennola.tableOneG a b (a ^ 2 + a * b + b ^ 2)` for distinct positive
`a, b ≥ 1` not both even: `(tableOneG a b (a^2 + ab + b^2)).degree = -(min a b)^2`. -/
theorem tableOneG_degree_eq_neg_min_sq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    (tableOneG a b (a ^ 2 + a * b + b ^ 2)).degree =
      ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  set m := a ^ 2 + a * b + b ^ 2
  have hsub_deg : (tableOneG a b m - tableThreeG a b).degree ≤
      ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
    have h := tableOneG_sub_tableThreeG_degree_le (m := m) ha hb hpar
    have hmeq : (tableTwoM a b : ℤ) - (m : ℤ) = -((min a b : ℤ) ^ 2) := by
      have hidz : (tableTwoM a b : ℤ) + ((min a b : ℤ) ^ 2) = (m : ℤ) := by
        exact_mod_cast tableTwoM_add_min_sq a b
      linarith
    rwa [hmeq] at h
  have hle : (tableOneG a b m).degree ≤ ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
    rw [show tableOneG a b m = tableThreeG a b + (tableOneG a b m - tableThreeG a b) by ring]
    exact laurent_degree_add_le (tableThreeG_degree_le a b) hsub_deg
  refine laurent_degree_eq_of_le_of_coeff_ne_zero hle ?_
  rw [tableOneG_coeff_neg_min_sq_eq ha hb hab hpar]
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmq : (0 : ℚ) < (a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2 := by positivity
  split_ifs
  · exact (div_pos (by positivity) hmq).ne'
  · exact (div_pos (by positivity) hmq).ne'
  · exact (div_pos (by positivity) hmq).ne'
  · exact (neg_div ((a : ℚ) ^ 2 + (a : ℚ) * b + (b : ℚ) ^ 2)
      (2 * (b : ℚ) * ((a : ℚ) + b))) ▸ neg_ne_zero.mpr (div_pos (by positivity) hmq).ne'
  · exact (div_pos (by positivity) hmq).ne'

end TableOneG

/-! ### 4. Conjecture 2, Generalized Perturbation Bound, and Non-Power Corollary -/

section ConjectureTwo

/-- For natural numbers `a, b`, `a^2 + a*b + b^2` is odd if and only if `a` and `b` are not both
even. -/
theorem odd_quadForm_iff {a b : ℕ} :
    Odd (a ^ 2 + a * b + b ^ 2) ↔ ¬ (Even a ∧ Even b) := by
  rw [Nat.odd_iff, Nat.even_iff, Nat.even_iff]
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, Nat.mul_mod, sq, ha, hb]

private lemma five_le_quadForm_of_pos_ne {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    5 ≤ a ^ 2 + a * b + b ^ 2 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt <;> nlinarith

/-- Conjecture 2 (positive Table 1 cases): for `1 ≤ a`, `1 ≤ b`, `a ≠ b`, and `¬ (Even a ∧ Even b)`,
`m = a^2 + a*b + b^2` is odd and at least `5`, `Ennola.tableOneG a b m` has exact negative degree
`-(min a b)^2`, and `B_{a,b,m} = (tableTwoM a b + (min a b)^2 + 1) / 2 ≤ m`. -/
theorem conj2_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) :
    let m := a ^ 2 + a * b + b ^ 2
    5 ≤ m ∧ Odd m ∧
      (tableOneG a b m).degree = ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) ∧
      (tableOneG a b m).degree < (0 : ℤ) ∧
      ((tableTwoM a b : ℚ) + (min a b : ℚ) ^ 2 + 1) / 2 ≤ (m : ℚ) := by
  intro m
  have hm5 : 5 ≤ m := five_le_quadForm_of_pos_ne ha hb hab
  have hdeg := tableOneG_degree_eq_neg_min_sq ha hb hab hpar
  refine ⟨hm5, odd_quadForm_iff.mpr hpar, hdeg, ?_, ?_⟩
  · rw [hdeg, WithBot.coe_lt_coe]
    have : 1 ≤ (min a b : ℤ) := by exact_mod_cast le_min ha hb
    nlinarith
  · have hid : (tableTwoM a b : ℚ) + (min a b : ℚ) ^ 2 = (m : ℚ) := by
      exact_mod_cast tableTwoM_add_min_sq a b
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith

/-- Generalized degree and `B`-bound for all `m ≥ a^2 + a*b + b^2`: for positive distinct
`a, b ≥ 1` not both even and any `m ≥ a^2 + a*b + b^2`, `Ennola.tableOneG a b m` has exact degree
`-(min a b)^2` and satisfies `(tableTwoM a b + (min a b)^2 + 1) / 2 ≤ m`. -/
theorem tableOneG_degree_eq_of_ge {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) (hle : a ^ 2 + a * b + b ^ 2 ≤ m) :
    (tableOneG a b m).degree = ((-((min a b : ℤ) ^ 2) : ℤ) : WithBot ℤ) ∧
      ((tableTwoM a b : ℚ) + (min a b : ℚ) ^ 2 + 1) / 2 ≤ (m : ℚ) := by
  have hB : ((tableTwoM a b : ℚ) + (min a b : ℚ) ^ 2 + 1) / 2 ≤ (m : ℚ) := by
    have hid : (tableTwoM a b : ℚ) + (min a b : ℚ) ^ 2 = ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast tableTwoM_add_min_sq a b
    have hm_ge : ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hle
    have hq1 : (1 : ℚ) ≤ ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast (by nlinarith : 1 ≤ a ^ 2 + a * b + b ^ 2)
    linarith
  refine ⟨?_, hB⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact tableOneG_degree_eq_neg_min_sq ha hb hab hpar
  · rw [show tableOneG a b m = tableThreeG a b + (tableOneG a b m - tableThreeG a b) by ring]
    refine laurent_degree_add_eq_left_of_lt (tableThreeG_degree_eq ha hb hab) ?_
    have hidz : (tableTwoM a b : ℤ) + ((min a b : ℤ) ^ 2) = ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast tableTwoM_add_min_sq a b
    have hltz : (tableTwoM a b : ℤ) - (m : ℤ) < -((min a b : ℤ) ^ 2) := by
      have : ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast hlt
      linarith
    exact (tableOneG_sub_tableThreeG_degree_le ha hb hpar).trans_lt (WithBot.coe_lt_coe.mpr hltz)

/-- Non-power obstruction in `K` for positive distinct Table 1 pairs `(a, b)` and any odd
`m ≥ a^2 + a*b + b^2`: combining `Ennola.prop1` with `Ennola.tableOneG_degree_eq_of_ge`, for all
sufficiently large `l` the unit `(-1)^(a+b) * ε^a * (ε - 1)^b` is not an `m`-th power in `K`. -/
theorem not_isPow_field_of_pos_ne {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) (hm : Odd m) (hle : a ^ 2 + a * b + b ^ 2 ≤ m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ x : K, x ^ m =
            ((((-1 : (𝓞 K)ˣ) ^ ((a : ℤ) + b) * ennolaUnit ε hε ^ (a : ℤ) *
              ennolaUnitSubOne ε hε ^ (b : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  obtain ⟨hdeg, hB⟩ := tableOneG_degree_eq_of_ge ha hb hab hpar hle
  have hm3 : 3 ≤ m := by have := five_le_quadForm_of_pos_ne ha hb hab; omega
  have hN : 1 ≤ min a b ^ 2 := by have : 1 ≤ min a b := le_min ha hb; nlinarith
  have hdeg' : (aeval ![laurentRm (a : ℤ) (b : ℤ) (m : ℤ),
      laurentRm (-(a : ℤ)) (-(b : ℤ)) (m : ℤ)] (tableOneF a b)).degree =
      ((-(min a b ^ 2 : ℕ) : ℤ) : WithBot ℤ) := by
    rw [← tableOneG_def, hdeg]; push_cast; rfl
  have hB' : ((tableTwoM a b : ℚ) + ((min a b ^ 2 : ℕ) : ℚ) + 1) / 2 ≤ (m : ℚ) := by
    simpa [Nat.cast_pow] using hB
  exact prop1 a b ha hb m hm3 hm (min a b ^ 2) hN hdeg' hB'

/-- Non-power obstruction in `(𝓞 K)ˣ` for positive distinct Table 1 pairs `(a, b)` and any odd
`m ≥ a^2 + a*b + b^2`: for all sufficiently large `l`, the unit `(-1)^(a+b) * ε^a * (ε - 1)^b` is
not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_of_pos_ne {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hpar : ¬ (Even a ∧ Even b)) (hm : Odd m) (hle : a ^ 2 + a * b + b ^ 2 ≤ m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ b := by
  obtain ⟨L₀, hL₀, hfield⟩ := not_isPow_field_of_pos_ne ha hb hab hpar hm hle
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hfield l hl hfin ε hε ⟨((η : 𝓞 K) : K), ?_⟩⟩
  have hpow : (-1 : (𝓞 K)ˣ) ^ ((a : ℤ) + b) * ennolaUnit ε hε ^ (a : ℤ) *
      ennolaUnitSubOne ε hε ^ (b : ℤ) =
      (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a * ennolaUnitSubOne ε hε ^ b := by
    rw [show ((a : ℤ) + (b : ℤ)) = ((a + b : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast, zpow_natCast]
  rw [hpow, ← hη]; norm_cast

end ConjectureTwo

end Ennola

end Papers.arxiv_2410_21158
