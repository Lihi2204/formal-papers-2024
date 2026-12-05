module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.SymbolicField

/-!
# Two-Term Split and Extended-GCD Key Transformation Reduction

This module formalizes Sections 3.2 and 3.3 of *A Fast Algorithm for Denumerants with Three
Variables* (`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.reduce_two_term_split`: Section 3.2 reduction
  writing the weighted three-variable denumerant as `T(a) + T(b)` with `s = n / c + 1`.
- `Papers.arxiv_2406_18955.exists_nonzero_bezout`,
  `Papers.arxiv_2406_18955.exists_nonzero_bezout_gcd`: nonzero integer Bézout coefficients
  `u * a + v * b = 1` (and `a * u + b * v = gcd(a, b)`).
- `underlinedConstTerm_reduce_to_one`: Section 3.3 reduction, applying the key transformation
  with multiplier `v ≠ 0` to reduce a
  term of type `(①; a, b, c)` to `(①; a, 1, c * v)`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.2: `reduce_two_term_split`.
  - Section 3.2: `exists_nonzero_bezout`, `exists_nonzero_bezout_gcd`.
  - Section 3.3: `underlinedConstTerm_reduce_to_one`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped RatFunc

namespace Papers.arxiv_2406_18955

section TwoTermAndKeyReduction

/-- Section 3.2 reduction: splitting the weighted three-variable
denumerant into two terms `T(a) + T(b)` using `s = n / c + 1`. -/
theorem reduce_two_term_split {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop : Set.Pairwise (Set.univ : Set (Fin 3))
      (fun i j ↦ IsCoprime
        (1 - Polynomial.C (zPow χ (basisVec i)) * Polynomial.X ^ (![a, b, c] i))
        (1 - Polynomial.C (zPow χ (basisVec j)) * Polynomial.X ^ (![a, b, c] j))))
    (n : ℕ) :
    let s : ℕ := n / c + 1
    let z₁ := zPow χ (basisVec 0)
    let z₂ := zPow χ (basisVec 1)
    let z₃ := zPow χ (basisVec 2)
    let N : K⟮X⟯ := (RatFunc.X : K⟮X⟯) ^ (-(n : ℤ)) -
      (RatFunc.X : K⟮X⟯) ^ ((s * c : ℤ) - n) * RatFunc.C (z₃ ^ s)
    let Ta := RatFunc.underlinedConstTerm a z₁
      (N / ((1 - RatFunc.C z₂ * RatFunc.X ^ b) * (1 - RatFunc.C z₃ * RatFunc.X ^ c)))
    let Tb := RatFunc.underlinedConstTerm b z₂
      (N / ((1 - RatFunc.C z₁ * RatFunc.X ^ a) * (1 - RatFunc.C z₃ * RatFunc.X ^ c)))
    ∑ x ∈ (Nat.finite_coinRepSet
        (fun i : Fin 3 ↦ (by fin_cases i <;> assumption : 0 < ![a, b, c] i))
        (n : ℤ)).toFinset,
        ∏ i : Fin 3, (zPow χ (basisVec i)) ^ x i = Ta + Tb := by
  intro s z₁ z₂ z₃ N Ta Tb
  have ha3 : ∀ i : Fin 3, 0 < ![a, b, c] i := fun i ↦ by fin_cases i <;> assumption
  have hz3 : ∀ i : Fin 3, zPow χ (basisVec i) ≠ 0 := fun i ↦ zPow_ne_zero χ (basisVec i)
  have hsplit := weightedDenumerant_eq_sum_three_underlined ha3 hz3 hcop n
  dsimp only at hsplit
  rw [hsplit, Fin.sum_univ_three]
  let D₀ : K[X] := 1 - Polynomial.C z₁ * Polynomial.X ^ a
  let D₁ : K[X] := 1 - Polynomial.C z₂ * Polynomial.X ^ b
  let D₂ : K[X] := 1 - Polynomial.C z₃ * Polynomial.X ^ c
  let E : K⟮X⟯ := (algebraMap K[X] K⟮X⟯ 1) /
    (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) *
      (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂))
  have hE_eq : (algebraMap K[X] K⟮X⟯ 1) /
      (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) *
        ∏ i : Fin 3, algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ (basisVec i)) *
          Polynomial.X ^ (![a, b, c] i))) = E := by
    simp only [Fin.prod_univ_three]
    rfl
  simp_rw [hE_eq]
  have hD₀_ne : D₀ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
    have h1 : (1 : K[X]).natDegree < (Polynomial.C z₁ * Polynomial.X ^ a).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow a z₁ (hz3 0)]
      exact ha
    rw [show D₀ = 1 - Polynomial.C z₁ * Polynomial.X ^ a from rfl, sub_eq_add_neg,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow a z₁ (hz3 0)]
    exact ha)
  have hD₁_ne : D₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
    have h1 : (1 : K[X]).natDegree < (Polynomial.C z₂ * Polynomial.X ^ b).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow b z₂ (hz3 1)]
      exact hb
    rw [show D₁ = 1 - Polynomial.C z₂ * Polynomial.X ^ b from rfl, sub_eq_add_neg,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow b z₂ (hz3 1)]
    exact hb)
  have hD₂_ne : D₂ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
    have h1 : (1 : K[X]).natDegree < (Polynomial.C z₃ * Polynomial.X ^ c).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow c z₃ (hz3 2)]
      exact hc
    rw [show D₂ = 1 - Polynomial.C z₃ * Polynomial.X ^ c from rfl, sub_eq_add_neg,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow c z₃ (hz3 2)]
    exact hc)
  have hD₀_rf : algebraMap K[X] K⟮X⟯ D₀ ≠ 0 := RatFunc.algebraMap_ne_zero hD₀_ne
  have hD₁_rf : algebraMap K[X] K⟮X⟯ D₁ ≠ 0 := RatFunc.algebraMap_ne_zero hD₁_ne
  have hD₂_rf : algebraMap K[X] K⟮X⟯ D₂ ≠ 0 := RatFunc.algebraMap_ne_zero hD₂_ne
  have hXn_rf : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
  have hsc_pos : 0 < s * c - n := by
    have hlt : n < (n / c + 1) * c := by
      have := Nat.mod_lt n hc
      have := Nat.div_add_mod n c
      nlinarith
    dsimp [s]
    omega
  have hsc_le : s * c - n ≤ c := by
    have hle : (n / c + 1) * c ≤ n + c := by
      rw [add_mul, one_mul, mul_comm (n / c) c]
      exact Nat.add_le_add_right (by simpa [mul_comm] using Nat.div_mul_le_self n c) c
    dsimp [s]
    omega
  let m := s * c - n
  have hm_pos : 0 < m := hsc_pos
  have hm_lt : m < a + b + c := by omega
  let numM : K[X] := Polynomial.C (z₃ ^ s) * Polynomial.X ^ m
  have hterm2_mod : RatFunc.underlinedConstTerm c z₃ (E * algebraMap K[X] K⟮X⟯ D₂) =
      RatFunc.underlinedConstTerm c z₃
        (algebraMap K[X] K⟮X⟯ numM / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁)) := by
    let V := Polynomial.X ^ n * (D₀ * D₁)
    have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
      (mul_ne_zero hD₀_ne hD₁_ne)
    have hcopV : IsCoprime V D₂ := by
      refine IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow n hc z₃)
        (IsCoprime.mul_left ?_ ?_)
      · exact hcop (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
      · exact hcop (Set.mem_univ 1) (Set.mem_univ 2) (by decide)
    have hF1 : E * algebraMap K[X] K⟮X⟯ D₂ =
        algebraMap K[X] K⟮X⟯ 1 / algebraMap K[X] K⟮X⟯ V := by
      dsimp [E, V]
      rw [map_mul, map_mul, map_one]
      field_simp [hXn_rf, hD₀_rf, hD₁_rf, hD₂_rf]
    have hF2 : algebraMap K[X] K⟮X⟯ numM / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁) =
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n * numM) / algebraMap K[X] K⟮X⟯ V := by
      dsimp only [V]
      rw [map_mul (algebraMap K[X] K⟮X⟯) (Polynomial.X ^ n) numM,
        map_mul (algebraMap K[X] K⟮X⟯) (Polynomial.X ^ n) (D₀ * D₁),
        map_mul (algebraMap K[X] K⟮X⟯) D₀ D₁, mul_div_mul_left _ _ hXn_rf]
    have hdvd_sub : D₂ ∣ (1 : K[X]) - Polynomial.X ^ n * numM := by
      have hmn : n + m = s * c := by omega
      have hexp : Polynomial.X ^ n * numM = Polynomial.C (z₃ ^ s) * Polynomial.X ^ (s * c) := by
        dsimp [numM]
        rw [← mul_assoc, mul_comm (Polynomial.X ^ n), mul_assoc, ← pow_add, hmn]
      rw [hexp]
      refine ⟨∑ j ∈ Finset.range s, (Polynomial.C z₃ * Polynomial.X ^ c) ^ j, ?_⟩
      have hgeom := mul_neg_geom_sum (Polynomial.C z₃ * Polynomial.X ^ c) s
      rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm c s] at hgeom
      exact hgeom.symm
    exact RatFunc.underlinedConstTerm_eq_of_sub_dvd hc (hz3 2) hV_ne hF1 hF2 hcopV hdvd_sub
  have hflip :
      RatFunc.underlinedConstTerm c z₃
          (algebraMap K[X] K⟮X⟯ numM / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁)) =
        RatFunc.underlinedConstTerm a z₁
          ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)) +
        RatFunc.underlinedConstTerm b z₂
          ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂)) := by
    have hnum0 : numM.eval 0 = 0 := by
      dsimp [numM]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hm_pos.ne',
        mul_zero]
    have hnum_deg : numM = 0 ∨ numM.natDegree < ∑ i : Fin 3, ![a, b, c] i := by
      right
      rw [Fin.sum_univ_three]
      dsimp [numM]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt hm_lt
    have hneg := RatFunc.underlinedConstTerm_eq_neg_sum_of_proper
      (Finset.univ : Finset (Fin 3)) (i₀ := (2 : Fin 3)) (Finset.mem_univ 2)
      ![a, b, c] (fun i _ ↦ ha3 i) (fun i ↦ zPow χ (basisVec i)) (fun i _ ↦ hz3 i)
      (by simpa using hcop) hnum0 hnum_deg
    dsimp only at hneg
    have hprod_eq : (∏ i : Fin 3, algebraMap K[X] K⟮X⟯
        (1 - Polynomial.C (zPow χ (basisVec i)) * Polynomial.X ^ ![a, b, c] i)) =
        algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂ := by
      rw [Fin.prod_univ_three]; rfl
    have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    have h0_eq : (algebraMap K[X] K⟮X⟯ numM /
        (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)) *
        algebraMap K[X] K⟮X⟯ D₂ =
        algebraMap K[X] K⟮X⟯ numM / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁) := by
      field_simp [hD₀_rf, hD₁_rf, hD₂_rf]
    have h1_eq : (-(algebraMap K[X] K⟮X⟯ numM /
        (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂))) *
        algebraMap K[X] K⟮X⟯ D₀ =
        (-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂) := by
      field_simp [hD₀_rf, hD₁_rf, hD₂_rf]
    have h2_eq : (-(algebraMap K[X] K⟮X⟯ numM /
        (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂))) *
        algebraMap K[X] K⟮X⟯ D₁ =
        (-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂) := by
      field_simp [hD₀_rf, hD₁_rf, hD₂_rf]
    rw [hprod_eq] at hneg
    change RatFunc.underlinedConstTerm c z₃ ((algebraMap K[X] K⟮X⟯ numM /
        (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)) *
        algebraMap K[X] K⟮X⟯ D₂) = _ at hneg
    rw [h0_eq, he2, Finset.sum_insert (by decide), Finset.sum_singleton] at hneg
    change RatFunc.underlinedConstTerm c z₃
        (algebraMap K[X] K⟮X⟯ numM / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁)) =
      RatFunc.underlinedConstTerm a z₁
        ((-(algebraMap K[X] K⟮X⟯ numM /
          (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂))) *
          algebraMap K[X] K⟮X⟯ D₀) +
      RatFunc.underlinedConstTerm b z₂
        ((-(algebraMap K[X] K⟮X⟯ numM /
          (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂))) *
          algebraMap K[X] K⟮X⟯ D₁) at hneg
    rw [h1_eq, h2_eq] at hneg
    exact hneg
  have hE0_denom : IsCoprime (E * algebraMap K[X] K⟮X⟯ D₀).denom D₀ := by
    have heq : E * algebraMap K[X] K⟮X⟯ D₀ = algebraMap K[X] K⟮X⟯ 1 /
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n * (D₁ * D₂)) := by
      dsimp [E]; rw [map_mul, map_mul]; field_simp [hXn_rf, hD₀_rf, hD₁_rf, hD₂_rf]
    have hV : IsCoprime (Polynomial.X ^ n * (D₁ * D₂)) D₀ :=
      IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow n ha z₁)
        (IsCoprime.mul_left (hcop (Set.mem_univ 1) (Set.mem_univ 0) (by decide))
          (hcop (Set.mem_univ 2) (Set.mem_univ 0) (by decide)))
    have hdvd : (E * algebraMap K[X] K⟮X⟯ D₀).denom ∣ Polynomial.X ^ n * (D₁ * D₂) := by
      rw [heq]; exact RatFunc.denom_div_dvd _ _
    rcases hV with ⟨S, T, hST⟩
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨S * Q, T, ?_⟩
    rw [hQ] at hST
    linear_combination hST
  have hE1_denom : IsCoprime (E * algebraMap K[X] K⟮X⟯ D₁).denom D₁ := by
    have heq : E * algebraMap K[X] K⟮X⟯ D₁ = algebraMap K[X] K⟮X⟯ 1 /
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n * (D₀ * D₂)) := by
      dsimp [E]; rw [map_mul, map_mul]; field_simp [hXn_rf, hD₀_rf, hD₁_rf, hD₂_rf]
    have hV : IsCoprime (Polynomial.X ^ n * (D₀ * D₂)) D₁ :=
      IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow n hb z₂)
        (IsCoprime.mul_left (hcop (Set.mem_univ 0) (Set.mem_univ 1) (by decide))
          (hcop (Set.mem_univ 2) (Set.mem_univ 1) (by decide)))
    have hdvd : (E * algebraMap K[X] K⟮X⟯ D₁).denom ∣ Polynomial.X ^ n * (D₀ * D₂) := by
      rw [heq]; exact RatFunc.denom_div_dvd _ _
    rcases hV with ⟨S, T, hST⟩
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨S * Q, T, ?_⟩
    rw [hQ] at hST
    linear_combination hST
  have hM0_denom : IsCoprime
      ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)).denom
      D₀ := by
    have heq : (-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂) =
        algebraMap K[X] K⟮X⟯ (-numM) / algebraMap K[X] K⟮X⟯ (D₁ * D₂) := by
      rw [map_neg (algebraMap K[X] K⟮X⟯) numM, map_mul (algebraMap K[X] K⟮X⟯) D₁ D₂]
    have hV : IsCoprime (D₁ * D₂) D₀ := IsCoprime.mul_left
      (hcop (Set.mem_univ 1) (Set.mem_univ 0) (by decide))
      (hcop (Set.mem_univ 2) (Set.mem_univ 0) (by decide))
    rw [heq]
    rcases hV with ⟨S, T, hST⟩
    rcases RatFunc.denom_div_dvd (-numM) (D₁ * D₂) with ⟨Q, hQ⟩
    refine ⟨S * Q, T, ?_⟩
    rw [hQ] at hST
    linear_combination hST
  have hM1_denom : IsCoprime
      ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂)).denom
      D₁ := by
    have heq : (-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂) =
        algebraMap K[X] K⟮X⟯ (-numM) / algebraMap K[X] K⟮X⟯ (D₀ * D₂) := by
      rw [map_neg (algebraMap K[X] K⟮X⟯) numM, map_mul (algebraMap K[X] K⟮X⟯) D₀ D₂]
    have hV : IsCoprime (D₀ * D₂) D₁ := IsCoprime.mul_left
      (hcop (Set.mem_univ 0) (Set.mem_univ 1) (by decide))
      (hcop (Set.mem_univ 2) (Set.mem_univ 1) (by decide))
    rw [heq]
    rcases hV with ⟨S, T, hST⟩
    rcases RatFunc.denom_div_dvd (-numM) (D₀ * D₂) with ⟨Q, hQ⟩
    refine ⟨S * Q, T, ?_⟩
    rw [hQ] at hST
    linear_combination hST
  have hN_eq : N = (algebraMap K[X] K⟮X⟯ 1) / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) -
      algebraMap K[X] K⟮X⟯ numM := by
    have hsc_m : ((s * c : ℤ) - (n : ℤ)) = (m : ℤ) := by omega
    dsimp only [N, numM]
    simp only [map_one, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hsc_m,
      zpow_neg, zpow_natCast, ← one_div]
    ring
  have hTa_eq : E * algebraMap K[X] K⟮X⟯ D₀ +
      ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)) =
      N / ((1 - RatFunc.C z₂ * RatFunc.X ^ b) * (1 - RatFunc.C z₃ * RatFunc.X ^ c)) := by
    have hD1_rf' : (algebraMap K[X] K⟮X⟯ D₁) = 1 - RatFunc.C z₂ * RatFunc.X ^ b := by
      simp [D₁]
    have hD2_rf' : (algebraMap K[X] K⟮X⟯ D₂) = 1 - RatFunc.C z₃ * RatFunc.X ^ c := by
      simp [D₂]
    rw [← hD1_rf', ← hD2_rf', hN_eq]
    dsimp [E]
    field_simp [hXn_rf, hD₀_rf, hD₁_rf, hD₂_rf]
    ring
  have hTb_eq : E * algebraMap K[X] K⟮X⟯ D₁ +
      ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂)) =
      N / ((1 - RatFunc.C z₁ * RatFunc.X ^ a) * (1 - RatFunc.C z₃ * RatFunc.X ^ c)) := by
    have hD0_rf' : (algebraMap K[X] K⟮X⟯ D₀) = 1 - RatFunc.C z₁ * RatFunc.X ^ a := by
      simp [D₀]
    have hD2_rf' : (algebraMap K[X] K⟮X⟯ D₂) = 1 - RatFunc.C z₃ * RatFunc.X ^ c := by
      simp [D₂]
    rw [← hD0_rf', ← hD2_rf', hN_eq]
    dsimp [E]
    field_simp [hXn_rf, hD₀_rf, hD₁_rf, hD₂_rf]
    ring
  change RatFunc.underlinedConstTerm a z₁ (E * algebraMap K[X] K⟮X⟯ D₀) +
      RatFunc.underlinedConstTerm b z₂ (E * algebraMap K[X] K⟮X⟯ D₁) +
      RatFunc.underlinedConstTerm c z₃ (E * algebraMap K[X] K⟮X⟯ D₂) = Ta + Tb
  have hTa' : Ta = RatFunc.underlinedConstTerm a z₁ (E * algebraMap K[X] K⟮X⟯ D₀) +
      RatFunc.underlinedConstTerm a z₁
        ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₁ * algebraMap K[X] K⟮X⟯ D₂)) := by
    dsimp only [Ta]
    rw [← hTa_eq]
    exact RatFunc.underlinedConstTerm_add ha (hz3 0) hE0_denom hM0_denom
  have hTb' : Tb = RatFunc.underlinedConstTerm b z₂ (E * algebraMap K[X] K⟮X⟯ D₁) +
      RatFunc.underlinedConstTerm b z₂
        ((-algebraMap K[X] K⟮X⟯ numM) / (algebraMap K[X] K⟮X⟯ D₀ * algebraMap K[X] K⟮X⟯ D₂)) := by
    dsimp only [Tb]
    rw [← hTb_eq]
    exact RatFunc.underlinedConstTerm_add hb (hz3 1) hE1_denom hM1_denom
  rw [hterm2_mod, hflip, hTa', hTb']
  dsimp only [z₁, z₂]
  ring

/-- Existence of nonzero integer Bézout coefficients `u * a + v * b = 1` whenever
`Nat.Coprime a b` and `0 < a`, `0 < b`. -/
theorem exists_nonzero_bezout {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u * (a : ℤ) + v * (b : ℤ) = 1 := by
  let u₀ : ℤ := Nat.gcdA a b
  let v₀ : ℤ := Nat.gcdB a b
  have hbez : u₀ * (a : ℤ) + v₀ * (b : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at h
    linear_combination -h
  let cand (k : ℤ) : ℤ × ℤ := (u₀ + k * (b : ℤ), v₀ - k * (a : ℤ))
  have hsum : ∀ k : ℤ, (cand k).1 * (a : ℤ) + (cand k).2 * (b : ℤ) = 1 := fun k ↦ by
    dsimp [cand]; linear_combination hbez
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hb0 : (b : ℤ) ≠ 0 := by omega
  by_cases h0 : (cand 0).1 ≠ 0 ∧ (cand 0).2 ≠ 0
  · exact ⟨(cand 0).1, (cand 0).2, h0.1, h0.2, hsum 0⟩
  · by_cases h1 : (cand 1).1 ≠ 0 ∧ (cand 1).2 ≠ 0
    · exact ⟨(cand 1).1, (cand 1).2, h1.1, h1.2, hsum 1⟩
    · refine ⟨(cand 2).1, (cand 2).2, ?_, ?_, hsum 2⟩
      · intro h2u
        have hu_ne : (cand 0).1 ≠ (cand 1).1 := by dsimp [cand]; omega
        have h1u : (cand 1).1 ≠ 0 := by dsimp [cand] at h2u ⊢; omega
        have h0u : (cand 0).1 ≠ 0 := by dsimp [cand] at h2u ⊢; omega
        have h0v : (cand 0).2 = 0 := by tauto
        have h1v : (cand 1).2 = 0 := by tauto
        dsimp [cand] at h0v h1v
        omega
      · intro h2v
        have h0v : (cand 0).2 ≠ 0 := by dsimp [cand] at h2v ⊢; omega
        have h1v : (cand 1).2 ≠ 0 := by dsimp [cand] at h2v ⊢; omega
        have h0u : (cand 0).1 = 0 := by tauto
        have h1u : (cand 1).1 = 0 := by tauto
        dsimp [cand] at h0u h1u
        omega

/-- Equation `\label{e-uv}` (`main.tex` line 319): for any positive `a, b` with `g₃ = Nat.gcd a b`,
there exist nonzero integers `u, v ≠ 0` such that `a * u + b * v = g₃` and
`u * (a / g₃) + v * (b / g₃) = 1`. -/
theorem exists_nonzero_bezout_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let g₃ := Nat.gcd a b
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧
      (a : ℤ) * u + (b : ℤ) * v = (g₃ : ℤ) ∧
      u * ((a / g₃ : ℕ) : ℤ) + v * ((b / g₃ : ℕ) : ℤ) = 1 := by
  intro g₃
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hga : g₃ ∣ a := Nat.gcd_dvd_left a b
  have hgb : g₃ ∣ b := Nat.gcd_dvd_right a b
  have ha' : 0 < a / g₃ := Nat.div_pos (Nat.le_of_dvd ha hga) hg₃
  have hb' : 0 < b / g₃ := Nat.div_pos (Nat.le_of_dvd hb hgb) hg₃
  have hcop : Nat.Coprime (a / g₃) (b / g₃) := by
    dsimp [g₃]; rw [Nat.Coprime, Nat.gcd_div hga hgb, Nat.div_self hg₃]
  obtain ⟨u, v, hu, hv, huv⟩ := exists_nonzero_bezout ha' hb' hcop
  refine ⟨u, v, hu, hv, ?_, huv⟩
  have ha_eq : ((a / g₃ : ℕ) : ℤ) * (g₃ : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_mul_cancel hga
  have hb_eq : ((b / g₃ : ℕ) : ℤ) * (g₃ : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_mul_cancel hgb
  calc
    (a : ℤ) * u + (b : ℤ) * v
        = (u * ((a / g₃ : ℕ) : ℤ) + v * ((b / g₃ : ℕ) : ℤ)) * (g₃ : ℤ) := by
          rw [← ha_eq, ← hb_eq]; ring
    _ = (g₃ : ℤ) := by rw [huv, one_mul]

private lemma one_sub_C_mul_zpow_X_eq_div {K : Type*} [Field K] (z : K) (k : ℤ) :
    1 - RatFunc.C z * (RatFunc.X : K⟮X⟯) ^ k =
      algebraMap K[X] K⟮X⟯ (Polynomial.X ^ (-k).toNat - Polynomial.C z * Polynomial.X ^ k.toNat) /
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ (-k).toNat) := by
  have hk : (k.toNat : ℤ) - ((-k).toNat : ℤ) = k := by omega
  have hX : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
  have hXpow : (RatFunc.X : K⟮X⟯) ^ (-k).toNat ≠ 0 := pow_ne_zero _ hX
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [eq_div_iff hXpow, sub_mul, one_mul, mul_assoc,
    ← zpow_natCast (RatFunc.X : K⟮X⟯) k.toNat,
    ← zpow_natCast (RatFunc.X : K⟮X⟯) (-k).toNat, ← zpow_add₀ hX]
  congr 3
  omega

private lemma isCoprime_binFactor_one_sub {K : Type*} [Field K] {a : ℕ}
    {w z : K} (hz : z ≠ 0) (k : ℤ) (hne : w ^ k ≠ z ^ a) :
    IsCoprime (Polynomial.X ^ (-k).toNat - Polynomial.C z * Polynomial.X ^ k.toNat)
      (1 - Polynomial.C w * Polynomial.X ^ a) := by
  by_cases hk : 0 ≤ k
  · have hk0 : (-k).toNat = 0 := by omega
    rw [hk0, pow_zero]
    refine Polynomial.isCoprime_one_sub_C_mul_X_pow ?_
    intro h
    apply hne
    have hkn : (k.toNat : ℤ) = k := by omega
    rw [← hkn, zpow_natCast, h]
  · push Not at hk
    have hk0 : k.toNat = 0 := by omega
    rw [hk0, pow_zero, mul_one]
    have hfac : Polynomial.X ^ (-k).toNat - Polynomial.C z =
        -Polynomial.C z * (1 - Polynomial.C z⁻¹ * Polynomial.X ^ (-k).toNat) := by
      rw [mul_sub, mul_one, neg_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
      ring
    rw [hfac]
    have hunit : IsUnit (-Polynomial.C z) := (Polynomial.isUnit_C.mpr hz.isUnit).neg
    rcases hunit with ⟨u, hu⟩
    refine IsCoprime.mul_left ⟨(u⁻¹ : K[X]ˣ), 0, by rw [← hu]; simp⟩ ?_
    refine Polynomial.isCoprime_one_sub_C_mul_X_pow ?_
    intro h
    apply hne
    have hkn : ((-k).toNat : ℤ) = -k := by omega
    have hw_inv : (w ^ (-k).toNat)⁻¹ = w ^ k := by
      rw [← zpow_natCast, hkn, zpow_neg, inv_inv]
    have hz_inv : ((z⁻¹) ^ a)⁻¹ = z ^ a := by rw [inv_pow, inv_inv]
    rw [← hw_inv, ← h, hz_inv]

private lemma binFactor_ne_zero {K : Type*} [Field K] {z : K} (hz : z ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    Polynomial.X ^ (-k).toNat - Polynomial.C z * Polynomial.X ^ k.toNat ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  by_cases hk0 : 0 ≤ k
  · have hpos : (0 : ℕ) ≠ k.toNat := by omega
    have hneg : (-k).toNat = 0 := by omega
    simp [hpos, hneg] at hc
  · have hpos : k.toNat = 0 := by omega
    have hneg : (0 : ℕ) ≠ (-k).toNat := by omega
    simp only [hpos, hneg, ↓reduceIte, zero_sub, neg_eq_zero] at hc
    exact hz hc

/-- Section 3.3 reduction: using `u * a + v * b = 1` and the key
transformation with multiplier `v ≠ 0`, reduce `CT_λ (λ^{r₁} z^{m₁} - λ^{r₂} z^{m₂}) /
((1 - λ^a z^{α₀})_underlined (1 - λ^b z^{β₀})(1 - λ^c z^{δ₀}))` to the `b = 1` case. -/
theorem underlinedConstTerm_reduce_to_one {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u v : ℤ} (hv : v ≠ 0) (hbez : u * (a : ℤ) + v * (b : ℤ) = 1)
    (α₀ β₀ δ₀ m₁ m₂ : Fin 3 → ℚ) (r₁ r₂ : ℤ)
    (hcop_b : zPow χ α₀ ^ b ≠ zPow χ β₀ ^ a)
    (hcop_c : zPow χ α₀ ^ c ≠ zPow χ δ₀ ^ a)
    (hcop_new_b : zPow χ ((v : ℚ)⁻¹ • α₀) ≠ zPow χ (((u : ℚ) / (v : ℚ)) • α₀ + β₀) ^ a) :
    let w : K := zPow χ ((v : ℚ)⁻¹ • α₀)
    let γ : Fin 3 → ℚ := ((u : ℚ) / (v : ℚ)) • α₀ + β₀
    let F_old : K⟮X⟯ :=
      ((RatFunc.X : K⟮X⟯) ^ r₁ * RatFunc.C (zPow χ m₁) -
        (RatFunc.X : K⟮X⟯) ^ r₂ * RatFunc.C (zPow χ m₂)) /
        ((1 - RatFunc.C (zPow χ β₀) * (RatFunc.X : K⟮X⟯) ^ b) *
          (1 - RatFunc.C (zPow χ δ₀) * (RatFunc.X : K⟮X⟯) ^ c))
    let F_new : K⟮X⟯ :=
      ((RatFunc.X : K⟮X⟯) ^ (r₁ * v) * RatFunc.C (zPow χ m₁) -
        (RatFunc.X : K⟮X⟯) ^ (r₂ * v) * RatFunc.C (zPow χ m₂)) /
        ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
          (1 - RatFunc.C (zPow χ δ₀) * (RatFunc.X : K⟮X⟯) ^ ((c : ℤ) * v)))
    RatFunc.underlinedConstTerm a (zPow χ α₀) F_old = RatFunc.underlinedConstTerm a w F_new := by
  intro w γ F_old F_new
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hw_ne : w ≠ 0 := zPow_ne_zero χ _
  have hwu : w ^ v = zPow χ α₀ := by
    dsimp [w]
    rw [← zPow_zsmul]
    congr 1
    ext i
    simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvq,
      one_mul]
  have hcop_va : Nat.Coprime v.natAbs a := by
    refine Nat.coprime_of_dvd' fun p hp hpv hpa ↦ ?_
    have hpv_int : (p : ℤ) ∣ v := Int.ofNat_dvd_left.mpr hpv
    have hpa_int : (p : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hpa
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hpa_int _) (dvd_mul_of_dvd_left hpv_int _)
    exact absurd (Int.ofNat_dvd.mp (by simpa using hp1)) hp.not_dvd_one
  have hF_old_denom : IsCoprime F_old.denom
      (1 - Polynomial.C (zPow χ α₀) * Polynomial.X ^ a) := by
    let sNat : ℕ := max (-r₁).toNat (-r₂).toNat
    let P_num : K[X] := Polynomial.X ^ (r₁ + sNat).toNat * Polynomial.C (zPow χ m₁) -
      Polynomial.X ^ (r₂ + sNat).toNat * Polynomial.C (zPow χ m₂)
    let V : K[X] := Polynomial.X ^ sNat *
      ((1 - Polynomial.C (zPow χ β₀) * Polynomial.X ^ b) *
        (1 - Polynomial.C (zPow χ δ₀) * Polynomial.X ^ c))
    have hXrf : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
    have heq_div : F_old = algebraMap K[X] K⟮X⟯ P_num / algebraMap K[X] K⟮X⟯ V := by
      dsimp [F_old, P_num, V]
      simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hs1 : ((r₁ + (sNat : ℤ)).toNat : ℤ) = r₁ + (sNat : ℤ) := by omega
      have hs2 : ((r₂ + (sNat : ℤ)).toNat : ℤ) = r₂ + (sNat : ℤ) := by omega
      have hX1 : (RatFunc.X : K⟮X⟯) ^ (r₁ + sNat).toNat =
          (RatFunc.X : K⟮X⟯) ^ r₁ * (RatFunc.X : K⟮X⟯) ^ sNat := by
        rw [← zpow_natCast, hs1, zpow_add₀ hXrf, zpow_natCast]
      have hX2 : (RatFunc.X : K⟮X⟯) ^ (r₂ + sNat).toNat =
          (RatFunc.X : K⟮X⟯) ^ r₂ * (RatFunc.X : K⟮X⟯) ^ sNat := by
        rw [← zpow_natCast, hs2, zpow_add₀ hXrf, zpow_natCast]
      rw [hX1, hX2]
      have hXsn_ne : (RatFunc.X : K⟮X⟯) ^ sNat ≠ 0 := pow_ne_zero _ hXrf
      field_simp [hXsn_ne]
    have hcop_V : IsCoprime V (1 - Polynomial.C (zPow χ α₀) * Polynomial.X ^ a) := by
      refine IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow sNat ha _)
        (IsCoprime.mul_left ?_ ?_)
      · exact (Polynomial.isCoprime_one_sub_C_mul_X_pow hcop_b.symm)
      · exact (Polynomial.isCoprime_one_sub_C_mul_X_pow hcop_c.symm)
    have hdvd : F_old.denom ∣ V := by rw [heq_div]; exact RatFunc.denom_div_dvd _ _
    rcases hcop_V with ⟨S, T, hST⟩
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨S * Q, T, ?_⟩
    rw [hQ] at hST
    linear_combination hST
  rw [← hwu] at hF_old_denom ⊢
  rw [RatFunc.underlinedConstTerm_keyTransform ha hw_ne hv hcop_va hF_old_denom]
  let D : K[X] := 1 - Polynomial.C w * Polynomial.X ^ a
  let bv : ℤ := (b : ℤ) * v
  let cv : ℤ := (c : ℤ) * v
  let m : ℕ := max (-(r₁ * v)).toNat (-(r₂ * v)).toNat
  let N_poly : K[X] := Polynomial.X ^ (r₁ * v + m).toNat * Polynomial.C (zPow χ m₁) -
    Polynomial.X ^ (r₂ * v + m).toNat * Polynomial.C (zPow χ m₂)
  let V₁_poly : K[X] :=
    Polynomial.X ^ (-bv).toNat - Polynomial.C (zPow χ β₀) * Polynomial.X ^ bv.toNat
  let V₂_poly : K[X] := 1 - Polynomial.C (zPow χ γ) * Polynomial.X
  let V₃_poly : K[X] :=
    Polynomial.X ^ (-cv).toNat - Polynomial.C (zPow χ δ₀) * Polynomial.X ^ cv.toNat
  let V_common : K[X] := Polynomial.X ^ m * (V₁_poly * V₂_poly * V₃_poly)
  let U₁ : K[X] := N_poly * Polynomial.X ^ (-bv).toNat * Polynomial.X ^ (-cv).toNat * V₂_poly
  let U₂ : K[X] := N_poly * Polynomial.X ^ (-cv).toNat * V₁_poly
  have hsub_num :
      (RatFunc.X : K⟮X⟯) ^ (r₁ * v) * RatFunc.C (zPow χ m₁) -
        (RatFunc.X : K⟮X⟯) ^ (r₂ * v) * RatFunc.C (zPow χ m₂) =
        algebraMap K[X] K⟮X⟯ N_poly / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) := by
    have hXrf : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
    have hXm_ne : (RatFunc.X : K⟮X⟯) ^ m ≠ 0 := pow_ne_zero _ hXrf
    have hs1 : ((r₁ * v + (m : ℤ)).toNat : ℤ) = r₁ * v + (m : ℤ) := by omega
    have hs2 : ((r₂ * v + (m : ℤ)).toNat : ℤ) = r₂ * v + (m : ℤ) := by omega
    have hX1 : (RatFunc.X : K⟮X⟯) ^ (r₁ * v + m).toNat =
        (RatFunc.X : K⟮X⟯) ^ (r₁ * v) * (RatFunc.X : K⟮X⟯) ^ m := by
      rw [← zpow_natCast, hs1, zpow_add₀ hXrf, zpow_natCast]
    have hX2 : (RatFunc.X : K⟮X⟯) ^ (r₂ * v + m).toNat =
        (RatFunc.X : K⟮X⟯) ^ (r₂ * v) * (RatFunc.X : K⟮X⟯) ^ m := by
      rw [← zpow_natCast, hs2, zpow_add₀ hXrf, zpow_natCast]
    dsimp [N_poly]
    simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hX1, hX2, eq_comm, div_eq_iff hXm_ne]
    ring
  have hsub_eq_rf : RatFunc.substZPow v hv F_old =
      ((RatFunc.X : K⟮X⟯) ^ (r₁ * v) * RatFunc.C (zPow χ m₁) -
        (RatFunc.X : K⟮X⟯) ^ (r₂ * v) * RatFunc.C (zPow χ m₂)) /
        ((1 - RatFunc.C (zPow χ β₀) * (RatFunc.X : K⟮X⟯) ^ bv) *
          (1 - RatFunc.C (zPow χ δ₀) * (RatFunc.X : K⟮X⟯) ^ cv)) := by
    dsimp [F_old, bv, cv]
    simp only [map_div₀, map_sub, map_mul, map_one, RatFunc.substZPow_C,
      RatFunc.substZPow_zpow_X, ← zpow_natCast]
  have hV₁_ne : V₁_poly ≠ 0 :=
    binFactor_ne_zero (zPow_ne_zero χ β₀) (mul_ne_zero (by omega) hv)
  have hV₂_ne : V₂_poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    simp [V₂_poly] at hc
  have hV₃_ne : V₃_poly ≠ 0 :=
    binFactor_ne_zero (zPow_ne_zero χ δ₀) (mul_ne_zero (by omega) hv)
  have hXm_ne : Polynomial.X ^ m ≠ (0 : K[X]) := pow_ne_zero _ Polynomial.X_ne_zero
  have hV_ne : V_common ≠ 0 :=
    mul_ne_zero hXm_ne (mul_ne_zero (mul_ne_zero hV₁_ne hV₂_ne) hV₃_ne)
  have hF_sub_rep : RatFunc.substZPow v hv F_old =
      algebraMap K[X] K⟮X⟯ U₁ / algebraMap K[X] K⟮X⟯ V_common := by
    rw [hsub_eq_rf, hsub_num, one_sub_C_mul_zpow_X_eq_div (zPow χ β₀) bv,
      one_sub_C_mul_zpow_X_eq_div (zPow χ δ₀) cv]
    have hrf1 : algebraMap K[X] K⟮X⟯ V₁_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₁_ne
    have hrf2 : algebraMap K[X] K⟮X⟯ V₂_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₂_ne
    have hrf3 : algebraMap K[X] K⟮X⟯ V₃_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₃_ne
    have hrfm : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) ≠ 0 := RatFunc.algebraMap_ne_zero hXm_ne
    have hrfb : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ (-bv).toNat) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    have hrfc : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ (-cv).toNat) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    dsimp [U₁, V_common, V₁_poly, V₃_poly] at hrf1 hrf3 ⊢
    simp only [map_mul]
    field_simp [hrf1, hrf2, hrf3, hrfm, hrfb, hrfc]
  have hF_new_rep : F_new =
      algebraMap K[X] K⟮X⟯ U₂ / algebraMap K[X] K⟮X⟯ V_common := by
    dsimp [F_new]
    rw [hsub_num, one_sub_C_mul_zpow_X_eq_div (zPow χ δ₀) cv]
    have hV2_rf : 1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯) =
        algebraMap K[X] K⟮X⟯ V₂_poly := by
      dsimp [V₂_poly]; simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hV2_rf]
    have hrf1 : algebraMap K[X] K⟮X⟯ V₁_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₁_ne
    have hrf2 : algebraMap K[X] K⟮X⟯ V₂_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₂_ne
    have hrf3 : algebraMap K[X] K⟮X⟯ V₃_poly ≠ 0 := RatFunc.algebraMap_ne_zero hV₃_ne
    have hrfm : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) ≠ 0 := RatFunc.algebraMap_ne_zero hXm_ne
    have hrfc : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ (-cv).toNat) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    dsimp [U₂, V_common, V₃_poly] at hrf3 ⊢
    simp only [map_mul]
    field_simp [hrf1, hrf2, hrf3, hrfm, hrfc]
  have hγ_eq : zPow χ γ = w ^ u * zPow χ β₀ := by
    dsimp [γ, w]
    rw [zPow_add, ← zPow_zsmul]
    congr 2
    ext i
    simp only [Pi.smul_apply, zsmul_eq_mul, div_eq_mul_inv]
    ring
  have hdvd_diff : D ∣ Polynomial.X ^ (-bv).toNat * V₂_poly - V₁_poly := by
    have hexpr : Polynomial.X ^ (-bv).toNat * V₂_poly - V₁_poly =
        Polynomial.C (zPow χ β₀) * Polynomial.X ^ bv.toNat -
          Polynomial.C (zPow χ γ) * Polynomial.X ^ ((-bv).toNat + 1) := by
      dsimp [V₁_poly, V₂_poly]
      rw [pow_succ]
      ring
    rw [hexpr]
    by_cases hu0 : 0 ≤ u
    · have hbv_eq : bv = 1 - (u.natAbs : ℤ) * (a : ℤ) := by
        have hun : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu0
        dsimp [bv]
        rw [hun]
        linarith [hbez]
      have hexp_eq : (-bv).toNat + 1 = bv.toNat + u.natAbs * a := by
        zify
        rw [hbv_eq]
        push_cast
        omega
      have hfact : Polynomial.C (zPow χ β₀) * Polynomial.X ^ bv.toNat -
          Polynomial.C (zPow χ γ) * Polynomial.X ^ ((-bv).toNat + 1) =
          Polynomial.C (zPow χ β₀) * Polynomial.X ^ bv.toNat *
            (1 - (Polynomial.C w * Polynomial.X ^ a) ^ u.natAbs) := by
        rw [hexp_eq, pow_add, mul_pow, ← Polynomial.C_pow, ← pow_mul, hγ_eq]
        have hwu_nat : w ^ u = w ^ u.natAbs := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg hu0]
        rw [hwu_nat, map_mul]
        ring
      rw [hfact]
      refine dvd_mul_of_dvd_right ?_ _
      exact ⟨∑ j ∈ Finset.range u.natAbs, (Polynomial.C w * Polynomial.X ^ a) ^ j,
        (mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) u.natAbs).symm⟩
    · push Not at hu0
      let k := (-u).natAbs
      have hk_eq : u = -(k : ℤ) := by omega
      have hbv_eq : bv = 1 + (k : ℤ) * (a : ℤ) := by
        dsimp [bv]; rw [hk_eq] at hbez; linarith
      have hbv_pos : 1 ≤ bv := by
        rw [hbv_eq]
        have hka : (0 : ℤ) ≤ (k : ℤ) * (a : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hneg_bv0 : (-bv).toNat = 0 := by omega
      have hpos_bv : bv.toNat = k * a + 1 := by
        have hbv_nat : bv = ((k * a + 1 : ℕ) : ℤ) := by push_cast; rw [hbv_eq]; ring
        rw [hbv_nat, Int.toNat_natCast]
      have hfact : Polynomial.C (zPow χ β₀) * Polynomial.X ^ bv.toNat -
          Polynomial.C (zPow χ γ) * Polynomial.X ^ ((-bv).toNat + 1) =
          -Polynomial.C (zPow χ γ) * Polynomial.X *
            (1 - (Polynomial.C w * Polynomial.X ^ a) ^ k) := by
        have hβ_eq : zPow χ β₀ = zPow χ γ * w ^ k := by
          rw [hγ_eq, hk_eq, zpow_neg, zpow_natCast]
          have hwk : w ^ k ≠ 0 := pow_ne_zero k hw_ne
          field_simp [hwk]
        rw [hneg_bv0, hpos_bv, zero_add, pow_one, pow_add, pow_one, mul_pow,
          ← Polynomial.C_pow, ← pow_mul, hβ_eq, map_mul]
        ring
      rw [hfact]
      refine dvd_mul_of_dvd_right ?_ _
      exact ⟨∑ j ∈ Finset.range k, (Polynomial.C w * Polynomial.X ^ a) ^ j,
        (mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) k).symm⟩
  have hcop_V₂ : IsCoprime V₂_poly D := by
    dsimp [V₂_poly, D]
    have hne : zPow χ γ ^ a ≠ w ^ 1 := by
      dsimp [γ, w]; rw [pow_one]; exact hcop_new_b.symm
    have hp : IsCoprime (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1)
        (1 - Polynomial.C w * Polynomial.X ^ a) :=
      Polynomial.isCoprime_one_sub_C_mul_X_pow hne
    simpa only [pow_one] using hp
  have hcop_V₁ : IsCoprime V₁_poly D := by
    have hcop_lhs : IsCoprime (Polynomial.X ^ (-bv).toNat * V₂_poly) D :=
      IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow _ ha w) hcop_V₂
    rcases hdvd_diff with ⟨Q, hQ⟩
    rcases hcop_lhs with ⟨S, T, hST⟩
    refine ⟨S, T + S * Q, ?_⟩
    have hV1 : V₁_poly = Polynomial.X ^ (-bv).toNat * V₂_poly - D * Q := by
      linear_combination -hQ
    rw [hV1]
    linear_combination hST
  have hcop_V₃ : IsCoprime V₃_poly D := by
    refine isCoprime_binFactor_one_sub (zPow_ne_zero χ δ₀) cv ?_
    intro h
    apply hcop_c
    dsimp [cv] at h
    rwa [zpow_mul', hwu, zpow_natCast] at h
  have hcop_V : IsCoprime V_common D :=
    IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow m ha w)
      (IsCoprime.mul_left (IsCoprime.mul_left hcop_V₁ hcop_V₂) hcop_V₃)
  have hdvd_U : D ∣ U₁ - U₂ := by
    dsimp [U₁, U₂]
    have hfact : N_poly * Polynomial.X ^ (-bv).toNat * Polynomial.X ^ (-cv).toNat * V₂_poly -
        N_poly * Polynomial.X ^ (-cv).toNat * V₁_poly =
        N_poly * Polynomial.X ^ (-cv).toNat * (Polynomial.X ^ (-bv).toNat * V₂_poly - V₁_poly) := by
      ring
    rw [hfact]
    exact dvd_mul_of_dvd_right hdvd_diff _
  exact RatFunc.underlinedConstTerm_eq_of_sub_dvd ha hw_ne hV_ne hF_sub_rep hF_new_rep hcop_V hdvd_U

end TwoTermAndKeyReduction

end Papers.arxiv_2406_18955
