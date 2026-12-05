module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01914.PolyCongruences
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character
import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Worked Polynomial Examples from Section 6.2

This module formalizes the two worked examples over `F[X]` in Section 6.2 of Karthick Babu,
Bera, and Sury (arXiv:2403.01914), verifying both the main theorems (Theorems 4 and 7) and the
first-principles counts:

1. **Example 1 (Theorem 4)**: `X * f + X^2 * g ≡ 2 * X + X^3 (mod X^4)` over `F[X]` has
   `(Nat.card F)^5` solutions in `(F[X] / (X^4))^2` (ambient cardinality `(Nat.card F)^8`),
   verified both via `polyLinearCongSysCount_eq` (`polyEx1_count_via_thm4`) and by explicit
   first-principles parametrization (`polyEx1_count_first_principles`).
2. **Example 2 (Theorem 7)**: for any finite field `F` with `(2 : F) ≠ 0` (in particular
   `F = 𝔽_q` for any odd prime `q`), the system
   `X₁ + (1 + X) X₂ ≡ 3X + 1 (mod X^2)`, `X₁ + X₂ ≡ -2 (mod X + 1)`
   with `(X₁, X^2) = 1`, `(X₁, X + 1) = 1`, `(X₂, X^2) = X`, `(X₂, X + 1) = 1`
   has `(2X + 1, X)` as a particular solution (`polyEx2_particular_sol`), matches every entry of
   the 6-row Ramanujan-sum table (`polyEx2_ramanujan_table`), and has `(q - 1)(q - 2)` solutions
   modulo `X^2(X + 1)`, verified both via `polyRestrictedLinearCongSysCount_eq`
   (`polyEx2_count_via_thm7`) and by first-principles case enumeration
   (`polyEx2_count_first_principles`).

All proofs use only standard Lean axioms.
-/

public section

open Polynomial Function
open scoped Polynomial

namespace Papers.arxiv_2403_01914

variable {F : Type*} [Field F]

/-! ### Helper lemmas for `X` and `X + 1` in `F[X]` -/

private theorem poly_irreducible_X : Irreducible (X : F[X]) :=
  Polynomial.irreducible_X

private theorem poly_irreducible_X_add_one : Irreducible (X + 1 : F[X]) := by
  have h : (X + 1 : F[X]) = X - C (-1 : F) := by simp [sub_neg_eq_add]
  rw [h]; exact Polynomial.irreducible_X_sub_C (-1 : F)

private theorem poly_isCoprime_X_X_add_one : IsCoprime (X : F[X]) (X + 1) :=
  ⟨-1, 1, by ring⟩

private theorem poly_X_dvd_iff (P : F[X]) : (X : F[X]) ∣ P ↔ P.eval 0 = 0 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

private theorem poly_X_add_one_dvd_iff (P : F[X]) : (X + 1 : F[X]) ∣ P ↔ P.eval (-1) = 0 := by
  have h : (X + 1 : F[X]) = X - C (-1 : F) := by simp [sub_neg_eq_add]
  rw [h, Polynomial.dvd_iff_isRoot]; rfl

private theorem poly_natDegree_X_add_one : (X + 1 : F[X]).natDegree = 1 := by
  simp

private theorem poly_X_sq_dvd_iff (P : F[X]) :
    (X ^ 2 : F[X]) ∣ P ↔ P.coeff 0 = 0 ∧ P.coeff 1 = 0 := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ d hd
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> assumption

private theorem poly_X_pow_four_dvd_iff (P : F[X]) :
    (X ^ 4 : F[X]) ∣ P ↔ ∀ i : Fin 4, P.coeff i.1 = 0 := by
  rw [Polynomial.X_pow_dvd_iff]
  exact ⟨fun h i ↦ h i.1 i.2, fun h d hd ↦ h ⟨d, hd⟩⟩

private theorem poly_polyNorm_X_pow (k : ℕ) :
    Polynomial.polyNorm ((X : F[X]) ^ k) = (Nat.card F) ^ k := by
  rw [Polynomial.polyNorm_of_ne_zero (pow_ne_zero k X_ne_zero), natDegree_X_pow]

private theorem poly_polyNorm_X_add_one :
    Polynomial.polyNorm (X + 1 : F[X]) = Nat.card F := by
  rw [Polynomial.polyNorm_of_ne_zero poly_irreducible_X_add_one.ne_zero,
    poly_natDegree_X_add_one, pow_one]

/-! ### 1. Section 6.2 Example 1: `t f(t) + t^2 g(t) ≡ 2t + t^3 (mod t^4)` -/

/-- Modulus tuple `[X ^ 4]` for Section 6.2 Example 1. -/
noncomputable def polyEx1Mod : Fin 1 → F[X] := ![X ^ 4]

/-- Definitional unfolding of `polyEx1Mod`. -/
theorem polyEx1Mod_def : polyEx1Mod (F := F) = ![X ^ 4] := by rfl

/-- Coefficient matrix `[[X, X ^ 2]]` for Section 6.2 Example 1. -/
noncomputable def polyEx1Coeff : Fin 1 → Fin 2 → F[X] := ![![X, X ^ 2]]

/-- Definitional unfolding of `polyEx1Coeff`. -/
theorem polyEx1Coeff_def : polyEx1Coeff (F := F) = ![![X, X ^ 2]] := by rfl

/-- Right-hand side `[2 * X + X ^ 3]` for Section 6.2 Example 1. -/
noncomputable def polyEx1Rhs : Fin 1 → F[X] := ![C 2 * X + X ^ 3]

/-- Definitional unfolding of `polyEx1Rhs`. -/
theorem polyEx1Rhs_def : polyEx1Rhs (F := F) = ![C 2 * X + X ^ 3] := by rfl

/-- Particular solution `(2, t)` of Section 6.2 Example 1. -/
theorem polyEx1_particular_sol :
    (fun j ↦ Ideal.Quotient.mk (Ideal.span {∏ i, polyEx1Mod (F := F) i}) (![C 2, X] j)) ∈
      polyLinearCongSysSet polyEx1Mod polyEx1Coeff polyEx1Rhs := by
  rw [mem_polyLinearCongSysSet_mk]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [polyEx1Mod_def, polyEx1Coeff_def, polyEx1Rhs_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : X * C (2 : F) + X ^ 2 * X - (C (2 : F) * X + X ^ 3) = 0 := by ring
  rw [heq]; exact dvd_zero _

/-- Ambient space cardinality `|(F[X] / (X^4))^2| = q^8`. -/
theorem polyEx1_ambient_card :
    Nat.card (Fin 2 → F[X] ⧸ Ideal.span {∏ i, polyEx1Mod (F := F) i}) = (Nat.card F) ^ 8 := by
  have hprod : ∏ i, polyEx1Mod (F := F) i = X ^ 4 := by simp [polyEx1Mod_def]
  rw [hprod, Nat.card_fun, Polynomial.natCard_quotient_span_eq_polyNorm (pow_ne_zero 4 X_ne_zero),
    poly_polyNorm_X_pow, Nat.card_fin, ← pow_mul]

/-- **Section 6.2 Example 1 (via Theorem 4)**: `t f(t) + t^2 g(t) ≡ 2t + t^3 (mod t^4)`
has `q^5` solutions modulo `t^4`. -/
theorem polyEx1_count_via_thm4 [Finite F] :
    polyLinearCongSysCount (polyEx1Mod (F := F)) polyEx1Coeff polyEx1Rhs = (Nat.card F) ^ 5 := by
  classical
  have hH : ∀ i, polyEx1Mod (F := F) i ≠ 0 := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact pow_ne_zero 4 X_ne_zero
  have hcop : Pairwise (IsCoprime on polyEx1Mod (F := F)) := fun i j hne ↦ by
    exact (hne (Subsingleton.elim i j)).elim
  have hgcd : gcd (Finset.univ.gcd (polyEx1Coeff (F := F) 0)) (polyEx1Mod (F := F) 0) = X := by
    have h1 : Finset.univ.gcd (polyEx1Coeff (F := F) 0) = gcd (X : F[X]) (X ^ 2) := by
      have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [hfin, Finset.gcd_insert, Finset.gcd_singleton]
      simp [polyEx1Coeff_def, (monic_X_pow (R := F) 2).normalize_eq_self]
    have h2 : gcd (X : F[X]) (X ^ 2) = X := by
      have hnorm := polyNormalize_eq_of_associated
        (associated_of_dvd_dvd (gcd_dvd_left (X : F[X]) (X ^ 2))
          (dvd_gcd dvd_rfl (by simp [sq])))
      rwa [normalize_gcd, monic_X.normalize_eq_self] at hnorm
    rw [h1, h2]
    have hX4 : (X : F[X]) ∣ X ^ 4 := dvd_pow_self X (by omega)
    have hnorm := polyNormalize_eq_of_associated
      (associated_of_dvd_dvd (gcd_dvd_left X (X ^ 4)) (dvd_gcd dvd_rfl hX4))
    simpa only [polyEx1Mod_def, Matrix.cons_val_zero, normalize_gcd, monic_X.normalize_eq_self]
      using hnorm
  have hB : ∀ i, gcd (Finset.univ.gcd (polyEx1Coeff (F := F) i)) (polyEx1Mod i) ∣ polyEx1Rhs i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hgcd]
    simp only [polyEx1Rhs_def, Matrix.cons_val_zero]
    exact dvd_add (dvd_mul_left X _) (dvd_pow_self X (by omega))
  rw [polyLinearCongSysCount_eq (by omega : 0 < 2) polyEx1Mod hH hcop polyEx1Coeff polyEx1Rhs hB,
    Fin.prod_univ_one, Fin.prod_univ_one, hgcd]
  simp only [polyEx1Mod_def, Matrix.cons_val_zero]
  rw [poly_polyNorm_X_pow 4, Polynomial.polyNorm_of_ne_zero X_ne_zero, natDegree_X]
  ring

/-- **Section 6.2 Example 1 (by first principles)**: direct parametrization
`g(t) = b₀ + b₁ t + b₂ t² + b₃ t³`, `f(t) = 2 - b₀ t + (1 - b₁) t² + c₃ t³` gives a bijection
from `F × (Fin 4 → F)` to the solution set, yielding `q^5` solutions. -/
theorem polyEx1_count_first_principles :
    polyLinearCongSysCount (polyEx1Mod (F := F)) polyEx1Coeff polyEx1Rhs = (Nat.card F) ^ 5 := by
  have hprod : ∏ i, polyEx1Mod (F := F) i = X ^ 4 := by simp [polyEx1Mod_def]
  let mk4 : F[X] → F[X] ⧸ Ideal.span {∏ i, polyEx1Mod (F := F) i} :=
    Ideal.Quotient.mk (Ideal.span {∏ i, polyEx1Mod (F := F) i})
  let φ : F × (Fin 4 → F) → polyLinearCongSysSet (polyEx1Mod (F := F)) polyEx1Coeff polyEx1Rhs :=
    fun ⟨c₃, b⟩ ↦
      ⟨![mk4 (C 2 - C (b 0) * X + C (1 - b 1) * X ^ 2 + C c₃ * X ^ 3),
         mk4 (C (b 0) + C (b 1) * X + C (b 2) * X ^ 2 + C (b 3) * X ^ 3)], by
        have hpair :
            ![mk4 (C 2 - C (b 0) * X + C (1 - b 1) * X ^ 2 + C c₃ * X ^ 3),
              mk4 (C (b 0) + C (b 1) * X + C (b 2) * X ^ 2 + C (b 3) * X ^ 3)] =
            fun j ↦ mk4 (![C 2 - C (b 0) * X + C (1 - b 1) * X ^ 2 + C c₃ * X ^ 3,
              C (b 0) + C (b 1) * X + C (b 2) * X ^ 2 + C (b 3) * X ^ 3] j) := by
          funext j; fin_cases j <;> simp
        rw [hpair, mem_polyLinearCongSysSet_mk]
        intro i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [polyEx1Mod_def, polyEx1Coeff_def, polyEx1Rhs_def, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨C (c₃ + b 2) + C (b 3) * X, ?_⟩
        simp only [map_sub, map_add, map_one]
        ring⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
      have h0 := congrFun (congrArg Subtype.val h) 0
      have h1 := congrFun (congrArg Subtype.val h) 1
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        mk4, Ideal.Quotient.eq, Ideal.mem_span_singleton, hprod, poly_X_pow_four_dvd_iff] at h0 h1
      have hb : b₁ = b₂ := funext fun j ↦ by
        have hj := h1 j
        fin_cases j <;> simpa [coeff_X, coeff_X_pow, coeff_C_mul, sub_eq_zero] using hj
      subst hb
      have hc := h0 3
      exact Prod.ext (by simpa [coeff_X_pow, coeff_C_mul, sub_eq_zero] using hc) rfl
    · rintro ⟨x, hx⟩
      set f : F[X] := Quotient.out (x 0)
      set g : F[X] := Quotient.out (x 1)
      have hcong : (X : F[X]) ^ 4 ∣ X * f + X ^ 2 * g - (C 2 * X + X ^ 3) := by
        have h0 := (mem_polyLinearCongSysSet.mp hx) 0
        simpa only [polyEx1Mod_def, polyEx1Coeff_def, polyEx1Rhs_def, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one] using h0
      rw [poly_X_pow_four_dvd_iff] at hcong
      have hf0 : f.coeff 0 = 2 := by
        simpa [coeff_X_mul, coeff_X_pow_mul', coeff_X_pow, sub_eq_zero] using hcong 1
      have hf1 : f.coeff 1 = -g.coeff 0 := by
        simpa [coeff_X_mul, coeff_X_pow_mul', coeff_X_pow, add_eq_zero_iff_eq_neg] using hcong 2
      have hf2 : f.coeff 2 = 1 - g.coeff 1 := by
        have h3 : f.coeff 2 + g.coeff 1 - 1 = 0 := by
          simpa [coeff_X_mul, coeff_X_pow_mul', coeff_X_pow] using hcong 3
        linear_combination h3
      refine ⟨(f.coeff 3, fun i : Fin 4 ↦ g.coeff i.1), Subtype.ext (funext fun j ↦ ?_)⟩
      fin_cases j
      · have hmk0 : mk4 f = x 0 := Ideal.Quotient.mk_out (x 0)
        change mk4 _ = x 0
        rw [← hmk0]
        simp only [mk4, Ideal.Quotient.eq, Ideal.mem_span_singleton, hprod, poly_X_pow_four_dvd_iff]
        intro i; fin_cases i <;>
          simp [hf0, hf1, hf2, sub_mul, coeff_X, coeff_X_pow, coeff_C_mul]
      · have hmk1 : mk4 g = x 1 := Ideal.Quotient.mk_out (x 1)
        change mk4 _ = x 1
        rw [← hmk1]
        simp only [mk4, Ideal.Quotient.eq, Ideal.mem_span_singleton, hprod, poly_X_pow_four_dvd_iff]
        intro i; fin_cases i <;>
          simp [coeff_X, coeff_X_pow, coeff_C_mul]
  rw [polyLinearCongSysCount_def, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
    Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_succ']

/-! ### 2. Section 6.2 Example 2: restricted system modulo `t^2` and `t + 1` -/

/-- Modulus tuple `[X ^ 2, X + 1]` for Section 6.2 Example 2. -/
noncomputable def polyEx2Mod : Fin 2 → F[X] := ![X ^ 2, X + 1]

/-- Definitional unfolding of `polyEx2Mod`. -/
theorem polyEx2Mod_def : polyEx2Mod (F := F) = ![X ^ 2, X + 1] := by rfl

/-- Coefficient matrix `[[1, 1 + X], [1, 1]]` for Section 6.2 Example 2. -/
noncomputable def polyEx2Coeff : Fin 2 → Fin 2 → F[X] := ![![1, 1 + X], ![1, 1]]

/-- Definitional unfolding of `polyEx2Coeff`. -/
theorem polyEx2Coeff_def : polyEx2Coeff (F := F) = ![![1, 1 + X], ![1, 1]] := by rfl

/-- Right-hand side `[3 * X + 1, -2]` for Section 6.2 Example 2. -/
noncomputable def polyEx2Rhs : Fin 2 → F[X] := ![C 3 * X + 1, -C 2]

/-- Definitional unfolding of `polyEx2Rhs`. -/
theorem polyEx2Rhs_def : polyEx2Rhs (F := F) = ![C 3 * X + 1, -C 2] := by rfl

/-- GCD restriction matrix `[[1, X], [1, 1]]` for Section 6.2 Example 2. -/
noncomputable def polyEx2Restr : Fin 2 → Fin 2 → F[X] := ![![1, X], ![1, 1]]

/-- Definitional unfolding of `polyEx2Restr`. -/
theorem polyEx2Restr_def : polyEx2Restr (F := F) = ![![1, X], ![1, 1]] := by rfl

private theorem polyEx2_prod : ∏ i, polyEx2Mod (F := F) i = X ^ 2 * (X + 1) := by
  simp [polyEx2Mod_def, Fin.prod_univ_two]

private theorem polyEx2_mod_ne_zero (i : Fin 2) : polyEx2Mod (F := F) i ≠ 0 := by
  fin_cases i
  · exact pow_ne_zero 2 X_ne_zero
  · exact poly_irreducible_X_add_one.ne_zero

private theorem polyEx2_mod_pairwise_coprime : Pairwise (IsCoprime on polyEx2Mod (F := F)) := by
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact poly_isCoprime_X_X_add_one.pow_left
  · exact poly_isCoprime_X_X_add_one.symm.pow_right
  · exact (hne rfl).elim

private theorem polyEx2_monicDivisors [DecidableEq F] :
    monicDivisors ((X : F[X]) ^ 2 * (X + 1)) =
      {1, X, X + 1, X ^ 2, X * (X + 1), X ^ 2 * (X + 1)} := by
  have hM0 : (X : F[X]) ^ 2 * (X + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 X_ne_zero) poly_irreducible_X_add_one.ne_zero
  have hX1m : (X + 1 : F[X]).Monic := monic_X_add_C 1
  ext D
  rw [mem_monicDivisors_of_ne_zero hM0]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hDm, hDdvd⟩
    have hcop : IsCoprime (X ^ 2 : F[X]) (X + 1) := poly_isCoprime_X_X_add_one.pow_left
    have hD1_dvd : gcd D (X ^ 2) ∣ X ^ 2 := gcd_dvd_right _ _
    have hD2_dvd : gcd D (X + 1) ∣ X + 1 := gcd_dvd_right _ _
    obtain ⟨a, ha_le, ha_assoc⟩ := (dvd_prime_pow poly_irreducible_X.prime 2).mp hD1_dvd
    obtain ⟨b, hb_le, hb_assoc⟩ :=
      (dvd_prime_pow poly_irreducible_X_add_one.prime 1).mp (by simpa using hD2_dvd)
    have hD_assoc : Associated D (X ^ a * (X + 1) ^ b) := by
      have h1 := (associated_of_dvd_dvd (dvd_gcd dvd_rfl hDdvd) (gcd_dvd_left _ _)).trans
        (polyGcd_mul_coprime_associated (G := D) hcop)
      exact h1.trans (ha_assoc.mul_mul hb_assoc)
    have hD_eq : D = X ^ a * (X + 1) ^ b :=
      Polynomial.eq_of_monic_of_associated hDm ((monic_X_pow a).mul (hX1m.pow b)) hD_assoc
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl <;> simp [hD_eq]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨monic_one, one_dvd _⟩
    · exact ⟨monic_X, dvd_mul_of_dvd_left (dvd_pow_self X (by norm_num)) _⟩
    · exact ⟨hX1m, dvd_mul_left _ _⟩
    · exact ⟨monic_X_pow 2, dvd_mul_right _ _⟩
    · exact ⟨monic_X.mul hX1m, mul_dvd_mul_right (dvd_pow_self X (by norm_num)) _⟩
    · exact ⟨(monic_X_pow 2).mul hX1m, dvd_rfl⟩

private theorem poly_eval_3X_add_one_coprime (h2 : (2 : F) ≠ 0) :
    IsCoprime (C 3 * X + 1 : F[X]) (X ^ 2 * (X + 1)) := by
  have hc1 : IsCoprime (C 3 * X + 1 : F[X]) X := by
    refine (poly_irreducible_X.coprime_iff_not_dvd.mpr ?_).symm
    rw [poly_X_dvd_iff]; simp
  have hc2 : IsCoprime (C 3 * X + 1 : F[X]) (X + 1) := by
    refine (poly_irreducible_X_add_one.coprime_iff_not_dvd.mpr ?_).symm
    rw [poly_X_add_one_dvd_iff]
    have hev : (C (3 : F) * X + 1).eval (-1) = -(2 : F) := by
      simp [eval_add, eval_mul, eval_C, eval_X]; ring
    rw [hev]; exact neg_ne_zero.mpr h2
  exact hc1.pow_right.mul_right hc2

/-- Particular solution `(2t + 1, t)` of Section 6.2 Example 2. -/
theorem polyEx2_particular_sol [DecidableEq F] :
    (fun j ↦ Ideal.Quotient.mk (Ideal.span {∏ i, polyEx2Mod (F := F) i}) (![C 2 * X + 1, X] j)) ∈
      polyRestrictedLinearCongSysSet polyEx2Mod polyEx2Coeff polyEx2Rhs polyEx2Restr := by
  rw [mem_polyRestrictedLinearCongSysSet]
  refine ⟨?_, ?_⟩
  · rw [mem_polyLinearCongSysSet_mk]
    intro i; fin_cases i
    · simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two]
      refine ⟨1, ?_⟩
      change ((1 : F[X]) * (C 2 * X + 1) + (1 + X) * X) - (C 3 * X + 1) = X ^ 2 * 1
      simp only [map_ofNat]; ring
    · simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two]
      refine ⟨C 3, ?_⟩
      change ((1 : F[X]) * (C 2 * X + 1) + 1 * X) - (-C 2) = (X + 1) * C 3
      simp only [map_ofNat]; ring
  · intro i j
    have hM_dvd : polyEx2Mod (F := F) i ∣ ∏ r, polyEx2Mod (F := F) r :=
      Finset.dvd_prod_of_mem polyEx2Mod (Finset.mem_univ i)
    have hsub : polyEx2Mod (F := F) i ∣
        Quotient.out (Ideal.Quotient.mk (Ideal.span {∏ r, polyEx2Mod (F := F) r})
          (![C 2 * X + 1, X] j)) - ![C 2 * X + 1, X] j :=
      dvd_trans hM_dvd
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)))
    rw [polyGcd_eq_of_dvd_sub hsub]
    fin_cases i <;> fin_cases j <;> dsimp only [polyEx2Mod_def, polyEx2Restr_def]
    · change Associated (gcd (C 2 * X + 1) (X ^ 2)) 1
      exact associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp <|
        ((poly_irreducible_X.coprime_iff_not_dvd.mpr
          (by rw [poly_X_dvd_iff]; simp)).symm).pow_right)
    · change Associated (gcd X (X ^ 2)) X
      exact associated_of_dvd_dvd (dvd_gcd dvd_rfl (dvd_pow_self X (by omega)))
        (gcd_dvd_left X (X ^ 2)) |>.symm
    · change Associated (gcd (C 2 * X + 1) (X + 1)) 1
      exact associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp <|
        (poly_irreducible_X_add_one.coprime_iff_not_dvd.mpr (by
          rw [poly_X_add_one_dvd_iff]
          have hev : (C (2 : F) * X + 1).eval (-1) = -1 := by
            simp [eval_add, eval_mul, eval_C, eval_X]; ring
          rw [hev]; exact neg_ne_zero.mpr one_ne_zero)).symm)
    · change Associated (gcd X (X + 1)) 1
      exact associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp
        poly_isCoprime_X_X_add_one)

private theorem poly_totient_X [Finite F] :
    Polynomial.polyTotient (X : F[X]) = Nat.card F - 1 := by
  rw [Polynomial.polyTotient_irreducible poly_irreducible_X,
    Polynomial.polyNorm_of_ne_zero X_ne_zero, natDegree_X, pow_one]

private theorem poly_totient_X_add_one [Finite F] :
    Polynomial.polyTotient (X + 1 : F[X]) = Nat.card F - 1 := by
  rw [Polynomial.polyTotient_irreducible poly_irreducible_X_add_one, poly_polyNorm_X_add_one]

private theorem poly_totient_X_sq [Finite F] :
    Polynomial.polyTotient ((X : F[X]) ^ 2) = Nat.card F * (Nat.card F - 1) := by
  rw [Polynomial.polyTotient_prime_pow poly_irreducible_X (by norm_num : 1 ≤ 2),
    Polynomial.polyNorm_of_ne_zero X_ne_zero, natDegree_X, pow_one,
    show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.mul_sub_left_distrib, mul_one, ← sq]

/-- **Section 6.2 Example 2 (Ramanujan-sum table)**: verifies all 6 rows of the table in
Section 6.2 for `H = t^2(t + 1)`, `B = 3t + 1`, `H / (T_1 D_1) = t^2(t + 1)`, and
`H / (T_2 D_2) = t(t + 1)` over any finite field `F` with `(2 : F) ≠ 0`. -/
theorem polyEx2_ramanujan_table [Finite F] (h2 : (2 : F) ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    let q : ℂ := (Nat.card F : ℂ)
    let B : F[X] := C 3 * X + 1
    let H : F[X] := X ^ 2 * (X + 1)
    let H₂ : F[X] := X * (X + 1)
    (polyRamanujanSum ψ B 1 = 1 ∧
      polyRamanujanSum ψ H H = q * (q - 1) ^ 2 ∧
      polyRamanujanSum ψ H H₂ = (q - 1) ^ 2) ∧
    (polyRamanujanSum ψ B X = -1 ∧
      polyRamanujanSum ψ H₂ H = -q * (q - 1) ∧
      polyRamanujanSum ψ H₂ H₂ = (q - 1) ^ 2) ∧
    (polyRamanujanSum ψ B (X + 1) = -1 ∧
      polyRamanujanSum ψ (X ^ 2) H = -q * (q - 1) ∧
      polyRamanujanSum ψ (X ^ 2) H₂ = -(q - 1)) ∧
    (polyRamanujanSum ψ B (X ^ 2) = 0) ∧
    (polyRamanujanSum ψ B H₂ = 1 ∧
      polyRamanujanSum ψ X H = q ∧
      polyRamanujanSum ψ X H₂ = -(q - 1)) ∧
    (polyRamanujanSum ψ B H = 0) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro q B H H₂
  have hq1 : 1 ≤ Nat.card F := Nat.card_pos
  have hq_sub : ((Nat.card F - 1 : ℕ) : ℂ) = q - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have hq_sub_ne : (q - 1 : ℂ) ≠ 0 := by
    have hgt1 : 1 < Nat.card F := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have : (Nat.card F - 1 : ℕ) ≠ 0 := by omega
    rw [← hq_sub]; exact Nat.cast_ne_zero.mpr this
  have hX0 : (X : F[X]) ≠ 0 := X_ne_zero
  have hX10 : (X + 1 : F[X]) ≠ 0 := poly_irreducible_X_add_one.ne_zero
  have hX20 : (X ^ 2 : F[X]) ≠ 0 := pow_ne_zero 2 hX0
  have hH0 : H ≠ 0 := mul_ne_zero hX20 hX10
  have hH20 : H₂ ≠ 0 := mul_ne_zero hX0 hX10
  have hcop : IsCoprime (X ^ 2 : F[X]) (X + 1) := poly_isCoprime_X_X_add_one.pow_left
  have hcop1 : IsCoprime (X : F[X]) (X + 1) := poly_isCoprime_X_X_add_one
  have hBcop := poly_eval_3X_add_one_coprime h2
  have hBX : gcd B X = 1 := Polynomial.eq_of_monic_of_associated
    (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX0))
    monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp
      (polyIsCoprime_of_dvd hBcop dvd_rfl (dvd_mul_of_dvd_left (dvd_pow_self X (by norm_num)) _))))
  have hBX1 : gcd B (X + 1) = 1 := Polynomial.eq_of_monic_of_associated
    (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX10))
    monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp
      (polyIsCoprime_of_dvd hBcop dvd_rfl (dvd_mul_left _ _))))
  have hBX2 : gcd B (X ^ 2) = 1 := Polynomial.eq_of_monic_of_associated
    (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX20))
    monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp
      (polyIsCoprime_of_dvd hBcop dvd_rfl (dvd_mul_right _ _))))
  have hη_self : ∀ {P : F[X]}, P ≠ 0 → polyRamanujanSum ψ P P = (Polynomial.polyTotient P : ℂ) :=
    fun {P} hP ↦ by
      rw [polyRamanujanSum_eq_holder hP hψ P]
      have hg : gcd P P = normalize P := by simp
      have hdiv : Associated (P / gcd P P) 1 := by
        rw [hg]
        have h1 := polyAssociated_div_of_associated Associated.rfl (associated_normalize P) dvd_rfl
        rw [EuclideanDomain.div_self hP] at h1
        exact h1.symm
      obtain ⟨c, hc⟩ := polyExists_C_mul_eq_of_associated hdiv.symm
      rw [Polynomial.polyTotient_associated hdiv, Polynomial.polyTotient_one, ← hc, mul_one,
        PaperLib.Polynomial.polyMoebius_C c.ne_zero]; simp
  have hη_X_1 : polyRamanujanSum ψ 1 X = -1 := by
    rw [polyRamanujanSum_eq_holder hX0 hψ 1, gcd_one_left, EuclideanDomain.div_one,
      PaperLib.Polynomial.polyMoebius_irreducible poly_irreducible_X, poly_totient_X, hq_sub]
    simp only [Int.cast_neg, Int.cast_one]
    field_simp [hq_sub_ne]
  have hη_X1_1 : polyRamanujanSum ψ 1 (X + 1) = -1 := by
    rw [polyRamanujanSum_eq_holder hX10 hψ 1, gcd_one_left, EuclideanDomain.div_one,
      PaperLib.Polynomial.polyMoebius_irreducible poly_irreducible_X_add_one,
      poly_totient_X_add_one, hq_sub]
    simp only [Int.cast_neg, Int.cast_one]
    field_simp [hq_sub_ne]
  have hη_X2_1 : polyRamanujanSum ψ 1 (X ^ 2) = 0 := by
    rw [polyRamanujanSum_eq_holder hX20 hψ 1, gcd_one_left, EuclideanDomain.div_one,
      PaperLib.Polynomial.polyMoebius_pow_of_two_le (by norm_num : 2 ≤ 2)
        poly_irreducible_X.not_isUnit]
    simp
  have hη_X2_X : polyRamanujanSum ψ X (X ^ 2) = -q := by
    rw [polyRamanujanSum_eq_holder hX20 hψ X]
    have hg : gcd (X : F[X]) (X ^ 2) = X := by
      have hnorm := polyNormalize_eq_of_associated
        (associated_of_dvd_dvd (gcd_dvd_left (X : F[X]) (X ^ 2))
          (dvd_gcd dvd_rfl (by simp [sq])))
      rwa [normalize_gcd, monic_X.normalize_eq_self] at hnorm
    have hdiv : (X : F[X]) ^ 2 / X = X := by
      apply mul_left_cancel₀ hX0; rw [polyMul_div_cancel_of_dvd (by simp [sq]), sq]
    rw [hg, hdiv, PaperLib.Polynomial.polyMoebius_irreducible poly_irreducible_X, poly_totient_X_sq,
      poly_totient_X, Nat.cast_mul, hq_sub]
    simp only [Int.cast_neg, Int.cast_one]
    field_simp [hq_sub_ne]; rfl
  have hη_BX : polyRamanujanSum ψ B X = -1 := by
    rw [← polyRamanujanSum_gcd_left hX0 hψ B, hBX, hη_X_1]
  have hη_BX1 : polyRamanujanSum ψ B (X + 1) = -1 := by
    rw [← polyRamanujanSum_gcd_left hX10 hψ B, hBX1, hη_X1_1]
  have hη_BX2 : polyRamanujanSum ψ B (X ^ 2) = 0 := by
    rw [← polyRamanujanSum_gcd_left hX20 hψ B, hBX2, hη_X2_1]
  have hφH : (Polynomial.polyTotient H : ℂ) = q * (q - 1) ^ 2 := by
    rw [Polynomial.polyTotient_mul_of_isCoprime hcop, poly_totient_X_sq, poly_totient_X_add_one,
      Nat.cast_mul, Nat.cast_mul, hq_sub]; ring
  have hφH2 : (Polynomial.polyTotient H₂ : ℂ) = (q - 1) ^ 2 := by
    rw [Polynomial.polyTotient_mul_of_isCoprime hcop1, poly_totient_X, poly_totient_X_add_one,
      Nat.cast_mul, hq_sub]; ring
  refine ⟨⟨polyRamanujanSum_one_right ψ B, ?_, ?_⟩,
    ⟨hη_BX, ?_, ?_⟩, ⟨hη_BX1, ?_, ?_⟩, hη_BX2, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hη_self hH0, hφH]
  · rw [polyRamanujanSum_congr_left ψ (G₂ := 0) (by
        rw [sub_zero]; exact ⟨X, by dsimp [H, H₂]; ring⟩),
      polyRamanujanSum_congr_left ψ (G₁ := 0) (G₂ := H₂)
        (by rw [zero_sub]; exact dvd_neg.mpr dvd_rfl),
      hη_self hH20, hφH2]
  · rw [polyRamanujanSum_mul_of_isCoprime hψ H₂ hcop]
    have h1 : polyRamanujanSum ψ H₂ (X ^ 2) = -q := by
      rw [← polyRamanujanSum_gcd_left hX20 hψ H₂,
        show gcd H₂ (X ^ 2) = X from by
          have hcop_g : IsCoprime (gcd H₂ (X ^ 2)) (X + 1) :=
            (polyIsCoprime_of_dvd hcop.symm dvd_rfl (gcd_dvd_right H₂ (X ^ 2))).symm
          have hdvdX : gcd H₂ (X ^ 2) ∣ X :=
            hcop_g.dvd_of_dvd_mul_right (by dsimp [H₂]; rw [mul_comm]; exact gcd_dvd_left _ _)
          have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
            hdvdX (dvd_gcd (dvd_mul_right X (X + 1)) (by simp [sq])))
          rwa [normalize_gcd, monic_X.normalize_eq_self] at hnorm,
        hη_X2_X]
    have h2' : polyRamanujanSum ψ H₂ (X + 1) = q - 1 := by
      rw [polyRamanujanSum_congr_left ψ (G₂ := 0) (by rw [sub_zero]; exact dvd_mul_left _ _),
        polyRamanujanSum_congr_left ψ (G₁ := 0) (G₂ := X + 1)
          (by rw [zero_sub]; exact dvd_neg.mpr dvd_rfl),
        hη_self hX10, poly_totient_X_add_one, hq_sub]
    rw [h1, h2']
  · rw [hη_self hH20, hφH2]
  · rw [polyRamanujanSum_mul_of_isCoprime hψ (X ^ 2) hcop, hη_self hX20, poly_totient_X_sq,
      Nat.cast_mul, hq_sub, ← polyRamanujanSum_gcd_left hX10 hψ (X ^ 2),
      show gcd (X ^ 2 : F[X]) (X + 1) = 1 from Polynomial.eq_of_monic_of_associated
        (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX10))
        monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp hcop)),
      hη_X1_1]; ring
  · rw [polyRamanujanSum_mul_of_isCoprime hψ (X ^ 2) hcop1,
      polyRamanujanSum_congr_left ψ (G₂ := 0)
        (by rw [sub_zero]; exact dvd_pow_self X (by norm_num)),
      polyRamanujanSum_congr_left ψ (G₁ := 0) (G₂ := X)
        (by rw [zero_sub]; exact dvd_neg.mpr dvd_rfl),
      hη_self hX0, poly_totient_X, hq_sub, ← polyRamanujanSum_gcd_left hX10 hψ (X ^ 2),
      show gcd (X ^ 2 : F[X]) (X + 1) = 1 from Polynomial.eq_of_monic_of_associated
        (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX10))
        monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp hcop)),
      hη_X1_1]; ring
  · rw [polyRamanujanSum_mul_of_isCoprime hψ B hcop1, hη_BX, hη_BX1]; ring
  · rw [polyRamanujanSum_mul_of_isCoprime hψ X hcop, hη_X2_X,
      ← polyRamanujanSum_gcd_left hX10 hψ X,
      show gcd (X : F[X]) (X + 1) = 1 from Polynomial.eq_of_monic_of_associated
        (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX10))
        monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp hcop1)),
      hη_X1_1]; ring
  · rw [polyRamanujanSum_mul_of_isCoprime hψ X hcop1, hη_self hX0, poly_totient_X, hq_sub,
      ← polyRamanujanSum_gcd_left hX10 hψ X,
      show gcd (X : F[X]) (X + 1) = 1 from Polynomial.eq_of_monic_of_associated
        (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX10))
        monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp hcop1)),
      hη_X1_1]; ring
  · rw [polyRamanujanSum_mul_of_isCoprime hψ B hcop, hη_BX2, zero_mul]

/-- **Section 6.2 Example 2 (via Theorem 7)**: for any finite field `F` with `(2 : F) ≠ 0`,
the restricted system has `(Nat.card F - 1) * (Nat.card F - 2)` solutions modulo `t^2(t + 1)`. -/
theorem polyEx2_count_via_thm7 [DecidableEq F] [Finite F] (h2 : (2 : F) ≠ 0) :
    polyRestrictedLinearCongSysCount (polyEx2Mod (F := F)) polyEx2Coeff polyEx2Rhs polyEx2Restr =
      (Nat.card F - 1) * (Nat.card F - 2) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨ψ, hψ⟩ := Polynomial.exists_addChar_complex_ne_one (F := F)
  have hT0 : ∀ i j, polyEx2Restr (F := F) i j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [polyEx2Restr_def, X_ne_zero]
  have hT : ∀ i j, polyEx2Restr (F := F) i j ∣ polyEx2Mod i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [polyEx2Restr_def, polyEx2Mod_def, dvd_pow_self X (by norm_num : 2 ≠ 0)]
  have hB : ∀ i, polyEx2Mod (F := F) i ∣ (C 3 * X + 1) - polyEx2Rhs i := fun i ↦ by
    fin_cases i
    · simp [polyEx2Mod_def, polyEx2Rhs_def]
    · dsimp only [polyEx2Mod_def, polyEx2Rhs_def]
      refine ⟨C 3, ?_⟩
      change (C 3 * X + 1) - (-C 2) = (X + 1) * C 3
      simp only [map_ofNat]; ring
  have hthm := polyRestrictedLinearCongSysCount_eq (polyEx2Mod (F := F)) polyEx2_mod_ne_zero
    polyEx2_mod_pairwise_coprime polyEx2Coeff polyEx2Rhs hT0 hT hB hψ
  have hX0 : (X : F[X]) ≠ 0 := X_ne_zero
  have hX10 : (X + 1 : F[X]) ≠ 0 := poly_irreducible_X_add_one.ne_zero
  have hH0 : (X : F[X]) ^ 2 * (X + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hX0) hX10
  have hH20 : (X : F[X]) * (X + 1) ≠ 0 := mul_ne_zero hX0 hX10
  have hd_eq : ∀ i j, gcd (polyEx2Coeff (F := F) i j) (polyEx2Mod i / polyEx2Restr i j) = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      dsimp only [polyEx2Coeff_def, polyEx2Mod_def, polyEx2Restr_def]
    · change gcd (1 : F[X]) (X ^ 2 / 1) = 1; simp
    · change gcd (1 + X : F[X]) (X ^ 2 / X) = 1
      have hdiv : (X : F[X]) ^ 2 / X = X := by
        apply mul_left_cancel₀ hX0; rw [polyMul_div_cancel_of_dvd (by simp [sq]), sq]
      rw [hdiv]
      exact Polynomial.eq_of_monic_of_associated
        (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hX0))
        monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp
          (by rw [add_comm]; exact poly_isCoprime_X_X_add_one.symm)))
    · change gcd (1 : F[X]) ((X + 1) / 1) = 1; simp
    · change gcd (1 : F[X]) ((X + 1) / 1) = 1; simp
  have hT_prod : ∀ j, (∏ i, polyEx2Restr (F := F) i j) = ![1, X] j := fun j ↦ by
    fin_cases j <;> simp [polyEx2Restr_def, Fin.prod_univ_two]
  have hD_prod : ∀ j, (∏ i, gcd (polyEx2Coeff (F := F) i j)
      (polyEx2Mod i / polyEx2Restr i j)) = 1 := fun j ↦
    Finset.prod_eq_one fun i _ ↦ hd_eq i j
  have hdiv_X : (X : F[X]) ^ 2 * (X + 1) / X = X * (X + 1) := by
    apply mul_left_cancel₀ hX0
    rw [polyMul_div_cancel_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self X (by omega)) _)]; ring
  have hdiv_X1 : (X : F[X]) ^ 2 * (X + 1) / (X + 1) = X ^ 2 := by
    apply mul_left_cancel₀ hX10
    rw [polyMul_div_cancel_of_dvd (dvd_mul_left _ _)]; ring
  have hdiv_X2 : (X : F[X]) ^ 2 * (X + 1) / (X ^ 2) = X + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hX0)
    rw [polyMul_div_cancel_of_dvd (dvd_mul_right _ _)]
  have hdiv_XX1 : (X : F[X]) ^ 2 * (X + 1) / (X * (X + 1)) = X := by
    apply mul_left_cancel₀ hH20
    rw [polyMul_div_cancel_of_dvd (mul_dvd_mul_right (dvd_pow_self X (by omega)) _)]; ring
  have hdiv_self : (X : F[X]) ^ 2 * (X + 1) / (X ^ 2 * (X + 1)) = 1 :=
    EuclideanDomain.div_self hH0
  simp_rw [polyEx2_prod, hT_prod, hD_prod, mul_one] at hthm
  have htot_one : (∏ j : Fin 2,
      (Polynomial.polyTotient (X ^ 2 * (X + 1) / (![1, X] j : F[X])) : ℂ) /
        (Polynomial.polyTotient (X ^ 2 * (X + 1) / (![1, X] j : F[X])) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ div_self ?_
    fin_cases j
    · change (Polynomial.polyTotient ((X ^ 2 * (X + 1) : F[X]) / 1) : ℂ) ≠ 0
      rw [EuclideanDomain.div_one]
      exact Nat.cast_ne_zero.mpr (PaperLib.Polynomial.polyTotient_pos hH0).ne'
    · change (Polynomial.polyTotient ((X ^ 2 * (X + 1) : F[X]) / X) : ℂ) ≠ 0
      rw [hdiv_X]
      exact Nat.cast_ne_zero.mpr (PaperLib.Polynomial.polyTotient_pos hH20).ne'
  rw [htot_one, mul_one, polyEx2_monicDivisors] at hthm
  have hne_deg : ∀ {P Q : F[X]}, P.natDegree ≠ Q.natDegree → P ≠ Q :=
    fun h hEq ↦ h (congrArg Polynomial.natDegree hEq)
  have hne_X : (X : F[X]) ≠ X + 1 :=
    fun h ↦ one_ne_zero (by linear_combination h.symm : (1 : F[X]) = 0)
  have hne_X2 : (X : F[X]) ^ 2 ≠ X * (X + 1) := fun h ↦ by
    have h1 := mul_left_cancel₀ hX0 (by rw [← sq]; exact h : X * X = X * (X + 1))
    exact hne_X h1
  have hdeg0 : (1 : F[X]).natDegree = 0 := natDegree_one
  have hdeg1a : (X : F[X]).natDegree = 1 := natDegree_X
  have hdeg1b : (X + 1 : F[X]).natDegree = 1 := poly_natDegree_X_add_one
  have hdeg2a : ((X : F[X]) ^ 2).natDegree = 2 := natDegree_X_pow 2
  have hdeg2b : ((X : F[X]) * (X + 1)).natDegree = 2 := by
    rw [natDegree_mul hX0 hX10, natDegree_X, poly_natDegree_X_add_one]
  have hdeg3 : ((X : F[X]) ^ 2 * (X + 1)).natDegree = 3 := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) hX10, natDegree_X_pow, poly_natDegree_X_add_one]
  have hsum_expand : ∀ f : F[X] → ℂ,
      ∑ D ∈ ({1, X, X + 1, X ^ 2, X * (X + 1), X ^ 2 * (X + 1)} : Finset F[X]), f D =
        f 1 + f X + f (X + 1) + f (X ^ 2) + f (X * (X + 1)) + f (X ^ 2 * (X + 1)) := by
    intro f
    rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_deg (by omega), hne_deg (by omega), hne_deg (by omega),
            hne_deg (by omega), hne_deg (by omega)⟩),
      Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_X, hne_deg (by omega), hne_deg (by omega), hne_deg (by omega)⟩),
      Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_deg (by omega), hne_deg (by omega), hne_deg (by omega)⟩),
      Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_X2, hne_deg (by omega)⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne_deg (by omega)),
      Finset.sum_singleton]
    ring
  rw [hsum_expand] at hthm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanDomain.div_one, hdiv_X, hdiv_X1, hdiv_X2, hdiv_XX1, hdiv_self] at hthm
  have htab := polyEx2_ramanujan_table h2 hψ
  rcases htab with ⟨⟨r1a, r1b, r1c⟩, ⟨r2a, r2b, r2c⟩, ⟨r3a, r3b, r3c⟩, r4a, ⟨r5a, r5b, r5c⟩, r6a⟩
  rw [r1a, r1b, r1c, r2a, r2b, r2c, r3a, r3b, r3c, r4a, r5a, r5b, r5c, r6a] at hthm
  have hnormH : (Polynomial.polyNorm ((X : F[X]) ^ 2 * (X + 1)) : ℂ) = (Nat.card F : ℂ) ^ 3 := by
    rw [Polynomial.polyNorm_of_ne_zero hH0, hdeg3, Nat.cast_pow]
  rw [hnormH] at hthm
  have hq0 : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := F)).ne'
  have hq3 : 3 ≤ Nat.card F := by
    have hgt1 : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hne2 : Nat.card F ≠ 2 := by
      intro hc2
      have hcard : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
      have hchar2 : CharP F 2 := by
        have h1 : ringChar F ∣ Fintype.card F := ringChar.dvd (by simp)
        rw [hcard] at h1
        have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
        have h2eq : ringChar F = 2 :=
          (Nat.dvd_prime Nat.prime_two).mp h1 |>.resolve_left hp.ne_one
        rw [← h2eq]; exact ringChar.charP F
      exact h2 (by exact_mod_cast CharP.cast_eq_zero F 2)
    omega
  apply Nat.cast_injective (R := ℂ)
  rw [hthm, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card F),
    Nat.cast_sub (by omega : 2 ≤ Nat.card F), Nat.cast_one, Nat.cast_ofNat]
  field_simp [hq0]; ring

/-- **Section 6.2 Example 2 (by first principles)**: direct reduction to
`Y₁ + Y₂ ≡ 3t + 1 (mod t^2(t + 1))` with `(Y₁, t^2(t + 1)) = 1` and `(Y₂, t^2(t + 1)) = t`
and explicit enumeration of `Y₂ = a t^2 + b t` gives `(q - 2) + (q - 2)(q - 3) + (q - 2) =
(q - 1)(q - 2)` solutions. -/
theorem polyEx2_count_first_principles [DecidableEq F] [Finite F] (h2 : (2 : F) ≠ 0) :
    polyRestrictedLinearCongSysCount (polyEx2Mod (F := F)) polyEx2Coeff polyEx2Rhs polyEx2Restr =
      (Nat.card F - 1) * (Nat.card F - 2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set M : F[X] := X ^ 2 * (X + 1)
  have hM_eq_prod : M = ∏ i, polyEx2Mod (F := F) i := polyEx2_prod.symm
  have hX0 : (X : F[X]) ≠ 0 := X_ne_zero
  have hX10 : (X + 1 : F[X]) ≠ 0 := poly_irreducible_X_add_one.ne_zero
  have hM0 : M ≠ 0 := mul_ne_zero (pow_ne_zero 2 hX0) hX10
  have hMm : M.Monic := (monic_X_pow 2).mul (monic_X_add_C 1)
  have hMdeg : M.natDegree = 3 := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) hX10, natDegree_X_pow, poly_natDegree_X_add_one]
  -- Step 1: Reduction to Y₁ + Y₂ ≡ 3t + 1 (mod M) with (Y₁, M) = 1, (Y₂, M) = t
  -- via A_crt 0 = 1, A_crt 1 = X^2 + X + 1 (unit modulo M)
  set U : F[X] := X ^ 2 + X + 1
  have hU_cop : IsCoprime U M := by
    have hc1 : IsCoprime U X :=
      (poly_irreducible_X.coprime_iff_not_dvd.mpr (by rw [poly_X_dvd_iff]; simp [U])).symm
    have hc2 : IsCoprime U (X + 1) :=
      (poly_irreducible_X_add_one.coprime_iff_not_dvd.mpr (by
        rw [poly_X_add_one_dvd_iff]; simp [U])).symm
    exact hc1.pow_right.mul_right hc2
  obtain ⟨uU, huU⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hU_cop
  have hA1_0 : (X ^ 2 : F[X]) ∣ U - (1 + X) := ⟨1, by dsimp [U]; ring⟩
  have hA1_1 : (X + 1 : F[X]) ∣ U - 1 := ⟨X, by dsimp [U]; ring⟩
  have hB_1 : (X + 1 : F[X]) ∣ (C 3 * X + 1) - (-C 2) := ⟨C 3, by simp only [map_ofNat]; ring⟩
  -- Explicit bijection from {(a, b) : F × F | b ≠ 0 ∧ a ≠ b ∧ b ≠ a + 2} to the solution set
  let mkM : F[X] → F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i} :=
    Ideal.Quotient.mk (Ideal.span {∏ i, polyEx2Mod (F := F) i})
  let eM : (F[X] ⧸ Ideal.span {M}) ≃+* (F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i}) :=
    Ideal.quotEquivOfEq (by rw [polyEx2_prod])
  let uU' : (F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i})ˣ := Units.map eM.toMonoidHom uU
  have huU' : (uU' : F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i}) = mkM U := by
    change eM (uU : F[X] ⧸ Ideal.span {M}) = mkM U; rw [huU]; rfl
  let S_ab : Finset (F × F) :=
    Finset.univ.filter fun p : F × F ↦ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ p.2 ≠ p.1 + 2
  have hY2_gcd : ∀ a b : F, b ≠ 0 → a ≠ b →
      gcd (C a * X ^ 2 + C b * X) M = X := by
    intro a b hb hab
    have hmul : C a * X ^ 2 + C b * X = X * (C a * X + C b) := by ring
    have hMdiv : M / X = X * (X + 1) := by
      apply mul_left_cancel₀ hX0
      rw [polyMul_div_cancel_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self X (by omega)) _)]; ring
    rw [hmul]
    refine polyGcd_mul_right_of_monic_dvd monic_X
      (dvd_mul_of_dvd_left (dvd_pow_self X (by omega)) _) ?_
    rw [hMdiv]
    refine IsCoprime.mul_right ?_ ?_
    · exact (poly_irreducible_X.coprime_iff_not_dvd.mpr (by rw [poly_X_dvd_iff]; simpa)).symm
    · exact (poly_irreducible_X_add_one.coprime_iff_not_dvd.mpr (by
        rw [poly_X_add_one_dvd_iff]
        have hev : (C a * X + C b).eval (-1) = b - a := by simp; ring
        rw [hev]; exact sub_ne_zero.mpr hab.symm)).symm
  have hY1_gcd : ∀ a b : F, b ≠ a + 2 →
      gcd ((C 3 * X + 1) - (C a * X ^ 2 + C b * X)) M = 1 := by
    intro a b hba2
    refine Polynomial.eq_of_monic_of_associated
      (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hM0))
      monic_one (associated_one_iff_isUnit.mpr (polyIsCoprime_iff_isUnit_gcd.mp ?_))
    refine IsCoprime.mul_right ?_ ?_
    · exact ((poly_irreducible_X.coprime_iff_not_dvd.mpr
        (by rw [poly_X_dvd_iff]; simp)).symm).pow_right
    · exact (poly_irreducible_X_add_one.coprime_iff_not_dvd.mpr (by
        rw [poly_X_add_one_dvd_iff]
        have hev : ((C 3 * X + 1) - (C a * X ^ 2 + C b * X)).eval (-1) = b - (a + 2) := by
          simp [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
        rw [hev]; exact sub_ne_zero.mpr hba2)).symm
  have hM_dvd_deg3 : ∀ P : F[X], P.degree < M.degree → M ∣ P → P = 0 := fun P hlt hd ↦ by
    by_contra hP0; exact not_lt_of_ge (degree_le_of_dvd hd hP0) hlt
  have hdeg_quad : ∀ c₀ c₁ c₂ : F, (C c₂ * X ^ 2 + C c₁ * X + C c₀).degree < M.degree := by
    intro c₀ c₁ c₂
    rw [degree_eq_natDegree hM0, hMdeg]
    have h0 : (C c₀).degree < ((3 : ℕ) : WithBot ℕ) :=
      degree_C_le.trans_lt (by rw [← WithBot.coe_zero]; exact WithBot.coe_lt_coe.mpr (by omega))
    have h1 : (C c₁ * X).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
      simpa only [pow_one] using degree_C_mul_X_pow_le 1 c₁
    refine (degree_add_le _ _).trans_lt (max_lt ?_ h0)
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_pow_le 2 c₂).trans_lt (WithBot.coe_lt_coe.mpr (by omega)))
      (h1.trans_lt (WithBot.coe_lt_coe.mpr (by omega))))
  let ψ_map : S_ab → polyRestrictedLinearCongSysSet (polyEx2Mod (F := F))
      polyEx2Coeff polyEx2Rhs polyEx2Restr := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    have hp : b ≠ 0 ∧ a ≠ b ∧ b ≠ a + 2 := (Finset.mem_filter.mp hab).2
    let Y₁ : F[X] := (C 3 * X + 1) - (C a * X ^ 2 + C b * X)
    let Y₂ : F[X] := C a * X ^ 2 + C b * X
    let x : Fin 2 → F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i} :=
      ![mkM Y₁, (uU'⁻¹ : (F[X] ⧸ Ideal.span {∏ i, polyEx2Mod (F := F) i})ˣ) * mkM Y₂]
    refine ⟨x, mem_polyRestrictedLinearCongSysSet.mpr ⟨mem_polyLinearCongSysSet.mpr ?_, ?_⟩⟩
    · have hsum : mkM 1 * x 0 + mkM U * x 1 = mkM (C 3 * X + 1) := by
        have hmk1 : mkM 1 = 1 := map_one _
        change mkM 1 * mkM Y₁ + mkM U * ((uU'⁻¹ : _) * mkM Y₂) = mkM (C 3 * X + 1)
        rw [hmk1, one_mul, ← huU', ← mul_assoc, Units.mul_inv, one_mul, ← map_add]
        congr 1; dsimp [Y₁, Y₂]; ring
      intro i
      have hsum' : M ∣ (1 * Quotient.out (x 0) + U * Quotient.out (x 1)) - (C 3 * X + 1) := by
        rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
          map_add, map_mul, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
        exact hsum
      fin_cases i
      · simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two]
        change (X ^ 2 : F[X]) ∣
          (1 * Quotient.out (x 0) + (1 + X) * Quotient.out (x 1)) - (C 3 * X + 1)
        have h1 : (X : F[X]) ^ 2 ∣
            (1 * Quotient.out (x 0) + U * Quotient.out (x 1)) - (C 3 * X + 1) :=
          dvd_trans (dvd_mul_right _ _) hsum'
        have h2 := dvd_sub h1 (dvd_mul_of_dvd_left hA1_0 (Quotient.out (x 1)))
        have heq : (1 * Quotient.out (x 0) + (1 + X) * Quotient.out (x 1)) - (C 3 * X + 1) =
            ((1 * Quotient.out (x 0) + U * Quotient.out (x 1)) - (C 3 * X + 1)) -
            (U - (1 + X)) * Quotient.out (x 1) := by ring
        rw [heq]; exact h2
      · simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two]
        change (X + 1 : F[X]) ∣
          (1 * Quotient.out (x 0) + 1 * Quotient.out (x 1)) - (-C 2)
        have h1 : (X + 1 : F[X]) ∣
            (1 * Quotient.out (x 0) + U * Quotient.out (x 1)) - (C 3 * X + 1) :=
          dvd_trans (dvd_mul_left _ _) hsum'
        have h2 := dvd_add (dvd_sub h1 (dvd_mul_of_dvd_left hA1_1 (Quotient.out (x 1)))) hB_1
        have heq : (1 * Quotient.out (x 0) + 1 * Quotient.out (x 1)) - (-C 2) =
            ((1 * Quotient.out (x 0) + U * Quotient.out (x 1)) - (C 3 * X + 1) -
              (U - 1) * Quotient.out (x 1)) + ((C 3 * X + 1) - (-C 2)) := by ring
        rw [heq]; exact h2
    · intro i j
      have hY1_M : Associated (gcd (Quotient.out (x 0)) M) 1 := by
        have hsub : M ∣ Quotient.out (x 0) - Y₁ := by
          rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
            Ideal.Quotient.mk_out]; rfl
        rw [polyGcd_eq_of_dvd_sub hsub, hY1_gcd a b hp.2.2]
      have hY2_M : Associated (gcd (Quotient.out (x 1)) M) X := by
        have hmul : mkM U * x 1 = mkM Y₂ := by
          change mkM U * ((uU'⁻¹ : _) * mkM Y₂) = mkM Y₂
          rw [← huU', ← mul_assoc, Units.mul_inv, one_mul]
        have hsub : M ∣ U * Quotient.out (x 1) - Y₂ := by
          rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
            map_mul, Ideal.Quotient.mk_out]; exact hmul
        have hgu : gcd (Quotient.out (x 1) * U) M = gcd (Quotient.out (x 1)) M := by
          have hnorm : normalize (gcd (Quotient.out (x 1) * U) M) =
              normalize (gcd (Quotient.out (x 1)) M) :=
            polyNormalize_eq_of_associated (associated_of_dvd_dvd
              (dvd_gcd ((polyIsCoprime_of_dvd hU_cop.symm (gcd_dvd_right _ _)
                dvd_rfl).dvd_of_dvd_mul_right (gcd_dvd_left _ _)) (gcd_dvd_right _ _))
              (dvd_gcd (dvd_mul_of_dvd_left (gcd_dvd_left _ _) U) (gcd_dvd_right _ _)))
          rwa [normalize_gcd, normalize_gcd] at hnorm
        rw [← hgu, mul_comm, polyGcd_eq_of_dvd_sub hsub, hY2_gcd a b hp.1 hp.2.1]
      fin_cases j
      · have hsplit : Associated (gcd (Quotient.out (x 0)) M)
            (∏ r, gcd (Quotient.out (x 0)) (polyEx2Mod r)) := by
          rw [hM_eq_prod]
          exact poly_gcd_prod_of_pairwise_isCoprime Finset.univ (polyEx2Mod (F := F))
            (fun _ _ _ _ h ↦ polyEx2_mod_pairwise_coprime h) (Quotient.out (x 0))
        have h1 : gcd (Quotient.out (x 0)) (polyEx2Mod i) ∣ 1 :=
          dvd_trans (Finset.dvd_prod_of_mem
            (fun r ↦ gcd (Quotient.out (x 0)) (polyEx2Mod r)) (Finset.mem_univ i))
            (hsplit.symm.trans hY1_M).dvd
        fin_cases i
        · change Associated (gcd (Quotient.out (x 0)) (polyEx2Mod 0)) 1
          exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h1)
        · change Associated (gcd (Quotient.out (x 0)) (polyEx2Mod 1)) 1
          exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h1)
      · have hsplit : Associated (gcd (Quotient.out (x 1)) M)
            (∏ r, gcd (Quotient.out (x 1)) (polyEx2Mod r)) := by
          rw [hM_eq_prod]
          exact poly_gcd_prod_of_pairwise_isCoprime Finset.univ (polyEx2Mod (F := F))
            (fun _ _ _ _ h ↦ polyEx2_mod_pairwise_coprime h) (Quotient.out (x 1))
        rw [Fin.prod_univ_two (f := fun r ↦ gcd (Quotient.out (x 1)) (polyEx2Mod r))] at hsplit
        have hprod_X : Associated (gcd (Quotient.out (x 1)) (X ^ 2) *
            gcd (Quotient.out (x 1)) (X + 1)) X := hsplit.symm.trans hY2_M
        have hcop_X1 : IsCoprime (gcd (Quotient.out (x 1)) (X + 1)) X :=
          polyIsCoprime_of_dvd poly_isCoprime_X_X_add_one.symm (gcd_dvd_right _ _) dvd_rfl
        have hdvd_X : gcd (Quotient.out (x 1)) (X + 1) ∣ X :=
          dvd_trans (dvd_mul_left _ _) hprod_X.dvd
        have hunit1 : IsUnit (gcd (Quotient.out (x 1)) (X + 1)) :=
          isUnit_of_dvd_one (hcop_X1.dvd_of_dvd_mul_left (by rw [mul_one]; exact hdvd_X))
        fin_cases i
        · change Associated (gcd (Quotient.out (x 1)) (X ^ 2)) X
          exact (associated_mul_unit_right (gcd (Quotient.out (x 1)) (X ^ 2)) _
            hunit1).trans hprod_X
        · change Associated (gcd (Quotient.out (x 1)) (X + 1)) 1
          exact associated_one_iff_isUnit.mpr hunit1
  have hψ_bij : Function.Bijective ψ_map := by
    constructor
    · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      have hx1 := congrFun (congrArg Subtype.val heq) 1
      change (uU'⁻¹ : _) * mkM (C a₁ * X ^ 2 + C b₁ * X) =
        (uU'⁻¹ : _) * mkM (C a₂ * X ^ 2 + C b₂ * X) at hx1
      have hmk_eq : mkM (C a₁ * X ^ 2 + C b₁ * X) = mkM (C a₂ * X ^ 2 + C b₂ * X) := by
        simpa [← mul_assoc] using congrArg ((uU' : F[X] ⧸ Ideal.span {∏ i, polyEx2Mod i}) * ·) hx1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, polyEx2_prod] at hmk_eq
      have hdiff : C (a₁ - a₂) * X ^ 2 + C (b₁ - b₂) * X + C 0 =
          (C a₁ * X ^ 2 + C b₁ * X) - (C a₂ * X ^ 2 + C b₂ * X) := by simp; ring
      have hzero := hM_dvd_deg3 _ (hdeg_quad 0 (b₁ - b₂) (a₁ - a₂)) (hdiff.symm ▸ hmk_eq)
      have ha : a₁ = a₂ := sub_eq_zero.mp (by
        have h := congrArg (fun P : F[X] ↦ P.coeff 2) hzero
        simpa [← map_sub, coeff_X, coeff_X_pow, coeff_C_mul] using h)
      have hb : b₁ = b₂ := sub_eq_zero.mp (by
        have h := congrArg (fun P : F[X] ↦ P.coeff 1) hzero
        simpa [← map_sub, coeff_X, coeff_X_pow, coeff_C_mul] using h)
      exact Subtype.ext (Prod.ext ha hb)
    · rintro ⟨x, hx⟩
      obtain ⟨hx_sys, hx_gcd⟩ := mem_polyRestrictedLinearCongSysSet.mp hx
      rw [mem_polyLinearCongSysSet] at hx_sys
      set Y₂_raw : F[X] := (U * Quotient.out (x 1)) %ₘ M
      have hY2_deg : Y₂_raw.degree < M.degree := degree_modByMonic_lt _ hMm
      have hY2_mk : mkM Y₂_raw = mkM U * x 1 := by
        rw [← Ideal.Quotient.mk_out (x 1), ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine dvd_trans (dvd_of_eq hM_eq_prod.symm) ⟨-(U * Quotient.out (x 1) /ₘ M), ?_⟩
        have h := modByMonic_add_div (U * Quotient.out (x 1)) M; linear_combination h
      have hY2_repr : Y₂_raw = C (Y₂_raw.coeff 2) * X ^ 2 + C (Y₂_raw.coeff 1) * X +
          C (Y₂_raw.coeff 0) := by
        ext k
        by_cases hk : k ≤ 2
        · interval_cases k <;> simp [coeff_X, coeff_X_pow, coeff_C_mul]
        · have hk3 : 3 ≤ k := by omega
          have h0 : Y₂_raw.coeff k = 0 := coeff_eq_zero_of_degree_lt <|
            hY2_deg.trans_le (by rw [degree_eq_natDegree hM0, hMdeg]; exact Nat.cast_le.mpr hk3)
          simp [h0, coeff_X, coeff_X_pow, coeff_C_mul, coeff_C,
            (show (1 : ℕ) ≠ k by omega), (show k ≠ 2 by omega), (show k ≠ 0 by omega)]
      have hsum_M : M ∣ (Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1) := by
        have h1 : (X : F[X]) ^ 2 ∣ (Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1) := by
          have hrow0 := hx_sys 0
          simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hrow0
          have hY2_mod : (X : F[X]) ^ 2 ∣ Y₂_raw - (1 + X) * Quotient.out (x 1) := by
            have h1' : M ∣ Y₂_raw - U * Quotient.out (x 1) := by
              rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
                map_mul, Ideal.Quotient.mk_out]; exact hY2_mk
            have h2' := dvd_add (dvd_trans (dvd_mul_right _ _) h1')
              (dvd_mul_of_dvd_left hA1_0 (Quotient.out (x 1)))
            simpa [sub_mul] using h2'
          have heq : (Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1) =
              (Quotient.out (x 0) + (1 + X) * Quotient.out (x 1) - (C 3 * X + 1)) +
              (Y₂_raw - (1 + X) * Quotient.out (x 1)) := by ring
          rw [heq]; exact dvd_add hrow0 hY2_mod
        have h2 : (X + 1 : F[X]) ∣ (Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1) := by
          have hrow1 := hx_sys 1
          simp only [polyEx2Mod_def, polyEx2Coeff_def, polyEx2Rhs_def, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hrow1
          have hY2_mod : (X + 1 : F[X]) ∣ Y₂_raw - Quotient.out (x 1) := by
            have h1' : M ∣ Y₂_raw - U * Quotient.out (x 1) := by
              rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
                map_mul, Ideal.Quotient.mk_out]; exact hY2_mk
            have h2' := dvd_add (dvd_trans (dvd_mul_left _ _) h1')
              (dvd_mul_of_dvd_left hA1_1 (Quotient.out (x 1)))
            simpa [sub_mul] using h2'
          have heq : (Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1) =
              (Quotient.out (x 0) + Quotient.out (x 1) - (-C 2)) +
              (Y₂_raw - Quotient.out (x 1)) - ((C 3 * X + 1) - (-C 2)) := by ring
          rw [heq]; exact dvd_sub (dvd_add hrow1 hY2_mod) hB_1
        exact poly_isCoprime_X_X_add_one.pow_left.mul_dvd h1 h2
      have hY2_gcd_M : Associated (gcd Y₂_raw M) X := by
        have hsub : M ∣ Y₂_raw - U * Quotient.out (x 1) := by
          rw [hM_eq_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
            map_mul, Ideal.Quotient.mk_out]; exact hY2_mk
        rw [polyGcd_eq_of_dvd_sub hsub]
        have hgu : gcd (U * Quotient.out (x 1)) M = gcd (Quotient.out (x 1)) M := by
          rw [mul_comm]
          have hnorm : normalize (gcd (Quotient.out (x 1) * U) M) =
              normalize (gcd (Quotient.out (x 1)) M) :=
            polyNormalize_eq_of_associated (associated_of_dvd_dvd
              (dvd_gcd ((polyIsCoprime_of_dvd hU_cop.symm (gcd_dvd_right _ _)
                dvd_rfl).dvd_of_dvd_mul_right (gcd_dvd_left _ _)) (gcd_dvd_right _ _))
              (dvd_gcd (dvd_mul_of_dvd_left (gcd_dvd_left _ _) U) (gcd_dvd_right _ _)))
          rwa [normalize_gcd, normalize_gcd] at hnorm
        rw [hgu]
        have hsplit : Associated (gcd (Quotient.out (x 1)) M)
            (∏ i, gcd (Quotient.out (x 1)) (polyEx2Mod i)) := by
          rw [hM_eq_prod]
          exact poly_gcd_prod_of_pairwise_isCoprime Finset.univ (polyEx2Mod (F := F))
            (fun _ _ _ _ h ↦ polyEx2_mod_pairwise_coprime h) (Quotient.out (x 1))
        rw [Fin.prod_univ_two (f := fun i ↦ gcd (Quotient.out (x 1)) (polyEx2Mod i))] at hsplit
        exact hsplit.trans (by simpa [polyEx2Restr_def] using (hx_gcd 0 1).mul_mul (hx_gcd 1 1))
      have hY1_gcd_M : Associated (gcd ((C 3 * X + 1) - Y₂_raw) M) 1 := by
        have hsub : M ∣ ((C 3 * X + 1) - Y₂_raw) - Quotient.out (x 0) := by
          have : ((C 3 * X + 1) - Y₂_raw) - Quotient.out (x 0) =
              -((Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1)) := by ring
          rw [this]; exact dvd_neg.mpr hsum_M
        rw [polyGcd_eq_of_dvd_sub hsub]
        have hsplit : Associated (gcd (Quotient.out (x 0)) M)
            (∏ i, gcd (Quotient.out (x 0)) (polyEx2Mod i)) := by
          rw [hM_eq_prod]
          exact poly_gcd_prod_of_pairwise_isCoprime Finset.univ (polyEx2Mod (F := F))
            (fun _ _ _ _ h ↦ polyEx2_mod_pairwise_coprime h) (Quotient.out (x 0))
        rw [Fin.prod_univ_two (f := fun i ↦ gcd (Quotient.out (x 0)) (polyEx2Mod i))] at hsplit
        exact hsplit.trans (by simpa [polyEx2Restr_def] using (hx_gcd 0 0).mul_mul (hx_gcd 1 0))
      have hX_dvd_Y2 : X ∣ Y₂_raw := hY2_gcd_M.dvd_iff_dvd_left.mp (gcd_dvd_left _ _)
      have hc0 : Y₂_raw.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact (poly_X_dvd_iff Y₂_raw).mp hX_dvd_Y2
      have hY2_eq : Y₂_raw = C (Y₂_raw.coeff 2) * X ^ 2 + C (Y₂_raw.coeff 1) * X := by
        conv_lhs => rw [hY2_repr, hc0, map_zero, add_zero]
      set a : F := Y₂_raw.coeff 2
      set b : F := Y₂_raw.coeff 1
      have hb0 : b ≠ 0 := by
        intro hb
        have hX2_dvd : X ^ 2 ∣ Y₂_raw := by rw [poly_X_sq_dvd_iff]; exact ⟨hc0, hb⟩
        have hX2_X : X ^ 2 ∣ X := hY2_gcd_M.dvd_iff_dvd_right.mp
          (dvd_gcd hX2_dvd (dvd_mul_right _ _))
        have hdeg := natDegree_le_of_dvd hX2_X hX0
        rw [natDegree_X_pow, natDegree_X] at hdeg; omega
      have hab : a ≠ b := by
        intro heq
        have hX1_dvd : X + 1 ∣ Y₂_raw := by
          rw [poly_X_add_one_dvd_iff, hY2_eq]; simp [eval_add, eval_mul, eval_pow, heq]
        have hX1_X : X + 1 ∣ X := hY2_gcd_M.dvd_iff_dvd_right.mp
          (dvd_gcd hX1_dvd (dvd_mul_left _ _))
        exact poly_irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one <| by
          obtain ⟨u, v, huv⟩ := poly_isCoprime_X_X_add_one (F := F)
          conv_rhs => rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right hX1_X u) (dvd_mul_left _ v))
      have hba2 : b ≠ a + 2 := by
        intro heq
        have hX1_dvd : X + 1 ∣ (C 3 * X + 1) - Y₂_raw := by
          rw [poly_X_add_one_dvd_iff, hY2_eq]
          have hev : ((C 3 * X + 1) - (C a * X ^ 2 + C b * X)).eval (-1) = b - (a + 2) := by
            simp [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
          rw [hev, heq, sub_self]
        have hX1_u : X + 1 ∣ 1 := hY1_gcd_M.dvd_iff_dvd_right.mp
          (dvd_gcd hX1_dvd (dvd_mul_left _ _))
        exact poly_irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one hX1_u)
      have hmem : (a, b) ∈ S_ab :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, hab, hba2⟩
      refine ⟨⟨(a, b), hmem⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      fin_cases j
      · have hmk0 : mkM (Quotient.out (x 0)) = x 0 := Ideal.Quotient.mk_out (x 0)
        change mkM ((C 3 * X + 1) - (C a * X ^ 2 + C b * X)) = x 0
        rw [← hmk0, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine dvd_trans (dvd_of_eq hM_eq_prod.symm) ?_
        rw [← hY2_eq]
        have heq : (C 3 * X + 1) - Y₂_raw - Quotient.out (x 0) =
            -((Quotient.out (x 0) + Y₂_raw) - (C 3 * X + 1)) := by ring
        rw [heq]; exact dvd_neg.mpr hsum_M
      · change (uU'⁻¹ : _) * mkM (C a * X ^ 2 + C b * X) = x 1
        rw [← hY2_eq, hY2_mk, ← huU', ← mul_assoc, Units.inv_mul, one_mul]
  -- Step 2: Explicit case split of S_ab by a = 0, a ∉ {0, -2}, and a = -2:
  -- |S_ab| = (q - 2) + (q - 2)(q - 3) + (q - 2) = (q - 1)(q - 2)
  have hS_card : S_ab.card = (Fintype.card F - 1) * (Fintype.card F - 2) := by
    have hneg2_ne0 : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
    have hq3 : 3 ≤ Fintype.card F := by
      have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hne2 : Fintype.card F ≠ 2 := by
        intro hc2
        have h1 : ringChar F ∣ Fintype.card F := ringChar.dvd (by simp)
        rw [hc2] at h1
        have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
        have h2eq : ringChar F = 2 :=
          (Nat.dvd_prime Nat.prime_two).mp h1 |>.resolve_left hp.ne_one
        have : CharP F 2 := h2eq ▸ ringChar.charP F
        exact h2 (by exact_mod_cast CharP.cast_eq_zero F 2)
      omega
    have hfib : S_ab.card = ∑ a : F,
        (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ a ≠ b ∧ b ≠ a + 2).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.card_nbij Prod.snd
        (fun ⟨a', b⟩ h ↦ by
          simp only [S_ab, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rcases h with ⟨h1, rfl⟩; exact h1)
        (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) hb)
        (fun b hb ↦ ⟨(a, b), Finset.mem_coe.mpr (by
          simp only [S_ab, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ⟨hb, trivial⟩), rfl⟩)
    have hrow : ∀ a : F, (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ a ≠ b ∧ b ≠ a + 2).card =
        if a = 0 ∨ a = -2 then Fintype.card F - 2 else Fintype.card F - 3 := by
      intro a
      have hset : (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ a ≠ b ∧ b ≠ a + 2) =
          Finset.univ \ ({0, a, a + 2} : Finset F) := by
        ext b; simp [ne_comm]
      rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      split_ifs with ha
      · rcases ha with rfl | rfl
        · have hpair : ({0, 0, 0 + 2} : Finset F) = {0, 2} := by ext x; simp
          rw [hpair, Finset.card_pair h2.symm]
        · have hpair : ({0, -2, -2 + 2} : Finset F) = {0, -2} := by ext x; simp; tauto
          rw [hpair, Finset.card_pair hneg2_ne0.symm]
      · push Not at ha
        have ha2_ne0 : a + 2 ≠ 0 := fun h ↦ ha.2 (eq_neg_of_add_eq_zero_left h)
        have ha_ne_a2 : a ≠ a + 2 := fun h ↦ h2 (by linear_combination -h)
        rw [Finset.card_insert_of_notMem (by simp [ha.1.symm, ha2_ne0.symm]),
          Finset.card_pair ha_ne_a2]
    rw [hfib, Finset.sum_congr rfl fun a _ ↦ hrow a,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h2elem : (Finset.univ.filter fun a : F ↦ a = 0 ∨ a = -2) = {0, -2} := by
      ext a; simp
    have hcard_2 : (Finset.univ.filter fun a : F ↦ a = 0 ∨ a = -2).card = 2 := by
      rw [h2elem, Finset.card_pair hneg2_ne0.symm]
    have hcard_rest : (Finset.univ.filter fun a : F ↦ ¬(a = 0 ∨ a = -2)).card =
        Fintype.card F - 2 := by
      have hset : (Finset.univ.filter fun a : F ↦ ¬(a = 0 ∨ a = -2)) =
          Finset.univ \ ({0, -2} : Finset F) := by ext a; simp
      rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hneg2_ne0.symm]
    rw [hcard_2, hcard_rest]
    zify [show 1 ≤ Fintype.card F by omega, show 2 ≤ Fintype.card F by omega, hq3]
    ring
  rw [polyRestrictedLinearCongSysCount_def, ← Nat.card_congr (Equiv.ofBijective ψ_map hψ_bij),
    Nat.card_eq_fintype_card, Fintype.card_coe, hS_card, Nat.card_eq_fintype_card]

end Papers.arxiv_2403_01914
