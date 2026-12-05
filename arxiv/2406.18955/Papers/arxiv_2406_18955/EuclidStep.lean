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

public import Papers.arxiv_2406_18955.KeyReduction
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Modular Remainders and Base-Case Reductions for Euclid Recursion

This module formalizes the Section 3.4 building blocks of *A Fast Algorithm for Denumerants with
Three Variables* (`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.remQuo`, `Papers.arxiv_2406_18955.remExp`: Euclidean quotient and
  positive remainder `rem*` (`0 < r ≤ a`) modulo `1 - z^h λ^a`.
- `Papers.arxiv_2406_18955.sremQuo`, `Papers.arxiv_2406_18955.sremExp`: signed quotient and
  symmetric remainder `srem*` (`-a/2 < r ≤ a/2`).
- `Papers.arxiv_2406_18955.F_term`: generalized three-factor underlined constant term
  (`main.tex`), with base cases `F_term_zero` (`a = 0`) and `F_term_one`
  (`a = 1`).
- `Papers.arxiv_2406_18955.SimpleRatTerm`, `Papers.arxiv_2406_18955.evalSimpleTerm`: simple
  two-factor rational term `(z^{m₁} - z^{m₂}) / ((1 - z^ω)(1 - z^θ))`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.4 (`\label{ToZZNeed22}`, `rem*`, `srem*`): `remQuo`, `remExp`, `sremQuo`,
    `sremExp`, `F_term`, `F_term_zero`, `F_term_one`.
  - Section 3.4–3.5: `SimpleRatTerm`, `evalSimpleTerm`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped RatFunc

namespace Papers.arxiv_2406_18955

section ModularRemainders

/-- Quotient `ℓ` in the positive-remainder representation `rem*(λ^m, 1 - z^h λ^a, λ)` with
`m = ℓ * a + r` and `0 < r ≤ a`. -/
def remQuo (a : ℕ) (m : ℤ) : ℤ := (m - 1) / (a : ℤ)

theorem remQuo_def (a : ℕ) (m : ℤ) : remQuo a m = (m - 1) / (a : ℤ) := by
  dsimp only [remQuo]

/-- Remainder `r` in `rem*(λ^m, 1 - z^h λ^a, λ)` satisfying `0 < r ≤ a` when `0 < a`. -/
def remExp (a : ℕ) (m : ℤ) : ℤ := (m - 1) % (a : ℤ) + 1

theorem remExp_def (a : ℕ) (m : ℤ) : remExp a m = (m - 1) % (a : ℤ) + 1 := by
  dsimp only [remExp]

theorem remQuo_mul_add_remExp (a : ℕ) (m : ℤ) :
    remQuo a m * (a : ℤ) + remExp a m = m := by
  dsimp only [remQuo, remExp]
  have h := Int.ediv_mul_add_emod (m - 1) (a : ℤ)
  linarith

theorem remExp_pos {a : ℕ} (ha : 0 < a) (m : ℤ) : 0 < remExp a m := by
  dsimp only [remExp]
  have ha0 : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hmod := Int.emod_nonneg (m - 1) ha0.ne'
  omega

theorem remExp_le {a : ℕ} (ha : 0 < a) (m : ℤ) : remExp a m ≤ (a : ℤ) := by
  dsimp only [remExp]
  have ha0 : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hmod := Int.emod_lt_of_pos (m - 1) ha0
  omega

/-- Quotient `ℓ` in the signed-remainder representation `srem*(λ^m, 1 - z^h λ^a, λ)` with
`m = ℓ * a + r` and `-a / 2 < r ≤ a / 2`. -/
def sremQuo (a : ℕ) (m : ℤ) : ℤ :=
  if 2 * (m % (a : ℤ)) ≤ (a : ℤ) then m / (a : ℤ) else m / (a : ℤ) + 1

theorem sremQuo_def (a : ℕ) (m : ℤ) :
    sremQuo a m = if 2 * (m % (a : ℤ)) ≤ (a : ℤ) then m / (a : ℤ) else m / (a : ℤ) + 1 := by
  dsimp only [sremQuo]

/-- Signed remainder `r` in `srem*(λ^m, 1 - z^h λ^a, λ)` satisfying `-a / 2 < r ≤ a / 2`. -/
def sremExp (a : ℕ) (m : ℤ) : ℤ :=
  if 2 * (m % (a : ℤ)) ≤ (a : ℤ) then m % (a : ℤ) else m % (a : ℤ) - (a : ℤ)

theorem sremExp_def (a : ℕ) (m : ℤ) :
    sremExp a m = if 2 * (m % (a : ℤ)) ≤ (a : ℤ) then m % (a : ℤ) else m % (a : ℤ) - (a : ℤ) := by
  dsimp only [sremExp]

theorem sremQuo_mul_add_sremExp (a : ℕ) (m : ℤ) :
    sremQuo a m * (a : ℤ) + sremExp a m = m := by
  dsimp only [sremQuo, sremExp]
  have h := Int.ediv_mul_add_emod m (a : ℤ)
  split_ifs <;> linarith

theorem sremExp_bounds {a : ℕ} (ha : 0 < a) (m : ℤ) :
    -(a : ℤ) < 2 * sremExp a m ∧ 2 * sremExp a m ≤ (a : ℤ) := by
  dsimp only [sremExp]
  have ha0 : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hnonneg := Int.emod_nonneg m ha0.ne'
  have hlt := Int.emod_lt_of_pos m ha0
  split_ifs with h <;> omega

theorem sremExp_natAbs_le_half {a : ℕ} (ha : 0 < a) (m : ℤ) :
    (sremExp a m).natAbs ≤ a / 2 := by
  obtain ⟨hlo, hhi⟩ := sremExp_bounds ha m
  omega

end ModularRemainders

section FTermAndHelpers

/-- Generalized three-factor underlined constant term:
`CT_λ (λ^{r₁} z^{m₁} - λ^{r₂} z^{m₂}) / ((1 - λ^a z^α)_underlined (1 - λ z^γ)(1 - λ^c z^β))`. -/
noncomputable def F_term {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) : K :=
  RatFunc.underlinedConstTerm a (zPow χ α)
    (((RatFunc.X : K⟮X⟯) ^ r₁ * RatFunc.C (zPow χ m₁) -
      (RatFunc.X : K⟮X⟯) ^ r₂ * RatFunc.C (zPow χ m₂)) /
      ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
        (1 - RatFunc.C (zPow χ β) * (RatFunc.X : K⟮X⟯) ^ c)))

theorem F_term_def {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) :
    F_term χ a α γ β m₁ m₂ c r₁ r₂ =
      RatFunc.underlinedConstTerm a (zPow χ α)
        (((RatFunc.X : K⟮X⟯) ^ r₁ * RatFunc.C (zPow χ m₁) -
          (RatFunc.X : K⟮X⟯) ^ r₂ * RatFunc.C (zPow χ m₂)) /
          ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
            (1 - RatFunc.C (zPow χ β) * (RatFunc.X : K⟮X⟯) ^ c))) := by
  dsimp only [F_term]

@[simp]
theorem F_term_zero {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) :
    F_term χ 0 α γ β m₁ m₂ c r₁ r₂ = 0 := by
  dsimp only [F_term]
  exact RatFunc.underlinedConstTerm_zero_left _ _

/-- Simple rational function `(z^{m₁} - z^{m₂}) / ((1 - z^ω)(1 - z^θ))` occurring as a term
in `\label{FiniteZZ}`. -/
@[ext]
structure SimpleRatTerm where
  /-- Exponent vector `m₁` of the positive numerator term `z^{m₁}`. -/
  m₁ : Fin 3 → ℚ
  /-- Exponent vector `m₂` of the subtracted numerator term `z^{m₂}`. -/
  m₂ : Fin 3 → ℚ
  /-- Exponent vector `ω` of the first denominator factor `1 - z^ω`. -/
  ω : Fin 3 → ℚ
  /-- Exponent vector `θ` of the second denominator factor `1 - z^θ`. -/
  θ : Fin 3 → ℚ
  deriving DecidableEq

/-- Evaluate a `SimpleRatTerm` under a character `χ : Multiplicative (Fin 3 → ℚ) →* Kˣ`. -/
noncomputable def evalSimpleTerm {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) (t : SimpleRatTerm) : K :=
  (zPow χ t.m₁ - zPow χ t.m₂) / ((1 - zPow χ t.ω) * (1 - zPow χ t.θ))

theorem evalSimpleTerm_def {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) (t : SimpleRatTerm) :
    evalSimpleTerm χ t =
      (zPow χ t.m₁ - zPow χ t.m₂) / ((1 - zPow χ t.ω) * (1 - zPow χ t.θ)) := by
  dsimp only [evalSimpleTerm]

theorem one_sub_C_mul_X_pow_ne_zero {K : Type*} [Field K] (z : K) {n : ℕ}
    (hn : n = 0 → z ≠ 1) : 1 - Polynomial.C z * Polynomial.X ^ n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero, mul_one, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, sub_eq_zero] at hc
    exact hn rfl hc.symm
  · simp [Ne.symm hn0] at hc

theorem one_sub_C_mul_X_pow_dvd_X_pow_sub {K : Type*} [Field K] {a : ℕ}
    {w : K} (hw : w ≠ 0) {k r ℓ : ℤ} (hkr : k = ℓ * (a : ℤ) + r)
    (s : ℕ) (hks : 0 ≤ k + (s : ℤ)) (hrs : 0 ≤ r + (s : ℤ)) :
    (1 - Polynomial.C w * Polynomial.X ^ a) ∣
      (Polynomial.X ^ (k + (s : ℤ)).toNat -
        Polynomial.C (w ^ (-ℓ)) * Polynomial.X ^ (r + (s : ℤ)).toNat) := by
  by_cases hℓ : 0 ≤ ℓ
  · let p : ℕ := ℓ.toNat
    have hp : (p : ℤ) = ℓ := by omega
    have hexp : (k + (s : ℤ)).toNat = (r + (s : ℤ)).toNat + p * a := by
      zify; rw [Int.toNat_of_nonneg hks, Int.toNat_of_nonneg hrs, hkr, hp]; ring
    have hw_neg : w ^ (-ℓ) = (w ^ p)⁻¹ := by rw [← hp, zpow_neg, zpow_natCast]
    have hwp : w ^ p ≠ 0 := pow_ne_zero p hw
    have hprod : Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat *
        (Polynomial.C (w ^ p) * Polynomial.X ^ (p * a)) =
        Polynomial.X ^ (r + (s : ℤ)).toNat * Polynomial.X ^ (p * a) := by
      calc
        Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat *
            (Polynomial.C (w ^ p) * Polynomial.X ^ (p * a))
            = (Polynomial.C (w ^ p)⁻¹ * Polynomial.C (w ^ p)) *
                (Polynomial.X ^ (r + (s : ℤ)).toNat * Polynomial.X ^ (p * a)) := by ring
        _ = Polynomial.X ^ (r + (s : ℤ)).toNat * Polynomial.X ^ (p * a) := by
              rw [← map_mul, inv_mul_cancel₀ hwp, map_one, one_mul]
    have hfact : Polynomial.X ^ (k + (s : ℤ)).toNat -
        Polynomial.C (w ^ (-ℓ)) * Polynomial.X ^ (r + (s : ℤ)).toNat =
        -Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat *
          (1 - (Polynomial.C w * Polynomial.X ^ a) ^ p) := by
      rw [hexp, pow_add, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm a p, hw_neg]
      calc
        Polynomial.X ^ (r + (s : ℤ)).toNat * Polynomial.X ^ (p * a) -
            Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat
            = Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat *
                (Polynomial.C (w ^ p) * Polynomial.X ^ (p * a) - 1) := by
              rw [mul_sub, mul_one, hprod]
        _ = -Polynomial.C (w ^ p)⁻¹ * Polynomial.X ^ (r + (s : ℤ)).toNat *
              (1 - Polynomial.C (w ^ p) * Polynomial.X ^ (p * a)) := by ring
    rw [hfact]
    refine dvd_mul_of_dvd_right ?_ _
    exact ⟨∑ j ∈ Finset.range p, (Polynomial.C w * Polynomial.X ^ a) ^ j,
      (mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) p).symm⟩
  · push Not at hℓ
    let p : ℕ := (-ℓ).toNat
    have hp : (p : ℤ) = -ℓ := by omega
    have hexp : (r + (s : ℤ)).toNat = (k + (s : ℤ)).toNat + p * a := by
      zify; rw [Int.toNat_of_nonneg hks, Int.toNat_of_nonneg hrs, hkr]
      have hℓ' : ℓ = -(p : ℤ) := by omega
      rw [hℓ']; ring
    have hw_neg : w ^ (-ℓ) = w ^ p := by rw [← hp, zpow_natCast]
    have hfact : Polynomial.X ^ (k + (s : ℤ)).toNat -
        Polynomial.C (w ^ (-ℓ)) * Polynomial.X ^ (r + (s : ℤ)).toNat =
        Polynomial.X ^ (k + (s : ℤ)).toNat * (1 - (Polynomial.C w * Polynomial.X ^ a) ^ p) := by
      rw [hexp, pow_add, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm a p, hw_neg]
      ring
    rw [hfact]
    refine dvd_mul_of_dvd_right ?_ _
    exact ⟨∑ j ∈ Finset.range p, (Polynomial.C w * Polynomial.X ^ a) ^ j,
      (mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) p).symm⟩

/-- Base case `a = 1` of `F_term` (`main.tex` lines 362–366). -/
theorem F_term_one {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ)
    (hγ : zPow χ γ ≠ zPow χ α) (hβ : zPow χ β ≠ zPow χ α ^ c) :
    F_term χ 1 α γ β m₁ m₂ c r₁ r₂ =
      (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)) /
        ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α))) := by
  let zα := zPow χ α
  let zγ := zPow χ γ
  let zβ := zPow χ β
  have hzα : zα ≠ 0 := zPow_ne_zero χ α
  have h1γ : 1 - zPow χ (γ - α) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, zPow_sub, ne_eq, div_eq_one_iff_eq hzα]
    exact hγ
  have h1β : 1 - zPow χ (β - (c : ℤ) • α) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, zPow_sub, zPow_zsmul, ne_eq,
      div_eq_one_iff_eq (zpow_ne_zero _ hzα), zpow_natCast]
    exact hβ
  let s : ℕ := max (-r₁).toNat (-r₂).toNat
  let D : K[X] := 1 - Polynomial.C zα * Polynomial.X
  let U : K[X] := Polynomial.X ^ (r₁ + s).toNat * Polynomial.C (zPow χ m₁) -
    Polynomial.X ^ (r₂ + s).toNat * Polynomial.C (zPow χ m₂)
  let V : K[X] := Polynomial.X ^ s *
    ((1 - Polynomial.C zγ * Polynomial.X) * (1 - Polynomial.C zβ * Polynomial.X ^ c))
  have hs1 : 0 ≤ r₁ + (s : ℤ) := by omega
  have hs2 : 0 ≤ r₂ + (s : ℤ) := by omega
  have hXrf : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
  have hF_rep :
      (((RatFunc.X : K⟮X⟯) ^ r₁ * RatFunc.C (zPow χ m₁) -
        (RatFunc.X : K⟮X⟯) ^ r₂ * RatFunc.C (zPow χ m₂)) /
        ((1 - RatFunc.C zγ * (RatFunc.X : K⟮X⟯)) *
          (1 - RatFunc.C zβ * (RatFunc.X : K⟮X⟯) ^ c))) =
        algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V := by
    dsimp [U, V]
    simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have hX1 : (RatFunc.X : K⟮X⟯) ^ (r₁ + s).toNat =
        (RatFunc.X : K⟮X⟯) ^ r₁ * (RatFunc.X : K⟮X⟯) ^ s := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hs1, zpow_add₀ hXrf, zpow_natCast]
    have hX2 : (RatFunc.X : K⟮X⟯) ^ (r₂ + s).toNat =
        (RatFunc.X : K⟮X⟯) ^ r₂ * (RatFunc.X : K⟮X⟯) ^ s := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hs2, zpow_add₀ hXrf, zpow_natCast]
    rw [hX1, hX2]
    field_simp [pow_ne_zero s hXrf]
  have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero s Polynomial.X_ne_zero)
    (mul_ne_zero (by simpa only [pow_one] using one_sub_C_mul_X_pow_ne_zero zγ (n := 1) (by omega))
      (one_sub_C_mul_X_pow_ne_zero zβ fun hc0 ↦ by subst hc0; simpa [zβ] using hβ))
  have hcop_V : IsCoprime V D := by
    refine IsCoprime.mul_left
      (by simpa only [pow_one] using
        Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow s Nat.zero_lt_one zα)
      (IsCoprime.mul_left ?_ ?_)
    · have hp : IsCoprime (1 - Polynomial.C zγ * Polynomial.X ^ 1)
          (1 - Polynomial.C zα * Polynomial.X ^ 1) :=
        Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hγ)
      simpa only [D, pow_one] using hp
    · have hp : IsCoprime (1 - Polynomial.C zβ * Polynomial.X ^ c)
          (1 - Polynomial.C zα * Polynomial.X ^ 1) :=
        Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hβ)
      simpa only [D, pow_one] using hp
  let c₀ : K := (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)) /
    ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α)))
  have hU_congr : D ∣ U - Polynomial.C c₀ * V := by
    have hD_pow : D = 1 - Polynomial.C zα * Polynomial.X ^ 1 := by simp [D]
    have hX_s : D ∣ Polynomial.X ^ s - Polynomial.C (zα ^ (-(s : ℤ))) := by
      have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzα
        (show (s : ℤ) = (s : ℤ) * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
      simpa [← hD_pow] using h
    have hd_r1 : D ∣ Polynomial.X ^ (r₁ + s).toNat -
        Polynomial.C (zα ^ (-r₁)) * Polynomial.X ^ s := by
      have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzα
        (show r₁ = r₁ * (1 : ℤ) + 0 by ring) s hs1 (by omega)
      rw [zero_add, Int.toNat_natCast] at h
      simpa [← hD_pow] using h
    have hd_r2 : D ∣ Polynomial.X ^ (r₂ + s).toNat -
        Polynomial.C (zα ^ (-r₂)) * Polynomial.X ^ s := by
      have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzα
        (show r₂ = r₂ * (1 : ℤ) + 0 by ring) s hs2 (by omega)
      rw [zero_add, Int.toNat_natCast] at h
      simpa [← hD_pow] using h
    have hd_γ : D ∣ (1 - Polynomial.C zγ * Polynomial.X) -
        Polynomial.C (1 - zPow χ (γ - α)) := by
      have hsub : (1 - Polynomial.C zγ * Polynomial.X) - Polynomial.C (1 - zPow χ (γ - α)) =
          Polynomial.C (zPow χ (γ - α)) * D := by
        dsimp [D]
        rw [zPow_sub, map_sub, map_one]
        have heq : zPow χ γ / zPow χ α * zα = zγ := div_mul_cancel₀ _ hzα
        calc
          1 - Polynomial.C zγ * Polynomial.X - (1 - Polynomial.C (zPow χ γ / zPow χ α))
              = Polynomial.C (zPow χ γ / zPow χ α) -
                  Polynomial.C (zPow χ γ / zPow χ α * zα) * Polynomial.X := by rw [heq]; ring
          _ = Polynomial.C (zPow χ γ / zPow χ α) * (1 - Polynomial.C zα * Polynomial.X) := by
                rw [map_mul]; ring
      rw [hsub]
      exact dvd_mul_left D _
    have hd_β : D ∣ (1 - Polynomial.C zβ * Polynomial.X ^ c) -
        Polynomial.C (1 - zPow χ (β - (c : ℤ) • α)) := by
      have hd_Xc : D ∣ Polynomial.X ^ c - Polynomial.C (zα ^ (-(c : ℤ))) := by
        have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzα
          (show (c : ℤ) = (c : ℤ) * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
        simpa [← hD_pow] using h
      have hsub : (1 - Polynomial.C zβ * Polynomial.X ^ c) -
          Polynomial.C (1 - zPow χ (β - (c : ℤ) • α)) =
          -Polynomial.C zβ * (Polynomial.X ^ c - Polynomial.C (zα ^ (-(c : ℤ)))) := by
        have hβ_eq : zPow χ (β - (c : ℤ) • α) = zβ * zα ^ (-(c : ℤ)) := by
          rw [zPow_sub, zPow_zsmul, zpow_neg, div_eq_mul_inv]
        rw [hβ_eq, map_sub, map_one, map_mul]; ring
      rw [hsub]
      exact dvd_mul_of_dvd_right hd_Xc _
    let u₀ : K := zα ^ (-(s : ℤ)) * (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α))
    let v₀ : K := zα ^ (-(s : ℤ)) * ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α)))
    have hU_congr0 : D ∣ U - Polynomial.C u₀ := by
      have hm1 : zα ^ (-r₁) * zPow χ m₁ = zPow χ (m₁ - r₁ • α) := by
        rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
      have hm2 : zα ^ (-r₂) * zPow χ m₂ = zPow χ (m₂ - r₂ • α) := by
        rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
      have h12 := dvd_sub (dvd_mul_of_dvd_left hd_r1 (Polynomial.C (zPow χ m₁)))
        (dvd_mul_of_dvd_left hd_r2 (Polynomial.C (zPow χ m₂)))
      have hpoly1 : (Polynomial.X ^ (r₁ + s).toNat - Polynomial.C (zα ^ (-r₁)) * Polynomial.X ^ s) *
            Polynomial.C (zPow χ m₁) -
          (Polynomial.X ^ (r₂ + s).toNat - Polynomial.C (zα ^ (-r₂)) * Polynomial.X ^ s) *
            Polynomial.C (zPow χ m₂) =
          U - Polynomial.C (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)) * Polynomial.X ^ s := by
        dsimp [U]; rw [← hm1, ← hm2, map_sub, map_mul, map_mul]; ring
      rw [hpoly1] at h12
      have hXs' := dvd_mul_of_dvd_right hX_s
        (Polynomial.C (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)))
      have hpoly2 : Polynomial.C (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)) *
          (Polynomial.X ^ s - Polynomial.C (zα ^ (-(s : ℤ)))) =
          Polynomial.C (zPow χ (m₁ - r₁ • α) - zPow χ (m₂ - r₂ • α)) * Polynomial.X ^ s -
            Polynomial.C u₀ := by
        dsimp [u₀]; rw [map_mul]; ring
      rw [hpoly2] at hXs'
      simpa using dvd_add h12 hXs'
    have hV_congr0 : D ∣ V - Polynomial.C v₀ := by
      have hprod := dvd_add (dvd_mul_of_dvd_left hd_γ (1 - Polynomial.C zβ * Polynomial.X ^ c))
        (dvd_mul_of_dvd_right hd_β (Polynomial.C (1 - zPow χ (γ - α))))
      have hpoly1 : ((1 - Polynomial.C zγ * Polynomial.X) - Polynomial.C (1 - zPow χ (γ - α))) *
            (1 - Polynomial.C zβ * Polynomial.X ^ c) +
          Polynomial.C (1 - zPow χ (γ - α)) *
            ((1 - Polynomial.C zβ * Polynomial.X ^ c) -
              Polynomial.C (1 - zPow χ (β - (c : ℤ) • α))) =
          (1 - Polynomial.C zγ * Polynomial.X) * (1 - Polynomial.C zβ * Polynomial.X ^ c) -
            Polynomial.C ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α))) := by
        rw [map_mul]; ring
      rw [hpoly1] at hprod
      have hadd := dvd_add (dvd_mul_of_dvd_right hprod (Polynomial.X ^ s))
        (dvd_mul_of_dvd_left hX_s
          (Polynomial.C ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α)))))
      have hpoly2 : Polynomial.X ^ s * ((1 - Polynomial.C zγ * Polynomial.X) *
            (1 - Polynomial.C zβ * Polynomial.X ^ c) -
            Polynomial.C ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α)))) +
          (Polynomial.X ^ s - Polynomial.C (zα ^ (-(s : ℤ)))) *
            Polynomial.C ((1 - zPow χ (γ - α)) * (1 - zPow χ (β - (c : ℤ) • α))) =
          V - Polynomial.C v₀ := by
        dsimp [V, v₀]; simp only [map_mul]; ring
      rwa [hpoly2] at hadd
    have hc0_eq : c₀ * v₀ = u₀ := by
      dsimp [c₀, u₀, v₀]; field_simp [zpow_ne_zero (-(s : ℤ)) hzα, h1γ, h1β]
    have hdiff := dvd_sub hU_congr0 (dvd_mul_of_dvd_right hV_congr0 (Polynomial.C c₀))
    rwa [show U - Polynomial.C u₀ - Polynomial.C c₀ * (V - Polynomial.C v₀) =
      U - Polynomial.C c₀ * V by rw [mul_sub, ← map_mul, hc0_eq]; ring] at hdiff
  dsimp only [F_term]
  have hcop_V' : IsCoprime V (1 - Polynomial.C zα * Polynomial.X ^ 1) := by
    simpa only [D, pow_one] using hcop_V
  have hU_congr' : (1 - Polynomial.C zα * Polynomial.X ^ 1) ∣ U - Polynomial.C c₀ * V := by
    simpa only [D, pow_one] using hU_congr
  rw [RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd (A := Polynomial.C c₀) Nat.zero_lt_one hzα
    hV_ne hF_rep hcop_V' (by simp) hU_congr', Polynomial.eval_C]

end FTermAndHelpers

section LinearIndependenceHelpers

theorem intCast_smul_fin3 (k : ℤ) (v : Fin 3 → ℚ) : (k : ℚ) • v = k • v := by
  ext i; simp

theorem natCast_smul_fin3 (k : ℕ) (v : Fin 3 → ℚ) : (k : ℚ) • v = k • v := by
  ext i; simp

theorem linearIndependent_fin3_elem {α γ β : Fin 3 → ℚ}
    (hlin : LinearIndependent ℚ ![α, γ, β]) (β' : Fin 3 → ℚ)
    (hβ' : ∃ c₁ c₂ : ℚ, β' = β - c₁ • α - c₂ • γ ∨ β' = -(β - c₁ • α - c₂ • γ)) :
    LinearIndependent ℚ ![β', γ, α] := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg
  rcases hβ' with ⟨c₁, c₂, rfl | rfl⟩
  · have hcomb : (g 2 - g 0 * c₁) • α + (g 1 - g 0 * c₂) • γ + g 0 • β = 0 := by
      calc
        (g 2 - g 0 * c₁) • α + (g 1 - g 0 * c₂) • γ + g 0 • β
            = g 0 • (β - c₁ • α - c₂ • γ) + g 1 • γ + g 2 • α := by ext i; simp; ring
        _ = ∑ i : Fin 3, g i • ![β - c₁ • α - c₂ • γ, γ, α] i := by simp [Fin.sum_univ_three]
        _ = 0 := hg
    have hg' := hlin ![g 2 - g 0 * c₁, g 1 - g 0 * c₂, g 0] (by
      simpa [Fin.sum_univ_three] using hcomb)
    have h0 : g 0 = 0 := by simpa using hg' 2
    have h1 : g 1 = 0 := by simpa [h0] using hg' 1
    have h2 : g 2 = 0 := by simpa [h0] using hg' 0
    intro i; fin_cases i <;> assumption
  · have hcomb : (g 2 + g 0 * c₁) • α + (g 1 + g 0 * c₂) • γ + (-g 0) • β = 0 := by
      calc
        (g 2 + g 0 * c₁) • α + (g 1 + g 0 * c₂) • γ + (-g 0) • β
            = g 0 • -(β - c₁ • α - c₂ • γ) + g 1 • γ + g 2 • α := by ext i; simp; ring
        _ = ∑ i : Fin 3, g i • ![-(β - c₁ • α - c₂ • γ), γ, α] i := by
              simp [Fin.sum_univ_three]
        _ = 0 := hg
    have hg' := hlin ![g 2 + g 0 * c₁, g 1 + g 0 * c₂, -g 0] (by
      simpa [Fin.sum_univ_three] using hcomb)
    have h0 : g 0 = 0 := by
      have ht : -g 0 = 0 := by simpa using hg' 2
      linarith
    have h1 : g 1 = 0 := by simpa [h0] using hg' 1
    have h2 : g 2 = 0 := by simpa [h0] using hg' 0
    intro i; fin_cases i <;> assumption

theorem linearIndependent_fin3_ne_comb {α γ β : Fin 3 → ℚ}
    (hlin : LinearIndependent ℚ ![α, γ, β]) (c₀ c₁ c₂ : ℚ)
    (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    c₀ • α + c₁ • γ + c₂ • β ≠ 0 := by
  intro h0
  rw [Fintype.linearIndependent_iff] at hlin
  have hg := hlin ![c₀, c₁, c₂] (by simpa [Fin.sum_univ_three] using h0)
  have h_0 : c₀ = 0 := by simpa using hg 0
  have h_1 : c₁ = 0 := by simpa using hg 1
  have h_2 : c₂ = 0 := by simpa using hg 2
  rcases hne with h | h | h <;> contradiction

theorem srem_step_linearIndependent {α γ β : Fin 3 → ℚ}
    (hlin : LinearIndependent ℚ ![α, γ, β]) (a c : ℕ) :
    let ℓ : ℤ := sremQuo a (c : ℤ)
    let c₁ : ℤ := sremExp a (c : ℤ)
    let β₁ : Fin 3 → ℚ := β - ℓ • α
    let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
    LinearIndependent ℚ ![β₂, γ, α] ∧ LinearIndependent ℚ ![α, γ, β₂] ∧ β₂ ≠ 0 := by
  intro ℓ c₁ β₁ β₂
  have hlin' : LinearIndependent ℚ ![β₂, γ, α] := by
    refine linearIndependent_fin3_elem hlin β₂ ?_
    dsimp only [β₂, β₁]
    split_ifs
    · exact ⟨(ℓ : ℚ), 0, Or.inl (by simp [intCast_smul_fin3])⟩
    · exact ⟨(ℓ : ℚ), 0, Or.inr (by simp [intCast_smul_fin3])⟩
  have hlin'' : LinearIndependent ℚ ![α, γ, β₂] := by
    rw [Fintype.linearIndependent_iff] at hlin' ⊢
    intro g hg
    have hg' := hlin' ![g 2, g 1, g 0] (by simpa [Fin.sum_univ_three, add_comm, add_assoc] using hg)
    intro i; fin_cases i
    · have := hg' 2; simpa using this
    · have := hg' 1; simpa using this
    · have := hg' 0; simpa using this
  have hβ2_ne0 : β₂ ≠ 0 := by
    simpa using linearIndependent_fin3_ne_comb hlin' 1 0 0 (Or.inl one_ne_zero)
  exact ⟨hlin', hlin'', hβ2_ne0⟩

theorem zPow_ne_of_linearIndependent {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) (hχ : ∀ v : Fin 3 → ℚ, v ≠ 0 → zPow χ v ≠ 1)
    {α γ β : Fin 3 → ℚ} (hlin : LinearIndependent ℚ ![α, γ, β]) {a : ℕ} (ha : 0 < a) (c : ℕ) :
    zPow χ α ≠ zPow χ γ ^ a ∧ zPow χ α ≠ zPow χ γ ∧ zPow χ α ^ c ≠ zPow χ β ^ a ∧
      (zPow χ γ ^ c ≠ zPow χ β ∨ c = 0) ∧ zPow χ β ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hχ (α - (a : ℚ) • γ) (by
      simpa [sub_eq_add_neg, neg_smul] using
        linearIndependent_fin3_ne_comb hlin 1 (-(a : ℚ)) 0 (Or.inl one_ne_zero))
    rw [zPow_sub, natCast_smul_fin3, zPow_nsmul,
      div_eq_one_iff_eq (pow_ne_zero _ (zPow_ne_zero χ γ))]
    exact h
  · intro h
    apply hχ (α - γ) (by
      simpa [sub_eq_add_neg, neg_one_smul] using
        linearIndependent_fin3_ne_comb hlin 1 (-1) 0 (Or.inl one_ne_zero))
    rw [zPow_sub, div_eq_one_iff_eq (zPow_ne_zero χ γ)]
    exact h
  · intro h
    apply hχ ((c : ℚ) • α - (a : ℚ) • β) (by
      simpa [sub_eq_add_neg, neg_smul] using
        linearIndependent_fin3_ne_comb hlin (c : ℚ) 0 (-(a : ℚ))
          (Or.inr (Or.inr (by simp [ha.ne']))))
    rw [zPow_sub, natCast_smul_fin3, natCast_smul_fin3, zPow_nsmul, zPow_nsmul,
      div_eq_one_iff_eq (pow_ne_zero _ (zPow_ne_zero χ β))]
    exact h
  · by_cases hc0 : c = 0
    · exact Or.inr hc0
    · left; intro h
      apply hχ ((c : ℚ) • γ - β) (by
        simpa [sub_eq_add_neg, neg_one_smul] using
          linearIndependent_fin3_ne_comb hlin 0 (c : ℚ) (-1) (Or.inr (Or.inr (by norm_num))))
      rw [zPow_sub, natCast_smul_fin3, zPow_nsmul, div_eq_one_iff_eq (zPow_ne_zero χ β)]
      exact h
  · exact hχ β
      (by simpa using linearIndependent_fin3_ne_comb hlin 0 0 1 (Or.inr (Or.inr one_ne_zero)))

end LinearIndependenceHelpers

end Papers.arxiv_2406_18955
