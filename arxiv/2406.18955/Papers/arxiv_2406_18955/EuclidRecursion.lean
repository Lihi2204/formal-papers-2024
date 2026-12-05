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

public import Papers.arxiv_2406_18955.EuclidStep

import Mathlib.Data.Nat.Log

/-!
# Euclid-Style Recursive Operation and Simple Rational Term Expansion

This module formalizes Lemma 3.2 and the full Euclid-style recursive expansion of Section 3.4 in
*A Fast Algorithm for Denumerants with Three Variables* (`arXiv:2406.18955v1`) by Feihu Liu and
Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.longDiven`: Lemma 3.2,
  halving the underlined index `a` at each recursive step for both `0 ≤ c₁` and `c₁ < 0` and
  for `c₂ = 0` vs `0 < c₂`.
- `Papers.arxiv_2406_18955.euclidTerms`: recursive expansion producing the finite list of
  simple rational terms.
- `Papers.arxiv_2406_18955.euclidTerms_length_le`: length bound `≤ Nat.log 2 a + 1`.
- `Papers.arxiv_2406_18955.neededVecs`, `Papers.arxiv_2406_18955.neededVecs_ne_zero`: every
  denominator exponent vector is nonzero when `LinearIndependent ℚ ![α, γ, β]`.
- `Papers.arxiv_2406_18955.F_term_eq_sum_euclidTerms`: soundness theorem equating `F_term` to
  the sum of `evalSimpleTerm` over `euclidTerms`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.4: `longDiven`.
  - Section 3.4–3.5: `euclidTerms`, `euclidTerms_length_le`, `neededVecs`,
    `neededVecs_ne_zero`, `F_term_eq_sum_euclidTerms`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped RatFunc

namespace Papers.arxiv_2406_18955

section LongDiven

private lemma underlinedConstTerm_one_two_factors {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) (γ α β₂ m₂' m₁' : Fin 3 → ℚ) {a c₂ : ℕ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (t₂ t₁ : ℤ) (ht₂ : 0 < t₂) (ht₁ : 0 < t₁)
    (hαγ : zPow χ α ≠ zPow χ γ ^ a) (hβ2γ : zPow χ β₂ ≠ zPow χ γ ^ c₂) :
    RatFunc.underlinedConstTerm 1 (zPow χ γ)
      (((RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂') -
          (RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁')) /
        ((1 - RatFunc.C (zPow χ α) * (RatFunc.X : K⟮X⟯) ^ a) *
          (1 - RatFunc.C (zPow χ β₂) * (RatFunc.X : K⟮X⟯) ^ c₂))) =
      evalSimpleTerm χ ⟨m₂' - t₂ • γ, m₁' - t₁ • γ, α - (a : ℤ) • γ, β₂ - (c₂ : ℤ) • γ⟩ := by
  have hzγ : zPow χ γ ≠ 0 := zPow_ne_zero χ γ
  have h1α : 1 - zPow χ (α - (a : ℤ) • γ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, zPow_sub, zPow_zsmul, zpow_natCast, ne_eq,
      div_eq_one_iff_eq (pow_ne_zero _ hzγ)]
    exact hαγ
  have h1β : 1 - zPow χ (β₂ - (c₂ : ℤ) • γ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, zPow_sub, zPow_zsmul, zpow_natCast, ne_eq,
      div_eq_one_iff_eq (pow_ne_zero _ hzγ)]
    exact hβ2γ
  let D : K[X] := 1 - Polynomial.C (zPow χ γ) * Polynomial.X
  let U : K[X] := Polynomial.X ^ t₂.toNat * Polynomial.C (zPow χ m₂') -
    Polynomial.X ^ t₁.toNat * Polynomial.C (zPow χ m₁')
  let V₁ : K[X] := 1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a
  let V₂ : K[X] := 1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂
  let V : K[X] := V₁ * V₂
  have hV_ne : V ≠ 0 := mul_ne_zero
    (one_sub_C_mul_X_pow_ne_zero _ (fun h ↦ absurd h ha.ne'))
    (one_sub_C_mul_X_pow_ne_zero _ (fun h ↦ absurd h hc₂.ne'))
  have hrep : (((RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂') -
          (RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁')) /
        ((1 - RatFunc.C (zPow χ α) * (RatFunc.X : K⟮X⟯) ^ a) *
          (1 - RatFunc.C (zPow χ β₂) * (RatFunc.X : K⟮X⟯) ^ c₂))) =
      algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V := by
    dsimp [U, V, V₁, V₂]
    simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [show (RatFunc.X : K⟮X⟯) ^ t₂.toNat = (RatFunc.X : K⟮X⟯) ^ t₂ by
        rw [← zpow_natCast, Int.toNat_of_nonneg ht₂.le],
      show (RatFunc.X : K⟮X⟯) ^ t₁.toNat = (RatFunc.X : K⟮X⟯) ^ t₁ by
        rw [← zpow_natCast, Int.toNat_of_nonneg ht₁.le]]
  have hcopV : IsCoprime V (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1) :=
    IsCoprime.mul_left
      (Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hαγ))
      (Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hβ2γ))
  have hD_pow : D = 1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1 := by simp [D]
  have hd_t1 : D ∣ Polynomial.X ^ t₁.toNat - Polynomial.C (zPow χ γ ^ (-t₁)) := by
    have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
      (show t₁ = t₁ * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
    simpa [← hD_pow, Int.toNat_of_nonneg ht₁.le] using h
  have hd_t2 : D ∣ Polynomial.X ^ t₂.toNat - Polynomial.C (zPow χ γ ^ (-t₂)) := by
    have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
      (show t₂ = t₂ * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
    simpa [← hD_pow, Int.toNat_of_nonneg ht₂.le] using h
  have hd_Xa : D ∣ Polynomial.X ^ a - Polynomial.C (zPow χ γ ^ (-(a : ℤ))) := by
    have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
      (show (a : ℤ) = (a : ℤ) * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
    simpa [← hD_pow] using h
  have hd_Xc2 : D ∣ Polynomial.X ^ c₂ - Polynomial.C (zPow χ γ ^ (-(c₂ : ℤ))) := by
    have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
      (show (c₂ : ℤ) = (c₂ : ℤ) * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
    simpa [← hD_pow] using h
  let u₀ : K := zPow χ (m₂' - t₂ • γ) - zPow χ (m₁' - t₁ • γ)
  let v₁ : K := 1 - zPow χ (α - (a : ℤ) • γ)
  let v₂ : K := 1 - zPow χ (β₂ - (c₂ : ℤ) • γ)
  have hd_U : D ∣ U - Polynomial.C u₀ := by
    have hm1 : zPow χ γ ^ (-t₁) * zPow χ m₁' = zPow χ (m₁' - t₁ • γ) := by
      rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
    have hm2 : zPow χ γ ^ (-t₂) * zPow χ m₂' = zPow χ (m₂' - t₂ • γ) := by
      rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
    have h12 := dvd_sub (dvd_mul_of_dvd_left hd_t2 (Polynomial.C (zPow χ m₂')))
      (dvd_mul_of_dvd_left hd_t1 (Polynomial.C (zPow χ m₁')))
    have hpoly : (Polynomial.X ^ t₂.toNat - Polynomial.C (zPow χ γ ^ (-t₂))) *
          Polynomial.C (zPow χ m₂') -
        (Polynomial.X ^ t₁.toNat - Polynomial.C (zPow χ γ ^ (-t₁))) *
          Polynomial.C (zPow χ m₁') = U - Polynomial.C u₀ := by
      dsimp [U, u₀]; rw [← hm1, ← hm2, map_sub, map_mul, map_mul]; ring
    rwa [hpoly] at h12
  have hd_V1 : D ∣ V₁ - Polynomial.C v₁ := by
    have hα_eq : zPow χ (α - (a : ℤ) • γ) = zPow χ α * zPow χ γ ^ (-(a : ℤ)) := by
      rw [zPow_sub, zPow_zsmul, zpow_neg, div_eq_mul_inv]
    have hpoly : V₁ - Polynomial.C v₁ = -Polynomial.C (zPow χ α) *
        (Polynomial.X ^ a - Polynomial.C (zPow χ γ ^ (-(a : ℤ)))) := by
      dsimp [V₁, v₁]; rw [hα_eq, map_sub, map_one, map_mul]; ring
    rw [hpoly]
    exact dvd_mul_of_dvd_right hd_Xa _
  have hd_V2 : D ∣ V₂ - Polynomial.C v₂ := by
    have hβ_eq : zPow χ (β₂ - (c₂ : ℤ) • γ) = zPow χ β₂ * zPow χ γ ^ (-(c₂ : ℤ)) := by
      rw [zPow_sub, zPow_zsmul, zpow_neg, div_eq_mul_inv]
    have hpoly : V₂ - Polynomial.C v₂ = -Polynomial.C (zPow χ β₂) *
        (Polynomial.X ^ c₂ - Polynomial.C (zPow χ γ ^ (-(c₂ : ℤ)))) := by
      dsimp [V₂, v₂]; rw [hβ_eq, map_sub, map_one, map_mul]; ring
    rw [hpoly]
    exact dvd_mul_of_dvd_right hd_Xc2 _
  have hd_V : D ∣ V - Polynomial.C (v₁ * v₂) := by
    have hadd := dvd_add (dvd_mul_of_dvd_left hd_V1 V₂)
      (dvd_mul_of_dvd_right hd_V2 (Polynomial.C v₁))
    rwa [show (V₁ - Polynomial.C v₁) * V₂ + Polynomial.C v₁ * (V₂ - Polynomial.C v₂) =
      V - Polynomial.C (v₁ * v₂) by dsimp [V]; rw [map_mul]; ring] at hadd
  let c₀ : K := u₀ / (v₁ * v₂)
  have hc0_eq : c₀ * (v₁ * v₂) = u₀ := div_mul_cancel₀ _ (mul_ne_zero h1α h1β)
  have hdiff := dvd_sub hd_U (dvd_mul_of_dvd_right hd_V (Polynomial.C c₀))
  have hdiff' : (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1) ∣ U - Polynomial.C c₀ * V := by
    rw [← hD_pow]
    rwa [show U - Polynomial.C u₀ - Polynomial.C c₀ * (V - Polynomial.C (v₁ * v₂)) =
      U - Polynomial.C c₀ * V by rw [mul_sub, ← map_mul, hc0_eq]; ring] at hdiff
  rw [RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd (A := Polynomial.C c₀) Nat.zero_lt_one hzγ
    hV_ne hrep hcopV (by simp) hdiff', Polynomial.eval_C, evalSimpleTerm_def]

/-- One step of the Euclid recursion (`longDiven`, Lemma 3.2). Computes the next simple rational
term and updated `F_term` parameters,
reducing the underlined index `a` to `c₂ ≤ a / 2` in both cases `0 ≤ c₁` and `c₁ < 0`, and
both `c₂ = 0` and `0 < c₂`. -/
theorem longDiven {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin 3 → ℚ, v ≠ 0 → zPow χ v ≠ 1)
    {a : ℕ} (ha : 0 < a) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ)
    (hlin : LinearIndependent ℚ ![α, γ, β]) :
    let ℓ : ℤ := sremQuo a (c : ℤ)
    let c₁ : ℤ := sremExp a (c : ℤ)
    let β₁ : Fin 3 → ℚ := β - ℓ • α
    let c₂ : ℕ := c₁.natAbs
    let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
    let t₁ : ℤ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
    let m₁' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₁ - remQuo a r₁ • α else (m₂ - β₁) - remQuo a (r₂ - c₁) • α
    let t₂ : ℤ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
    let m₂' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₂ - remQuo a r₂ • α else (m₁ - β₁) - remQuo a (r₁ - c₁) • α
    F_term χ a α γ β m₁ m₂ c r₁ r₂ =
      evalSimpleTerm χ ⟨m₂' - t₂ • γ, m₁' - t₁ • γ, α - (a : ℤ) • γ, β₂ - (c₂ : ℤ) • γ⟩ +
        F_term χ c₂ β₂ γ α m₂' m₁' a t₂ t₁ := by
  intro ℓ c₁ β₁ c₂ β₂ t₁ m₁' t₂ m₂'
  have hzα : zPow χ α ≠ 0 := zPow_ne_zero χ α
  have hzγ : zPow χ γ ≠ 0 := zPow_ne_zero χ γ
  have hzβ2 : zPow χ β₂ ≠ 0 := zPow_ne_zero χ β₂
  have hc₁_eq : ℓ * (a : ℤ) + c₁ = (c : ℤ) := sremQuo_mul_add_sremExp a (c : ℤ)
  obtain ⟨hlin', hlin'', _⟩ := srem_step_linearIndependent hlin a c
  obtain ⟨hαγ_ne, hαγ_1_ne, hαβ_ne, _, hβ_ne1⟩ :=
    zPow_ne_of_linearIndependent χ hχ hlin ha c
  obtain ⟨_, _, hαβ2_ne, hγβ2_ne, hβ2_ne1⟩ :=
    zPow_ne_of_linearIndependent χ hχ hlin'' ha c₂
  have hβ2γ_a_ne : zPow χ β₂ ≠ zPow χ γ ^ a :=
    (zPow_ne_of_linearIndependent χ hχ hlin' ha 0).1
  change zPow χ α ^ c₂ ≠ zPow χ β₂ ^ a at hαβ2_ne
  change zPow χ γ ^ c₂ ≠ zPow χ β₂ ∨ c₂ = 0 at hγβ2_ne
  change zPow χ β₂ ≠ 1 at hβ2_ne1
  let D : K[X] := 1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a
  have ht1_pos : 0 < t₁ := by dsimp only [t₁]; split_ifs <;> exact remExp_pos ha _
  have ht2_pos : 0 < t₂ := by dsimp only [t₂]; split_ifs <;> exact remExp_pos ha _
  have ht1_le : t₁ ≤ (a : ℤ) := by dsimp only [t₁]; split_ifs <;> exact remExp_le ha _
  have ht2_le : t₂ ≤ (a : ℤ) := by dsimp only [t₂]; split_ifs <;> exact remExp_le ha _
  have hred : F_term χ a α γ β m₁ m₂ c r₁ r₂ =
      F_term χ a α γ β₂ m₁' m₂' c₂ t₁ t₂ := by
    let s : ℕ := max (-r₁).toNat (-r₂).toNat
    have hr1s : 0 ≤ r₁ + (s : ℤ) := by omega
    have hr2s : 0 ≤ r₂ + (s : ℤ) := by omega
    let N₁ : K[X] := Polynomial.X ^ (r₁ + s).toNat * Polynomial.C (zPow χ m₁) -
      Polynomial.X ^ (r₂ + s).toNat * Polynomial.C (zPow χ m₂)
    let N₂ : K[X] := Polynomial.X ^ t₁.toNat * Polynomial.C (zPow χ m₁') -
      Polynomial.X ^ t₂.toNat * Polynomial.C (zPow χ m₂')
    let Pγ : K[X] := 1 - Polynomial.C (zPow χ γ) * Polynomial.X
    let Pβ : K[X] := 1 - Polynomial.C (zPow χ β) * Polynomial.X ^ c
    let Pβ₂ : K[X] := 1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂
    let V : K[X] := Polynomial.X ^ s * (Pγ * Pβ * Pβ₂)
    have hXrf : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
    have hPγ_ne : Pγ ≠ 0 := by
      simpa only [Pγ, pow_one] using one_sub_C_mul_X_pow_ne_zero (zPow χ γ) (n := 1) (by omega)
    have hPβ_ne : Pβ ≠ 0 := one_sub_C_mul_X_pow_ne_zero (zPow χ β) (fun _ ↦ hβ_ne1)
    have hPβ₂_ne : Pβ₂ ≠ 0 := one_sub_C_mul_X_pow_ne_zero (zPow χ β₂) (fun _ ↦ hβ2_ne1)
    have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero s Polynomial.X_ne_zero)
      (mul_ne_zero (mul_ne_zero hPγ_ne hPβ_ne) hPβ₂_ne)
    have hF1 : (((RatFunc.X : K⟮X⟯) ^ r₁ * RatFunc.C (zPow χ m₁) -
          (RatFunc.X : K⟮X⟯) ^ r₂ * RatFunc.C (zPow χ m₂)) /
          ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
            (1 - RatFunc.C (zPow χ β) * (RatFunc.X : K⟮X⟯) ^ c))) =
          algebraMap K[X] K⟮X⟯ (N₁ * Pβ₂) / algebraMap K[X] K⟮X⟯ V := by
      dsimp [N₁, V, Pγ, Pβ, Pβ₂]
      simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hX1 : (RatFunc.X : K⟮X⟯) ^ (r₁ + s).toNat =
          (RatFunc.X : K⟮X⟯) ^ r₁ * (RatFunc.X : K⟮X⟯) ^ s := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hr1s, zpow_add₀ hXrf, zpow_natCast]
      have hX2 : (RatFunc.X : K⟮X⟯) ^ (r₂ + s).toNat =
          (RatFunc.X : K⟮X⟯) ^ r₂ * (RatFunc.X : K⟮X⟯) ^ s := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hr2s, zpow_add₀ hXrf, zpow_natCast]
      rw [hX1, hX2]
      have hP2_rf : algebraMap K[X] K⟮X⟯ Pβ₂ ≠ 0 := RatFunc.algebraMap_ne_zero hPβ₂_ne
      simp only [Pβ₂, map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] at hP2_rf
      field_simp [pow_ne_zero s hXrf, hP2_rf]
    have hF2 : (((RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁') -
          (RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂')) /
          ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
            (1 - RatFunc.C (zPow χ β₂) * (RatFunc.X : K⟮X⟯) ^ c₂))) =
          algebraMap K[X] K⟮X⟯ (Polynomial.X ^ s * N₂ * Pβ) / algebraMap K[X] K⟮X⟯ V := by
      dsimp [N₂, V, Pγ, Pβ, Pβ₂]
      simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hX1 : (RatFunc.X : K⟮X⟯) ^ t₁.toNat = (RatFunc.X : K⟮X⟯) ^ t₁ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg ht1_pos.le]
      have hX2 : (RatFunc.X : K⟮X⟯) ^ t₂.toNat = (RatFunc.X : K⟮X⟯) ^ t₂ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg ht2_pos.le]
      rw [hX1, hX2]
      have hP1_rf : algebraMap K[X] K⟮X⟯ Pβ ≠ 0 := RatFunc.algebraMap_ne_zero hPβ_ne
      simp only [Pβ, map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] at hP1_rf
      field_simp [pow_ne_zero s hXrf, hP1_rf]
    have hcop_V : IsCoprime V D := by
      refine IsCoprime.mul_left (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow s ha _)
        (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_)
      · have hp : IsCoprime (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1)
            (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) :=
          Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hαγ_ne.symm)
        simpa only [pow_one] using hp
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow hαβ_ne.symm
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow hαβ2_ne.symm
    have hdvd : D ∣ N₁ * Pβ₂ - Polynomial.X ^ s * N₂ * Pβ := by
      by_cases hc₁ : 0 ≤ c₁
      · have hc2_eq : (c₂ : ℤ) = c₁ := by dsimp [c₂]; omega
        have hβ2_eq : β₂ = β₁ := by simp [β₂, hc₁]
        have ht1_eq : t₁ = remExp a r₁ := by simp [t₁, hc₁]
        have ht2_eq : t₂ = remExp a r₂ := by simp [t₂, hc₁]
        have hm1_eq : m₁' = m₁ - remQuo a r₁ • α := by simp [m₁', hc₁]
        have hm2_eq : m₂' = m₂ - remQuo a r₂ • α := by simp [m₂', hc₁]
        have hd_P : D ∣ Pβ₂ - Pβ := by
          have hc_rel : (c : ℤ) = ℓ * (a : ℤ) + (c₂ : ℤ) := by omega
          have hd_X := one_sub_C_mul_X_pow_dvd_X_pow_sub hzα hc_rel 0 (by omega) (by omega)
          have hz_eq : zPow χ β₂ = zPow χ β * (zPow χ α ^ (-ℓ)) := by
            rw [hβ2_eq]; dsimp [β₁]; rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, zpow_neg]
          have hpoly : Pβ₂ - Pβ =
              Polynomial.C (zPow χ β) *
                (Polynomial.X ^ ((c : ℤ) + (0 : ℕ)).toNat -
                  Polynomial.C (zPow χ α ^ (-ℓ)) * Polynomial.X ^ ((c₂ : ℤ) + (0 : ℕ)).toNat) := by
            dsimp [Pβ, Pβ₂]
            simp only [add_zero, Int.toNat_natCast, hz_eq, map_mul]
            ring
          rw [hpoly]
          exact dvd_mul_of_dvd_right hd_X _
        have hd_N : D ∣ N₁ - Polynomial.X ^ s * N₂ := by
          have hr1_rel : r₁ = remQuo a r₁ * (a : ℤ) + t₁ := by
            rw [ht1_eq]; exact (remQuo_mul_add_remExp a r₁).symm
          have hr2_rel : r₂ = remQuo a r₂ * (a : ℤ) + t₂ := by
            rw [ht2_eq]; exact (remQuo_mul_add_remExp a r₂).symm
          have hd_1 := one_sub_C_mul_X_pow_dvd_X_pow_sub hzα hr1_rel s hr1s (by omega)
          have hd_2 := one_sub_C_mul_X_pow_dvd_X_pow_sub hzα hr2_rel s hr2s (by omega)
          have hsub := dvd_sub (dvd_mul_of_dvd_left hd_1 (Polynomial.C (zPow χ m₁)))
            (dvd_mul_of_dvd_left hd_2 (Polynomial.C (zPow χ m₂)))
          have hz_m1 : zPow χ α ^ (-remQuo a r₁) * zPow χ m₁ = zPow χ m₁' := by
            rw [hm1_eq, zPow_sub, zPow_zsmul, div_eq_mul_inv, zpow_neg]; ring
          have hz_m2 : zPow χ α ^ (-remQuo a r₂) * zPow χ m₂ = zPow χ m₂' := by
            rw [hm2_eq, zPow_sub, zPow_zsmul, div_eq_mul_inv, zpow_neg]; ring
          have hts1 : (t₁ + (s : ℤ)).toNat = s + t₁.toNat := by omega
          have hts2 : (t₂ + (s : ℤ)).toNat = s + t₂.toNat := by omega
          have hpoly : (Polynomial.X ^ (r₁ + s).toNat -
                  Polynomial.C (zPow χ α ^ (-remQuo a r₁)) * Polynomial.X ^ (t₁ + s).toNat) *
                Polynomial.C (zPow χ m₁) -
              (Polynomial.X ^ (r₂ + s).toNat -
                  Polynomial.C (zPow χ α ^ (-remQuo a r₂)) * Polynomial.X ^ (t₂ + s).toNat) *
                Polynomial.C (zPow χ m₂) =
              N₁ - Polynomial.X ^ s * N₂ := by
            dsimp [N₁, N₂]; rw [hts1, hts2, pow_add, pow_add, ← hz_m1, ← hz_m2, map_mul, map_mul]
            ring
          rwa [hpoly] at hsub
        have hadd := dvd_add (dvd_mul_of_dvd_left hd_N Pβ₂)
          (dvd_mul_of_dvd_right hd_P (Polynomial.X ^ s * N₂))
        rwa [show (N₁ - Polynomial.X ^ s * N₂) * Pβ₂ + (Polynomial.X ^ s * N₂) * (Pβ₂ - Pβ) =
          N₁ * Pβ₂ - Polynomial.X ^ s * N₂ * Pβ by ring] at hadd
      · push Not at hc₁
        have hc2_eq : (c₂ : ℤ) = -c₁ := by dsimp [c₂]; omega
        have hβ2_eq : β₂ = -β₁ := by simp [β₂, not_le_of_gt hc₁]
        have ht1_eq : t₁ = remExp a (r₂ - c₁) := by simp [t₁, not_le_of_gt hc₁]
        have ht2_eq : t₂ = remExp a (r₁ - c₁) := by simp [t₂, not_le_of_gt hc₁]
        have hm1_eq : m₁' = (m₂ - β₁) - remQuo a (r₂ - c₁) • α := by
          simp [m₁', not_le_of_gt hc₁]
        have hm2_eq : m₂' = (m₁ - β₁) - remQuo a (r₁ - c₁) • α := by
          simp [m₂', not_le_of_gt hc₁]
        have hℓ_pos : 0 < ℓ := by
          have ha0 : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
          have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
          have hℓa : 0 < ℓ * (a : ℤ) := by linarith
          exact pos_of_mul_pos_left hℓa ha0.le
        let ℓn : ℕ := ℓ.toNat
        have hℓn : (ℓn : ℤ) = ℓ := by omega
        have hPB_id : D ∣ Pβ₂ + Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂ * Pβ := by
          have hsum_c : c + c₂ = ℓn * a := by
            zify
            rw [hc2_eq, hℓn]
            linarith [hc₁_eq]
          have hsum_β : zPow χ β₂ * zPow χ β = zPow χ α ^ ℓn := by
            rw [hβ2_eq]; dsimp [β₁]
            rw [← zPow_add, show -(β - ℓ • α) + β = ℓ • α by abel, zPow_zsmul, ← hℓn,
              zpow_natCast]
          have hpoly : Pβ₂ + Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂ * Pβ =
              1 - (Polynomial.C (zPow χ α) * Polynomial.X ^ a) ^ ℓn := by
            dsimp [Pβ, Pβ₂]
            rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm a ℓn, ← hsum_β, ← hsum_c,
              pow_add, map_mul]
            ring
          rw [hpoly]
          exact ⟨∑ j ∈ Finset.range ℓn, (Polynomial.C (zPow χ α) * Polynomial.X ^ a) ^ j,
            (mul_neg_geom_sum (Polynomial.C (zPow χ α) * Polynomial.X ^ a) ℓn).symm⟩
        have hN_id : D ∣ (-Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂) * N₁ -
            Polynomial.X ^ s * N₂ := by
          have hr1_rel : r₁ - c₁ = remQuo a (r₁ - c₁) * (a : ℤ) + t₂ := by
            rw [ht2_eq]; exact (remQuo_mul_add_remExp a (r₁ - c₁)).symm
          have hr2_rel : r₂ - c₁ = remQuo a (r₂ - c₁) * (a : ℤ) + t₁ := by
            rw [ht1_eq]; exact (remQuo_mul_add_remExp a (r₂ - c₁)).symm
          have hd_1 := one_sub_C_mul_X_pow_dvd_X_pow_sub hzα hr1_rel s (by omega) (by omega)
          have hd_2 := one_sub_C_mul_X_pow_dvd_X_pow_sub hzα hr2_rel s (by omega) (by omega)
          have hsub := dvd_sub (dvd_mul_of_dvd_left hd_2 (Polynomial.C (zPow χ (m₂ - β₁))))
            (dvd_mul_of_dvd_left hd_1 (Polynomial.C (zPow χ (m₁ - β₁))))
          have hz_β2_m1 : zPow χ β₂ * zPow χ m₁ = zPow χ (m₁ - β₁) := by
            rw [hβ2_eq, ← zPow_add]; congr 1; abel
          have hz_β2_m2 : zPow χ β₂ * zPow χ m₂ = zPow χ (m₂ - β₁) := by
            rw [hβ2_eq, ← zPow_add]; congr 1; abel
          have hz_m1' : zPow χ α ^ (-remQuo a (r₂ - c₁)) * zPow χ (m₂ - β₁) = zPow χ m₁' := by
            rw [hm1_eq, ← zPow_zsmul, ← zPow_add]; congr 1; rw [neg_smul]; abel
          have hz_m2' : zPow χ α ^ (-remQuo a (r₁ - c₁)) * zPow χ (m₁ - β₁) = zPow χ m₂' := by
            rw [hm2_eq, ← zPow_zsmul, ← zPow_add]; congr 1; rw [neg_smul]; abel
          have hrc1 : (r₁ - c₁ + (s : ℤ)).toNat = (r₁ + s).toNat + c₂ := by omega
          have hrc2 : (r₂ - c₁ + (s : ℤ)).toNat = (r₂ + s).toNat + c₂ := by omega
          have hts1 : (t₁ + (s : ℤ)).toNat = s + t₁.toNat := by omega
          have hts2 : (t₂ + (s : ℤ)).toNat = s + t₂.toNat := by omega
          have hpoly :
              (Polynomial.X ^ (r₂ - c₁ + s).toNat -
                  Polynomial.C (zPow χ α ^ (-remQuo a (r₂ - c₁))) *
                    Polynomial.X ^ (t₁ + s).toNat) * Polynomial.C (zPow χ (m₂ - β₁)) -
              (Polynomial.X ^ (r₁ - c₁ + s).toNat -
                  Polynomial.C (zPow χ α ^ (-remQuo a (r₁ - c₁))) *
                    Polynomial.X ^ (t₂ + s).toNat) * Polynomial.C (zPow χ (m₁ - β₁)) =
              (-Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂) * N₁ - Polynomial.X ^ s * N₂ := by
            dsimp [N₁, N₂]
            rw [hrc1, hrc2, hts1, hts2, pow_add, pow_add, pow_add, pow_add,
              ← hz_m1', ← hz_m2', ← hz_β2_m1, ← hz_β2_m2]
            simp only [map_mul]
            ring
          rwa [hpoly] at hsub
        have hadd := dvd_add (dvd_mul_of_dvd_right hPB_id N₁) (dvd_mul_of_dvd_left hN_id Pβ)
        rwa [show N₁ * (Pβ₂ + Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂ * Pβ) +
            ((-Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂) * N₁ - Polynomial.X ^ s * N₂) * Pβ =
            N₁ * Pβ₂ - Polynomial.X ^ s * N₂ * Pβ by ring] at hadd
    simp only [F_term_def]
    exact RatFunc.underlinedConstTerm_eq_of_sub_dvd ha hzα hV_ne hF1 hF2 hcop_V hdvd
  rw [hred]
  let Npoly : K[X] := Polynomial.X ^ t₁.toNat * Polynomial.C (zPow χ m₁') -
    Polynomial.X ^ t₂.toNat * Polynomial.C (zPow χ m₂')
  have hN0 : Npoly.eval 0 = 0 := by
    dsimp [Npoly]
    simp [zero_pow (by omega : t₁.toNat ≠ 0), zero_pow (by omega : t₂.toNat ≠ 0)]
  have hN_deg_le : Npoly.natDegree ≤ a := by
    dsimp [Npoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [mul_comm]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hN_rf : ((RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁') -
      (RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂')) = algebraMap K[X] K⟮X⟯ Npoly := by
    dsimp [Npoly]
    simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [← zpow_natCast, Int.toNat_of_nonneg ht1_pos.le,
      ← zpow_natCast, Int.toNat_of_nonneg ht2_pos.le]
  have hD0_ne : algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (one_sub_C_mul_X_pow_ne_zero (zPow χ α) (fun h ↦ absurd h ha.ne'))
  have hD1_ne : algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (by
      simpa only [pow_one] using one_sub_C_mul_X_pow_ne_zero (zPow χ γ) (n := 1) (by omega))
  by_cases hc20 : c₂ = 0
  · have hscalar_ne : 1 - zPow χ β₂ ≠ 0 := sub_ne_zero.mpr hβ2_ne1.symm
    have hF_lhs : F_term χ a α γ β₂ m₁' m₂' 0 t₁ t₂ =
        (1 - zPow χ β₂)⁻¹ * RatFunc.underlinedConstTerm a (zPow χ α)
          (algebraMap K[X] K⟮X⟯ Npoly /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X)) := by
      rw [F_term_def, hN_rf, pow_zero, mul_one]
      have heq_smul : (algebraMap K[X] K⟮X⟯ Npoly /
            ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
              (1 - RatFunc.C (zPow χ β₂)))) =
          (1 - zPow χ β₂)⁻¹ • (algebraMap K[X] K⟮X⟯ Npoly /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X)) := by
        rw [RatFunc.smul_eq_C_mul]
        simp only [map_inv₀, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        field_simp [hscalar_ne]
      rw [heq_smul]
      refine RatFunc.underlinedConstTerm_smul ha hzα (1 - zPow χ β₂)⁻¹ ?_
      have hcopV' : IsCoprime (1 - Polynomial.C (zPow χ γ) * Polynomial.X)
          (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) := by
        have hp : IsCoprime (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1)
            (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) :=
          Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hαγ_ne.symm)
        simpa only [pow_one] using hp
      rcases hcopV' with ⟨S, T, hST⟩
      rcases RatFunc.denom_div_dvd Npoly (1 - Polynomial.C (zPow χ γ) * Polynomial.X) with ⟨Q, hQ⟩
      exact ⟨S * Q, T, by rw [hQ] at hST; linear_combination hST⟩
    have hflip2 : RatFunc.underlinedConstTerm a (zPow χ α)
          (algebraMap K[X] K⟮X⟯ Npoly /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X)) =
        RatFunc.underlinedConstTerm 1 (zPow χ γ)
          ((-algebraMap K[X] K⟮X⟯ Npoly) /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a)) := by
      let a2 : Fin 2 → ℕ := ![a, 1]
      let z2 : Fin 2 → K := ![zPow χ α, zPow χ γ]
      have hcop2' : Set.Pairwise ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
          (fun i j ↦ IsCoprime (1 - Polynomial.C (z2 i) * Polynomial.X ^ a2 i)
            (1 - Polynomial.C (z2 j) * Polynomial.X ^ a2 j)) := by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Polynomial.isCoprime_one_sub_C_mul_X_pow
            (by simpa [a2, z2, pow_one] using hαγ_ne)
        · exact Polynomial.isCoprime_one_sub_C_mul_X_pow
            (by simpa [a2, z2, pow_one] using hαγ_ne.symm)
        · exact absurd rfl hij
      have hneg := RatFunc.underlinedConstTerm_eq_neg_sum_of_proper
        (Finset.univ : Finset (Fin 2)) (i₀ := (0 : Fin 2)) (Finset.mem_univ 0)
        a2 (fun i _ ↦ by fin_cases i <;> [exact ha; exact Nat.zero_lt_one])
        z2 (fun i _ ↦ by fin_cases i <;> [exact hzα; exact hzγ]) hcop2' hN0
        (Or.inr (by rw [Fin.sum_univ_two]; dsimp [a2]; omega))
      have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      dsimp only at hneg
      rw [he0, Finset.sum_singleton, Fin.prod_univ_two] at hneg
      dsimp [a2, z2] at hneg
      simp only [pow_one] at hneg
      have hl : (algebraMap K[X] K⟮X⟯ Npoly /
            (algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) *
              algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X))) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) =
          algebraMap K[X] K⟮X⟯ Npoly /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) := by
        simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X] at hD0_ne hD1_ne ⊢
        field_simp [hD0_ne, hD1_ne]
      have hr : -(algebraMap K[X] K⟮X⟯ Npoly /
            (algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) *
              algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X))) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) =
          (-algebraMap K[X] K⟮X⟯ Npoly) /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) := by
        simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X] at hD0_ne hD1_ne ⊢
        field_simp [hD0_ne, hD1_ne]
      rw [hl, hr] at hneg
      exact hneg
    have h1αγ : 1 - zPow χ (α - (a : ℤ) • γ) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, zPow_sub, zPow_zsmul, zpow_natCast, ne_eq,
        div_eq_one_iff_eq (pow_ne_zero _ hzγ)]
      exact hαγ_ne
    let c₀ : K := (zPow χ (m₂' - t₂ • γ) - zPow χ (m₁' - t₁ • γ)) /
      (1 - zPow χ (α - (a : ℤ) • γ))
    have hF1_eq : RatFunc.underlinedConstTerm 1 (zPow χ γ)
          ((-algebraMap K[X] K⟮X⟯ Npoly) /
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a)) = c₀ := by
      let Dγ : K[X] := 1 - Polynomial.C (zPow χ γ) * Polynomial.X
      let V' : K[X] := 1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a
      have hDγ_pow : Dγ = 1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1 := by simp [Dγ]
      have hV'_ne : V' ≠ 0 :=
        one_sub_C_mul_X_pow_ne_zero (zPow χ α) (fun h ↦ absurd h ha.ne')
      have hcopV' : IsCoprime V' (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1) :=
        Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa only [pow_one] using hαγ_ne)
      have hrep : (-algebraMap K[X] K⟮X⟯ Npoly) / algebraMap K[X] K⟮X⟯ V' =
          algebraMap K[X] K⟮X⟯ (-Npoly) / algebraMap K[X] K⟮X⟯ V' := by rw [map_neg]
      have hd_t1 : Dγ ∣ Polynomial.X ^ t₁.toNat - Polynomial.C (zPow χ γ ^ (-t₁)) := by
        have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
          (show t₁ = t₁ * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
        simpa [← hDγ_pow, Int.toNat_of_nonneg ht1_pos.le] using h
      have hd_t2 : Dγ ∣ Polynomial.X ^ t₂.toNat - Polynomial.C (zPow χ γ ^ (-t₂)) := by
        have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
          (show t₂ = t₂ * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
        simpa [← hDγ_pow, Int.toNat_of_nonneg ht2_pos.le] using h
      have hd_Xa : Dγ ∣ Polynomial.X ^ a - Polynomial.C (zPow χ γ ^ (-(a : ℤ))) := by
        have h := one_sub_C_mul_X_pow_dvd_X_pow_sub (a := 1) hzγ
          (show (a : ℤ) = (a : ℤ) * (1 : ℤ) + 0 by ring) 0 (by omega) (le_refl 0)
        simpa [← hDγ_pow] using h
      let u₀ : K := zPow χ (m₂' - t₂ • γ) - zPow χ (m₁' - t₁ • γ)
      let v₀ : K := 1 - zPow χ (α - (a : ℤ) • γ)
      have hN_dvd : Dγ ∣ -Npoly - Polynomial.C u₀ := by
        have hm1 : zPow χ γ ^ (-t₁) * zPow χ m₁' = zPow χ (m₁' - t₁ • γ) := by
          rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
        have hm2 : zPow χ γ ^ (-t₂) * zPow χ m₂' = zPow χ (m₂' - t₂ • γ) := by
          rw [zPow_sub, zPow_zsmul, div_eq_mul_inv, ← zpow_neg]; exact mul_comm _ _
        have h12 := dvd_sub (dvd_mul_of_dvd_left hd_t2 (Polynomial.C (zPow χ m₂')))
          (dvd_mul_of_dvd_left hd_t1 (Polynomial.C (zPow χ m₁')))
        have hpoly : (Polynomial.X ^ t₂.toNat - Polynomial.C (zPow χ γ ^ (-t₂))) *
              Polynomial.C (zPow χ m₂') -
            (Polynomial.X ^ t₁.toNat - Polynomial.C (zPow χ γ ^ (-t₁))) *
              Polynomial.C (zPow χ m₁') = -Npoly - Polynomial.C u₀ := by
          dsimp [Npoly, u₀]; rw [← hm1, ← hm2, map_sub, map_mul, map_mul]; ring
        rwa [hpoly] at h12
      have hV_dvd : Dγ ∣ V' - Polynomial.C v₀ := by
        have hα_eq : zPow χ (α - (a : ℤ) • γ) = zPow χ α * zPow χ γ ^ (-(a : ℤ)) := by
          rw [zPow_sub, zPow_zsmul, zpow_neg, div_eq_mul_inv]
        have hpoly : V' - Polynomial.C v₀ = -Polynomial.C (zPow χ α) *
            (Polynomial.X ^ a - Polynomial.C (zPow χ γ ^ (-(a : ℤ)))) := by
          dsimp [V', v₀]; rw [hα_eq, map_sub, map_one, map_mul]; ring
        rw [hpoly]
        exact dvd_mul_of_dvd_right hd_Xa _
      have hc0_eq : c₀ * v₀ = u₀ := by
        dsimp [c₀, u₀, v₀]; field_simp [h1αγ]
      have hdiff := dvd_sub hN_dvd (dvd_mul_of_dvd_right hV_dvd (Polynomial.C c₀))
      have hdiff' : (1 - Polynomial.C (zPow χ γ) * Polynomial.X ^ 1) ∣
          -Npoly - Polynomial.C c₀ * V' := by
        rw [← hDγ_pow]
        rwa [show -Npoly - Polynomial.C u₀ - Polynomial.C c₀ * (V' - Polynomial.C v₀) =
          -Npoly - Polynomial.C c₀ * V' by rw [mul_sub, ← map_mul, hc0_eq]; ring] at hdiff
      rw [RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd (A := Polynomial.C c₀) Nat.zero_lt_one
        hzγ hV'_ne hrep hcopV' (by simp) hdiff', Polynomial.eval_C]
    rw [hc20, F_term_zero, add_zero, hF_lhs, hflip2, hF1_eq, evalSimpleTerm_def]
    simp only [Nat.cast_zero, zero_smul, sub_zero, c₀]
    field_simp [h1αγ, hscalar_ne]
  · have hc2_pos : 0 < c₂ := Nat.pos_of_ne_zero hc20
    have hγβ2_ne' : zPow χ γ ^ c₂ ≠ zPow χ β₂ := Or.resolve_right hγβ2_ne hc20
    let a3 : Fin 3 → ℕ := ![a, 1, c₂]
    let z3 : Fin 3 → K := ![zPow χ α, zPow χ γ, zPow χ β₂]
    have hcop3 : Set.Pairwise ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
        (fun i j ↦ IsCoprime (1 - Polynomial.C (z3 i) * Polynomial.X ^ a3 i)
          (1 - Polynomial.C (z3 j) * Polynomial.X ^ a3 j)) := by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa [a3, z3, pow_one] using hαγ_ne)
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa [a3, z3] using hαβ2_ne)
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow
          (by simpa [a3, z3, pow_one] using hαγ_ne.symm)
      · exact absurd rfl hij
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow
          (by simpa [a3, z3, pow_one] using hγβ2_ne')
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow (by simpa [a3, z3] using hαβ2_ne.symm)
      · exact Polynomial.isCoprime_one_sub_C_mul_X_pow
          (by simpa [a3, z3, pow_one] using hγβ2_ne'.symm)
      · exact absurd rfl hij
    have hneg := RatFunc.underlinedConstTerm_eq_neg_sum_of_proper
      (Finset.univ : Finset (Fin 3)) (i₀ := (0 : Fin 3)) (Finset.mem_univ 0)
      a3 (fun i _ ↦ by fin_cases i <;> [exact ha; exact Nat.zero_lt_one; exact hc2_pos])
      z3 (fun i _ ↦ by fin_cases i <;> [exact hzα; exact hzγ; exact hzβ2]) hcop3 hN0
      (Or.inr (by rw [Fin.sum_univ_three]; dsimp [a3]; omega))
    have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    dsimp only at hneg
    rw [he0, Finset.sum_insert (by decide), Finset.sum_singleton, Fin.prod_univ_three] at hneg
    dsimp [a3, z3] at hneg
    simp only [pow_one] at hneg
    have hD2_ne : algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (one_sub_C_mul_X_pow_ne_zero (zPow χ β₂) (fun h ↦ absurd h hc20))
    have hN_rf' : -(algebraMap K[X] K⟮X⟯ Npoly) =
        ((RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂') -
          (RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁')) := by
      rw [← hN_rf]; ring
    have h0_eq : (algebraMap K[X] K⟮X⟯ Npoly /
          (algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂))) *
          algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) =
        ((RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁') -
          (RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂')) /
          ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
            (1 - RatFunc.C (zPow χ β₂) * (RatFunc.X : K⟮X⟯) ^ c₂)) := by
      rw [hN_rf]
      simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] at hD0_ne hD1_ne hD2_ne ⊢
      field_simp [hD0_ne, hD1_ne, hD2_ne]
    have h1_eq : (-(algebraMap K[X] K⟮X⟯ Npoly /
          (algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂)))) *
          algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) =
        ((RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂') -
          (RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁')) /
          ((1 - RatFunc.C (zPow χ α) * (RatFunc.X : K⟮X⟯) ^ a) *
            (1 - RatFunc.C (zPow χ β₂) * (RatFunc.X : K⟮X⟯) ^ c₂)) := by
      rw [← neg_div, hN_rf']
      simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] at hD0_ne hD1_ne hD2_ne ⊢
      field_simp [hD0_ne, hD1_ne, hD2_ne]
    have h2_eq : (-(algebraMap K[X] K⟮X⟯ Npoly /
          (algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ α) * Polynomial.X ^ a) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ γ) * Polynomial.X) *
            algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂)))) *
          algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (zPow χ β₂) * Polynomial.X ^ c₂) =
        ((RatFunc.X : K⟮X⟯) ^ t₂ * RatFunc.C (zPow χ m₂') -
          (RatFunc.X : K⟮X⟯) ^ t₁ * RatFunc.C (zPow χ m₁')) /
          ((1 - RatFunc.C (zPow χ γ) * (RatFunc.X : K⟮X⟯)) *
            (1 - RatFunc.C (zPow χ α) * (RatFunc.X : K⟮X⟯) ^ a)) := by
      rw [← neg_div, hN_rf']
      simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] at hD0_ne hD1_ne hD2_ne ⊢
      field_simp [hD0_ne, hD1_ne, hD2_ne]
    simp only [F_term_def] at h0_eq h1_eq h2_eq ⊢
    change RatFunc.underlinedConstTerm a (zPow χ α) _ = _ at hneg
    rw [h0_eq, h1_eq, h2_eq] at hneg
    rw [hneg]
    congr 1
    exact underlinedConstTerm_one_two_factors χ γ α β₂ m₂' m₁' ha hc2_pos t₂ t₁ ht2_pos ht1_pos
      hαγ_ne hγβ2_ne'.symm

end LongDiven

section EuclidRecursionList

/-- Recursive Euclid-style expansion of `F_term` into a list of `SimpleRatTerm`s. Terminates on
`a` since `c₂ = (sremExp a c).natAbs ≤ a / 2 < a`
whenever `0 < a`. -/
def euclidTerms (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) :
    List SimpleRatTerm :=
  if ha : a = 0 then []
  else if a = 1 then
    [⟨m₁ - r₁ • α, m₂ - r₂ • α, γ - α, β - (c : ℤ) • α⟩]
  else
    let _ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let ℓ : ℤ := sremQuo a (c : ℤ)
    let c₁ : ℤ := sremExp a (c : ℤ)
    let β₁ : Fin 3 → ℚ := β - ℓ • α
    let c₂ : ℕ := c₁.natAbs
    let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
    let t₁ : ℤ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
    let m₁' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₁ - remQuo a r₁ • α else (m₂ - β₁) - remQuo a (r₂ - c₁) • α
    let t₂ : ℤ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
    let m₂' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₂ - remQuo a r₂ • α else (m₁ - β₁) - remQuo a (r₁ - c₁) • α
    ⟨m₂' - t₂ • γ, m₁' - t₁ • γ, α - (a : ℤ) • γ, β₂ - (c₂ : ℤ) • γ⟩ ::
      euclidTerms c₂ β₂ γ α m₂' m₁' a t₂ t₁
termination_by a
decreasing_by
  have hc2_le : (sremExp a (c : ℤ)).natAbs ≤ a / 2 :=
    sremExp_natAbs_le_half (Nat.pos_of_ne_zero ha) (c : ℤ)
  omega

/-- Length bound: `euclidTerms` emits at most `Nat.log 2 a + 1` simple rational terms (`0 < a`). -/
theorem euclidTerms_length_le :
    ∀ (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ),
      (euclidTerms a α γ β m₁ m₂ c r₁ r₂).length ≤ if a = 0 then 0 else Nat.log 2 a + 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro α γ β m₁ m₂ c r₁ r₂
    rw [euclidTerms]
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases ha1 : a = 1
      · simp [ha1]
      · simp only [ha0, ↓reduceDIte, ha1, ↓reduceIte, List.length_cons]
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hc2_le : (sremExp a (c : ℤ)).natAbs ≤ a / 2 := sremExp_natAbs_le_half ha_pos (c : ℤ)
        have hc2_lt : (sremExp a (c : ℤ)).natAbs < a :=
          lt_of_le_of_lt hc2_le (Nat.div_lt_self ha_pos Nat.one_lt_two)
        have hih := ih (sremExp a (c : ℤ)).natAbs hc2_lt
          (if 0 ≤ sremExp a (c : ℤ) then β - sremQuo a (c : ℤ) • α
            else -(β - sremQuo a (c : ℤ) • α))
          γ α
          (if 0 ≤ sremExp a (c : ℤ) then m₂ - remQuo a r₂ • α
            else m₁ - (β - sremQuo a (c : ℤ) • α) - remQuo a (r₁ - sremExp a (c : ℤ)) • α)
          (if 0 ≤ sremExp a (c : ℤ) then m₁ - remQuo a r₁ • α
            else m₂ - (β - sremQuo a (c : ℤ) • α) - remQuo a (r₂ - sremExp a (c : ℤ)) • α)
          a
          (if 0 ≤ sremExp a (c : ℤ) then remExp a r₂ else remExp a (r₁ - sremExp a (c : ℤ)))
          (if 0 ≤ sremExp a (c : ℤ) then remExp a r₁ else remExp a (r₂ - sremExp a (c : ℤ)))
        by_cases hc20 : (sremExp a (c : ℤ)).natAbs = 0
        · rw [ite_eq_left hc20] at hih
          have : 0 ≤ Nat.log 2 a := Nat.zero_le _
          omega
        · have hc2_pos : 0 < (sremExp a (c : ℤ)).natAbs := Nat.pos_of_ne_zero hc20
          rw [ite_eq_right hc20] at hih
          have hlog : Nat.log 2 (sremExp a (c : ℤ)).natAbs + 1 ≤ Nat.log 2 a := by
            have h2c : 2 * (sremExp a (c : ℤ)).natAbs ≤ a := by omega
            rw [← Nat.log_mul_base Nat.one_lt_two hc2_pos.ne', mul_comm]
            exact Nat.log_mono_right h2c
          omega

/-- List of all denominator exponent vectors `(t.ω, t.θ)` appearing in a list of
`SimpleRatTerm`s. -/
def neededVecs (ts : List SimpleRatTerm) : List (Fin 3 → ℚ) :=
  ts.flatMap fun t ↦ [t.ω, t.θ]

theorem neededVecs_def (ts : List SimpleRatTerm) :
    neededVecs ts = ts.flatMap fun t ↦ [t.ω, t.θ] := by
  dsimp only [neededVecs]

@[simp]
theorem mem_neededVecs_iff (ts : List SimpleRatTerm) (v : Fin 3 → ℚ) :
    v ∈ neededVecs ts ↔ ∃ t ∈ ts, v = t.ω ∨ v = t.θ := by
  rw [neededVecs_def, List.mem_flatMap]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

@[simp]
theorem euclidTerms_zero (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) :
    euclidTerms 0 α γ β m₁ m₂ c r₁ r₂ = [] := by
  rw [euclidTerms]
  simp

theorem euclidTerms_one (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ) :
    euclidTerms 1 α γ β m₁ m₂ c r₁ r₂ =
      [⟨m₁ - r₁ • α, m₂ - r₂ • α, γ - α, β - (c : ℤ) • α⟩] := by
  rw [euclidTerms]
  simp

theorem euclidTerms_step {a : ℕ} (ha : a ≠ 0) (ha1 : a ≠ 1) (α γ β m₁ m₂ : Fin 3 → ℚ)
    (c : ℕ) (r₁ r₂ : ℤ) :
    let ℓ : ℤ := sremQuo a (c : ℤ)
    let c₁ : ℤ := sremExp a (c : ℤ)
    let β₁ : Fin 3 → ℚ := β - ℓ • α
    let c₂ : ℕ := c₁.natAbs
    let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
    let t₁ : ℤ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
    let m₁' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₁ - remQuo a r₁ • α else (m₂ - β₁) - remQuo a (r₂ - c₁) • α
    let t₂ : ℤ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
    let m₂' : Fin 3 → ℚ :=
      if 0 ≤ c₁ then m₂ - remQuo a r₂ • α else (m₁ - β₁) - remQuo a (r₁ - c₁) • α
    euclidTerms a α γ β m₁ m₂ c r₁ r₂ =
      ⟨m₂' - t₂ • γ, m₁' - t₁ • γ, α - (a : ℤ) • γ, β₂ - (c₂ : ℤ) • γ⟩ ::
        euclidTerms c₂ β₂ γ α m₂' m₁' a t₂ t₁ := by
  rw [euclidTerms]
  simp only [ha, ↓reduceDIte, ha1, ↓reduceIte]

/-- Every denominator exponent vector produced by `euclidTerms` is nonzero when
`LinearIndependent ℚ ![α, γ, β]`. -/
theorem neededVecs_ne_zero :
    ∀ (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ),
      LinearIndependent ℚ ![α, γ, β] →
        ∀ v ∈ neededVecs (euclidTerms a α γ β m₁ m₂ c r₁ r₂), v ≠ 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro α γ β m₁ m₂ c r₁ r₂ hlin v hv
    rw [euclidTerms] at hv
    by_cases ha0 : a = 0
    · simp [ha0, neededVecs] at hv
    · by_cases ha1 : a = 1
      · subst ha1
        simp only [one_ne_zero, ↓reduceDIte, ↓reduceIte, neededVecs, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · intro h0
          apply linearIndependent_fin3_ne_comb hlin (-1) 1 0 (Or.inr (Or.inl one_ne_zero))
          calc
            (-1 : ℚ) • α + (1 : ℚ) • γ + (0 : ℚ) • β = γ - α := by ext i; simp; ring
            _ = 0 := h0
        · intro h0
          apply linearIndependent_fin3_ne_comb hlin (-(c : ℚ)) 0 1 (Or.inr (Or.inr one_ne_zero))
          calc
            (-(c : ℚ)) • α + (0 : ℚ) • γ + (1 : ℚ) • β = β - (c : ℤ) • α := by
                ext i; simp; ring
            _ = 0 := h0
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        simp only [ha0, ↓reduceDIte, ha1, ↓reduceIte, neededVecs, List.flatMap_cons] at hv
        rw [List.mem_append] at hv
        let c₁ : ℤ := sremExp a (c : ℤ)
        let β₁ : Fin 3 → ℚ := β - sremQuo a (c : ℤ) • α
        let c₂ : ℕ := c₁.natAbs
        let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
        have hlin' := (srem_step_linearIndependent hlin a c).1
        rcases hv with hv_head | hv_tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_head
          rcases hv_head with rfl | rfl
          · intro h0
            apply linearIndependent_fin3_ne_comb hlin 1 (-(a : ℚ)) 0 (Or.inl one_ne_zero)
            calc
              (1 : ℚ) • α + (-(a : ℚ)) • γ + (0 : ℚ) • β = α - (a : ℤ) • γ := by
                  ext i; simp; ring
              _ = 0 := h0
          · intro h0
            apply linearIndependent_fin3_ne_comb hlin' 1 (-(c₂ : ℚ)) 0 (Or.inl one_ne_zero)
            calc
              (1 : ℚ) • β₂ + (-(c₂ : ℚ)) • γ + (0 : ℚ) • α = β₂ - (c₂ : ℤ) • γ := by
                  ext i; simp; ring
              _ = 0 := h0
        · have hc2_lt : c₂ < a :=
            (sremExp_natAbs_le_half ha_pos (c : ℤ)).trans_lt
              (Nat.div_lt_self ha_pos Nat.one_lt_two)
          exact ih c₂ hc2_lt β₂ γ α _ _ a _ _ hlin' v hv_tail

/-- Soundness of `euclidTerms`: under an injective character `χ` and linearly independent
exponent vectors `![α, γ, β]`, `F_term` equals the sum of `evalSimpleTerm` over `euclidTerms`. -/
theorem F_term_eq_sum_euclidTerms {K : Type*} [Field K]
    (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) (hχ : ∀ v : Fin 3 → ℚ, v ≠ 0 → zPow χ v ≠ 1) :
    ∀ (a : ℕ) (α γ β m₁ m₂ : Fin 3 → ℚ) (c : ℕ) (r₁ r₂ : ℤ),
      LinearIndependent ℚ ![α, γ, β] →
        F_term χ a α γ β m₁ m₂ c r₁ r₂ =
          ((euclidTerms a α γ β m₁ m₂ c r₁ r₂).map (evalSimpleTerm χ)).sum := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro α γ β m₁ m₂ c r₁ r₂ hlin
    rw [euclidTerms]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases ha1 : a = 1
      · subst ha1
        simp only [one_ne_zero, ↓reduceDIte, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        have hcop := zPow_ne_of_linearIndependent χ hχ hlin Nat.zero_lt_one c
        rw [evalSimpleTerm_def]
        exact F_term_one χ α γ β m₁ m₂ c r₁ r₂ hcop.2.1.symm (by simpa using hcop.2.2.1.symm)
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        simp only [ha0, ↓reduceDIte, ha1, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [longDiven χ hχ ha_pos α γ β m₁ m₂ c r₁ r₂ hlin]
        congr 1
        let c₁ : ℤ := sremExp a (c : ℤ)
        let β₁ : Fin 3 → ℚ := β - sremQuo a (c : ℤ) • α
        let c₂ : ℕ := c₁.natAbs
        let β₂ : Fin 3 → ℚ := if 0 ≤ c₁ then β₁ else -β₁
        have hlin' := (srem_step_linearIndependent hlin a c).1
        have hc2_lt : c₂ < a :=
          (sremExp_natAbs_le_half ha_pos (c : ℤ)).trans_lt
            (Nat.div_lt_self ha_pos Nat.one_lt_two)
        exact ih c₂ hc2_lt β₂ γ α _ _ a _ _ hlin'

end EuclidRecursionList

end Papers.arxiv_2406_18955
