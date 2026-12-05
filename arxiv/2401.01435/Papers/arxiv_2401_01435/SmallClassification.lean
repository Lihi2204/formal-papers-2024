module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01435.SmallClassificationTwo

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Classification for $r \in \{3, 4\}$

Formalization of Section 3 (`Theorem 3.4` and `Theorem 3.5`) of Sayak Sengupta's *Nilpotent
polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`), classifying all integer polynomials nilpotent
at `3` and `4` together with their exact nilpotency indices and associated finite orbit sequences.

## Main declarations

* `mem_nilpotentSet_three_iff`, `mem_nilpotentIndexSet_three_iff`,
  `nilpotencyIndex_le_three_of_mem_three`, `finiteOrbitSeq_of_mem_three` (**Theorem 3.4**):
  complete 8-family classification of $N_3$.
* `mem_nilpotentSet_four_iff`, `mem_nilpotentIndexSet_four_iff`,
  `nilpotencyIndex_le_four_of_mem_four`, `finiteOrbitSeq_of_mem_four` (**Theorem 3.5**):
  complete 8-family classification of $N_4$.

## Source correspondence

* Section 3, `Theorem 3.4`: `mem_nilpotentSet_three_iff`, `mem_nilpotentIndexSet_three_iff`,
  `nilpotencyIndex_le_three_of_mem_three`, `finiteOrbitSeq_of_mem_three`.
* Section 3, `Theorem 3.5`: `mem_nilpotentSet_four_iff`, `mem_nilpotentIndexSet_four_iff`,
  `nilpotencyIndex_le_four_of_mem_four`, `finiteOrbitSeq_of_mem_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section Helpers

private lemma nilpotent_three_of_mem_sub {u : ℤ[X]}
    (hu : u ∈ nilpotentIndexSet 3 (nilpotencyIndex u 3))
    {k : ℕ} (hk : ConsecutiveStepAt u 3 k) (a : ℤ) (ha : a ≠ 0) (ha_eq : a = iterDiff u 3 k)
    (hk_lt : k < nilpotencyIndex u 3) :
    ∃ v : ℤ[X], C a * v = u.comp (C a * X) ∧
      v ∈ nilpotentIndexSet ((3 + k : ℤ) / a) (nilpotencyIndex u 3 - k) ∧
      a ∣ (3 + k : ℤ) :=
  scaleDiv_of_consecutiveStepAt (by norm_num) hu hk a ha ha_eq hk_lt

private lemma nilpotent_four_of_mem_sub {u : ℤ[X]}
    (hu : u ∈ nilpotentIndexSet 4 (nilpotencyIndex u 4))
    {k : ℕ} (hk : ConsecutiveStepAt u 4 k) (a : ℤ) (ha : a ≠ 0) (ha_eq : a = iterDiff u 4 k)
    (hk_lt : k < nilpotencyIndex u 4) :
    ∃ v : ℤ[X], C a * v = u.comp (C a * X) ∧
      v ∈ nilpotentIndexSet ((4 + k : ℤ) / a) (nilpotencyIndex u 4 - k) ∧
      a ∣ (4 + k : ℤ) :=
  scaleDiv_of_consecutiveStepAt (by norm_num) hu hk a ha ha_eq hk_lt

private lemma impossible_N2_eval_rat {v : ℤ[X]} (hv2 : v ∈ nilpotentSet 2)
    (hv2_val : v.eval 2 = 3) {a b : ℤ} (hb : b ≠ 0) {c : ℚ}
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) = c)
    {c₄ d₄ : ℤ} (hd₄ : d₄ ≠ 0) (hcop₄ : IsCoprime c₄ d₄) {p₄ : ℕ} (hp₄ : p₄.Prime)
    (hpd₄ : (p₄ : ℤ) ∣ d₄) (hpb₄ : ¬ (p₄ : ℤ) ∣ b)
    (heq₄ : (c - (-3 * ((a : ℚ) / b - 3))) /
      (((a : ℚ) / b - 2) * ((a : ℚ) / b - 3)) = (c₄ : ℚ) / d₄)
    {c₆ d₆ : ℤ} (hd₆ : d₆ ≠ 0) (hcop₆ : IsCoprime c₆ d₆) {p₆ : ℕ} (hp₆ : p₆.Prime)
    (hpd₆ : (p₆ : ℤ) ∣ d₆) (hpb₆ : ¬ (p₆ : ℤ) ∣ b)
    (heq₆ : (c - (-((a : ℚ) / b - 5) * (((a : ℚ) / b) ^ 2 - 4 * ((a : ℚ) / b) + 5))) /
      (((a : ℚ) / b - 2) * ((a : ℚ) / b - 3) * ((a : ℚ) / b - 4) * ((a : ℚ) / b - 5)) =
      (c₆ : ℚ) / d₆) :
    False := by
  have hbranch : ∀ {f₀ g₀ : ℤ[X]} {c' d' : ℤ} {p' : ℕ},
      (∃ p : ℤ[X], v = f₀ + p * g₀) →
      d' ≠ 0 → IsCoprime c' d' → p'.Prime → (p' : ℤ) ∣ d' → ¬ (p' : ℤ) ∣ b →
      (c - (f₀.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b)) /
        (g₀.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) = (c' : ℚ) / d' → False := by
    intro f₀ g₀ c' d' p' hv_eq hd' hcop' hp' hpd' hpb' heq'
    have hc' : c' ≠ 0 := by
      rintro rfl
      have hunit : IsUnit d' := isCoprime_zero_left.mp hcop'
      exact hp'.not_dvd_one (Int.ofNat_dvd.mp (dvd_trans hpd' hunit.dvd))
    have hdiv_ne : (c' : ℚ) / d' ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr hc') (Int.cast_ne_zero.mpr hd')
    have hg_ne : (g₀.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) ≠ 0 := by
      intro hg0
      rw [hg0, div_zero] at heq'
      exact hdiv_ne heq'.symm
    exact not_exists_int_poly_of_affine_rat hv_eq hfrac hg_ne
      (heq' ▸ no_int_poly_eval_rat_of_prime_dvd hb hd' hcop' hp' hpd' hpb')
  rcases mem_nilpotentSet_two_iff.mp hv2 with
      ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, hp⟩ | ⟨p, rfl⟩ | ⟨p, hp⟩
  · simp at hv2_val
  · simp at hv2_val
  · simp at hv2_val
  · refine hbranch (f₀ := -C 3 * (X - C 3)) (g₀ := (X - C 2) * (X - C 3))
      ⟨p, by rw [hp]; ring⟩ hd₄ hcop₄ hp₄ hpd₄ hpb₄ ?_
    simpa [eq_intCast] using heq₄
  · simp at hv2_val
  · refine hbranch (f₀ := -(X - C 5) * (X ^ 2 - C 4 * X + C 5))
        (g₀ := (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5))
      ⟨p, by rw [hp]; ring⟩ hd₆ hcop₆ hp₆ hpd₆ hpb₆ ?_
    simpa [eq_intCast] using heq₆

end Helpers

section Theorem34

private lemma impossible_lagrange_3_6_9_0 {u : ℤ[X]}
    (h3 : u.eval 3 = 6) (h6 : u.eval 6 = 9) (h9 : u.eval 9 = 0) : False := by
  let r : Fin 4 → ℤ := ![3, 6, 9, 0]
  have hr : Pairwise fun i j : Fin 3 ↦ r i.castSucc ≠ r j.castSucc := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  let p : ℚ[X] := C (-2 / 3 : ℚ) * X ^ 2 + C 7 * X - C 9
  have hp_deg : p.degree < (3 : ℕ) := by
    have h1 : (C (-2 / 3 : ℚ) * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
      natDegree_C_mul_X_pow_le (-2 / 3 : ℚ) 2
    have h2 : (C 7 * X : ℚ[X]).natDegree ≤ 2 := by simp
    have h3' : (C 9 : ℚ[X]).natDegree ≤ 2 := by simp
    have hnd : p.natDegree ≤ 2 :=
      le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2)) h3')
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd))
  have hp_eval : ∀ i : Fin 3, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ) := by
    intro i
    fin_cases i <;> simp only [p, r, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
      eval_X] <;> norm_num
  have hnot : ¬ ∃ z : ℤ, (z : ℚ) = p.coeff 2 := by
    rintro ⟨z, hz⟩
    have hc : p.coeff 2 = -2 / 3 := by
      simp only [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc] at hz
    have hmul : (z : ℚ) * 3 = -2 := by linarith
    have hmulZ : z * 3 = -2 := by exact_mod_cast hmul
    omega
  exact not_exists_int_poly_of_explicit_lagrange hr hp_deg hp_eval hnot
    ⟨u, fun i ↦ by fin_cases i <;> simp [r, h3, h6, h9]⟩

private lemma impossible_N2_eval_2_at_3_2 {v : ℤ[X]} (hv2 : v ∈ nilpotentSet 2)
    (hv2_val : v.eval 2 = 3)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((3 : ℚ) / 2) = 2) : False :=
  impossible_N2_eval_rat hv2 hv2_val (a := 3) (b := 2) (by norm_num) hfrac
    (c₄ := -10) (d₄ := 3) (by norm_num) (by decide) (by decide : Nat.Prime 3)
    (by norm_num) (by norm_num) (by norm_num)
    (c₆ := -38) (d₆ := 105) (by norm_num) (by decide) (by decide : Nat.Prime 3)
    (by norm_num) (by norm_num) (by norm_num)

private lemma impossible_N1_eval_1_at_3_4 {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1)
    (hv1_val : v.eval 1 = 2)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((3 : ℚ) / 4) = 1) : False :=
  impossible_N1_eval_rat hv1 (by omega) (a := 3) (b := 4) (by norm_num) hfrac
    (c₂ := -24) (d₂ := 5) (by norm_num) (by decide) (by decide : Nat.Prime 5)
    (by norm_num) (by norm_num) (by norm_num)
    (c₃ := 8) (d₃ := 45) (by norm_num) (by decide) (by decide : Nat.Prime 3)
    (by norm_num) (by norm_num) (by norm_num)

private lemma impossible_N1_eval_1_at_4_5 {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1)
    (hv1_val : v.eval 1 = 2)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((4 : ℚ) / 5) = 1) : False :=
  impossible_N1_eval_rat hv1 (by omega) (a := 4) (b := 5) (by norm_num) hfrac
    (c₂ := -35) (d₂ := 6) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)
    (c₃ := 20) (d₃ := 33) (by norm_num) (by decide) (by decide : Nat.Prime 3)
    (by norm_num) (by norm_num) (by norm_num)

private lemma eval_families_three (p : ℤ[X]) :
    ((X - C 3) * p).eval 3 = 0 ∧
    (C 2 * (X - C 2) + p * (X - C 2) * (X - C 3)).eval 3 = 2 ∧
      (C 2 * (X - C 2) + p * (X - C 2) * (X - C 3)).eval 2 = 0 ∧
    (-C 2 * (X - C 6) + p * (X - C 3) * (X - C 6)).eval 3 = 6 ∧
      (-C 2 * (X - C 6) + p * (X - C 3) * (X - C 6)).eval 6 = 0 ∧
    (-C 4 * (X - C 4) + p * (X - C 3) * (X - C 4)).eval 3 = 4 ∧
      (-C 4 * (X - C 4) + p * (X - C 3) * (X - C 4)).eval 4 = 0 ∧
    (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3)).eval 3 = 2 ∧
      (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3)).eval 2 = 1 ∧
      (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3)).eval 1 = 0 ∧
    (-(C 3 * X - C 13) * (X - C 2) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 3 = 4 ∧
      (-(C 3 * X - C 13) * (X - C 2) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 4 = 2 ∧
      (-(C 3 * X - C 13) * (X - C 2) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 2 = 0 ∧
    (-(X - C 5) * (C 3 * X - C 7) + p * (X - C 3) * (X - C 4) * (X - C 5)).eval 3 = 4 ∧
      (-(X - C 5) * (C 3 * X - C 7) + p * (X - C 3) * (X - C 4) * (X - C 5)).eval 4 = 5 ∧
      (-(X - C 5) * (C 3 * X - C 7) + p * (X - C 3) * (X - C 4) * (X - C 5)).eval 5 = 0 ∧
    (-C 2 * (X - C 4) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 3 = 2 ∧
      (-C 2 * (X - C 4) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 2 = 4 ∧
      (-C 2 * (X - C 4) + p * (X - C 2) * (X - C 3) * (X - C 4)).eval 4 = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_one]
    ring

/-- Complete classification of `nilpotentSet 3`:
1. `(X - 3) * p` (index 1, `[3, 0]`)
2. `2 * (X - 2) + p * (X - 2) * (X - 3)` (index 2, `[3, 2, 0]`)
3. `-2 * (X - 6) + p * (X - 3) * (X - 6)` (index 2, `[3, 6, 0]`)
4. `-4 * (X - 4) + p * (X - 3) * (X - 4)` (index 2, `[3, 4, 0]`)
5. `(X - 1) + p * (X - 1) * (X - 2) * (X - 3)` (index 3, `[3, 2, 1, 0]`)
6. `-(3 * X - 13) * (X - 2) + p * (X - 2) * (X - 3) * (X - 4)` (index 3, `[3, 4, 2, 0]`)
7. `-(X - 5) * (3 * X - 7) + p * (X - 3) * (X - 4) * (X - 5)` (index 3, `[3, 4, 5, 0]`)
8. `-2 * (X - 4) + p * (X - 2) * (X - 3) * (X - 4)` (index 3, `[3, 2, 4, 0]`). -/
theorem mem_nilpotentSet_three_iff {u : ℤ[X]} :
    u ∈ nilpotentSet 3 ↔
      (∃ p : ℤ[X], u = (X - C 3) * p) ∨
      (∃ p : ℤ[X], u = C 2 * (X - C 2) + p * (X - C 2) * (X - C 3)) ∨
      (∃ p : ℤ[X], u = -C 2 * (X - C 6) + p * (X - C 3) * (X - C 6)) ∨
      (∃ p : ℤ[X], u = -C 4 * (X - C 4) + p * (X - C 3) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2) * (X - C 3)) ∨
      (∃ p : ℤ[X], u = -(C 3 * X - C 13) * (X - C 2) +
        p * (X - C 2) * (X - C 3) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = -(X - C 5) * (C 3 * X - C 7) +
        p * (X - C 3) * (X - C 4) * (X - C 5)) ∨
      (∃ p : ℤ[X], u = -C 2 * (X - C 4) + p * (X - C 2) * (X - C 3) * (X - C 4)) := by
  constructor
  · intro hu
    have hu_idx : u ∈ nilpotentIndexSet 3 (nilpotencyIndex u 3) := ⟨hu, rfl⟩
    obtain ⟨k, hk⟩ := exists_consecutiveStepAt_of_nilpotent (by norm_num) hu
    have hk_le : k ≤ 3 := by
      have hle := consecutiveStepCount_le_stepBound (by norm_num) (by norm_num) hu_idx hk
      rwa [nilpotentStepBound_eq_three (by norm_num) (by norm_num)] at hle
    have hidx_pos : 0 < nilpotencyIndex u 3 := nilpotencyIndex_pos hu
    have hidx_zero : (fun x ↦ u.eval x)^[nilpotencyIndex u 3] 3 = 0 :=
      iterate_eval_nilpotencyIndex hu
    have hk_lt : k < nilpotencyIndex u 3 :=
      lt_nilpotencyIndex_of_consecutiveStepAt (by norm_num) hk hu
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · have hu3_ne4 : u.eval 3 ≠ 4 := by simpa using hk.2
      have hdvd : (u.eval 3 - 3) ∣ 3 := by
        simpa [iterDiff_zero] using iterDiff_dvd_iterate hidx_pos.le hidx_zero
      have h_cases : u.eval 3 = 0 ∨ u.eval 3 = 2 ∨ u.eval 3 = 6 := by
        rcases dvd_three_cases hdvd with h1 | hm1 | h3 | hm3 <;> omega
      rcases h_cases with h3_0 | h3_2 | h3_6
      · exact Or.inl (dvd_iff_isRoot.mpr h3_0)
      · have hm1 : 1 < nilpotencyIndex u 3 := by
          rcases Nat.lt_or_ge (nilpotencyIndex u 3) 2 with hlt | hge
          · have : nilpotencyIndex u 3 = 1 := by omega
            rw [this, Function.iterate_one] at hidx_zero; omega
          · exact hge
        have hu_nil2 : u ∈ nilpotentSet 2 := by
          refine ⟨nilpotencyIndex u 3 - 1, Nat.sub_pos_of_lt hm1, ?_⟩
          have hadd : (fun x ↦ u.eval x)^[nilpotencyIndex u 3 - 1] (u.eval 3) =
              (fun x ↦ u.eval x)^[nilpotencyIndex u 3] 3 := by
            rw [← Function.iterate_succ_apply (fun x ↦ u.eval x) (nilpotencyIndex u 3 - 1) 3,
              Nat.succ_eq_add_one, Nat.sub_add_cancel hm1.le]
          rw [h3_2] at hadd
          exact hadd.trans hidx_zero
        rcases mem_nilpotentSet_two_iff.mp hu_nil2 with
            ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · have h2_0 : u.eval 2 = 0 := by rw [hq]; simp
          obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := C 2 * (X - C 2)) (a := 2) (b := 3)
            (by decide) (by rw [h2_0]; simp)
            (by rw [h3_2]; simp only [eval_mul, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inl ⟨p, hp⟩)
        · have h2_1 : u.eval 2 = 1 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C]; ring
          have h1_0 : u.eval 1 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C]; ring
          obtain ⟨p, hp⟩ := poly_eq_add_mul3 (f := X - 1) (a := 1) (b := 2) (c := 3)
            (by decide) (by decide) (by decide)
            (by rw [h1_0]; simp) (by rw [h2_1]; simp) (by rw [h3_2]; simp)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))
        · have h2_4 : u.eval 2 = 4 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          have h4_0 : u.eval 4 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          obtain ⟨p, hp⟩ := poly_eq_add_mul3 (f := -C 2 * (X - C 4)) (a := 2) (b := 3) (c := 4)
            (by decide) (by decide) (by decide)
            (by rw [h2_4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
            (by rw [h3_2]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
            (by rw [h4_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp⟩))))))
        · exfalso
          have h2_3 : u.eval 2 = 3 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          exact not_nilpotent_of_cycle2 (u := u) (r := 3) (a := 2) (b := 3) (j := 1)
            (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
            (by simpa using h3_2) h2_3 h3_2 (by omega) (by omega) hu
        · exfalso
          have he := congrArg (fun f : ℤ[X] ↦ f.eval 3) hq
          rw [h3_2] at he
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_one] at he
          omega
        · exfalso
          have h2_3 : u.eval 2 = 3 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
              eval_X]; ring
          exact not_nilpotent_of_cycle2 (u := u) (r := 3) (a := 2) (b := 3) (j := 1)
            (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
            (by simpa using h3_2) h2_3 h3_2 (by omega) (by omega) hu
      · obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_three_of_mem_sub hu_idx hk 3 (by norm_num)
          (by simp [iterDiff_zero, h3_6]) hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, h3_6] at h
          linarith
        rcases mem_nilpotentSet_one_iff.mp hv_nil with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · exfalso; rw [hq] at hv1; simp at hv1
        · have hv2 : v.eval 2 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          have hu6 : u.eval 6 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv2, mul_zero] at h
            simpa [show (3 : ℤ) * 2 = 6 by norm_num] using h.symm
          obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 2 * (X - C 6)) (a := 3) (b := 6)
            (by decide)
            (by rw [h3_6]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
            (by rw [hu6]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inr (Or.inl ⟨p, hp⟩))
        · exfalso
          have hv2 : v.eval 2 = 3 := by
            rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
            ring
          have hv3 : v.eval 3 = 0 := by
            rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
            ring
          have hu6 : u.eval 6 = 9 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv2] at h
            simpa [show (3 : ℤ) * 2 = 6 by norm_num] using h.symm
          have hu9 : u.eval 9 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv3, mul_zero] at h
            simpa [show (3 : ℤ) * 3 = 9 by norm_num] using h.symm
          exact impossible_lagrange_3_6_9_0 h3_6 hu6 hu9
    · have hu3 : u.eval 3 = 4 := by simpa using hk.1 0 (by omega)
      have hu4_ne5 : u.eval 4 ≠ 5 := by simpa using hk.2
      have hit1 : (fun x ↦ u.eval x)^[1] 3 = 4 := by simpa using hu3
      have hid1 : iterDiff u 3 1 = u.eval 4 - 4 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit1]
      have hdvd : (u.eval 4 - 4) ∣ 4 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit1, hid1] at h
      have hu4_ne3 : u.eval 4 ≠ 3 := by
        intro h4_3
        exact not_nilpotent_of_cycle2 (u := u) (r := 3) (a := 4) (b := 3) (j := 1)
          (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
          hit1 h4_3 hu3 (by omega) (by omega) hu
      have h_cases : u.eval 4 = 2 ∨ u.eval 4 = 6 ∨ u.eval 4 = 0 ∨ u.eval 4 = 8 := by
        rcases dvd_four_cases hdvd with h1 | hm1 | h2 | hm2 | h4' | hm4 <;> omega
      rcases h_cases with hu4_2 | hu4_6 | hu4_0 | hu4_8
      · have hm1 : 1 < nilpotencyIndex u 3 := hk_lt
        have hu_nil2 : u ∈ nilpotentSet 2 := by
          have hadd : (fun x ↦ u.eval x)^[nilpotencyIndex u 3 - 1] 4 =
              (fun x ↦ u.eval x)^[nilpotencyIndex u 3] 3 := by
            rw [← hu3,
              ← Function.iterate_succ_apply (fun x ↦ u.eval x) (nilpotencyIndex u 3 - 1) 3,
              Nat.succ_eq_add_one, Nat.sub_add_cancel hm1.le]
          have hm2 : 1 < nilpotencyIndex u 3 - 1 := by
            rcases Nat.lt_or_ge (nilpotencyIndex u 3 - 1) 2 with hlt | hge
            · have h1' : nilpotencyIndex u 3 - 1 = 1 := by omega
              rw [h1', Function.iterate_one] at hadd
              rw [hadd.symm] at hidx_zero; omega
            · exact hge
          refine ⟨nilpotencyIndex u 3 - 1 - 1, Nat.sub_pos_of_lt hm2, ?_⟩
          have hadd2 : (fun x ↦ u.eval x)^[nilpotencyIndex u 3 - 1 - 1] 2 =
              (fun x ↦ u.eval x)^[nilpotencyIndex u 3 - 1] 4 := by
            rw [← hu4_2,
              ← Function.iterate_succ_apply (fun x ↦ u.eval x) (nilpotencyIndex u 3 - 1 - 1) 4,
              Nat.succ_eq_add_one, Nat.sub_add_cancel hm2.le]
          exact hadd2.trans (hadd.trans hidx_zero)
        have h2_0 : u.eval 2 = 0 := by
          rcases mem_nilpotentSet_two_iff.mp hu_nil2 with
              ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq]; simp
          · exfalso
            have he := congrArg (fun f : ℤ[X] ↦ f.eval 4) hq
            rw [hu4_2] at he
            simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C] at he
            omega
          · exfalso; rw [hq] at hu4_2
            simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at hu4_2; omega
          · exfalso; rw [hq] at hu3
            simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at hu3; omega
          · exfalso; rw [hq] at hu4_2
            simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_one] at hu4_2
            omega
          · exfalso; rw [hq] at hu4_2
            simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
              eval_X] at hu4_2; omega
        obtain ⟨p, hp⟩ := poly_eq_add_mul3 (f := -(C 3 * X - C 13) * (X - C 2))
          (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide)
          (by rw [h2_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu3]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu4_2]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))))
      · exfalso
        have hid1_val : (2 : ℤ) = iterDiff u 3 1 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_three_of_mem_sub hu_idx hk 2 (by norm_num)
          hid1_val hk_lt
        have hv_nil : v ∈ nilpotentSet 2 := by simpa using hv_mem.1
        have hv2 : v.eval 2 = 3 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, show (2 : ℤ) * 2 = 4 by norm_num,
            hu4_6] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 2) (by norm_num) hv 3
        rw [hu3] at hfrac
        exact impossible_N2_eval_2_at_3_2 hv_nil hv2 (by norm_num at hfrac; exact hfrac)
      · obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 4 * (X - C 4)) (a := 3) (b := 4)
          (by decide)
          (by rw [hu3]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu4_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))
      · exfalso
        have hid1_val : (4 : ℤ) = iterDiff u 3 1 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_three_of_mem_sub hu_idx hk 4 (by norm_num)
          hid1_val hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, hu4_8] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 4) (by norm_num) hv 3
        rw [hu3] at hfrac
        exact impossible_N1_eval_1_at_3_4 hv_nil hv1 (by norm_num at hfrac; exact hfrac)
    · have hu3 : u.eval 3 = 4 := by simpa using hk.1 0 (by omega)
      have hu4 : u.eval 4 = 5 := by simpa using hk.1 1 (by omega)
      have hu5_ne6 : u.eval 5 ≠ 6 := by simpa using hk.2
      have hit2 : (fun x ↦ u.eval x)^[2] 3 = 5 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
          hu3, hu4]
      have hid2 : iterDiff u 3 2 = u.eval 5 - 5 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit2]
      have hdvd : (u.eval 5 - 5) ∣ 5 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit2, hid2] at h
      have hu5_ne4 : u.eval 5 ≠ 4 := by
        intro h5_4
        exact not_nilpotent_of_cycle2 (u := u) (r := 3) (a := 4) (b := 5) (j := 1)
          (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
          (by simpa using hu3) hu4 h5_4 (by omega) (by omega) hu
      rcases dvd_five_cases hdvd with h1 | hm1 | h5 | hm5
      · omega
      · omega
      · exfalso
        have hid2_val : (5 : ℤ) = iterDiff u 3 2 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_three_of_mem_sub hu_idx hk 5 (by norm_num)
          hid2_val hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 5) (by norm_num) hv 4
        rw [hu4] at hfrac
        exact impossible_N1_eval_1_at_4_5 hv_nil hv1 (by norm_num at hfrac; exact hfrac)
      · have hu5_0 : u.eval 5 = 0 := by omega
        obtain ⟨p, hp⟩ := poly_eq_add_mul3 (f := -(X - C 5) * (C 3 * X - C 7))
          (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide)
          (by rw [hu3]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu5_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))))
    · exfalso
      have hu3 : u.eval 3 = 4 := by simpa using hk.1 0 (by omega)
      have hu4 : u.eval 4 = 5 := by simpa using hk.1 1 (by omega)
      have hu5 : u.eval 5 = 6 := by simpa using hk.1 2 (by omega)
      have hu6_ne7 : u.eval 6 ≠ 7 := by simpa using hk.2
      have hit3 : (fun x ↦ u.eval x)^[3] 3 = 6 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
          show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
          hu3, hu4, hu5]
      have hid3 : iterDiff u 3 3 = u.eval 6 - 6 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit3]
      have hdvd : (u.eval 6 - 6) ∣ 6 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit3, hid3] at h
      have h_odd : (2 : ℤ) ∣ u.eval 6 - 5 := by
        simpa [hu4] using u.sub_dvd_eval_sub 6 4
      have h_mod3 : (3 : ℤ) ∣ u.eval 6 - 4 := by
        simpa [hu3] using u.sub_dvd_eval_sub 6 3
      have hu6_ne5 : u.eval 6 ≠ 5 := by
        intro h6_5
        exact not_nilpotent_of_cycle2 (u := u) (r := 3) (a := 5) (b := 6) (j := 2)
          (fun i hi ↦ by
            rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
            · norm_num
            · rw [Function.iterate_one, hu3]; decide)
          (by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
              hu3, hu4])
          hu5 h6_5 (by omega) (by omega) hu
      rcases dvd_six_cases hdvd with h1 | hm1 | h2 | hm2 | h3 | hm3 | h6 | hm6 <;> omega
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ |
        ⟨p, rfl⟩)
    · exact ⟨1, Nat.one_pos, (eval_families_three p).1⟩
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.1, (eval_families_three p).2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.1, (eval_families_three p).2.2.2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.2.2.1, (eval_families_three p).2.2.2.2.2.2.1]
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.2.2.2.2.1, (eval_families_three p).2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.1]
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.1]
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Exact index classification of `nilpotentIndexSet 3 i` into the eight indexed families
classifying `nilpotentSet 3`. -/
lemma mem_nilpotentIndexSet_three_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet 3 i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X - C 3) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = C 2 * (X - C 2) + p * (X - C 2) * (X - C 3)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * (X - C 6) + p * (X - C 3) * (X - C 6)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 4 * (X - C 4) + p * (X - C 3) * (X - C 4)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2) * (X - C 3)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = -(C 3 * X - C 13) * (X - C 2) +
        p * (X - C 2) * (X - C 3) * (X - C 4)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = -(X - C 5) * (C 3 * X - C 7) +
        p * (X - C 3) * (X - C 4) * (X - C 5)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = -C 2 * (X - C 4) + p * (X - C 2) * (X - C 3) * (X - C 4)) := by
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_three_iff.mp hu_nil with
        ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨nilpotencyIndex_eq_one_iff.mpr (eval_families_three p).1, ⟨p, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨index_two_of_eval (eval_families_three p).2.1
        (eval_families_three p).2.2.1 (by norm_num), ⟨p, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨index_two_of_eval (eval_families_three p).2.2.2.1
        (eval_families_three p).2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval
        (eval_families_three p).2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.1 (eval_families_three p).2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by norm_num), ⟨p, rfl⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨index_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))))
  · intro h
    have hu : u ∈ nilpotentSet 3 := by
      rw [mem_nilpotentSet_three_iff]
      rcases h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ |
          ⟨_, hp⟩ | ⟨_, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))
    refine ⟨hu, ?_⟩
    rcases h with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ |
        ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩
    · exact nilpotencyIndex_eq_one_iff.mpr (eval_families_three p).1
    · exact index_two_of_eval (eval_families_three p).2.1
        (eval_families_three p).2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_three p).2.2.2.1
        (eval_families_three p).2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_three p).2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.1 (by norm_num)
    · exact index_three_of_eval (eval_families_three p).2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
    · exact index_three_of_eval (eval_families_three p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
    · exact index_three_of_eval (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
    · exact index_three_of_eval (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)

/-- Every polynomial `u ∈ nilpotentSet 3` has `nilpotencyIndex u 3 ≤ 3`. -/
lemma nilpotencyIndex_le_three_of_mem_three {u : ℤ[X]} (hu : u ∈ nilpotentSet 3) :
    nilpotencyIndex u 3 ≤ 3 := by
  have h : u ∈ nilpotentIndexSet 3 (nilpotencyIndex u 3) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_three_iff] at h
  rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;>
    omega

/-- Associated finite orbit sequences at `3` for all `u ∈ nilpotentSet 3`. -/
lemma finiteOrbitSeq_of_mem_three {u : ℤ[X]} (hu : u ∈ nilpotentSet 3) :
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 2, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 6, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 4, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 2, 1, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 4, 2, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 4, 5, 0] ∨
    finiteOrbitSeq u 3 (nilpotencyIndex u 3) = [3, 2, 4, 0] := by
  have h : u ∈ nilpotentIndexSet 3 (nilpotencyIndex u 3) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_three_iff] at h
  rcases h with ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ |
      ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩
  · rw [hi]; exact Or.inl (finiteOrbitSeq_one_of_eval (eval_families_three p).1)
  · rw [hi]; exact Or.inr (Or.inl (finiteOrbitSeq_two_of_eval (eval_families_three p).2.1
      (eval_families_three p).2.2.1))
  · rw [hi]; exact Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_three p).2.2.2.1 (eval_families_three p).2.2.2.2.1)))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_three p).2.2.2.2.2.1 (eval_families_three p).2.2.2.2.2.2.1))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_three_of_eval
      (eval_families_three p).2.2.2.2.2.2.2.1 (eval_families_three p).2.2.2.2.2.2.2.2.1
      (eval_families_three p).2.2.2.2.2.2.2.2.2.1)))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_three_of_eval
      (eval_families_three p).2.2.2.2.2.2.2.2.2.2.1
      (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.1
      (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.1))))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (finiteOrbitSeq_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (finiteOrbitSeq_three_of_eval
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_three p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))

end Theorem34

section Theorem35

private lemma impossible_lagrange_4_6_8_10_0 {u : ℤ[X]}
    (h4 : u.eval 4 = 6) (h6 : u.eval 6 = 8) (h8 : u.eval 8 = 10) (h10 : u.eval 10 = 0) :
    False := by
  let r : Fin 5 → ℤ := ![4, 6, 8, 10, 0]
  have hr : Pairwise fun i j : Fin 4 ↦ r i.castSucc ≠ r j.castSucc := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  let p : ℚ[X] := C (-1 / 4 : ℚ) * X ^ 3 + C (9 / 2 : ℚ) * X ^ 2 - C 25 * X + C 50
  have hp_deg : p.degree < (4 : ℕ) := by
    have h1 : (C (-1 / 4 : ℚ) * X ^ 3 : ℚ[X]).natDegree ≤ 3 :=
      natDegree_C_mul_X_pow_le (-1 / 4 : ℚ) 3
    have h2 : (C (9 / 2 : ℚ) * X ^ 2 : ℚ[X]).natDegree ≤ 3 :=
      le_trans (natDegree_C_mul_X_pow_le (9 / 2 : ℚ) 2) (by decide)
    have h3' : (C 25 * X : ℚ[X]).natDegree ≤ 3 := by simp
    have h4' : (C 50 : ℚ[X]).natDegree ≤ 3 := by simp
    have hnd : p.natDegree ≤ 3 :=
      le_trans (natDegree_add_le _ _)
        (max_le (le_trans (natDegree_sub_le _ _)
          (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2)) h3')) h4')
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd))
  have hp_eval : ∀ i : Fin 4, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ) := by
    intro i
    fin_cases i <;> simp only [p, r, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
      eval_X] <;> norm_num
  have hnot : ¬ ∃ z : ℤ, (z : ℚ) = p.coeff 3 := by
    rintro ⟨z, hz⟩
    have hc : p.coeff 3 = -1 / 4 := by
      simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc] at hz
    have hmul : (z : ℚ) * 4 = -1 := by linarith
    have hmulZ : z * 4 = -1 := by exact_mod_cast hmul
    omega
  exact not_exists_int_poly_of_explicit_lagrange hr hp_deg hp_eval hnot
    ⟨u, fun i ↦ by fin_cases i <;> simp [r, h4, h6, h8, h10]⟩

private lemma impossible_lagrange_4_8_12_0 {u : ℤ[X]}
    (h4 : u.eval 4 = 8) (h8 : u.eval 8 = 12) (h12 : u.eval 12 = 0) : False := by
  let r : Fin 4 → ℤ := ![4, 8, 12, 0]
  have hr : Pairwise fun i j : Fin 3 ↦ r i.castSucc ≠ r j.castSucc := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  let p : ℚ[X] := C (-1 / 2 : ℚ) * X ^ 2 + C 7 * X - C 12
  have hp_deg : p.degree < (3 : ℕ) := by
    have h1 : (C (-1 / 2 : ℚ) * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
      natDegree_C_mul_X_pow_le (-1 / 2 : ℚ) 2
    have h2 : (C 7 * X : ℚ[X]).natDegree ≤ 2 := by simp
    have h3' : (C 12 : ℚ[X]).natDegree ≤ 2 := by simp
    have hnd : p.natDegree ≤ 2 :=
      le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2)) h3')
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd))
  have hp_eval : ∀ i : Fin 3, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ) := by
    intro i
    fin_cases i <;> simp only [p, r, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
      eval_X] <;> norm_num
  have hnot : ¬ ∃ z : ℤ, (z : ℚ) = p.coeff 2 := by
    rintro ⟨z, hz⟩
    have hc : p.coeff 2 = -1 / 2 := by
      simp only [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc] at hz
    have hmul : (z : ℚ) * 2 = -1 := by linarith
    have hmulZ : z * 2 = -1 := by exact_mod_cast hmul
    omega
  exact not_exists_int_poly_of_explicit_lagrange hr hp_deg hp_eval hnot
    ⟨u, fun i ↦ by fin_cases i <;> simp [r, h4, h8, h12]⟩

private lemma impossible_N2_eval_2_at_5_3 {v : ℤ[X]} (hv2 : v ∈ nilpotentSet 2)
    (hv2_val : v.eval 2 = 3)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((5 : ℚ) / 3) = 2) : False :=
  impossible_N2_eval_rat hv2 hv2_val (a := 5) (b := 3) (by norm_num) hfrac
    (c₄ := -9) (d₄ := 2) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)
    (c₆ := -69) (d₆ := 140) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)

private lemma impossible_N1_eval_1_at_6_7 {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1)
    (hv1_val : v.eval 1 = 2)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((6 : ℚ) / 7) = 1) : False :=
  impossible_N1_eval_rat hv1 (by omega) (a := 6) (b := 7) (by norm_num) hfrac
    (c₂ := -63) (d₂ := 8) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)
    (c₃ := 91) (d₃ := 60) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)

private lemma eval_families_four (p : ℤ[X]) :
    ((X - C 4) * p).eval 4 = 0 ∧
    (C 3 * (X - C 3) + p * (X - C 3) * (X - C 4)).eval 4 = 3 ∧
      (C 3 * (X - C 3) + p * (X - C 3) * (X - C 4)).eval 3 = 0 ∧
    (-C 3 * (X - C 6) + p * (X - C 4) * (X - C 6)).eval 4 = 6 ∧
      (-C 3 * (X - C 6) + p * (X - C 4) * (X - C 6)).eval 6 = 0 ∧
    (X - C 2 + p * (X - C 2) * (X - C 4)).eval 4 = 2 ∧
      (X - C 2 + p * (X - C 2) * (X - C 4)).eval 2 = 0 ∧
    (-C 2 * (X - C 8) + p * (X - C 4) * (X - C 8)).eval 4 = 8 ∧
      (-C 2 * (X - C 8) + p * (X - C 4) * (X - C 8)).eval 8 = 0 ∧
    (-C 5 * (X - C 5) + p * (X - C 4) * (X - C 5)).eval 4 = 5 ∧
      (-C 5 * (X - C 5) + p * (X - C 4) * (X - C 5)).eval 5 = 0 ∧
    (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)).eval 4 = 3 ∧
      (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)).eval 3 = 2 ∧
      (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)).eval 2 = 1 ∧
      (X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)).eval 1 = 0 ∧
    (-(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)).eval 4 = 5 ∧
      (-(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)).eval 5 = 6 ∧
      (-(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)).eval 6 = 3 ∧
      (-(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)).eval 3 = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_one]
    ring

/-- Complete classification of `nilpotentSet 4`:
1. `(X - 4) * p` (index 1, `[4, 0]`)
2. `3 * (X - 3) + p * (X - 3) * (X - 4)` (index 2, `[4, 3, 0]`)
3. `-3 * (X - 6) + p * (X - 4) * (X - 6)` (index 2, `[4, 6, 0]`)
4. `(X - 2) + p * (X - 2) * (X - 4)` (index 2, `[4, 2, 0]`)
5. `-2 * (X - 8) + p * (X - 4) * (X - 8)` (index 2, `[4, 8, 0]`)
6. `-5 * (X - 5) + p * (X - 4) * (X - 5)` (index 2, `[4, 5, 0]`)
7. `(X - 1) + p * (X - 1) * (X - 2) * (X - 3) * (X - 4)` (index 4, `[4, 3, 2, 1, 0]`)
8. `-(2 * X - 13) * (X - 3) + p * (X - 3) * (X - 4) * (X - 5) * (X - 6)`
   (index 4, `[4, 5, 6, 3, 0]`). -/
theorem mem_nilpotentSet_four_iff {u : ℤ[X]} :
    u ∈ nilpotentSet 4 ↔
      (∃ p : ℤ[X], u = (X - C 4) * p) ∨
      (∃ p : ℤ[X], u = C 3 * (X - C 3) + p * (X - C 3) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = -C 3 * (X - C 6) + p * (X - C 4) * (X - C 6)) ∨
      (∃ p : ℤ[X], u = X - C 2 + p * (X - C 2) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = -C 2 * (X - C 8) + p * (X - C 4) * (X - C 8)) ∨
      (∃ p : ℤ[X], u = -C 5 * (X - C 5) + p * (X - C 4) * (X - C 5)) ∨
      (∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = -(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)) := by
  constructor
  · intro hu
    have hu_idx : u ∈ nilpotentIndexSet 4 (nilpotencyIndex u 4) := ⟨hu, rfl⟩
    obtain ⟨k, hk⟩ := exists_consecutiveStepAt_of_nilpotent (by norm_num) hu
    have hk_le : k ≤ 3 := by
      have hle := consecutiveStepCount_le_stepBound (by norm_num) (by norm_num) hu_idx hk
      rwa [nilpotentStepBound_eq_three (by norm_num) (by norm_num)] at hle
    have hidx_pos : 0 < nilpotencyIndex u 4 := nilpotencyIndex_pos hu
    have hidx_zero : (fun x ↦ u.eval x)^[nilpotencyIndex u 4] 4 = 0 :=
      iterate_eval_nilpotencyIndex hu
    have hk_lt : k < nilpotencyIndex u 4 :=
      lt_nilpotencyIndex_of_consecutiveStepAt (by norm_num) hk hu
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · have hu4_ne5 : u.eval 4 ≠ 5 := by simpa using hk.2
      have hdvd : (u.eval 4 - 4) ∣ 4 := by
        simpa [iterDiff_zero] using iterDiff_dvd_iterate hidx_pos.le hidx_zero
      have h_cases : u.eval 4 = 0 ∨ u.eval 4 = 3 ∨ u.eval 4 = 6 ∨
          u.eval 4 = 2 ∨ u.eval 4 = 8 := by
        rcases dvd_four_cases hdvd with h1 | hm1 | h2 | hm2 | h4' | hm4 <;> omega
      rcases h_cases with h4_0 | h4_3 | h4_6 | h4_2 | h4_8
      · exact Or.inl (dvd_iff_isRoot.mpr h4_0)
      · have hm1 : 1 < nilpotencyIndex u 4 := by
          rcases Nat.lt_or_ge (nilpotencyIndex u 4) 2 with hlt | hge
          · have : nilpotencyIndex u 4 = 1 := by omega
            rw [this, Function.iterate_one] at hidx_zero; omega
          · exact hge
        have hu_nil3 : u ∈ nilpotentSet 3 := by
          refine ⟨nilpotencyIndex u 4 - 1, Nat.sub_pos_of_lt hm1, ?_⟩
          have hadd : (fun x ↦ u.eval x)^[nilpotencyIndex u 4 - 1] (u.eval 4) =
              (fun x ↦ u.eval x)^[nilpotencyIndex u 4] 4 := by
            rw [← Function.iterate_succ_apply (fun x ↦ u.eval x) (nilpotencyIndex u 4 - 1) 4,
              Nat.succ_eq_add_one, Nat.sub_add_cancel hm1.le]
          rw [h4_3] at hadd
          exact hadd.trans hidx_zero
        rcases mem_nilpotentSet_three_iff.mp hu_nil3 with
            ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · have h3_0 : u.eval 3 = 0 := by rw [hq]; simp
          obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := C 3 * (X - C 3)) (a := 3) (b := 4)
            (by decide) (by rw [h3_0]; simp)
            (by rw [h4_3]; simp only [eval_mul, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inl ⟨p, hp⟩)
        · exfalso; rw [hq] at h4_3
          simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at h4_3; omega
        · exfalso; rw [hq] at h4_3
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at h4_3; omega
        · exfalso
          have h3_4 : u.eval 3 = 4 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 3) (b := 4) (j := 1)
            (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
            (by simpa using h4_3) h3_4 h4_3 (by omega) (by omega) hu
        · have h3_2 : u.eval 3 = 2 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C]; ring
          have h2_1 : u.eval 2 = 1 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C]; ring
          have h1_0 : u.eval 1 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C]; ring
          obtain ⟨p, hp⟩ := poly_eq_add_mul4 (f := X - 1) (a := 1) (b := 2) (c := 3) (d := 4)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [h1_0]; simp) (by rw [h2_1]; simp) (by rw [h3_2]; simp) (by rw [h4_3]; simp)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))))
        · exfalso
          have h3_4 : u.eval 3 = 4 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 3) (b := 4) (j := 1)
            (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
            (by simpa using h4_3) h3_4 h4_3 (by omega) (by omega) hu
        · exfalso
          have h3_4 : u.eval 3 = 4 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 3) (b := 4) (j := 1)
            (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
            (by simpa using h4_3) h3_4 h4_3 (by omega) (by omega) hu
        · exfalso; rw [hq] at h4_3
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at h4_3; omega
      · obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk 2 (by norm_num)
          (by simp [iterDiff_zero, h4_6]) hk_lt
        have hv_nil : v ∈ nilpotentSet 2 := by simpa using hv_mem.1
        have hv2 : v.eval 2 = 3 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, show (2 : ℤ) * 2 = 4 by norm_num,
            h4_6] at h
          linarith
        rcases mem_nilpotentSet_two_iff.mp hv_nil with
            ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · exfalso; rw [hq] at hv2; simp at hv2
        · exfalso; rw [hq] at hv2
          simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C] at hv2; omega
        · exfalso; rw [hq] at hv2
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at hv2; omega
        · have hv3 : v.eval 3 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          have hu6 : u.eval 6 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv3, mul_zero] at h
            simpa [show (2 : ℤ) * 3 = 6 by norm_num] using h.symm
          obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 3 * (X - C 6)) (a := 4) (b := 6)
            (by decide)
            (by rw [h4_6]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
            (by rw [hu6]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inr (Or.inl ⟨p, hp⟩))
        · exfalso; rw [hq] at hv2
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_one] at hv2
          omega
        · exfalso
          have hv3 : v.eval 3 = 4 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
              eval_X]; ring
          have hv4 : v.eval 4 = 5 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
              eval_X]; ring
          have hv5 : v.eval 5 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
              eval_X]; ring
          have hu6 : u.eval 6 = 8 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv3] at h
            simpa [show (2 : ℤ) * 3 = 6 by norm_num] using h.symm
          have hu8 : u.eval 8 = 10 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 4) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv4] at h
            simpa [show (2 : ℤ) * 4 = 8 by norm_num] using h.symm
          have hu10 : u.eval 10 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 5) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv5, mul_zero] at h
            simpa [show (2 : ℤ) * 5 = 10 by norm_num] using h.symm
          exact impossible_lagrange_4_6_8_10_0 h4_6 hu6 hu8 hu10
      · obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk (-2) (by norm_num)
          (by simp [iterDiff_zero, h4_2]) hk_lt
        have hv_nil : v ∈ nilpotentSet (-2) := by
          simpa [show (4 + (0 : ℕ) : ℤ) / (-2) = -2 by decide] using hv_mem.1
        have hv_neg2 : v.eval (-2) = -1 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval (-2)) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X,
            show (-2 : ℤ) * (-2) = 4 by norm_num, h4_2] at h
          linarith
        have hv_neg1 : v.eval (-1) = 0 := by
          rcases mem_nilpotentSet_neg_two_iff.mp hv_nil with
              ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq] at hv_neg2; simp at hv_neg2
          · rw [hq]; simp only [eval_add, eval_mul, eval_X, eval_one, eval_C]; ring
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X] at hv_neg2; omega
        have hu2 : u.eval 2 = 0 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval (-1)) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, hv_neg1, mul_zero] at h
          simpa [show (-2 : ℤ) * (-1) = 2 by norm_num] using h.symm
        obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := X - C 2) (a := 2) (b := 4) (by decide)
          (by rw [hu2]; simp) (by rw [h4_2]; simp)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))
      · obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk 4 (by norm_num)
          (by simp [iterDiff_zero, h4_8]) hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, h4_8] at h
          linarith
        rcases mem_nilpotentSet_one_iff.mp hv_nil with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · exfalso; rw [hq] at hv1; simp at hv1
        · have hv2 : v.eval 2 = 0 := by
            rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
          have hu8 : u.eval 8 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv2, mul_zero] at h
            simpa [show (4 : ℤ) * 2 = 8 by norm_num] using h.symm
          obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 2 * (X - C 8)) (a := 4) (b := 8)
            (by decide)
            (by rw [h4_8]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
            (by rw [hu8]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))
        · exfalso
          have hv2 : v.eval 2 = 3 := by
            rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
            ring
          have hv3 : v.eval 3 = 0 := by
            rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
            ring
          have hu8 : u.eval 8 = 12 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv2] at h
            simpa [show (4 : ℤ) * 2 = 8 by norm_num] using h.symm
          have hu12 : u.eval 12 = 0 := by
            have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv
            simp only [eval_mul, eval_C, eval_comp, eval_X, hv3, mul_zero] at h
            simpa [show (4 : ℤ) * 3 = 12 by norm_num] using h.symm
          exact impossible_lagrange_4_8_12_0 h4_8 hu8 hu12
    · have hu4 : u.eval 4 = 5 := by simpa using hk.1 0 (by omega)
      have hu5_ne6 : u.eval 5 ≠ 6 := by simpa using hk.2
      have hit1 : (fun x ↦ u.eval x)^[1] 4 = 5 := by simpa using hu4
      have hid1 : iterDiff u 4 1 = u.eval 5 - 5 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit1]
      have hdvd : (u.eval 5 - 5) ∣ 5 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit1, hid1] at h
      have hu5_ne4 : u.eval 5 ≠ 4 := by
        intro h5_4
        exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 5) (b := 4) (j := 1)
          (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
          hit1 h5_4 hu4 (by omega) (by omega) hu
      rcases dvd_five_cases hdvd with h1 | hm1 | h5 | hm5
      · omega
      · omega
      · exfalso
        have hid1_val : (5 : ℤ) = iterDiff u 4 1 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk 5 (by norm_num)
          hid1_val hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 5) (by norm_num) hv 4
        rw [hu4] at hfrac
        exact impossible_N1_eval_1_at_4_5 hv_nil hv1 (by norm_num at hfrac; exact hfrac)
      · have hu5_0 : u.eval 5 = 0 := by omega
        obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 5 * (X - C 5)) (a := 4) (b := 5)
          (by decide)
          (by rw [hu4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu5_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))))
    · have hu4 : u.eval 4 = 5 := by simpa using hk.1 0 (by omega)
      have hu5 : u.eval 5 = 6 := by simpa using hk.1 1 (by omega)
      have hu6_ne7 : u.eval 6 ≠ 7 := by simpa using hk.2
      have hit2 : (fun x ↦ u.eval x)^[2] 4 = 6 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
          hu4, hu5]
      have hid2 : iterDiff u 4 2 = u.eval 6 - 6 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit2]
      have hdvd : (u.eval 6 - 6) ∣ 6 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit2, hid2] at h
      have h_odd : (2 : ℤ) ∣ u.eval 6 - 5 := by
        simpa [hu4] using u.sub_dvd_eval_sub 6 4
      have hu6_ne5 : u.eval 6 ≠ 5 := by
        intro h6_5
        exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 5) (b := 6) (j := 1)
          (fun i hi ↦ by have h0 : i = 0 := (by omega); subst h0; norm_num)
          (by simpa using hu4) hu5 h6_5 (by omega) (by omega) hu
      have h_cases : u.eval 6 = 3 ∨ u.eval 6 = 9 := by
        rcases dvd_six_cases hdvd with h1 | hm1 | h2 | hm2 | h3 | hm3 | h6 | hm6 <;> omega
      rcases h_cases with hu6_3 | hu6_9
      · have hid2_val : (-3 : ℤ) = iterDiff u 4 2 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk (-3) (by norm_num)
          hid2_val hk_lt
        have hv_nil : v ∈ nilpotentSet (-2) := by
          simpa [show (4 + (2 : ℕ) : ℤ) / (-3) = -2 by decide] using hv_mem.1
        have hv_neg2 : v.eval (-2) = -1 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval (-2)) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X,
            show (-3 : ℤ) * (-2) = 6 by norm_num, hu6_3] at h
          linarith
        have hv_neg1 : v.eval (-1) = 0 := by
          rcases mem_nilpotentSet_neg_two_iff.mp hv_nil with
              ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq] at hv_neg2; simp at hv_neg2
          · rw [hq]; simp only [eval_add, eval_mul, eval_X, eval_one, eval_C]; ring
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at hv_neg2; omega
          · rw [hq] at hv_neg2
            simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X] at hv_neg2; omega
        have hu3 : u.eval 3 = 0 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval (-1)) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, hv_neg1, mul_zero] at h
          simpa [show (-3 : ℤ) * (-1) = 3 by norm_num] using h.symm
        obtain ⟨p, hp⟩ := poly_eq_add_mul4
          (f := -(C 2 * X - C 13) * (X - C 3)) (a := 3) (b := 4) (c := 5) (d := 6)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [hu3]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu5]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
          (by rw [hu6_3]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp⟩))))))
      · exfalso
        have hid2_val : (3 : ℤ) = iterDiff u 4 2 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk 3 (by norm_num)
          hid2_val hk_lt
        have hv_nil : v ∈ nilpotentSet 2 := by simpa using hv_mem.1
        have hv2 : v.eval 2 = 3 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X,
            show (3 : ℤ) * 2 = 6 by norm_num, hu6_9] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 3) (by norm_num) hv 5
        rw [hu5] at hfrac
        exact impossible_N2_eval_2_at_5_3 hv_nil hv2 (by norm_num at hfrac; exact hfrac)
    · exfalso
      have hu4 : u.eval 4 = 5 := by simpa using hk.1 0 (by omega)
      have hu5 : u.eval 5 = 6 := by simpa using hk.1 1 (by omega)
      have hu6 : u.eval 6 = 7 := by simpa using hk.1 2 (by omega)
      have hu7_ne8 : u.eval 7 ≠ 8 := by simpa using hk.2
      have hit3 : (fun x ↦ u.eval x)^[3] 4 = 7 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
          show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
          hu4, hu5, hu6]
      have hid3 : iterDiff u 4 3 = u.eval 7 - 7 := by
        rw [iterDiff_def, Function.iterate_succ_apply', hit3]
      have hdvd : (u.eval 7 - 7) ∣ 7 := by
        have h := iterDiff_dvd_iterate hk_lt.le hidx_zero
        rwa [hit3, hid3] at h
      have hu7_ne6 : u.eval 7 ≠ 6 := by
        intro h7_6
        exact not_nilpotent_of_cycle2 (u := u) (r := 4) (a := 6) (b := 7) (j := 2)
          (fun i hi ↦ by
            rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
            · norm_num
            · rw [Function.iterate_one, hu4]; decide)
          (by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
              hu4, hu5])
          hu6 h7_6 (by omega) (by omega) hu
      have h_mod3 : (3 : ℤ) ∣ u.eval 7 - 5 := by
        simpa [hu4] using u.sub_dvd_eval_sub 7 4
      have hu7_cases : u.eval 7 = 0 ∨ u.eval 7 = 14 := by
        have hn : (u.eval 7 - 7).natAbs ∣ 7 := Int.natAbs_dvd_natAbs.mpr hdvd
        have hpos : (u.eval 7 - 7).natAbs ≠ 0 := by
          intro hz
          rw [Int.natAbs_eq_zero.mp hz, zero_dvd_iff] at hdvd
          norm_num at hdvd
        have hle : (u.eval 7 - 7).natAbs ≤ 7 := Nat.le_of_dvd (by decide) hn
        rcases show (u.eval 7 - 7).natAbs = 1 ∨ (u.eval 7 - 7).natAbs = 2 ∨
            (u.eval 7 - 7).natAbs = 3 ∨ (u.eval 7 - 7).natAbs = 4 ∨
            (u.eval 7 - 7).natAbs = 5 ∨ (u.eval 7 - 7).natAbs = 6 ∨
            (u.eval 7 - 7).natAbs = 7 by omega with
            h1 | h2 | h3 | h4 | h5 | h6 | h7
        · rcases Int.natAbs_eq (u.eval 7 - 7) with hp | hm <;> omega
        · rw [h2] at hn; norm_num at hn
        · rw [h3] at hn; norm_num at hn
        · rw [h4] at hn; norm_num at hn
        · rw [h5] at hn; norm_num at hn
        · rw [h6] at hn; norm_num at hn
        · rcases Int.natAbs_eq (u.eval 7 - 7) with hp | hm <;> omega
      rcases hu7_cases with hu7_0 | hu7_14
      · omega
      · have hid3_val : (7 : ℤ) = iterDiff u 4 3 := by omega
        obtain ⟨v, hv, hv_mem, _⟩ := nilpotent_four_of_mem_sub hu_idx hk 7 (by norm_num)
          hid3_val hk_lt
        have hv_nil : v ∈ nilpotentSet 1 := by simpa using hv_mem.1
        have hv1 : v.eval 1 = 2 := by
          have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
          simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, hu7_14] at h
          linarith
        have hfrac := scaleDiv_eval_rat (a := 7) (by norm_num) hv 6
        rw [hu6] at hfrac
        exact impossible_N1_eval_1_at_6_7 hv_nil hv1 (by norm_num at hfrac; exact hfrac)
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ |
        ⟨p, rfl⟩)
    · exact ⟨1, Nat.one_pos, (eval_families_four p).1⟩
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.1, (eval_families_four p).2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.1, (eval_families_four p).2.2.2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.2.2.1, (eval_families_four p).2.2.2.2.2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.2.2.2.2.1, (eval_families_four p).2.2.2.2.2.2.2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.1, (eval_families_four p).2.2.2.2.2.2.2.2.2.2.1]
    · refine ⟨4, by decide, ?_⟩
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
        show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · refine ⟨4, by decide, ?_⟩
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
        show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Exact index classification of `nilpotentIndexSet 4 i` into the eight indexed families
classifying `nilpotentSet 4`. -/
lemma mem_nilpotentIndexSet_four_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet 4 i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X - C 4) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = C 3 * (X - C 3) + p * (X - C 3) * (X - C 4)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 3 * (X - C 6) + p * (X - C 4) * (X - C 6)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = X - C 2 + p * (X - C 2) * (X - C 4)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * (X - C 8) + p * (X - C 4) * (X - C 8)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 5 * (X - C 5) + p * (X - C 4) * (X - C 5)) ∨
      (i = 4 ∧ ∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2) * (X - C 3) * (X - C 4)) ∨
      (i = 4 ∧ ∃ p : ℤ[X], u = -(C 2 * X - C 13) * (X - C 3) +
        p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)) := by
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_four_iff.mp hu_nil with
        ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨nilpotencyIndex_eq_one_iff.mpr (eval_families_four p).1, ⟨p, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨index_two_of_eval (eval_families_four p).2.1
        (eval_families_four p).2.2.1 (by norm_num), ⟨p, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨index_two_of_eval (eval_families_four p).2.2.2.1
        (eval_families_four p).2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval
        (eval_families_four p).2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_four_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨index_four_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))))
  · intro h
    have hu : u ∈ nilpotentSet 4 := by
      rw [mem_nilpotentSet_four_iff]
      rcases h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ |
          ⟨_, hp⟩ | ⟨_, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))
    refine ⟨hu, ?_⟩
    rcases h with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ |
        ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩
    · exact nilpotencyIndex_eq_one_iff.mpr (eval_families_four p).1
    · exact index_two_of_eval (eval_families_four p).2.1
        (eval_families_four p).2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_four p).2.2.2.1
        (eval_families_four p).2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_four p).2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_four p).2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_four p).2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.1 (by norm_num)
    · exact index_four_of_eval (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by norm_num) (by norm_num)
    · exact index_four_of_eval (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num)

/-- Every polynomial `u ∈ nilpotentSet 4` has `nilpotencyIndex u 4 ≤ 4`. -/
lemma nilpotencyIndex_le_four_of_mem_four {u : ℤ[X]} (hu : u ∈ nilpotentSet 4) :
    nilpotencyIndex u 4 ≤ 4 := by
  have h : u ∈ nilpotentIndexSet 4 (nilpotencyIndex u 4) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_four_iff] at h
  rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;>
    omega

/-- Associated finite orbit sequences at `4` for all `u ∈ nilpotentSet 4`. -/
lemma finiteOrbitSeq_of_mem_four {u : ℤ[X]} (hu : u ∈ nilpotentSet 4) :
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 3, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 6, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 2, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 8, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 5, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 3, 2, 1, 0] ∨
    finiteOrbitSeq u 4 (nilpotencyIndex u 4) = [4, 5, 6, 3, 0] := by
  have h : u ∈ nilpotentIndexSet 4 (nilpotencyIndex u 4) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_four_iff] at h
  rcases h with ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ |
      ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩
  · rw [hi]; exact Or.inl (finiteOrbitSeq_one_of_eval (eval_families_four p).1)
  · rw [hi]; exact Or.inr (Or.inl (finiteOrbitSeq_two_of_eval (eval_families_four p).2.1
      (eval_families_four p).2.2.1))
  · rw [hi]; exact Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_four p).2.2.2.1 (eval_families_four p).2.2.2.2.1)))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_four p).2.2.2.2.2.1 (eval_families_four p).2.2.2.2.2.2.1))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_four p).2.2.2.2.2.2.2.1 (eval_families_four p).2.2.2.2.2.2.2.2.1)))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_four p).2.2.2.2.2.2.2.2.2.1 (eval_families_four p).2.2.2.2.2.2.2.2.2.2.1))))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (finiteOrbitSeq_four_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (finiteOrbitSeq_four_of_eval
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_four p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))

end Theorem35

end Papers.arxiv_2401_01435
