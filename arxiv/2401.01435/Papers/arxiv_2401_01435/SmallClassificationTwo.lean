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

public import Papers.arxiv_2401_01435.BaseClassification

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Classification for $|r| = 2$

Formalization of Section 3 (`Theorem 3.2` and `Corollary 3.3`) of Sayak Sengupta's *Nilpotent
polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`), classifying all integer polynomials nilpotent
at `2` and `-2` together with their exact nilpotency indices and associated finite orbit sequences.

## Main declarations

* `impossible_N1_eval_rat`: reusable rational-evaluation impossibility helper for `N₁` using prime
  divisibility of reduced denominators.
* `mem_nilpotentSet_two_iff`, `mem_nilpotentIndexSet_two_iff`,
  `nilpotencyIndex_le_four_of_mem_two`, `finiteOrbitSeq_of_mem_two` (**Theorem 3.2**): complete
  6-family classification of $N_2$.
* `mem_nilpotentSet_neg_two_iff`, `mem_nilpotentIndexSet_neg_two_iff`,
  `nilpotencyIndex_le_four_of_mem_neg_two`, `finiteOrbitSeq_of_mem_neg_two` (**Corollary 3.3**):
  complete 6-family classification of $N_{-2}$ via `negConj`.

## Source correspondence

* Section 3, `Theorem 3.2`: `mem_nilpotentSet_two_iff`, `mem_nilpotentIndexSet_two_iff`,
  `nilpotencyIndex_le_four_of_mem_two`, `finiteOrbitSeq_of_mem_two`.
* Section 3, `Corollary 3.3`: `mem_nilpotentSet_neg_two_iff`,
  `mem_nilpotentIndexSet_neg_two_iff`, `nilpotencyIndex_le_four_of_mem_neg_two`,
  `finiteOrbitSeq_of_mem_neg_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section Helpers

/-- An integer polynomial `v ∈ nilpotentSet 1` with `v.eval 1 ≠ 0` cannot evaluate to `c` at
`(a : ℚ) / b` (`b ≠ 0`) when both the quadratic and cubic `N₁` cofactor branches yield rational
values `c₂ / d₂` and `c₃ / d₃` whose reduced denominators admit prime divisors not dividing `b`.
-/
lemma impossible_N1_eval_rat {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1) (hv1_ne : v.eval 1 ≠ 0)
    {a b : ℤ} (hb : b ≠ 0) {c : ℚ}
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) = c)
    {c₂ d₂ : ℤ} (hd₂ : d₂ ≠ 0) (hcop₂ : IsCoprime c₂ d₂) {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hpd₂ : (p₂ : ℤ) ∣ d₂) (hpb₂ : ¬ (p₂ : ℤ) ∣ b)
    (heq₂ : (c - (-2 * ((a : ℚ) / b) + 4)) /
      (((a : ℚ) / b - 1) * ((a : ℚ) / b - 2)) = (c₂ : ℚ) / d₂)
    {c₃ d₃ : ℤ} (hd₃ : d₃ ≠ 0) (hcop₃ : IsCoprime c₃ d₃) {p₃ : ℕ} (hp₃ : p₃.Prime)
    (hpd₃ : (p₃ : ℤ) ∣ d₃) (hpb₃ : ¬ (p₃ : ℤ) ∣ b)
    (heq₃ : (c - (-2 * ((a : ℚ) / b) ^ 2 + 7 * ((a : ℚ) / b) - 3)) /
      (((a : ℚ) / b - 1) * ((a : ℚ) / b - 2) * ((a : ℚ) / b - 3)) = (c₃ : ℚ) / d₃) :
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
  rcases mem_nilpotentSet_one_iff.mp hv1 with ⟨p, rfl⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · simp at hv1_ne
  · refine hbranch (f₀ := -C 2 * X + C 4) (g₀ := (X - C 1) * (X - C 2))
      ⟨p, by rw [hp]; ring⟩ hd₂ hcop₂ hp₂ hpd₂ hpb₂ ?_
    simpa [eq_intCast] using heq₂
  · refine hbranch (f₀ := -C 2 * X ^ 2 + C 7 * X - C 3)
        (g₀ := (X - C 1) * (X - C 2) * (X - C 3))
      ⟨p, by rw [hp]; ring⟩ hd₃ hcop₃ hp₃ hpd₃ hpb₃ ?_
    simpa [eq_intCast] using heq₃

private lemma impossible_N1_eval_1_at_2_3 {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1)
    (hv1_val : v.eval 1 = 2)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((2 : ℚ) / 3) = 1) : False :=
  impossible_N1_eval_rat hv1 (by omega) (a := 2) (b := 3) (by norm_num) hfrac
    (c₂ := -15) (d₂ := 4) (by norm_num) (by decide) Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (c₃ := -3) (d₃ := 14) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)

private lemma impossible_N1_eval_3_5_at_2_5 {v : ℤ[X]} (hv1 : v ∈ nilpotentSet 1)
    (hv1_val : v.eval 1 = 2)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval ((2 : ℚ) / 5) = (3 : ℚ) / 5) : False :=
  impossible_N1_eval_rat hv1 (by omega) (a := 2) (b := 5) (by norm_num) hfrac
    (c₂ := -65) (d₂ := 24) (by norm_num) (by decide) Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (c₃ := -35) (d₃ := 78) (by norm_num) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)

end Helpers

section Theorem32

private lemma eval_families_two (p : ℤ[X]) :
    ((X - C 2) * p).eval 2 = 0 ∧
    (X - 1 + p * (X - 1) * (X - C 2)).eval 2 = 1 ∧
      (X - 1 + p * (X - 1) * (X - C 2)).eval 1 = 0 ∧
    (-C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)).eval 2 = 4 ∧
      (-C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)).eval 4 = 0 ∧
    (-C 3 * (X - C 3) + p * (X - C 2) * (X - C 3)).eval 2 = 3 ∧
      (-C 3 * (X - C 3) + p * (X - C 2) * (X - C 3)).eval 3 = 0 ∧
    (-(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)).eval 2 = 4 ∧
      (-(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)).eval 4 = 6 ∧
      (-(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)).eval 6 = 0 ∧
    (-(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)).eval 2 = 3 ∧
      (-(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)).eval 3 = 4 ∧
      (-(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)).eval 4 = 5 ∧
      (-(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)).eval 5 = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X, eval_one]
    ring

private lemma mem_nilpotentSet_two_of_step0 {u : ℤ[X]} (hu : u ∈ nilpotentSet 2)
    (hk : ConsecutiveStepAt u 2 0) :
    (∃ p : ℤ[X], u = (X - C 2) * p) ∨
    (∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2)) ∨
    (∃ p : ℤ[X], u = -C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)) ∨
    (∃ p : ℤ[X], u = -(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)) := by
  have hu_idx : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  have hk_lt : 0 < nilpotencyIndex u 2 := nilpotencyIndex_pos hu
  have hu2_ne3 : u.eval 2 ≠ 3 := by simpa using hk.2
  have hdvd : (u.eval 2 - 2) ∣ 2 := by
    simpa [iterDiff_zero] using (abs_iterDiff_dvd_eval_zero (by norm_num) hu_idx hk).2.1
  have h_cases : u.eval 2 = 0 ∨ u.eval 2 = 1 ∨ u.eval 2 = 4 := by
    rcases dvd_two_cases hdvd with h1 | hm1 | h2 | hm2 <;> omega
  rcases h_cases with h2_0 | h2_1 | h2_4
  · exact Or.inl (dvd_iff_isRoot.mpr h2_0)
  · have hm1 : 1 < nilpotencyIndex u 2 := by
      have hne : nilpotencyIndex u 2 ≠ 1 := mt nilpotencyIndex_eq_one_iff.mp (by omega)
      omega
    have hu_nil1 : u ∈ nilpotentSet 1 := by
      simpa [h2_1] using (isNilpotentAt_eval_of_one_lt hu hm1).1
    have h1_0 : u.eval 1 = 0 := by
      rcases mem_nilpotentSet_one_iff.mp hu_nil1 with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq]; simp
      · exfalso
        have he := congrArg (fun f : ℤ[X] ↦ f.eval 2) hq
        rw [h2_1] at he
        simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at he
        omega
      · exfalso
        have he := congrArg (fun f : ℤ[X] ↦ f.eval 2) hq
        rw [h2_1] at he
        simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X, eval_pow] at he
        omega
    obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := X - 1) (a := 1) (b := 2) (by decide)
      (by rw [h1_0]; simp) (by rw [h2_1]; simp)
    exact Or.inr (Or.inl ⟨p, hp⟩)
  · obtain ⟨v, hv, hv_mem, _⟩ := scaleDiv_of_consecutiveStepAt (by norm_num) hu_idx hk 2
      (by norm_num) (by simp [iterDiff_zero, h2_4]) hk_lt
    have hv_nil : v ∈ nilpotentSet 1 := by
      simpa using nilpotentIndexSet_subset_nilpotentSet hv_mem
    have hv1 : v.eval 1 = 2 := by
      have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
      simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, h2_4] at h
      linarith
    rcases mem_nilpotentSet_one_iff.mp hv_nil with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · exfalso
      have he := congrArg (fun f : ℤ[X] ↦ f.eval 1) hq
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at he
      omega
    · have hv2 : v.eval 2 = 0 := by
        rw [hq]; simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
      have hu4 : u.eval 4 = 0 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
        simp only [eval_mul, eval_C, eval_comp, eval_X, hv2, mul_zero] at h
        simpa [show (2 : ℤ) * 2 = 4 by norm_num] using h.symm
      obtain ⟨p, hp⟩ := poly_eq_add_mul2 (f := -C 2 * (X - C 4)) (a := 2) (b := 4)
        (by decide)
        (by rw [h2_4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
        (by rw [hu4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
      exact Or.inr (Or.inr (Or.inl ⟨p, hp⟩))
    · have hv2 : v.eval 2 = 3 := by
        rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring
      have hv3 : v.eval 3 = 0 := by
        rw [hq]; simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring
      have hu4 : u.eval 4 = 6 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv
        simp only [eval_mul, eval_C, eval_comp, eval_X, hv2] at h
        simpa [show (2 : ℤ) * 2 = 4 by norm_num] using h.symm
      have hu6 : u.eval 6 = 0 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv
        simp only [eval_mul, eval_C, eval_comp, eval_X, hv3, mul_zero] at h
        simpa [show (2 : ℤ) * 3 = 6 by norm_num] using h.symm
      obtain ⟨p, hp⟩ := poly_eq_add_mul3 (f := -(X - 1) * (X - C 6))
        (a := 2) (b := 4) (c := 6) (by decide) (by decide) (by decide)
        (by rw [h2_4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X, eval_one]; ring)
        (by rw [hu4]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X, eval_one]; ring)
        (by rw [hu6]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X, eval_one]; ring)
      exact Or.inr (Or.inr (Or.inr ⟨p, hp⟩))

private lemma mem_nilpotentSet_two_of_step1 {u : ℤ[X]} (hu : u ∈ nilpotentSet 2)
    (hk : ConsecutiveStepAt u 2 1) :
    ∃ p : ℤ[X], u = -C 3 * (X - C 3) + p * (X - C 2) * (X - C 3) := by
  have hu_idx : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  have hk_lt : 1 < nilpotencyIndex u 2 :=
    lt_nilpotencyIndex_of_consecutiveStepAt (by norm_num) hk hu
  have hu2 : u.eval 2 = 3 := by simpa using hk.1 0 (by omega)
  have hu3_ne4 : u.eval 3 ≠ 4 := by simpa using hk.2
  have hit1 : (fun x ↦ u.eval x)^[1] 2 = 3 := by simpa using hu2
  have hid1 : iterDiff u 2 1 = u.eval 3 - 3 := by
    rw [iterDiff_def, Function.iterate_succ_apply', hit1]
  have hdvd : (u.eval 3 - 3) ∣ 3 := by
    have h := (abs_iterDiff_dvd_eval_zero (by norm_num) hu_idx hk).2.1
    rwa [hid1] at h
  have hu3_ne2 : u.eval 3 ≠ 2 := by
    intro h3_2
    exact not_nilpotent_of_cycle2 (u := u) (r := 2) (a := 3) (b := 2) (j := 1)
      (fun i hi ↦ by rw [show i = 0 by omega]; norm_num)
      hit1 h3_2 hu2 (by omega) (by omega) hu
  have h_cases : u.eval 3 = 0 ∨ u.eval 3 = 6 := by
    rcases dvd_three_cases hdvd with h1 | hm1 | h3 | hm3 <;> omega
  rcases h_cases with hu3_0 | hu3_6
  · exact poly_eq_add_mul2 (f := -C 3 * (X - C 3)) (a := 2) (b := 3) (by decide)
      (by rw [hu2]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
      (by rw [hu3_0]; simp only [eval_mul, eval_neg, eval_sub, eval_C, eval_X]; ring)
  · exfalso
    have hid1_val : (3 : ℤ) = iterDiff u 2 1 := by omega
    obtain ⟨v, hv, hv_mem, _⟩ := scaleDiv_of_consecutiveStepAt (by norm_num) hu_idx hk 3
      (by norm_num) hid1_val hk_lt
    have hv_nil : v ∈ nilpotentSet 1 := by
      simpa using nilpotentIndexSet_subset_nilpotentSet hv_mem
    have hv1 : v.eval 1 = 2 := by
      have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
      simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, hu3_6] at h
      linarith
    have hfrac := scaleDiv_eval_rat (a := 3) (by norm_num) hv 2
    rw [hu2] at hfrac
    norm_num at hfrac
    exact impossible_N1_eval_1_at_2_3 hv_nil hv1 hfrac

private lemma not_consecutiveStepAt_two_two {u : ℤ[X]} (hu : u ∈ nilpotentSet 2)
    (hk : ConsecutiveStepAt u 2 2) : False := by
  have hu_idx : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  have hu2 : u.eval 2 = 3 := by simpa using hk.1 0 (by omega)
  have hu3 : u.eval 3 = 4 := by simpa using hk.1 1 (by omega)
  have hu4_ne5 : u.eval 4 ≠ 5 := by simpa using hk.2
  have hit2 : (fun x ↦ u.eval x)^[2] 2 = 4 := by
    simpa using iterate_eval_eq_add_of_le hk le_rfl
  have hid2 : iterDiff u 2 2 = u.eval 4 - 4 := by
    rw [iterDiff_def, Function.iterate_succ_apply', hit2]
  have hdvd : (u.eval 4 - 4) ∣ 4 := by
    have h := (abs_iterDiff_dvd_eval_zero (by norm_num) hu_idx hk).2.1
    rwa [hid2] at h
  have hu4_ne3 : u.eval 4 ≠ 3 := by
    intro h4_3
    exact not_nilpotent_of_cycle2 (u := u) (r := 2) (a := 3) (b := 4) (j := 1)
      (fun i hi ↦ by rw [show i = 0 by omega]; norm_num)
      (by simpa using hu2) hu3 h4_3 (by omega) (by omega) hu
  have heven : (2 : ℤ) ∣ u.eval 4 := by
    rcases dvd_four_cases hdvd with h1 | hm1 | h2 | hm2 | h4' | hm4
    · omega
    · omega
    · exact ⟨3, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨4, by omega⟩
    · exact ⟨0, by omega⟩
  have hu0_even : (2 : ℤ) ∣ u.eval 0 := dvd_eval_zero_of_dvd_eval heven (by norm_num)
  have hu2_odd : (2 : ℤ) ∣ u.eval 2 - u.eval 0 := by
    simpa only [sub_zero] using u.sub_dvd_eval_sub 2 0
  omega

private lemma mem_nilpotentSet_two_of_step3 {u : ℤ[X]} (hu : u ∈ nilpotentSet 2)
    (hk : ConsecutiveStepAt u 2 3) :
    ∃ p : ℤ[X], u = -(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
      p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5) := by
  have hu_idx : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  have hk_lt : 3 < nilpotencyIndex u 2 :=
    lt_nilpotencyIndex_of_consecutiveStepAt (by norm_num) hk hu
  have hu2 : u.eval 2 = 3 := by simpa using hk.1 0 (by omega)
  have hu3 : u.eval 3 = 4 := by simpa using hk.1 1 (by omega)
  have hu4 : u.eval 4 = 5 := by simpa using hk.1 2 (by omega)
  have hu5_ne6 : u.eval 5 ≠ 6 := by simpa using hk.2
  have hit3 : (fun x ↦ u.eval x)^[3] 2 = 5 := by
    simpa using iterate_eval_eq_add_of_le hk le_rfl
  have hid3 : iterDiff u 2 3 = u.eval 5 - 5 := by
    rw [iterDiff_def, Function.iterate_succ_apply', hit3]
  have hdvd : (u.eval 5 - 5) ∣ 5 := by
    have h := (abs_iterDiff_dvd_eval_zero (by norm_num) hu_idx hk).2.1
    rwa [hid3] at h
  have hu5_ne4 : u.eval 5 ≠ 4 := by
    intro h5_4
    exact not_nilpotent_of_cycle2 (u := u) (r := 2) (a := 4) (b := 5) (j := 2)
      (fun i hi ↦ by
        rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · simp
        · rw [Function.iterate_one, hu2]; decide)
      (by simpa using iterate_eval_eq_add_of_le hk (by omega : 2 ≤ 3))
      hu4 h5_4 (by omega) (by omega) hu
  rcases dvd_five_cases hdvd with h1 | hm1 | h5 | hm5
  · omega
  · omega
  · exfalso
    have hid3_val : (5 : ℤ) = iterDiff u 2 3 := by omega
    obtain ⟨v, hv, hv_mem, _⟩ := scaleDiv_of_consecutiveStepAt (by norm_num) hu_idx hk 5
      (by norm_num) hid3_val hk_lt
    have hv_nil : v ∈ nilpotentSet 1 := by
      simpa using nilpotentIndexSet_subset_nilpotentSet hv_mem
    have hv1 : v.eval 1 = 2 := by
      have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
      simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one] at h
      linarith
    have hfrac := scaleDiv_eval_rat (a := 5) (by norm_num) hv 2
    rw [hu2] at hfrac
    exact impossible_N1_eval_3_5_at_2_5 hv_nil hv1 hfrac
  · have hu5_0 : u.eval 5 = 0 := by omega
    exact poly_eq_add_mul4
      (f := -(X - C 5) * (X ^ 2 - C 4 * X + C 5)) (a := 2) (b := 3) (c := 4) (d := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hu2]; simp only [eval_mul, eval_neg, eval_add, eval_sub, eval_pow, eval_C,
        eval_X]; ring)
      (by rw [hu3]; simp only [eval_mul, eval_neg, eval_add, eval_sub, eval_pow, eval_C,
        eval_X]; ring)
      (by rw [hu4]; simp only [eval_mul, eval_neg, eval_add, eval_sub, eval_pow, eval_C,
        eval_X]; ring)
      (by rw [hu5_0]; simp only [eval_mul, eval_neg, eval_add, eval_sub, eval_pow, eval_C,
        eval_X]; ring)

/-- Complete classification of `nilpotentSet 2`: `u : ℤ[X]` is nilpotent at `2` if and only if
it belongs to one of the six families:
1. `(X - C 2) * p` (index `1`, orbit `[2, 0]`),
2. `X - 1 + p * (X - 1) * (X - C 2)` (index `2`, orbit `[2, 1, 0]`),
3. `-C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)` (index `2`, orbit `[2, 4, 0]`),
4. `-C 3 * (X - C 3) + p * (X - C 2) * (X - C 3)` (index `2`, orbit `[2, 3, 0]`),
5. `-(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)` (index `3`,
   orbit `[2, 4, 6, 0]`),
6. `-(X - C 5) * (X ^ 2 - C 4 * X + C 5) + p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)`
   (index `4`, orbit `[2, 3, 4, 5, 0]`). -/
theorem mem_nilpotentSet_two_iff {u : ℤ[X]} :
    u ∈ nilpotentSet 2 ↔
      (∃ p : ℤ[X], u = (X - C 2) * p) ∨
      (∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2)) ∨
      (∃ p : ℤ[X], u = -C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)) ∨
      (∃ p : ℤ[X], u = -C 3 * (X - C 3) + p * (X - C 2) * (X - C 3)) ∨
      (∃ p : ℤ[X], u = -(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)) ∨
      (∃ p : ℤ[X], u = -(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)) := by
  constructor
  · intro hu
    have hu_idx : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
    obtain ⟨k, hk⟩ := exists_consecutiveStepAt_of_nilpotent (by norm_num) hu
    have hk_le : k ≤ 3 := by
      have hle := consecutiveStepCount_le_stepBound (by norm_num) (by norm_num) hu_idx hk
      rwa [nilpotentStepBound_eq_three (by norm_num) (by norm_num)] at hle
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · rcases mem_nilpotentSet_two_of_step0 hu hk with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_nilpotentSet_two_of_step1 hu hk))))
    · exact False.elim (not_consecutiveStepAt_two_two hu hk)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_nilpotentSet_two_of_step3 hu hk)))))
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨1, Nat.one_pos, (eval_families_two p).1⟩
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_two p).2.1, (eval_families_two p).2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_two p).2.2.2.1, (eval_families_two p).2.2.2.2.1]
    · refine ⟨2, by decide, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_two p).2.2.2.2.2.1, (eval_families_two p).2.2.2.2.2.2.1]
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_two p).2.2.2.2.2.2.2.1, (eval_families_two p).2.2.2.2.2.2.2.2.1,
        (eval_families_two p).2.2.2.2.2.2.2.2.2.1]
    · refine ⟨4, by decide, ?_⟩
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
        show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.1,
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Exact index classification of `nilpotentIndexSet 2 i`: `u : ℤ[X]` lies in
`nilpotentIndexSet 2 i` if and only if `(i, u)` belongs to one of the six indexed families
classifying `nilpotentSet 2`. -/
lemma mem_nilpotentIndexSet_two_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet 2 i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X - C 2) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = X - 1 + p * (X - 1) * (X - C 2)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * (X - C 4) + p * (X - C 2) * (X - C 4)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 3 * (X - C 3) + p * (X - C 2) * (X - C 3)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = -(X - 1) * (X - C 6) + p * (X - C 2) * (X - C 4) * (X - C 6)) ∨
      (i = 4 ∧ ∃ p : ℤ[X], u = -(X - C 5) * (X ^ 2 - C 4 * X + C 5) +
        p * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)) := by
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_two_iff.mp hu_nil with
        ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨nilpotencyIndex_eq_one_iff.mpr (eval_families_two p).1, ⟨p, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨index_two_of_eval (eval_families_two p).2.1
        (eval_families_two p).2.2.1 (by norm_num), ⟨p, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨index_two_of_eval (eval_families_two p).2.2.2.1
        (eval_families_two p).2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval (eval_families_two p).2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_three_of_eval
        (eval_families_two p).2.2.2.2.2.2.2.1 (eval_families_two p).2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨index_four_of_eval
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))
  · intro h
    have hu : u ∈ nilpotentSet 2 := by
      rw [mem_nilpotentSet_two_iff]
      rcases h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))
    refine ⟨hu, ?_⟩
    rcases h with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ |
        ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩
    · exact nilpotencyIndex_eq_one_iff.mpr (eval_families_two p).1
    · exact index_two_of_eval (eval_families_two p).2.1 (eval_families_two p).2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_two p).2.2.2.1
        (eval_families_two p).2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_two p).2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.1 (by norm_num)
    · exact index_three_of_eval (eval_families_two p).2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.1 (eval_families_two p).2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by norm_num)
    · exact index_four_of_eval (eval_families_two p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num)

/-- Every polynomial `u ∈ nilpotentSet 2` has `nilpotencyIndex u 2 ≤ 4`. -/
lemma nilpotencyIndex_le_four_of_mem_two {u : ℤ[X]} (hu : u ∈ nilpotentSet 2) :
    nilpotencyIndex u 2 ≤ 4 := by
  have h : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_two_iff] at h
  rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- Every polynomial `u ∈ nilpotentSet 2` has associated finite orbit sequence at `2` equal to
one of `[2, 0]`, `[2, 1, 0]`, `[2, 4, 0]`, `[2, 3, 0]`, `[2, 4, 6, 0]`, or
`[2, 3, 4, 5, 0]`. -/
lemma finiteOrbitSeq_of_mem_two {u : ℤ[X]} (hu : u ∈ nilpotentSet 2) :
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 0] ∨
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 1, 0] ∨
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 4, 0] ∨
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 3, 0] ∨
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 4, 6, 0] ∨
    finiteOrbitSeq u 2 (nilpotencyIndex u 2) = [2, 3, 4, 5, 0] := by
  have h : u ∈ nilpotentIndexSet 2 (nilpotencyIndex u 2) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_two_iff] at h
  rcases h with ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ |
      ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩
  · rw [hi]; exact Or.inl (finiteOrbitSeq_one_of_eval (eval_families_two p).1)
  · rw [hi]; exact Or.inr (Or.inl (finiteOrbitSeq_two_of_eval (eval_families_two p).2.1
      (eval_families_two p).2.2.1))
  · rw [hi]; exact Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval (eval_families_two p).2.2.2.1
      (eval_families_two p).2.2.2.2.1)))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_two p).2.2.2.2.2.1 (eval_families_two p).2.2.2.2.2.2.1))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_three_of_eval
      (eval_families_two p).2.2.2.2.2.2.2.1 (eval_families_two p).2.2.2.2.2.2.2.2.1
      (eval_families_two p).2.2.2.2.2.2.2.2.2.1)))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finiteOrbitSeq_four_of_eval
      (eval_families_two p).2.2.2.2.2.2.2.2.2.2.1
      (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.1
      (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
      (eval_families_two p).2.2.2.2.2.2.2.2.2.2.2.2.2)))))

end Theorem32

section Corollary33

private lemma eval_families_neg_two (p : ℤ[X]) :
    ((X + C 2) * p).eval (-2) = 0 ∧
    (X + 1 + p * (X + 1) * (X + C 2)).eval (-2) = -1 ∧
      (X + 1 + p * (X + 1) * (X + C 2)).eval (-1) = 0 ∧
    (-C 2 * (X + C 4) + p * (X + C 2) * (X + C 4)).eval (-2) = -4 ∧
      (-C 2 * (X + C 4) + p * (X + C 2) * (X + C 4)).eval (-4) = 0 ∧
    (-C 3 * (X + C 3) + p * (X + C 2) * (X + C 3)).eval (-2) = -3 ∧
      (-C 3 * (X + C 3) + p * (X + C 2) * (X + C 3)).eval (-3) = 0 ∧
    ((X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)).eval (-2) = -4 ∧
      ((X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)).eval (-4) = -6 ∧
      ((X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)).eval (-6) = 0 ∧
    (-(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)).eval (-2) = -3 ∧
      (-(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)).eval (-3) = -4 ∧
      (-(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)).eval (-4) = -5 ∧
      (-(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)).eval (-5) = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X, eval_one]
    ring

/-- Complete classification of `nilpotentSet (-2)` via `negConj`: `u : ℤ[X]` is nilpotent at
`-2` if and only if it belongs to one of the six families:
1. `(X + C 2) * p` (index `1`, orbit `[-2, 0]`),
2. `X + 1 + p * (X + 1) * (X + C 2)` (index `2`, orbit `[-2, -1, 0]`),
3. `-C 2 * (X + C 4) + p * (X + C 2) * (X + C 4)` (index `2`, orbit `[-2, -4, 0]`),
4. `-C 3 * (X + C 3) + p * (X + C 2) * (X + C 3)` (index `2`, orbit `[-2, -3, 0]`),
5. `(X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)` (index `3`,
   orbit `[-2, -4, -6, 0]`),
6. `-(X + C 5) * (X ^ 2 + C 4 * X + C 5) + p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)`
   (index `4`, orbit `[-2, -3, -4, -5, 0]`). -/
theorem mem_nilpotentSet_neg_two_iff {u : ℤ[X]} :
    u ∈ nilpotentSet (-2) ↔
      (∃ p : ℤ[X], u = (X + C 2) * p) ∨
      (∃ p : ℤ[X], u = X + 1 + p * (X + 1) * (X + C 2)) ∨
      (∃ p : ℤ[X], u = -C 2 * (X + C 4) + p * (X + C 2) * (X + C 4)) ∨
      (∃ p : ℤ[X], u = -C 3 * (X + C 3) + p * (X + C 2) * (X + C 3)) ∨
      (∃ p : ℤ[X], u = (X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)) ∨
      (∃ p : ℤ[X], u = -(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)) := by
  have hconj : u ∈ nilpotentSet (-2) ↔ negConj u ∈ nilpotentSet 2 := by
    simpa only [neg_neg] using negConj_mem_nilpotentSet_iff u (-2)
  rw [hconj, mem_nilpotentSet_two_iff]
  constructor
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩)
    · left; refine ⟨q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu, mul_comp, sub_comp, X_comp, C_comp]; ring
    · right; left; refine ⟨-(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]; simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp]; ring
    · right; right; left; refine ⟨-(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]; simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp]; ring
    · right; right; right; left; refine ⟨-(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]; simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp]; ring
    · right; right; right; right; left; refine ⟨q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]; simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp, one_comp]; ring
    · right; right; right; right; right; refine ⟨-(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp, pow_comp]; ring
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · left; refine ⟨p.comp (-X), ?_⟩
      rw [negConj_def]; simp only [mul_comp, add_comp, X_comp, C_comp]; ring
    · right; left; refine ⟨-(p.comp (-X)), ?_⟩
      rw [negConj_def]; simp only [add_comp, mul_comp, X_comp, C_comp, one_comp]; ring
    · right; right; left; refine ⟨-(p.comp (-X)), ?_⟩
      rw [negConj_def]; simp only [add_comp, mul_comp, neg_comp, C_comp, X_comp]; ring
    · right; right; right; left; refine ⟨-(p.comp (-X)), ?_⟩
      rw [negConj_def]; simp only [add_comp, mul_comp, neg_comp, C_comp, X_comp]; ring
    · right; right; right; right; left; refine ⟨p.comp (-X), ?_⟩
      rw [negConj_def]; simp only [add_comp, mul_comp, X_comp, C_comp, one_comp]; ring
    · right; right; right; right; right; refine ⟨-(p.comp (-X)), ?_⟩
      rw [negConj_def]
      simp only [add_comp, mul_comp, neg_comp, C_comp, X_comp, pow_comp]; ring

/-- Exact index classification of `nilpotentIndexSet (-2) i`: `u : ℤ[X]` lies in
`nilpotentIndexSet (-2) i` if and only if `(i, u)` belongs to one of the six indexed families
classifying `nilpotentSet (-2)`. -/
lemma mem_nilpotentIndexSet_neg_two_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet (-2) i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X + C 2) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = X + 1 + p * (X + 1) * (X + C 2)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * (X + C 4) + p * (X + C 2) * (X + C 4)) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 3 * (X + C 3) + p * (X + C 2) * (X + C 3)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = (X + 1) * (X + C 6) + p * (X + C 2) * (X + C 4) * (X + C 6)) ∨
      (i = 4 ∧ ∃ p : ℤ[X], u = -(X + C 5) * (X ^ 2 + C 4 * X + C 5) +
        p * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)) := by
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_neg_two_iff.mp hu_nil with
        ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨nilpotencyIndex_eq_one_iff.mpr (eval_families_neg_two p).1, ⟨p, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨index_two_of_eval (eval_families_neg_two p).2.1
        (eval_families_neg_two p).2.2.1 (by norm_num), ⟨p, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨index_two_of_eval (eval_families_neg_two p).2.2.2.1
        (eval_families_neg_two p).2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index_two_of_eval
        (eval_families_neg_two p).2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.1 (by norm_num), ⟨p, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨index_three_of_eval
        (eval_families_neg_two p).2.2.2.2.2.2.2.1 (eval_families_neg_two p).2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨index_four_of_eval
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num), ⟨p, rfl⟩⟩))))
  · intro h
    have hu : u ∈ nilpotentSet (-2) := by
      rw [mem_nilpotentSet_neg_two_iff]
      rcases h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))
    refine ⟨hu, ?_⟩
    rcases h with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ |
        ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩
    · exact nilpotencyIndex_eq_one_iff.mpr (eval_families_neg_two p).1
    · exact index_two_of_eval (eval_families_neg_two p).2.1
        (eval_families_neg_two p).2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_neg_two p).2.2.2.1
        (eval_families_neg_two p).2.2.2.2.1 (by norm_num)
    · exact index_two_of_eval (eval_families_neg_two p).2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.1 (by norm_num)
    · exact index_three_of_eval (eval_families_neg_two p).2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
    · exact index_four_of_eval (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
        (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.2
        (by norm_num) (by norm_num) (by norm_num)

/-- Every polynomial `u ∈ nilpotentSet (-2)` has `nilpotencyIndex u (-2) ≤ 4`. -/
lemma nilpotencyIndex_le_four_of_mem_neg_two {u : ℤ[X]} (hu : u ∈ nilpotentSet (-2)) :
    nilpotencyIndex u (-2) ≤ 4 := by
  have h : u ∈ nilpotentIndexSet (-2) (nilpotencyIndex u (-2)) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_neg_two_iff] at h
  rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- Every polynomial `u ∈ nilpotentSet (-2)` has associated finite orbit sequence at `-2` equal
to one of `[-2, 0]`, `[-2, -1, 0]`, `[-2, -4, 0]`, `[-2, -3, 0]`, `[-2, -4, -6, 0]`, or
`[-2, -3, -4, -5, 0]`. -/
lemma finiteOrbitSeq_of_mem_neg_two {u : ℤ[X]} (hu : u ∈ nilpotentSet (-2)) :
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, 0] ∨
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, -1, 0] ∨
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, -4, 0] ∨
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, -3, 0] ∨
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, -4, -6, 0] ∨
    finiteOrbitSeq u (-2) (nilpotencyIndex u (-2)) = [-2, -3, -4, -5, 0] := by
  have h : u ∈ nilpotentIndexSet (-2) (nilpotencyIndex u (-2)) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_neg_two_iff] at h
  rcases h with ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩ |
      ⟨hi, p, rfl⟩ | ⟨hi, p, rfl⟩
  · rw [hi]; exact Or.inl (finiteOrbitSeq_one_of_eval (eval_families_neg_two p).1)
  · rw [hi]; exact Or.inr (Or.inl (finiteOrbitSeq_two_of_eval (eval_families_neg_two p).2.1
      (eval_families_neg_two p).2.2.1))
  · rw [hi]; exact Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_neg_two p).2.2.2.1 (eval_families_neg_two p).2.2.2.2.1)))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_two_of_eval
      (eval_families_neg_two p).2.2.2.2.2.1 (eval_families_neg_two p).2.2.2.2.2.2.1))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finiteOrbitSeq_three_of_eval
      (eval_families_neg_two p).2.2.2.2.2.2.2.1 (eval_families_neg_two p).2.2.2.2.2.2.2.2.1
      (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.1)))))
  · rw [hi]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finiteOrbitSeq_four_of_eval
      (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.1
      (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.1
      (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.1
      (eval_families_neg_two p).2.2.2.2.2.2.2.2.2.2.2.2.2)))))

end Corollary33

end Papers.arxiv_2401_01435
