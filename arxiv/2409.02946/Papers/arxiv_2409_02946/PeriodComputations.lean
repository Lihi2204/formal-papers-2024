module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Crista Arangala, Stephen Bailey, Kristen
   Mazur, "Winning Lights Out with Fibonacci", arXiv:2409.02946 (v1),
   https://arxiv.org/abs/2409.02946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PisanoPeriod.PrimePower
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2409_02946.FibonacciChasing

/-!
# Computing Restricted Periods and Solvable Cylindrical Board Sizes

This module formalizes the second half of Section 4 (lines 245–282) of Arangala, Bailey, and Mazur
(`arXiv:2409.02946v1`), proving the LCM and prime-power formulas for the Fibonacci restricted
period `\alpha(k)` (`fibRestrictedPeriod k`) and applying them to determine infinite families of
one-pass solvable cylindrical Lights Out boards:

1. **Theorem 4.5 (Renault's Theorem 1)**:
   `\alpha(\mathrm{lcm}(k_1, k_2)) = \mathrm{lcm}(\alpha(k_1), \alpha(k_2))`.
2. **Theorem 4.6 (Wall's Theorem 5)**:
   if `p` is an odd prime and `\alpha(p^2) \neq \alpha(p)`, then `\alpha(p^s) = p^{s-1} \alpha(p)`
   for every `s ≥ 1`.
3. **Theorem 4.7 (Renault's Theorem 2)**:
   for `p = 2` and `s ≥ 3`, `\alpha(2^s) = 2^{s-3} \alpha(4) = 2^{s-3} \cdot 6`.
4. **Theorem 4.8 (Powers of `5`, `ArxivVersion1.tex:272-274`)**:
   `\alpha(5^s) = 5^s` for `s ≥ 1`, and for all `s : ℕ`, a cylindrical board with `i` rows, `n ≥ 3`
   columns, and `5^s` light states is one-pass solvable if `i ≡ 0 (mod 5^s)` or `i ≡ -1 (mod 5^s)`.
5. **Prime-power LCM factorization and worked examples (`ArxivVersion1.tex:263, 279-281`)**:
   `\alpha(k) = \mathrm{lcm}_{p \mid k} \alpha(p^{v_p(k)})`, together with `\alpha(12) = 12` and
   `\alpha(1200) = 300` and their resulting one-pass solvable row counts.

## Main declarations

* `Papers.arxiv_2409_02946.fibRestrictedPeriod_lcm`: Theorem 4.5 (Renault's Theorem 1).
* `Papers.arxiv_2409_02946.fibRestrictedPeriod_odd_prime_pow`: Theorem 4.6 (Wall's Theorem 5).
* `Papers.arxiv_2409_02946.fibRestrictedPeriod_two_pow`: Theorem 4.7 (Renault's Theorem 2).
* `Papers.arxiv_2409_02946.fibRestrictedPeriod_five_pow`: `\alpha(5^s) = 5^s` for `s ≥ 1`.
* `Papers.arxiv_2409_02946.isOnePassSolvable_five_pow`: Theorem 4.8 for `5^s` states
  (`ArxivVersion1.tex:272-274`).
* `Papers.arxiv_2409_02946.fibRestrictedPeriod_eq_lcm_primeFactors`: prime-factorization LCM
  formula (`ArxivVersion1.tex:279`).
* `Papers.arxiv_2409_02946.twelveStates_onePassSolvable_of_modEq`,
  `Papers.arxiv_2409_02946.twelveHundredStates_onePassSolvable_of_modEq`: worked examples for
  `k = 12` and `k = 1200`.

## Source correspondence

* `ArxivVersion1.tex`:
  * Theorem 4.5 (lines 247–249, Theorem 1 of Renault 2013): `fibRestrictedPeriod_lcm`.
  * Theorem 4.6 (lines 252–254, Theorem 5 of Wall 1960):
    `fibRestrictedPeriod_odd_prime_pow`.
  * Theorem 4.7 (lines 256–258, Theorem 2 of Renault 2013): `fibRestrictedPeriod_two_pow`.
  * Lines 263–264 (`k = 12`): `twelveStates_onePassSolvable_of_modEq`.
  * Theorem 4.8 (lines 268–274, `k = 5^s`): `fibRestrictedPeriod_five_and_twentyfive`,
    `fibRestrictedPeriod_five_pow`, `isOnePassSolvable_five_pow`.
  * Line 279 (prime factorization LCM): `fibRestrictedPeriod_eq_lcm_primeFactors`.
  * Line 281 (`k = 1200`): `twelveHundredStates_onePassSolvable_of_modEq`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02946

open LinearRecurrence PaperLib.LinearRecurrence

section PeriodReductionLaws

private lemma matrix_zmod_pow_entry (m k : ℕ) (i j : Fin 2) :
    (abFibMatrix ((1 : ℤ) : ZMod m) ((1 : ℤ) : ZMod m) ^ k) i j =
      ((abFibMatrix (1 : ℤ) 1 ^ k) i j : ZMod m) := by
  have hm :
      (abFibMatrix (1 : ℤ) 1 ^ k).map (Int.castRingHom (ZMod m)) =
        abFibMatrix ((1 : ℤ) : ZMod m) ((1 : ℤ) : ZMod m) ^ k := by
    rw [Matrix.map_pow, map_abFibMatrix]
    rfl
  exact (congrFun (congrFun hm i) j).symm

/-- **Theorem 4.5 (Theorem 1 of Renault 2013).** For all `k₁ k₂ : ℕ`,
`\alpha(\mathrm{lcm}(k_1, k_2)) = \mathrm{lcm}(\alpha(k_1), \alpha(k_2))`. -/
theorem fibRestrictedPeriod_lcm (k₁ k₂ : ℕ) :
    fibRestrictedPeriod (Nat.lcm k₁ k₂) =
      Nat.lcm (fibRestrictedPeriod k₁) (fibRestrictedPeriod k₂) := by
  rw [fibRestrictedPeriod_def, fibRestrictedPeriod_def, fibRestrictedPeriod_def]
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · simp
  · rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · simp
    · exact pisanoRank_lcm hk₁ hk₂ (by simp) (by simp)

/-- **Theorem 4.6 (Theorem 5 of Wall 1960).** If `p` is an odd prime,
`\alpha(p^2) \neq \alpha(p)`, and `1 ≤ s`, then `\alpha(p^s) = p^{s-1} \alpha(p)`. -/
theorem fibRestrictedPeriod_odd_prime_pow {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hne : fibRestrictedPeriod (p ^ 2) ≠ fibRestrictedPeriod p) (hs : 1 ≤ s) :
    fibRestrictedPeriod (p ^ s) = p ^ (s - 1) * fibRestrictedPeriod p := by
  have hp_pos : 1 ≤ p := hp.pos
  have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hndvd_mat : ∃ i j : Fin 2,
      ¬ (p : ℤ) ^ (1 + 1) ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 p - 1) i j := by
    by_contra! hdvd_all
    have hp2_eq : (p : ℤ) ^ (1 + 1) = ((p ^ 2 : ℕ) : ℤ) := by norm_cast
    have hmat_p2 :
        abFibMatrix ((1 : ℤ) : ZMod (p ^ 2)) ((1 : ℤ) : ZMod (p ^ 2)) ^ pisanoPeriod 1 1 p = 1 := by
      ext i j
      have hij := hdvd_all i j
      rw [hp2_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
        sub_eq_zero] at hij
      have hone :
          ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) i j) =
            (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (p ^ 2)) := by
        fin_cases i <;> fin_cases j <;> simp
      rw [matrix_zmod_pow_entry, hone]
      exact hij
    have hpi_dvd1 : pisanoPeriod 1 1 (p ^ 2) ∣ pisanoPeriod 1 1 p :=
      (abFibMatrix_pow_eq_one_iff hp2_pos (by simp) _).mp hmat_p2
    have hpi_dvd2 : pisanoPeriod 1 1 p ∣ pisanoPeriod 1 1 (p ^ 2) :=
      pisanoPeriod_dvd_of_dvd hp_pos (dvd_pow_self p (by decide)) (by simp)
    have hpi_eq : pisanoPeriod 1 1 (p ^ 2) = pisanoPeriod 1 1 p :=
      Nat.dvd_antisymm hpi_dvd1 hpi_dvd2
    have hord_eq : pisanoOrder 1 1 (p ^ 2) = pisanoOrder 1 1 p :=
      pisanoOrder_kFib_odd_prime_pow 1 hp hp2 (by decide)
    have hprod1 := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder 1 1 (p ^ 2)
    have hprod2 := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder 1 1 p
    rw [hpi_eq, hord_eq, hprod2] at hprod1
    have hord_pos : 0 < pisanoOrder 1 1 p := pisanoOrder_pos hp_pos (by simp)
    exact hne (Nat.eq_of_mul_eq_mul_right hord_pos hprod1).symm
  have hdvd1 : ∀ i j : Fin 2,
      (p : ℤ) ^ 1 ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 p - 1) i j := by
    have h1 : abFibMatrix ((1 : ℤ) : ZMod p) ((1 : ℤ) : ZMod p) ^ pisanoPeriod 1 1 p = 1 :=
      abFibMatrix_pow_pisanoPeriod 1 1 p
    intro i j
    have hij := congrFun (congrFun h1 i) j
    have hone :
        ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) =
          (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) := by
      fin_cases i <;> fin_cases j <;> simp
    rw [matrix_zmod_pow_entry, hone, ← sub_eq_zero, ← Int.cast_sub, ← Matrix.sub_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hij
    simpa [pow_one] using hij
  have hpi_lift : pisanoPeriod 1 1 (p ^ s) = p ^ (s - 1) * pisanoPeriod 1 1 p :=
    pisanoPeriod_odd_prime_pow_eq hp hp2 (by simp) le_rfl hdvd1 hndvd_mat hs
  have hord_s : pisanoOrder 1 1 (p ^ s) = pisanoOrder 1 1 p :=
    pisanoOrder_kFib_odd_prime_pow 1 hp hp2 hs
  have hprod_s := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder 1 1 (p ^ s)
  have hprod_p := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder 1 1 p
  rw [hpi_lift, hprod_p, hord_s, ← mul_assoc] at hprod_s
  have hord_pos : 0 < pisanoOrder 1 1 p := pisanoOrder_pos hp_pos (by simp)
  simpa [fibRestrictedPeriod_def] using (Nat.eq_of_mul_eq_mul_right hord_pos hprod_s).symm

/-- Explicit values `\alpha(4) = 6` and `\alpha(8) = 6`. -/
theorem fibRestrictedPeriod_four_and_eight :
    fibRestrictedPeriod 4 = 6 ∧ fibRestrictedPeriod 8 = 6 := by
  obtain ⟨_, _, _, _, hrk4, _, _, hrk8, _⟩ := pisano_fib_dyadic_witness
  exact ⟨hrk4, hrk8⟩

/-- **Theorem 4.7 (Theorem 2 of Renault 2013).** If `s ≥ 3`, then
`\alpha(2^s) = 2^{s-3} \alpha(4) = 2^{s-3} \cdot 6`. -/
theorem fibRestrictedPeriod_two_pow {s : ℕ} (hs : 3 ≤ s) :
    fibRestrictedPeriod (2 ^ s) = 2 ^ (s - 3) * fibRestrictedPeriod 4 ∧
      fibRestrictedPeriod (2 ^ s) = 2 ^ (s - 3) * 6 := by
  obtain ⟨hrk4, hrk8⟩ := fibRestrictedPeriod_four_and_eight
  obtain ⟨e', hgreatest, hformula⟩ := pisanoRank_kFib_two_pow_eq_max 1 (show 2 ≤ s by omega)
  have h3_mem : 3 ∈ {t : ℕ | 2 ≤ t ∧ t ≤ s ∧ pisanoRank 1 1 (2 ^ t) = pisanoRank 1 1 4} := by
    refine ⟨by decide, hs, ?_⟩
    change fibRestrictedPeriod (2 ^ 3) = fibRestrictedPeriod 4
    simpa [show (2 : ℕ) ^ 3 = 8 by decide, hrk4] using hrk8
  have h3_le : 3 ≤ e' := hgreatest.2 h3_mem
  have he'_lt4 : e' < 4 := by
    by_contra! h4_le
    have h16_dvd : 16 ∣ 2 ^ e' := by
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using Nat.pow_dvd_pow 2 h4_le
    have hrk_dvd : pisanoRank 1 1 16 ∣ pisanoRank 1 1 (2 ^ e') :=
      pisanoRank_dvd_of_dvd (by decide) h16_dvd (by simp)
    have he'_eq : pisanoRank 1 1 (2 ^ e') = 6 := hgreatest.1.2.2.trans hrk4
    rw [he'_eq] at hrk_dvd
    have hfib6 : 16 ∣ Nat.fib 6 :=
      (fib_dvd_iff_pisanoRank_dvd (by decide) 6).mpr hrk_dvd
    revert hfib6
    decide
  have he'_eq3 : e' = 3 := by omega
  subst he'_eq3
  change pisanoRank 1 1 (2 ^ s) = 2 ^ (s - 3) * pisanoRank 1 1 4 ∧
    pisanoRank 1 1 (2 ^ s) = 2 ^ (s - 3) * 6
  exact ⟨hformula, hformula.trans (by rw [← fibRestrictedPeriod_def, hrk4])⟩

/-- Prime-factorization LCM decomposition for `\alpha(k)` (`ArxivVersion1.tex:279`): for every
`1 ≤ k`, `\alpha(k) = \mathrm{lcm}_{p \in k.\mathrm{primeFactors}} \alpha(p^{v_p(k)})`. -/
theorem fibRestrictedPeriod_eq_lcm_primeFactors {k : ℕ} (hk : 1 ≤ k) :
    fibRestrictedPeriod k =
      k.primeFactors.lcm (fun p ↦ fibRestrictedPeriod (p ^ k.factorization p)) := by
  simpa [fibRestrictedPeriod_def] using
    pisanoRank_eq_lcm_primeFactors (a := 1) (b := 1) hk (by simp)

end PeriodReductionLaws

section PowersOfFiveAndWorkedExamples

/-- Explicit values `\alpha(5) = 5` and `\alpha(25) = 25`. -/
theorem fibRestrictedPeriod_five_and_twentyfive :
    fibRestrictedPeriod 5 = 5 ∧ fibRestrictedPeriod 25 = 25 := by
  obtain ⟨_, _, hrk25⟩ := pisano_fib_twentyfive_witness
  have h5 : fibRestrictedPeriod 5 = 5 := by
    have h1 : fibRestrictedPeriod 5 ∣ 5 :=
      (fib_modEq_zero_iff_restrictedPeriod_dvd 5 5).mp (by decide)
    have hne1 : fibRestrictedPeriod 5 ≠ 1 := by
      intro h1'
      have hdvd1 := (fib_modEq_zero_iff_restrictedPeriod_dvd 5 1).mpr (h1' ▸ dvd_rfl)
      revert hdvd1
      decide
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h1 with h | h
    · exact absurd h hne1
    · exact h
  exact ⟨h5, hrk25⟩

/-- Restricted period of powers of `5`: for every `s ≥ 1`, `\alpha(5^s) = 5^s`. -/
theorem fibRestrictedPeriod_five_pow {s : ℕ} (hs : 1 ≤ s) :
    fibRestrictedPeriod (5 ^ s) = 5 ^ s := by
  obtain ⟨h5, h25⟩ := fibRestrictedPeriod_five_and_twentyfive
  have hne : fibRestrictedPeriod (5 ^ 2) ≠ fibRestrictedPeriod 5 := by
    rw [show (5 : ℕ) ^ 2 = 25 by decide, h25, h5]
    decide
  rw [fibRestrictedPeriod_odd_prime_pow (by decide) (by decide) hne hs, h5,
    ← pow_succ, Nat.sub_add_cancel hs]

/-- **Theorem 4.8 (Powers of `5`, `ArxivVersion1.tex:272-274`).** Let `s` be a natural number.
A cylindrical Lights Out game with `i` rows, `n ≥ 3` columns, and `5^s` states in which all
lights start uniformly at `-q (mod 5^s)` is one-pass solvable if `i ≡ 0 (mod 5^s)` or
`i ≡ -1 (mod 5^s)` (`5 ^ s ∣ i ∨ 5 ^ s ∣ i + 1`). -/
theorem isOnePassSolvable_five_pow {i n s : ℕ} (hn : 3 ≤ n) (q : ℤ)
    (h : 5 ^ s ∣ i ∨ 5 ^ s ∣ i + 1) :
    IsOnePassSolvable i n (5 ^ s) q := by
  have h5s_pos : 1 ≤ 5 ^ s := Nat.one_le_pow s 5 (by decide)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [keyFact_onePassSolvable_iff hn h5s_pos q]
    simp
  · refine isOnePassSolvable_of_restrictedPeriod_dvd hn h5s_pos q ?_
    rwa [fibRestrictedPeriod_five_pow hs]

/-- Worked example `k = 12` (`ArxivVersion1.tex:263-264`): `\alpha(12) = 12`, so any cylindrical
board with `n ≥ 3` columns, `12` states, and `i ≡ 0` or `i ≡ 11 (mod 12)` rows is one-pass
solvable. -/
theorem twelveStates_onePassSolvable_of_modEq {i n : ℕ} (hn : 3 ≤ n) (q : ℤ)
    (h : i % 12 = 0 ∨ i % 12 = 11) :
    fibRestrictedPeriod 12 = 12 ∧ IsOnePassSolvable i n 12 q := by
  have h3 : fibRestrictedPeriod 3 = 4 :=
    (threeStates_onePassSolvable_iff (i := 0) (q := 1) hn (by decide) (by decide)).1
  have h4 : fibRestrictedPeriod 4 = 6 := fibRestrictedPeriod_four_and_eight.1
  have h12 : fibRestrictedPeriod 12 = 12 := by
    have hlcm := fibRestrictedPeriod_lcm 3 4
    rw [show Nat.lcm 3 4 = 12 by decide, h3, h4] at hlcm
    simpa [show Nat.lcm 4 6 = 12 by decide] using hlcm
  refine ⟨h12, isOnePassSolvable_of_restrictedPeriod_dvd hn (by decide) q ?_⟩
  rw [h12, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  omega

/-- Worked example `k = 1200` (`ArxivVersion1.tex:281`):
`\alpha(1200) = \mathrm{lcm}(\alpha(5^2), \alpha(2^4), \alpha(3)) = \mathrm{lcm}(25, 12, 4) = 300`,
so any cylindrical board with `n ≥ 3` columns, `1200` states, and `i ≡ 0` or `i ≡ 299 (mod 300)`
rows is one-pass solvable. -/
theorem twelveHundredStates_onePassSolvable_of_modEq {i n : ℕ} (hn : 3 ≤ n) (q : ℤ)
    (h : i % 300 = 0 ∨ i % 300 = 299) :
    fibRestrictedPeriod 1200 = 300 ∧ IsOnePassSolvable i n 1200 q := by
  have h25 : fibRestrictedPeriod 25 = 25 := fibRestrictedPeriod_five_and_twentyfive.2
  have h16 : fibRestrictedPeriod 16 = 12 := by
    have h2_4 := (fibRestrictedPeriod_two_pow (s := 4) (by decide)).2
    simpa [show (2 : ℕ) ^ 4 = 16 by decide] using h2_4
  have h3 : fibRestrictedPeriod 3 = 4 :=
    (threeStates_onePassSolvable_iff (i := 0) (q := 1) hn (by decide) (by decide)).1
  have h400 : fibRestrictedPeriod 400 = 300 := by
    have hlcm := fibRestrictedPeriod_lcm 25 16
    rw [show Nat.lcm 25 16 = 400 by decide, h25, h16] at hlcm
    simpa [show Nat.lcm 25 12 = 300 by decide] using hlcm
  have h1200 : fibRestrictedPeriod 1200 = 300 := by
    have hlcm := fibRestrictedPeriod_lcm 400 3
    rw [show Nat.lcm 400 3 = 1200 by decide, h400, h3] at hlcm
    simpa [show Nat.lcm 300 4 = 300 by decide] using hlcm
  refine ⟨h1200, isOnePassSolvable_of_restrictedPeriod_dvd hn (by decide) q ?_⟩
  rw [h1200, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  omega

end PowersOfFiveAndWorkedExamples

end Papers.arxiv_2409_02946
