module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Jedwab, Thomas Pender, "Two
   constructions of quaternary Legendre pairs of even length", arXiv:2408.08472,
   https://arxiv.org/abs/2408.08472, DOI: https://doi.org/10.5070/c65265417. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2408_08472.FirstConstruction
public import «Papers».arxiv_2408_08472.SecondConstruction

import Mathlib.Tactic.NormNum.Prime

/-!
# Open Cases of Even Length `≤ 100` (`\label{sec:open}`)

This module formalizes Section 5 (`\label{sec:open}`, `lines 1221–1238`) and the corresponding
summary in Section 1 (`lines 209–215`) of Jedwab and Pender, *Two constructions of quaternary
Legendre pairs of even length* (`main.tex`, `arXiv:2408.08472`):

1. **Lengths covered by Theorem 1(ii) (`thm1CoveredEvenLengths`, `thm1CoveredEvenLengths_exists`)**:
   the `28` even lengths `≤ 100` of the form $(q - 1)/2$ for a prime power $q \equiv 1 \pmod 4$.
2. **Lengths covered by Theorem 2 (`thm2CoveredEvenLengths`, `thm2CoveredEvenLengths_exists`) and
   source erratum (`erratum_four_not_from_thm_main2`)**: the `8` even lengths
   `[6, 10, 14, 26, 38, 62, 74, 82]` of the form $2p$ where $p$ is an odd prime and $2p - 1$ is
   a prime power, plus the compiling disproof showing that length `4` (listed in `main.tex:1231`)
   cannot arise from Theorem 2 (since $2p = 4 \implies p = 2$, which is not an odd prime; length `4`
   instead arises from Theorem 1(ii) at $q = 9 = 3^2$).
3. **Partition of even lengths `2 ≤ N ≤ 100` and the `14` remaining open cases
   (`priorComputationalEvenLengths`, `openEvenLengthsLe100`, `evenLengthsLe100_partition`,
   `openEvenLengthsLe100_disjoint`, `openEvenLengthsLe100_not_covered_by_thm1_or_thm2`)**:
   verifies that together with the `5` computational lengths `[16, 22, 28, 32, 34]` from
   Kotsireas–Winterhof and Kotsireas–Koutschan–Winterhof, Theorems 1 and 2 leave precisely the `14`
   unresolved even lengths `[42, 46, 52, 58, 64, 66, 70, 72, 76, 80, 88, 92, 94, 100]` at most
   `100`, and proves that none of these `14` lengths is produced by Theorem 1(ii) or Theorem 2.

## Main declarations

- `Papers.«arxiv-2408.08472».thm1CoveredEvenLengths`,
  `Papers.«arxiv-2408.08472».thm1CoveredEvenLengths_exists`.
- `Papers.«arxiv-2408.08472».thm2CoveredEvenLengths`,
  `Papers.«arxiv-2408.08472».thm2CoveredEvenLengths_exists`,
  `Papers.«arxiv-2408.08472».erratum_four_not_from_thm_main2`,
  `Papers.«arxiv-2408.08472».four_covered_by_thm_main1`.
- `Papers.«arxiv-2408.08472».priorComputationalEvenLengths`,
  `Papers.«arxiv-2408.08472».openEvenLengthsLe100`,
  `Papers.«arxiv-2408.08472».evenLengthsLe100_partition`,
  `Papers.«arxiv-2408.08472».openEvenLengthsLe100_disjoint`,
  `Papers.«arxiv-2408.08472».openEvenLengthsLe100_not_covered_by_thm1_or_thm2`.

## Source correspondence

`main.tex` (`lines 209–215` and `1221–1238`):
- Theorem 1(ii) coverage list (`lines 1224–1228`):
  `Papers.«arxiv-2408.08472».thm1CoveredEvenLengths` and
  `thm1CoveredEvenLengths_exists`.
- Theorem 2 coverage list (`lines 1229–1232`):
  `Papers.«arxiv-2408.08472».thm2CoveredEvenLengths`,
  `thm2CoveredEvenLengths_exists`, `erratum_four_not_from_thm_main2`, and
  `four_covered_by_thm_main1`.
- Prior computational lengths (`line 1233`):
  `Papers.«arxiv-2408.08472».priorComputationalEvenLengths`.
- Unresolved even lengths `≤ 100` (`lines 211–214`, `1234–1237`):
  `Papers.«arxiv-2408.08472».openEvenLengthsLe100`,
  `evenLengthsLe100_partition`, `openEvenLengthsLe100_disjoint`, and
  `openEvenLengthsLe100_not_covered_by_thm1_or_thm2`.

## Note on length `4` in Section 5

- `main.tex` (`line 1231`) includes `4` in the list of even lengths
  `≤ 100` produced by Theorem 3 (`\label{thm:main2}`). Theorem 3 requires $N = 2p$ with $p$ an
  **odd prime** and $2p - 1$ a prime power, which fails for $N = 4$ ($p = 2$ is even, and
  $2p - 1 = 3 \equiv 3 \pmod 4$). Length `4` is instead covered by Theorem 2(ii) at $q = 9 = 3^2$.
  Formalized in `erratum_four_not_from_thm_main2` and `four_covered_by_thm_main1`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

/-! ### 1. Lengths Covered by Theorem 1(ii) (`lines 1224–1228`) -/

/-- The `28` even lengths `≤ 100` produced by Theorem 1(ii) (`q = 2N + 1` a prime power
congruent to `1 (mod 4)`). -/
def thm1CoveredEvenLengths : List ℕ :=
  [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 36, 40, 44, 48, 50, 54, 56, 60, 62, 68, 74, 78, 84, 86,
    90, 96, 98]

private lemma isPrimePow_of_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    IsPrimePow (p ^ k) :=
  ⟨p, k, hp.prime, hk, rfl⟩

private lemma exists_thm1_pair_of_prime_pow {N p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (hq1 : (p ^ k) % 4 = 1) (hlen : (p ^ k - 1) / 2 = N) :
    ∃ a b : Fin N → ℂ,
      Combinatorics.IsLegendrePair a b ∧
        (∃! j : Fin N, (a j).im ≠ 0) ∧
        Combinatorics.IsBinarySeq b := by
  subst hlen
  exact thm_main1_part2 (isPrimePow_of_prime_pow hp hk) hq1

/-- Every length `N` in `thm1CoveredEvenLengths` admits a quaternary Legendre pair `(a, b)`
from Theorem 1(ii) where `a` has a single imaginary entry and `b` is binary. -/
theorem thm1CoveredEvenLengths_exists :
    ∀ N ∈ thm1CoveredEvenLengths,
      ∃ a b : Fin N → ℂ,
        Combinatorics.IsLegendrePair a b ∧
          (∃! j : Fin N, (a j).im ≠ 0) ∧
          Combinatorics.IsBinarySeq b := by
  intro N hN
  simp only [thm1CoveredEvenLengths, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_thm1_pair_of_prime_pow (p := 5) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 3) (k := 2) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 13) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 17) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 5) (k := 2) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 29) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 37) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 41) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 7) (k := 2) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 53) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 61) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 73) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 3) (k := 4) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 89) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 97) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 101) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 109) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 113) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 11) (k := 2) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 5) (k := 3) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 137) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 149) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 157) (k := 1) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 13) (k := 2) (by decide) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 173) (k := 1)
      (by norm_num) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 181) (k := 1)
      (by norm_num) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 193) (k := 1)
      (by norm_num) (by decide) (by decide) rfl
  · exact exists_thm1_pair_of_prime_pow (p := 197) (k := 1)
      (by norm_num) (by decide) (by decide) rfl

/-! ### 2. Lengths Covered by Theorem 2 and Erratum at Length `4` (`lines 1229–1232`) -/

/-- **Source erratum (`main.tex:1231`)**: length `4` is listed under Theorem 2 in Section 5,
but there is no odd prime `p` (`p ≠ 2`) with `2 * p = 4`. -/
theorem erratum_four_not_from_thm_main2 :
    ¬ ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ IsPrimePow (2 * p - 1) ∧ 2 * p = 4 := by
  rintro ⟨p, _, hp2, _, h4⟩
  omega

/-- Length `4` is validly covered by Theorem 1(ii) via `q = 9 = 3 ^ 2`. -/
theorem four_covered_by_thm_main1 :
    ∃ a b : Fin 4 → ℂ,
      Combinatorics.IsLegendrePair a b ∧
        (∃! j : Fin 4, (a j).im ≠ 0) ∧
        Combinatorics.IsBinarySeq b :=
  exists_thm1_pair_of_prime_pow (p := 3) (k := 2) (by decide) (by decide) (by decide) rfl

/-- The `8` even lengths `≤ 100` genuinely produced by Theorem 2 (`N = 2p` with `p` an odd prime
and `2p - 1` a prime power). -/
def thm2CoveredEvenLengths : List ℕ :=
  [6, 10, 14, 26, 38, 62, 74, 82]

private lemma exists_thm2_pair_of_prime_pow {N p r k : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hr : Nat.Prime r) (hk : 0 < k) (hq : 2 * p - 1 = r ^ k) (hlen : 2 * p = N) :
    ∃ a b : Fin N → ℂ,
      Combinatorics.IsQuaternarySeq a ∧
      Combinatorics.IsBinarySeq b ∧
      Combinatorics.IsLegendrePair a b := by
  subst hlen
  have hpp : IsPrimePow (2 * p - 1) := by rw [hq]; exact isPrimePow_of_prime_pow hr hk
  exact thm_main2 hp hp_odd hpp

/-- Every length `N` in `thm2CoveredEvenLengths` admits a quaternary Legendre pair `(a, b)`
from Theorem 2 with `b` binary. -/
theorem thm2CoveredEvenLengths_exists :
    ∀ N ∈ thm2CoveredEvenLengths,
      ∃ a b : Fin N → ℂ,
        Combinatorics.IsQuaternarySeq a ∧
        Combinatorics.IsBinarySeq b ∧
        Combinatorics.IsLegendrePair a b := by
  intro N hN
  simp only [thm2CoveredEvenLengths, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_thm2_pair_of_prime_pow (p := 3) (r := 5) (k := 1)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 5) (r := 3) (k := 2)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 7) (r := 13) (k := 1)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 13) (r := 5) (k := 2)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 19) (r := 37) (k := 1)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 31) (r := 61) (k := 1)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 37) (r := 73) (k := 1)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact exists_thm2_pair_of_prime_pow (p := 41) (r := 3) (k := 4)
      (by decide) (by decide) (by decide) (by decide) rfl rfl

/-! ### 3. Accounting of Even Lengths `2 ≤ N ≤ 100` and Remaining Open Cases -/

/-- The `5` even lengths `≤ 100` previously constructed computationally in Kotsireas–Winterhof
and Kotsireas–Koutschan–Winterhof (`main.tex:1233`). -/
def priorComputationalEvenLengths : List ℕ :=
  [16, 22, 28, 32, 34]

/-- The `14` remaining unresolved even lengths `≤ 100` of Conjecture `conj:KW`
(`main.tex:213`, `1236`). -/
def openEvenLengthsLe100 : List ℕ :=
  [42, 46, 52, 58, 64, 66, 70, 72, 76, 80, 88, 92, 94, 100]

/-- Every positive even integer `N ≤ 100` belongs to the union of `thm1CoveredEvenLengths`,
`thm2CoveredEvenLengths`, `priorComputationalEvenLengths`, and `openEvenLengthsLe100`. -/
theorem evenLengthsLe100_partition :
    ∀ k ∈ List.range 50,
      2 * (k + 1) ∈
        thm1CoveredEvenLengths ++ thm2CoveredEvenLengths ++
          priorComputationalEvenLengths ++ openEvenLengthsLe100 := by
  decide

/-- None of the `14` remaining open lengths lies in `thm1CoveredEvenLengths`,
`thm2CoveredEvenLengths`, or `priorComputationalEvenLengths`. -/
theorem openEvenLengthsLe100_disjoint :
    ∀ N ∈ openEvenLengthsLe100,
      N ∉ thm1CoveredEvenLengths ∧
        N ∉ thm2CoveredEvenLengths ∧
        N ∉ priorComputationalEvenLengths := by
  decide

private lemma not_isPrimePow_of_coprime_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) (hab : a * b = n) : ¬ IsPrimePow n := by
  rintro ⟨p, k, hp, hk, hpk⟩
  have hp' : Nat.Prime p := hp.nat_prime
  obtain ⟨qa, hqa_prime, hqa_dvd⟩ := Nat.exists_prime_and_dvd ha.ne'
  obtain ⟨qb, hqb_prime, hqb_dvd⟩ := Nat.exists_prime_and_dvd hb.ne'
  have hqa_eq : qa = p :=
    (Nat.prime_dvd_prime_iff_eq hqa_prime hp').mp
      (hqa_prime.dvd_of_dvd_pow (hpk ▸ hab ▸ dvd_mul_of_dvd_left hqa_dvd b))
  have hqb_eq : qb = p :=
    (Nat.prime_dvd_prime_iff_eq hqb_prime hp').mp
      (hqb_prime.dvd_of_dvd_pow (hpk ▸ hab ▸ dvd_mul_of_dvd_right hqb_dvd a))
  subst hqa_eq hqb_eq
  exact hp'.not_dvd_one (hcop ▸ Nat.dvd_gcd hqa_dvd hqb_dvd)

/-- None of the `14` remaining open lengths `N ∈ openEvenLengthsLe100` can be produced by
Theorem 1(ii) (`N = (q - 1) / 2` with `q` a prime power `≡ 1 (mod 4)`) or by Theorem 2
(`N = 2 * p` with `p` an odd prime and `2 * p - 1` a prime power). -/
theorem openEvenLengthsLe100_not_covered_by_thm1_or_thm2 :
    ∀ N ∈ openEvenLengthsLe100,
      (¬ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 1 ∧ (q - 1) / 2 = N) ∧
        (¬ ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ IsPrimePow (2 * p - 1) ∧ 2 * p = N) := by
  intro N hN
  simp only [openEvenLengthsLe100, List.mem_cons, List.not_mem_nil, or_false] at hN
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, hq1, hqN⟩
    have hq_eq : q = 2 * N + 1 := by omega
    rw [hq_eq] at hq
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_isPrimePow_of_coprime_mul (a := 5) (b := 17)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 31)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 35)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 9) (b := 13)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 43)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 7) (b := 19)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 47)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 5) (b := 29)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 9) (b := 17)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 7) (b := 23)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 59)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 5) (b := 37)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 27) (b := 7)
        (by decide) (by decide) (by decide) rfl hq
    · exact not_isPrimePow_of_coprime_mul (a := 3) (b := 67)
        (by decide) (by decide) (by decide) rfl hq
  · rintro ⟨p, hp, _, hpp, hpN⟩
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp21 : p = 21 := by omega
      subst hp21; revert hp; decide
    · have hp23 : p = 23 := by omega
      subst hp23
      exact not_isPrimePow_of_coprime_mul (a := 9) (b := 5)
        (by decide) (by decide) (by decide) rfl hpp
    · have hp26 : p = 26 := by omega
      subst hp26; revert hp; decide
    · have hp29 : p = 29 := by omega
      subst hp29
      exact not_isPrimePow_of_coprime_mul (a := 3) (b := 19)
        (by decide) (by decide) (by decide) rfl hpp
    · have hp32 : p = 32 := by omega
      subst hp32; revert hp; decide
    · have hp33 : p = 33 := by omega
      subst hp33; revert hp; decide
    · have hp35 : p = 35 := by omega
      subst hp35; revert hp; decide
    · have hp36 : p = 36 := by omega
      subst hp36; revert hp; decide
    · have hp38 : p = 38 := by omega
      subst hp38; revert hp; decide
    · have hp40 : p = 40 := by omega
      subst hp40; revert hp; decide
    · have hp44 : p = 44 := by omega
      subst hp44; revert hp; decide
    · have hp46 : p = 46 := by omega
      subst hp46; revert hp; decide
    · have hp47 : p = 47 := by omega
      subst hp47
      exact not_isPrimePow_of_coprime_mul (a := 3) (b := 31)
        (by decide) (by decide) (by decide) rfl hpp
    · have hp50 : p = 50 := by omega
      subst hp50; revert hp; decide

end Papers.arxiv_2408_08472
