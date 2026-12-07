module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02826.SafeCurvesPrimality

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Base Pratt Primality Certificates

Pure Lean 4 kernel Pratt certificates (`Nat.Prime`) for the 26–40 bit base primes reached at
the bottom of the ECPP chains in `SafeCurvesPrimalityCerts*`.
-/

public section

namespace Papers.arxiv_2408_02826

private theorem pratt_prime_10723 : Nat.Prime 10723 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (3, 1), (1787, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (3, 1) ∨ qe = (1787, 1)) with
      rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 10723) (a := 2) (fuel := 15)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

private theorem pratt_prime_193153 : Nat.Prime 193153 := by
  let qs : List (ℕ × ℕ) := [(2, 7), (3, 1), (503, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 7) ∨ qe = (3, 1) ∨ qe = (503, 1)) with
      rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 193153) (a := 5) (fuel := 19)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

private theorem pratt_prime_642487 : Nat.Prime 642487 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (3, 1), (13, 1), (8237, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (3, 1) ∨ qe = (13, 1) ∨ qe = (8237, 1)) with
      rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 642487) (a := 3) (fuel := 21)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

private theorem pratt_prime_3090449 : Nat.Prime 3090449 := by
  let qs : List (ℕ × ℕ) := [(2, 4), (193153, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem : qe = (2, 4) ∨ qe = (193153, 1)) with rfl | rfl
    · norm_num
    · exact pratt_prime_193153
  exact prattCert_prime (p := 3090449) (a := 3) (fuel := 23)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

private theorem pratt_prime_53050967 : Nat.Prime 53050967 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (41, 1), (593, 1), (1091, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (41, 1) ∨ qe = (593, 1) ∨ qe = (1091, 1)) with
      rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 53050967) (a := 5) (fuel := 27)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `55250599`. -/
theorem pratt_prime_55250599 : Nat.Prime 55250599 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (3, 1), (13, 1), (151, 1), (4691, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (3, 1) ∨ qe = (13, 1) ∨ qe = (151, 1) ∨ qe = (4691, 1)) with
      rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 55250599) (a := 3) (fuel := 27)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `95291467`. -/
theorem pratt_prime_95291467 : Nat.Prime 95291467 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (3, 1), (47, 1), (461, 1), (733, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (3, 1) ∨ qe = (47, 1) ∨ qe = (461, 1) ∨ qe = (733, 1)) with
      rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 95291467) (a := 2) (fuel := 28)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `124362481`. -/
theorem pratt_prime_124362481 : Nat.Prime 124362481 := by
  let qs : List (ℕ × ℕ) := [(2, 4), (3, 1), (5, 1), (11, 1), (17, 2), (163, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 4) ∨ qe = (3, 1) ∨ qe = (5, 1) ∨ qe = (11, 1) ∨ qe = (17, 2) ∨ qe = (163, 1)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 124362481) (a := 21) (fuel := 28)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `717593941`. -/
theorem pratt_prime_717593941 : Nat.Prime 717593941 := by
  let qs : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 1), (7, 1), (251, 1), (2269, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 2) ∨ qe = (3, 2) ∨ qe = (5, 1) ∨ qe = (7, 1) ∨ qe = (251, 1) ∨ qe = (2269, 1)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  exact prattCert_prime (p := 717593941) (a := 17) (fuel := 31)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `86897483947`. -/
theorem pratt_prime_86897483947 : Nat.Prime 86897483947 := by
  let qs : List (ℕ × ℕ) := [(2, 1), (3, 2), (7, 1), (13, 1), (53050967, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 1) ∨ qe = (3, 2) ∨ qe = (7, 1) ∨ qe = (13, 1) ∨ qe = (53050967, 1)) with
      rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact pratt_prime_53050967
  exact prattCert_prime (p := 86897483947) (a := 3) (fuel := 38)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `248017971637`. -/
theorem pratt_prime_248017971637 : Nat.Prime 248017971637 := by
  let qs : List (ℕ × ℕ) := [(2, 2), (3, 2), (10723, 1), (642487, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 2) ∨ qe = (3, 2) ∨ qe = (10723, 1) ∨ qe = (642487, 1)) with
      rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact pratt_prime_10723
    · exact pratt_prime_642487
  exact prattCert_prime (p := 248017971637) (a := 6) (fuel := 39)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

/-- Pure Lean 4 kernel Pratt primality certificate for `855189047281`. -/
theorem pratt_prime_855189047281 : Nat.Prime 855189047281 := by
  let qs : List (ℕ × ℕ) := [(2, 4), (3, 1), (5, 1), (1153, 1), (3090449, 1)]
  have hqs : ∀ qe ∈ qs, qe.1.Prime := by
    intro qe hmem
    rcases (by simpa [qs] using hmem :
        qe = (2, 4) ∨ qe = (3, 1) ∨ qe = (5, 1) ∨ qe = (1153, 1) ∨ qe = (3090449, 1)) with
      rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact pratt_prime_3090449
  exact prattCert_prime (p := 855189047281) (a := 17) (fuel := 41)
    (by decide) (by norm_num) qs rfl hqs (by decide) (by decide)

end Papers.arxiv_2408_02826
