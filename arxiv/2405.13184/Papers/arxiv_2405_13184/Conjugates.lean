module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13184.Defs

import Mathlib.Tactic.FinCases

/-!
# Conjugates, Norm, Spinor Identities, and Special Generalized Tribonacci Families

This module formalizes the Section 3 conjugate spinors, norm, structural relations, linear
combination identities (including sharp repairs and explicit counterexamples over `ℝ`), and the
special generalized Tribonacci classifications from *Generalized Tribonacci Hyperbolic Spinors*
(`arXiv:2405.13184v1`):

1. Conjugate spinors: `genTribSpinorStar` (`φ_n^*`), `genTribSpinorBar` (`φ̄_n`),
   `genTribSpinorTilde` (`φ̃_n = j C φ̄_n`), and `genTribSpinorCheck` (`φ̌_n = -C φ̄_n`).
2. Hyperbolic spinor norm `genTribSpinorNorm` (`φ̄_n^t φ_n`) and its identification with the
   reduced norm `QuaternionAlgebra.normForm (-1) 0 1` and `V̌_n V̌_n^*`.
3. Conjugation relations (`\ref{th-2}`) and linear combinations (`\ref{th-3}`, `\ref{th-5-1}`,
   `\ref{th-6}`, `\ref{th-6-1}`, `\ref{th-8-1}`), pairing every flawed literal identity with its
   sharp repair over arbitrary commutative rings and a counterexample over `ℝ`.
4. All 9 parameterized spinor families (`\ref{somespecialcasesofgtntablenew2}`) and all 38
   concrete `(r, s, t, a, b, c)` specializations (`\ref{somespecialcasesofgtn}`).

## Main declarations

* `Papers.arxiv_2405_13184.genTribSpinorStar`, `Papers.arxiv_2405_13184.genTribSpinorBar`,
  `Papers.arxiv_2405_13184.genTribSpinorTilde`, `Papers.arxiv_2405_13184.genTribSpinorCheck`:
  the four conjugate spinor sequences associated with `genTribSpinor`.
* `Papers.arxiv_2405_13184.genTribSpinorNorm`, `Papers.arxiv_2405_13184.genTribSpinorNorm_eq`,
  `Papers.arxiv_2405_13184.genTribSpinorNorm_eq_normForm`: norm of `genTribSpinor` and equality
  with the split-quaternion reduced norm.
* `Papers.arxiv_2405_13184.genTribSpinorBar_eq_cMat_mulVec_check`,
  `Papers.arxiv_2405_13184.genTribSpinor_add_star`,
  `Papers.arxiv_2405_13184.genTribSpinor_add_tilde`,
  `Papers.arxiv_2405_13184.genTribSpinorStar_add_bar`,
  `Papers.arxiv_2405_13184.genTribSpinorStar_add_tilde`,
  `Papers.arxiv_2405_13184.genTribSpinorBar_add_tilde`: exact and repaired spinor identities.
* `Papers.arxiv_2405_13184.not_th_5_1_item1` .. `Papers.arxiv_2405_13184.not_th_8_1_item6`:
  explicit `ℝ` counterexamples to the 13 false literal claims in Theorems 3.4, 3.5, 3.6, and 3.7.
* `Papers.arxiv_2405_13184.gtnUsual` .. `Papers.arxiv_2405_13184.gtnRevThreePrimes`:
  the 9 parameterized generalized Tribonacci hyperbolic spinor families and their 38 concrete
  specializations.

## Source correspondence

* Table `\label{somespecialcasesofgtn}` (`main.tex:465–553`): `gtnUsual_special_cases` ..
  `gtnRevThreePrimes_special_cases`.
* Table `\label{somespecialcasesofgtntablenew2}` (`main.tex:699–770`): `gtnUsual` ..
  `gtnRevThreePrimes` and their recurrence theorems.
* Conjugate definitions (`main.tex:772–812`): `genTribSpinorStar`, `genTribSpinorBar`,
  `genTribSpinorTilde`, `genTribSpinorCheck`.
* Theorem `\label{th-2}` (`main.tex:814–826`): `genTribSpinorBar_eq_cMat_mulVec_check`,
  `genTribSpinorCheck_eq_neg_hypJ_smul_tilde`,
  `genTribSpinorBar_eq_neg_hypJ_smul_cMat_mulVec_tilde`.
* Theorem `\label{th-3}` (`main.tex:828–863`): `genTribSpinor_add_star`,
  `genTribSpinor_sub_star`, `genTribSpinor_add_bar`, `genTribSpinor_sub_bar`.
* Theorem `\label{th-5-1}` (`main.tex:865–889`): `genTribSpinor_add_tilde`,
  `genTribSpinor_sub_tilde`, `genTribSpinor_add_check`, `genTribSpinor_sub_check` and
  `not_th_5_1_item1` .. `not_th_5_1_item4`.
* Theorem `\label{th-6}` (`main.tex:891–908`): `genTribSpinorStar_add_bar`,
  `genTribSpinorStar_sub_bar`, `not_th_6_item1`.
* Theorem `\label{th-6-1}` (`main.tex:911–935`): `genTribSpinorStar_add_tilde`,
  `genTribSpinorStar_sub_tilde`, `genTribSpinorStar_add_check`, `genTribSpinorStar_sub_check`
  and `not_th_6_1_item3`, `not_th_6_1_item4`.
* Theorem `\label{th-8-1}` (`main.tex:939–983`): `genTribSpinorBar_add_tilde`,
  `genTribSpinorBar_sub_tilde`, `genTribSpinorTilde_add_check`, `genTribSpinorTilde_sub_check`,
  `genTribSpinorBar_sub_check`, `genTribSpinorBar_add_check` and `not_th_8_1_item1` ..
  `not_th_8_1_item6`.
* Definition **Norm** (`main.tex:986–994`): `genTribSpinorNorm`, `genTribSpinorNorm_eq`,
  `genTribSpinorNorm_eq_normForm`, `genTribSpinorNorm_eq_splitQuat_mul_star`.

## Formalization notes

* Table 2 (`main.tex:450, 454`) and Table 5 (`main.tex:756, 759–762`): row 8 of the spinor table
  writes `2 \varphi_{n-1}` instead of `2 \phi_{n-1}` and row 9 writes `\tau_n` in place of
  `\nu_n` in the recurrence column (while the earlier scalar table repeats `n-1` instead of
  `n-2` in rows 8–9).
* Theorem 3.4 (`main.tex:865–889`): all 4 literal formulas are false over `ℝ`
  (copy-paste / index errors and `+` instead of `-` in item 2).
* Theorem 3.5 item 1 (`main.tex:895–898`): bottom entry has `+2 V_{n+2} j` instead of
  `-2 V_{n+2} j`.
* Theorem 3.6 items 3–4 (`main.tex:924–932`): item 3 replaces `V_n + V_{n+1}` and
  `V_{n+2} ± V_{n+3}` with `V_{n+3} ± V_{n+5} j`, and item 4 flips the sign of
  `(V_{n+3} - V_{n+2}) j` in the second component.
* Theorem 3.7 (`main.tex:939–983`): all 6 literal formulas have index, sign, or
  copy-paste errors and are false over `ℝ`.
-/

public section

namespace Papers.arxiv_2405_13184

open scoped Matrix

section ConjugatesAndNorm

variable {R : Type*} [CommRing R]

/-- The spinor image `φ_n^* = splitQuatToSpinor (star V̌_n)` of the conjugate generalized
Tribonacci split quaternion. -/
def genTribSpinorStar (r s t a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  splitQuatToSpinor (star (genTribSplitQuat r s t a b c n))

/-- Definitional expansion of `genTribSpinorStar`. -/
theorem genTribSpinorStar_def (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n =
      splitQuatToSpinor (star (genTribSplitQuat r s t a b c n)) := by rfl

@[simp, grind =]
theorem genTribSpinorStar_zero_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n 0 =
      ⟨genTribSeq r s t a b c n, -genTribSeq r s t a b c (n + 3)⟩ := by
  simp [genTribSpinorStar_def]

@[simp, grind =]
theorem genTribSpinorStar_one_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n 1 =
      ⟨genTribSeq r s t a b c (n + 1), -genTribSeq r s t a b c (n + 2)⟩ := by
  simp [genTribSpinorStar_def]

/-- The ordinary hyperbolic conjugate `φ̄_n = spinorConj (φ_n)` of the `n`-th generalized
Tribonacci hyperbolic spinor. -/
def genTribSpinorBar (r s t a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  spinorConj (genTribSpinor r s t a b c n)

/-- Definitional expansion of `genTribSpinorBar`. -/
theorem genTribSpinorBar_def (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n = spinorConj (genTribSpinor r s t a b c n) := by rfl

@[simp, grind =]
theorem genTribSpinorBar_zero_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n 0 =
      ⟨genTribSeq r s t a b c n, -genTribSeq r s t a b c (n + 3)⟩ := by
  simp [genTribSpinorBar_def]

@[simp, grind =]
theorem genTribSpinorBar_one_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n 1 =
      ⟨-genTribSeq r s t a b c (n + 1), -genTribSeq r s t a b c (n + 2)⟩ := by
  simp [genTribSpinorBar_def]

/-- The Cartan hyperbolic conjugate `φ̃_n = j C φ̄_n = spinorCartanConj (φ_n)` of the `n`-th
generalized Tribonacci hyperbolic spinor. -/
def genTribSpinorTilde (r s t a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  spinorCartanConj (genTribSpinor r s t a b c n)

/-- Definitional expansion of `genTribSpinorTilde`. -/
theorem genTribSpinorTilde_def (r s t a b c : R) (n : ℕ) :
    genTribSpinorTilde r s t a b c n = spinorCartanConj (genTribSpinor r s t a b c n) := by rfl

@[simp, grind =]
theorem genTribSpinorTilde_zero_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorTilde r s t a b c n 0 =
      ⟨-genTribSeq r s t a b c (n + 2), -genTribSeq r s t a b c (n + 1)⟩ := by
  ext <;> simp [genTribSpinorTilde_def]

@[simp, grind =]
theorem genTribSpinorTilde_one_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorTilde r s t a b c n 1 =
      ⟨genTribSeq r s t a b c (n + 3), -genTribSeq r s t a b c n⟩ := by
  ext <;> simp [genTribSpinorTilde_def]

/-- The hyperbolic mate `φ̌_n = -C φ̄_n = spinorMate (φ_n)` of the `n`-th generalized Tribonacci
hyperbolic spinor. -/
def genTribSpinorCheck (r s t a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  spinorMate (genTribSpinor r s t a b c n)

/-- Definitional expansion of `genTribSpinorCheck`. -/
theorem genTribSpinorCheck_def (r s t a b c : R) (n : ℕ) :
    genTribSpinorCheck r s t a b c n = spinorMate (genTribSpinor r s t a b c n) := by rfl

@[simp, grind =]
theorem genTribSpinorCheck_zero_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorCheck r s t a b c n 0 =
      ⟨genTribSeq r s t a b c (n + 1), genTribSeq r s t a b c (n + 2)⟩ := by
  simp [genTribSpinorCheck_def]

@[simp, grind =]
theorem genTribSpinorCheck_one_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinorCheck r s t a b c n 1 =
      ⟨genTribSeq r s t a b c n, -genTribSeq r s t a b c (n + 3)⟩ := by
  simp [genTribSpinorCheck_def]

/-- The hyperbolic spinor norm `N(φ_n) = φ̄_n^t φ_n` in `SplitComplex R`. -/
def genTribSpinorNorm (r s t a b c : R) (n : ℕ) : SplitComplex R :=
  genTribSpinorBar r s t a b c n ⬝ᵥ genTribSpinor r s t a b c n

/-- Definitional expansion of `genTribSpinorNorm`. -/
theorem genTribSpinorNorm_def (r s t a b c : R) (n : ℕ) :
    genTribSpinorNorm r s t a b c n =
      genTribSpinorBar r s t a b c n ⬝ᵥ genTribSpinor r s t a b c n := by rfl

/-- Explicit coordinate formula for `genTribSpinorNorm`:
`N(φ_n) = V_n^2 + V_{n+1}^2 - V_{n+2}^2 - V_{n+3}^2`. -/
theorem genTribSpinorNorm_eq (r s t a b c : R) (n : ℕ) :
    genTribSpinorNorm r s t a b c n =
      algebraMap R (SplitComplex R)
        (genTribSeq r s t a b c n ^ 2 + genTribSeq r s t a b c (n + 1) ^ 2 -
          genTribSeq r s t a b c (n + 2) ^ 2 - genTribSeq r s t a b c (n + 3) ^ 2) := by
  rw [genTribSpinorNorm_def]
  ext <;> simp [dotProduct, Fin.sum_univ_two, pow_two] <;> ring

/-- Identification of the spinor norm `N(φ_n)` with the reduced norm
`QuaternionAlgebra.normForm (-1) 0 1` of the split quaternion `V̌_n`. -/
theorem genTribSpinorNorm_eq_normForm (r s t a b c : R) (n : ℕ) :
    genTribSpinorNorm r s t a b c n =
      algebraMap R (SplitComplex R)
        (QuaternionAlgebra.normForm (-1) 0 1 (genTribSplitQuat r s t a b c n)) := by
  rw [genTribSpinorNorm_eq, SplitQuaternion.normForm_apply_eq]
  simp

/-- The split-quaternion norm product `V̌_n V̌_n^*` equals the embedded reduced norm. -/
theorem genTribSplitQuat_mul_star_eq (r s t a b c : R) (n : ℕ) :
    genTribSplitQuat r s t a b c n * star (genTribSplitQuat r s t a b c n) =
      algebraMap R (SplitQuaternion R)
        (QuaternionAlgebra.normForm (-1) 0 1 (genTribSplitQuat r s t a b c n)) := by
  rw [SplitQuaternion.normForm_apply_eq, QuaternionAlgebra.algebraMap_eq]
  ext <;> simp <;> ring

/-- Identification of the spinor norm `N(φ_n)` with `(V̌_n V̌_n^*).re`. -/
theorem genTribSpinorNorm_eq_splitQuat_mul_star (r s t a b c : R) (n : ℕ) :
    genTribSpinorNorm r s t a b c n =
      algebraMap R (SplitComplex R)
        ((genTribSplitQuat r s t a b c n * star (genTribSplitQuat r s t a b c n)).re) := by
  rw [genTribSpinorNorm_eq_normForm, genTribSplitQuat_mul_star_eq]
  simp

end ConjugatesAndNorm

section SpinorIdentities

variable {R : Type*} [CommRing R]

/-- Conjugation relation `φ̄_n = C φ̌_n`. -/
theorem genTribSpinorBar_eq_cMat_mulVec_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n = spinorCMat *ᵥ genTribSpinorCheck r s t a b c n := by
  funext k; fin_cases k <;> ext <;> simp [Matrix.mulVec, dotProduct]

/-- Conjugation relation `φ̌_n = -j φ̃_n`. -/
theorem genTribSpinorCheck_eq_neg_hypJ_smul_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorCheck r s t a b c n =
      -(hypJ : SplitComplex R) • genTribSpinorTilde r s t a b c n := by
  funext k; fin_cases k <;> ext <;> simp

/-- Conjugation relation `φ̄_n = -j C φ̃_n`. -/
theorem genTribSpinorBar_eq_neg_hypJ_smul_cMat_mulVec_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n =
      -(hypJ : SplitComplex R) • (spinorCMat *ᵥ genTribSpinorTilde r s t a b c n) := by
  rw [genTribSpinorBar_eq_cMat_mulVec_check, genTribSpinorCheck_eq_neg_hypJ_smul_tilde,
    Matrix.mulVec_smul]

/-- Sum `φ_n + φ_n^* = [2 V_n, 0]^t`. -/
theorem genTribSpinor_add_star (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n + genTribSpinorStar r s t a b c n =
      ![⟨2 * genTribSeq r s t a b c n, 0⟩, 0] := by
  funext k; fin_cases k <;> simp only [two_mul] <;> ext <;> simp

/-- Difference `φ_n - φ_n^* = 2 [V_{n+3} j, -V_{n+1} + V_{n+2} j]^t`. -/
theorem genTribSpinor_sub_star (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n - genTribSpinorStar r s t a b c n =
      2 • ![⟨0, genTribSeq r s t a b c (n + 3)⟩,
        ⟨-genTribSeq r s t a b c (n + 1), genTribSeq r s t a b c (n + 2)⟩] := by
  funext k; fin_cases k <;> simp only [two_smul] <;> ext <;> simp; ring

/-- Sum `φ_n + φ̄_n = 2 [V_n, -V_{n+1}]^t`. -/
theorem genTribSpinor_add_bar (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n + genTribSpinorBar r s t a b c n =
      2 • ![⟨genTribSeq r s t a b c n, 0⟩, ⟨-genTribSeq r s t a b c (n + 1), 0⟩] := by
  funext k; fin_cases k <;> simp only [two_smul] <;> ext <;> simp

/-- Difference `φ_n - φ̄_n = 2 j [V_{n+3}, V_{n+2}]^t`. -/
theorem genTribSpinor_sub_bar (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n - genTribSpinorBar r s t a b c n =
      (2 * (hypJ : SplitComplex R)) •
        ![⟨genTribSeq r s t a b c (n + 3), 0⟩, ⟨genTribSeq r s t a b c (n + 2), 0⟩] := by
  funext k; fin_cases k <;> simp only [two_mul] <;> ext <;> simp <;> ring

/-- Sharp identity for `φ_n + φ̃_n`. -/
theorem genTribSpinor_add_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n + genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 2),
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 1)⟩,
        ⟨-genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c (n + 3),
          genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c n⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Sharp identity for `φ_n - φ̃_n`. -/
theorem genTribSpinor_sub_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n - genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 2),
          genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 1)⟩,
        ⟨-genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c (n + 3),
          genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c n⟩] := by
  funext k; fin_cases k <;> ext <;> simp

/-- Sharp identity for `φ_n + φ̌_n`. -/
theorem genTribSpinor_add_check (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n + genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 1),
          genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 2)⟩,
        ⟨-genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c n,
          genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c (n + 3)⟩] := by
  funext k; fin_cases k <;> ext <;> simp; ring

/-- Sharp identity for `φ_n - φ̌_n`. -/
theorem genTribSpinor_sub_check (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n - genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 1),
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 2)⟩,
        ⟨-genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c n,
          genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c (n + 3)⟩] := by
  funext k; fin_cases k <;> ext <;> simp

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ_n + φ̃_n` using
`V_{n-1}` and `V_n` at `(1, 1, 1, 1, 1, 1)`, `n = 3`. -/
theorem not_th_5_1_item1 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ, 3 ≤ n →
      genTribSpinor r s t (a : ℝ) b c n + genTribSpinorTilde r s t (a : ℝ) b c n =
        ![⟨-genTribSeq r s t (a : ℝ) b c (n - 1), genTribSeq r s t (a : ℝ) b c n⟩,
          ⟨genTribSeq r s t (a : ℝ) b c n, genTribSeq r s t (a : ℝ) b c (n - 1)⟩]) := by
  intro h; have h3 := h 1 1 1 1 1 1 3 le_rfl
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h3
  simp [genTribSeq_three, genTribSeq_five] at hre
  norm_num at hre

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula asserting `φ_n + φ̃_n`
equals the `φ_n - φ̃_n` right-hand side, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_5_1_item2 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinor r s t (a : ℝ) b c n + genTribSpinorTilde r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c n + genTribSeq r s t (a : ℝ) b c (n + 2),
            genTribSeq r s t (a : ℝ) b c (n + 3) + genTribSeq r s t (a : ℝ) b c (n + 1)⟩,
          ⟨-genTribSeq r s t (a : ℝ) b c (n + 1) - genTribSeq r s t (a : ℝ) b c (n + 3),
            genTribSeq r s t (a : ℝ) b c (n + 2) + genTribSeq r s t (a : ℝ) b c n⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp at hre; norm_num at hre

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ_n + φ̌_n` with top
entry `V_{n+3} + V_{n+5} j`, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_5_1_item3 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinor r s t (a : ℝ) b c n + genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c (n + 3), genTribSeq r s t (a : ℝ) b c (n + 5)⟩,
          ⟨-genTribSeq r s t (a : ℝ) b c (n + 1) + genTribSeq r s t (a : ℝ) b c n,
            genTribSeq r s t (a : ℝ) b c (n + 2) - genTribSeq r s t (a : ℝ) b c (n + 3)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp [genTribSeq_three] at hre

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ_n - φ̌_n` with
bottom entry `-V_{n+3} + V_{n+5} j`, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_5_1_item4 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinor r s t (a : ℝ) b c n - genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c n - genTribSeq r s t (a : ℝ) b c (n + 1),
            genTribSeq r s t (a : ℝ) b c (n + 3) - genTribSeq r s t (a : ℝ) b c (n + 2)⟩,
          ⟨-genTribSeq r s t (a : ℝ) b c (n + 3), genTribSeq r s t (a : ℝ) b c (n + 5)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 1).re) h0
  simp [genTribSeq_three] at hre; norm_num at hre

/-- Sharp sum `φ_n^* + φ̄_n = 2 [V_n - V_{n+3} j, -V_{n+2} j]^t`. -/
theorem genTribSpinorStar_add_bar (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n + genTribSpinorBar r s t a b c n =
      2 • ![⟨genTribSeq r s t a b c n, -genTribSeq r s t a b c (n + 3)⟩,
        ⟨0, -genTribSeq r s t a b c (n + 2)⟩] := by
  funext k; fin_cases k <;> simp only [two_smul] <;> ext <;> simp

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal sign `+2 V_{n+2} j` in
`φ_n^* + φ̄_n`, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_6_item1 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorStar r s t (a : ℝ) b c n + genTribSpinorBar r s t (a : ℝ) b c n =
        2 • ![⟨genTribSeq r s t (a : ℝ) b c n, -genTribSeq r s t (a : ℝ) b c (n + 3)⟩,
          ⟨0, genTribSeq r s t (a : ℝ) b c (n + 2)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have him := congrArg (fun ψ ↦ (ψ 1).im) h0
  simp at him; norm_num at him

/-- Difference `φ_n^* - φ̄_n = 2 [0, V_{n+1}]^t`. -/
theorem genTribSpinorStar_sub_bar (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n - genTribSpinorBar r s t a b c n =
      2 • ![0, ⟨genTribSeq r s t a b c (n + 1), 0⟩] := by
  funext k; fin_cases k <;> simp only [two_smul] <;> ext <;> simp

/-- Sum `φ_n^* + φ̃_n`. -/
theorem genTribSpinorStar_add_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n + genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 2),
          -(genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 1))⟩,
        ⟨genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c (n + 3),
          -(genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c n)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Difference `φ_n^* - φ̃_n`. -/
theorem genTribSpinorStar_sub_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n - genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 2),
          -(genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 1))⟩,
        ⟨genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c (n + 3),
          -(genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c n)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Sharp identity for `φ_n^* + φ̌_n`. -/
theorem genTribSpinorStar_add_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n + genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 1),
          -genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 2)⟩,
        ⟨genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c n,
          -(genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c (n + 3))⟩] := by
  funext k; fin_cases k <;> ext <;> simp; ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ_n^* + φ̌_n` with
entries `V_{n+3} ± V_{n+5} j`, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_6_1_item3 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorStar r s t (a : ℝ) b c n + genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c (n + 3), genTribSeq r s t (a : ℝ) b c (n + 5)⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 3), -genTribSeq r s t (a : ℝ) b c (n + 5)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp [genTribSeq_three] at hre

/-- Sharp identity for `φ_n^* - φ̌_n`. -/
theorem genTribSpinorStar_sub_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorStar r s t a b c n - genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 1),
          -(genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 2))⟩,
        ⟨genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c n,
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 2)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal sign `-(V_{n+3} - V_{n+2}) j` in
`φ_n^* - φ̌_n`, at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_6_1_item4 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorStar r s t (a : ℝ) b c n - genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c n - genTribSeq r s t (a : ℝ) b c (n + 1),
            -(genTribSeq r s t (a : ℝ) b c (n + 3) + genTribSeq r s t (a : ℝ) b c (n + 2))⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 1) - genTribSeq r s t (a : ℝ) b c n,
            -(genTribSeq r s t (a : ℝ) b c (n + 3) - genTribSeq r s t (a : ℝ) b c (n + 2))⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have him := congrArg (fun ψ ↦ (ψ 1).im) h0
  simp [genTribSeq_three] at him; norm_num at him

/-- Sharp identity for `φ̄_n + φ̃_n`. -/
theorem genTribSpinorBar_add_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n + genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 2),
          -(genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 1))⟩,
        ⟨-genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c (n + 3),
          -(genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c n)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̄_n + φ̃_n`
(`main.tex:943–946`), at `(1, 1, 1, 1, 1, 1)`, `n = 3`. -/
theorem not_th_8_1_item1 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ, 3 ≤ n →
      genTribSpinorBar r s t (a : ℝ) b c n + genTribSpinorTilde r s t (a : ℝ) b c n =
        ![⟨-genTribSeq r s t (a : ℝ) b c (n - 1),
            -(genTribSeq r s t (a : ℝ) b c (n + 3) + genTribSeq r s t (a : ℝ) b c (n + 1))⟩,
          ⟨-genTribSeq r s t (a : ℝ) b c n,
            -(genTribSeq r s t (a : ℝ) b c (n + 2) + genTribSeq r s t (a : ℝ) b c n)⟩]) := by
  intro h; have h3 := h 1 1 1 1 1 1 3 le_rfl
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h3
  simp [genTribSeq_three, genTribSeq_five] at hre
  norm_num at hre

/-- Sharp identity for `φ̄_n - φ̃_n`. -/
theorem genTribSpinorBar_sub_tilde (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n - genTribSpinorTilde r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 2),
          -(genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 1))⟩,
        ⟨-genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c (n + 3),
          -(genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c n)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̄_n - φ̃_n`
(`main.tex:949–952`), at `(1, 1, 1, 1, 1, 1)`, `n = 3`. -/
theorem not_th_8_1_item2 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ, 3 ≤ n →
      genTribSpinorBar r s t (a : ℝ) b c n - genTribSpinorTilde r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c n + genTribSeq r s t (a : ℝ) b c (n + 2),
            -genTribSeq r s t (a : ℝ) b c n⟩,
          ⟨-genTribSeq r s t (a : ℝ) b c (n + 1) - genTribSeq r s t (a : ℝ) b c (n + 3),
            -genTribSeq r s t (a : ℝ) b c (n - 1)⟩]) := by
  intro h; have h3 := h 1 1 1 1 1 1 3 le_rfl
  have him := congrArg (fun ψ ↦ (ψ 1).im) h3
  simp [genTribSeq_three, genTribSeq_five] at him
  norm_num at him

/-- Sharp identity for `φ̃_n + φ̌_n`. -/
theorem genTribSpinorTilde_add_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorTilde r s t a b c n + genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c (n + 2),
          genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c (n + 1)⟩,
        ⟨genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c n,
          -(genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 3))⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̃_n + φ̌_n`
(`main.tex:957–960`), at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_8_1_item3 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorTilde r s t (a : ℝ) b c n + genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨genTribSeq r s t (a : ℝ) b c (n + 1) - genTribSeq r s t (a : ℝ) b c (n + 2),
            genTribSeq r s t (a : ℝ) b c (n + 2) - genTribSeq r s t (a : ℝ) b c (n + 1)⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 3) + genTribSeq r s t (a : ℝ) b c n,
            -genTribSeq r s t (a : ℝ) b c (n + 1)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have him := congrArg (fun ψ ↦ (ψ 1).im) h0
  simp [genTribSeq_three] at him; norm_num at him

/-- Sharp identity for `φ̃_n - φ̌_n`. -/
theorem genTribSpinorTilde_sub_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorTilde r s t a b c n - genTribSpinorCheck r s t a b c n =
      ![⟨-(genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c (n + 1)),
          -(genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c (n + 2))⟩,
        ⟨genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c n,
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c n⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̃_n - φ̌_n`
(`main.tex:963–966`), at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_8_1_item4 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorTilde r s t (a : ℝ) b c n - genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨-genTribSeq r s t (a : ℝ) b c (n + 4), -genTribSeq r s t (a : ℝ) b c (n + 4)⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 1), -genTribSeq r s t (a : ℝ) b c (n + 1)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp [genTribSeq_four] at hre; norm_num at hre

/-- Sharp identity for `φ̄_n - φ̌_n`. -/
theorem genTribSpinorBar_sub_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n - genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 1),
          -(genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (n + 2))⟩,
        ⟨-(genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c n),
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (n + 2)⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̄_n - φ̌_n`
(`main.tex:971–974`), at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_8_1_item5 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorBar r s t (a : ℝ) b c n - genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨-genTribSeq r s t (a : ℝ) b c (n + 4), -genTribSeq r s t (a : ℝ) b c (n + 4)⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 1), -genTribSeq r s t (a : ℝ) b c (n + 1)⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp [genTribSeq_four] at hre; norm_num at hre

/-- Sharp identity for `φ̄_n + φ̌_n`. -/
theorem genTribSpinorBar_add_check (r s t a b c : R) (n : ℕ) :
    genTribSpinorBar r s t a b c n + genTribSpinorCheck r s t a b c n =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c (n + 1),
          genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c (n + 3)⟩,
        ⟨genTribSeq r s t a b c n - genTribSeq r s t a b c (n + 1),
          -(genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c (n + 3))⟩] := by
  funext k; fin_cases k <;> ext <;> simp <;> ring

/-- Counterexample over `ℝ` (with `a, b, c : ℤ`) to the literal formula for `φ̄_n + φ̌_n`
(`main.tex:977–980`), at `(1, 1, 1, 1, 1, 1)`, `n = 0`. -/
theorem not_th_8_1_item6 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ), ∀ n : ℕ,
      genTribSpinorBar r s t (a : ℝ) b c n + genTribSpinorCheck r s t (a : ℝ) b c n =
        ![⟨-genTribSeq r s t (a : ℝ) b c (n + 2) + genTribSeq r s t (a : ℝ) b c (n + 1),
            genTribSeq r s t (a : ℝ) b c (n + 2) - genTribSeq r s t (a : ℝ) b c (n + 1)⟩,
          ⟨genTribSeq r s t (a : ℝ) b c (n + 3) + genTribSeq r s t (a : ℝ) b c n,
            -(genTribSeq r s t (a : ℝ) b c n + genTribSeq r s t (a : ℝ) b c (n + 3))⟩]) := by
  intro h; have h0 := h 1 1 1 1 1 1 0
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h0
  simp at hre

end SpinorIdentities

section SpecialFamilies

variable {R : Type*} [CommRing R]

private theorem gtn_zero_eq (r s t a b c v₃ : R)
    (hv : r * c + s * b + t * a = v₃) :
    genTribSpinor r s t a b c 0 = ![⟨a, v₃⟩, ⟨-b, c⟩] := by
  rw [genTribSpinor_zero, hv]

private theorem gtn_zero_b0 (r s t a c v₃ : R)
    (hv : r * c + t * a = v₃) :
    genTribSpinor r s t a 0 c 0 = ![⟨a, v₃⟩, ⟨0, c⟩] := by
  simp [genTribSpinor_zero, hv]

/-- Generalized Tribonacci (usual) hyperbolic spinor sequence `η_n` with `(r, s, t) = (1, 1, 1)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 1). -/
def gtnUsual (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 1 1 1 a b c n

/-- Definitional expansion of `gtnUsual`. -/
theorem gtnUsual_def (a b c : R) (n : ℕ) :
    gtnUsual a b c n = genTribSpinor 1 1 1 a b c n := by rfl

/-- Recurrence `η_{n+3} = η_{n+2} + η_{n+1} + η_n` for `gtnUsual`. -/
theorem gtnUsual_add_three (a b c : R) (n : ℕ) :
    gtnUsual a b c (n + 3) =
      gtnUsual a b c (n + 2) + gtnUsual a b c (n + 1) + gtnUsual a b c n := by
  simpa [gtnUsual_def] using genTribSpinor_add_three (1 : R) 1 1 a b c n

/-- Recurrence `η_n = η_{n-1} + η_{n-2} + η_{n-3}` (`n ≥ 3`) for `gtnUsual`. -/
theorem gtnUsual_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnUsual a b c n =
      gtnUsual a b c (n - 1) + gtnUsual a b c (n - 2) + gtnUsual a b c (n - 3) := by
  simpa [gtnUsual_def] using genTribSpinor_recurrence_ge_three (1 : R) 1 1 a b c hn

/-- Generalized Padovan hyperbolic spinor sequence `δ_n` with `(r, s, t) = (0, 1, 1)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 2). -/
def gtnPadovan (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 0 1 1 a b c n

/-- Definitional expansion of `gtnPadovan`. -/
theorem gtnPadovan_def (a b c : R) (n : ℕ) :
    gtnPadovan a b c n = genTribSpinor 0 1 1 a b c n := by rfl

/-- Recurrence `δ_{n+3} = δ_{n+1} + δ_n` for `gtnPadovan`. -/
theorem gtnPadovan_add_three (a b c : R) (n : ℕ) :
    gtnPadovan a b c (n + 3) = gtnPadovan a b c (n + 1) + gtnPadovan a b c n := by
  simpa [gtnPadovan_def] using genTribSpinor_add_three (0 : R) 1 1 a b c n

/-- Recurrence `δ_n = δ_{n-2} + δ_{n-3}` (`n ≥ 3`) for `gtnPadovan`. -/
theorem gtnPadovan_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnPadovan a b c n = gtnPadovan a b c (n - 2) + gtnPadovan a b c (n - 3) := by
  simpa [gtnPadovan_def] using genTribSpinor_recurrence_ge_three (0 : R) 1 1 a b c hn

/-- Generalized Pell–Padovan hyperbolic spinor sequence `ε_n` with `(r, s, t) = (0, 2, 1)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 3). -/
def gtnPellPadovan (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 0 2 1 a b c n

/-- Definitional expansion of `gtnPellPadovan`. -/
theorem gtnPellPadovan_def (a b c : R) (n : ℕ) :
    gtnPellPadovan a b c n = genTribSpinor 0 2 1 a b c n := by rfl

/-- Recurrence `ε_{n+3} = 2 • ε_{n+1} + ε_n` for `gtnPellPadovan`. -/
theorem gtnPellPadovan_add_three (a b c : R) (n : ℕ) :
    gtnPellPadovan a b c (n + 3) = (2 : R) • gtnPellPadovan a b c (n + 1) +
      gtnPellPadovan a b c n := by
  simpa [gtnPellPadovan_def] using genTribSpinor_add_three (0 : R) 2 1 a b c n

/-- Recurrence `ε_n = 2 • ε_{n-2} + ε_{n-3}` (`n ≥ 3`) for `gtnPellPadovan`. -/
theorem gtnPellPadovan_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnPellPadovan a b c n = (2 : R) • gtnPellPadovan a b c (n - 2) +
      gtnPellPadovan a b c (n - 3) := by
  simpa [gtnPellPadovan_def] using genTribSpinor_recurrence_ge_three (0 : R) 2 1 a b c hn

/-- Generalized third-order Pell hyperbolic spinor sequence `♭_n` with `(r, s, t) = (2, 1, 1)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 4). -/
def gtnThirdPell (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 2 1 1 a b c n

/-- Definitional expansion of `gtnThirdPell`. -/
theorem gtnThirdPell_def (a b c : R) (n : ℕ) :
    gtnThirdPell a b c n = genTribSpinor 2 1 1 a b c n := by rfl

/-- Recurrence `♭_{n+3} = 2 • ♭_{n+2} + ♭_{n+1} + ♭_n` for `gtnThirdPell`. -/
theorem gtnThirdPell_add_three (a b c : R) (n : ℕ) :
    gtnThirdPell a b c (n + 3) =
      (2 : R) • gtnThirdPell a b c (n + 2) + gtnThirdPell a b c (n + 1) +
        gtnThirdPell a b c n := by
  simpa [gtnThirdPell_def] using genTribSpinor_add_three (2 : R) 1 1 a b c n

/-- Recurrence `♭_n = 2 • ♭_{n-1} + ♭_{n-2} + ♭_{n-3}` (`n ≥ 3`) for `gtnThirdPell`. -/
theorem gtnThirdPell_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnThirdPell a b c n =
      (2 : R) • gtnThirdPell a b c (n - 1) + gtnThirdPell a b c (n - 2) +
        gtnThirdPell a b c (n - 3) := by
  simpa [gtnThirdPell_def] using genTribSpinor_recurrence_ge_three (2 : R) 1 1 a b c hn

/-- Generalized third-order Jacobsthal hyperbolic spinor sequence `Ω_n` with
`(r, s, t) = (1, 1, 2)` (Table `\ref{somespecialcasesofgtntablenew2}`, row 5). -/
def gtnThirdJacobsthal (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 1 1 2 a b c n

/-- Definitional expansion of `gtnThirdJacobsthal`. -/
theorem gtnThirdJacobsthal_def (a b c : R) (n : ℕ) :
    gtnThirdJacobsthal a b c n = genTribSpinor 1 1 2 a b c n := by rfl

/-- Recurrence `Ω_{n+3} = Ω_{n+2} + Ω_{n+1} + 2 • Ω_n` for `gtnThirdJacobsthal`. -/
theorem gtnThirdJacobsthal_add_three (a b c : R) (n : ℕ) :
    gtnThirdJacobsthal a b c (n + 3) =
      gtnThirdJacobsthal a b c (n + 2) + gtnThirdJacobsthal a b c (n + 1) +
        (2 : R) • gtnThirdJacobsthal a b c n := by
  simpa [gtnThirdJacobsthal_def] using genTribSpinor_add_three (1 : R) 1 2 a b c n

/-- Recurrence `Ω_n = Ω_{n-1} + Ω_{n-2} + 2 • Ω_{n-3}` (`n ≥ 3`) for `gtnThirdJacobsthal`. -/
theorem gtnThirdJacobsthal_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnThirdJacobsthal a b c n =
      gtnThirdJacobsthal a b c (n - 1) + gtnThirdJacobsthal a b c (n - 2) +
        (2 : R) • gtnThirdJacobsthal a b c (n - 3) := by
  simpa [gtnThirdJacobsthal_def] using genTribSpinor_recurrence_ge_three (1 : R) 1 2 a b c hn

/-- Generalized Jacobsthal–Padovan hyperbolic spinor sequence `υ_n` with `(r, s, t) = (0, 1, 2)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 6). -/
def gtnJacobsthalPadovan (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 0 1 2 a b c n

/-- Definitional expansion of `gtnJacobsthalPadovan`. -/
theorem gtnJacobsthalPadovan_def (a b c : R) (n : ℕ) :
    gtnJacobsthalPadovan a b c n = genTribSpinor 0 1 2 a b c n := by rfl

/-- Recurrence `υ_{n+3} = υ_{n+1} + 2 • υ_n` for `gtnJacobsthalPadovan`. -/
theorem gtnJacobsthalPadovan_add_three (a b c : R) (n : ℕ) :
    gtnJacobsthalPadovan a b c (n + 3) =
      gtnJacobsthalPadovan a b c (n + 1) + (2 : R) • gtnJacobsthalPadovan a b c n := by
  simpa [gtnJacobsthalPadovan_def] using genTribSpinor_add_three (0 : R) 1 2 a b c n

/-- Recurrence `υ_n = υ_{n-2} + 2 • υ_{n-3}` (`n ≥ 3`) for `gtnJacobsthalPadovan`. -/
theorem gtnJacobsthalPadovan_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnJacobsthalPadovan a b c n =
      gtnJacobsthalPadovan a b c (n - 2) + (2 : R) • gtnJacobsthalPadovan a b c (n - 3) := by
  simpa [gtnJacobsthalPadovan_def] using genTribSpinor_recurrence_ge_three (0 : R) 1 2 a b c hn

/-- Generalized Narayana hyperbolic spinor sequence `Υ_n` with `(r, s, t) = (1, 0, 1)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 7). -/
def gtnNarayana (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 1 0 1 a b c n

/-- Definitional expansion of `gtnNarayana`. -/
theorem gtnNarayana_def (a b c : R) (n : ℕ) :
    gtnNarayana a b c n = genTribSpinor 1 0 1 a b c n := by rfl

/-- Recurrence `Υ_{n+3} = Υ_{n+2} + Υ_n` for `gtnNarayana`. -/
theorem gtnNarayana_add_three (a b c : R) (n : ℕ) :
    gtnNarayana a b c (n + 3) = gtnNarayana a b c (n + 2) + gtnNarayana a b c n := by
  simpa [gtnNarayana_def] using genTribSpinor_add_three (1 : R) 0 1 a b c n

/-- Recurrence `Υ_n = Υ_{n-1} + Υ_{n-3}` (`n ≥ 3`) for `gtnNarayana`. -/
theorem gtnNarayana_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnNarayana a b c n = gtnNarayana a b c (n - 1) + gtnNarayana a b c (n - 3) := by
  simpa [gtnNarayana_def] using genTribSpinor_recurrence_ge_three (1 : R) 0 1 a b c hn

/-- Generalized 3-primes hyperbolic spinor sequence `ϕ_n` with `(r, s, t) = (2, 3, 5)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 8). Note: the source table prints
`2 φ_{n-1}` instead of `2 ϕ_{n-1}` in row 8, and `3 κ_{n-1}` instead of `3 κ_{n-2}` in
Table `\ref{somespecialcasesofgtntablenew}`. -/
def gtnThreePrimes (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 2 3 5 a b c n

/-- Definitional expansion of `gtnThreePrimes`. -/
theorem gtnThreePrimes_def (a b c : R) (n : ℕ) :
    gtnThreePrimes a b c n = genTribSpinor 2 3 5 a b c n := by rfl

/-- Recurrence `ϕ_{n+3} = 2 • ϕ_{n+2} + 3 • ϕ_{n+1} + 5 • ϕ_n` for `gtnThreePrimes`. -/
theorem gtnThreePrimes_add_three (a b c : R) (n : ℕ) :
    gtnThreePrimes a b c (n + 3) =
      (2 : R) • gtnThreePrimes a b c (n + 2) + (3 : R) • gtnThreePrimes a b c (n + 1) +
        (5 : R) • gtnThreePrimes a b c n := by
  simpa [gtnThreePrimes_def] using genTribSpinor_add_three (2 : R) 3 5 a b c n

/-- Recurrence `ϕ_n = 2 • ϕ_{n-1} + 3 • ϕ_{n-2} + 5 • ϕ_{n-3}` (`n ≥ 3`) for `gtnThreePrimes`. -/
theorem gtnThreePrimes_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnThreePrimes a b c n =
      (2 : R) • gtnThreePrimes a b c (n - 1) + (3 : R) • gtnThreePrimes a b c (n - 2) +
        (5 : R) • gtnThreePrimes a b c (n - 3) := by
  simpa [gtnThreePrimes_def] using genTribSpinor_recurrence_ge_three (2 : R) 3 5 a b c hn

/-- Generalized reverse 3-primes hyperbolic spinor sequence `ν_n` with `(r, s, t) = (5, 3, 2)`
(Table `\ref{somespecialcasesofgtntablenew2}`, row 9). Note: the source table prints `τ_n` instead
of `ν_n` in the recurrence column of row 9, and `3 ∇_{n-1}` instead of `3 ∇_{n-2}` in
Table `\ref{somespecialcasesofgtntablenew}`. -/
def gtnRevThreePrimes (a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 5 3 2 a b c n

/-- Definitional expansion of `gtnRevThreePrimes`. -/
theorem gtnRevThreePrimes_def (a b c : R) (n : ℕ) :
    gtnRevThreePrimes a b c n = genTribSpinor 5 3 2 a b c n := by rfl

/-- Recurrence `ν_{n+3} = 5 • ν_{n+2} + 3 • ν_{n+1} + 2 • ν_n` for `gtnRevThreePrimes`. -/
theorem gtnRevThreePrimes_add_three (a b c : R) (n : ℕ) :
    gtnRevThreePrimes a b c (n + 3) =
      (5 : R) • gtnRevThreePrimes a b c (n + 2) + (3 : R) • gtnRevThreePrimes a b c (n + 1) +
        (2 : R) • gtnRevThreePrimes a b c n := by
  simpa [gtnRevThreePrimes_def] using genTribSpinor_add_three (5 : R) 3 2 a b c n

/-- Recurrence `ν_n = 5 • ν_{n-1} + 3 • ν_{n-2} + 2 • ν_{n-3}` (`n ≥ 3`) for
`gtnRevThreePrimes`. -/
theorem gtnRevThreePrimes_recurrence_ge_three (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    gtnRevThreePrimes a b c n =
      (5 : R) • gtnRevThreePrimes a b c (n - 1) + (3 : R) • gtnRevThreePrimes a b c (n - 2) +
        (2 : R) • gtnRevThreePrimes a b c (n - 3) := by
  simpa [gtnRevThreePrimes_def] using genTribSpinor_recurrence_ge_three (5 : R) 3 2 a b c hn

/-- Concrete `(a, b, c)` specializations `A_n, B_n, C_n, D_n, E_n, F_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:471–482`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = V_{n+2} + V_{n+1} + V_n`. -/
theorem gtnUsual_special_cases :
    (gtnUsual (R := R) 0 1 1 0 = ![⟨0, 2⟩, ⟨-1, 1⟩] ∧
      gtnUsual (R := R) 3 1 3 0 = ![⟨3, 7⟩, ⟨-1, 3⟩] ∧
      gtnUsual (R := R) 3 0 2 0 = ![⟨3, 5⟩, ⟨0, 2⟩] ∧
      gtnUsual (R := R) 1 1 1 0 = ![⟨1, 3⟩, ⟨-1, 1⟩] ∧
      gtnUsual (R := R) 4 4 10 0 = ![⟨4, 18⟩, ⟨-4, 10⟩] ∧
      gtnUsual (R := R) 4 2 0 0 = ![⟨4, 6⟩, ⟨-2, 0⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (1 : R) 1 1 a b c (n + 3) =
        genTribSeq 1 1 1 a b c (n + 2) + genTribSeq 1 1 1 a b c (n + 1) +
          genTribSeq 1 1 1 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (1 : R) 1 1 a b c n⟩
  simp only [gtnUsual_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `G_n, H_n, I_n, J_n, K_n, L_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:483–494`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = V_{n+1} + V_n`. -/
theorem gtnPadovan_special_cases :
    (gtnPadovan (R := R) 1 1 1 0 = ![⟨1, 2⟩, ⟨-1, 1⟩] ∧
      gtnPadovan (R := R) 3 0 2 0 = ![⟨3, 3⟩, ⟨0, 2⟩] ∧
      gtnPadovan (R := R) 1 0 1 0 = ![⟨1, 1⟩, ⟨0, 1⟩] ∧
      gtnPadovan (R := R) 0 0 1 0 = ![⟨0, 0⟩, ⟨0, 1⟩] ∧
      gtnPadovan (R := R) 3 1 3 0 = ![⟨3, 4⟩, ⟨-1, 3⟩] ∧
      gtnPadovan (R := R) 0 1 0 0 = ![⟨0, 1⟩, ⟨-1, 0⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (0 : R) 1 1 a b c (n + 3) =
        genTribSeq 0 1 1 a b c (n + 1) + genTribSeq 0 1 1 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (0 : R) 1 1 a b c n⟩
  simp only [gtnPadovan_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `M_n, N_n, O_n, P_n, R_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:495–504`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = 2 V_{n+1} + V_n`. -/
theorem gtnPellPadovan_special_cases :
    (gtnPellPadovan (R := R) 1 1 1 0 = ![⟨1, 3⟩, ⟨-1, 1⟩] ∧
      gtnPellPadovan (R := R) 3 0 2 0 = ![⟨3, 3⟩, ⟨0, 2⟩] ∧
      gtnPellPadovan (R := R) 1 0 2 0 = ![⟨1, 1⟩, ⟨0, 2⟩] ∧
      gtnPellPadovan (R := R) 3 0 4 0 = ![⟨3, 3⟩, ⟨0, 4⟩] ∧
      gtnPellPadovan (R := R) 0 1 0 0 = ![⟨0, 2⟩, ⟨-1, 0⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (0 : R) 2 1 a b c (n + 3) =
        2 * genTribSeq 0 2 1 a b c (n + 1) + genTribSeq 0 2 1 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (0 : R) 2 1 a b c n⟩
  simp only [gtnPellPadovan_def]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `S_n, U_n, V_n, W_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:505–512`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = 2 V_{n+2} + V_{n+1} + V_n`. -/
theorem gtnThirdPell_special_cases :
    (gtnThirdPell (R := R) 0 1 2 0 = ![⟨0, 5⟩, ⟨-1, 2⟩] ∧
      gtnThirdPell (R := R) 3 2 6 0 = ![⟨3, 17⟩, ⟨-2, 6⟩] ∧
      gtnThirdPell (R := R) 0 1 1 0 = ![⟨0, 3⟩, ⟨-1, 1⟩] ∧
      gtnThirdPell (R := R) 3 0 2 0 = ![⟨3, 7⟩, ⟨0, 2⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (2 : R) 1 1 a b c (n + 3) =
        2 * genTribSeq 2 1 1 a b c (n + 2) + genTribSeq 2 1 1 a b c (n + 1) +
          genTribSeq 2 1 1 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (2 : R) 1 1 a b c n⟩
  simp only [gtnThirdPell_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `X_n, Y_n, Z_n, Γ_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:513–520`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = V_{n+2} + V_{n+1} + 2 V_n`. -/
theorem gtnThirdJacobsthal_special_cases :
    (gtnThirdJacobsthal (R := R) 0 1 1 0 = ![⟨0, 2⟩, ⟨-1, 1⟩] ∧
      gtnThirdJacobsthal (R := R) 2 1 5 0 = ![⟨2, 10⟩, ⟨-1, 5⟩] ∧
      gtnThirdJacobsthal (R := R) 3 1 3 0 = ![⟨3, 10⟩, ⟨-1, 3⟩] ∧
      gtnThirdJacobsthal (R := R) 3 0 2 0 = ![⟨3, 8⟩, ⟨0, 2⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (1 : R) 1 2 a b c (n + 3) =
        genTribSeq 1 1 2 a b c (n + 2) + genTribSeq 1 1 2 a b c (n + 1) +
          2 * genTribSeq 1 1 2 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (1 : R) 1 2 a b c n⟩
  simp only [gtnThirdJacobsthal_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `χ_n, Δ_n, ω_n, Ω_n` in Table
`\ref{somespecialcasesofgtn}` (`main.tex:521–528`): explicit initial spinors `φ₀` and the
scalar recurrence `V_{n+3} = V_{n+1} + 2 V_n`. -/
theorem gtnJacobsthalPadovan_special_cases :
    (gtnJacobsthalPadovan (R := R) 1 1 1 0 = ![⟨1, 3⟩, ⟨-1, 1⟩] ∧
      gtnJacobsthalPadovan (R := R) 3 0 2 0 = ![⟨3, 6⟩, ⟨0, 2⟩] ∧
      gtnJacobsthalPadovan (R := R) 0 1 0 0 = ![⟨0, 1⟩, ⟨-1, 0⟩] ∧
      gtnJacobsthalPadovan (R := R) 3 1 3 0 = ![⟨3, 7⟩, ⟨-1, 3⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (0 : R) 1 2 a b c (n + 3) =
        genTribSeq 0 1 2 a b c (n + 1) + 2 * genTribSeq 0 1 2 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (0 : R) 1 2 a b c n⟩
  simp only [gtnJacobsthalPadovan_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `ϑ_n, τ_n, ρ_n` in Table `\ref{somespecialcasesofgtn}`
(`main.tex:529–534`): explicit initial spinors `φ₀` and the scalar recurrence
`V_{n+3} = V_{n+2} + V_n`. -/
theorem gtnNarayana_special_cases :
    (gtnNarayana (R := R) 0 1 1 0 = ![⟨0, 1⟩, ⟨-1, 1⟩] ∧
      gtnNarayana (R := R) 3 1 1 0 = ![⟨3, 4⟩, ⟨-1, 1⟩] ∧
      gtnNarayana (R := R) 3 0 2 0 = ![⟨3, 5⟩, ⟨0, 2⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (1 : R) 0 1 a b c (n + 3) =
        genTribSeq 1 0 1 a b c (n + 2) + genTribSeq 1 0 1 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (1 : R) 0 1 a b c n⟩
  simp only [gtnNarayana_def]; refine ⟨?_, ?_, ?_⟩ <;>
    first | exact gtn_zero_b0 _ _ _ _ _ _ (by ring) | exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `κ_n, θ_n, γ_n` in Table `\ref{somespecialcasesofgtn}`
(`main.tex:535–540`): explicit initial spinors `φ₀` and the scalar recurrence
`V_{n+3} = 2 V_{n+2} + 3 V_{n+1} + 5 V_n`. -/
theorem gtnThreePrimes_special_cases :
    (gtnThreePrimes (R := R) 0 1 2 0 = ![⟨0, 7⟩, ⟨-1, 2⟩] ∧
      gtnThreePrimes (R := R) 3 2 10 0 = ![⟨3, 41⟩, ⟨-2, 10⟩] ∧
      gtnThreePrimes (R := R) 0 1 1 0 = ![⟨0, 5⟩, ⟨-1, 1⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (2 : R) 3 5 a b c (n + 3) =
        2 * genTribSeq 2 3 5 a b c (n + 2) + 3 * genTribSeq 2 3 5 a b c (n + 1) +
          5 * genTribSeq 2 3 5 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (2 : R) 3 5 a b c n⟩
  simp only [gtnThreePrimes_def]; refine ⟨?_, ?_, ?_⟩ <;> exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

/-- Concrete `(a, b, c)` specializations `∇_n, Λ_n, ϕ_n` in Table `\ref{somespecialcasesofgtn}`
(`main.tex:541–546`): explicit initial spinors `φ₀` and the scalar recurrence
`V_{n+3} = 5 V_{n+2} + 3 V_{n+1} + 2 V_n`. -/
theorem gtnRevThreePrimes_special_cases :
    (gtnRevThreePrimes (R := R) 0 1 5 0 = ![⟨0, 28⟩, ⟨-1, 5⟩] ∧
      gtnRevThreePrimes (R := R) 3 5 31 0 = ![⟨3, 176⟩, ⟨-5, 31⟩] ∧
      gtnRevThreePrimes (R := R) 0 1 4 0 = ![⟨0, 23⟩, ⟨-1, 4⟩]) ∧
    (∀ a b c : R, ∀ n : ℕ,
      genTribSeq (5 : R) 3 2 a b c (n + 3) =
        5 * genTribSeq 5 3 2 a b c (n + 2) + 3 * genTribSeq 5 3 2 a b c (n + 1) +
          2 * genTribSeq 5 3 2 a b c n) := by
  refine ⟨?_, fun a b c n ↦ by simpa using genTribSeq_add_three (5 : R) 3 2 a b c n⟩
  simp only [gtnRevThreePrimes_def]
  refine ⟨?_, ?_, ?_⟩ <;> exact gtn_zero_eq _ _ _ _ _ _ _ (by ring)

end SpecialFamilies

end Papers.arxiv_2405_13184
