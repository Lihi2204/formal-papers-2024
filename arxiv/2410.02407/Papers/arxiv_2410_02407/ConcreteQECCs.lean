module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.GeneralQECC

/-!
# Concrete Error-Correcting SDPI Codes `C₂` and `C₃`

Formalization of the valid concrete error-correcting SDPI codes from Section V.B of Uy and
Gangloff (`arXiv:2410.02407v1`) under standard Lean axioms:

- `codeC2` (`d = 5`, `N = 16`, `ms.tex:504–508`): exact verbatim `dpiVec` linear combination
  matching `generalQECC 5`, together with multinomial weights `8008` and `63063000` and proofs
  of `IsQuditCode`, `IsDPI`, `IsSparse`, `IsSDPI`, `QF1`, `QF2`, `QF3`, and `IsQECC`.
- `codeC3` (`d = 7`, `N = 36`, `ms.tex:509–514`): exact verbatim `dpiVec` linear combination
  matching `generalQECC 7`, together with multinomial weights `30260340` and
  `2670177736637149247308800` and proofs of `IsQuditCode`, `IsDPI`, `IsSparse`, `IsSDPI`,
  `QF1`, `QF2`, `QF3`, and `IsQECC`.

## Source correspondence

- `ms.tex:504–508`: `codeC2`, `codeC2_logicalKet_zero`, `codeC2_isSDPI`, `codeC2_isQECC`.
- `ms.tex:509–514`: `codeC3`, `codeC3_logicalKet_zero`, `codeC3_isSDPI`, `codeC3_isQECC`.

## Formalization Notes

- None for `C₂` and `C₃`: both match the repaired `generalQECC` construction at `d = 5` and
  `d = 7`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Private multinomial and real-square helpers -/

private theorem prod_zmod5 {α : Type*} [CommMonoid α] (f : ZMod 5 → α) :
    ∏ ξ : ZMod 5, f ξ = f 0 * f 1 * f 2 * f 3 * f 4 := by
  rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

private theorem prod_zmod7_c3 {α : Type*} [CommMonoid α] (f : ZMod 7 → α) :
    ∏ ξ : ZMod 7, f ξ = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by
  rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

private theorem eq_of_nonneg_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : x ^ 2 = y ^ 2) : x = y := by
  have h : (x - y) * (x + y) = 0 := by linarith
  rcases mul_eq_zero.mp h with hsub | hadd
  · linarith
  · linarith

/-! ### Section 2: Concrete 5-level qudit code `C₂` (`d = 5`, `N = 16`) -/

/-- Weight vector `(16, 0, 0, 0, 0)` for `C₂` (`ms.tex:506`). -/
def weightC2_16_0 : WeightVec 5 16 := generalVecA 5

@[simp]
theorem weightC2_16_0_apply (ξ : ZMod 5) :
    weightC2_16_0.1 ξ = if ξ = 0 then 16 else 0 := by
  simp [weightC2_16_0]

/-- Weight vector `(6, 10, 0, 0, 0)` for `C₂` (`ms.tex:506`). -/
def weightC2_6_10 : WeightVec 5 16 := generalVecB 5 (by omega)

@[simp]
theorem weightC2_6_10_apply (ξ : ZMod 5) :
    weightC2_6_10.1 ξ = if ξ = 0 then 6 else if ξ = 1 then 10 else 0 := by
  simp [weightC2_6_10]

/-- Weight vector `(0, 4, 4, 4, 4)` for `C₂` (`ms.tex:507`). -/
def weightC2_0_4 : WeightVec 5 16 := generalVecC 5

@[simp]
theorem weightC2_0_4_apply (ξ : ZMod 5) :
    weightC2_0_4.1 ξ = if ξ = 0 then 0 else 4 := by
  simp [weightC2_0_4]

/-- Exact multinomial coefficient `16! / (6! 10!) = 8008` for `(6, 10, 0, 0, 0)`. -/
theorem multinomial_weightC2_6_10 :
    Nat.multinomial Finset.univ weightC2_6_10.1 = 8008 := by
  have hspec := Nat.multinomial_spec Finset.univ weightC2_6_10.1
  rw [weightC2_6_10.2, prod_zmod5] at hspec
  simp only [weightC2_6_10_apply] at hspec
  have h01 : (1 : ZMod 5) ≠ 0 := by decide
  have h02 : (2 : ZMod 5) ≠ 0 := by decide
  have h12 : (2 : ZMod 5) ≠ 1 := by decide
  have h03 : (3 : ZMod 5) ≠ 0 := by decide
  have h13 : (3 : ZMod 5) ≠ 1 := by decide
  have h04 : (4 : ZMod 5) ≠ 0 := by decide
  have h14 : (4 : ZMod 5) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h12, h03, h13, h04, h14] at hspec
  have hfac : Nat.factorial 16 =
      Nat.factorial 6 * Nat.factorial 10 * Nat.factorial 0 * Nat.factorial 0 *
        Nat.factorial 0 * 8008 := by
    norm_num [Nat.factorial]
  rw [hfac] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) hspec

/-- Exact multinomial coefficient `16! / (4!)⁴ = 63063000` for `(0, 4, 4, 4, 4)`. -/
theorem multinomial_weightC2_0_4 :
    Nat.multinomial Finset.univ weightC2_0_4.1 = 63063000 := by
  have hspec := Nat.multinomial_spec Finset.univ weightC2_0_4.1
  rw [weightC2_0_4.2, prod_zmod5] at hspec
  simp only [weightC2_0_4_apply] at hspec
  have h01 : (1 : ZMod 5) ≠ 0 := by decide
  have h02 : (2 : ZMod 5) ≠ 0 := by decide
  have h03 : (3 : ZMod 5) ≠ 0 := by decide
  have h04 : (4 : ZMod 5) ≠ 0 := by decide
  simp only [↓reduceIte, h01, h02, h03, h04] at hspec
  have hfac : Nat.factorial 16 =
      Nat.factorial 0 * Nat.factorial 4 * Nat.factorial 4 * Nat.factorial 4 *
        Nat.factorial 4 * 63063000 := by
    norm_num [Nat.factorial]
  rw [hfac] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) hspec

/-- Concrete 5-level qudit code `C₂ : QuditSpace 5 →ₗᵢ[ℂ] symSpace 5 16` (`ms.tex:504–508`). -/
noncomputable def codeC2 : QuditSpace 5 →ₗᵢ[ℂ] symSpace 5 16 :=
  generalQECC 5 (by decide) (by omega)

/-- Exact logical `|0̄⟩` codeword formula for `codeC2` matching `ms.tex:506–508`. -/
theorem codeC2_logicalKet_zero :
    codeC2 (logicalKet 0) =
      ((1 / (5 * Real.sqrt 5) : ℝ) : ℂ) • dpiVec weightC2_16_0 +
        (((1 / 5 : ℝ) * Real.sqrt (2 / 5005) : ℝ) : ℂ) • dpiVec weightC2_6_10 +
        ((1 / (175 * Real.sqrt 4290) : ℝ) : ℂ) • dpiVec weightC2_0_4 := by
  rw [codeC2, generalQECC_apply_zero, generalKetZero_def]
  have hA : generalCoeffA 5 = 1 / (5 * Real.sqrt 5) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffA_pos (by omega)).le (by positivity) ?_
    rw [generalCoeffA_sq (by omega), div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hB : generalCoeffB 5 (by omega) = (1 / 5 : ℝ) * Real.sqrt (2 / 5005) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffB_pos 5 (by omega)).le (by positivity) ?_
    have hmul := multinomial_mul_generalCoeffB_sq 5 (by omega)
    change (Nat.multinomial Finset.univ weightC2_6_10.1 : ℝ) *
        generalCoeffB 5 (by omega) ^ 2 = _ at hmul
    rw [multinomial_weightC2_6_10] at hmul
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hC : generalCoeffC 5 (by omega) = 1 / (175 * Real.sqrt 4290) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffC_pos 5 (by omega)).le (by positivity) ?_
    have hmul := multinomial_mul_generalCoeffC_sq 5 (by omega)
    change (Nat.multinomial Finset.univ weightC2_0_4.1 : ℝ) *
        generalCoeffC 5 (by omega) ^ 2 = _ at hmul
    rw [multinomial_weightC2_0_4] at hmul
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  rw [hA, hB, hC]
  rfl

/-- `codeC2` is a Heisenberg–Weyl covariant qudit code. -/
theorem codeC2_isQuditCode : IsQuditCode codeC2 :=
  generalQECC_isQuditCode 5 (by decide) (by omega)

/-- `codeC2` is doubly permutation-invariant (`IsDPI`). -/
theorem codeC2_isDPI : IsDPI codeC2 :=
  generalQECC_isDPI 5 (by decide) (by omega)

/-- `codeC2` is sparse (`IsSparse`). -/
theorem codeC2_isSparse : IsSparse codeC2 :=
  generalQECC_isSparse 5 (by decide) (by omega)

/-- `codeC2` is sparse and doubly permutation-invariant (`IsSDPI`). -/
theorem codeC2_isSDPI : IsSDPI codeC2 :=
  generalQECC_isSDPI 5 (by decide) (by omega)

/-- `codeC2` satisfies `(QF1)`. -/
theorem codeC2_qf1 : QF1 codeC2 :=
  generalQECC_qf1 5 (by decide) (by omega)

/-- `codeC2` satisfies `(QF2)`. -/
theorem codeC2_qf2 : QF2 codeC2 :=
  generalQECC_qf2 5 (by decide) (by omega)

/-- `codeC2` satisfies `(QF3)`. -/
theorem codeC2_qf3 : QF3 codeC2 :=
  generalQECC_qf3 5 (by decide) (by omega)

/-- `codeC2` is a quantum error-correcting code (`IsQECC`). -/
theorem codeC2_isQECC : IsQECC codeC2 :=
  generalQECC_isQECC 5 (by decide) (by omega)

/-! ### Section 3: Concrete 7-level qudit code `C₃` (`d = 7`, `N = 36`) -/

/-- Weight vector `(36, 0, 0, 0, 0, 0, 0)` for `C₃` (`ms.tex:511`). -/
def weightC3_36_0 : WeightVec 7 36 := generalVecA 7

@[simp]
theorem weightC3_36_0_apply (ξ : ZMod 7) :
    weightC3_36_0.1 ξ = if ξ = 0 then 36 else 0 := by
  simp [weightC3_36_0]

/-- Weight vector `(8, 28, 0, 0, 0, 0, 0)` for `C₃` (`ms.tex:512`). -/
def weightC3_8_28 : WeightVec 7 36 := generalVecB 7 (by omega)

@[simp]
theorem weightC3_8_28_apply (ξ : ZMod 7) :
    weightC3_8_28.1 ξ = if ξ = 0 then 8 else if ξ = 1 then 28 else 0 := by
  simp [weightC3_8_28]

/-- Weight vector `(0, 6, 6, 6, 6, 6, 6)` for `C₃` (`ms.tex:513`). -/
def weightC3_0_6 : WeightVec 7 36 := generalVecC 7

@[simp]
theorem weightC3_0_6_apply (ξ : ZMod 7) :
    weightC3_0_6.1 ξ = if ξ = 0 then 0 else 6 := by
  simp [weightC3_0_6]

/-- Exact multinomial coefficient `36! / (8! 28!) = 30260340` for `(8, 28, 0, …, 0)`. -/
theorem multinomial_weightC3_8_28 :
    Nat.multinomial Finset.univ weightC3_8_28.1 = 30260340 := by
  have hspec := Nat.multinomial_spec Finset.univ weightC3_8_28.1
  rw [weightC3_8_28.2, prod_zmod7_c3] at hspec
  simp only [weightC3_8_28_apply] at hspec
  have h01 : (1 : ZMod 7) ≠ 0 := by decide
  have h02 : (2 : ZMod 7) ≠ 0 := by decide
  have h12 : (2 : ZMod 7) ≠ 1 := by decide
  have h03 : (3 : ZMod 7) ≠ 0 := by decide
  have h13 : (3 : ZMod 7) ≠ 1 := by decide
  have h04 : (4 : ZMod 7) ≠ 0 := by decide
  have h14 : (4 : ZMod 7) ≠ 1 := by decide
  have h05 : (5 : ZMod 7) ≠ 0 := by decide
  have h15 : (5 : ZMod 7) ≠ 1 := by decide
  have h06 : (6 : ZMod 7) ≠ 0 := by decide
  have h16 : (6 : ZMod 7) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h12, h03, h13, h04, h14, h05, h15, h06, h16] at hspec
  have hfac : Nat.factorial 36 =
      Nat.factorial 8 * Nat.factorial 28 * Nat.factorial 0 * Nat.factorial 0 *
        Nat.factorial 0 * Nat.factorial 0 * Nat.factorial 0 * 30260340 := by
    norm_num [Nat.factorial]
  rw [hfac] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) hspec

/-- Exact multinomial coefficient `36! / (6!)⁶ = 2670177736637149247308800` for
`(0, 6, 6, 6, 6, 6, 6)`. -/
theorem multinomial_weightC3_0_6 :
    Nat.multinomial Finset.univ weightC3_0_6.1 = 2670177736637149247308800 := by
  have hspec := Nat.multinomial_spec Finset.univ weightC3_0_6.1
  rw [weightC3_0_6.2, prod_zmod7_c3] at hspec
  simp only [weightC3_0_6_apply] at hspec
  have h01 : (1 : ZMod 7) ≠ 0 := by decide
  have h02 : (2 : ZMod 7) ≠ 0 := by decide
  have h03 : (3 : ZMod 7) ≠ 0 := by decide
  have h04 : (4 : ZMod 7) ≠ 0 := by decide
  have h05 : (5 : ZMod 7) ≠ 0 := by decide
  have h06 : (6 : ZMod 7) ≠ 0 := by decide
  simp only [↓reduceIte, h01, h02, h03, h04, h05, h06] at hspec
  have hfac : Nat.factorial 36 =
      Nat.factorial 0 * Nat.factorial 6 * Nat.factorial 6 * Nat.factorial 6 *
        Nat.factorial 6 * Nat.factorial 6 * Nat.factorial 6 * 2670177736637149247308800 := by
    norm_num [Nat.factorial]
  rw [hfac] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) hspec

/-- Concrete 7-level qudit code `C₃ : QuditSpace 7 →ₗᵢ[ℂ] symSpace 7 36` (`ms.tex:509–514`). -/
noncomputable def codeC3 : QuditSpace 7 →ₗᵢ[ℂ] symSpace 7 36 :=
  generalQECC 7 (by decide) (by omega)

/-- Exact logical `|0̄⟩` codeword formula for `codeC3` matching `ms.tex:511–513`. -/
theorem codeC3_logicalKet_zero :
    codeC3 (logicalKet 0) =
      (((1 / 7 : ℝ) * Real.sqrt (13 / 7) : ℝ) : ℂ) • dpiVec weightC3_36_0 +
        (((1 / 14 : ℝ) * Real.sqrt (3 / 5883955) : ℝ) : ℂ) • dpiVec weightC3_8_28 +
        ((1 / (300179880 * Real.sqrt 60500902) : ℝ) : ℂ) • dpiVec weightC3_0_6 := by
  rw [codeC3, generalQECC_apply_zero, generalKetZero_def]
  have hA : generalCoeffA 7 = (1 / 7 : ℝ) * Real.sqrt (13 / 7) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffA_pos (by omega)).le (by positivity) ?_
    rw [generalCoeffA_sq (by omega), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hB : generalCoeffB 7 (by omega) = (1 / 14 : ℝ) * Real.sqrt (3 / 5883955) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffB_pos 7 (by omega)).le (by positivity) ?_
    have hmul := multinomial_mul_generalCoeffB_sq 7 (by omega)
    change (Nat.multinomial Finset.univ weightC3_8_28.1 : ℝ) *
        generalCoeffB 7 (by omega) ^ 2 = _ at hmul
    rw [multinomial_weightC3_8_28] at hmul
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hC : generalCoeffC 7 (by omega) = 1 / (300179880 * Real.sqrt 60500902) := by
    refine eq_of_nonneg_of_sq_eq (generalCoeffC_pos 7 (by omega)).le (by positivity) ?_
    have hmul := multinomial_mul_generalCoeffC_sq 7 (by omega)
    change (Nat.multinomial Finset.univ weightC3_0_6.1 : ℝ) *
        generalCoeffC 7 (by omega) ^ 2 = _ at hmul
    rw [multinomial_weightC3_0_6] at hmul
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  rw [hA, hB, hC]
  rfl

/-- `codeC3` is a Heisenberg–Weyl covariant qudit code. -/
theorem codeC3_isQuditCode : IsQuditCode codeC3 :=
  generalQECC_isQuditCode 7 (by decide) (by omega)

/-- `codeC3` is doubly permutation-invariant (`IsDPI`). -/
theorem codeC3_isDPI : IsDPI codeC3 :=
  generalQECC_isDPI 7 (by decide) (by omega)

/-- `codeC3` is sparse (`IsSparse`). -/
theorem codeC3_isSparse : IsSparse codeC3 :=
  generalQECC_isSparse 7 (by decide) (by omega)

/-- `codeC3` is sparse and doubly permutation-invariant (`IsSDPI`). -/
theorem codeC3_isSDPI : IsSDPI codeC3 :=
  generalQECC_isSDPI 7 (by decide) (by omega)

/-- `codeC3` satisfies `(QF1)`. -/
theorem codeC3_qf1 : QF1 codeC3 :=
  generalQECC_qf1 7 (by decide) (by omega)

/-- `codeC3` satisfies `(QF2)`. -/
theorem codeC3_qf2 : QF2 codeC3 :=
  generalQECC_qf2 7 (by decide) (by omega)

/-- `codeC3` satisfies `(QF3)`. -/
theorem codeC3_qf3 : QF3 codeC3 :=
  generalQECC_qf3 7 (by decide) (by omega)

/-- `codeC3` is a quantum error-correcting code (`IsQECC`). -/
theorem codeC3_isQECC : IsQECC codeC3 :=
  generalQECC_isQECC 7 (by decide) (by omega)

end Papers.arxiv_2410_02407
