module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuo Li,
"On the Orthogonality of Generalized Pattern Sequences", arXiv:2406.16411 (v1),
https://arxiv.org/abs/2406.16411v1 (EPTCS 403, 2024, pp. 139-144, doi:10.4204/EPTCS.403.29).
Original paper copyright (c) 2024 Shuo Li, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2406_16411.DeBruijnSpectral
public import Papers.arxiv_2406_16411.Substitution

/-!
# Matrix Criterion and Spectral Zero-Mean Characterization (`arXiv:2406.16411`)

Associates to each finite weighted word set `S : List (Fin b) →₀ ℝ` its phase words `V_s`,
phase-weighted de Bruijn transition matrix `patternMatrix b m S` (`M_{b,m,S}`), and `b`-adic
block-sum column vectors `patternBlockVec b m S t` (`A_{b,m,S}(t)`). Establishes the linear
recurrence `A_{b,m,S}(t + 1) = M_{b,m,S} A_{b,m,S}(t)`, proves the sharp necessary and sufficient
spectral/algebraic criterion for the zero-mean property `(⋆)`, constructs a counterexample
satisfying all standing assumptions to the literal base-exponent condition `M^{b - 1} A(0) = 0`,
and formalizes the worked base-`3` and base-`2` examples together with a nonzero-mean benchmark.

## Main declarations

- **Associated phase words, phase vectors, and transition matrix**:
  `GeneralizedPatternSequence.constOneWord`,
  `GeneralizedPatternSequence.associatedPhaseWord`,
  `GeneralizedPatternSequence.length_associatedPhaseWord`,
  `GeneralizedPatternSequence.associatedPhaseWord_eq_windowFun`,
  `GeneralizedPatternSequence.patternPhaseVec`,
  `GeneralizedPatternSequence.getElem_associatedPhaseWord`,
  `GeneralizedPatternSequence.patternPhaseVec_zero`,
  `GeneralizedPatternSequence.norm_patternPhaseVec`,
  `GeneralizedPatternSequence.patternPhaseVec_eq_windowPhase`,
  `GeneralizedPatternSequence.patternMatrix`,
  `GeneralizedPatternSequence.patternMatrix_apply`,
  `GeneralizedPatternSequence.patternMatrix_apply_coord`,
  `GeneralizedPatternSequence.patternMatrix_apply_eq_zero_of_ne`.
- **Block-sum column vector and matrix recurrence**:
  `GeneralizedPatternSequence.patternBlockVec`,
  `GeneralizedPatternSequence.patternBlockVec_zero_apply`,
  `GeneralizedPatternSequence.patternBlockVec_succ`,
  `GeneralizedPatternSequence.patternBlockVec_eq_pow_mulVec`.
- **Spectral zero-mean criterion and periodicity**:
  `GeneralizedPatternSequence.not_hasZeroMeanProperty_zero`,
  `GeneralizedPatternSequence.hasEigenvalue_patternMatrix_iff`,
  `GeneralizedPatternSequence.patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue`,
  `GeneralizedPatternSequence.patternSeq_periodic_of_hasEigenvalue`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_of_not_hasEigenvalue`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff_of_hasEigenvalue`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_of_le`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_maxWordLen`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_pred_base_of_le`.
- **Counterexample to the literal `b - 1` exponent bound**:
  `GeneralizedPatternSequence.errataSet`,
  `GeneralizedPatternSequence.isProperWeightedSet_errataSet`,
  `GeneralizedPatternSequence.maxWordLen_errataSet`,
  `GeneralizedPatternSequence.hasEigenvalue_two_errataSet`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_errataSet`,
  `GeneralizedPatternSequence.pow_base_pred_mulVec_errataSet_ne_zero`,
  `GeneralizedPatternSequence.not_iff_pow_base_pred_errataSet`.
- **Worked examples and negative benchmark**:
  `GeneralizedPatternSequence.example2SetU`,
  `GeneralizedPatternSequence.maxWordLen_example2SetU`,
  `GeneralizedPatternSequence.patternMatrix_example2SetU`,
  `GeneralizedPatternSequence.hasEigenvalue_two_example2SetU`,
  `GeneralizedPatternSequence.patternSeq_example2SetU`,
  `GeneralizedPatternSequence.patternBlockVec_zero_example2SetU`,
  `GeneralizedPatternSequence.patternMatrix_mulVec_zero_example2SetU`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_example2SetU`,
  `GeneralizedPatternSequence.example1SetS`,
  `GeneralizedPatternSequence.example1SetS1`,
  `GeneralizedPatternSequence.example1SetS2`,
  `GeneralizedPatternSequence.maxWordLen_example1SetS`,
  `GeneralizedPatternSequence.firstDigitPart_example1SetS_one`,
  `GeneralizedPatternSequence.firstDigitPart_example1SetS_two`,
  `GeneralizedPatternSequence.not_hasEigenvalue_three_example1SetS`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_example1SetS`,
  `GeneralizedPatternSequence.not_hasZeroMeanProperty_two_two_double_one`.

## Source correspondence

All references are to `blockcounting.tex` (`arXiv:2406.16411v1`),
Section 3:
- Matrix construction (lines 185–194): `constOneWord`, `associatedPhaseWord`, `patternPhaseVec`,
  `getElem_associatedPhaseWord`, `patternMatrix`, `patternMatrix_apply_coord`.
- Theorem 4 (`\label{thm:matr}`, lines 196–202): `patternBlockVec`, `patternBlockVec_zero_apply`,
  `patternBlockVec_succ`, and `patternBlockVec_eq_pow_mulVec` (generalizing to arbitrary `m : ℕ`
  with explicit `S ≠ 0` so `maxWordLen S ≥ 1`).
- Theorem 5 (`\label{thm:sum}`, lines 206–212): `hasEigenvalue_patternMatrix_iff`,
  `patternSeq_periodic_of_hasEigenvalue`, `hasZeroMeanProperty_iff` (sharp repaired exponent
  `maxWordLen S - 1`), `hasZeroMeanProperty_iff_pow_maxWordLen`, and
  `hasZeroMeanProperty_iff_pow_pred_base_of_le` (recovering `b - 1` whenever `maxWordLen S ≤ b`).
- Example 6 (lines 215–284): `example1SetS`, `example1SetS1`, `example1SetS2`,
  `firstDigitPart_example1SetS_one`, `firstDigitPart_example1SetS_two`,
  `not_hasEigenvalue_three_example1SetS`, `hasZeroMeanProperty_example1SetS`.
- Example 7 (lines 287–306): `example2SetU`, `patternMatrix_example2SetU`,
  `hasEigenvalue_two_example2SetU`, `patternSeq_example2SetU`,
  `patternBlockVec_zero_example2SetU`, `patternMatrix_mulVec_zero_example2SetU`,
  `hasZeroMeanProperty_example2SetU`.

## Formalization Notes

- In `arXiv:2406.16411v1`, Section 3, Theorem 5 (`\label{thm:sum}`, line 210), condition (2) is
  stated with exponent `b - 1` (`M_{b,m,S}^{b - 1} A_{b,m,S}(0) = 0`), whereas the period length
  is `b ^ (l - 1)` for `l = maxWordLen S`, requiring exponent `l - 1` (or any `k ≥ l - 1`). When
  `l ≤ b`, the literal exponent `b - 1` agrees with `l - 1`
  (`hasZeroMeanProperty_iff_pow_pred_base_of_le`), but for `l > b` it can fail even when all
  standing assumptions hold: `errataSet` (`b = m = 2`, `l = 3`) satisfies `IsProperWeightedSet`,
  `HasZeroMeanProperty 2 2 errataSet`, and `HasEigenvalue ... 2`, yet
  `(patternMatrix 2 2 errataSet ^ (2 - 1)) *ᵥ patternBlockVec 2 2 errataSet 0 ≠ 0`
  (`not_iff_pow_base_pred_errataSet`).
- In Example 6 (`arXiv:2406.16411v1`, lines 216, 223–279), the domain is printed as `{0, 1}*`
  rather than `{0, 1, 2}*`, the denominator `m = 3` is printed as `q`, and intermediate display
  entries of `φ_{3,3,S₁}` and `M_{3,3,S}` contain transcription slips (`1 + 2 = 3 ≡ 0 (mod 3)`
  gives phase `1` on the middle third of `φ_{3,3,S₁}`, and the first two thirds of `φ_{3,3,S₂}`
  have phase `1`). The spectral and zero-mean conclusions of Example 6 remain valid and are proved
  in `not_hasEigenvalue_three_example1SetS` and `hasZeroMeanProperty_example1SetS`.
- In Theorem 4 and Theorem 5 (`arXiv:2406.16411v1`, lines 188–201), `S ≠ 0` is tacitly needed so
  that `l = maxWordLen S ≥ 1` and `b ^ (l - 1)` is well-defined; the `S = 0` case is handled
  separately in `not_hasZeroMeanProperty_zero`.
-/

@[expose] public section

open scoped Matrix
open Filter

namespace GeneralizedPatternSequence

/-! ### 1. Associated Phase Words, Phase Vectors, and Transition Matrix -/

section MatrixDefs

/-- Constant list of `len` copies of `1 : ℂ`. -/
def constOneWord (len : ℕ) : List ℂ :=
  List.replicate len 1

/-- Unfolding formula for `constOneWord`. -/
theorem constOneWord_def (len : ℕ) : constOneWord len = List.replicate len 1 := rfl

/-- The length of `constOneWord len` is `len`. -/
@[simp, grind =]
theorem length_constOneWord (len : ℕ) : (constOneWord len).length = len := by
  simp [constOneWord_def]

/-- Every entry of `constOneWord len` equals `1`. -/
@[simp, grind =]
theorem getElem_constOneWord {len i : ℕ} (hi : i < (constOneWord len).length) :
    (constOneWord len)[i] = 1 := by
  simp [constOneWord_def]

/-- Associated phase word `V_s` of length `b ^ maxWordLen S`: constant `1` for `s = 0` and
`windowFun b m (firstDigitPart b S s) (constOneWord (b ^ maxWordLen S))` for nonzero `s`. -/
noncomputable def associatedPhaseWord (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b) : List ℂ :=
  if s.1 = 0 then constOneWord (b ^ maxWordLen S)
  else windowFun b m (firstDigitPart b S s) (constOneWord (b ^ maxWordLen S))

/-- Unfolding formula for `associatedPhaseWord`. -/
theorem associatedPhaseWord_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b) :
    associatedPhaseWord b m S s =
      if s.1 = 0 then constOneWord (b ^ maxWordLen S)
      else windowFun b m (firstDigitPart b S s) (constOneWord (b ^ maxWordLen S)) := rfl

/-- Every associated phase word `associatedPhaseWord b m S s` has length `b ^ maxWordLen S`. -/
@[simp, grind =]
theorem length_associatedPhaseWord (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b) :
    (associatedPhaseWord b m S s).length = b ^ maxWordLen S := by
  rw [associatedPhaseWord_def]
  split_ifs <;> simp

/-- For a valid weighted set `S`, `associatedPhaseWord b m S s` agrees uniformly with
`windowFun b m (firstDigitPart b S s)` applied to `constOneWord (b ^ maxWordLen S)`. -/
theorem associatedPhaseWord_eq_windowFun {b : ℕ} (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (s : Fin b) :
    associatedPhaseWord b m S s =
      windowFun b m (firstDigitPart b S s) (constOneWord (b ^ maxWordLen S)) := by
  rw [associatedPhaseWord_def]
  split_ifs with hs
  · exact (windowFun_firstDigitPart_zero_digit m hS hs (constOneWord (b ^ maxWordLen S))).symm
  · rfl

/-- Phase vector `Fin b → Fin (b ^ maxWordLen S) → ℂ` encoding the entries of the associated phase
words `V_s`. -/
noncomputable def patternPhaseVec (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b)
    (y : Fin (b ^ maxWordLen S)) : ℂ :=
  if s.1 = 0 then 1
  else windowPhase b m (firstDigitPart b S s) (b ^ maxWordLen S) y.1

/-- Unfolding formula for `patternPhaseVec`. -/
theorem patternPhaseVec_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b)
    (y : Fin (b ^ maxWordLen S)) :
    patternPhaseVec b m S s y =
      if s.1 = 0 then 1
      else windowPhase b m (firstDigitPart b S s) (b ^ maxWordLen S) y.1 := rfl

/-- Each coordinate of `associatedPhaseWord b m S s` equals `patternPhaseVec b m S s`. -/
theorem getElem_associatedPhaseWord (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b)
    (y : Fin (b ^ maxWordLen S)) :
    (associatedPhaseWord b m S s)[y.1]'(by rw [length_associatedPhaseWord]; exact y.2) =
      patternPhaseVec b m S s y := by
  rw [patternPhaseVec_def]
  by_cases hs : s.1 = 0
  · simp only [associatedPhaseWord_def, hs, ↓reduceIte, getElem_constOneWord]
  · simp only [associatedPhaseWord_def, hs, ↓reduceIte]
    have hy : y.1 < (constOneWord (b ^ maxWordLen S)).length := by
      rw [length_constOneWord]
      exact y.2
    rw [getElem_windowFun b m (firstDigitPart b S s) (constOneWord (b ^ maxWordLen S)) hy,
      length_constOneWord, getElem_constOneWord hy, mul_one]

/-- The digit-`0` phase vector is identically `1`. -/
@[simp, grind =]
theorem patternPhaseVec_zero {b : ℕ} (hb : 0 < b) (m : ℕ) (S : List (Fin b) →₀ ℝ)
    (y : Fin (b ^ maxWordLen S)) :
    patternPhaseVec b m S ⟨0, hb⟩ y = 1 := by
  simp [patternPhaseVec_def]

/-- Every entry of `patternPhaseVec` has unit complex modulus. -/
@[simp, grind =]
theorem norm_patternPhaseVec (b m : ℕ) (S : List (Fin b) →₀ ℝ) (s : Fin b)
    (y : Fin (b ^ maxWordLen S)) :
    ‖patternPhaseVec b m S s y‖ = 1 := by
  rw [patternPhaseVec_def]
  split_ifs
  · exact norm_one
  · exact norm_windowPhase b m (firstDigitPart b S s) (b ^ maxWordLen S) y.1

private lemma windowPhase_zero (b m len i : ℕ) :
    windowPhase b m (0 : List (Fin b) →₀ ℝ) len i = 1 := by
  rw [windowPhase_def]
  simp

/-- For a valid weighted set `S`, `patternPhaseVec b m S s y` agrees with
`windowPhase b m (firstDigitPart b S s) (b ^ maxWordLen S) y.1` for every digit `s : Fin b`,
including `s = 0`. -/
theorem patternPhaseVec_eq_windowPhase {b : ℕ} (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (s : Fin b) (y : Fin (b ^ maxWordLen S)) :
    patternPhaseVec b m S s y =
      windowPhase b m (firstDigitPart b S s) (b ^ maxWordLen S) y.1 := by
  rw [patternPhaseVec_def]
  split_ifs with hs
  · rw [firstDigitPart_zero_digit hS hs, windowPhase_zero]
  · rfl

/-- Associated `b ^ maxWordLen S × b ^ maxWordLen S` phase-weighted de Bruijn transition matrix
`M_{b,m,S}` of a finite weighted word set `S`. -/
noncomputable def patternMatrix (b m : ℕ) (S : List (Fin b) →₀ ℝ) :
    Matrix (Fin (b ^ maxWordLen S)) (Fin (b ^ maxWordLen S)) ℂ :=
  deBruijnPhaseMatrix b (maxWordLen S) (patternPhaseVec b m S)

/-- Unfolding formula for `patternMatrix`. -/
theorem patternMatrix_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) :
    patternMatrix b m S = deBruijnPhaseMatrix b (maxWordLen S) (patternPhaseVec b m S) := rfl

/-- Entry formula for `patternMatrix b m S` when `1 < b` and `S` is nonzero and valid. -/
theorem patternMatrix_apply {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) (x y : Fin (b ^ maxWordLen S)) :
    patternMatrix b m S x y =
      if x.1 % b ^ (maxWordLen S - 1) = y.1 / b then
        patternPhaseVec b m S
          ⟨x.1 / b ^ (maxWordLen S - 1), Nat.div_lt_of_lt_mul
            (x.2.trans_eq (by
              rw [← pow_succ, Nat.sub_add_cancel (one_le_maxWordLen_of_ne_zero hS hne)]))⟩ y
      else 0 := by
  rw [patternMatrix_def, deBruijnPhaseMatrix_apply hb (one_le_maxWordLen_of_ne_zero hS hne)]

/-- Coordinate entry formula for `patternMatrix b m S` at overlapping de Bruijn coordinates
`(s * b ^ (maxWordLen S - 1) + r, r * b + t)`. -/
theorem patternMatrix_apply_coord {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) (s t : Fin b)
    (r : Fin (b ^ (maxWordLen S - 1))) :
    patternMatrix b m S
        ⟨s.1 * b ^ (maxWordLen S - 1) + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ s.2).trans_eq
              (by rw [← pow_succ', Nat.sub_add_cancel (one_le_maxWordLen_of_ne_zero hS hne)]))⟩
        ⟨r.1 * b + t.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ r.2).trans_eq
              (by rw [← pow_succ, Nat.sub_add_cancel (one_le_maxWordLen_of_ne_zero hS hne)]))⟩ =
      patternPhaseVec b m S s
        ⟨r.1 * b + t.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ r.2).trans_eq
              (by rw [← pow_succ, Nat.sub_add_cancel (one_le_maxWordLen_of_ne_zero hS hne)]))⟩ := by
  rw [patternMatrix_def]
  exact deBruijnPhaseMatrix_apply_coord hb (one_le_maxWordLen_of_ne_zero hS hne)
    (patternPhaseVec b m S) s t r

/-- Entries of `patternMatrix b m S` vanish off the de Bruijn overlap condition
`x % b ^ (maxWordLen S - 1) = y / b`. -/
theorem patternMatrix_apply_eq_zero_of_ne {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) {x y : Fin (b ^ maxWordLen S)}
    (hxy : x.1 % b ^ (maxWordLen S - 1) ≠ y.1 / b) :
    patternMatrix b m S x y = 0 := by
  rw [patternMatrix_def]
  exact deBruijnPhaseMatrix_apply_eq_zero_of_ne hb (one_le_maxWordLen_of_ne_zero hS hne)
    (patternPhaseVec b m S) hxy

end MatrixDefs

/-! ### 2. Block-Sum Column Vector and Matrix Recurrence -/

section BlockVector

/-- Column vector `A_{b,m,S}(t)` of length `b ^ maxWordLen S` whose `j`-th coordinate sums
`patternSeq b m S` over the `b ^ t`-block `[j * b ^ t, (j + 1) * b ^ t)`. -/
noncomputable def patternBlockVec (b m : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ)
    (j : Fin (b ^ maxWordLen S)) : ℂ :=
  ∑ n ∈ Finset.Ico (j.1 * b ^ t) ((j.1 + 1) * b ^ t), patternSeq b m S n

/-- Unfolding formula for `patternBlockVec`. -/
theorem patternBlockVec_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ)
    (j : Fin (b ^ maxWordLen S)) :
    patternBlockVec b m S t j =
      ∑ n ∈ Finset.Ico (j.1 * b ^ t) ((j.1 + 1) * b ^ t), patternSeq b m S n := rfl

/-- At `t = 0`, `patternBlockVec b m S 0` records the initial values of `patternSeq b m S`. -/
@[simp, grind =]
theorem patternBlockVec_zero_apply (b m : ℕ) (S : List (Fin b) →₀ ℝ)
    (j : Fin (b ^ maxWordLen S)) :
    patternBlockVec b m S 0 j = patternSeq b m S j.1 := by
  rw [patternBlockVec_def]
  simp

private lemma sum_range_mul_eq_sum_fin {α : Type*} [AddCommMonoid α] (b M : ℕ) (f : ℕ → α) :
    ∑ u ∈ Finset.range (b * M), f u = ∑ d : Fin b, ∑ k ∈ Finset.range M, f (d.1 * M + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Fin.sum_univ_castSucc]
    simp

/-- Matrix recurrence for `b`-adic block sums: for `1 < b` and a nonzero valid weighted set `S`,
`patternBlockVec b m S (t + 1) = patternMatrix b m S *ᵥ patternBlockVec b m S t`. -/
theorem patternBlockVec_succ {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) (t : ℕ) :
    patternBlockVec b m S (t + 1) = patternMatrix b m S *ᵥ patternBlockVec b m S t := by
  have hl : 1 ≤ maxWordLen S := one_le_maxWordLen_of_ne_zero hS hne
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hpow_l : b ^ (maxWordLen S - 1) * b = b ^ maxWordLen S := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  ext x
  rw [patternMatrix_def, deBruijnPhaseMatrix_mulVec_apply_at hb hl]
  let s : Fin b := ⟨x.1 / b ^ (maxWordLen S - 1),
    Nat.div_lt_of_lt_mul (x.2.trans_eq hpow_l.symm)⟩
  let r : ℕ := x.1 % b ^ (maxWordLen S - 1)
  have hr_lt : r < b ^ (maxWordLen S - 1) := Nat.mod_lt x.1 (pow_pos hb_pos _)
  have hx_decomp : x.1 = s.1 * b ^ (maxWordLen S - 1) + r :=
    (Nat.div_add_mod' x.1 (b ^ (maxWordLen S - 1))).symm
  have hsub_lhs : (x.1 + 1) * b ^ (t + 1) - x.1 * b ^ (t + 1) = b * b ^ t := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left, pow_succ']
  rw [patternBlockVec_def, Finset.sum_Ico_eq_sum_range, hsub_lhs, sum_range_mul_eq_sum_fin]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let j : ℕ := r * b + d.1
  have hj_lt : j < b ^ maxWordLen S := by
    rw [← hpow_l]
    calc
      r * b + d.1 < r * b + b := Nat.add_lt_add_left d.2 _
      _ = (r + 1) * b := by ring
      _ ≤ b ^ (maxWordLen S - 1) * b := Nat.mul_le_mul_right b hr_lt
  have hsub_rhs : (j + 1) * b ^ t - j * b ^ t = b ^ t := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [patternBlockVec_def, Finset.sum_Ico_eq_sum_range, hsub_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < b ^ t := Finset.mem_range.mp hk
  have hidx : x.1 * b ^ (t + 1) + (d.1 * b ^ t + k) =
      s.1 * b ^ (maxWordLen S + t) + (j * b ^ t + k) := by
    have hpow_lt : b ^ (maxWordLen S - 1) * b ^ (t + 1) = b ^ (maxWordLen S + t) := by
      rw [pow_succ', ← mul_assoc, hpow_l, pow_add]
    calc
      x.1 * b ^ (t + 1) + (d.1 * b ^ t + k)
          = (s.1 * b ^ (maxWordLen S - 1) + r) * b ^ (t + 1) + (d.1 * b ^ t + k) := by
            rw [hx_decomp]
      _ = s.1 * (b ^ (maxWordLen S - 1) * b ^ (t + 1)) +
            ((r * b + d.1) * b ^ t + k) := by
            rw [pow_succ']
            ring
      _ = s.1 * b ^ (maxWordLen S + t) + (j * b ^ t + k) := by
            rw [hpow_lt]
  rw [hidx, patternSeq_mul_pow_add_mul_pow_add hb m hS le_rfl t s hj_lt hk_lt,
    ← patternPhaseVec_eq_windowPhase m hS s ⟨j, hj_lt⟩]

/-- Iterated matrix recurrence: `patternBlockVec b m S t` is obtained by applying
`patternMatrix b m S ^ t` to `patternBlockVec b m S 0`. -/
theorem patternBlockVec_eq_pow_mulVec {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) (t : ℕ) :
    patternBlockVec b m S t = (patternMatrix b m S ^ t) *ᵥ patternBlockVec b m S 0 := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
  | succ t ih =>
    rw [patternBlockVec_succ hb m hS hne t, ih, Matrix.mulVec_mulVec, ← pow_succ']

end BlockVector

/-! ### 3. Spectral Zero-Mean Criterion and Periodicity -/

section ZeroMeanCriterion

/-- The zero weighted set never satisfies the zero-mean property, as its generalized pattern
sequence is identically `1`. -/
@[simp]
theorem not_hasZeroMeanProperty_zero (b m : ℕ) :
    ¬ HasZeroMeanProperty b m (0 : List (Fin b) →₀ ℝ) := by
  rw [hasZeroMeanProperty_iff_range]
  intro h0
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, patternSeq b m (0 : List (Fin b) →₀ ℝ) n)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [patternSeq_zero_set, hN0]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- `(b : ℂ)` is an eigenvalue of `Matrix.toLin' (patternMatrix b m S)` if and only if every phase
entry `patternPhaseVec b m S s y` equals `1`. -/
theorem hasEigenvalue_patternMatrix_iff {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) :
    Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ) ↔
      ∀ (s : Fin b) (y : Fin (b ^ maxWordLen S)), patternPhaseVec b m S s y = 1 := by
  rw [patternMatrix_def]
  exact hasEigenvalue_deBruijnPhaseMatrix_iff_forall_eq_one hb
    (one_le_maxWordLen_of_ne_zero hS hne)
    (norm_patternPhaseVec b m S)
    (patternPhaseVec_zero (zero_lt_one.trans hb) m S)

/-- Whenever `(b : ℂ)` is an eigenvalue of `patternMatrix b m S`, the matrix reduces to the
unweighted de Bruijn transition matrix `unweightedDeBruijnMatrix b (maxWordLen S)`. -/
theorem patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)) :
    patternMatrix b m S = unweightedDeBruijnMatrix b (maxWordLen S) := by
  have h1 := (hasEigenvalue_patternMatrix_iff hb m hS hne).mp heig
  have hV : patternPhaseVec b m S = fun _ _ ↦ 1 := by
    ext s y
    exact h1 s y
  rw [patternMatrix_def, unweightedDeBruijnMatrix_def, hV]

private lemma patternSeq_mul_pow_add_of_windowPhase_eq_one {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hl : 1 ≤ maxWordLen S)
    (hwin : ∀ (d : Fin b) {y : ℕ}, y < b ^ maxWordLen S →
      windowPhase b m (firstDigitPart b S d) (b ^ maxWordLen S) y = 1)
    (k s : ℕ) {u : ℕ} (hu : u < b ^ (maxWordLen S - 1 + s)) :
    patternSeq b m S (k * b ^ (maxWordLen S - 1 + s) + u) = patternSeq b m S u := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  induction k using Nat.strong_induction_on generalizing s u with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · let k' : ℕ := k / b
      let d : Fin b := ⟨k % b, Nat.mod_lt k hb_pos⟩
      have hk'_lt : k' < k := Nat.div_lt_self hk_pos hb
      let M : ℕ := maxWordLen S - 1 + s
      let u' : ℕ := d.1 * b ^ M + u
      have hu'_lt : u' < b ^ (maxWordLen S - 1 + (s + 1)) := by
        rw [show maxWordLen S - 1 + (s + 1) = M + 1 by omega, pow_succ']
        calc
          d.1 * b ^ M + u < d.1 * b ^ M + b ^ M := Nat.add_lt_add_left hu _
          _ = (d.1 + 1) * b ^ M := by ring
          _ ≤ b * b ^ M := Nat.mul_le_mul_right _ d.2
      have hdecomp : k * b ^ M + u = k' * b ^ (maxWordLen S - 1 + (s + 1)) + u' := by
        have hk_eq : k = k' * b + d.1 := (Nat.div_add_mod' k b).symm
        rw [show maxWordLen S - 1 + (s + 1) = M + 1 by omega, pow_succ']
        calc
          k * b ^ M + u = (k' * b + d.1) * b ^ M + u := by rw [hk_eq]
          _ = k' * (b * b ^ M) + (d.1 * b ^ M + u) := by ring
      have hphase : windowPhase b m (firstDigitPart b S d) (b ^ M) u = 1 := by
        cases s with
        | zero =>
          have hM_eq : M = maxWordLen S - 1 := by simp [M]
          have hub_lt : u * b < b ^ maxWordLen S := by
            rw [← Nat.sub_add_cancel hl, pow_succ]
            exact Nat.mul_lt_mul_of_pos_right (by simpa [M] using hu) hb_pos
          have hpred := windowPhase_pow_pred hb m hl (maxWordLen_firstDigitPart_le b S d) (u * b)
          rw [Nat.mul_div_cancel u hb_pos] at hpred
          rw [hM_eq, ← hpred, hwin d hub_lt]
        | succ s' =>
          have hM_eq : M = maxWordLen S + s' := by omega
          have hu_div_lt : u / b ^ s' < b ^ maxWordLen S := by
            refine Nat.div_lt_of_lt_mul ?_
            rwa [← pow_add, add_comm, ← hM_eq]
          rw [hM_eq,
            windowPhase_pow_add_of_maxWordLen_le hb m (maxWordLen_firstDigitPart_le b S d) s' u,
            hwin d hu_div_lt]
      rw [hdecomp, ih k' hk'_lt (s + 1) hu'_lt,
        patternSeq_mul_pow_add hb m hS (by omega : maxWordLen S ≤ M + 1) d hu,
        hphase, one_mul]

/-- When `(b : ℂ)` is an eigenvalue of `patternMatrix b m S`, the generalized pattern sequence
`patternSeq b m S` is periodic with period `b ^ (maxWordLen S - 1)`. -/
theorem patternSeq_periodic_of_hasEigenvalue {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)) (n : ℕ) :
    patternSeq b m S (n + b ^ (maxWordLen S - 1)) = patternSeq b m S n := by
  have hl : 1 ≤ maxWordLen S := one_le_maxWordLen_of_ne_zero hS hne
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hP_pos : 0 < b ^ (maxWordLen S - 1) := pow_pos hb_pos _
  have hV1 := (hasEigenvalue_patternMatrix_iff hb m hS hne).mp heig
  have hwin : ∀ (d : Fin b) {y : ℕ}, y < b ^ maxWordLen S →
      windowPhase b m (firstDigitPart b S d) (b ^ maxWordLen S) y = 1 := by
    intro d y hy
    rw [← patternPhaseVec_eq_windowPhase m hS d ⟨y, hy⟩]
    exact hV1 d ⟨y, hy⟩
  let P : ℕ := b ^ (maxWordLen S - 1)
  have hshift : ∀ k {r : ℕ}, r < P → patternSeq b m S (k * P + r) = patternSeq b m S r := by
    intro k r hr
    simpa [P] using
      patternSeq_mul_pow_add_of_windowPhase_eq_one hb m hS hl hwin k 0 (by simpa using hr)
  let q : ℕ := n / P
  let r : ℕ := n % P
  have hr_lt : r < P := Nat.mod_lt n hP_pos
  have hn_eq : n = q * P + r := (Nat.div_add_mod' n P).symm
  have hn_add : n + P = (q + 1) * P + r := by
    rw [hn_eq]
    ring
  rw [hn_add, hshift (q + 1) hr_lt, hn_eq, hshift q hr_lt]

private lemma periodic_mul_shift {P : ℕ} {a : ℕ → ℂ} (ha : ∀ n, a (n + P) = a n) (q r : ℕ) :
    a (q * P + r) = a r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, ha, ih]

/-- If `(b : ℂ)` is not an eigenvalue of `patternMatrix b m S`, then `patternSeq b m S` has the
zero-mean property. -/
theorem hasZeroMeanProperty_of_not_hasEigenvalue {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0)
    (hnot : ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)) :
    HasZeroMeanProperty b m S := by
  have hl : 1 ≤ maxWordLen S := one_le_maxWordLen_of_ne_zero hS hne
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hnot_db :
      ¬ Module.End.HasEigenvalue
        (Matrix.toLin' (deBruijnPhaseMatrix b (maxWordLen S) (patternPhaseVec b m S))) (b : ℂ) := by
    simpa only [patternMatrix_def] using hnot
  obtain ⟨B, _, hB_lim, hB_bound⟩ :=
    exists_subcritical_bound_of_not_hasEigenvalue hb hl (norm_patternPhaseVec b m S)
      (patternPhaseVec_zero hb_pos m S) hnot_db (patternBlockVec b m S 0)
  rw [hasZeroMeanProperty_def]
  refine tendsto_cesaro_zero_of_adic_block_bound hb (patternSeq b m S)
    (fun n ↦ (norm_patternSeq b m S n).le) B hB_lim fun t q ↦ ?_
  let x : Fin (b ^ maxWordLen S) := ⟨q % b ^ maxWordLen S, Nat.mod_lt q (pow_pos hb_pos _)⟩
  rw [norm_sum_Ico_patternSeq_eq_mod hb m hS le_rfl t q]
  change ‖patternBlockVec b m S t x‖ ≤ B t
  rw [patternBlockVec_eq_pow_mulVec hb m hS hne t, patternMatrix_def]
  exact hB_bound t x

/-- When `(b : ℂ)` is an eigenvalue of `patternMatrix b m S`, the zero-mean property is equivalent
to `(patternMatrix b m S ^ (maxWordLen S - 1)) *ᵥ patternBlockVec b m S 0 = 0`. -/
theorem hasZeroMeanProperty_iff_of_hasEigenvalue {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)) :
    HasZeroMeanProperty b m S ↔
      (patternMatrix b m S ^ (maxWordLen S - 1)) *ᵥ patternBlockVec b m S 0 = 0 := by
  have hl : 1 ≤ maxWordLen S := one_le_maxWordLen_of_ne_zero hS hne
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hP_pos : 1 ≤ b ^ (maxWordLen S - 1) := Nat.one_le_pow _ b hb_pos
  have hper : ∀ n, patternSeq b m S (n + b ^ (maxWordLen S - 1)) = patternSeq b m S n :=
    patternSeq_periodic_of_hasEigenvalue hb m hS hne heig
  have hv_per : ∀ (d : Fin b) (u : Fin (b ^ (maxWordLen S - 1))),
      patternBlockVec b m S 0
          ⟨d.1 * b ^ (maxWordLen S - 1) + u.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
              rw [← Nat.succ_mul]
              exact (Nat.mul_le_mul_right _ d.2).trans_eq
                (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
        patternBlockVec b m S 0
          ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
            rw [← Nat.sub_add_cancel hl, pow_succ']
            exact Nat.le_mul_of_pos_left _ hb_pos)⟩ := by
    intro d u
    simp only [patternBlockVec_zero_apply]
    exact periodic_mul_shift hper d.1 u.1
  rw [hasZeroMeanProperty_def, tendsto_cesaro_periodic_iff hP_pos hper,
    patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue hb m hS hne heig,
    unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_of_periodic hb hl hv_per]
  simp only [patternBlockVec_zero_apply, Fin.sum_univ_eq_sum_range]

/-- Necessary and sufficient spectral/algebraic criterion for the zero-mean property of a nonzero
valid generalized pattern sequence `patternSeq b m S` in base `1 < b`. -/
theorem hasZeroMeanProperty_iff {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) :
    HasZeroMeanProperty b m S ↔
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ) ∨
        (patternMatrix b m S ^ (maxWordLen S - 1)) *ᵥ patternBlockVec b m S 0 = 0 := by
  by_cases heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)
  · simp only [heig, not_true_eq_false, false_or]
    exact hasZeroMeanProperty_iff_of_hasEigenvalue hb m hS hne heig
  · simp only [heig, not_false_eq_true, true_or, iff_true]
    exact hasZeroMeanProperty_of_not_hasEigenvalue hb m hS hne heig

private lemma unweightedDeBruijnMatrix_pow_mulVec_ones {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (d : ℕ) :
    (unweightedDeBruijnMatrix b l ^ d) *ᵥ (fun _ ↦ (1 : ℂ)) =
      ((b : ℂ) ^ d) • (fun _ ↦ (1 : ℂ)) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      unweightedDeBruijnMatrix_mulVec_ones hb hl, smul_smul, pow_succ', mul_comm]

/-- Equivalent spectral/algebraic zero-mean criterion for any matrix exponent
`k ≥ maxWordLen S - 1`. -/
theorem hasZeroMeanProperty_iff_pow_of_le {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) {k : ℕ} (hk : maxWordLen S - 1 ≤ k) :
    HasZeroMeanProperty b m S ↔
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ) ∨
        (patternMatrix b m S ^ k) *ᵥ patternBlockVec b m S 0 = 0 := by
  rw [hasZeroMeanProperty_iff hb m hS hne]
  by_cases heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ)
  · simp only [heig, not_true_eq_false, false_or]
    have hl : 1 ≤ maxWordLen S := one_le_maxWordLen_of_ne_zero hS hne
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have hper : ∀ n, patternSeq b m S (n + b ^ (maxWordLen S - 1)) = patternSeq b m S n :=
      patternSeq_periodic_of_hasEigenvalue hb m hS hne heig
    have hv_per : ∀ (d : Fin b) (u : Fin (b ^ (maxWordLen S - 1))),
        patternBlockVec b m S 0
            ⟨d.1 * b ^ (maxWordLen S - 1) + u.1,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
                rw [← Nat.succ_mul]
                exact (Nat.mul_le_mul_right _ d.2).trans_eq
                  (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
          patternBlockVec b m S 0
            ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
              rw [← Nat.sub_add_cancel hl, pow_succ']
              exact Nat.le_mul_of_pos_left _ hb_pos)⟩ := by
      intro d u
      simp only [patternBlockVec_zero_apply]
      exact periodic_mul_shift hper d.1 u.1
    rw [patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue hb m hS hne heig]
    set S₀ : ℂ := ∑ u : Fin (b ^ (maxWordLen S - 1)),
      patternBlockVec b m S 0 ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
        rw [← Nat.sub_add_cancel hl, pow_succ']
        exact Nat.le_mul_of_pos_left _ hb_pos)⟩
    have hpred_eq :
        (unweightedDeBruijnMatrix b (maxWordLen S) ^ (maxWordLen S - 1)) *ᵥ
            patternBlockVec b m S 0 = S₀ • (fun _ ↦ (1 : ℂ)) := by
      ext x
      rw [unweightedDeBruijnMatrix_pow_pred_mulVec_of_periodic hb hl hv_per x]
      simp [S₀]
    let d : ℕ := k - (maxWordLen S - 1)
    have hk_eq : k = d + (maxWordLen S - 1) := (Nat.sub_add_cancel hk).symm
    have hpow_k :
        (unweightedDeBruijnMatrix b (maxWordLen S) ^ k) *ᵥ patternBlockVec b m S 0 =
          (S₀ * (b : ℂ) ^ d) • (fun _ ↦ (1 : ℂ)) := by
      rw [hk_eq, pow_add, ← Matrix.mulVec_mulVec, hpred_eq, Matrix.mulVec_smul,
        unweightedDeBruijnMatrix_pow_mulVec_ones hb hl d, smul_smul]
    have hbd_ne : (b : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hx0 : 0 < b ^ maxWordLen S := pow_pos hb_pos _
    rw [hpred_eq, hpow_k]
    constructor
    · intro h0
      have hS0 : S₀ = 0 := by
        simpa using congr_fun h0 ⟨0, hx0⟩
      simp [hS0]
    · intro h0
      have hmul0 : S₀ * (b : ℂ) ^ d = 0 := by
        simpa using congr_fun h0 ⟨0, hx0⟩
      have hS0 : S₀ = 0 := (mul_eq_zero.mp hmul0).resolve_right hbd_ne
      simp [hS0]
  · simp [heig]

/-- Equivalent zero-mean criterion using the full matrix power
`patternMatrix b m S ^ maxWordLen S`. -/
theorem hasZeroMeanProperty_iff_pow_maxWordLen {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0) :
    HasZeroMeanProperty b m S ↔
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ) ∨
        (patternMatrix b m S ^ maxWordLen S) *ᵥ patternBlockVec b m S 0 = 0 :=
  hasZeroMeanProperty_iff_pow_of_le hb m hS hne (Nat.sub_le _ 1)

/-- When `maxWordLen S ≤ b`, the zero-mean criterion holds with the base-dependent exponent
`b - 1`. -/
theorem hasZeroMeanProperty_iff_pow_pred_base_of_le {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) (hne : S ≠ 0)
    (hlen : maxWordLen S ≤ b) :
    HasZeroMeanProperty b m S ↔
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix b m S)) (b : ℂ) ∨
        (patternMatrix b m S ^ (b - 1)) *ᵥ patternBlockVec b m S 0 = 0 :=
  hasZeroMeanProperty_iff_pow_of_le hb m hS hne (Nat.sub_le_sub_right hlen 1)

end ZeroMeanCriterion

/-! ### 4. Helper Lemmas for Concrete Window-Phase and Block-Count Evaluation -/

section EvalHelpers

private lemma windowPhase_add (b m : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (len i : ℕ) :
    windowPhase b m (S₁ + S₂) len i =
      windowPhase b m S₁ len i * windowPhase b m S₂ len i := by
  let P : List (Fin b) → Prop := fun w ↦
    alpha1 b w * (len : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (len : ℝ)
  have hsum_eq : ∀ S : List (Fin b) →₀ ℝ,
      (∑ w ∈ S.support with P w, S w) = S.sum (fun w c ↦ if P w then c else 0) := by
    intro S
    rw [Finset.sum_filter, Finsupp.sum]
  have hadd_sum :
      (∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w) =
        (∑ w ∈ S₁.support with P w, S₁ w) + (∑ w ∈ S₂.support with P w, S₂ w) := by
    rw [hsum_eq (S₁ + S₂), hsum_eq S₁, hsum_eq S₂]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ c₁ c₂ ↦ by split_ifs <;> simp)
  rw [windowPhase_def, windowPhase_def, windowPhase_def, ← Complex.exp_add]
  congr 1
  have hsum_c :
      ((∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w : ℝ) : ℂ) =
        ((∑ w ∈ S₁.support with P w, S₁ w : ℝ) : ℂ) +
          ((∑ w ∈ S₂.support with P w, S₂ w : ℝ) : ℂ) := by
    exact_mod_cast hadd_sum
  change 2 * Real.pi * Complex.I *
      ((∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w : ℝ) : ℂ) / (m : ℂ) =
    2 * Real.pi * Complex.I * ((∑ w ∈ S₁.support with P w, S₁ w : ℝ) : ℂ) / (m : ℂ) +
      2 * Real.pi * Complex.I * ((∑ w ∈ S₂.support with P w, S₂ w : ℝ) : ℂ) / (m : ℂ)
  rw [hsum_c]
  ring

private lemma windowPhase_single_pow {b : ℕ} (hb : 1 < b) (m : ℕ) (w : List (Fin b)) (c : ℝ)
    {M : ℕ} (hM : w.tail.length ≤ M) (i : ℕ) :
    windowPhase b m (Finsupp.single w c) (b ^ M) i =
      if i / b ^ (M - w.tail.length) = wordVal b w.tail then
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (m : ℂ))
      else 1 := by
  rw [windowPhase_def]
  have hsum :
      (∑ u ∈ (Finsupp.single w c).support with
          alpha1 b u * ((b ^ M : ℕ) : ℝ) < (i : ℝ) + 1 ∧
            (i : ℝ) + 1 ≤ alpha2 b u * ((b ^ M : ℕ) : ℝ),
        (Finsupp.single w c) u) =
        if i / b ^ (M - w.tail.length) = wordVal b w.tail then c else 0 := by
    rw [Finset.sum_filter]
    change (Finsupp.single w c).sum (fun u r ↦
      if alpha1 b u * ((b ^ M : ℕ) : ℝ) < (i : ℝ) + 1 ∧
          (i : ℝ) + 1 ≤ alpha2 b u * ((b ^ M : ℕ) : ℝ)
      then r else 0) = _
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Nat.cast_pow]
    exact if_congr (inWindow_pow_iff hb w hM i) rfl rfl
  rw [hsum]
  split_ifs <;> simp

private lemma exp_two_pi_I_one_div_two :
    Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
  have h : (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I := by ring
  rw [h, Complex.exp_pi_mul_I]

private lemma blockCount_two_eq_card {w : List (Fin 2)} (hw : IsNonAllZeroWord w)
    {n : ℕ} (hn : n < 4) :
    blockCount 2 w n =
      ((Finset.range 2).filter (fun k ↦ (n / 2 ^ k) % 2 ^ w.length = wordVal 2 w)).card :=
  blockCount_eq_card_filter_range (by decide) hw (K := 2) (by omega)

end EvalHelpers

/-! ### 5. Standing-Assumption Counterexample to the Base-Exponent Bound -/

section Counterexample

/-- Binary proper weighted set of maximum word length `3` assigning weight `1` to each of the six
words `[1, 0]`, `[1, 1]`, `[1, 0, 0]`, `[1, 0, 1]`, `[1, 1, 0]`, and `[1, 1, 1]`. -/
noncomputable def errataSet : List (Fin 2) →₀ ℝ :=
  Finsupp.single [1, 0] 1 + Finsupp.single [1, 1] 1 +
    Finsupp.single [1, 0, 0] 1 + Finsupp.single [1, 0, 1] 1 +
    Finsupp.single [1, 1, 0] 1 + Finsupp.single [1, 1, 1] 1

/-- Unfolding formula for `errataSet`. -/
theorem errataSet_def :
    errataSet =
      Finsupp.single ([1, 0] : List (Fin 2)) 1 + Finsupp.single [1, 1] 1 +
        Finsupp.single [1, 0, 0] 1 + Finsupp.single [1, 0, 1] 1 +
        Finsupp.single [1, 1, 0] 1 + Finsupp.single [1, 1, 1] 1 := rfl

/-- Pointwise evaluation of `errataSet`. -/
@[simp, grind =]
theorem errataSet_apply (w : List (Fin 2)) :
    errataSet w =
      if w = [1, 0] ∨ w = [1, 1] ∨ w = [1, 0, 0] ∨ w = [1, 0, 1] ∨ w = [1, 1, 0] ∨ w = [1, 1, 1]
      then 1 else 0 := by
  rw [errataSet_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : w = [1, 0]
  · subst h1; norm_num
  · by_cases h2 : w = [1, 1]
    · subst h2; norm_num
    · by_cases h3 : w = [1, 0, 0]
      · subst h3; norm_num
      · by_cases h4 : w = [1, 0, 1]
        · subst h4; norm_num
        · by_cases h5 : w = [1, 1, 0]
          · subst h5; norm_num
          · by_cases h6 : w = [1, 1, 1]
            · subst h6; norm_num
            · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
                h1, h2, h3, h4, h5, h6]

/-- `errataSet` is a proper weighted set. -/
theorem isProperWeightedSet_errataSet : IsProperWeightedSet errataSet :=
  (((((isProperWeightedSet_single (by simp) 1).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)

/-- `errataSet` is a valid weighted set. -/
theorem isValidWeightedSet_errataSet : IsValidWeightedSet errataSet :=
  isProperWeightedSet_errataSet.isValidWeightedSet

/-- `errataSet` is nonzero. -/
theorem errataSet_ne_zero : errataSet ≠ 0 := by
  intro h
  have hval := congrArg (fun f : List (Fin 2) →₀ ℝ ↦ f [1, 0]) h
  simp at hval

/-- The maximum word length of `errataSet` is `3`. -/
theorem maxWordLen_errataSet : maxWordLen errataSet = 3 := by
  refine le_antisymm ?_ ?_
  · rw [maxWordLen_le_iff]
    intro w hw
    have hne : errataSet w ≠ 0 := Finsupp.mem_support_iff.mp hw
    rw [errataSet_apply] at hne
    by_cases hmem :
        w = [1, 0] ∨ w = [1, 1] ∨ w = [1, 0, 0] ∨ w = [1, 0, 1] ∨ w = [1, 1, 0] ∨ w = [1, 1, 1]
    · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp [hmem] at hne
  · have hmem : ([1, 0, 0] : List (Fin 2)) ∈ errataSet.support := by
      rw [Finsupp.mem_support_iff]
      simp
    simpa using length_le_maxWordLen hmem

private lemma firstDigitPart_errataSet_one : firstDigitPart 2 errataSet 1 = errataSet := by
  ext w
  rw [firstDigitPart_apply_of_isProperWeightedSet isProperWeightedSet_errataSet, errataSet_apply]
  split_ifs with hhead hmem hmem
  · rfl
  · rfl
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hhead
  · rfl

private lemma patternPhaseVec_errataSet (s : Fin 2) (y : Fin (2 ^ maxWordLen errataSet)) :
    patternPhaseVec 2 2 errataSet s y = 1 := by
  rw [patternPhaseVec_def]
  split_ifs with hs
  · rfl
  · have hs1 : s = 1 := Fin.ext (by omega)
    let j : ℕ := y.1
    have hj8 : j < 8 := by simpa [j, maxWordLen_errataSet] using y.2
    change windowPhase 2 2 (firstDigitPart 2 errataSet s) (2 ^ maxWordLen errataSet) j = 1
    rw [hs1, firstDigitPart_errataSet_one, maxWordLen_errataSet, errataSet_def,
      windowPhase_add, windowPhase_add, windowPhase_add, windowPhase_add, windowPhase_add,
      windowPhase_single_pow (by decide) 2 [1, 0] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 1] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 0, 0] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 0, 1] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 1, 0] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 1, 1] 1 (by decide) j]
    have hdiv2 : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3 := by omega
    rcases hdiv2 with h | h | h | h
    · have hdiv4 : j / 4 = 0 := by omega
      simp [wordVal_def, h, hdiv4, exp_two_pi_I_one_div_two]
    · have hdiv4 : j / 4 = 0 := by omega
      simp [wordVal_def, h, hdiv4, exp_two_pi_I_one_div_two]
    · have hdiv4 : j / 4 = 1 := by omega
      simp [wordVal_def, h, hdiv4, exp_two_pi_I_one_div_two]
    · have hdiv4 : j / 4 = 1 := by omega
      simp [wordVal_def, h, hdiv4, exp_two_pi_I_one_div_two]

/-- `2` is an eigenvalue of `patternMatrix 2 2 errataSet`. -/
theorem hasEigenvalue_two_errataSet :
    Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix 2 2 errataSet)) (2 : ℂ) :=
  (hasEigenvalue_patternMatrix_iff (by decide) 2 isValidWeightedSet_errataSet
    errataSet_ne_zero).mpr patternPhaseVec_errataSet

private lemma digitalSeq_errataSet_of_lt_four {n : ℕ} (hn : n < 4) :
    digitalSeq 2 errataSet n =
      (((((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 0] : List (Fin 2)).length = wordVal 2 [1, 0])).card +
          ((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 1] : List (Fin 2)).length = wordVal 2 [1, 1])).card +
          ((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 0, 0] : List (Fin 2)).length =
              wordVal 2 [1, 0, 0])).card +
          ((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 0, 1] : List (Fin 2)).length =
              wordVal 2 [1, 0, 1])).card +
          ((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 1, 0] : List (Fin 2)).length =
              wordVal 2 [1, 1, 0])).card +
          ((Finset.range 2).filter
            (fun k ↦ (n / 2 ^ k) % 2 ^ ([1, 1, 1] : List (Fin 2)).length =
              wordVal 2 [1, 1, 1])).card : ℕ) : ℝ)) := by
  have hdig : digitalSeq 2 errataSet n =
      (blockCount 2 [1, 0] n : ℝ) + (blockCount 2 [1, 1] n : ℝ) +
        (blockCount 2 [1, 0, 0] n : ℝ) + (blockCount 2 [1, 0, 1] n : ℝ) +
        (blockCount 2 [1, 1, 0] n : ℝ) + (blockCount 2 [1, 1, 1] n : ℝ) := by
    simp [errataSet_def]
  rw [hdig,
    blockCount_two_eq_card (by simp) hn,
    blockCount_two_eq_card (by simp) hn,
    blockCount_two_eq_card (by simp) hn,
    blockCount_two_eq_card (by simp) hn,
    blockCount_two_eq_card (by simp) hn,
    blockCount_two_eq_card (by simp) hn]
  push_cast
  rfl

private lemma patternSeq_errataSet_one : patternSeq 2 2 errataSet 1 = 1 := by
  have h0 :
      (((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 0] : List (Fin 2)).length = wordVal 2 [1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 1] : List (Fin 2)).length = wordVal 2 [1, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 0, 0] : List (Fin 2)).length =
            wordVal 2 [1, 0, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 0, 1] : List (Fin 2)).length =
            wordVal 2 [1, 0, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 1, 0] : List (Fin 2)).length =
            wordVal 2 [1, 1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 1, 1] : List (Fin 2)).length =
            wordVal 2 [1, 1, 1])).card) = 0 := by
    decide
  rw [patternSeq_def, digitalSeq_errataSet_of_lt_four (by decide), h0]
  simp

private lemma patternSeq_errataSet_two : patternSeq 2 2 errataSet 2 = -1 := by
  have h1 :
      (((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 0] : List (Fin 2)).length = wordVal 2 [1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 1] : List (Fin 2)).length = wordVal 2 [1, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 0, 0] : List (Fin 2)).length =
            wordVal 2 [1, 0, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 0, 1] : List (Fin 2)).length =
            wordVal 2 [1, 0, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 1, 0] : List (Fin 2)).length =
            wordVal 2 [1, 1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (2 / 2 ^ k) % 2 ^ ([1, 1, 1] : List (Fin 2)).length =
            wordVal 2 [1, 1, 1])).card) = 1 := by
    decide
  rw [patternSeq_def, digitalSeq_errataSet_of_lt_four (by decide), h1]
  simpa using exp_two_pi_I_one_div_two

private lemma patternSeq_errataSet_three : patternSeq 2 2 errataSet 3 = -1 := by
  have h1 :
      (((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 0] : List (Fin 2)).length = wordVal 2 [1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 1] : List (Fin 2)).length = wordVal 2 [1, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 0, 0] : List (Fin 2)).length =
            wordVal 2 [1, 0, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 0, 1] : List (Fin 2)).length =
            wordVal 2 [1, 0, 1])).card +
        ((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 1, 0] : List (Fin 2)).length =
            wordVal 2 [1, 1, 0])).card +
        ((Finset.range 2).filter
          (fun k ↦ (3 / 2 ^ k) % 2 ^ ([1, 1, 1] : List (Fin 2)).length =
            wordVal 2 [1, 1, 1])).card) = 1 := by
    decide
  rw [patternSeq_def, digitalSeq_errataSet_of_lt_four (by decide), h1]
  simpa using exp_two_pi_I_one_div_two

/-- `patternSeq 2 2 errataSet` satisfies the zero-mean property (it is period-`4` with values
`1, 1, -1, -1`). -/
theorem hasZeroMeanProperty_errataSet : HasZeroMeanProperty 2 2 errataSet := by
  have hper : ∀ n, patternSeq 2 2 errataSet (n + 4) = patternSeq 2 2 errataSet n := by
    intro n
    have h := patternSeq_periodic_of_hasEigenvalue (by decide) 2 isValidWeightedSet_errataSet
      errataSet_ne_zero hasEigenvalue_two_errataSet n
    simpa [maxWordLen_errataSet] using h
  rw [hasZeroMeanProperty_def, tendsto_cesaro_periodic_iff (by decide : 1 ≤ 4) hper,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    patternSeq_zero_right, patternSeq_errataSet_one, patternSeq_errataSet_two,
    patternSeq_errataSet_three]
  norm_num

/-- Applying the base-exponent power `patternMatrix 2 2 errataSet ^ (2 - 1)` to
`patternBlockVec 2 2 errataSet 0` yields a nonzero vector (its `0`-th coordinate equals `2`). -/
theorem pow_base_pred_mulVec_errataSet_ne_zero :
    (patternMatrix 2 2 errataSet ^ (2 - 1)) *ᵥ patternBlockVec 2 2 errataSet 0 ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero ⟨0, by rw [maxWordLen_errataSet]; decide⟩
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue (by decide) 2
      isValidWeightedSet_errataSet errataSet_ne_zero hasEigenvalue_two_errataSet,
    unweightedDeBruijnMatrix_mulVec_apply (by decide)
      (one_le_maxWordLen_of_ne_zero isValidWeightedSet_errataSet errataSet_ne_zero)] at h0
  rw [Fin.sum_univ_two] at h0
  simp only [Nat.zero_mod, zero_mul, zero_add, Fin.val_zero, Fin.val_one,
    patternBlockVec_zero_apply, patternSeq_zero_right, patternSeq_errataSet_one,
    Pi.zero_apply] at h0
  norm_num at h0

/-- Counterexample showing that replacing `maxWordLen S - 1` by `b - 1` in the spectral zero-mean
criterion fails under all standing assumptions when `b < maxWordLen S`. -/
theorem not_iff_pow_base_pred_errataSet :
    IsProperWeightedSet errataSet ∧ errataSet ≠ 0 ∧ HasZeroMeanProperty 2 2 errataSet ∧
      ¬ (¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix 2 2 errataSet)) (2 : ℂ) ∨
        (patternMatrix 2 2 errataSet ^ (2 - 1)) *ᵥ patternBlockVec 2 2 errataSet 0 = 0) :=
  ⟨isProperWeightedSet_errataSet, errataSet_ne_zero, hasZeroMeanProperty_errataSet,
    not_or.mpr ⟨not_not.mpr hasEigenvalue_two_errataSet, pow_base_pred_mulVec_errataSet_ne_zero⟩⟩

end Counterexample

/-! ### 6. Worked Examples and Non-Vacuity Benchmarks -/

section Examples

/-- Binary proper weighted set `U` assigning weight `1` to `[1]`, `[1, 0]`, and `[1, 1]`. -/
noncomputable def example2SetU : List (Fin 2) →₀ ℝ :=
  Finsupp.single [1] 1 + Finsupp.single [1, 0] 1 + Finsupp.single [1, 1] 1

/-- Unfolding formula for `example2SetU`. -/
theorem example2SetU_def :
    example2SetU =
      Finsupp.single ([1] : List (Fin 2)) 1 + Finsupp.single [1, 0] 1 +
        Finsupp.single [1, 1] 1 := rfl

/-- Pointwise evaluation of `example2SetU`. -/
@[simp, grind =]
theorem example2SetU_apply (w : List (Fin 2)) :
    example2SetU w = if w = [1] ∨ w = [1, 0] ∨ w = [1, 1] then 1 else 0 := by
  rw [example2SetU_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : w = [1]
  · subst h1; norm_num
  · by_cases h2 : w = [1, 0]
    · subst h2; norm_num
    · by_cases h3 : w = [1, 1]
      · subst h3; norm_num
      · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, h1, h2, h3]

/-- `example2SetU` is a proper weighted set. -/
theorem isProperWeightedSet_example2SetU : IsProperWeightedSet example2SetU :=
  ((isProperWeightedSet_single (by simp) 1).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)

/-- `example2SetU` is a valid weighted set. -/
theorem isValidWeightedSet_example2SetU : IsValidWeightedSet example2SetU :=
  isProperWeightedSet_example2SetU.isValidWeightedSet

/-- `example2SetU` is nonzero. -/
theorem example2SetU_ne_zero : example2SetU ≠ 0 := by
  intro h
  have hval := congrArg (fun f : List (Fin 2) →₀ ℝ ↦ f [1]) h
  simp at hval

/-- The maximum word length of `example2SetU` is `2`. -/
theorem maxWordLen_example2SetU : maxWordLen example2SetU = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxWordLen_le_iff]
    intro w hw
    have hne : example2SetU w ≠ 0 := Finsupp.mem_support_iff.mp hw
    rw [example2SetU_apply] at hne
    by_cases hmem : w = [1] ∨ w = [1, 0] ∨ w = [1, 1]
    · rcases hmem with rfl | rfl | rfl <;> decide
    · simp [hmem] at hne
  · have hmem : ([1, 0] : List (Fin 2)) ∈ example2SetU.support := by
      rw [Finsupp.mem_support_iff]
      simp
    simpa using length_le_maxWordLen hmem

private lemma firstDigitPart_example2SetU_one :
    firstDigitPart 2 example2SetU 1 = example2SetU := by
  ext w
  rw [firstDigitPart_apply_of_isProperWeightedSet isProperWeightedSet_example2SetU,
    example2SetU_apply]
  split_ifs with hhead hmem hmem
  · rfl
  · rfl
  · rcases hmem with rfl | rfl | rfl <;> simp at hhead
  · rfl

private lemma patternPhaseVec_example2SetU (s : Fin 2)
    (y : Fin (2 ^ maxWordLen example2SetU)) :
    patternPhaseVec 2 2 example2SetU s y = 1 := by
  rw [patternPhaseVec_def]
  split_ifs with hs
  · rfl
  · have hs1 : s = 1 := Fin.ext (by omega)
    let j : ℕ := y.1
    have hj4 : j < 4 := by simpa [j, maxWordLen_example2SetU] using y.2
    change windowPhase 2 2 (firstDigitPart 2 example2SetU s) (2 ^ maxWordLen example2SetU) j = 1
    rw [hs1, firstDigitPart_example2SetU_one, maxWordLen_example2SetU, example2SetU_def,
      windowPhase_add, windowPhase_add,
      windowPhase_single_pow (by decide) 2 [1] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 0] 1 (by decide) j,
      windowPhase_single_pow (by decide) 2 [1, 1] 1 (by decide) j]
    have hdiv4 : j / 4 = 0 := Nat.div_eq_of_lt hj4
    have hdiv2 : j / 2 = 0 ∨ j / 2 = 1 := by omega
    rcases hdiv2 with h | h <;>
      simp [wordVal_def, hdiv4, h, exp_two_pi_I_one_div_two]

/-- `2` is an eigenvalue of `patternMatrix 2 2 example2SetU`. -/
theorem hasEigenvalue_two_example2SetU :
    Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix 2 2 example2SetU)) (2 : ℂ) :=
  (hasEigenvalue_patternMatrix_iff (by decide) 2 isValidWeightedSet_example2SetU
    example2SetU_ne_zero).mpr patternPhaseVec_example2SetU

/-- The transition matrix `patternMatrix 2 2 example2SetU` equals the `4 × 4` unweighted binary
de Bruijn matrix. -/
theorem patternMatrix_example2SetU :
    patternMatrix 2 2 example2SetU = unweightedDeBruijnMatrix 2 (maxWordLen example2SetU) :=
  patternMatrix_eq_unweightedDeBruijnMatrix_of_hasEigenvalue (by decide) 2
    isValidWeightedSet_example2SetU example2SetU_ne_zero hasEigenvalue_two_example2SetU

private lemma patternSeq_example2SetU_one : patternSeq 2 2 example2SetU 1 = -1 := by
  have hdig : digitalSeq 2 example2SetU 1 =
      (blockCount 2 [1] 1 : ℝ) + (blockCount 2 [1, 0] 1 : ℝ) + (blockCount 2 [1, 1] 1 : ℝ) := by
    simp [example2SetU_def]
  rw [patternSeq_def, hdig,
    blockCount_two_eq_card (by simp) (by decide),
    blockCount_two_eq_card (by simp) (by decide),
    blockCount_two_eq_card (by simp) (by decide)]
  have h1 : ((Finset.range 2).filter
      (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1] : List (Fin 2)).length = wordVal 2 [1])).card = 1 := by
    decide
  have h10 : ((Finset.range 2).filter
      (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 0] : List (Fin 2)).length = wordVal 2 [1, 0])).card = 0 := by
    decide
  have h11 : ((Finset.range 2).filter
      (fun k ↦ (1 / 2 ^ k) % 2 ^ ([1, 1] : List (Fin 2)).length = wordVal 2 [1, 1])).card = 0 := by
    decide
  rw [h1, h10, h11]
  simpa using exp_two_pi_I_one_div_two

/-- `patternSeq 2 2 example2SetU` is the `(1, -1)`-periodic alternating sequence `(-1) ^ n`. -/
theorem patternSeq_example2SetU (n : ℕ) :
    patternSeq 2 2 example2SetU n = (-1 : ℂ) ^ n := by
  have hper : ∀ k, patternSeq 2 2 example2SetU (k + 2) = patternSeq 2 2 example2SetU k := by
    intro k
    have h := patternSeq_periodic_of_hasEigenvalue (by decide) 2 isValidWeightedSet_example2SetU
      example2SetU_ne_zero hasEigenvalue_two_example2SetU k
    simpa [maxWordLen_example2SetU] using h
  have hpair : ∀ k, patternSeq 2 2 example2SetU k = (-1 : ℂ) ^ k ∧
      patternSeq 2 2 example2SetU (k + 1) = (-1 : ℂ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simp, by simpa using patternSeq_example2SetU_one⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hper k, ih.1, pow_succ, pow_succ]
      ring
  exact (hpair n).1

/-- The initial block vector `patternBlockVec 2 2 example2SetU 0` has entries `(-1) ^ j.1`
(explicitly `(1, -1, 1, -1)`). -/
theorem patternBlockVec_zero_example2SetU (j : Fin (2 ^ maxWordLen example2SetU)) :
    patternBlockVec 2 2 example2SetU 0 j = (-1 : ℂ) ^ j.1 := by
  rw [patternBlockVec_zero_apply, patternSeq_example2SetU]

/-- `patternMatrix 2 2 example2SetU` annihilates `patternBlockVec 2 2 example2SetU 0`. -/
theorem patternMatrix_mulVec_zero_example2SetU :
    patternMatrix 2 2 example2SetU *ᵥ patternBlockVec 2 2 example2SetU 0 = 0 := by
  ext x
  rw [patternMatrix_example2SetU,
    unweightedDeBruijnMatrix_mulVec_apply (by decide)
      (one_le_maxWordLen_of_ne_zero isValidWeightedSet_example2SetU example2SetU_ne_zero),
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, add_zero, patternBlockVec_zero_example2SetU,
    Pi.zero_apply, pow_succ, pow_mul]
  ring

/-- `patternSeq 2 2 example2SetU` satisfies the zero-mean property. -/
theorem hasZeroMeanProperty_example2SetU : HasZeroMeanProperty 2 2 example2SetU := by
  rw [hasZeroMeanProperty_iff (by decide) 2 isValidWeightedSet_example2SetU example2SetU_ne_zero]
  right
  simpa [maxWordLen_example2SetU] using patternMatrix_mulVec_zero_example2SetU

/-- Ternary proper weighted set `S` assigning weight `1` to `[1]`, `[1, 0]`, `[1, 2]` and weight
`2` to `[1, 1]`, `[2, 2]`. -/
noncomputable def example1SetS : List (Fin 3) →₀ ℝ :=
  Finsupp.single [1] 1 + Finsupp.single [1, 0] 1 + Finsupp.single [1, 2] 1 +
    Finsupp.single [1, 1] 2 + Finsupp.single [2, 2] 2

/-- Unfolding formula for `example1SetS`. -/
theorem example1SetS_def :
    example1SetS =
      Finsupp.single ([1] : List (Fin 3)) 1 + Finsupp.single [1, 0] 1 +
        Finsupp.single [1, 2] 1 + Finsupp.single [1, 1] 2 + Finsupp.single [2, 2] 2 := rfl

/-- Pointwise evaluation of `example1SetS`. -/
@[simp, grind =]
theorem example1SetS_apply (w : List (Fin 3)) :
    example1SetS w =
      if w = [1] ∨ w = [1, 0] ∨ w = [1, 2] then 1
      else if w = [1, 1] ∨ w = [2, 2] then 2
      else 0 := by
  rw [example1SetS_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : w = [1]
  · subst h1; norm_num
  · by_cases h2 : w = [1, 0]
    · subst h2; norm_num
    · by_cases h3 : w = [1, 2]
      · subst h3; norm_num
      · by_cases h4 : w = [1, 1]
        · subst h4; norm_num
        · by_cases h5 : w = [2, 2]
          · subst h5; norm_num
          · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, h1, h2, h3, h4, h5]

/-- Digit-`1` component `S₁` of `example1SetS`, assigning weight `1` to `[1]`, `[1, 0]`, `[1, 2]`
and weight `2` to `[1, 1]`. -/
noncomputable def example1SetS1 : List (Fin 3) →₀ ℝ :=
  Finsupp.single [1] 1 + Finsupp.single [1, 0] 1 + Finsupp.single [1, 2] 1 +
    Finsupp.single [1, 1] 2

/-- Unfolding formula for `example1SetS1`. -/
theorem example1SetS1_def :
    example1SetS1 =
      Finsupp.single ([1] : List (Fin 3)) 1 + Finsupp.single [1, 0] 1 +
        Finsupp.single [1, 2] 1 + Finsupp.single [1, 1] 2 := rfl

/-- Pointwise evaluation of `example1SetS1`. -/
@[simp, grind =]
theorem example1SetS1_apply (w : List (Fin 3)) :
    example1SetS1 w =
      if w = [1] ∨ w = [1, 0] ∨ w = [1, 2] then 1
      else if w = [1, 1] then 2
      else 0 := by
  rw [example1SetS1_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : w = [1]
  · subst h1; norm_num
  · by_cases h2 : w = [1, 0]
    · subst h2; norm_num
    · by_cases h3 : w = [1, 2]
      · subst h3; norm_num
      · by_cases h4 : w = [1, 1]
        · subst h4; norm_num
        · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h1, h2, h3, h4]

/-- Digit-`2` component `S₂` of `example1SetS`, assigning weight `2` to `[2, 2]`. -/
noncomputable def example1SetS2 : List (Fin 3) →₀ ℝ :=
  Finsupp.single [2, 2] 2

/-- Unfolding formula for `example1SetS2`. -/
theorem example1SetS2_def :
    example1SetS2 = Finsupp.single ([2, 2] : List (Fin 3)) 2 := rfl

/-- Pointwise evaluation of `example1SetS2`. -/
@[simp, grind =]
theorem example1SetS2_apply (w : List (Fin 3)) :
    example1SetS2 w = if w = [2, 2] then 2 else 0 := by
  rw [example1SetS2_def, Finsupp.single_apply]
  by_cases h : w = [2, 2]
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `example1SetS` is a proper weighted set. -/
theorem isProperWeightedSet_example1SetS : IsProperWeightedSet example1SetS :=
  ((((isProperWeightedSet_single (by simp) 1).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 1)).add
    (isProperWeightedSet_single (by simp) 2)).add
    (isProperWeightedSet_single (by simp) 2)

/-- `example1SetS` is a valid weighted set. -/
theorem isValidWeightedSet_example1SetS : IsValidWeightedSet example1SetS :=
  isProperWeightedSet_example1SetS.isValidWeightedSet

/-- `example1SetS` is nonzero. -/
theorem example1SetS_ne_zero : example1SetS ≠ 0 := by
  intro h
  have hval := congrArg (fun f : List (Fin 3) →₀ ℝ ↦ f [1]) h
  simp at hval

/-- The maximum word length of `example1SetS` is `2`. -/
theorem maxWordLen_example1SetS : maxWordLen example1SetS = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxWordLen_le_iff]
    intro w hw
    have hne : example1SetS w ≠ 0 := Finsupp.mem_support_iff.mp hw
    rw [example1SetS_apply] at hne
    by_cases h1 : w = [1] ∨ w = [1, 0] ∨ w = [1, 2]
    · rcases h1 with rfl | rfl | rfl <;> decide
    · by_cases h2 : w = [1, 1] ∨ w = [2, 2]
      · rcases h2 with rfl | rfl <;> decide
      · simp [h1, h2] at hne
  · have hmem : ([2, 2] : List (Fin 3)) ∈ example1SetS.support := by
      rw [Finsupp.mem_support_iff]
      simp
    simpa using length_le_maxWordLen hmem

/-- The digit-`1` proper component of `example1SetS` is `example1SetS1`. -/
theorem firstDigitPart_example1SetS_one :
    firstDigitPart 3 example1SetS 1 = example1SetS1 := by
  ext w
  rw [firstDigitPart_apply_of_isProperWeightedSet isProperWeightedSet_example1SetS,
    example1SetS_apply, example1SetS1_apply]
  by_cases h1 : w = [1]
  · subst h1; simp
  · by_cases h2 : w = [1, 0]
    · subst h2; simp
    · by_cases h3 : w = [1, 2]
      · subst h3; simp
      · by_cases h4 : w = [1, 1]
        · subst h4; simp
        · by_cases h5 : w = [2, 2]
          · subst h5; simp
          · simp [h1, h2, h3, h4, h5]

/-- The digit-`2` proper component of `example1SetS` is `example1SetS2`. -/
theorem firstDigitPart_example1SetS_two :
    firstDigitPart 3 example1SetS 2 = example1SetS2 := by
  ext w
  rw [firstDigitPart_apply_of_isProperWeightedSet isProperWeightedSet_example1SetS,
    example1SetS_apply, example1SetS2_apply]
  by_cases h1 : w = [1]
  · subst h1; simp
  · by_cases h2 : w = [1, 0]
    · subst h2; simp
    · by_cases h3 : w = [1, 2]
      · subst h3; simp
      · by_cases h4 : w = [1, 1]
        · subst h4; simp
        · by_cases h5 : w = [2, 2]
          · subst h5; simp
          · simp [h1, h2, h3, h4, h5]

/-- `3` is not an eigenvalue of `patternMatrix 3 3 example1SetS`. -/
theorem not_hasEigenvalue_three_example1SetS :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix 3 3 example1SetS)) (3 : ℂ) := by
  intro heig
  have hall := (hasEigenvalue_patternMatrix_iff (by decide) 3 isValidWeightedSet_example1SetS
    example1SetS_ne_zero).mp heig
  have h8 : patternPhaseVec 3 3 example1SetS 2 ⟨8, by rw [maxWordLen_example1SetS]; decide⟩ = 1 :=
    hall 2 ⟨8, by rw [maxWordLen_example1SetS]; decide⟩
  rw [patternPhaseVec_def, ite_eq_right (by decide)] at h8
  change windowPhase 3 3 (firstDigitPart 3 example1SetS 2) (3 ^ maxWordLen example1SetS) 8 = 1
    at h8
  rw [firstDigitPart_example1SetS_two, example1SetS2_def, maxWordLen_example1SetS,
    windowPhase_single_pow (by decide) 3 [2, 2] 2 (by decide) 8] at h8
  simp only [List.tail_cons, List.length_singleton, Nat.reduceSub, pow_one, Nat.reduceDiv,
    wordVal_def, List.foldl_cons, zero_mul, zero_add, Fin.val_two, List.foldl_nil,
    ↓reduceIte] at h8
  have hexp :
      2 * Real.pi * Complex.I * ((2 : ℝ) : ℂ) / ((3 : ℕ) : ℂ) =
        (((Real.pi / 3 + Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp] at h8
  have hre := congrArg Complex.re h8
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_add_pi, Real.cos_pi_div_three] at hre
  norm_num at hre

/-- `patternSeq 3 3 example1SetS` satisfies the zero-mean property. -/
theorem hasZeroMeanProperty_example1SetS : HasZeroMeanProperty 3 3 example1SetS :=
  hasZeroMeanProperty_of_not_hasEigenvalue (by decide) 3 isValidWeightedSet_example1SetS
    example1SetS_ne_zero not_hasEigenvalue_three_example1SetS

/-- Negative benchmark witnessing the false direction of `hasZeroMeanProperty_iff`: the weighted
set `(2 : ℝ) • Finsupp.single [1] 1` in base `b = 2, m = 2` is proper and nonzero, has eigenvalue
`2` with non-vanishing initial block vector, and fails `HasZeroMeanProperty`. -/
theorem not_hasZeroMeanProperty_two_two_double_one :
    ¬ HasZeroMeanProperty 2 2 ((2 : ℝ) • Finsupp.single ([1] : List (Fin 2)) 1) := by
  let S : List (Fin 2) →₀ ℝ := (2 : ℝ) • Finsupp.single ([1] : List (Fin 2)) 1
  have hS_eq : S = Finsupp.single ([1] : List (Fin 2)) 2 := by
    simp [S, Finsupp.smul_single]
  have hprop : IsProperWeightedSet S := (isProperWeightedSet_single (by simp) 1).smul 2
  have hvalid : IsValidWeightedSet S := hprop.isValidWeightedSet
  have hne : S ≠ 0 := by
    intro h
    have hval := congrArg (fun f : List (Fin 2) →₀ ℝ ↦ f [1]) h
    simp [hS_eq] at hval
  have hlen : maxWordLen S = 1 := by
    refine le_antisymm ?_ (one_le_maxWordLen_of_ne_zero hvalid hne)
    rw [hS_eq]
    exact maxWordLen_single_le [1] 2
  have hfirst1 : firstDigitPart 2 S 1 = S := by
    ext w
    rw [firstDigitPart_apply_of_isProperWeightedSet hprop, hS_eq, Finsupp.single_apply]
    by_cases hw : ([1] : List (Fin 2)) = w
    · subst hw; simp
    · simp [hw]
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (patternMatrix 2 2 S)) (2 : ℂ) := by
    refine (hasEigenvalue_patternMatrix_iff (by decide) 2 hvalid hne).mpr fun s y ↦ ?_
    rw [patternPhaseVec_def]
    split_ifs with hs
    · rfl
    · have hs1 : s = 1 := Fin.ext (by omega)
      let j : ℕ := y.1
      have hj2 : j < 2 := by simpa [j, hlen] using y.2
      change windowPhase 2 2 (firstDigitPart 2 S s) (2 ^ maxWordLen S) j = 1
      rw [hs1, hfirst1, hlen, hS_eq,
        windowPhase_single_pow (by decide) 2 [1] 2 (by decide) j]
      have hdiv2 : j / 2 = 0 := Nat.div_eq_of_lt hj2
      simp [wordVal_def, hdiv2]
  have hvec_ne : (patternMatrix 2 2 S ^ (maxWordLen S - 1)) *ᵥ patternBlockVec 2 2 S 0 ≠ 0 := by
    have hexp : maxWordLen S - 1 = 0 := by omega
    rw [hexp, pow_zero, Matrix.one_mulVec]
    intro hzero
    have h0 := congr_fun hzero ⟨0, by rw [hlen]; decide⟩
    simp only [patternBlockVec_zero_apply, patternSeq_zero_right, Pi.zero_apply] at h0
    exact one_ne_zero h0
  rw [hasZeroMeanProperty_iff (by decide) 2 hvalid hne]
  exact not_or.mpr ⟨not_not.mpr heig, hvec_ne⟩

end Examples

end GeneralizedPatternSequence
