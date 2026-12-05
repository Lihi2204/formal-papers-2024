module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07552.ModularWords
public import Mathlib.Algebra.ContinuedFractions.Basic

import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.ContinuedFractions.Translations

/-!
# Generalized Continued Fractions and Saddle-Point Proliferation

Formalization of Section 6 (`MM01111.tex`, lines 663–764) of *Landscape of Modular Cosmology*
(`arXiv:2411.07552v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Generalized minus continued fractions**: `minusContFract`, its positivity on `ℍ`
  (`minusContFract_im_pos`, `minusContFract_ne_zero`), equivalence with the Möbius action of
  `wordSL2Z` (`wordSL2Z_smul_eq_minusContFract`, `MM01111.tex:685–708`), and connection to Mathlib's
  `GenContFract ℂ` (`minusGenContFract`, `minusGenContFract_convs'`).
* **General saddle-point proliferation**: `bottom_row_sq_sum_pos`, `sl2Z_smul_I_div`,
  `sl2Z_smul_I_coe`, rationality of coordinates (`sl2Z_smul_I_re`, `sl2Z_smul_I_im`,
  `sl2Z_smul_I_isRational`, `MM01111.tex:716–724`), and `saddlePointWord` combining the continued
  fraction and rational formulas (`exists_saddlePointWord_eq`).
* **Explicit saddle-point families and examples**:
  - `wordSL2Z [n]` (`wordSL2Z_singleton_smul_I`, `n = 0, ±1, ±2`);
  - `wordSL2Z [0, q₁]` (`wordSL2Z_pair_zero_smul_I`, `q₁ = ∓1, ∓2, ∓3`);
  - `wordSL2Z [0, ±k, ∓1]` (`wordSL2Z_triple_pos_neg_smul_I`, `wordSL2Z_triple_neg_pos_smul_I`,
    `k = 1, 2, 3, 4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open UpperHalfPlane
open scoped MatrixGroups

section MinusContinuedFractions

/-- Explicit matrix entries of the translation power `modU ^ q` in `SL(2, ℤ)`. -/
theorem modU_zpow_coe (q : ℤ) :
    ((modU ^ q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, q; 0, 1] := by
  rw [modU_def, ModularGroup.coe_T_zpow]

/-- Explicit matrix entries of the generator block `modV * modU ^ q` in `SL(2, ℤ)`. -/
theorem modV_mul_modU_zpow_coe (q : ℤ) :
    ((modV * modU ^ q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, q] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, modV_coe, modU_zpow_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Möbius action of the generator block `modV * modU ^ q` on `ℍ`. -/
theorem modV_mul_modU_zpow_smul (q : ℤ) (τ : ℍ) :
    (((modV * modU ^ q) • τ : ℍ) : ℂ) = -1 / ((q : ℂ) + τ) := by
  rw [mul_smul, modV_smul, modU_zpow_smul, add_comm]

/-- Generalized minus continued fraction `q₀ - 1 / (q₁ - 1 / (... - 1 / (qₙ + τ₀)))`. -/
def minusContFract (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) : ℂ :=
  match qs with
  | [] => (q₀ : ℂ) + τ₀
  | q₁ :: rest => (q₀ : ℂ) - (minusContFract q₁ rest τ₀)⁻¹

/-- Explicit definition of `minusContFract`. -/
theorem minusContFract_def (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) :
    minusContFract q₀ qs τ₀ =
      match qs with
      | [] => (q₀ : ℂ) + τ₀
      | q₁ :: rest => (q₀ : ℂ) - (minusContFract q₁ rest τ₀)⁻¹ := by
  cases qs <;> rfl

/-- Evaluation of `minusContFract` on an empty tail. -/
@[simp]
theorem minusContFract_nil (q₀ : ℤ) (τ₀ : ℂ) :
    minusContFract q₀ [] τ₀ = (q₀ : ℂ) + τ₀ := by
  rfl

/-- Evaluation of `minusContFract` on a nonempty tail `q₁ :: rest`. -/
@[simp]
theorem minusContFract_cons (q₀ q₁ : ℤ) (rest : List ℤ) (τ₀ : ℂ) :
    minusContFract q₀ (q₁ :: rest) τ₀ =
      (q₀ : ℂ) - (minusContFract q₁ rest τ₀)⁻¹ := by
  rfl

/-- Any complex point with strictly positive imaginary part remains in the upper half-plane
under `minusContFract`. -/
theorem minusContFract_im_pos_of_im_pos (q₀ : ℤ) (qs : List ℤ) {z : ℂ} (hz : 0 < z.im) :
    0 < (minusContFract q₀ qs z).im := by
  induction qs generalizing q₀ with
  | nil =>
    simpa [minusContFract_nil] using hz
  | cons q₁ rest ih =>
    have him : 0 < (minusContFract q₁ rest z).im := ih q₁
    have hne : minusContFract q₁ rest z ≠ 0 := fun h ↦ him.ne' (by simp [h])
    have hnorm : 0 < Complex.normSq (minusContFract q₁ rest z) :=
      Complex.normSq_pos.mpr hne
    simp only [minusContFract_cons, Complex.sub_im, Complex.intCast_im, zero_sub,
      Complex.inv_im, neg_div, neg_neg]
    exact div_pos him hnorm

/-- Every `minusContFract` starting at `τ₀ : ℍ` has strictly positive imaginary part. -/
theorem minusContFract_im_pos (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℍ) :
    0 < (minusContFract q₀ qs (τ₀ : ℂ)).im :=
  minusContFract_im_pos_of_im_pos q₀ qs τ₀.im_pos

/-- Every `minusContFract` starting at `τ₀ : ℍ` is nonzero, so no intermediate denominator
vanishes. -/
theorem minusContFract_ne_zero (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℍ) :
    minusContFract q₀ qs (τ₀ : ℂ) ≠ 0 := by
  intro h
  exact (minusContFract_im_pos q₀ qs τ₀).ne' (by simp [h])

/-- Equivalence between the Möbius action of `wordSL2Z (q₀ :: qs)` on `ℍ` and the generalized
minus continued fraction `minusContFract q₀ qs τ₀`. -/
theorem wordSL2Z_smul_eq_minusContFract (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℍ) :
    ((wordSL2Z (q₀ :: qs) • τ₀ : ℍ) : ℂ) = minusContFract q₀ qs (τ₀ : ℂ) := by
  induction qs generalizing q₀ with
  | nil =>
    rw [wordSL2Z_singleton, modU_zpow_smul, add_comm, minusContFract_nil]
  | cons q₁ rest ih =>
    rw [wordSL2Z_cons_cons, mul_assoc, mul_smul, mul_smul, modU_zpow_smul, modV_smul, ih q₁]
    simp only [minusContFract_cons]
    ring

/-- Linear fractional formula for the Möbius action of `wordSL2Z q` on `ℍ`. -/
theorem wordSL2Z_smul_eq_div (q : List ℤ) (τ₀ : ℍ) :
    ((wordSL2Z q • τ₀ : ℍ) : ℂ) =
      ((wordSL2Z q 0 0 : ℂ) * τ₀ + wordSL2Z q 0 1) /
        ((wordSL2Z q 1 0 : ℂ) * τ₀ + wordSL2Z q 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]

/-- Reduction of a generalized minus continued fraction on `ℍ` to the linear fractional
form `(a τ₀ + b) / (c τ₀ + d)` with `a, b, c, d` given by `wordSL2Z (q₀ :: qs)`. -/
theorem minusContFract_eq_wordSL2Z_div (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℍ) :
    minusContFract q₀ qs (τ₀ : ℂ) =
      ((wordSL2Z (q₀ :: qs) 0 0 : ℂ) * τ₀ + wordSL2Z (q₀ :: qs) 0 1) /
        ((wordSL2Z (q₀ :: qs) 1 0 : ℂ) * τ₀ + wordSL2Z (q₀ :: qs) 1 1) := by
  rw [← wordSL2Z_smul_eq_minusContFract, wordSL2Z_smul_eq_div]

/-- Determinant constraint `a * d - b * c = 1` for the matrix entries of `wordSL2Z q`. -/
theorem wordSL2Z_det (q : List ℤ) :
    wordSL2Z q 0 0 * wordSL2Z q 1 1 - wordSL2Z q 0 1 * wordSL2Z q 1 0 = 1 := by
  have h := (wordSL2Z q).det_coe
  rw [Matrix.det_fin_two] at h
  exact h

/-- Sequence of `(aᵢ, bᵢ)` pairs encoding the tail of a generalized minus continued fraction in
Mathlib's `GenContFract` format. -/
def minusPairs : List ℤ → ℂ → List (GenContFract.Pair ℂ)
  | [], _ => []
  | [q], τ₀ => [⟨-1, (q : ℂ) + τ₀⟩]
  | q :: q' :: rest, τ₀ => ⟨-1, (q : ℂ)⟩ :: minusPairs (q' :: rest) τ₀

/-- Explicit definition of `minusPairs`. -/
theorem minusPairs_def (qs : List ℤ) (τ₀ : ℂ) :
    minusPairs qs τ₀ =
      match qs with
      | [] => []
      | [q] => [⟨-1, (q : ℂ) + τ₀⟩]
      | q :: q' :: rest => ⟨-1, (q : ℂ)⟩ :: minusPairs (q' :: rest) τ₀ := by
  cases qs with
  | nil => rfl
  | cons q rest => cases rest <;> rfl

/-- Evaluation of `minusPairs` on the empty list. -/
@[simp]
theorem minusPairs_nil (τ₀ : ℂ) : minusPairs [] τ₀ = [] := by
  rfl

/-- Evaluation of `minusPairs` on a singleton list `[q]`. -/
@[simp]
theorem minusPairs_singleton (q : ℤ) (τ₀ : ℂ) :
    minusPairs [q] τ₀ = [⟨-1, (q : ℂ) + τ₀⟩] := by
  rfl

/-- Evaluation of `minusPairs` on a list of length at least two. -/
@[simp]
theorem minusPairs_cons_cons (q q' : ℤ) (rest : List ℤ) (τ₀ : ℂ) :
    minusPairs (q :: q' :: rest) τ₀ = ⟨-1, (q : ℂ)⟩ :: minusPairs (q' :: rest) τ₀ := by
  rfl

/-- The pair list `minusPairs qs τ₀` has the same length as `qs`. -/
theorem minusPairs_length (qs : List ℤ) (τ₀ : ℂ) : (minusPairs qs τ₀).length = qs.length := by
  match qs with
  | [] => simp
  | [q] => simp
  | q :: q' :: rest =>
    simp [minusPairs_length (q' :: rest) τ₀]

/-- Mathlib `GenContFract ℂ` encoding of the finite generalized minus continued fraction
`minusContFract q₀ qs τ₀`. -/
def minusGenContFract (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) : GenContFract ℂ :=
  match qs with
  | [] => GenContFract.ofInteger ((q₀ : ℂ) + τ₀)
  | _ :: _ => ⟨(q₀ : ℂ), Stream'.Seq.ofList (minusPairs qs τ₀)⟩

/-- Explicit definition of `minusGenContFract`. -/
theorem minusGenContFract_def (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) :
    minusGenContFract q₀ qs τ₀ =
      match qs with
      | [] => GenContFract.ofInteger ((q₀ : ℂ) + τ₀)
      | _ :: _ => ⟨(q₀ : ℂ), Stream'.Seq.ofList (minusPairs qs τ₀)⟩ := by
  rfl

/-- Evaluation of `minusGenContFract` on an empty tail. -/
@[simp]
theorem minusGenContFract_nil (q₀ : ℤ) (τ₀ : ℂ) :
    minusGenContFract q₀ [] τ₀ = GenContFract.ofInteger ((q₀ : ℂ) + τ₀) := by
  rfl

/-- Evaluation of `minusGenContFract` on a nonempty tail `q₁ :: rest`. -/
@[simp]
theorem minusGenContFract_cons (q₀ q₁ : ℤ) (rest : List ℤ) (τ₀ : ℂ) :
    minusGenContFract q₀ (q₁ :: rest) τ₀ =
      ⟨(q₀ : ℂ), Stream'.Seq.ofList (minusPairs (q₁ :: rest) τ₀)⟩ := by
  rfl

/-- The finite generalized continued fraction `minusGenContFract q₀ qs τ₀` terminates at
position `qs.length`. -/
theorem minusGenContFract_terminatedAt (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) :
    (minusGenContFract q₀ qs τ₀).TerminatedAt qs.length := by
  cases qs with
  | nil =>
    change (GenContFract.ofInteger ((q₀ : ℂ) + τ₀)).s.TerminatedAt 0
    simp [Stream'.Seq.TerminatedAt, GenContFract.ofInteger]
  | cons q₁ rest =>
    rw [minusGenContFract_cons]
    change (Stream'.Seq.ofList (minusPairs (q₁ :: rest) τ₀)).TerminatedAt (q₁ :: rest).length
    rw [← minusPairs_length (q₁ :: rest) τ₀]
    exact Stream'.Seq.terminatedAt_ofList (minusPairs (q₁ :: rest) τ₀)

/-- Direct convergent `convs'` of `minusGenContFract q₀ qs τ₀` at length `qs.length` coincides
with `minusContFract q₀ qs τ₀`. -/
theorem minusGenContFract_convs'_length (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) :
    (minusGenContFract q₀ qs τ₀).convs' qs.length = minusContFract q₀ qs τ₀ := by
  induction qs generalizing q₀ with
  | nil =>
    simp [GenContFract.convs', GenContFract.ofInteger]
  | cons q₁ rest ih =>
    cases rest with
    | nil =>
      rw [minusGenContFract_cons, minusPairs_singleton, List.length_singleton,
        minusContFract_cons, minusContFract_nil, GenContFract.convs', Stream'.Seq.ofList_cons,
        GenContFract.convs'Aux_succ_some (Stream'.Seq.head_cons _ _)]
      simp only [Stream'.Seq.tail_cons, Stream'.Seq.ofList_nil,
        GenContFract.zeroth_conv'Aux_eq_zero, add_zero]
      ring
    | cons q₂ rest' =>
      have hsub :
          (q₁ : ℂ) +
              GenContFract.convs'Aux (Stream'.Seq.ofList (minusPairs (q₂ :: rest') τ₀))
                (q₂ :: rest').length =
            minusContFract q₁ (q₂ :: rest') τ₀ := by
        simpa [GenContFract.convs'] using ih q₁
      rw [minusGenContFract_cons, minusPairs_cons_cons, List.length_cons,
        minusContFract_cons, GenContFract.convs', Stream'.Seq.ofList_cons,
        GenContFract.convs'Aux_succ_some (Stream'.Seq.head_cons _ _)]
      simp only [Stream'.Seq.tail_cons]
      rw [hsub]
      ring

/-- Every direct convergent `convs' n` with `qs.length ≤ n` of `minusGenContFract q₀ qs τ₀`
equals `minusContFract q₀ qs τ₀`. -/
theorem minusGenContFract_convs' (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℂ) {n : ℕ}
    (hn : qs.length ≤ n) :
    (minusGenContFract q₀ qs τ₀).convs' n = minusContFract q₀ qs τ₀ := by
  rw [GenContFract.convs'_stable_of_terminated hn (minusGenContFract_terminatedAt q₀ qs τ₀),
    minusGenContFract_convs'_length]

/-- Every direct convergent `convs' n` (`qs.length ≤ n`) of `minusGenContFract q₀ qs (τ₀ : ℂ)`
matches the Möbius action of `wordSL2Z (q₀ :: qs)` on `τ₀ : ℍ`. -/
theorem wordSL2Z_smul_eq_minusGenContFract_convs' (q₀ : ℤ) (qs : List ℤ) (τ₀ : ℍ) {n : ℕ}
    (hn : qs.length ≤ n) :
    ((wordSL2Z (q₀ :: qs) • τ₀ : ℍ) : ℂ) =
      (minusGenContFract q₀ qs (τ₀ : ℂ)).convs' n := by
  rw [wordSL2Z_smul_eq_minusContFract, minusGenContFract_convs' q₀ qs (τ₀ : ℂ) hn]

end MinusContinuedFractions

section SaddlePointProliferation

/-- The sum of squares of the bottom row of any matrix in `SL(2, ℤ)` is at least `1`. -/
theorem one_le_bottom_row_sq_sum (g : SL(2, ℤ)) : (1 : ℤ) ≤ g 1 0 ^ 2 + g 1 1 ^ 2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact h
  have hnonneg : 0 ≤ g 1 0 ^ 2 + g 1 1 ^ 2 := by positivity
  by_contra hlt
  have hle0 : g 1 0 ^ 2 + g 1 1 ^ 2 ≤ 0 := by omega
  have h0 : g 1 0 ^ 2 + g 1 1 ^ 2 = 0 := le_antisymm hle0 hnonneg
  have hc0 : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hd0 : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  rw [hc0, hd0, mul_zero, mul_zero, sub_self] at hdet
  omega

/-- The sum of squares of the bottom row of any matrix in `SL(2, ℤ)` is strictly positive. -/
theorem bottom_row_sq_sum_pos (g : SL(2, ℤ)) : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 :=
  lt_of_lt_of_le one_pos (one_le_bottom_row_sq_sum g)

/-- Quotient formula for the Möbius image of `UpperHalfPlane.I` under any `g : SL(2, ℤ)`. -/
theorem sl2Z_smul_I_div (g : SL(2, ℤ)) :
    ((g • UpperHalfPlane.I : ℍ) : ℂ) =
      (Complex.I * g 0 0 + g 0 1) / (Complex.I * g 1 0 + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, coe_I]
  ring_nf

/-- Explicit real-imaginary separation for the Möbius image of `UpperHalfPlane.I` under any
`g : SL(2, ℤ)`. -/
theorem sl2Z_smul_I_coe (g : SL(2, ℤ)) :
    ((g • UpperHalfPlane.I : ℍ) : ℂ) =
      ((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) +
        Complex.I / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hden2 : ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (bottom_row_sq_sum_pos g).ne'
  have hden1 : Complex.I * (g 1 0 : ℂ) + g 1 1 ≠ 0 := by
    intro hzero
    apply hden2
    have hmul :
        (Complex.I * (g 1 0 : ℂ) + g 1 1) * (-Complex.I * (g 1 0 : ℂ) + g 1 1) =
          ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hzero, zero_mul] at hmul
    exact hmul.symm
  rw [sl2Z_smul_I_div, ← add_div, div_eq_div_iff hden1 hden2]
  calc
    (Complex.I * (g 0 0 : ℂ) + g 0 1) * ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ)
        = (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) +
              Complex.I * ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0)) *
            (Complex.I * (g 1 0 : ℂ) + g 1 1) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) + Complex.I) *
          (Complex.I * (g 1 0 : ℂ) + g 1 1) := by
        rw [hdet, mul_one]

/-- Rationality formula for the real part of `g • UpperHalfPlane.I` for any `g : SL(2, ℤ)`. -/
theorem sl2Z_smul_I_re (g : SL(2, ℤ)) :
    (g • UpperHalfPlane.I).re =
      (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℚ) / (g 1 0 ^ 2 + g 1 1 ^ 2 : ℚ) : ℚ) : ℝ) := by
  have hre := congrArg Complex.re (sl2Z_smul_I_coe g)
  rw [coe_re, Complex.add_re] at hre
  have hterm1 :
      (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ)).re =
        ((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℝ) / (g 1 0 ^ 2 + g 1 1 ^ 2 : ℝ)) := by
    norm_cast
  have hterm2 : (Complex.I / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ)).re = 0 := by
    rw [show ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) = (((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) : ℂ) by
      norm_cast]
    rw [Complex.div_ofReal_re, Complex.I_re, zero_div]
  rw [hre, hterm1, hterm2, add_zero]
  push_cast
  rfl

/-- Rationality formula for the imaginary part of `g • UpperHalfPlane.I` for any
`g : SL(2, ℤ)`. -/
theorem sl2Z_smul_I_im (g : SL(2, ℤ)) :
    (g • UpperHalfPlane.I).im = (((1 : ℚ) / (g 1 0 ^ 2 + g 1 1 ^ 2 : ℚ) : ℚ) : ℝ) := by
  have him := congrArg Complex.im (sl2Z_smul_I_coe g)
  rw [coe_im, Complex.add_im] at him
  have hterm1 :
      (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ)).im = 0 := by
    rw [show ((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℂ) =
      (((g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℤ) : ℝ) : ℂ) by norm_cast]
    rw [show ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) = (((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) : ℂ) by
      norm_cast]
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  have hterm2 :
      (Complex.I / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ)).im =
        1 / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) := by
    rw [show ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℂ) = (((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) : ℂ) by
      norm_cast]
    rw [Complex.div_ofReal_im, Complex.I_im]
  rw [him, hterm1, hterm2, zero_add]
  push_cast
  rfl

/-- Both Cartesian coordinates of `g • UpperHalfPlane.I` are rational numbers for every
`g : SL(2, ℤ)`. -/
theorem sl2Z_smul_I_isRational (g : SL(2, ℤ)) :
    ∃ x y : ℚ, (g • UpperHalfPlane.I).re = x ∧ (g • UpperHalfPlane.I).im = y :=
  ⟨(g 0 1 * g 1 1 + g 0 0 * g 1 0 : ℚ) / (g 1 0 ^ 2 + g 1 1 ^ 2 : ℚ),
    (1 : ℚ) / (g 1 0 ^ 2 + g 1 1 ^ 2 : ℚ), sl2Z_smul_I_re g, sl2Z_smul_I_im g⟩

/-- Saddle point generated from `UpperHalfPlane.I` by the modular word `wordSL2Z (q₀ :: qs)`. -/
def saddlePointWord (q₀ : ℤ) (qs : List ℤ) : ℍ :=
  wordSL2Z (q₀ :: qs) • UpperHalfPlane.I

/-- Explicit definition of `saddlePointWord`. -/
theorem saddlePointWord_def (q₀ : ℤ) (qs : List ℤ) :
    saddlePointWord q₀ qs = wordSL2Z (q₀ :: qs) • UpperHalfPlane.I := by
  rfl

/-- Continued fraction formula for `saddlePointWord`. -/
theorem saddlePointWord_coe_eq_minusContFract (q₀ : ℤ) (qs : List ℤ) :
    ((saddlePointWord q₀ qs : ℍ) : ℂ) = minusContFract q₀ qs Complex.I := by
  rw [saddlePointWord_def, wordSL2Z_smul_eq_minusContFract, coe_I]

/-- Separated rational-denominator complex form of `saddlePointWord`. -/
theorem saddlePointWord_coe_eq_rational (q₀ : ℤ) (qs : List ℤ) :
    ((saddlePointWord q₀ qs : ℍ) : ℂ) =
      ((wordSL2Z (q₀ :: qs) 0 1 * wordSL2Z (q₀ :: qs) 1 1 +
          wordSL2Z (q₀ :: qs) 0 0 * wordSL2Z (q₀ :: qs) 1 0 : ℤ) : ℂ) /
          ((wordSL2Z (q₀ :: qs) 1 0 ^ 2 + wordSL2Z (q₀ :: qs) 1 1 ^ 2 : ℤ) : ℂ) +
        Complex.I / ((wordSL2Z (q₀ :: qs) 1 0 ^ 2 + wordSL2Z (q₀ :: qs) 1 1 ^ 2 : ℤ) : ℂ) := by
  rw [saddlePointWord_def, sl2Z_smul_I_coe]

/-- Rational formula for the real part of `saddlePointWord`. -/
theorem saddlePointWord_re (q₀ : ℤ) (qs : List ℤ) :
    (saddlePointWord q₀ qs).re =
      (((wordSL2Z (q₀ :: qs) 0 1 * wordSL2Z (q₀ :: qs) 1 1 +
          wordSL2Z (q₀ :: qs) 0 0 * wordSL2Z (q₀ :: qs) 1 0 : ℚ) /
          (wordSL2Z (q₀ :: qs) 1 0 ^ 2 + wordSL2Z (q₀ :: qs) 1 1 ^ 2 : ℚ) : ℚ) : ℝ) := by
  rw [saddlePointWord_def, sl2Z_smul_I_re]

/-- Rational formula for the imaginary part of `saddlePointWord`. -/
theorem saddlePointWord_im (q₀ : ℤ) (qs : List ℤ) :
    (saddlePointWord q₀ qs).im =
      (((1 : ℚ) / (wordSL2Z (q₀ :: qs) 1 0 ^ 2 + wordSL2Z (q₀ :: qs) 1 1 ^ 2 : ℚ) : ℚ) : ℝ) := by
  rw [saddlePointWord_def, sl2Z_smul_I_im]

/-- Every `saddlePointWord q₀ qs` has rational real and imaginary parts. -/
theorem saddlePointWord_isRational (q₀ : ℤ) (qs : List ℤ) :
    ∃ x y : ℚ, (saddlePointWord q₀ qs).re = x ∧ (saddlePointWord q₀ qs).im = y := by
  rw [saddlePointWord_def]
  exact sl2Z_smul_I_isRational (wordSL2Z (q₀ :: qs))

/-- Every modular image `g • UpperHalfPlane.I` (`g : SL(2, ℤ)`) is realized by some
`saddlePointWord q₀ qs`. -/
theorem exists_saddlePointWord_eq (g : SL(2, ℤ)) :
    ∃ q₀ : ℤ, ∃ qs : List ℤ, saddlePointWord q₀ qs = g • UpperHalfPlane.I := by
  obtain ⟨q, hq, rfl⟩ := exists_wordSL2Z_eq g
  cases q with
  | nil => exact absurd rfl hq
  | cons q₀ qs => exact ⟨q₀, qs, rfl⟩

end SaddlePointProliferation

section ExplicitFamilies

/-- Matrix entries of `wordSL2Z [n]`. -/
theorem wordSL2Z_singleton_coe (n : ℤ) :
    ((wordSL2Z [n] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
  rw [wordSL2Z_singleton, modU_zpow_coe]

/-- Explicit saddle point for `wordSL2Z [n]`: `n + i`. -/
theorem wordSL2Z_singleton_smul_I (n : ℤ) :
    ((wordSL2Z [n] • UpperHalfPlane.I : ℍ) : ℂ) = (n : ℂ) + Complex.I := by
  rw [wordSL2Z_smul_eq_minusContFract, minusContFract_nil, coe_I]

/-- Explicit real and imaginary parts of `saddlePointWord n []`. -/
theorem saddlePointWord_singleton_re_im (n : ℤ) :
    (saddlePointWord n []).re = n ∧ (saddlePointWord n []).im = 1 := by
  have h := congrArg Complex.re (wordSL2Z_singleton_smul_I n)
  have hi := congrArg Complex.im (wordSL2Z_singleton_smul_I n)
  simp only [Complex.add_re, Complex.intCast_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.intCast_im, Complex.I_im, zero_add] at h hi
  exact ⟨h, hi⟩

/-- Explicit saddle points for `wordSL2Z [n]` at `n = 0, ±1, ±2`. -/
theorem saddlePointWord_example_singleton_cases :
    ((saddlePointWord 0 [] : ℍ) : ℂ) = Complex.I ∧
      ((saddlePointWord 1 [] : ℍ) : ℂ) = 1 + Complex.I ∧
      ((saddlePointWord (-1) [] : ℍ) : ℂ) = -1 + Complex.I ∧
      ((saddlePointWord 2 [] : ℍ) : ℂ) = 2 + Complex.I ∧
      ((saddlePointWord (-2) [] : ℍ) : ℂ) = -2 + Complex.I := by
  simp only [saddlePointWord_def, wordSL2Z_singleton_smul_I]
  norm_num

/-- Matrix entries of `wordSL2Z [0, q₁]`. -/
theorem wordSL2Z_pair_zero_coe (q₁ : ℤ) :
    ((wordSL2Z [0, q₁] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, q₁] := by
  rw [wordSL2Z_cons, zpow_zero, one_mul, List.map_singleton, List.prod_singleton,
    modV_mul_modU_zpow_coe]

/-- Explicit saddle point formula for `wordSL2Z [0, q₁]`: `-q₁ / (q₁^2 + 1) + i / (q₁^2 + 1)`. -/
theorem wordSL2Z_pair_zero_smul_I (q₁ : ℤ) :
    ((wordSL2Z [0, q₁] • UpperHalfPlane.I : ℍ) : ℂ) =
      -(q₁ : ℂ) / ((q₁ : ℂ) ^ 2 + 1) + Complex.I / ((q₁ : ℂ) ^ 2 + 1) := by
  rw [sl2Z_smul_I_coe]
  have hcoe := wordSL2Z_pair_zero_coe q₁
  have ha : wordSL2Z [0, q₁] 0 0 = 0 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, q₁] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, q₁] 1 0 = 1 := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, q₁] 1 1 = q₁ := congrFun (congrFun hcoe 1) 1
  rw [ha, hb, hc, hd]
  push_cast
  ring

/-- Positive-sign branch `wordSL2Z [0, -n] • I = n / (n^2 + 1) + i / (n^2 + 1)`. -/
theorem wordSL2Z_pair_zero_neg_smul_I (n : ℤ) :
    ((wordSL2Z [0, -n] • UpperHalfPlane.I : ℍ) : ℂ) =
      (n : ℂ) / ((n : ℂ) ^ 2 + 1) + Complex.I / ((n : ℂ) ^ 2 + 1) := by
  rw [wordSL2Z_pair_zero_smul_I]
  push_cast
  ring

/-- Explicit saddle points for `wordSL2Z [0, ∓n]` at `n = 1, 2, 3`:
`±1/2 + i/2`, `±2/5 + i/5`, and `±3/10 + i/10`. -/
theorem saddlePointWord_example_pair_cases :
    (((saddlePointWord 0 [-1] : ℍ) : ℂ) = 1 / 2 + Complex.I / 2 ∧
      ((saddlePointWord 0 [1] : ℍ) : ℂ) = -1 / 2 + Complex.I / 2) ∧
    (((saddlePointWord 0 [-2] : ℍ) : ℂ) = 2 / 5 + Complex.I / 5 ∧
      ((saddlePointWord 0 [2] : ℍ) : ℂ) = -2 / 5 + Complex.I / 5) ∧
    (((saddlePointWord 0 [-3] : ℍ) : ℂ) = 3 / 10 + Complex.I / 10 ∧
      ((saddlePointWord 0 [3] : ℍ) : ℂ) = -3 / 10 + Complex.I / 10) := by
  simp only [saddlePointWord_def, wordSL2Z_pair_zero_smul_I]
  norm_num

/-- Matrix entries of `wordSL2Z [0, k, -1]`. -/
theorem wordSL2Z_triple_pos_neg_coe (k : ℤ) :
    ((wordSL2Z [0, k, -1] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-1, 1; k, -(k + 1)] := by
  rw [wordSL2Z_cons, zpow_zero, one_mul, List.map_cons, List.map_singleton, List.prod_cons,
    List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, modV_mul_modU_zpow_coe,
    modV_mul_modU_zpow_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `wordSL2Z [0, -k, 1]`. -/
theorem wordSL2Z_triple_neg_pos_coe (k : ℤ) :
    ((wordSL2Z [0, -k, 1] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-1, -1; -k, -(k + 1)] := by
  rw [wordSL2Z_cons, zpow_zero, one_mul, List.map_cons, List.map_singleton, List.prod_cons,
    List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, modV_mul_modU_zpow_coe,
    modV_mul_modU_zpow_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative-sign branch for `wordSL2Z [0, k, -1] • I`:
`-(2k + 1) / (2k^2 + 2k + 1) + i / (2k^2 + 2k + 1)`. -/
theorem wordSL2Z_triple_pos_neg_smul_I (k : ℤ) :
    ((wordSL2Z [0, k, -1] • UpperHalfPlane.I : ℍ) : ℂ) =
      -(2 * (k : ℂ) + 1) / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) +
        Complex.I / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) := by
  rw [sl2Z_smul_I_coe]
  have hcoe := wordSL2Z_triple_pos_neg_coe k
  have ha : wordSL2Z [0, k, -1] 0 0 = -1 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, k, -1] 0 1 = 1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, k, -1] 1 0 = k := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, k, -1] 1 1 = -(k + 1) := congrFun (congrFun hcoe 1) 1
  rw [ha, hb, hc, hd]
  push_cast
  ring

/-- Positive-sign branch for `wordSL2Z [0, -k, 1] • I`:
`(2k + 1) / (2k^2 + 2k + 1) + i / (2k^2 + 2k + 1)`. -/
theorem wordSL2Z_triple_neg_pos_smul_I (k : ℤ) :
    ((wordSL2Z [0, -k, 1] • UpperHalfPlane.I : ℍ) : ℂ) =
      (2 * (k : ℂ) + 1) / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) +
        Complex.I / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) := by
  rw [sl2Z_smul_I_coe]
  have hcoe := wordSL2Z_triple_neg_pos_coe k
  have ha : wordSL2Z [0, -k, 1] 0 0 = -1 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, -k, 1] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, -k, 1] 1 0 = -k := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, -k, 1] 1 1 = -(k + 1) := congrFun (congrFun hcoe 1) 1
  rw [ha, hb, hc, hd]
  push_cast
  ring

/-- Explicit saddle points for `wordSL2Z [0, ∓k, ±1]` at `k = 1, 2, 3, 4`:
`±3/5 + i/5`, `±5/13 + i/13`, `±7/25 + i/25`, and `±9/41 + i/41`. -/
theorem saddlePointWord_example_triple_cases :
    (((saddlePointWord 0 [-1, 1] : ℍ) : ℂ) = 3 / 5 + Complex.I / 5 ∧
      ((saddlePointWord 0 [1, -1] : ℍ) : ℂ) = -3 / 5 + Complex.I / 5) ∧
    (((saddlePointWord 0 [-2, 1] : ℍ) : ℂ) = 5 / 13 + Complex.I / 13 ∧
      ((saddlePointWord 0 [2, -1] : ℍ) : ℂ) = -5 / 13 + Complex.I / 13) ∧
    (((saddlePointWord 0 [-3, 1] : ℍ) : ℂ) = 7 / 25 + Complex.I / 25 ∧
      ((saddlePointWord 0 [3, -1] : ℍ) : ℂ) = -7 / 25 + Complex.I / 25) ∧
    (((saddlePointWord 0 [-4, 1] : ℍ) : ℂ) = 9 / 41 + Complex.I / 41 ∧
      ((saddlePointWord 0 [4, -1] : ℍ) : ℂ) = -9 / 41 + Complex.I / 41) := by
  simp only [saddlePointWord_def, wordSL2Z_triple_neg_pos_smul_I,
    wordSL2Z_triple_pos_neg_smul_I]
  norm_num

end ExplicitFamilies

end Papers.arxiv_2411_07552
