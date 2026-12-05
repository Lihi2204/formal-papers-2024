module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16758.RasalaPolynomial

/-!
# The Polynomial Associated with a Partition (`arXiv:2410.16758`, Section 2, Part II)

This module formalizes the second part of Section 2 (`\label{PolofPart}`) of Avichai Cohen and
Shaul Zemel, *Polynomial Expressions for the Dimensions of the Representations of Symmetric Groups
and Restricted Standard Young Tableaux* (`arXiv:2410.16758`,
`main.tex`), under standard Lean axioms.

Building on Rasala's degree-`k` integer-valued polynomial `rasalaPoly μ : ℚ[X]` from
`Papers.«arxiv-2410.16758».RasalaPolynomial`, we establish integrality and low-degree vanishing of
its binomial coordinates `rasalaBinomCoeff μ` and `rasalaBinomCoeffInt μ`, define the
sign-corrected alternating binomial coefficients `altBinomCoeff μ` and `altBinomCoeffInt μ` giving
an `(ℓ(μ) + 1)`-term binomial expansion of `TauCeti.standardCount (μ.consRow (n - μ.card) _)`,
prove their corner branching recursion on non-column shapes and closed form on single-column shapes
`YoungDiagram.vertical k`, deduce strict positivity `0 < altBinomCoeff μ h` for all
`0 ≤ h ≤ μ.colLen 0`, and evaluate the benchmark hook diagram `(2, 1) ⊢ 3`.

## Main declarations

* `rasalaBinomCoeff`, `rasalaBinomCoeffInt`, `rasalaPoly_eq_sum_rasalaBinomCoeff`,
  `rasalaBinomCoeff_mem_range_intCast`, `rasalaBinomCoeff_eq_zero_of_add_colLen_lt`: binomial
  coordinates `b_{μ, h}`, integrality, and vanishing below `k - ℓ(μ)`.
* `altBinomCoeff`, `altBinomCoeffInt`, `altBinomCoeff_eq_zero_of_colLen_lt`,
  `rasalaPoly_eq_sum_altBinomCoeff`, `cast_standardCount_consRow_eq_sum_altBinomCoeff`,
  `intCast_standardCount_consRow_eq_sum_altBinomCoeffInt`: alternating coefficients `a_{μ, h}` and
  `(ℓ(μ) + 1)`-term binomial expansion.
* `altBinomCoeff_eq_sum_corners`, `altBinomCoeffInt_eq_sum_corners`: corner branching recursion for
  alternating binomial coefficients on non-column shapes.
* `rasalaPoly_vertical`, `altBinomCoeff_vertical`, `altBinomCoeffInt_vertical`,
  `altBinomCoeff_pos`, `altBinomCoeffInt_pos`, `altBinomCoeff_pos_iff`, `standardCount_twoOne`,
  `altBinomCoeff_twoOne`, `altBinomCoeffInt_twoOne`: single-column base case, strict positivity up
  to `ℓ(μ)`, and concrete `(2, 1) ⊢ 3` benchmark witness.

## Source correspondence

* `main.tex`, Section 2 (`\label{PolofPart}`, lines 175–285):
  * `\label{bdonindex}` (lines 213–220): `rasalaBinomCoeff`, `rasalaBinomCoeffInt`,
    `rasalaPoly_eq_sum_rasalaBinomCoeff`, `rasalaBinomCoeff_mem_range_intCast`,
    `rasalaBinomCoeff_eq_zero_of_add_colLen_lt`.
  * `\label{expoff}` (lines 222–226): `altBinomCoeff`, `altBinomCoeffInt`,
    `altBinomCoeff_eq_zero_of_colLen_lt`, `rasalaPoly_eq_sum_altBinomCoeff`,
    `cast_standardCount_consRow_eq_sum_altBinomCoeff`,
    `intCast_standardCount_consRow_eq_sum_altBinomCoeffInt`.
  * `\label{brcoeffs}` (lines 247–258): `altBinomCoeff_eq_sum_corners`,
    `altBinomCoeffInt_eq_sum_corners`.
  * `\label{onecol}` (lines 261–268): `rasalaPoly_vertical`, `altBinomCoeff_vertical`,
    `altBinomCoeffInt_vertical`, `altBinomCoeff_vertical_eq_ite`.
  * `\label{poscoeff}` (lines 274–284): `altBinomCoeff_pos`, `altBinomCoeffInt_pos`,
    `altBinomCoeff_pos_iff`.
  * Concrete example `(2, 1) ⊢ 3` (lines 175–177): `standardCount_twoOne`, `altBinomCoeff_twoOne`,
    `altBinomCoeffInt_twoOne`.

## Formalization notes

1. **Alternating sign prose slip (line 222)**: Line 222 writes $(-1)^{k - h} b_{\lambda, k - h}$,
   whereas `\label{expoff}`, `\label{onecol}`, and `\label{poscoeff}` use
   $(-1)^h b_{\lambda, k - h}$.
-/

public section

namespace Papers.arxiv_2410_16758

open Polynomial YoungDiagram TauCeti
open scoped BigOperators Polynomial

/-! ### Binomial coordinates `rasalaBinomCoeff` and alternating coefficients `altBinomCoeff` -/

/-- The `h`-th coordinate `b_{μ, h}` of `rasalaPoly μ` in the rational binomial polynomial basis
`TauCeti.binomialPolynomialBasis ℚ`. -/
noncomputable def rasalaBinomCoeff (μ : YoungDiagram) (h : ℕ) : ℚ :=
  (TauCeti.binomialPolynomialBasis ℚ).repr (rasalaPoly μ) h

/-- Definitional unfolding of `rasalaBinomCoeff`. -/
theorem rasalaBinomCoeff_def (μ : YoungDiagram) (h : ℕ) :
    rasalaBinomCoeff μ h = (TauCeti.binomialPolynomialBasis ℚ).repr (rasalaPoly μ) h := by
  rfl

/-- The `h`-th integral coordinate of `rasalaPoly μ` in Pólya's `ℤ`-basis
`Polynomial.intValuedIntBasis ℚ` of `Polynomial.intValued ℤ ℚ`. -/
noncomputable def rasalaBinomCoeffInt (μ : YoungDiagram) (h : ℕ) : ℤ :=
  (Polynomial.intValuedIntBasis ℚ).repr ⟨rasalaPoly μ, rasalaPoly_mem_intValued μ⟩ h

/-- Definitional unfolding of `rasalaBinomCoeffInt`. -/
theorem rasalaBinomCoeffInt_def (μ : YoungDiagram) (h : ℕ) :
    rasalaBinomCoeffInt μ h =
      (Polynomial.intValuedIntBasis ℚ).repr ⟨rasalaPoly μ, rasalaPoly_mem_intValued μ⟩ h := by
  rfl

/-- Casting `rasalaBinomCoeffInt μ h` from `ℤ` to `ℚ` yields `rasalaBinomCoeff μ h`. -/
@[scoped simp]
theorem intCast_rasalaBinomCoeffInt (μ : YoungDiagram) (h : ℕ) :
    (rasalaBinomCoeffInt μ h : ℚ) = rasalaBinomCoeff μ h := by
  rw [rasalaBinomCoeffInt_def, rasalaBinomCoeff_def,
    Polynomial.intCast_intValuedIntBasis_repr_apply, Polynomial.binomialPolynomialBasis_repr_apply]

/-- Every binomial coordinate `rasalaBinomCoeff μ h` is an integer in
`Set.range (Int.cast : ℤ → ℚ)`. -/
theorem rasalaBinomCoeff_mem_range_intCast (μ : YoungDiagram) (h : ℕ) :
    rasalaBinomCoeff μ h ∈ Set.range (Int.cast : ℤ → ℚ) :=
  ⟨rasalaBinomCoeffInt μ h, intCast_rasalaBinomCoeffInt μ h⟩

/-- Finite expansion of `rasalaPoly μ` in the binomial polynomial basis up to degree `μ.card`. -/
theorem rasalaPoly_eq_sum_rasalaBinomCoeff (μ : YoungDiagram) :
    rasalaPoly μ =
      ∑ h ∈ Finset.range (μ.card + 1),
        rasalaBinomCoeff μ h • Ring.choose (Polynomial.X : ℚ[X]) h :=
  eq_sum_range_binomialPolynomialBasis_repr_of_degree_le (degree_rasalaPoly μ).le

/-- Pointwise binomial expansion of `TauCeti.standardCount (μ.consRow (n - μ.card) _)` for
`n ≥ μ.card + μ.rowLen 0`. -/
theorem cast_standardCount_consRow_eq_sum_rasalaBinomCoeff (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) =
      ∑ h ∈ Finset.range (μ.card + 1), rasalaBinomCoeff μ h * (n.choose h : ℚ) := by
  rw [← eval_natCast_rasalaPoly μ hn]
  conv_lhs => rw [rasalaPoly_eq_sum_rasalaBinomCoeff]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat]

/-- Binomial coordinates `rasalaBinomCoeff μ h` vanish for all `h > μ.card`. -/
theorem rasalaBinomCoeff_eq_zero_of_gt {μ : YoungDiagram} {h : ℕ} (hh : μ.card < h) :
    rasalaBinomCoeff μ h = 0 := by
  rw [rasalaBinomCoeff_def, Polynomial.binomialPolynomialBasis_repr_apply]
  exact Polynomial.eval_zero_iterate_stepFwdDiff_one_eq_zero_of_natDegree_lt ℚ
    ((natDegree_rasalaPoly μ).symm ▸ hh)

/-- Integral binomial coordinates `rasalaBinomCoeffInt μ h` vanish for all `h > μ.card`. -/
theorem rasalaBinomCoeffInt_eq_zero_of_gt {μ : YoungDiagram} {h : ℕ} (hh : μ.card < h) :
    rasalaBinomCoeffInt μ h = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_rasalaBinomCoeffInt, Int.cast_zero]
  exact rasalaBinomCoeff_eq_zero_of_gt hh

/-- Binomial coordinates `rasalaBinomCoeff μ h` vanish whenever `h + μ.colLen 0 < μ.card`. -/
theorem rasalaBinomCoeff_eq_zero_of_add_colLen_lt {μ : YoungDiagram} {h : ℕ}
    (hh : h + μ.colLen 0 < μ.card) :
    rasalaBinomCoeff μ h = 0 := by
  have hall : ∀ j ≤ h, (TauCeti.binomialPolynomialBasis ℚ).repr (rasalaPoly μ) j = 0 :=
    (forall_le_binomialPolynomialBasis_repr_eq_zero_iff (rasalaPoly μ) h).mpr
      fun m hm ↦ eval_natCast_rasalaPoly_eq_zero_of_lt (by omega)
  exact hall h le_rfl

/-- Integral binomial coordinates `rasalaBinomCoeffInt μ h` vanish whenever
`h + μ.colLen 0 < μ.card`. -/
theorem rasalaBinomCoeffInt_eq_zero_of_add_colLen_lt {μ : YoungDiagram} {h : ℕ}
    (hh : h + μ.colLen 0 < μ.card) :
    rasalaBinomCoeffInt μ h = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_rasalaBinomCoeffInt, Int.cast_zero]
  exact rasalaBinomCoeff_eq_zero_of_add_colLen_lt hh

/-- The sign-corrected alternating binomial coefficient
`a_{μ, h} = (-1)^h b_{μ, μ.card - h} : ℚ` for `h ≤ μ.card` (and `0` for `h > μ.card`). -/
noncomputable def altBinomCoeff (μ : YoungDiagram) (h : ℕ) : ℚ :=
  if h ≤ μ.card then (-1 : ℚ) ^ h * rasalaBinomCoeff μ (μ.card - h) else 0

/-- Definitional unfolding of `altBinomCoeff`. -/
theorem altBinomCoeff_def (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeff μ h =
      if h ≤ μ.card then (-1 : ℚ) ^ h * rasalaBinomCoeff μ (μ.card - h) else 0 := by
  rfl

/-- For `h ≤ μ.card`, `altBinomCoeff μ h = (-1)^h * rasalaBinomCoeff μ (μ.card - h)`. -/
theorem altBinomCoeff_of_le {μ : YoungDiagram} {h : ℕ} (hh : h ≤ μ.card) :
    altBinomCoeff μ h = (-1 : ℚ) ^ h * rasalaBinomCoeff μ (μ.card - h) := by
  rw [altBinomCoeff_def, ite_eq_left hh]

/-- Inversion relation `b_{μ, μ.card - h} = (-1)^h * a_{μ, h}` for `h ≤ μ.card`. -/
theorem rasalaBinomCoeff_sub_eq {μ : YoungDiagram} {h : ℕ} (hh : h ≤ μ.card) :
    rasalaBinomCoeff μ (μ.card - h) = (-1 : ℚ) ^ h * altBinomCoeff μ h := by
  rw [altBinomCoeff_of_le hh, ← mul_assoc, ← mul_pow]
  norm_num

/-- The integer-valued alternating binomial coefficient `a_{μ, h} : ℤ`. -/
noncomputable def altBinomCoeffInt (μ : YoungDiagram) (h : ℕ) : ℤ :=
  if h ≤ μ.card then (-1 : ℤ) ^ h * rasalaBinomCoeffInt μ (μ.card - h) else 0

/-- Definitional unfolding of `altBinomCoeffInt`. -/
theorem altBinomCoeffInt_def (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeffInt μ h =
      if h ≤ μ.card then (-1 : ℤ) ^ h * rasalaBinomCoeffInt μ (μ.card - h) else 0 := by
  rfl

/-- Casting `altBinomCoeffInt μ h` from `ℤ` to `ℚ` yields `altBinomCoeff μ h`. -/
@[scoped simp]
theorem intCast_altBinomCoeffInt (μ : YoungDiagram) (h : ℕ) :
    (altBinomCoeffInt μ h : ℚ) = altBinomCoeff μ h := by
  rw [altBinomCoeffInt_def, altBinomCoeff_def]
  split_ifs
  · simp [intCast_rasalaBinomCoeffInt]
  · rfl

/-- Every alternating binomial coefficient `altBinomCoeff μ h` lies in
`Set.range (Int.cast : ℤ → ℚ)`. -/
theorem altBinomCoeff_mem_range_intCast (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeff μ h ∈ Set.range (Int.cast : ℤ → ℚ) :=
  ⟨altBinomCoeffInt μ h, intCast_altBinomCoeffInt μ h⟩

/-- Alternating binomial coefficients vanish strictly above the diagram length `μ.colLen 0`. -/
theorem altBinomCoeff_eq_zero_of_colLen_lt {μ : YoungDiagram} {h : ℕ} (hh : μ.colLen 0 < h) :
    altBinomCoeff μ h = 0 := by
  rw [altBinomCoeff_def]
  split_ifs with hle
  · rw [rasalaBinomCoeff_eq_zero_of_add_colLen_lt (by omega), mul_zero]
  · rfl

/-- Integral alternating binomial coefficients vanish strictly above `μ.colLen 0`. -/
theorem altBinomCoeffInt_eq_zero_of_colLen_lt {μ : YoungDiagram} {h : ℕ} (hh : μ.colLen 0 < h) :
    altBinomCoeffInt μ h = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_altBinomCoeffInt, Int.cast_zero]
  exact altBinomCoeff_eq_zero_of_colLen_lt hh

/-- Alternating binomial coefficients vanish for `h > μ.card`. -/
theorem altBinomCoeff_eq_zero_of_card_lt {μ : YoungDiagram} {h : ℕ} (hh : μ.card < h) :
    altBinomCoeff μ h = 0 :=
  altBinomCoeff_eq_zero_of_colLen_lt ((colLen_zero_le_card μ).trans_lt hh)

/-- Full reflected expansion of `rasalaPoly μ` over `Finset.range (μ.card + 1)` in terms of
`altBinomCoeff μ`. -/
theorem rasalaPoly_eq_sum_range_card_succ_altBinomCoeff (μ : YoungDiagram) :
    rasalaPoly μ =
      ∑ h ∈ Finset.range (μ.card + 1),
        ((-1 : ℚ) ^ h * altBinomCoeff μ h) •
          Ring.choose (Polynomial.X : ℚ[X]) (μ.card - h) := by
  conv_lhs => rw [rasalaPoly_eq_sum_rasalaBinomCoeff]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hle : h ≤ μ.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  rw [show μ.card + 1 - 1 - h = μ.card - h by omega, rasalaBinomCoeff_sub_eq hle]

/-- Alternating `(μ.colLen 0 + 1)`-term binomial expansion of `rasalaPoly μ` in `ℚ[X]`. -/
theorem rasalaPoly_eq_sum_altBinomCoeff (μ : YoungDiagram) :
    rasalaPoly μ =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        ((-1 : ℚ) ^ h * altBinomCoeff μ h) •
          Ring.choose (Polynomial.X : ℚ[X]) (μ.card - h) := by
  rw [rasalaPoly_eq_sum_range_card_succ_altBinomCoeff]
  symm
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (colLen_zero_le_card μ))) fun h _ hnot ↦ ?_
  have hgt : μ.colLen 0 < h := by have := Finset.mem_range.not.mp hnot; omega
  rw [altBinomCoeff_eq_zero_of_colLen_lt hgt, mul_zero, zero_smul]

/-- Pointwise `(μ.colLen 0 + 1)`-term alternating binomial formula over `ℚ` for
`TauCeti.standardCount (μ.consRow (n - μ.card) _)` when `n ≥ μ.card + μ.rowLen 0`. -/
theorem cast_standardCount_consRow_eq_sum_altBinomCoeff (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℚ) ^ h * altBinomCoeff μ h * (n.choose (μ.card - h) : ℚ) := by
  rw [← eval_natCast_rasalaPoly μ hn]
  conv_lhs => rw [rasalaPoly_eq_sum_altBinomCoeff]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat]

/-- Pointwise `(μ.colLen 0 + 1)`-term alternating binomial formula over `ℤ` for
`TauCeti.standardCount (μ.consRow (n - μ.card) _)` when `n ≥ μ.card + μ.rowLen 0`. -/
theorem intCast_standardCount_consRow_eq_sum_altBinomCoeffInt (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℤ) ^ h * altBinomCoeffInt μ h * (n.choose (μ.card - h) : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast, Int.cast_sum, cast_standardCount_consRow_eq_sum_altBinomCoeff μ hn]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp [intCast_altBinomCoeffInt]

private lemma sum_reflect_ringChoose (k : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ Finset.range (k + 1),
        f i • Ring.choose (Polynomial.X : ℚ[X]) (k - i)) =
      ∑ j ∈ Finset.range (k + 1),
        f (k - j) • Ring.choose (Polynomial.X : ℚ[X]) j := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega]

private lemma eq_of_sum_smul_ringChoose_sub_eq {k : ℕ} {f g : ℕ → ℚ}
    (hfg : (∑ i ∈ Finset.range (k + 1),
        f i • Ring.choose (Polynomial.X : ℚ[X]) (k - i)) =
      ∑ i ∈ Finset.range (k + 1),
        g i • Ring.choose (Polynomial.X : ℚ[X]) (k - i))
    {h : ℕ} (hh : h ≤ k) :
    f h = g h := by
  rw [sum_reflect_ringChoose k f, sum_reflect_ringChoose k g] at hfg
  have heq := eq_of_sum_smul_ringChoose_X_rat_eq hfg (h := k - h) (by omega)
  rwa [show k - (k - h) = h by omega] at heq

/-- Uniqueness of alternating binomial coefficients: if
`rasalaPoly μ = ∑ h ∈ Finset.range (μ.card + 1), ((-1)^h * c h) • Ring.choose X (μ.card - h)`,
then `c h = altBinomCoeff μ h` for every `h ≤ μ.card`. -/
theorem eq_altBinomCoeff_of_rasalaPoly_eq_sum {μ : YoungDiagram} {c : ℕ → ℚ}
    (hc : rasalaPoly μ =
      ∑ h ∈ Finset.range (μ.card + 1),
        ((-1 : ℚ) ^ h * c h) • Ring.choose (Polynomial.X : ℚ[X]) (μ.card - h))
    {h : ℕ} (hh : h ≤ μ.card) :
    c h = altBinomCoeff μ h := by
  have heq := eq_of_sum_smul_ringChoose_sub_eq
    (hc.symm.trans (rasalaPoly_eq_sum_range_card_succ_altBinomCoeff μ)) hh
  exact mul_left_cancel₀ (pow_ne_zero h (by norm_num)) heq

/-! ### Corner branching of alternating coefficients, column base case, and strict positivity -/

/-- Corner branching rule for alternating binomial coefficients: for every Young diagram
`μ ≠ vertical μ.card` and every `h : ℕ`, `altBinomCoeff μ h` equals the sum of
`altBinomCoeff (μ.erase v) h` over all inner corners `v ∈ μ.corners`. -/
theorem altBinomCoeff_eq_sum_corners {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) (h : ℕ) :
    altBinomCoeff μ h = ∑ v ∈ μ.corners, altBinomCoeff (μ.erase v) h := by
  have hk2 : 2 ≤ μ.card := two_le_card_of_ne_vertical hμ
  have hcol_lt : μ.colLen 0 < μ.card := colLen_zero_lt_card_of_ne_vertical hμ
  rcases lt_or_ge h μ.card with hh | hh
  · have hpoly_trunc :
        rasalaPoly μ =
          ∑ i ∈ Finset.range μ.card,
            ((-1 : ℚ) ^ i * altBinomCoeff μ i) •
              Ring.choose (Polynomial.X : ℚ[X]) (μ.card - i) := by
      rw [rasalaPoly_eq_sum_altBinomCoeff]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
      have hgt : μ.colLen 0 < i := by have := Finset.mem_range.not.mp hnot; omega
      rw [altBinomCoeff_eq_zero_of_colLen_lt hgt, mul_zero, zero_smul]
    have hlhs :
        (rasalaPoly μ).comp (Polynomial.X + 1) - rasalaPoly μ =
          ∑ i ∈ Finset.range ((μ.card - 1) + 1),
            ((-1 : ℚ) ^ i * altBinomCoeff μ i) •
              Ring.choose (Polynomial.X : ℚ[X]) (μ.card - 1 - i) := by
      conv_lhs => rw [hpoly_trunc]
      rw [show μ.card = (μ.card - 1) + 1 by omega, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < (μ.card - 1) + 1 := Finset.mem_range.mp hi
      rw [Polynomial.smul_comp, ← smul_sub,
        show (μ.card - 1) + 1 - i = ((μ.card - 1) + 1 - 1 - i) + 1 by omega,
        comp_X_add_one_sub_ringChoose_X_rat_succ,
        show (μ.card - 1) + 1 - 1 - i = μ.card - 1 - i by omega]
    have hrhs :
        (∑ v ∈ μ.corners, rasalaPoly (μ.erase v)) =
          ∑ i ∈ Finset.range ((μ.card - 1) + 1),
            ((-1 : ℚ) ^ i * ∑ v ∈ μ.corners, altBinomCoeff (μ.erase v) i) •
              Ring.choose (Polynomial.X : ℚ[X]) (μ.card - 1 - i) := by
      have hcongr :
          (∑ v ∈ μ.corners, rasalaPoly (μ.erase v)) =
            ∑ v ∈ μ.corners, ∑ i ∈ Finset.range ((μ.card - 1) + 1),
              ((-1 : ℚ) ^ i * altBinomCoeff (μ.erase v) i) •
                Ring.choose (Polynomial.X : ℚ[X]) (μ.card - 1 - i) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hcard_erase : (μ.erase v).card = μ.card - 1 := by
          have := (mem_corners.mp hv).card_erase; omega
        conv_lhs => rw [rasalaPoly_eq_sum_range_card_succ_altBinomCoeff]
        rw [hcard_erase]
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    have hcoeff := eq_of_sum_smul_ringChoose_sub_eq
      (hlhs.symm.trans ((comp_X_add_one_sub_rasalaPoly μ).trans hrhs))
      (h := h) (by omega)
    exact mul_left_cancel₀ (pow_ne_zero h (by norm_num)) hcoeff
  · rw [altBinomCoeff_eq_zero_of_colLen_lt (hcol_lt.trans_le hh)]
    symm
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hcard_erase : (μ.erase v).card = μ.card - 1 := by
      have := (mem_corners.mp hv).card_erase; omega
    exact altBinomCoeff_eq_zero_of_card_lt (by omega)

/-- Integral corner branching rule for `altBinomCoeffInt`: for every `μ ≠ vertical μ.card` and
every `h : ℕ`, `altBinomCoeffInt μ h = ∑ v ∈ μ.corners, altBinomCoeffInt (μ.erase v) h`. -/
theorem altBinomCoeffInt_eq_sum_corners {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) (h : ℕ) :
    altBinomCoeffInt μ h = ∑ v ∈ μ.corners, altBinomCoeffInt (μ.erase v) h := by
  apply Int.cast_injective (α := ℚ)
  simp [intCast_altBinomCoeffInt, altBinomCoeff_eq_sum_corners hμ h]

private lemma comp_X_sub_one_ringChoose_X_rat (k : ℕ) :
    (Ring.choose (Polynomial.X : ℚ[X]) k).comp (Polynomial.X - 1) =
      ∑ h ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ h) • Ring.choose (Polynomial.X : ℚ[X]) (k - h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := congrArg (·.comp (Polynomial.X - 1))
      (comp_X_add_one_sub_ringChoose_X_rat_succ k)
    have hcomp :
        ((Ring.choose (Polynomial.X : ℚ[X]) (k + 1)).comp (Polynomial.X + 1)).comp
            (Polynomial.X - 1) =
          Ring.choose (Polynomial.X : ℚ[X]) (k + 1) := by
      rw [Polynomial.comp_assoc]
      have hx : (Polynomial.X + 1 : ℚ[X]).comp (Polynomial.X - 1) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      rw [hx, Polynomial.comp_X]
    rw [Polynomial.sub_comp, hcomp] at hstep
    have hsub :
        (Ring.choose (Polynomial.X : ℚ[X]) (k + 1)).comp (Polynomial.X - 1) =
          Ring.choose (Polynomial.X : ℚ[X]) (k + 1) -
            (Ring.choose (Polynomial.X : ℚ[X]) k).comp (Polynomial.X - 1) := by
      rw [← hstep]; abel
    rw [hsub, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_smul, Nat.sub_zero, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib, Nat.succ_sub_succ_eq_sub]
    abel

/-- For the single-column shape `vertical k`, Rasala's polynomial equals
`(Ring.choose (X : ℚ[X]) k).comp (X - 1)`. -/
theorem rasalaPoly_vertical (k : ℕ) :
    rasalaPoly (vertical k) =
      (Ring.choose (Polynomial.X : ℚ[X]) k).comp (Polynomial.X - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hrow0 : (vertical k).rowLen 0 = 1 := by simp [hk]
    have hstd : standardCount (vertical k) = 1 :=
      standardCount_eq_one_of_rowLen_le_one (by omega)
    have hdenom : rasalaDenomRoots (vertical k) = {0} := by
      ext x
      simp [mem_rasalaDenomRoots, hrow0, eq_comm]
    have hnumer : rasalaNumerRoots (vertical k) = (Finset.range k).image (· + 1) := by
      ext x
      simp only [mem_rasalaNumerRoots, card_vertical, hrow0, hdenom, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hlt, hne⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
    rw [rasalaPoly_def, hstd, card_vertical, hnumer, Nat.cast_one, one_div,
      Finset.prod_image fun a _ b _ h ↦ Nat.add_right_cancel h,
      ringChoose_X_rat_eq_inv_factorial_mul_prod, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
      Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring

/-- For the single-column shape `vertical k` and every `h ≤ k`, the alternating binomial
coefficient `altBinomCoeff (vertical k) h` equals `1`. -/
theorem altBinomCoeff_vertical {k h : ℕ} (hh : h ≤ k) :
    altBinomCoeff (vertical k) h = 1 := by
  have hexp :
      rasalaPoly (vertical k) =
        ∑ i ∈ Finset.range ((vertical k).card + 1),
          ((-1 : ℚ) ^ i * (1 : ℚ)) •
            Ring.choose (Polynomial.X : ℚ[X]) ((vertical k).card - i) := by
    rw [rasalaPoly_vertical, card_vertical, comp_X_sub_one_ringChoose_X_rat]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one]
  exact (eq_altBinomCoeff_of_rasalaPoly_eq_sum hexp (by simpa using hh)).symm

/-- For the single-column shape `vertical k` and every `h ≤ k`, the integral alternating binomial
coefficient `altBinomCoeffInt (vertical k) h` equals `1`. -/
theorem altBinomCoeffInt_vertical {k h : ℕ} (hh : h ≤ k) :
    altBinomCoeffInt (vertical k) h = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_altBinomCoeffInt, Int.cast_one]
  exact altBinomCoeff_vertical hh

/-- Complete formula for `altBinomCoeff (vertical k) h` across all `k, h : ℕ`. -/
@[simp, grind =]
theorem altBinomCoeff_vertical_eq_ite (k h : ℕ) :
    altBinomCoeff (vertical k) h = if h ≤ k then 1 else 0 := by
  split_ifs with hh
  · exact altBinomCoeff_vertical hh
  · exact altBinomCoeff_eq_zero_of_colLen_lt (by simpa using not_le.mp hh)

/-- Complete formula for `altBinomCoeffInt (vertical k) h` across all `k, h : ℕ`. -/
@[simp, grind =]
theorem altBinomCoeffInt_vertical_eq_ite (k h : ℕ) :
    altBinomCoeffInt (vertical k) h = if h ≤ k then 1 else 0 := by
  split_ifs with hh
  · exact altBinomCoeffInt_vertical hh
  · exact altBinomCoeffInt_eq_zero_of_colLen_lt (by simpa using not_le.mp hh)

/-- Alternating binomial coefficients of the empty diagram `⊥`. -/
@[simp, grind =]
theorem altBinomCoeff_bot (h : ℕ) :
    altBinomCoeff (⊥ : YoungDiagram) h = if h = 0 then 1 else 0 := by
  simpa only [vertical_zero, Nat.le_zero] using altBinomCoeff_vertical_eq_ite 0 h

/-- Integral alternating binomial coefficients of the empty diagram `⊥`. -/
@[simp, grind =]
theorem altBinomCoeffInt_bot (h : ℕ) :
    altBinomCoeffInt (⊥ : YoungDiagram) h = if h = 0 then 1 else 0 := by
  simpa only [vertical_zero, Nat.le_zero] using altBinomCoeffInt_vertical_eq_ite 0 h

private lemma altBinomCoeff_pos_aux (n : ℕ) :
    ∀ (μ : YoungDiagram), μ.card = n → ∀ {h : ℕ}, h ≤ μ.colLen 0 → 0 < altBinomCoeff μ h := by
  induction n with
  | zero =>
    intro μ hcard h hh
    have hvert : μ = vertical 0 := by
      rw [← hcard]
      exact eq_vertical_card_iff_colLen_zero_eq_card.mpr
        (le_antisymm (colLen_zero_le_card μ) (by omega))
    have hh0 : h = 0 := by have := colLen_zero_le_card μ; omega
    rw [hvert, hh0, altBinomCoeff_vertical le_rfl]
    exact zero_lt_one
  | succ m ih =>
    intro μ hcard h hh
    by_cases hμ : μ = vertical μ.card
    · rw [hμ, altBinomCoeff_vertical (hh.trans (colLen_zero_le_card μ))]
      exact zero_lt_one
    · rw [altBinomCoeff_eq_sum_corners hμ h]
      obtain ⟨v₀, hv₀, hcol_v₀⟩ := exists_mem_corners_colLen_zero_erase_eq hμ
      refine Finset.sum_pos' (fun v hv ↦ ?_) ⟨v₀, hv₀, ?_⟩
      · have hcard_v : (μ.erase v).card = m := by have := (mem_corners.mp hv).card_erase; omega
        rcases le_or_gt h ((μ.erase v).colLen 0) with hle | hgt
        · exact (ih (μ.erase v) hcard_v hle).le
        · rw [altBinomCoeff_eq_zero_of_colLen_lt hgt]
      · have hcard_v₀ : (μ.erase v₀).card = m := by have := (mem_corners.mp hv₀).card_erase; omega
        exact ih (μ.erase v₀) hcard_v₀ (hcol_v₀ ▸ hh)

/-- Strict positivity of the alternating binomial coefficients: for every Young diagram `μ` and
every `h ≤ μ.colLen 0`, `0 < altBinomCoeff μ h`. -/
theorem altBinomCoeff_pos {μ : YoungDiagram} {h : ℕ} (hh : h ≤ μ.colLen 0) :
    0 < altBinomCoeff μ h :=
  altBinomCoeff_pos_aux μ.card μ rfl hh

/-- Strict positivity of the integral alternating binomial coefficients: for every Young diagram `μ`
and every `h ≤ μ.colLen 0`, `0 < altBinomCoeffInt μ h`. -/
theorem altBinomCoeffInt_pos {μ : YoungDiagram} {h : ℕ} (hh : h ≤ μ.colLen 0) :
    0 < altBinomCoeffInt μ h := by
  rw [← Int.cast_pos (R := ℚ), intCast_altBinomCoeffInt]
  exact altBinomCoeff_pos hh

/-- Every alternating binomial coefficient `altBinomCoeff μ h` is nonnegative. -/
theorem altBinomCoeff_nonneg (μ : YoungDiagram) (h : ℕ) :
    0 ≤ altBinomCoeff μ h := by
  rcases le_or_gt h (μ.colLen 0) with hh | hh
  · exact (altBinomCoeff_pos hh).le
  · rw [altBinomCoeff_eq_zero_of_colLen_lt hh]

/-- Every integral alternating binomial coefficient `altBinomCoeffInt μ h` is nonnegative. -/
theorem altBinomCoeffInt_nonneg (μ : YoungDiagram) (h : ℕ) :
    0 ≤ altBinomCoeffInt μ h := by
  rcases le_or_gt h (μ.colLen 0) with hh | hh
  · exact (altBinomCoeffInt_pos hh).le
  · rw [altBinomCoeffInt_eq_zero_of_colLen_lt hh]

/-- `0 < altBinomCoeff μ h` holds if and only if `h ≤ μ.colLen 0`. -/
@[scoped simp]
theorem altBinomCoeff_pos_iff (μ : YoungDiagram) (h : ℕ) :
    0 < altBinomCoeff μ h ↔ h ≤ μ.colLen 0 := by
  refine ⟨fun hpos ↦ ?_, altBinomCoeff_pos⟩
  by_contra hnot
  rw [altBinomCoeff_eq_zero_of_colLen_lt (not_le.mp hnot)] at hpos
  exact lt_irrefl 0 hpos

/-- `0 < altBinomCoeffInt μ h` holds if and only if `h ≤ μ.colLen 0`. -/
@[scoped simp]
theorem altBinomCoeffInt_pos_iff (μ : YoungDiagram) (h : ℕ) :
    0 < altBinomCoeffInt μ h ↔ h ≤ μ.colLen 0 := by
  rw [← Int.cast_pos (R := ℚ), intCast_altBinomCoeffInt, altBinomCoeff_pos_iff]

/-- `altBinomCoeff μ h = 0` holds if and only if `μ.colLen 0 < h`. -/
@[scoped simp]
theorem altBinomCoeff_eq_zero_iff (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeff μ h = 0 ↔ μ.colLen 0 < h := by
  refine ⟨fun h0 ↦ ?_, altBinomCoeff_eq_zero_of_colLen_lt⟩
  by_contra hnot
  exact (altBinomCoeff_pos (not_lt.mp hnot)).ne' h0

/-- `altBinomCoeffInt μ h = 0` holds if and only if `μ.colLen 0 < h`. -/
@[scoped simp]
theorem altBinomCoeffInt_eq_zero_iff (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeffInt μ h = 0 ↔ μ.colLen 0 < h := by
  rw [← Int.cast_eq_zero (α := ℚ), intCast_altBinomCoeffInt, altBinomCoeff_eq_zero_iff]

/-! ### Concrete non-vacuity benchmark on the hook diagram `(2, 1) ⊢ 3` -/

/-- Alignment of `ofRowLensFin ![2, 1] _` with `(vertical 1).consRow 2 _` for the hook diagram
`(2, 1) ⊢ 3`. -/
theorem ofRowLensFin_twoOne_eq_consRow :
    ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) =
      (vertical 1).consRow 2 (by simp) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | _ | k
  · simpa using rowLen_ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) 0
  · simpa using rowLen_ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) 1
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega), rowLen_consRow_succ]
    simp

private lemma horizontal_two_eq_consRow_bot :
    horizontal 2 = (⊥ : YoungDiagram).consRow 2 (by simp) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | k <;> simp

private lemma vertical_one_erase_zero :
    (vertical 1).erase (0, 0) = ⊥ := by
  have hc : IsCorner (vertical 1) (0, 0) := by rw [isCorner_def]; simp
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | k
  · rw [hc.rowLen_erase, ite_eq_left rfl]; simp
  · rw [hc.rowLen_erase, ite_eq_right (Nat.succ_ne_zero k).symm]; simp

private lemma corners_vertical_one :
    (vertical 1).corners = {(0, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_corners, isCorner_def, mem_vertical, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma altBinomCoeff_horizontal_two (h : ℕ) :
    altBinomCoeff (horizontal 2) h = if h ≤ 1 then 1 else 0 := by
  have hne : horizontal 2 ≠ vertical (horizontal 2).card :=
    mt eq_vertical_card_iff_rowLen_zero_le_one.mp (by simp)
  have hcorners : (horizontal 2).corners = {(0, 1)} := by
    rw [horizontal_two_eq_consRow_bot, corners_consRow (by simp : (⊥ : YoungDiagram).rowLen 0 < 2)]
    have hbot : (⊥ : YoungDiagram).corners = ∅ :=
      Finset.subset_empty.mp (⊥ : YoungDiagram).corners_subset_cells
    simp [hbot]
  have herase : (horizontal 2).erase (0, 1) = vertical 1 := by
    rw [horizontal_two_eq_consRow_bot, erase_consRow_zero (by simp)]
    refine rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | k <;> simp
  rw [altBinomCoeff_eq_sum_corners hne h, hcorners, Finset.sum_singleton, herase,
    altBinomCoeff_vertical_eq_ite]

/-- Concrete standard tableau count `f^{(2, 1)} = 2` for the hook diagram `(2, 1) ⊢ 3`. -/
theorem standardCount_twoOne :
    standardCount
      (ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))) = 2 := by
  rw [ofRowLensFin_twoOne_eq_consRow,
    standardCount_consRow_eq_add_sum_corners (by simp : (vertical 1).rowLen 0 < 2),
    corners_vertical_one, Finset.sum_singleton]
  have h1 : standardCount ((vertical 1).consRow 1 (by simp)) = 1 :=
    standardCount_eq_one_of_rowLen_le_one (by simp)
  have h2 : standardCount
      (((vertical 1).erase (0, 0)).consRow 2 (by simp [vertical_one_erase_zero])) = 1 := by
    refine standardCount_eq_one_of_colLen_le_one ?_
    rw [colLen_consRow, ite_eq_left (by omega), vertical_one_erase_zero, colLen_bot]
  rw [h1, h2]

/-- Concrete evaluation of the alternating binomial coefficients `a_{(2, 1), h}` for `h = 0, 1, 2,
3`, witnessing joint non-vacuity of non-column corner branching, strict positivity up to `ℓ(μ) = 2`,
and vanishing above `ℓ(μ)`. -/
theorem altBinomCoeff_twoOne :
    let μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ ≠ vertical μ.card ∧ altBinomCoeff μ 0 = 2 ∧ altBinomCoeff μ 1 = 2 ∧
      altBinomCoeff μ 2 = 1 ∧ altBinomCoeff μ 3 = 0 := by
  dsimp only
  set μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) with hμ_def
  have hne : μ ≠ vertical μ.card := by
    refine mt eq_vertical_card_iff_rowLen_zero_le_one.mp ?_
    have h0 : μ.rowLen 0 = 2 :=
      rowLen_ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) 0
    omega
  have hcorners : μ.corners = {(0, 1), (1, 0)} := by
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow,
      corners_consRow (by simp : (vertical 1).rowLen 0 < 2), corners_vertical_one]
    rfl
  have herase01 : μ.erase (0, 1) = vertical 2 := by
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow, erase_consRow_zero (by simp)]
    refine rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | _ | k <;> simp
  have herase10 : μ.erase (1, 0) = horizontal 2 := by
    have hc00 : IsCorner (vertical 1) (0, 0) := by rw [isCorner_def]; simp
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow,
      show ((1, 0) : ℕ × ℕ) = ((0 : ℕ) + 1, 0) from rfl,
      erase_consRow_succ (by simp) hc00, horizontal_two_eq_consRow_bot]
    refine rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | k <;> simp [vertical_one_erase_zero]
  have hval : ∀ h : ℕ, altBinomCoeff μ h =
      (if h ≤ 2 then 1 else 0) + (if h ≤ 1 then 1 else 0) := fun h ↦ by
    rw [altBinomCoeff_eq_sum_corners hne h, hcorners, Finset.sum_insert (by simp),
      Finset.sum_singleton, herase01, herase10, altBinomCoeff_vertical_eq_ite,
      altBinomCoeff_horizontal_two]
  exact ⟨hne, by rw [hval 0]; norm_num, by rw [hval 1]; norm_num, by rw [hval 2]; norm_num,
    by rw [hval 3]; norm_num⟩

/-- Integral version of the `(2, 1) ⊢ 3` benchmark witness: `a_{(2, 1), 0..3} = (2, 2, 1, 0)`. -/
theorem altBinomCoeffInt_twoOne :
    let μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    altBinomCoeffInt μ 0 = 2 ∧ altBinomCoeffInt μ 1 = 2 ∧
      altBinomCoeffInt μ 2 = 1 ∧ altBinomCoeffInt μ 3 = 0 := by
  obtain ⟨_, h0, h1, h2, h3⟩ := altBinomCoeff_twoOne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.cast_injective (α := ℚ) <;>
    rw [intCast_altBinomCoeffInt] <;> push_cast
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Papers.arxiv_2410_16758
