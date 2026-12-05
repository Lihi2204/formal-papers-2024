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

public import Papers.arxiv_2410_16758.PartitionPolynomial
public import Papers.arxiv_2410_16758.TransposeBranching
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# The Coefficients, Counting Tableaux, and Specht Module Dimensions (`arXiv:2410.16758`, Section 3)

This module formalizes the coefficient-counting theorems of Section 3 (`\label{ResTab}`), the first
unnumbered main theorem of the Introduction, the symmetric-group Specht representation dimension
expansions, and the tail-row self-expansion formula (with errata counterexamples and sharp repairs)
of Avichai Cohen and Shaul Zemel, *Polynomial Expressions for the Dimensions of the Representations
of Symmetric Groups and Restricted Standard Young Tableaux* (`arXiv:2410.16758`,
`main.tex`), under standard Lean axioms.

All declarations reside in `namespace Papers.«arxiv-2410.16758»`.

## Main declarations

* `altBinomCoeff_eq_restrictedStandardCount`, `altBinomCoeffInt_eq_restrictedStandardCount`,
  `altBinomCoeff_ofPartition_eq_restrictedStandardCount`,
  `altBinomCoeffInt_ofPartition_eq_restrictedStandardCount`,
  `rasalaPoly_eq_sum_restrictedStandardCount`,
  `neg_one_pow_sub_mul_rasalaBinomCoeff_vertical_one`: `a_{μ, h} = f_h^μ = |\mathrm{SYT}_h(μ)|`
  for all `μ : YoungDiagram` and `h : ℕ`, the resulting binomial expansion of `rasalaPoly μ`, and
  the `vertical 1` sign counterexample for `(-1) ^ (μ.card - h)`.
* `altBinomCoeff_zero`, `altBinomCoeffInt_zero`, `altBinomCoeff_ofPartition_zero`,
  `altBinomCoeffInt_ofPartition_zero`, `altBinomCoeff_one`, `altBinomCoeffInt_one`,
  `altBinomCoeff_one_eq_standardCount_iff`, `altBinomCoeffInt_one_eq_standardCount_iff`,
  `altBinomCoeff_bot_one_ne_standardCount`, `not_forall_altBinomCoeff_one_eq_standardCount`,
  `not_forall_partition_altBinomCoeff_one_eq_standardCount`, `altBinomCoeff_ofPartition_one`,
  `altBinomCoeffInt_ofPartition_one`: unconditional `a_{μ, 0} = f^μ` and sharp `0 < μ.card`
  characterization, empty-diagram disproof, and repaired `a_{μ, 1} = f^μ`.
* `cast_standardCount_consRow_eq_sum_restrictedStandardCount`,
  `intCast_standardCount_consRow_eq_sum_restrictedStandardCount`,
  `cast_finrank_spechtModule_consRow_eq_eval_rasalaPoly`,
  `cast_finrank_spechtModuleℂ_consRow_eq_eval_rasalaPoly`,
  `intCast_finrank_spechtModule_consRow_eq_sum_restrictedStandardCount`,
  `intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount`,
  `intCast_finrank_spechtModule_ofPartition_eq_sum_restrictedStandardCount`,
  `intCast_finrank_spechtModuleℂ_ofPartition_eq_sum_restrictedStandardCount`: expansions of
  `TauCeti.standardCount` and dimensions of `TauCeti.spechtModule` and `TauCeti.spechtModuleℂ`.
* `tailRows`, `tailRows_def`, `mem_tailRows_iff`, `rowLen_tailRows`, `colLen_tailRows`,
  `card_tailRows`, `tailRows_bot`, `tailRows_consRow`, `rowLen_tailRows_zero_le`,
  `consRow_tailRows`: top-row deletion API.
* `intCast_standardCount_twoOne_ne_printed_tailRows_sum`,
  `intCast_standardCount_threeTwoOneDiagram_ne_printed_tailRows_sum`,
  `not_forall_pos_intCast_standardCount_eq_printed_tailRows_sum`,
  `intCast_standardCount_eq_sum_tailRows_restrictedStandardCount`,
  `cast_standardCount_eq_sum_tailRows_restrictedStandardCount`,
  `intCast_standardCount_eq_sum_tailRows_altBinomCoeffInt`,
  `cast_standardCount_eq_sum_tailRows_altBinomCoeff`,
  `intCast_standardCount_eq_sum_tailRows_restrictedStandardCount_iff`: disproof of the unshifted
  binomial index in the tail-row formula and sharp repaired tail-row self-expansion for
  `0 < μ.card`.
* `tailRows_threeTwoOneDiagram`, `restrictedStandardCount_twoOne`,
  `altBinomCoeffInt_threeTwoOneDiagram`, `restrictedStandardCount_threeTwoOneDiagram`,
  `finrank_spechtModuleℂ_threeTwoOneDiagram_consRow_nine`,
  `standardCount_threeThreeTwoTwoDiagram`, `altBinomCoeffInt_threeThreeTwoTwoDiagram`,
  `restrictedStandardCount_threeThreeTwoTwoDiagram`: concrete non-vacuity benchmarks.

## Source correspondence

* `main.tex`:
  * Title and Introduction (lines 79–103): Specht module dimension formulas over `ℚ` and `ℂ`
    (`intCast_finrank_spechtModule_consRow_eq_sum_restrictedStandardCount`,
    `intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount`,
    `intCast_finrank_spechtModule_ofPartition_eq_sum_restrictedStandardCount`,
    `intCast_finrank_spechtModuleℂ_ofPartition_eq_sum_restrictedStandardCount`).
  * Sign convention in `\label{expoff}` prose (line 222):
    `neg_one_pow_sub_mul_rasalaBinomCoeff_vertical_one`.
  * `\label{01coeffs}` (lines 293–301): `altBinomCoeff_zero`,
    `altBinomCoeff_one_eq_standardCount_iff`, `not_forall_altBinomCoeff_one_eq_standardCount`,
    `altBinomCoeff_one`.
  * Introduction `thmnn` 1 (lines 100–102) and `\label{coeffSYT}` (lines 359–370):
    `altBinomCoeff_eq_restrictedStandardCount`, `rasalaPoly_eq_sum_restrictedStandardCount`,
    `intCast_standardCount_consRow_eq_sum_restrictedStandardCount`.
  * Tail-row self-expansion (line 371): `tailRows`,
    `intCast_standardCount_twoOne_ne_printed_tailRows_sum`,
    `intCast_standardCount_eq_sum_tailRows_restrictedStandardCount`.

## Formalization notes

1. **Alternating sign prose slip (line 222)**: Line 222 writes `(-1)^{k - h} b_{λ, k - h}`, whereas
   `\label{expoff}`, `\label{onecol}`, and `\label{poscoeff}` use `(-1)^h b_{λ, k - h}`; on
   `vertical 1` (`k = 1`, `h = 0`), `(-1)^{1 - 0} b_{(1), 1} = -1 < 0`
   (`neg_one_pow_sub_mul_rasalaBinomCoeff_vertical_one`).
2. **Missing nonemptiness guard for `a_{λ, 1} = f^λ` in `\label{01coeffs}` (line 294)**: Line 95
   includes partitions of non-negative integers `k ≥ 0`, and `\label{01coeffs}` states
   `a_{λ, 0} = a_{λ, 1} = f^λ` for "every partition `λ`". At `⊥` (`k = 0`), `a_{⊥, 0} = 1 = f^⊥`
   holds, whereas `a_{⊥, 1} = 0 ≠ 1 = f^⊥` (`altBinomCoeff_one_eq_standardCount_iff`,
   `not_forall_altBinomCoeff_one_eq_standardCount`, `altBinomCoeff_one`).
3. **Binomial index variable collision on line 371**: Writing `λ = (λ_1, μ) ⊢ k` with tail `μ` and
   substituting `n ← k = |λ|` and `k_old ← |μ| = k - λ_1` into `\label{expoff}` gives
   `\binom{k}{|μ| - h} = \binom{k}{k - λ_1 - h}`, not `\binom{k}{k - h}` (which gives `-2 ≠ 2` on
   `(2, 1) ⊢ 3` and `5 ≠ 16` on `(3, 2, 1) ⊢ 6`; also `0 < |λ|` is required since `ℓ(⊥) = 0`).
   Refuted in `intCast_standardCount_twoOne_ne_printed_tailRows_sum` and repaired sharply in
   `intCast_standardCount_eq_sum_tailRows_restrictedStandardCount`.
-/

public section

namespace Papers.arxiv_2410_16758

open YoungDiagram TauCeti
open scoped BigOperators Polynomial

/-! ### First main theorem: `a_{μ, h} = f_h^μ` across all Young diagrams and indices -/

private lemma altBinomCoeff_vertical_eq_restrictedStandardCount (k h : ℕ) :
    altBinomCoeff (vertical k) h = (restrictedStandardCount (vertical k) h 0 : ℚ) := by
  rcases le_or_gt h k with hh | hh
  · rw [altBinomCoeff_vertical hh, restrictedStandardCount_vertical (by omega), Nat.cast_one]
  · have hlt : (vertical k).card < h := by simpa only [card_vertical] using hh
    rw [altBinomCoeff_eq_zero_of_card_lt hlt,
      restrictedStandardCount_eq_zero_of_card_lt (by omega), Nat.cast_zero]

private lemma altBinomCoeff_eq_restrictedStandardCount_aux (n : ℕ) :
    ∀ (μ : YoungDiagram), μ.card = n → ∀ h : ℕ,
      altBinomCoeff μ h = (restrictedStandardCount μ h 0 : ℚ) := by
  induction n with
  | zero =>
    intro μ hcard h
    have hvert : μ = vertical μ.card :=
      eq_vertical_card_iff_colLen_zero_eq_card.mpr
        (le_antisymm (colLen_zero_le_card μ) (by omega))
    rw [hvert]
    exact altBinomCoeff_vertical_eq_restrictedStandardCount _ h
  | succ m ih =>
    intro μ hcard h
    by_cases hμ : μ = vertical μ.card
    · rw [hμ]
      exact altBinomCoeff_vertical_eq_restrictedStandardCount _ h
    · rcases le_or_gt h (μ.colLen 0) with hh | hh
      · have hlt : h + 0 < μ.card := by have := colLen_zero_lt_card_of_ne_vertical hμ; omega
        rw [altBinomCoeff_eq_sum_corners hμ h,
          restrictedStandardCount_eq_sum_corners hlt, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hcard_v : (μ.erase v).card = m := by have := (mem_corners.mp hv).card_erase; omega
        exact ih (μ.erase v) hcard_v h
      · rw [altBinomCoeff_eq_zero_of_colLen_lt hh,
          restrictedStandardCount_eq_zero_of_colLen_lt hh, Nat.cast_zero]

/-- For every Young diagram `μ` (including `⊥`) and every `h : ℕ`, `altBinomCoeff μ h` equals
`(restrictedStandardCount μ h 0 : ℚ)`. -/
theorem altBinomCoeff_eq_restrictedStandardCount (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeff μ h = (restrictedStandardCount μ h 0 : ℚ) :=
  altBinomCoeff_eq_restrictedStandardCount_aux μ.card μ rfl h

/-- Integral form: `altBinomCoeffInt μ h = (restrictedStandardCount μ h 0 : ℤ)`. -/
theorem altBinomCoeffInt_eq_restrictedStandardCount (μ : YoungDiagram) (h : ℕ) :
    altBinomCoeffInt μ h = (restrictedStandardCount μ h 0 : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_altBinomCoeffInt, Int.cast_natCast]
  exact altBinomCoeff_eq_restrictedStandardCount μ h

/-- Partition-indexed form of `a_{ν, h} = f_h^ν` over `ℚ` for all `k`, `ν : k.Partition`, `h`. -/
theorem altBinomCoeff_ofPartition_eq_restrictedStandardCount {k : ℕ} (ν : k.Partition) (h : ℕ) :
    altBinomCoeff (ofPartition ν) h =
      (restrictedStandardCount (ofPartition ν) h 0 : ℚ) :=
  altBinomCoeff_eq_restrictedStandardCount (ofPartition ν) h

/-- Partition-indexed form of `a_{ν, h} = f_h^ν` over `ℤ` for all `k`, `ν : k.Partition`, `h`. -/
theorem altBinomCoeffInt_ofPartition_eq_restrictedStandardCount {k : ℕ} (ν : k.Partition)
    (h : ℕ) :
    altBinomCoeffInt (ofPartition ν) h =
      (restrictedStandardCount (ofPartition ν) h 0 : ℤ) :=
  altBinomCoeffInt_eq_restrictedStandardCount (ofPartition ν) h

/-- Alternating `(μ.colLen 0 + 1)`-term expansion of `rasalaPoly μ` in the binomial polynomial
basis with coefficients `restrictedStandardCount μ h 0`. -/
theorem rasalaPoly_eq_sum_restrictedStandardCount (μ : YoungDiagram) :
    rasalaPoly μ =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        ((-1 : ℚ) ^ h * (restrictedStandardCount μ h 0 : ℚ)) •
          Ring.choose (Polynomial.X : ℚ[X]) (μ.card - h) := by
  rw [rasalaPoly_eq_sum_altBinomCoeff]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [altBinomCoeff_eq_restrictedStandardCount]

/-- On `vertical 1` at `h = 0`, multiplying `rasalaBinomCoeff (vertical 1) ((vertical 1).card - 0)`
by `(-1) ^ ((vertical 1).card - 0)` yields `-1`, showing that the sign factor
`(-1) ^ (μ.card - h)` is negative when `μ.card` is odd and `h` is even. -/
theorem neg_one_pow_sub_mul_rasalaBinomCoeff_vertical_one :
    (-1 : ℚ) ^ ((vertical 1).card - 0) *
      rasalaBinomCoeff (vertical 1) ((vertical 1).card - 0) = -1 := by
  rw [rasalaBinomCoeff_sub_eq (Nat.zero_le _), altBinomCoeff_vertical (Nat.zero_le _),
    card_vertical]
  norm_num

/-! ### Initial coefficients `a_{μ, 0}` and `a_{μ, 1}` (including empty-diagram erratum) -/

/-- For every Young diagram `μ` (including `⊥`), `altBinomCoeff μ 0 = (standardCount μ : ℚ)`. -/
theorem altBinomCoeff_zero (μ : YoungDiagram) :
    altBinomCoeff μ 0 = (standardCount μ : ℚ) := by
  rw [altBinomCoeff_eq_restrictedStandardCount, restrictedStandardCount_zero (Nat.zero_le _)]

/-- Integral form: `altBinomCoeffInt μ 0 = (standardCount μ : ℤ)` for every `μ`. -/
theorem altBinomCoeffInt_zero (μ : YoungDiagram) :
    altBinomCoeffInt μ 0 = (standardCount μ : ℤ) := by
  rw [altBinomCoeffInt_eq_restrictedStandardCount, restrictedStandardCount_zero (Nat.zero_le _)]

/-- Partition-indexed form of `a_{ν, 0} = f^ν` over `ℚ` for all `k : ℕ` and `ν : k.Partition`. -/
theorem altBinomCoeff_ofPartition_zero {k : ℕ} (ν : k.Partition) :
    altBinomCoeff (ofPartition ν) 0 = (standardCount (ofPartition ν) : ℚ) :=
  altBinomCoeff_zero (ofPartition ν)

/-- Partition-indexed form of `a_{ν, 0} = f^ν` over `ℤ` for all `k : ℕ` and `ν : k.Partition`. -/
theorem altBinomCoeffInt_ofPartition_zero {k : ℕ} (ν : k.Partition) :
    altBinomCoeffInt (ofPartition ν) 0 = (standardCount (ofPartition ν) : ℤ) :=
  altBinomCoeffInt_zero (ofPartition ν)

/-- For every nonempty Young diagram `μ` (`0 < μ.card`),
`altBinomCoeff μ 1 = (standardCount μ : ℚ)`. -/
theorem altBinomCoeff_one {μ : YoungDiagram} (hμ : 0 < μ.card) :
    altBinomCoeff μ 1 = (standardCount μ : ℚ) := by
  rw [altBinomCoeff_eq_restrictedStandardCount, restrictedStandardCount_one (by omega)]

/-- Integral form: when `0 < μ.card`, `altBinomCoeffInt μ 1 = (standardCount μ : ℤ)`. -/
theorem altBinomCoeffInt_one {μ : YoungDiagram} (hμ : 0 < μ.card) :
    altBinomCoeffInt μ 1 = (standardCount μ : ℤ) := by
  rw [altBinomCoeffInt_eq_restrictedStandardCount, restrictedStandardCount_one (by omega)]

/-- `altBinomCoeff μ 1 = (standardCount μ : ℚ)` holds if and only if `0 < μ.card`. -/
theorem altBinomCoeff_one_eq_standardCount_iff (μ : YoungDiagram) :
    altBinomCoeff μ 1 = (standardCount μ : ℚ) ↔ 0 < μ.card := by
  refine ⟨fun h ↦ ?_, altBinomCoeff_one⟩
  by_contra hnot
  rw [altBinomCoeff_eq_zero_of_card_lt (by omega)] at h
  exact (Nat.cast_pos.mpr (standardCount_pos μ)).ne h

/-- `altBinomCoeffInt μ 1 = (standardCount μ : ℤ)` holds if and only if `0 < μ.card`. -/
theorem altBinomCoeffInt_one_eq_standardCount_iff (μ : YoungDiagram) :
    altBinomCoeffInt μ 1 = (standardCount μ : ℤ) ↔ 0 < μ.card := by
  rw [← Int.cast_inj (α := ℚ), intCast_altBinomCoeffInt, Int.cast_natCast,
    altBinomCoeff_one_eq_standardCount_iff]

/-- Counterexample at `⊥`: `altBinomCoeff (⊥ : YoungDiagram) 1 ≠ standardCount ⊥`. -/
theorem altBinomCoeff_bot_one_ne_standardCount :
    altBinomCoeff (⊥ : YoungDiagram) 1 ≠ (standardCount (⊥ : YoungDiagram) : ℚ) := by
  intro h
  have hpos := (altBinomCoeff_one_eq_standardCount_iff ⊥).mp h
  rw [← vertical_zero, card_vertical] at hpos
  exact lt_irrefl 0 hpos

/-- Disproof of the unguarded claim `∀ μ, altBinomCoeff μ 1 = standardCount μ`. -/
theorem not_forall_altBinomCoeff_one_eq_standardCount :
    ¬ ∀ μ : YoungDiagram, altBinomCoeff μ 1 = (standardCount μ : ℚ) :=
  fun hall ↦ altBinomCoeff_bot_one_ne_standardCount (hall ⊥)

/-- Partition-indexed disproof over `k : ℕ`: `a_{ν, 1} = f^ν` fails at `k = 0`. -/
theorem not_forall_partition_altBinomCoeff_one_eq_standardCount :
    ¬ ∀ (k : ℕ) (ν : k.Partition),
      altBinomCoeff (ofPartition ν) 1 = (standardCount (ofPartition ν) : ℚ) := by
  intro hall
  have h0 := (altBinomCoeff_one_eq_standardCount_iff
    (ofPartition (default : (0 : ℕ).Partition))).mp (hall 0 default)
  rw [card_ofPartition] at h0
  exact lt_irrefl 0 h0

/-- Sharp repaired partition-indexed identity `a_{ν, 1} = f^ν` over `ℚ` for `0 < k`. -/
theorem altBinomCoeff_ofPartition_one {k : ℕ} (hk : 0 < k) (ν : k.Partition) :
    altBinomCoeff (ofPartition ν) 1 = (standardCount (ofPartition ν) : ℚ) :=
  altBinomCoeff_one (by simpa only [card_ofPartition] using hk)

/-- Sharp repaired partition-indexed identity `a_{ν, 1} = f^ν` over `ℤ` for `0 < k`. -/
theorem altBinomCoeffInt_ofPartition_one {k : ℕ} (hk : 0 < k) (ν : k.Partition) :
    altBinomCoeffInt (ofPartition ν) 1 = (standardCount (ofPartition ν) : ℤ) :=
  altBinomCoeffInt_one (by simpa only [card_ofPartition] using hk)

/-! ### Deleting the top row: `tailRows` -/

/-- The Young diagram obtained from `μ` by deleting its top row `0` and shifting each lower row
`i + 1` up to row `i`. -/
def tailRows (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := fun ⟨_, _⟩ ⟨i₁, j₁⟩ hle hmem ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hmem ⊢
    obtain ⟨⟨a, b⟩, hmem, heq⟩ := hmem
    obtain ⟨hab, ha⟩ := Finset.mem_filter.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
    dsimp only at ha hi hj ⊢
    exact ⟨(i₁ + 1, j₁), Finset.mem_filter.mpr
      ⟨(mem_cells _).mpr (μ.up_left_mem (by omega) hj ((mem_cells _).mp hab)),
        Nat.succ_pos _⟩, rfl⟩

/-- Definitional cell formula for `tailRows`. -/
theorem tailRows_def (μ : YoungDiagram) :
    (tailRows μ).cells = (μ.cells.filter fun c ↦ 0 < c.1).image fun c ↦ (c.1 - 1, c.2) := by
  rfl

/-- A cell `c` belongs to `tailRows μ` if and only if `(c.1 + 1, c.2) ∈ μ`. -/
@[scoped simp]
theorem mem_tailRows_iff (μ : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ tailRows μ ↔ (c.1 + 1, c.2) ∈ μ := by
  rcases c with ⟨i, j⟩
  rw [← mem_cells, tailRows_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    obtain ⟨hab, ha⟩ := Finset.mem_filter.mp hmem
    obtain ⟨ha1, rfl⟩ := Prod.mk.inj heq
    dsimp only at ha ha1 ⊢
    have hia : i + 1 = a := by omega
    simpa only [hia] using (mem_cells _).mp hab
  · intro hc
    exact ⟨(i + 1, j), Finset.mem_filter.mpr ⟨(mem_cells _).mpr hc, Nat.succ_pos _⟩, rfl⟩

/-- Row `i` of `tailRows μ` has length `μ.rowLen (i + 1)`. -/
@[scoped simp]
theorem rowLen_tailRows (μ : YoungDiagram) (i : ℕ) :
    (tailRows μ).rowLen i = μ.rowLen (i + 1) := by
  refine le_antisymm ?_ ?_
  · rw [← not_lt, ← mem_iff_lt_rowLen, mem_tailRows_iff, mem_iff_lt_rowLen]
    exact lt_irrefl _
  · rcases Nat.eq_zero_or_pos (μ.rowLen (i + 1)) with h0 | hpos
    · omega
    · have hmem : (i, μ.rowLen (i + 1) - 1) ∈ tailRows μ := by
        rw [mem_tailRows_iff, mem_iff_lt_rowLen]; dsimp only; omega
      have := mem_iff_lt_rowLen.mp hmem; omega

/-- Column `j` of `tailRows μ` has length `μ.colLen j - 1`. -/
@[scoped simp]
theorem colLen_tailRows (μ : YoungDiagram) (j : ℕ) :
    (tailRows μ).colLen j = μ.colLen j - 1 := by
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos ((tailRows μ).colLen j) with h0 | hpos
    · omega
    · have hmem : ((tailRows μ).colLen j - 1, j) ∈ tailRows μ :=
        mem_iff_lt_colLen.mpr (by omega)
      have hlt := mem_iff_lt_colLen.mp ((mem_tailRows_iff μ _).mp hmem)
      dsimp only at hlt; omega
  · rcases le_or_gt (μ.colLen j) 1 with hle | hgt
    · omega
    · have hmem : (μ.colLen j - 2, j) ∈ tailRows μ := by
        rw [mem_tailRows_iff, mem_iff_lt_colLen]; dsimp only; omega
      have := mem_iff_lt_colLen.mp hmem; omega

/-- Deleting row `0` removes `μ.rowLen 0` cells, leaving `μ.card - μ.rowLen 0` cells. -/
@[scoped simp]
theorem card_tailRows (μ : YoungDiagram) :
    (tailRows μ).card = μ.card - μ.rowLen 0 := by
  have htail := (tailRows μ).card_eq_sum_range_rowLen (N := μ.colLen 0)
    (by rw [colLen_tailRows]; omega)
  have hfull := μ.card_eq_sum_range_rowLen (Nat.le_succ (μ.colLen 0))
  rw [Finset.sum_range_succ'] at hfull
  have hsum : ∑ i ∈ Finset.range (μ.colLen 0), (tailRows μ).rowLen i =
      ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen (i + 1) :=
    Finset.sum_congr rfl fun i _ ↦ rowLen_tailRows μ i
  omega

/-- Deleting the top row of `⊥` yields `⊥`. -/
@[simp, grind =]
theorem tailRows_bot : tailRows (⊥ : YoungDiagram) = ⊥ :=
  rowLen_injective (funext fun _ ↦ by simp)

/-- Deleting the top row of `μ.consRow r₀ hr₀` recovers `μ`. -/
@[simp, grind =]
theorem tailRows_consRow (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) :
    tailRows (μ.consRow r₀ hr₀) = μ :=
  rowLen_injective (funext fun i ↦ by rw [rowLen_tailRows, rowLen_consRow_succ])

/-- The top row of `tailRows μ` has length at most `μ.rowLen 0`. -/
theorem rowLen_tailRows_zero_le (μ : YoungDiagram) :
    (tailRows μ).rowLen 0 ≤ μ.rowLen 0 := by
  rw [rowLen_tailRows]; exact μ.rowLen_anti 0 1 (Nat.zero_le 1)

/-- Prepending `μ.rowLen 0` back onto `tailRows μ` recovers `μ`. -/
@[scoped simp]
theorem consRow_tailRows (μ : YoungDiagram)
    (hr₀ : (tailRows μ).rowLen 0 ≤ μ.rowLen 0 := rowLen_tailRows_zero_le μ) :
    (tailRows μ).consRow (μ.rowLen 0) hr₀ = μ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | k
  · exact rowLen_consRow_zero (μ.rowLen 0) (tailRows μ) hr₀
  · rw [rowLen_consRow_succ, rowLen_tailRows]

/-! ### Headline expansions of `standardCount` and symmetric-group Specht module dimensions -/

/-- Pointwise `(μ.colLen 0 + 1)`-term alternating binomial expansion over `ℚ` for
`standardCount (μ.consRow (n - μ.card) _)` (`n ≥ μ.card + μ.rowLen 0`). -/
theorem cast_standardCount_consRow_eq_sum_restrictedStandardCount (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℚ) ^ h * (restrictedStandardCount μ h 0 : ℚ) * (n.choose (μ.card - h) : ℚ) := by
  rw [cast_standardCount_consRow_eq_sum_altBinomCoeff μ hn]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [altBinomCoeff_eq_restrictedStandardCount]

/-- Pointwise `(μ.colLen 0 + 1)`-term alternating binomial expansion over `ℤ` for
`standardCount (μ.consRow (n - μ.card) _)` (`n ≥ μ.card + μ.rowLen 0`). -/
theorem intCast_standardCount_consRow_eq_sum_restrictedStandardCount (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount μ h 0 : ℤ) * (n.choose (μ.card - h) : ℤ) := by
  rw [intCast_standardCount_consRow_eq_sum_altBinomCoeffInt μ hn]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [altBinomCoeffInt_eq_restrictedStandardCount]

/-- For `n ≥ μ.card + μ.rowLen 0`, the dimension over `ℚ` of `spechtModule` attached to
`(n - μ.card, μ) ⊢ n` equals `(rasalaPoly μ).eval (n : ℚ)`. -/
theorem cast_finrank_spechtModule_consRow_eq_eval_rasalaPoly (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (Module.finrank ℚ
        (spechtModule (R := ℚ)
          ((μ.consRow (n - μ.card) (by omega)).toPartition (card_consRow_sub_card hn))) : ℚ) =
      (rasalaPoly μ).eval (n : ℚ) := by
  rw [finrank_spechtModule, ofPartition_toPartition, eval_natCast_rasalaPoly μ hn]

/-- For `n ≥ μ.card + μ.rowLen 0`, the complex dimension of `spechtModuleℂ` attached to
`(n - μ.card, μ) ⊢ n` equals `(rasalaPoly μ).eval (n : ℚ)`. -/
theorem cast_finrank_spechtModuleℂ_consRow_eq_eval_rasalaPoly (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (Module.finrank ℂ
        (spechtModuleℂ
          ((μ.consRow (n - μ.card) (by omega)).toPartition (card_consRow_sub_card hn))) : ℚ) =
      (rasalaPoly μ).eval (n : ℚ) := by
  rw [finrank_spechtModuleℂ]; exact cast_finrank_spechtModule_consRow_eq_eval_rasalaPoly μ hn

/-- Alternating binomial formula for the dimension of the rational Specht module of `S_n` attached
to `(n - μ.card, μ) ⊢ n` (`n ≥ μ.card + μ.rowLen 0`). -/
theorem intCast_finrank_spechtModule_consRow_eq_sum_restrictedStandardCount (μ : YoungDiagram)
    {n : ℕ} (hn : μ.card + μ.rowLen 0 ≤ n) :
    (Module.finrank ℚ
        (spechtModule (R := ℚ)
          ((μ.consRow (n - μ.card) (by omega)).toPartition (card_consRow_sub_card hn))) : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount μ h 0 : ℤ) * (n.choose (μ.card - h) : ℤ) := by
  rw [finrank_spechtModule, ofPartition_toPartition]
  exact intCast_standardCount_consRow_eq_sum_restrictedStandardCount μ hn

/-- Alternating binomial formula for the dimension of the irreducible complex Specht representation
`spechtModuleℂ` of `S_n` attached to `(n - μ.card, μ) ⊢ n` (`n ≥ μ.card + μ.rowLen 0`). -/
theorem intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount (μ : YoungDiagram)
    {n : ℕ} (hn : μ.card + μ.rowLen 0 ≤ n) :
    (Module.finrank ℂ
        (spechtModuleℂ
          ((μ.consRow (n - μ.card) (by omega)).toPartition (card_consRow_sub_card hn))) : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount μ h 0 : ℤ) * (n.choose (μ.card - h) : ℤ) := by
  rw [finrank_spechtModuleℂ]
  exact intCast_finrank_spechtModule_consRow_eq_sum_restrictedStandardCount μ hn

/-- Partition-indexed dimension formula for the rational Specht module of `S_n` attached to
`(n - k, ν) ⊢ n` for `ν : k.Partition` and `n ≥ k + (ofPartition ν).rowLen 0`. -/
theorem intCast_finrank_spechtModule_ofPartition_eq_sum_restrictedStandardCount {k : ℕ}
    (ν : k.Partition) {n : ℕ} (hn : k + (ofPartition ν).rowLen 0 ≤ n) :
    (Module.finrank ℚ
        (spechtModule (R := ℚ)
          (((ofPartition ν).consRow (n - k) (by omega)).toPartition (n := n)
            (by rw [card_consRow, card_ofPartition]; omega))) : ℤ) =
      ∑ h ∈ Finset.range (ν.parts.card + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount (ofPartition ν) h 0 : ℤ) *
          (n.choose (k - h) : ℤ) := by
  have hn' : (ofPartition ν).card + (ofPartition ν).rowLen 0 ≤ n := by rwa [card_ofPartition]
  have hdiag : (ofPartition ν).consRow (n - k) (by omega) =
      (ofPartition ν).consRow (n - (ofPartition ν).card) (by omega) :=
    rowLen_injective (funext fun i ↦ by rcases i with _ | j <;> simp [card_ofPartition])
  have hpart :
      (((ofPartition ν).consRow (n - k) (by omega)).toPartition (n := n)
          (by rw [card_consRow, card_ofPartition]; omega)) =
        (((ofPartition ν).consRow (n - (ofPartition ν).card) (by omega)).toPartition
          (card_consRow_sub_card hn')) := by
    apply Nat.Partition.ext; rw [toPartition_parts, toPartition_parts, hdiag]
  rw [hpart,
    intCast_finrank_spechtModule_consRow_eq_sum_restrictedStandardCount (ofPartition ν) hn',
    colLen_zero_ofPartition, card_ofPartition]

/-- Partition-indexed dimension formula for the irreducible complex Specht representation
`spechtModuleℂ` of `S_n` attached to `(n - k, ν) ⊢ n` (`n ≥ k + (ofPartition ν).rowLen 0`). -/
theorem intCast_finrank_spechtModuleℂ_ofPartition_eq_sum_restrictedStandardCount {k : ℕ}
    (ν : k.Partition) {n : ℕ} (hn : k + (ofPartition ν).rowLen 0 ≤ n) :
    (Module.finrank ℂ
        (spechtModuleℂ
          (((ofPartition ν).consRow (n - k) (by omega)).toPartition (n := n)
            (by rw [card_consRow, card_ofPartition]; omega))) : ℤ) =
      ∑ h ∈ Finset.range (ν.parts.card + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount (ofPartition ν) h 0 : ℤ) *
          (n.choose (k - h) : ℤ) := by
  rw [finrank_spechtModuleℂ]
  exact intCast_finrank_spechtModule_ofPartition_eq_sum_restrictedStandardCount ν hn

/-! ### Tail-row self-expansion formula: erratum disproof and sharp repair -/

private lemma colLen_eq_card_filter_rowLens (μ : YoungDiagram) (j : ℕ) :
    μ.colLen j = ((μ.rowLens : Multiset ℕ).filter (j < ·)).card := by
  conv_lhs => rw [← ofPartition_shapePartition μ]
  rw [colLen_ofPartition, shapePartition_parts]

/-- Disproof of the unshifted tail-row sum with `\binom{k}{k - h}` on `(2, 1) ⊢ 3`:
`standardCount (2, 1) = 2`, whereas `\sum_{h=0}^{1} (-1)^h f_h^{(1)} \binom{3}{3 - h} = -2`. -/
theorem intCast_standardCount_twoOne_ne_printed_tailRows_sum :
    let μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    0 < μ.card ∧
      (standardCount μ : ℤ) ≠
        ∑ h ∈ Finset.range (μ.colLen 0),
          (-1 : ℤ) ^ h * (restrictedStandardCount (tailRows μ) h 0 : ℤ) *
            (μ.card.choose (μ.card - h) : ℤ) := by
  dsimp only
  set μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) with hμ_def
  have htail : tailRows μ = vertical 1 := by
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow, tailRows_consRow]
  have hcard : μ.card = 3 := by
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow, card_consRow, card_vertical]
  have hcol : μ.colLen 0 = 2 := by
    rw [hμ_def, ofRowLensFin_twoOne_eq_consRow, colLen_consRow_of_lt _ (by omega),
      ← card_eq_colLen_of_rowLen_le_one (by simp), card_vertical]
  refine ⟨by omega, ?_⟩
  rw [standardCount_twoOne, hcol, htail, hcard, Finset.sum_range_succ, Finset.sum_range_one,
    restrictedStandardCount_vertical (by omega), restrictedStandardCount_vertical (by omega)]
  decide

private lemma rowLens_threeTwoOneDiagram : threeTwoOneDiagram.rowLens = [3, 2, 1] := by
  rw [threeTwoOneDiagram_def]; exact rowLens_ofRowLens_eq_self (by decide)

/-- Tail rows of `threeTwoOneDiagram` (`(3, 2, 1) ⊢ 6`) form the hook shape `(2, 1) ⊢ 3`. -/
theorem tailRows_threeTwoOneDiagram :
    tailRows threeTwoOneDiagram =
      ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_tailRows, ← getD_rowLens, rowLens_threeTwoOneDiagram]
  rcases i with _ | _ | k
  · exact (rowLen_ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) 0).symm
  · exact (rowLen_ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) 1).symm
  · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)).symm

/-- Restricted counts `f_h^{(2, 1)}` for `h = 0, 1, 2, 3` on `(2, 1) ⊢ 3`: `(2, 2, 1, 0)`. -/
theorem restrictedStandardCount_twoOne :
    let μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    restrictedStandardCount μ 0 0 = 2 ∧ restrictedStandardCount μ 1 0 = 2 ∧
      restrictedStandardCount μ 2 0 = 1 ∧ restrictedStandardCount μ 3 0 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := altBinomCoeffInt_twoOne
  rw [altBinomCoeffInt_eq_restrictedStandardCount] at h0 h1 h2 h3
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Disproof of the unshifted tail-row sum with `\binom{k}{k - h}` on `threeTwoOneDiagram`
(`(3, 2, 1) ⊢ 6`): `standardCount (3, 2, 1) = 16`, whereas the unshifted sum evaluates to
`5 ≠ 16`. -/
theorem intCast_standardCount_threeTwoOneDiagram_ne_printed_tailRows_sum :
    (standardCount threeTwoOneDiagram : ℤ) ≠
      ∑ h ∈ Finset.range (threeTwoOneDiagram.colLen 0),
        (-1 : ℤ) ^ h * (restrictedStandardCount (tailRows threeTwoOneDiagram) h 0 : ℤ) *
          (threeTwoOneDiagram.card.choose (threeTwoOneDiagram.card - h) : ℤ) := by
  have hcol : threeTwoOneDiagram.colLen 0 = 3 := by
    rw [colLen_eq_card_filter_rowLens, rowLens_threeTwoOneDiagram]; decide
  obtain ⟨hf0, hf1, hf2, _⟩ := restrictedStandardCount_twoOne
  rw [standardCount_threeTwoOneDiagram, hcol, tailRows_threeTwoOneDiagram, card_threeTwoOneDiagram,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, hf2]
  decide

/-- Universal negation of the unshifted binomial-index tail-row sum across nonempty Young diagrams.
-/
theorem not_forall_pos_intCast_standardCount_eq_printed_tailRows_sum :
    ¬ ∀ μ : YoungDiagram, 0 < μ.card →
      (standardCount μ : ℤ) =
        ∑ h ∈ Finset.range (μ.colLen 0),
          (-1 : ℤ) ^ h * (restrictedStandardCount (tailRows μ) h 0 : ℤ) *
            (μ.card.choose (μ.card - h) : ℤ) := by
  intro hall
  obtain ⟨hpos, hne⟩ := intCast_standardCount_twoOne_ne_printed_tailRows_sum
  exact hne (hall _ hpos)

private lemma colLen_tailRows_zero_add_one {μ : YoungDiagram} (hμ : 0 < μ.card) :
    (tailRows μ).colLen 0 + 1 = μ.colLen 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hμ
  have hcol : 0 < μ.colLen 0 :=
    mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
  rw [colLen_tailRows]; omega

private lemma card_tailRows_add_rowLen_le_card (μ : YoungDiagram) :
    (tailRows μ).card + (tailRows μ).rowLen 0 ≤ μ.card := by
  have hrow := rowLen_tailRows_zero_le μ
  have hle : μ.rowLen 0 ≤ μ.card := by simpa using colLen_zero_le_card μ.transpose
  rw [card_tailRows]; omega

private lemma consRow_sub_card_tailRows_eq (μ : YoungDiagram) :
    (tailRows μ).consRow (μ.card - (tailRows μ).card) (by
      have := card_tailRows_add_rowLen_le_card μ; omega) = μ := by
  have hle : μ.rowLen 0 ≤ μ.card := by simpa using colLen_zero_le_card μ.transpose
  have hsub : μ.card - (tailRows μ).card = μ.rowLen 0 := by rw [card_tailRows]; omega
  refine (rowLen_injective (funext fun i ↦ ?_)).trans (consRow_tailRows μ)
  rcases i with _ | k
  · rw [rowLen_consRow_zero, rowLen_consRow_zero, hsub]
  · rw [rowLen_consRow_succ, rowLen_consRow_succ]

/-- Repaired tail-row self-expansion over `ℤ` in terms of `restrictedStandardCount` for every
nonempty Young diagram `μ` (`0 < μ.card`). -/
theorem intCast_standardCount_eq_sum_tailRows_restrictedStandardCount {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    (standardCount μ : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0),
        (-1 : ℤ) ^ h * (restrictedStandardCount (tailRows μ) h 0 : ℤ) *
          (μ.card.choose ((tailRows μ).card - h) : ℤ) := by
  have hexp := intCast_standardCount_consRow_eq_sum_restrictedStandardCount (tailRows μ)
    (card_tailRows_add_rowLen_le_card μ)
  rwa [consRow_sub_card_tailRows_eq μ, colLen_tailRows_zero_add_one hμ] at hexp

/-- Repaired tail-row self-expansion over `ℚ` in terms of `restrictedStandardCount` (`0 < μ.card`).
-/
theorem cast_standardCount_eq_sum_tailRows_restrictedStandardCount {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    (standardCount μ : ℚ) =
      ∑ h ∈ Finset.range (μ.colLen 0),
        (-1 : ℚ) ^ h * (restrictedStandardCount (tailRows μ) h 0 : ℚ) *
          (μ.card.choose ((tailRows μ).card - h) : ℚ) := by
  have hexp := congrArg (Int.cast : ℤ → ℚ)
    (intCast_standardCount_eq_sum_tailRows_restrictedStandardCount hμ)
  push_cast at hexp; exact hexp

/-- Repaired tail-row self-expansion over `ℤ` in terms of `altBinomCoeffInt (tailRows μ)`
(`0 < μ.card`). -/
theorem intCast_standardCount_eq_sum_tailRows_altBinomCoeffInt {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    (standardCount μ : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0),
        (-1 : ℤ) ^ h * altBinomCoeffInt (tailRows μ) h *
          (μ.card.choose ((tailRows μ).card - h) : ℤ) := by
  rw [intCast_standardCount_eq_sum_tailRows_restrictedStandardCount hμ]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [altBinomCoeffInt_eq_restrictedStandardCount]

/-- Repaired tail-row self-expansion over `ℚ` in terms of `altBinomCoeff (tailRows μ)`
(`0 < μ.card`). -/
theorem cast_standardCount_eq_sum_tailRows_altBinomCoeff {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    (standardCount μ : ℚ) =
      ∑ h ∈ Finset.range (μ.colLen 0),
        (-1 : ℚ) ^ h * altBinomCoeff (tailRows μ) h *
          (μ.card.choose ((tailRows μ).card - h) : ℚ) := by
  rw [cast_standardCount_eq_sum_tailRows_restrictedStandardCount hμ]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [altBinomCoeff_eq_restrictedStandardCount]

/-- Sharpness of `0 < μ.card` in the repaired tail-row self-expansion: holds iff `0 < μ.card`. -/
theorem intCast_standardCount_eq_sum_tailRows_restrictedStandardCount_iff (μ : YoungDiagram) :
    (standardCount μ : ℤ) =
      (∑ h ∈ Finset.range (μ.colLen 0),
        (-1 : ℤ) ^ h * (restrictedStandardCount (tailRows μ) h 0 : ℤ) *
          (μ.card.choose ((tailRows μ).card - h) : ℤ)) ↔
      0 < μ.card := by
  refine ⟨fun h ↦ ?_, intCast_standardCount_eq_sum_tailRows_restrictedStandardCount⟩
  by_contra hnot
  have hcol : μ.colLen 0 = 0 := by have := colLen_zero_le_card μ; omega
  rw [hcol, Finset.range_zero, Finset.sum_empty] at h
  exact (Nat.cast_pos.mpr (standardCount_pos μ)).ne' h

/-! ### Concrete non-vacuity benchmarks on `(3, 2, 1) ⊢ 6` and `(3, 3, 2, 2) ⊢ 10` -/

private lemma altBinomCoeff_colLen_zero_eq_eval (μ : YoungDiagram) :
    altBinomCoeff μ (μ.colLen 0) =
      (-1 : ℚ) ^ (μ.colLen 0) * (rasalaPoly μ).eval ((μ.card - μ.colLen 0 : ℕ) : ℚ) := by
  have heval :
      (rasalaPoly μ).eval ((μ.card - μ.colLen 0 : ℕ) : ℚ) =
        (-1 : ℚ) ^ (μ.colLen 0) * altBinomCoeff μ (μ.colLen 0) := by
    conv_lhs => rw [rasalaPoly_eq_sum_altBinomCoeff]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (μ.colLen 0)]
    · rw [Polynomial.eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat,
        Nat.choose_self, Nat.cast_one, mul_one]
    · intro h hh hne
      have hlt : h < μ.colLen 0 := by have := Finset.mem_range.mp hh; omega
      have hchoose : (μ.card - μ.colLen 0).choose (μ.card - h) = 0 :=
        Nat.choose_eq_zero_of_lt (by have := colLen_zero_le_card μ; omega)
      rw [Polynomial.eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat, hchoose,
        Nat.cast_zero, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  rw [heval, ← mul_assoc, ← mul_pow]; norm_num

/-- Complete integral alternating binomial coefficients `a_{(3, 2, 1), h}` for `h = 0..4`:
`(16, 16, 8, 2, 0)`. -/
theorem altBinomCoeffInt_threeTwoOneDiagram :
    altBinomCoeffInt threeTwoOneDiagram 0 = 16 ∧
      altBinomCoeffInt threeTwoOneDiagram 1 = 16 ∧
      altBinomCoeffInt threeTwoOneDiagram 2 = 8 ∧
      altBinomCoeffInt threeTwoOneDiagram 3 = 2 ∧
      altBinomCoeffInt threeTwoOneDiagram 4 = 0 := by
  have hc0 : threeTwoOneDiagram.colLen 0 = 3 := by
    rw [colLen_eq_card_filter_rowLens, rowLens_threeTwoOneDiagram]; decide
  have hc1 : threeTwoOneDiagram.colLen 1 = 2 := by
    rw [colLen_eq_card_filter_rowLens, rowLens_threeTwoOneDiagram]; decide
  have hc2 : threeTwoOneDiagram.colLen 2 = 1 := by
    rw [colLen_eq_card_filter_rowLens, rowLens_threeTwoOneDiagram]; decide
  have hrow0 : threeTwoOneDiagram.rowLen 0 = 3 := by
    rw [← getD_rowLens, rowLens_threeTwoOneDiagram]; rfl
  refine ⟨by rw [altBinomCoeffInt_zero, standardCount_threeTwoOneDiagram]; rfl,
    by rw [altBinomCoeffInt_one (by rw [card_threeTwoOneDiagram]; omega),
        standardCount_threeTwoOneDiagram]; rfl,
    by rw [altBinomCoeffInt_eq_restrictedStandardCount,
        restrictedStandardCount_threeTwoOneDiagram_two (by omega)]; rfl, ?_,
    altBinomCoeffInt_eq_zero_of_colLen_lt (by omega)⟩
  apply Int.cast_injective (α := ℚ)
  rw [intCast_altBinomCoeffInt, show (3 : ℕ) = threeTwoOneDiagram.colLen 0 from hc0.symm,
    altBinomCoeff_colLen_zero_eq_eval, rasalaPoly_def, card_threeTwoOneDiagram, hc0,
    standardCount_threeTwoOneDiagram]
  have hden : rasalaDenomRoots threeTwoOneDiagram = {3, 5, 7} := by
    rw [rasalaDenomRoots_def, hrow0, show Finset.range 3 = {0, 1, 2} by decide]
    simp [card_threeTwoOneDiagram, hc0, hc1, hc2]
  have hroots : rasalaNumerRoots threeTwoOneDiagram = {0, 1, 2, 4, 6, 8} := by
    rw [rasalaNumerRoots_def, card_threeTwoOneDiagram, hrow0, hden]; decide
  rw [hroots]; norm_num

/-- Restricted counts `f_h^{(3, 2, 1)}` for `h = 0..4` on `(3, 2, 1) ⊢ 6`: `(16, 16, 8, 2, 0)`. -/
theorem restrictedStandardCount_threeTwoOneDiagram :
    restrictedStandardCount threeTwoOneDiagram 0 0 = 16 ∧
      restrictedStandardCount threeTwoOneDiagram 1 0 = 16 ∧
      restrictedStandardCount threeTwoOneDiagram 2 0 = 8 ∧
      restrictedStandardCount threeTwoOneDiagram 3 0 = 2 ∧
      restrictedStandardCount threeTwoOneDiagram 4 0 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := altBinomCoeffInt_threeTwoOneDiagram
  rw [altBinomCoeffInt_eq_restrictedStandardCount] at h0 h1 h2 h3 h4
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
    by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- Joint non-vacuity of the complex Specht dimension formula on `threeTwoOneDiagram` at `n = 9`
(padded shape `(3, 3, 2, 1) ⊢ 9`), evaluating to `168`. -/
theorem finrank_spechtModuleℂ_threeTwoOneDiagram_consRow_nine :
    Module.finrank ℂ
        (spechtModuleℂ
          ((threeTwoOneDiagram.consRow (9 - threeTwoOneDiagram.card)
              (by rw [← getD_rowLens, rowLens_threeTwoOneDiagram, card_threeTwoOneDiagram]
                  decide)).toPartition
            (card_consRow_sub_card (by
              rw [← getD_rowLens, rowLens_threeTwoOneDiagram, card_threeTwoOneDiagram]
              decide)))) = 168 := by
  have hcol0 : threeTwoOneDiagram.colLen 0 = 3 := by
    rw [colLen_eq_card_filter_rowLens, rowLens_threeTwoOneDiagram]; decide
  have hn : threeTwoOneDiagram.card + threeTwoOneDiagram.rowLen 0 ≤ 9 := by
    rw [← getD_rowLens, rowLens_threeTwoOneDiagram, card_threeTwoOneDiagram]; decide
  have hdim := intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount
    threeTwoOneDiagram hn
  obtain ⟨hf0, hf1, hf2, hf3, _⟩ := restrictedStandardCount_threeTwoOneDiagram
  conv_rhs at hdim =>
    rw [hcol0, card_threeTwoOneDiagram, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, hf2, hf3]
  have hdim' : (Module.finrank ℂ _ : ℤ) = (168 : ℤ) := hdim.trans (by decide)
  exact_mod_cast hdim'

private lemma rowLens_threeThreeTwoTwoDiagram :
    threeThreeTwoTwoDiagram.rowLens = [3, 3, 2, 2] := by
  rw [threeThreeTwoTwoDiagram_def]; exact rowLens_ofRowLens_eq_self (by decide)

private lemma colLen_threeThreeTwoTwoDiagram_vals :
    threeThreeTwoTwoDiagram.colLen 0 = 4 ∧
      threeThreeTwoTwoDiagram.colLen 1 = 4 ∧
      threeThreeTwoTwoDiagram.colLen 2 = 2 :=
  ⟨by rw [colLen_eq_card_filter_rowLens, rowLens_threeThreeTwoTwoDiagram]; decide,
   by rw [colLen_eq_card_filter_rowLens, rowLens_threeThreeTwoTwoDiagram]; decide,
   by rw [colLen_eq_card_filter_rowLens, rowLens_threeThreeTwoTwoDiagram]; decide⟩

/-- Hook-length evaluation `standardCount (3, 3, 2, 2) = 252` on `threeThreeTwoTwoDiagram`. -/
@[scoped simp]
theorem standardCount_threeThreeTwoTwoDiagram :
    standardCount threeThreeTwoTwoDiagram = 252 := by
  obtain ⟨hc0, hc1, hc2⟩ := colLen_threeThreeTwoTwoDiagram_vals
  have hr0 : threeThreeTwoTwoDiagram.rowLen 0 = 3 := by
    rw [← getD_rowLens, rowLens_threeThreeTwoTwoDiagram]; rfl
  have hr1 : threeThreeTwoTwoDiagram.rowLen 1 = 3 := by
    rw [← getD_rowLens, rowLens_threeThreeTwoTwoDiagram]; rfl
  have hr2 : threeThreeTwoTwoDiagram.rowLen 2 = 2 := by
    rw [← getD_rowLens, rowLens_threeThreeTwoTwoDiagram]; rfl
  have hr3 : threeThreeTwoTwoDiagram.rowLen 3 = 2 := by
    rw [← getD_rowLens, rowLens_threeThreeTwoTwoDiagram]; rfl
  have hmul := standardCount_mul_prod_hookLength threeThreeTwoTwoDiagram
  have hprod :
      ∏ c ∈ threeThreeTwoTwoDiagram.cells, threeThreeTwoTwoDiagram.hookLength c = 14400 := by
    rw [threeThreeTwoTwoDiagram.prod_cells_eq_prod_range hc0.le]
    simp [Finset.prod_range_succ, hookLength_def, armLength_def, legLength_def,
      hr0, hr1, hr2, hr3, hc0, hc1, hc2]
  rw [hprod, card_threeThreeTwoTwoDiagram] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 14400)
    (hmul.trans (by decide : (10 : ℕ).factorial = 252 * 14400))

/-- Alternating binomial coefficients `a_0 = a_1 = 252`, `a_4 = 9`, `a_5 = 0` on `(3, 3, 2, 2)`. -/
theorem altBinomCoeffInt_threeThreeTwoTwoDiagram :
    altBinomCoeffInt threeThreeTwoTwoDiagram 0 = 252 ∧
      altBinomCoeffInt threeThreeTwoTwoDiagram 1 = 252 ∧
      altBinomCoeffInt threeThreeTwoTwoDiagram 4 = 9 ∧
      altBinomCoeffInt threeThreeTwoTwoDiagram 5 = 0 := by
  obtain ⟨hc0, hc1, hc2⟩ := colLen_threeThreeTwoTwoDiagram_vals
  have hrow0 : threeThreeTwoTwoDiagram.rowLen 0 = 3 := by
    rw [← getD_rowLens, rowLens_threeThreeTwoTwoDiagram]; rfl
  refine ⟨by rw [altBinomCoeffInt_zero, standardCount_threeThreeTwoTwoDiagram]; rfl,
    by rw [altBinomCoeffInt_one (by rw [card_threeThreeTwoTwoDiagram]; omega),
        standardCount_threeThreeTwoTwoDiagram]; rfl, ?_,
    altBinomCoeffInt_eq_zero_of_colLen_lt (by omega)⟩
  apply Int.cast_injective (α := ℚ)
  rw [intCast_altBinomCoeffInt, show (4 : ℕ) = threeThreeTwoTwoDiagram.colLen 0 from hc0.symm,
    altBinomCoeff_colLen_zero_eq_eval, rasalaPoly_def, card_threeThreeTwoTwoDiagram, hc0,
    standardCount_threeThreeTwoTwoDiagram]
  have hden : rasalaDenomRoots threeThreeTwoTwoDiagram = {6, 7, 10} := by
    rw [rasalaDenomRoots_def, hrow0, show Finset.range 3 = {0, 1, 2} by decide]
    simp [card_threeThreeTwoTwoDiagram, hc0, hc1, hc2]
  have hroots :
      rasalaNumerRoots threeThreeTwoTwoDiagram = {0, 1, 2, 3, 4, 5, 8, 9, 11, 12} := by
    rw [rasalaNumerRoots_def, card_threeThreeTwoTwoDiagram, hrow0, hden]; decide
  rw [hroots, show (10 : ℕ).factorial = 3628800 by decide]; norm_num

/-- Restricted counts `f_0 = f_1 = 252`, `f_4 = 9`, `f_5 = 0` on `(3, 3, 2, 2) ⊢ 10`. -/
theorem restrictedStandardCount_threeThreeTwoTwoDiagram :
    restrictedStandardCount threeThreeTwoTwoDiagram 0 0 = 252 ∧
      restrictedStandardCount threeThreeTwoTwoDiagram 1 0 = 252 ∧
      restrictedStandardCount threeThreeTwoTwoDiagram 4 0 = 9 ∧
      restrictedStandardCount threeThreeTwoTwoDiagram 5 0 = 0 := by
  obtain ⟨h0, h1, h4, h5⟩ := altBinomCoeffInt_threeThreeTwoTwoDiagram
  rw [altBinomCoeffInt_eq_restrictedStandardCount] at h0 h1 h4 h5
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h4, by exact_mod_cast h5⟩

end Papers.arxiv_2410_16758
