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

public import PaperLib.Combinatorics.LegendrePair.Defs
public import PaperLib.Combinatorics.LegendrePair.Hadamard
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Background: Quadratic Characters, Correlations, Gray Map, and Hadamard Matrices

This module formalizes the preliminary definitions and results of Section 2
(`\label{sec: background}`, `lines 225–407`) of Jedwab and Pender, *Two constructions of
quaternary Legendre pairs of even length* (`main.tex`,
`arXiv:2408.08472`), building on the sequence, Gray map, and Hadamard matrix modules
`PaperLib.Combinatorics.LegendrePair.Defs` and `PaperLib.Combinatorics.LegendrePair.Hadamard`:

1. **Complex-valued quadratic character (`quadCharC`, `\label{eq:chidefn}`)**: embeds Mathlib's
   integer-valued `quadraticChar F` into `ℂ`, with API lemmas for evaluation, `0`, `1`,
   multiplicativity, conjugation (`star`), value dichotomy `{0, 1, -1}`, and square/non-square
   characterizations.
2. **Quadratic character sum and sign identities (`prop_chiprops_*`, `\label{prop:chiprops}`)**:
   vanishing total sum $\sum_{h \in F} \chi(h) = 0$, shifted product sum
   $\sum_{h \in F} \chi(h)\chi(h + d) = -1$ for $d \neq 0$, and the sign at $-1$,
   $\chi(-1) = (-1)^{(|F| - 1)/2}$, over any finite field `F` of odd characteristic.
3. **Length-$10$ quaternary Legendre pair witness (`exampleTwoSeqA`, `exampleTwoSeqB`,
   `ex_quaternary_legendre_pair`, `\label{ex: quaternary legendre pair}`)**: explicit length-$10$
   quaternary sequences verified via `Combinatorics.isLegendrePair_comp_gaussianIntToComplex` and
   `decide`.
4. **Symmetric binary cross-correlation identity (`ob_symamic`, `\label{ob:symamic}`)**:
   specializes `Combinatorics.periodicCrossCorr_eq_self_of_isSymmetricSeq` to complex binary
   symmetric sequences.
5. **Length-parity and row-sum normalizations (`sec2_remark_odd_binary_length_and_sum`,
   `sec2_remark_even_quaternary_sum`, `lines 344–357`)**: specializes the Fletcher–Gysin–Seberry
   odd-length obstruction for binary Legendre pairs and the Kotsireas–Winterhof phase-normalized
   row-sum equations for odd- and even-length quaternary Legendre pairs.

## Main declarations

- `Papers.«arxiv-2408.08472».quadCharC`,
  `Papers.«arxiv-2408.08472».quadCharC_def`,
  `Papers.«arxiv-2408.08472».quadCharC_apply`,
  `Papers.«arxiv-2408.08472».quadCharC_zero`,
  `Papers.«arxiv-2408.08472».quadCharC_one`,
  `Papers.«arxiv-2408.08472».quadCharC_mul`,
  `Papers.«arxiv-2408.08472».quadCharC_star`,
  `Papers.«arxiv-2408.08472».quadCharC_eq_zero_or_one_or_neg_one`,
  `Papers.«arxiv-2408.08472».quadCharC_eq_zero_iff`,
  `Papers.«arxiv-2408.08472».quadCharC_ne_zero_iff`,
  `Papers.«arxiv-2408.08472».quadCharC_eq_one_or_neg_one_of_ne_zero`,
  `Papers.«arxiv-2408.08472».quadCharC_one_iff_isSquare`,
  `Papers.«arxiv-2408.08472».quadCharC_neg_one_iff_not_isSquare`.
- `Papers.«arxiv-2408.08472».prop_chiprops_sum`,
  `Papers.«arxiv-2408.08472».prop_chiprops_mul_add`,
  `Papers.«arxiv-2408.08472».prop_chiprops_neg_one`.
- `Papers.«arxiv-2408.08472».exampleTwoSeqA`,
  `Papers.«arxiv-2408.08472».exampleTwoSeqA_def`,
  `Papers.«arxiv-2408.08472».exampleTwoSeqB`,
  `Papers.«arxiv-2408.08472».exampleTwoSeqB_def`,
  `Papers.«arxiv-2408.08472».ex_quaternary_legendre_pair`.
- `Papers.«arxiv-2408.08472».ob_symamic`.
- `Papers.«arxiv-2408.08472».sec2_remark_odd_binary_length_and_sum`,
  `Papers.«arxiv-2408.08472».sec2_remark_even_quaternary_sum`.

## Source correspondence

`main.tex` (`lines 225–407`):
- `\label{eq:chidefn}` (`lines 234–240`): `Papers.«arxiv-2408.08472».quadCharC` and its
  API lemmas (`quadCharC_def`, `quadCharC_apply`, `quadCharC_zero`, `quadCharC_one`,
  `quadCharC_mul`, `quadCharC_star`, `quadCharC_eq_zero_or_one_or_neg_one`,
  `quadCharC_eq_zero_iff`, `quadCharC_ne_zero_iff`, `quadCharC_eq_one_or_neg_one_of_ne_zero`,
  `quadCharC_one_iff_isSquare`, `quadCharC_neg_one_iff_not_isSquare`).
- `\label{prop:chiprops}` (`lines 246–258`):
  `Papers.«arxiv-2408.08472».prop_chiprops_sum` (`(i)`),
  `Papers.«arxiv-2408.08472».prop_chiprops_mul_add` (`(ii)`), and
  `Papers.«arxiv-2408.08472».prop_chiprops_neg_one` (`(iii)`).
- Sequence alphabets, periodic correlations, complementary pairs, and Legendre pairs
  (`lines 264–291`): `Combinatorics.IsQuaternarySeq`, `Combinatorics.IsBinarySeq`,
  `Combinatorics.IsTernarySeq`, `Combinatorics.periodicCrossCorr`, `Combinatorics.periodicAutocorr`,
  `Combinatorics.IsComplementaryPair`, and `Combinatorics.IsLegendrePair`
  (`PaperLib.Combinatorics.LegendrePair.Defs`).
- `\label{ex: quaternary legendre pair}` (`lines 293–300`):
  `Papers.«arxiv-2408.08472».exampleTwoSeqA`,
  `Papers.«arxiv-2408.08472».exampleTwoSeqB`, and
  `Papers.«arxiv-2408.08472».ex_quaternary_legendre_pair`.
- `\label{eq: amicable}` and symmetric sequences (`lines 302–312`): `Combinatorics.IsAmicableSet`
  and `Combinatorics.IsSymmetricSeq` (`PaperLib.Combinatorics.LegendrePair.Defs`).
- `\label{ob:symamic}` (`lines 314–319`): `Papers.«arxiv-2408.08472».ob_symamic`.
- `\label{eqn:graymap}` and `\label{eq: real-complex correlations}` (`lines 321–342`):
  `Combinatorics.grayPairSeq` and `Combinatorics.periodicAutocorr_grayPairSeq`
  (`PaperLib.Combinatorics.LegendrePair.Defs`).
- Section 2 Remarks `(i)` and `(ii)` (`lines 344–357`):
  `Papers.«arxiv-2408.08472».sec2_remark_odd_binary_length_and_sum` (`(i)`),
  `Papers.«arxiv-2408.08472».sec2_remark_even_quaternary_sum` (`(ii)`), and
  `Combinatorics.KotsireasWinterhofConjecture` (`PaperLib.Combinatorics.LegendrePair.Defs`).
- `\label{subsec: hadamard matrices}` (`lines 362–407`): `Combinatorics.IsQuaternaryHadamard`,
  `Combinatorics.IsBinaryHadamard`, `Combinatorics.PaleyHadamardConjecture`,
  `Combinatorics.TurynHadamardConjecture`,
  `Combinatorics.exists_isBinaryHadamard_two_mul_of_isQuaternaryHadamard`,
  `Combinatorics.exists_isQuaternaryHadamard_two_mul_add_two_of_isLegendrePair`,
  `Combinatorics.exists_isQuaternaryHadamard_two_pow_mul`, and
  `Combinatorics.KotsireasWinterhofConjecture.turyn_and_paley`
  (`PaperLib.Combinatorics.LegendrePair.Hadamard`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

/-! ### 1. Complex-Valued Quadratic Character -/

section QuadraticChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The complex-valued extended quadratic character $\chi : F \to \mathbb{C}$ on a finite field
`F`, taking value `0` at `0`, `1` on nonzero squares, and `-1` on non-squares. -/
noncomputable def quadCharC (α : F) : ℂ :=
  (quadraticChar F α : ℂ)

variable (F) in
theorem quadCharC_def (α : F) : quadCharC F α = (quadraticChar F α : ℂ) := rfl

variable (F) in
@[simp, grind =]
theorem quadCharC_apply (α : F) : quadCharC F α = (quadraticChar F α : ℂ) := rfl

variable (F) in
theorem quadCharC_zero : quadCharC F 0 = 0 := by
  simp

variable (F) in
theorem quadCharC_one : quadCharC F 1 = 1 := by
  simp

variable (F) in
/-- Multiplicativity of the complex-valued quadratic character:
$\chi(\alpha \beta) = \chi(\alpha) \chi(\beta)$. -/
theorem quadCharC_mul (α β : F) :
    quadCharC F (α * β) = quadCharC F α * quadCharC F β := by
  simp [map_mul]

variable (F) in
/-- Complex conjugation fixes `quadCharC F α` because its values lie in `ℤ`. -/
theorem quadCharC_star (α : F) : star (quadCharC F α) = quadCharC F α := by
  simp

variable (F) in
/-- Every value of `quadCharC F` lies in `{0, 1, -1}`. -/
theorem quadCharC_eq_zero_or_one_or_neg_one (α : F) :
    quadCharC F α = 0 ∨ quadCharC F α = 1 ∨ quadCharC F α = -1 := by
  rcases quadraticChar_isQuadratic F α with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))

variable (F) in
theorem quadCharC_eq_zero_iff {α : F} : quadCharC F α = 0 ↔ α = 0 := by
  rw [quadCharC_apply, Int.cast_eq_zero, quadraticChar_eq_zero_iff]

variable (F) in
theorem quadCharC_ne_zero_iff {α : F} : quadCharC F α ≠ 0 ↔ α ≠ 0 :=
  (quadCharC_eq_zero_iff F).not

variable (F) in
/-- On nonzero elements `α : F`, `quadCharC F α` equals `1` or `-1`. -/
theorem quadCharC_eq_one_or_neg_one_of_ne_zero {α : F} (hα : α ≠ 0) :
    quadCharC F α = 1 ∨ quadCharC F α = -1 := by
  rcases quadraticChar_dichotomy hα with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

variable (F) in
theorem quadCharC_one_iff_isSquare {α : F} (hα : α ≠ 0) :
    quadCharC F α = 1 ↔ IsSquare α := by
  rw [quadCharC_apply, ← Int.cast_one, Int.cast_inj, quadraticChar_one_iff_isSquare hα]

variable (F) in
theorem quadCharC_neg_one_iff_not_isSquare {α : F} :
    quadCharC F α = -1 ↔ ¬ IsSquare α := by
  rw [quadCharC_apply, show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by simp, Int.cast_inj,
    quadraticChar_neg_one_iff_not_isSquare]

/-- **Vanishing sum of the quadratic character**: over a finite field `F` of odd characteristic,
$\sum_{h \in F} \chi(h) = 0$. -/
theorem prop_chiprops_sum (hF : ringChar F ≠ 2) :
    ∑ h : F, quadCharC F h = 0 := by
  simp only [quadCharC_apply, ← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]

/-- **Shifted quadratic character correlation**: over a finite field `F` of odd characteristic,
for any nonzero shift $d \in F$, $\sum_{h \in F} \chi(h)\chi(h + d) = -1$. -/
theorem prop_chiprops_mul_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ h : F, quadCharC F h * quadCharC F (h + d) = -1 := by
  have hsum : ∑ h : F, quadraticChar F h * quadraticChar F (h + d) = -1 := by
    have hterm : ∀ h : F, quadraticChar F h * quadraticChar F (h + d) =
        quadraticChar F (-1) * quadraticChar F (h * (-d - h)) := fun h ↦ by
      rw [← map_mul, show h * (h + d) = -1 * (h * (-d - h)) by ring, map_mul]
    simp_rw [hterm, ← Finset.mul_sum, TauCeti.sum_quadraticChar_mul_sub hF (-d)]
    rw [show (if -d = (0 : F) then (Fintype.card F : ℤ) - 1 else -1) = -1 by
        simp [neg_ne_zero.mpr hd],
      ← mul_assoc, ← sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_mul]
  simp only [quadCharC_apply, ← Int.cast_mul, ← Int.cast_sum, hsum, Int.cast_neg, Int.cast_one]

/-- **Quadratic character at `-1`**: over a finite field `F` of odd characteristic,
$\chi(-1) = (-1)^{(|F| - 1)/2}$. -/
theorem prop_chiprops_neg_one (hF : ringChar F ≠ 2) :
    quadCharC F (-1) = (-1 : ℂ) ^ ((Fintype.card F - 1) / 2) := by
  have hmod : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hdiv : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by omega
  rw [quadCharC_apply, quadraticChar_neg_one hF, ZMod.χ₄_eq_neg_one_pow hmod, hdiv]
  simp

end QuadraticChar

/-! ### 2. Length-10 Quaternary Legendre Pair Example -/

section LengthTenExample

/-- First sequence $(i, -1, -i, i, 1, 1, 1, i, -i, -1)$ of the length-$10$ quaternary Legendre
pair example. -/
noncomputable def exampleTwoSeqA : Fin 10 → ℂ :=
  GaussianInt.toComplex ∘ ![⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨0, 1⟩, 1, 1, 1, ⟨0, 1⟩, ⟨0, -1⟩, -1]

theorem exampleTwoSeqA_def :
    exampleTwoSeqA =
      GaussianInt.toComplex ∘ ![⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨0, 1⟩, 1, 1, 1, ⟨0, 1⟩, ⟨0, -1⟩, -1] :=
  rfl

/-- Second sequence $(-1, -1, 1, 1, -1, 1, -1, 1, 1, -1)$ of the length-$10$ quaternary Legendre
pair example. -/
noncomputable def exampleTwoSeqB : Fin 10 → ℂ :=
  GaussianInt.toComplex ∘ ![-1, -1, 1, 1, -1, 1, -1, 1, 1, -1]

theorem exampleTwoSeqB_def :
    exampleTwoSeqB = GaussianInt.toComplex ∘ ![-1, -1, 1, 1, -1, 1, -1, 1, 1, -1] :=
  rfl

/-- Explicit verification that `(exampleTwoSeqA, exampleTwoSeqB)` forms a quaternary Legendre pair
of length `10`. -/
theorem ex_quaternary_legendre_pair :
    Combinatorics.IsLegendrePair exampleTwoSeqA exampleTwoSeqB :=
  (Combinatorics.isLegendrePair_comp_gaussianIntToComplex
    ![⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨0, 1⟩, 1, 1, 1, ⟨0, 1⟩, ⟨0, -1⟩, -1]
    ![-1, -1, 1, 1, -1, 1, -1, 1, 1, -1]).mpr (by decide)

end LengthTenExample

/-! ### 3. Symmetric Binary Cross-Correlations and Row-Sum Remarks -/

section CorrelationsAndRemarks

/-- **Symmetric binary cross-correlation identity**: if `w` and `x` are length-`N` symmetric binary
complex sequences, then $R_{w, x}(u) = R_{x, w}(u)$ for every shift `u : Fin N`. -/
theorem ob_symamic {N : ℕ} {w x : Fin N → ℂ}
    (hw : Combinatorics.IsBinarySeq w) (hx : Combinatorics.IsBinarySeq x)
    (hw_symm : Combinatorics.IsSymmetricSeq w) (hx_symm : Combinatorics.IsSymmetricSeq x) :
    ∀ u : Fin N, Combinatorics.periodicCrossCorr w x u = Combinatorics.periodicCrossCorr x w u :=
  Combinatorics.periodicCrossCorr_eq_self_of_isSymmetricSeq hw_symm hx_symm hw.star_eq hx.star_eq

/-- **Fletcher–Gysin–Seberry odd-length and unit-sum normalization**: any binary Legendre pair
`(a, b)` of positive length `1 ≤ N` has odd length `Odd N` and admits fourth-root phase scalings
`c₁, c₂ ∈ {1, i, -1, -i}` normalizing both sequence sums to `1`. -/
theorem sec2_remark_odd_binary_length_and_sum {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → ℂ}
    (ha : Combinatorics.IsBinarySeq a) (hb : Combinatorics.IsBinarySeq b)
    (hab : Combinatorics.IsLegendrePair a b) :
    Odd N ∧
      ∃ c₁ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
        ∃ c₂ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
          ∑ k, c₁ * a k = 1 ∧ ∑ k, c₂ * b k = 1 := by
  have hodd : Odd N := Combinatorics.odd_of_isLegendrePair_of_isBinarySeq hN ha hb hab
  exact ⟨hodd, Combinatorics.exists_phase_sum_eq_one_of_isLegendrePair_odd hodd hab⟩

/-- **Kotsireas–Winterhof even-length row-sum normalization**: for any quaternary Legendre pair
`(a, b)` of positive even length `N`, there exists `c ∈ {1, i, -1, -i}` such that, up to swapping
`a` and `b`, the scaled pair has sequence sums `1 + i` and `0`. -/
theorem sec2_remark_even_quaternary_sum {N : ℕ} (hN : 1 ≤ N) (heven : Even N)
    {a b : Fin N → ℂ} (hab : Combinatorics.IsLegendrePair a b) :
    ∃ c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
      (∑ k, c * a k = 1 + Complex.I ∧ ∑ k, b k = 0) ∨
        (∑ k, c * b k = 1 + Complex.I ∧ ∑ k, a k = 0) :=
  Combinatorics.exists_phase_sum_eq_of_isLegendrePair_even hN heven hab

end CorrelationsAndRemarks

end Papers.arxiv_2408_08472
