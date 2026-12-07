module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keller, Mert Ugurlu, "Fixation
   probability in Moran-like Processes on graphs", arXiv:2403.12598,
   https://arxiv.org/abs/2403.12598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12598.SpatialMoranModel

import PaperLib.Probability.MarkovChain.PotentialTheory
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Spatial Moran Processes with Three Individuals and the Galanis Weight Matrix

This module formalizes Sections 4.2 and 4.3 of Peter Keller and Mert Ugurlu,
*Fixation probability in Moran-like Processes on graphs* (`arXiv:2403.12598v2`), in Lean with
standard axioms:

1. **Three-individual configurations, canonical slices, and general $3 \times 3$ transition table**:
   explicit enumeration of the eight configurations on `Fin 3` (`threeConfig000` through
   `threeConfig111`), canonical slices `configSlice (Fin 3) 1` and `configSlice (Fin 3) 2`, the
   six-parameter weight matrix `threeWeightMatrix`, and the complete off-diagonal transition matrix
   entries of `micSMPMatrix (threeWeightMatrix ...) (uniformPolicy (Fin 3)) r`.
2. **Initial-law mixture decomposition and two-slice mixtures**:
   general finite-state Dirac decomposition `fixationProb_eq_sum` expressing `fixationProb` as a
   convex combination of `fixationProbFrom`, and the resulting two-slice Moran fixation mixture
   formulas (`fixationProb_finThree_of_restrict`, `fixationProb_finThree_mixture`) for initial
   distributions supported on `configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2`.
3. **Galanis weight matrix, non-isothermality, and slice rate variation**:
   `galanisMatrix` is row-stochastic and irreducible, not isothermal, and has unique stationary
   policy `![2 / 7, 2 / 7, 3 / 7]`, under which `probIncrease` varies across `configSlice (Fin 3) 1`
   (`2 / 7` at `threeConfig100` versus `3 / 7` at `threeConfig001`).
4. **Neutral fixation probabilities on the Galanis graph and non-stationary Moran regimes**:
   closed-form harmonic fixation vector `galanisNeutralFixationCandidate` verified on all eight
   configurations via discrete exterior Dirichlet potential theory and two-step absorption, the
   exact rational fixation formula `fixationProb_galanisMatrix_neutral` for single-mutant initial
   laws `galanisInitOne` and arbitrary selection policies `galanisPolicy`, the three sufficient
   parameter families for neutral Moran fixation (`1 / 3`) together with an exact polynomial `iff`
   characterization, interior non-stationary witnesses for all three regimes, and an explicit
   strictly positive policy achieving Moran fixation from one initial mutant while failing Moran
   fixation from two initial mutants (`exists_finThree_moranFixation_one_not_two`).

## Main declarations

* Configurations & transition table: `threeConfig000`, `threeConfig010`, `threeConfig001`,
  `threeConfig100`, `threeConfig110`, `threeConfig011`, `threeConfig101`, `threeConfig111`,
  `eq_threeConfig_cases`, `configSlice_finThree_one`, `configSlice_finThree_two`,
  `threeWeightMatrix`, `threeWeightMatrix_mem_rowStochastic`,
  `micSMPMatrix_threeWeightMatrix_threeConfig010_of_ne`,
  `micSMPMatrix_threeWeightMatrix_threeConfig001_of_ne`,
  `micSMPMatrix_threeWeightMatrix_threeConfig100_of_ne`,
  `micSMPMatrix_threeWeightMatrix_threeConfig110_of_ne`,
  `micSMPMatrix_threeWeightMatrix_threeConfig011_of_ne`,
  `micSMPMatrix_threeWeightMatrix_threeConfig101_of_ne`.
* Mixture decomposition: `fixationProb_eq_sum`, `fixationProb_finThree_of_restrict`,
  `fixationProb_finThree_mixture`.
* Galanis weight matrix: `galanisMatrix`, `galanisMatrix_mem_rowStochastic`,
  `isIrreducible_galanisMatrix`, `not_isIsothermal_galanisMatrix`,
  `stationaryPolicy_galanisMatrix`, `probIncrease_galanisMatrix_ne_on_configSlice_one`.
* Neutral fixation & parameter regimes: `galanisPolicy`, `isProbDist_galanisPolicy`,
  `galanisInitOne`, `galanisNeutralFixationCandidate`, `fixationProbFrom_galanisMatrix_neutral`,
  `fixationProb_galanisMatrix_neutral`, `fixationProb_galanisMatrix_eq_moranFixationProb_iff`,
  `fixationProb_galanisMatrix_of_uniform_init`, `fixationProb_galanisMatrix_of_m1_eq_two_sevenths`,
  `fixationProb_galanisMatrix_of_implicit_eq`, `exists_galanisMatrix_case_one_interior`,
  `exists_galanisMatrix_case_two_interior`, `exists_galanisMatrix_case_three_interior`,
  `exists_finThree_moranFixation_one_not_two`.

## Source correspondence

* `article.tex`, Section 4.2:
  eight three-individual configurations, six-parameter weight matrix, off-diagonal transition
  matrix formulas under uniform selection, two-slice initial-distribution mixture identity, and
  separation between one-mutant and two-mutant Moran fixation.
* `article.tex`, Section 4.3: Galanis weight matrix, stationary distribution
  `(2/7, 2/7, 3/7)`, closed-form neutral fixation probability starting from one mutant, and the
  three parameter regimes yielding neutral Moran fixation probability `1/3`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2403_12598

/-! ### Part 1: Three-Individual Configurations, Slices, and General `3 × 3` Transition Table -/

section ThreeConfigurations

/-- The all-wildtype configuration `![false, false, false]` on three individuals. -/
def threeConfig000 : Fin 3 → Bool := allWildtype (Fin 3)
lemma threeConfig000_def : threeConfig000 = allWildtype (Fin 3) := rfl

/-- Three-individual configuration `![false, true, false]` with a single mutant at vertex `1`. -/
def threeConfig010 : Fin 3 → Bool := ![false, true, false]
lemma threeConfig010_def : threeConfig010 = ![false, true, false] := rfl

/-- Three-individual configuration `![false, false, true]` with a single mutant at vertex `2`. -/
def threeConfig001 : Fin 3 → Bool := ![false, false, true]
lemma threeConfig001_def : threeConfig001 = ![false, false, true] := rfl

/-- Three-individual configuration `![true, false, false]` with a single mutant at vertex `0`. -/
def threeConfig100 : Fin 3 → Bool := ![true, false, false]
lemma threeConfig100_def : threeConfig100 = ![true, false, false] := rfl

/-- Three-individual configuration `![true, true, false]` with mutants at vertices `0` and `1`. -/
def threeConfig110 : Fin 3 → Bool := ![true, true, false]
lemma threeConfig110_def : threeConfig110 = ![true, true, false] := rfl

/-- Three-individual configuration `![false, true, true]` with mutants at vertices `1` and `2`. -/
def threeConfig011 : Fin 3 → Bool := ![false, true, true]
lemma threeConfig011_def : threeConfig011 = ![false, true, true] := rfl

/-- Three-individual configuration `![true, false, true]` with mutants at vertices `0` and `2`. -/
def threeConfig101 : Fin 3 → Bool := ![true, false, true]
lemma threeConfig101_def : threeConfig101 = ![true, false, true] := rfl

/-- The all-mutant configuration `![true, true, true]` on three individuals. -/
def threeConfig111 : Fin 3 → Bool := allMutant (Fin 3)
lemma threeConfig111_def : threeConfig111 = allMutant (Fin 3) := rfl

@[simp, grind =] lemma threeConfig000_apply (v : Fin 3) : threeConfig000 v = false := by
  rw [threeConfig000_def, allWildtype_apply]
@[simp, grind =] lemma threeConfig111_apply (v : Fin 3) : threeConfig111 v = true := by
  rw [threeConfig111_def, allMutant_apply]

lemma threeConfig000_eq_vec : threeConfig000 = ![false, false, false] := by
  ext i; fin_cases i <;> simp
lemma threeConfig111_eq_vec : threeConfig111 = ![true, true, true] := by
  ext i; fin_cases i <;> simp

@[simp, grind =] lemma threeConfig010_zero : threeConfig010 0 = false := rfl
@[simp, grind =] lemma threeConfig010_one : threeConfig010 1 = true := rfl
@[simp, grind =] lemma threeConfig010_two : threeConfig010 2 = false := rfl

@[simp, grind =] lemma threeConfig001_zero : threeConfig001 0 = false := rfl
@[simp, grind =] lemma threeConfig001_one : threeConfig001 1 = false := rfl
@[simp, grind =] lemma threeConfig001_two : threeConfig001 2 = true := rfl

@[simp, grind =] lemma threeConfig100_zero : threeConfig100 0 = true := rfl
@[simp, grind =] lemma threeConfig100_one : threeConfig100 1 = false := rfl
@[simp, grind =] lemma threeConfig100_two : threeConfig100 2 = false := rfl

@[simp, grind =] lemma threeConfig110_zero : threeConfig110 0 = true := rfl
@[simp, grind =] lemma threeConfig110_one : threeConfig110 1 = true := rfl
@[simp, grind =] lemma threeConfig110_two : threeConfig110 2 = false := rfl

@[simp, grind =] lemma threeConfig011_zero : threeConfig011 0 = false := rfl
@[simp, grind =] lemma threeConfig011_one : threeConfig011 1 = true := rfl
@[simp, grind =] lemma threeConfig011_two : threeConfig011 2 = true := rfl

@[simp, grind =] lemma threeConfig101_zero : threeConfig101 0 = true := rfl
@[simp, grind =] lemma threeConfig101_one : threeConfig101 1 = false := rfl
@[simp, grind =] lemma threeConfig101_two : threeConfig101 2 = true := rfl

/-- Exhaustive eight-case classification of binary configurations `x : Fin 3 → Bool`. -/
theorem eq_threeConfig_cases (x : Fin 3 → Bool) :
    x = threeConfig000 ∨ x = threeConfig010 ∨ x = threeConfig001 ∨ x = threeConfig100 ∨
      x = threeConfig110 ∨ x = threeConfig011 ∨ x = threeConfig101 ∨ x = threeConfig111 := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
  · exact .inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])
  · exact .inr (.inr (.inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])))
  · exact .inr (.inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2]))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2]))))))
  · exact .inr (.inr (.inr (.inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2]))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])))))))
  · exact .inr (.inr (.inr (.inr (.inl (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
      (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])))))))

private lemma finThree_bool_eq_iff {x y : Fin 3 → Bool} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext i; fin_cases i <;> assumption

private lemma sum_finThree_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      f threeConfig000 + f threeConfig010 + f threeConfig001 + f threeConfig100 +
        f threeConfig110 + f threeConfig011 + f threeConfig101 + f threeConfig111 := by
  have huniv : (Finset.univ : Finset (Fin 3 → Bool)) =
      {threeConfig000, threeConfig010, threeConfig001, threeConfig100,
        threeConfig110, threeConfig011, threeConfig101, threeConfig111} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_threeConfig_cases x
  rw [huniv]
  repeat rw [Finset.sum_insert (by simp [finThree_bool_eq_iff])]
  rw [Finset.sum_singleton]
  abel

@[simp, grind =] lemma mutantCount_threeConfig000 : mutantCount threeConfig000 = 0 := by
  rw [threeConfig000_def, mutantCount_allWildtype]

@[simp, grind =] lemma mutantCount_threeConfig010 : mutantCount threeConfig010 = 1 := by
  have h := sum_configVec threeConfig010
  rw [Fin.sum_univ_three] at h; simp at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig001 : mutantCount threeConfig001 = 1 := by
  have h := sum_configVec threeConfig001
  rw [Fin.sum_univ_three] at h; simp at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig100 : mutantCount threeConfig100 = 1 := by
  have h := sum_configVec threeConfig100
  rw [Fin.sum_univ_three] at h; simp at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig110 : mutantCount threeConfig110 = 2 := by
  have h := sum_configVec threeConfig110
  rw [Fin.sum_univ_three] at h; norm_num [configVec_apply] at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig011 : mutantCount threeConfig011 = 2 := by
  have h := sum_configVec threeConfig011
  rw [Fin.sum_univ_three] at h; norm_num [configVec_apply] at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig101 : mutantCount threeConfig101 = 2 := by
  have h := sum_configVec threeConfig101
  rw [Fin.sum_univ_three] at h; norm_num [configVec_apply] at h; exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_threeConfig111 : mutantCount threeConfig111 = 3 := by
  rw [threeConfig111_def, mutantCount_allMutant, Fintype.card_fin]

/-- The zero-mutant slice on `Fin 3` consists solely of `threeConfig000`. -/
theorem configSlice_finThree_zero : configSlice (Fin 3) 0 = {threeConfig000} := by
  ext x; simp [mem_configSlice_iff, threeConfig000_def]

/-- The single-mutant slice on `Fin 3` consists of `threeConfig010`, `threeConfig001`, and
`threeConfig100`. -/
theorem configSlice_finThree_one :
    configSlice (Fin 3) 1 = {threeConfig010, threeConfig001, threeConfig100} := by
  ext x; simp only [mem_configSlice_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_threeConfig_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [finThree_bool_eq_iff]

/-- The two-mutant slice on `Fin 3` consists of `threeConfig110`, `threeConfig011`, and
`threeConfig101`. -/
theorem configSlice_finThree_two :
    configSlice (Fin 3) 2 = {threeConfig110, threeConfig011, threeConfig101} := by
  ext x; simp only [mem_configSlice_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_threeConfig_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [finThree_bool_eq_iff]

/-- The three-mutant slice on `Fin 3` consists solely of `threeConfig111`. -/
theorem configSlice_finThree_three : configSlice (Fin 3) 3 = {threeConfig111} := by
  ext x; simp only [mem_configSlice_iff, Set.mem_singleton_iff, threeConfig111_def,
    ← mutantCount_eq_card_iff, Fintype.card_fin]

private lemma moranFixationProb_three_one_neutral : moranFixationProb 3 1 1 = 1 / 3 := by
  simp [moranFixationProb_one]

private lemma moranFixationProb_three_two_neutral : moranFixationProb 3 1 2 = 2 / 3 := by
  simp [moranFixationProb_one]

/-- General `3 × 3` weight matrix parameterized by its six off-diagonal weights `w₁₂, w₁₃, w₂₁,
w₂₃, w₃₁, w₃₂` with row sums normalized to `1`. -/
def threeWeightMatrix (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - w₁₂ - w₁₃, w₁₂, w₁₃], ![w₂₁, 1 - w₂₁ - w₂₃, w₂₃], ![w₃₁, w₃₂, 1 - w₃₁ - w₃₂]]

lemma threeWeightMatrix_def (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ = Matrix.of
      ![![1 - w₁₂ - w₁₃, w₁₂, w₁₃], ![w₂₁, 1 - w₂₁ - w₂₃, w₂₃], ![w₃₁, w₃₂, 1 - w₃₁ - w₃₂]] := rfl

@[simp, grind =] lemma threeWeightMatrix_00 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 0 0 = 1 - w₁₂ - w₁₃ := rfl
@[simp, grind =] lemma threeWeightMatrix_01 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 0 1 = w₁₂ := rfl
@[simp, grind =] lemma threeWeightMatrix_02 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 0 2 = w₁₃ := rfl
@[simp, grind =] lemma threeWeightMatrix_10 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 1 0 = w₂₁ := rfl
@[simp, grind =] lemma threeWeightMatrix_11 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 1 1 = 1 - w₂₁ - w₂₃ := rfl
@[simp, grind =] lemma threeWeightMatrix_12 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 1 2 = w₂₃ := rfl
@[simp, grind =] lemma threeWeightMatrix_20 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 2 0 = w₃₁ := rfl
@[simp, grind =] lemma threeWeightMatrix_21 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 2 1 = w₃₂ := rfl
@[simp, grind =] lemma threeWeightMatrix_22 (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ 2 2 = 1 - w₃₁ - w₃₂ := rfl

/-- When the six off-diagonal weights are nonnegative and each row's off-diagonal sum is at most
`1`, `threeWeightMatrix` is row-stochastic. -/
theorem threeWeightMatrix_mem_rowStochastic {w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ}
    (hw₁₂ : 0 ≤ w₁₂) (hw₁₃ : 0 ≤ w₁₃) (hw₁ : w₁₂ + w₁₃ ≤ 1)
    (hw₂₁ : 0 ≤ w₂₁) (hw₂₃ : 0 ≤ w₂₃) (hw₂ : w₂₁ + w₂₃ ≤ 1)
    (hw₃₁ : 0 ≤ w₃₁) (hw₃₂ : 0 ≤ w₃₂) (hw₃ : w₃₁ + w₃₂ ≤ 1) :
    threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private lemma procreationProb_uniform_finThree_slice_one {r : ℝ} (hr : 0 < r) {x : Fin 3 → Bool}
    (hx : x ∈ configSlice (Fin 3) 1) (v : Fin 3) :
    procreationProb (uniformPolicy (Fin 3)) r x v =
      (if x v then r else 1) / (r + 2) := by
  have hden : r + 2 ≠ 0 := by linarith
  have hden' : 1 + (r - 1) * ((1 : ℝ) / 3) ≠ 0 := by linarith
  rw [procreationProb_apply, mutantMass_uniformPolicy_of_mem_configSlice hx]
  simp only [uniformPolicy_apply, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one]
  cases x v
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [div_eq_div_iff hden' hden]; ring
  · simp only [↓reduceIte]; rw [div_eq_div_iff hden' hden]; ring

private lemma procreationProb_uniform_finThree_slice_two {r : ℝ} (hr : 0 < r) {x : Fin 3 → Bool}
    (hx : x ∈ configSlice (Fin 3) 2) (v : Fin 3) :
    procreationProb (uniformPolicy (Fin 3)) r x v =
      (if x v then r else 1) / (2 * r + 1) := by
  have hden : 2 * r + 1 ≠ 0 := by linarith
  have hden' : 1 + (r - 1) * ((2 : ℝ) / 3) ≠ 0 := by linarith
  rw [procreationProb_apply, mutantMass_uniformPolicy_of_mem_configSlice hx]
  simp only [uniformPolicy_apply, Fintype.card_fin, Nat.cast_ofNat]
  cases x v
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [div_eq_div_iff hden' hden]; ring
  · simp only [↓reduceIte]; rw [div_eq_div_iff hden' hden]; ring

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig010` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig010_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig010) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig010 y =
      if y = threeConfig000 then (w₁₂ + w₃₂) / (r + 2)
      else if y = threeConfig110 then (r * w₂₁) / (r + 2)
      else if y = threeConfig011 then (r * w₂₃) / (r + 2)
      else 0 := by
  have hx : threeConfig010 ∈ configSlice (Fin 3) 1 := by simp
  have hden : r + 2 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_one hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]; field_simp [hden]
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig001` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig001_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig001) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig001 y =
      if y = threeConfig000 then (w₂₃ + w₁₃) / (r + 2)
      else if y = threeConfig011 then (r * w₃₂) / (r + 2)
      else if y = threeConfig101 then (r * w₃₁) / (r + 2)
      else 0 := by
  have hx : threeConfig001 ∈ configSlice (Fin 3) 1 := by simp
  have hden : r + 2 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_one hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]; field_simp [hden]; ring
  · simp [finThree_bool_eq_iff]
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig100` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig100_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig100) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig100 y =
      if y = threeConfig000 then (w₂₁ + w₃₁) / (r + 2)
      else if y = threeConfig110 then (r * w₁₂) / (r + 2)
      else if y = threeConfig101 then (r * w₁₃) / (r + 2)
      else 0 := by
  have hx : threeConfig100 ∈ configSlice (Fin 3) 1 := by simp
  have hden : r + 2 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_one hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]; field_simp [hden]
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig110` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig110_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig110) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig110 y =
      if y = threeConfig010 then w₃₁ / (2 * r + 1)
      else if y = threeConfig100 then w₃₂ / (2 * r + 1)
      else if y = threeConfig111 then (r * (w₂₃ + w₁₃)) / (2 * r + 1)
      else 0 := by
  have hx : threeConfig110 ∈ configSlice (Fin 3) 2 := by simp
  have hden : 2 * r + 1 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_two hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; field_simp [hden]; ring

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig011` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig011_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig011) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig011 y =
      if y = threeConfig010 then w₁₃ / (2 * r + 1)
      else if y = threeConfig001 then w₁₂ / (2 * r + 1)
      else if y = threeConfig111 then (r * (w₂₁ + w₃₁)) / (2 * r + 1)
      else 0 := by
  have hx : threeConfig011 ∈ configSlice (Fin 3) 2 := by simp
  have hden : 2 * r + 1 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_two hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; field_simp [hden]

/-- Off-diagonal transition probabilities of `micSMPMatrix` from `threeConfig101` for the general
`3 × 3` weight matrix under uniform selection and fitness `0 < r`. -/
theorem micSMPMatrix_threeWeightMatrix_threeConfig101_of_ne
    (w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂ : ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → Bool}
    (hy : y ≠ threeConfig101) :
    micSMPMatrix (threeWeightMatrix w₁₂ w₁₃ w₂₁ w₂₃ w₃₁ w₃₂) (uniformPolicy (Fin 3)) r
      threeConfig101 y =
      if y = threeConfig001 then w₂₁ / (2 * r + 1)
      else if y = threeConfig100 then w₂₃ / (2 * r + 1)
      else if y = threeConfig111 then (r * (w₃₂ + w₁₂)) / (2 * r + 1)
      else 0 := by
  have hx : threeConfig101 ∈ configSlice (Fin 3) 2 := by simp
  have hden : 2 * r + 1 ≠ 0 := by linarith
  rw [micSMPMatrix_apply]
  simp_rw [procreationProb_uniform_finThree_slice_two hr hx, Fin.sum_univ_three]
  rcases eq_threeConfig_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]; ring
  · simp [finThree_bool_eq_iff]
  · simp [finThree_bool_eq_iff]
  · exact absurd rfl hy
  · simp [finThree_bool_eq_iff]; field_simp [hden]; ring

end ThreeConfigurations

/-! ### Part 2: Initial-Law Mixture Decomposition and Two-Slice Mixtures -/

section InitialLawMixture

/-- For any finite vertex type `V` and finite initial measure `α` on `V → Bool`, the fixation
probability under `α` decomposes as the finite sum `∑ x, α.real {x} * fixationProbFrom ... x`. -/
theorem fixationProb_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    {μ : V → ℝ} {r : ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    fixationProb hW hμ hr α = ∑ x : V → Bool, α.real {x} * fixationProbFrom hW hμ hr x := by
  let E : Set (ℕ → V → Bool) := {ω | fixationTime (fun k w ↦ w k) ω < ⊤}
  have hE : MeasurableSet E := by
    have heq : E = {ω : ℕ → V → Bool | hittingAfter (fun k w ↦ w k) {allMutant V} 0 ω ≠ ⊤} := by
      ext ω; simp [E, fixationTime_def, lt_top_iff_ne_top]
    rw [heq]
    exact measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  let κ := micSMPKernel hW hμ hr
  change (micSMPLaw hW hμ hr α).real E =
    ∑ x : V → Bool, α.real {x} * (micSMPLaw hW hμ hr (Measure.dirac x)).real E
  simp only [micSMPLaw_def, Measure.real_def]
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE κ.markovChainKernel.aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, Kernel.markovChainKernel_apply]

private lemma sum_measureReal_singleton {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    ∑ x ∈ s, μ.real {x} = μ.real (s : Set α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj : Disjoint ({a} : Set α) (t : Set α) :=
      Set.disjoint_singleton_left.mpr (by simpa using hat)
    rw [Finset.sum_insert hat, ih, Finset.coe_insert, ← Set.singleton_union, Measure.real_def,
      Measure.real_def, Measure.real_def, measure_union hdisj MeasurableSet.of_discrete,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- If `fixationProbFrom` takes a constant value `c` across a set `S` of configurations, then
`fixationProb` for the restricted measure `α.restrict S` equals `α.real S * c`. -/
theorem fixationProb_restrict_eq_mul_of_forall_mem {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsFiniteMeasure α] {S : Set (V → Bool)} {c : ℝ}
    (hS : ∀ x ∈ S, fixationProbFrom hW hμ hr x = c) :
    fixationProb hW hμ hr (α.restrict S) = α.real S * c := by
  classical
  rw [fixationProb_eq_sum]
  have hterm : ∀ x : V → Bool,
      (α.restrict S).real {x} * fixationProbFrom hW hμ hr x =
        if x ∈ S then α.real {x} * c else 0 := fun x ↦ by
    by_cases hx : x ∈ S
    · have hsub : ({x} : Set (V → Bool)) ∩ S = {x} := Set.inter_eq_left.mpr (by simpa using hx)
      rw [ite_eq_left hx, measureReal_restrict_apply MeasurableSet.of_discrete, hsub, hS x hx]
    · have hsub : ({x} : Set (V → Bool)) ∩ S = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hx (hz.1 ▸ hz.2)
      rw [ite_eq_right hx, measureReal_restrict_apply MeasurableSet.of_discrete, hsub,
        measureReal_empty, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul]
  congr 1
  have hset : ((Finset.univ.filter fun x ↦ x ∈ S) : Set (V → Bool)) = S := by ext x; simp
  rw [sum_measureReal_singleton, hset]

/-- On a three-individual graph, if a finite initial measure `α` is supported on
`configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2` and its restrictions to the two transient slices
satisfy the Moran fixation averages, then `fixationProb` is the mixture
`α.real (configSlice (Fin 3) 1) * moranFixationProb 3 r 1 +
α.real (configSlice (Fin 3) 2) * moranFixationProb 3 r 2`. -/
theorem fixationProb_finThree_of_restrict {W : Matrix (Fin 3) (Fin 3) ℝ} {μ : Fin 3 → ℝ} {r : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin 3)) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (Fin 3 → Bool)) [IsFiniteMeasure α]
    (hsupp : α (configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2)ᶜ = 0)
    (h₁ : fixationProb hW hμ hr (α.restrict (configSlice (Fin 3) 1)) =
      α.real (configSlice (Fin 3) 1) * moranFixationProb 3 r 1)
    (h₂ : fixationProb hW hμ hr (α.restrict (configSlice (Fin 3) 2)) =
      α.real (configSlice (Fin 3) 2) * moranFixationProb 3 r 2) :
    fixationProb hW hμ hr α =
      α.real (configSlice (Fin 3) 1) * moranFixationProb 3 r 1 +
        α.real (configSlice (Fin 3) 2) * moranFixationProb 3 r 2 := by
  rw [← h₁, ← h₂, fixationProb_eq_sum, fixationProb_eq_sum, fixationProb_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h000 : α.real {threeConfig000} = 0 := by
    rw [Measure.real_def]
    have hsub : ({threeConfig000} : Set (Fin 3 → Bool)) ⊆
        (configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2)ᶜ := by simp
    simp [measure_mono_null hsub hsupp]
  have h111 : α.real {threeConfig111} = 0 := by
    rw [Measure.real_def]
    have hsub : ({threeConfig111} : Set (Fin 3 → Bool)) ⊆
        (configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2)ᶜ := by simp
    simp [measure_mono_null hsub hsupp]
  simp only [measureReal_restrict_apply MeasurableSet.of_discrete]
  rcases eq_threeConfig_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e1 : ({threeConfig000} : Set _) ∩ configSlice (Fin 3) 1 = ∅ := by ext z; simp
    have e2 : ({threeConfig000} : Set _) ∩ configSlice (Fin 3) 2 = ∅ := by ext z; simp
    simp [h000, e1, e2]
  · have e2 : ({threeConfig010} : Set _) ∩ configSlice (Fin 3) 2 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e2]
  · have e2 : ({threeConfig001} : Set _) ∩ configSlice (Fin 3) 2 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e2]
  · have e2 : ({threeConfig100} : Set _) ∩ configSlice (Fin 3) 2 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e2]
  · have e1 : ({threeConfig110} : Set _) ∩ configSlice (Fin 3) 1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e1]
  · have e1 : ({threeConfig011} : Set _) ∩ configSlice (Fin 3) 1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e1]
  · have e1 : ({threeConfig101} : Set _) ∩ configSlice (Fin 3) 1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_configSlice_iff]; aesop
    simp [e1]
  · have e1 : ({threeConfig111} : Set _) ∩ configSlice (Fin 3) 1 = ∅ := by ext z; simp
    have e2 : ({threeConfig111} : Set _) ∩ configSlice (Fin 3) 2 = ∅ := by ext z; simp
    simp [h111, e1, e2]

/-- On a three-individual graph, if `fixationProbFrom` equals `moranFixationProb 3 r 1` throughout
`configSlice (Fin 3) 1` and `moranFixationProb 3 r 2` throughout `configSlice (Fin 3) 2`, then any
finite initial distribution `α` supported on `configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2` has
fixation probability `α.real (configSlice (Fin 3) 1) * moranFixationProb 3 r 1 +
α.real (configSlice (Fin 3) 2) * moranFixationProb 3 r 2`. -/
theorem fixationProb_finThree_mixture {W : Matrix (Fin 3) (Fin 3) ℝ} {μ : Fin 3 → ℝ} {r : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin 3)) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (Fin 3 → Bool)) [IsFiniteMeasure α]
    (hsupp : α (configSlice (Fin 3) 1 ∪ configSlice (Fin 3) 2)ᶜ = 0)
    (h₁ : ∀ x ∈ configSlice (Fin 3) 1, fixationProbFrom hW hμ hr x = moranFixationProb 3 r 1)
    (h₂ : ∀ x ∈ configSlice (Fin 3) 2, fixationProbFrom hW hμ hr x = moranFixationProb 3 r 2) :
    fixationProb hW hμ hr α =
      α.real (configSlice (Fin 3) 1) * moranFixationProb 3 r 1 +
        α.real (configSlice (Fin 3) 2) * moranFixationProb 3 r 2 :=
  fixationProb_finThree_of_restrict hW hμ hr α hsupp
    (fixationProb_restrict_eq_mul_of_forall_mem hW hμ hr α h₁)
    (fixationProb_restrict_eq_mul_of_forall_mem hW hμ hr α h₂)

end InitialLawMixture

/-! ### Part 3: Galanis Weight Matrix, Non-Isothermality, and Slice Rate Variation -/

section GalanisMatrix

/-- The `3 × 3` row-stochastic Galanis weight matrix with rows `(0, 1/4, 3/4)`, `(1/4, 0, 3/4)`,
and `(1/2, 1/2, 0)`. -/
noncomputable def galanisMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 4, 3 / 4], ![1 / 4, 0, 3 / 4], ![1 / 2, 1 / 2, 0]]

lemma galanisMatrix_def :
    galanisMatrix = Matrix.of ![![0, 1 / 4, 3 / 4], ![1 / 4, 0, 3 / 4], ![1 / 2, 1 / 2, 0]] := rfl

@[simp, grind =] lemma galanisMatrix_00 : galanisMatrix 0 0 = 0 := rfl
@[simp, grind =] lemma galanisMatrix_01 : galanisMatrix 0 1 = 1 / 4 := rfl
@[simp, grind =] lemma galanisMatrix_02 : galanisMatrix 0 2 = 3 / 4 := rfl
@[simp, grind =] lemma galanisMatrix_10 : galanisMatrix 1 0 = 1 / 4 := rfl
@[simp, grind =] lemma galanisMatrix_11 : galanisMatrix 1 1 = 0 := rfl
@[simp, grind =] lemma galanisMatrix_12 : galanisMatrix 1 2 = 3 / 4 := rfl
@[simp, grind =] lemma galanisMatrix_20 : galanisMatrix 2 0 = 1 / 2 := rfl
@[simp, grind =] lemma galanisMatrix_21 : galanisMatrix 2 1 = 1 / 2 := rfl
@[simp, grind =] lemma galanisMatrix_22 : galanisMatrix 2 2 = 0 := rfl

lemma galanisMatrix_eq_threeWeightMatrix :
    galanisMatrix = threeWeightMatrix (1 / 4) (3 / 4) (1 / 4) (3 / 4) (1 / 2) (1 / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma galanisMatrix_pos_of_ne {i j : Fin 3} (hij : i ≠ j) : 0 < galanisMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `galanisMatrix` is a row-stochastic `3 × 3` matrix. -/
theorem galanisMatrix_mem_rowStochastic : galanisMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [galanisMatrix_eq_threeWeightMatrix]
  exact threeWeightMatrix_mem_rowStochastic (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `galanisMatrix` is irreducible (strongly connected on `Fin 3`). -/
theorem isIrreducible_galanisMatrix : galanisMatrix.IsIrreducible := by
  refine ⟨fun i j ↦ Matrix.nonneg_of_mem_rowStochastic galanisMatrix_mem_rowStochastic,
    fun i j ↦ ?_⟩
  let : Quiver (Fin 3) := Matrix.toQuiver galanisMatrix
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    have he1 : 0 < galanisMatrix i (i + 1) := galanisMatrix_pos_of_ne hne
    have he2 : 0 < galanisMatrix (i + 1) i := galanisMatrix_pos_of_ne hne.symm
    exact ⟨(Quiver.Path.nil.cons (PLift.up he1)).cons (PLift.up he2), by simp⟩
  · have he : 0 < galanisMatrix i j := galanisMatrix_pos_of_ne hij
    exact ⟨Quiver.Path.nil.cons (PLift.up he), by simp⟩

/-- `galanisMatrix` is not isothermal, as the third column sums to `3 / 2 ≠ 1`. -/
theorem not_isIsothermal_galanisMatrix : ¬ IsIsothermal galanisMatrix := by
  rw [isIsothermal_iff]
  intro h
  have h2 := h 2
  simp only [Fin.sum_univ_three] at h2
  norm_num at h2

/-- The unique stationary selection policy of `galanisMatrix` is `![2 / 7, 2 / 7, 3 / 7]`. -/
theorem stationaryPolicy_galanisMatrix :
    stationaryPolicy galanisMatrix_mem_rowStochastic isIrreducible_galanisMatrix =
      ![2 / 7, 2 / 7, 3 / 7] := by
  symm
  refine eq_stationaryPolicy_of_vecMul galanisMatrix_mem_rowStochastic isIrreducible_galanisMatrix
    ?_ ?_
  · ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_three]; norm_num

/-- Under stationary selection `![2 / 7, 2 / 7, 3 / 7]` and neutral fitness `r = 1`, `probIncrease`
for `galanisMatrix` at `threeConfig100` equals `2 / 7`. -/
theorem probIncrease_galanisMatrix_threeConfig100 :
    probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig100 = 2 / 7 := by
  rw [probIncrease_eq_mutantMass_sub galanisMatrix_mem_rowStochastic]
  simp [mutantMass_eq_sum, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- Under stationary selection `![2 / 7, 2 / 7, 3 / 7]` and neutral fitness `r = 1`, `probIncrease`
for `galanisMatrix` at `threeConfig001` equals `3 / 7`. -/
theorem probIncrease_galanisMatrix_threeConfig001 :
    probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig001 = 3 / 7 := by
  rw [probIncrease_eq_mutantMass_sub galanisMatrix_mem_rowStochastic]
  simp [mutantMass_eq_sum, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- Even under stationary selection `![2 / 7, 2 / 7, 3 / 7]` and neutral fitness `r = 1`,
`probIncrease` is not constant on `configSlice (Fin 3) 1`: it equals `2 / 7` at `threeConfig100`
and `3 / 7` at `threeConfig001`. -/
theorem probIncrease_galanisMatrix_ne_on_configSlice_one :
    threeConfig100 ∈ configSlice (Fin 3) 1 ∧
      threeConfig001 ∈ configSlice (Fin 3) 1 ∧
      probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig100 = 2 / 7 ∧
      probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig001 = 3 / 7 ∧
      probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig100 ≠
        probIncrease galanisMatrix ![2 / 7, 2 / 7, 3 / 7] 1 threeConfig001 := by
  refine ⟨by simp, by simp, probIncrease_galanisMatrix_threeConfig100,
    probIncrease_galanisMatrix_threeConfig001, ?_⟩
  rw [probIncrease_galanisMatrix_threeConfig100, probIncrease_galanisMatrix_threeConfig001]
  norm_num

end GalanisMatrix

/-! ### Part 4: Neutral Fixation Probabilities on the Galanis Graph and Moran Regimes -/

section GalanisNeutralFixation

/-- Two-parameter selection policy `![m₁, m₂, 1 - m₁ - m₂]` on `Fin 3`. -/
def galanisPolicy (m₁ m₂ : ℝ) : Fin 3 → ℝ := ![m₁, m₂, 1 - m₁ - m₂]

lemma galanisPolicy_def (m₁ m₂ : ℝ) : galanisPolicy m₁ m₂ = ![m₁, m₂, 1 - m₁ - m₂] := rfl

@[simp, grind =] lemma galanisPolicy_zero (m₁ m₂ : ℝ) : galanisPolicy m₁ m₂ 0 = m₁ := rfl
@[simp, grind =] lemma galanisPolicy_one (m₁ m₂ : ℝ) : galanisPolicy m₁ m₂ 1 = m₂ := rfl
@[simp, grind =] lemma galanisPolicy_two (m₁ m₂ : ℝ) : galanisPolicy m₁ m₂ 2 = 1 - m₁ - m₂ := rfl

/-- When `0 ≤ m₁`, `0 ≤ m₂`, and `m₁ + m₂ ≤ 1`, `galanisPolicy m₁ m₂` is a probability
distribution on `Fin 3`. -/
theorem isProbDist_galanisPolicy {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁₂ : m₁ + m₂ ≤ 1) : IsProbDist (galanisPolicy m₁ m₂) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ by fin_cases v <;> simp <;> linarith, ?_⟩
  simp [Fin.sum_univ_three]

/-- Two-parameter initial probability measure on `Fin 3 → Bool` concentrated on the single-mutant
slice `configSlice (Fin 3) 1`, assigning weights `a₁` to `threeConfig010`, `a₂` to
`threeConfig001`, and `1 - a₁ - a₂` to `threeConfig100`. -/
noncomputable def galanisInitOne (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) : Measure (Fin 3 → Bool) :=
  ENNReal.ofNNReal (NNReal.mk a₁ ha₁) • Measure.dirac threeConfig010 +
    ENNReal.ofNNReal (NNReal.mk a₂ ha₂) • Measure.dirac threeConfig001 +
    ENNReal.ofNNReal (NNReal.mk (1 - a₁ - a₂) (by linarith)) • Measure.dirac threeConfig100

lemma galanisInitOne_def (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1) :
    galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂ =
      ENNReal.ofReal a₁ • Measure.dirac threeConfig010 +
        ENNReal.ofReal a₂ • Measure.dirac threeConfig001 +
        ENNReal.ofReal (1 - a₁ - a₂) • Measure.dirac threeConfig100 := by
  simp only [galanisInitOne, ENNReal.ofReal, Real.toNNReal_of_nonneg ha₁,
    Real.toNNReal_of_nonneg ha₂, Real.toNNReal_of_nonneg (by linarith : 0 ≤ 1 - a₁ - a₂)]

instance instIsProbabilityMeasureGalanisInitOne (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) : IsProbabilityMeasure (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) := by
  refine ⟨?_⟩
  rw [galanisInitOne_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha₁ ha₂, ← ENNReal.ofReal_add (add_nonneg ha₁ ha₂) (by linarith)]
  norm_num

@[simp, grind =] lemma galanisInitOne_real_threeConfig010 (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) :
    (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {threeConfig010} = a₁ := by
  rw [Measure.real_def, galanisInitOne_def]
  simp [finThree_bool_eq_iff, ENNReal.toReal_ofReal ha₁]

@[simp, grind =] lemma galanisInitOne_real_threeConfig001 (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) :
    (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {threeConfig001} = a₂ := by
  rw [Measure.real_def, galanisInitOne_def]
  simp [finThree_bool_eq_iff, ENNReal.toReal_ofReal ha₂]

@[simp, grind =] lemma galanisInitOne_real_threeConfig100 (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) :
    (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {threeConfig100} = 1 - a₁ - a₂ := by
  rw [Measure.real_def, galanisInitOne_def]
  have h12 : 0 ≤ 1 - a₁ - a₂ := by linarith
  simp [finThree_bool_eq_iff, ENNReal.toReal_ofReal h12]

lemma galanisInitOne_real_of_notMem_configSlice_one (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) {x : Fin 3 → Bool} (hx : x ∉ configSlice (Fin 3) 1) :
    (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} = 0 := by
  rw [configSlice_finThree_one] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rw [Measure.real_def, galanisInitOne_def]
  simp [hx.1, hx.2.1, hx.2.2]

/-- `galanisInitOne` assigns zero measure outside `configSlice (Fin 3) 1`. -/
theorem galanisInitOne_compl_configSlice_one (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁₂ : a₁ + a₂ ≤ 1) :
    galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂ (configSlice (Fin 3) 1)ᶜ = 0 := by
  rw [galanisInitOne_def]
  simp

/-- Closed-form eight-state fixation probability vector for `galanisMatrix` under neutral fitness
`r = 1` and selection policy `galanisPolicy m₁ m₂`. -/
noncomputable def galanisNeutralFixationCandidate (m₁ m₂ : ℝ) (x : Fin 3 → Bool) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | false, true, false => (3 * m₂) / (m₁ + m₂ + 2)
  | false, false, true => (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2)
  | true, false, false => (3 * m₁) / (m₁ + m₂ + 2)
  | true, true, false => 1 - (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2)
  | false, true, true => 1 - (3 * m₁) / (m₁ + m₂ + 2)
  | true, false, true => 1 - (3 * m₂) / (m₁ + m₂ + 2)
  | true, true, true => 1

lemma galanisNeutralFixationCandidate_def (m₁ m₂ : ℝ) (x : Fin 3 → Bool) :
    galanisNeutralFixationCandidate m₁ m₂ x =
      match x 0, x 1, x 2 with
      | false, false, false => 0
      | false, true, false => (3 * m₂) / (m₁ + m₂ + 2)
      | false, false, true => (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2)
      | true, false, false => (3 * m₁) / (m₁ + m₂ + 2)
      | true, true, false => 1 - (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2)
      | false, true, true => 1 - (3 * m₁) / (m₁ + m₂ + 2)
      | true, false, true => 1 - (3 * m₂) / (m₁ + m₂ + 2)
      | true, true, true => 1 := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig000 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig000 = 0 := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig010 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig010 = (3 * m₂) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig001 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig001 =
      (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig100 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig100 = (3 * m₁) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig110 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig110 =
      1 - (2 * (1 - m₁ - m₂)) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig011 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig011 =
      1 - (3 * m₁) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig101 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig101 =
      1 - (3 * m₂) / (m₁ + m₂ + 2) := rfl

@[simp, grind =] lemma galanisNeutralFixationCandidate_threeConfig111 (m₁ m₂ : ℝ) :
    galanisNeutralFixationCandidate m₁ m₂ threeConfig111 = 1 := rfl

/-- Whenever `m₁ + m₂ + 2 ≠ 0`, `galanisNeutralFixationCandidate` is the normalized linear
functional `(configVec x ⬝ᵥ ![3 * m₁, 3 * m₂, 2 * (1 - m₁ - m₂)]) / (m₁ + m₂ + 2)`. -/
theorem galanisNeutralFixationCandidate_eq_dotProduct {m₁ m₂ : ℝ} (hd : m₁ + m₂ + 2 ≠ 0)
    (x : Fin 3 → Bool) :
    galanisNeutralFixationCandidate m₁ m₂ x =
      (configVec x ⬝ᵥ ![3 * m₁, 3 * m₂, 2 * (1 - m₁ - m₂)]) / (m₁ + m₂ + 2) := by
  rw [galanisNeutralFixationCandidate_def, dotProduct, Fin.sum_univ_three]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [hx0, hx1, hx2] <;> field_simp [hd] <;> ring

/-- For any valid selection parameters `0 ≤ m₁`, `0 ≤ m₂`, `m₁ + m₂ ≤ 1`,
`galanisNeutralFixationCandidate m₁ m₂ x` lies in `[0, 1]` at every configuration `x`. -/
theorem galanisNeutralFixationCandidate_bounds {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁₂ : m₁ + m₂ ≤ 1) (x : Fin 3 → Bool) :
    0 ≤ galanisNeutralFixationCandidate m₁ m₂ x ∧
      galanisNeutralFixationCandidate m₁ m₂ x ≤ 1 := by
  have hd : 0 < m₁ + m₂ + 2 := by linarith
  rw [galanisNeutralFixationCandidate_def]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> dsimp only
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  · exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  · exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
      sub_le_self _ (div_nonneg (by linarith) hd.le)⟩
  · exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  · exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
      sub_le_self _ (div_nonneg (by linarith) hd.le)⟩
  · exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
      sub_le_self _ (div_nonneg (by linarith) hd.le)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Harmonicity of `galanisNeutralFixationCandidate m₁ m₂` with respect to
`micSMPMatrix galanisMatrix (galanisPolicy m₁ m₂) 1` across all eight configurations `x` whenever
`m₁ + m₂ + 2 ≠ 0`. -/
theorem sum_micSMPMatrix_galanisNeutralFixationCandidate {m₁ m₂ : ℝ} (hd : m₁ + m₂ + 2 ≠ 0)
    (x : Fin 3 → Bool) :
    ∑ y : Fin 3 → Bool, micSMPMatrix galanisMatrix (galanisPolicy m₁ m₂) 1 x y *
        galanisNeutralFixationCandidate m₁ m₂ y =
      galanisNeutralFixationCandidate m₁ m₂ x := by
  rw [sum_micSMPMatrix_mul]
  simp_rw [galanisNeutralFixationCandidate_eq_dotProduct hd, procreationProb_apply,
    Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [hx0, hx1, hx2] <;> field_simp [hd] <;> ring

/-! #### Exterior Dirichlet & Two-Step Absorption Verification -/

private lemma transitionOp_micSMPKernel_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) {f : (V → Bool) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : V → Bool) :
    (micSMPKernel hW hμ hr).transitionOp (fun y ↦ ENNReal.ofReal (f y)) x =
      ENNReal.ofReal (∑ y : V → Bool, micSMPMatrix W μ r x y * f y) := by
  have hstoch := micSMPMatrix_mem_rowStochastic hW hμ hr
  rw [Kernel.transitionOp_apply, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hstoch) (hf y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsing : micSMPKernel hW hμ hr x {y} = ENNReal.ofReal (micSMPMatrix W μ r x y) := by
    rw [← micSMPKernel_real_singleton hW hμ hr x y, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsing, mul_comm, ← ENNReal.ofReal_mul (Matrix.nonneg_of_mem_rowStochastic hstoch)]

private lemma fixationProbFrom_eq_toReal_entranceProb {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (x : V → Bool) :
    fixationProbFrom hW hμ hr x =
      ((micSMPKernel hW hμ hr).entranceProb {allMutant V} x).toReal := by
  rw [fixationProbFrom_def, fixationProb_def, micSMPLaw_def, Measure.real_def,
    Kernel.entranceProb_def]
  congr 2; ext ω; simp [fixationTime_def, lt_top_iff_ne_top]

private lemma eq_of_harmonic_and_absorption {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) {u : (V → Bool) → ℝ}
    (hu_nonneg : ∀ x, 0 ≤ u x) (hu_le_one : ∀ x, u x ≤ 1)
    (hu_zero : u (allWildtype V) = 0) (hu_one : u (allMutant V) = 1)
    (hu_harm : ∀ x, ∑ y : V → Bool, micSMPMatrix W μ r x y * u y = u x)
    (hreach : ∀ x, ∃ n,
      0 < ((micSMPKernel hW hμ hr) ^ n) x {allWildtype V, allMutant V})
    (x : V → Bool) :
    fixationProbFrom hW hμ hr x = u x := by
  let κ := micSMPKernel hW hμ hr
  let A₀ : Set (V → Bool) := {allWildtype V}
  let A₁ : Set (V → Bool) := {allMutant V}
  let A : Set (V → Bool) := {allWildtype V, allMutant V}
  have hle1 : κ.entranceProb A₁ x ≤ ENNReal.ofReal (u x) := by
    refine κ.entranceProb_le_of_exterior_dirichlet (A := A₁) (v := fun z ↦ ENNReal.ofReal (u z))
      MeasurableSet.of_discrete (fun z hz ↦ ?_) (fun z _ ↦ ?_) x
    · rw [Set.mem_singleton_iff.mp hz, hu_one, ENNReal.ofReal_one]
    · rw [transitionOp_micSMPKernel_ofReal hW hμ hr hu_nonneg z, hu_harm z]
  have hle0 : κ.entranceProb A₀ x ≤ ENNReal.ofReal (1 - u x) := by
    have hg_nonneg : ∀ z, 0 ≤ 1 - u z := fun z ↦ sub_nonneg.mpr (hu_le_one z)
    refine κ.entranceProb_le_of_exterior_dirichlet (A := A₀)
      (v := fun z ↦ ENNReal.ofReal (1 - u z)) MeasurableSet.of_discrete
      (fun z hz ↦ ?_) (fun z _ ↦ ?_) x
    · rw [Set.mem_singleton_iff.mp hz, hu_zero, sub_zero, ENNReal.ofReal_one]
    · rw [transitionOp_micSMPKernel_ofReal hW hμ hr hg_nonneg z]
      have hsum : ∑ y : V → Bool, micSMPMatrix W μ r z y * (1 - u y) = 1 - u z := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
          Matrix.sum_row_of_mem_rowStochastic (micSMPMatrix_mem_rowStochastic hW hμ hr) z,
          hu_harm z]
      rw [hsum]
  have hae := κ.ae_hittingAfter_ne_top_of_finite (A := A) MeasurableSet.of_discrete hreach
    (Measure.dirac x)
  have hprobA : markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun n w ↦ w n) A 0 ω ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff
      (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)).mp
      (measure_eq_zero_iff_ae_notMem.mpr (by filter_upwards [hae] with ω hω hn; exact hn hω))
  have hsub : {ω : ℕ → V → Bool | hittingAfter (fun n w ↦ w n) A 0 ω ≠ ⊤} ⊆
      {ω | hittingAfter (fun n w ↦ w n) A₀ 0 ω ≠ ⊤} ∪
        {ω | hittingAfter (fun n w ↦ w n) A₁ 0 ω ≠ ⊤} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, ne_eq, hittingAfter_eq_top_iff, zero_le,
      true_implies, not_forall, not_not, A, A₀, A₁, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hω ⊢
    rcases hω with ⟨j, hj | hj⟩
    · exact .inl ⟨j, hj⟩
    · exact .inr ⟨j, hj⟩
  have hone_le : 1 ≤ κ.entranceProb A₀ x + κ.entranceProb A₁ x := by
    calc (1 : ℝ≥0∞)
        = markovChainLaw (Measure.dirac x) κ
            {ω | hittingAfter (fun n w ↦ w n) A 0 ω ≠ ⊤} := hprobA.symm
      _ ≤ markovChainLaw (Measure.dirac x) κ
            ({ω | hittingAfter (fun n w ↦ w n) A₀ 0 ω ≠ ⊤} ∪
              {ω | hittingAfter (fun n w ↦ w n) A₁ 0 ω ≠ ⊤}) := measure_mono hsub
      _ ≤ κ.entranceProb A₀ x + κ.entranceProb A₁ x := measure_union_le _ _
  have hup1 : (κ.entranceProb A₁ x).toReal ≤ u x :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1).trans_eq (ENNReal.toReal_ofReal (hu_nonneg x))
  have hup0 : (κ.entranceProb A₀ x).toReal ≤ 1 - u x :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle0).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (hu_le_one x)))
  have hlow : 1 ≤ (κ.entranceProb A₀ x).toReal + (κ.entranceProb A₁ x).toReal := by
    have hfin0 : κ.entranceProb A₀ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (κ.entranceProb_le_one A₀ x)
    have hfin1 : κ.entranceProb A₁ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (κ.entranceProb_le_one A₁ x)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin0, hfin1⟩) hone_le
    rwa [ENNReal.toReal_one, ENNReal.toReal_add hfin0 hfin1] at this
  rw [fixationProbFrom_eq_toReal_entranceProb]
  change (κ.entranceProb A₁ x).toReal = u x
  linarith

private lemma micSMPKernel_galanis_step_pos {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁₂ : m₁ + m₂ ≤ 1) {v v' : Fin 3} (hvv' : v ≠ v')
    (hv_pos : 0 < galanisPolicy m₁ m₂ v) (x : Fin 3 → Bool) :
    0 < ((micSMPKernel galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one) ^ 1) x
      {Function.update x v' (x v)} := by
  let hμ := isProbDist_galanisPolicy hm₁ hm₂ hm₁₂
  let κ := micSMPKernel galanisMatrix_mem_rowStochastic hμ zero_lt_one
  let y := Function.update x v' (x v)
  have hmat_pos : 0 < micSMPMatrix galanisMatrix (galanisPolicy m₁ m₂) 1 x y := by
    rw [micSMPMatrix_apply]
    have hnonneg : ∀ a b : Fin 3, 0 ≤
        (if Function.update x b (x a) = y then
          procreationProb (galanisPolicy m₁ m₂) 1 x a * galanisMatrix a b else 0) := fun a b ↦ by
      split_ifs
      · exact mul_nonneg ((isProbDist_procreationProb hμ zero_lt_one x).nonneg a)
          (Matrix.nonneg_of_mem_rowStochastic galanisMatrix_mem_rowStochastic)
      · exact le_rfl
    have hterm_pos : 0 < (if Function.update x v' (x v) = y then
        procreationProb (galanisPolicy m₁ m₂) 1 x v * galanisMatrix v v' else 0) := by
      have hp : procreationProb (galanisPolicy m₁ m₂) 1 x v = galanisPolicy m₁ m₂ v := by
        simp [procreationProb_apply]
      simp only [y, ↓reduceIte, hp]
      exact mul_pos hv_pos (galanisMatrix_pos_of_ne hvv')
    exact lt_of_lt_of_le hterm_pos (le_trans
      (Finset.single_le_sum (fun b _ ↦ hnonneg v b) (Finset.mem_univ v'))
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnonneg a b)
        (Finset.mem_univ v)))
  rw [pow_one]
  by_contra! hzero
  have h0 : κ x {y} = 0 := le_antisymm hzero bot_le
  have hreal := micSMPKernel_real_singleton galanisMatrix_mem_rowStochastic hμ zero_lt_one x y
  change (κ x).real {y} = _ at hreal
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hreal
  linarith

private lemma galanis_two_step_reach_absorption {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁₂ : m₁ + m₂ ≤ 1) (x : Fin 3 → Bool) :
    ∃ n, 0 < ((micSMPKernel galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one) ^ n) x
      {allWildtype (Fin 3), allMutant (Fin 3)} := by
  let hμ := isProbDist_galanisPolicy hm₁ hm₂ hm₁₂
  let κ := micSMPKernel galanisMatrix_mem_rowStochastic hμ zero_lt_one
  have hv_ex : ∃ v : Fin 3, 0 < galanisPolicy m₁ m₂ v := by
    by_contra! hle
    have hsum := hμ.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    linarith [hle 0, hle 1, hle 2]
  obtain ⟨v, hv_pos⟩ := hv_ex
  let v₁ : Fin 3 := v + 1
  let v₂ : Fin 3 := v + 2
  have hv₁ : v ≠ v₁ := by fin_cases v <;> decide
  have hv₂ : v ≠ v₂ := by fin_cases v <;> decide
  let y₁ := Function.update x v₁ (x v)
  let y₂ := Function.update y₁ v₂ (y₁ v)
  have hy₁v : y₁ v = x v := by simp [y₁, hv₁]
  have hy₂_const : y₂ = fun _ ↦ x v := by
    ext u; dsimp [y₂]
    rw [hy₁v]
    dsimp [y₁, v₁, v₂]
    fin_cases v <;> fin_cases u <;> simp
  have hy₂_mem : y₂ ∈ ({allWildtype (Fin 3), allMutant (Fin 3)} : Set (Fin 3 → Bool)) := by
    rw [hy₂_const]
    cases x v
    · exact .inl (by ext u; simp)
    · exact .inr (by ext u; simp)
  have hstep1 : 0 < (κ ^ 1) x {y₁} :=
    micSMPKernel_galanis_step_pos hm₁ hm₂ hm₁₂ hv₁ hv_pos x
  have hstep2_sing : 0 < (κ ^ 1) y₁ {y₂} :=
    micSMPKernel_galanis_step_pos hm₁ hm₂ hm₁₂ hv₂ hv_pos y₁
  have hstep2 : 0 < (κ ^ 1) y₁ {allWildtype (Fin 3), allMutant (Fin 3)} :=
    hstep2_sing.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy₂_mem))
  exact ⟨2, Kernel.pow_add_apply_pos hstep1 hstep2⟩

/-- Exact state-by-state neutral fixation probability on the Galanis graph: for every probability
policy `galanisPolicy m₁ m₂` and every starting configuration `x : Fin 3 → Bool`,
`fixationProbFrom` at `r = 1` equals `galanisNeutralFixationCandidate m₁ m₂ x`. -/
theorem fixationProbFrom_galanisMatrix_neutral {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₁₂ : m₁ + m₂ ≤ 1) (x : Fin 3 → Bool) :
    fixationProbFrom galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one x =
      galanisNeutralFixationCandidate m₁ m₂ x := by
  have hd : m₁ + m₂ + 2 ≠ 0 := by linarith
  exact eq_of_harmonic_and_absorption galanisMatrix_mem_rowStochastic
    (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
    (fun z ↦ (galanisNeutralFixationCandidate_bounds hm₁ hm₂ hm₁₂ z).1)
    (fun z ↦ (galanisNeutralFixationCandidate_bounds hm₁ hm₂ hm₁₂ z).2)
    (galanisNeutralFixationCandidate_threeConfig000 m₁ m₂)
    (galanisNeutralFixationCandidate_threeConfig111 m₁ m₂)
    (sum_micSMPMatrix_galanisNeutralFixationCandidate hd)
    (galanis_two_step_reach_absorption hm₁ hm₂ hm₁₂) x

/-! #### Closed-Form Single-Mutant Neutral Fixation Formula and Moran Regimes -/

/-- Closed-form neutral fixation probability on the Galanis graph for arbitrary selection policy
`galanisPolicy m₁ m₂` and arbitrary single-mutant initial distribution
`galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂`. -/
theorem fixationProb_galanisMatrix_neutral {a₁ a₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1) :
    fixationProb galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
      (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) =
      (2 * a₂ + 3 * m₁ - 3 * a₁ * m₁ + 3 * a₁ * m₂ - 5 * a₂ * m₁ - 2 * a₂ * m₂) /
        (m₁ + m₂ + 2) := by
  have hd : m₁ + m₂ + 2 ≠ 0 := by linarith
  rw [fixationProb_eq_sum]
  simp_rw [fixationProbFrom_galanisMatrix_neutral hm₁ hm₂ hm₁₂]
  rw [sum_finThree_bool]
  simp only [galanisInitOne_real_threeConfig010, galanisInitOne_real_threeConfig001,
    galanisInitOne_real_threeConfig100,
    galanisInitOne_real_of_notMem_configSlice_one a₁ a₂ ha₁ ha₂ ha₁₂
      (show threeConfig000 ∉ configSlice (Fin 3) 1 by simp),
    galanisInitOne_real_of_notMem_configSlice_one a₁ a₂ ha₁ ha₂ ha₁₂
      (show threeConfig110 ∉ configSlice (Fin 3) 1 by simp),
    galanisInitOne_real_of_notMem_configSlice_one a₁ a₂ ha₁ ha₂ ha₁₂
      (show threeConfig011 ∉ configSlice (Fin 3) 1 by simp),
    galanisInitOne_real_of_notMem_configSlice_one a₁ a₂ ha₁ ha₂ ha₁₂
      (show threeConfig101 ∉ configSlice (Fin 3) 1 by simp),
    galanisInitOne_real_of_notMem_configSlice_one a₁ a₂ ha₁ ha₂ ha₁₂
      (show threeConfig111 ∉ configSlice (Fin 3) 1 by simp),
    galanisNeutralFixationCandidate_threeConfig010,
    galanisNeutralFixationCandidate_threeConfig001,
    galanisNeutralFixationCandidate_threeConfig100, zero_mul]
  field_simp [hd]
  ring

/-- Complete polynomial characterization of when the neutral Galanis spatial Moran process starting
from `galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂` under `galanisPolicy m₁ m₂` achieves the classic neutral
Moran fixation probability `moranFixationProb 3 1 1` (`1 / 3`). -/
theorem fixationProb_galanisMatrix_eq_moranFixationProb_iff {a₁ a₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1) :
    fixationProb galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
      (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 ↔
      (8 * m₁ - m₂ - 2) - 9 * a₁ * (m₁ - m₂) + a₂ * (6 - 15 * m₁ - 6 * m₂) = 0 := by
  have hd : m₁ + m₂ + 2 ≠ 0 := by linarith
  rw [fixationProb_galanisMatrix_neutral ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂,
    moranFixationProb_three_one_neutral, div_eq_div_iff hd (by norm_num)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Uniform initial placement on `configSlice (Fin 3) 1` (`a₁ = 1 / 3`, `a₂ = 1 / 3`) yields the
classic neutral Moran fixation probability `moranFixationProb 3 1 1` on `galanisMatrix` for every
selection policy `galanisPolicy m₁ m₂`. -/
theorem fixationProb_galanisMatrix_of_uniform_init {a₁ a₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1)
    (ha₁_eq : a₁ = 1 / 3) (ha₂_eq : a₂ = 1 / 3) :
    fixationProb galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
      (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  rw [fixationProb_galanisMatrix_eq_moranFixationProb_iff ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂]
  subst ha₁_eq ha₂_eq
  ring

/-- When `m₁ = 2 / 7` and `a₂ = (9 * a₁ - 1) / 6`, the neutral Galanis spatial Moran process yields
the classic neutral Moran fixation probability `moranFixationProb 3 1 1` for every valid `m₂` and
`a₁` (in particular for `a₁ ≠ 1 / 3`). -/
theorem fixationProb_galanisMatrix_of_m1_eq_two_sevenths {a₁ a₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1)
    (hm₁_eq : m₁ = 2 / 7) (ha₂_eq : a₂ = (9 * a₁ - 1) / 6) :
    fixationProb galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
      (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  rw [fixationProb_galanisMatrix_eq_moranFixationProb_iff ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂]
  subst hm₁_eq ha₂_eq
  ring

/-- When `m₁ ≠ m₂` and `(a₁, a₂, m₁, m₂)` satisfies the implicit linear relation
`0 = -a₁ + ((2 - 5 * m₁ - 2 * m₂) / (3 * (m₁ - m₂))) * a₂ + (8 * m₁ - m₂ - 2) / (9 * (m₁ - m₂))`,
the neutral Galanis spatial Moran process achieves `moranFixationProb 3 1 1`. -/
theorem fixationProb_galanisMatrix_of_implicit_eq {a₁ a₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1)
    (hne : m₁ ≠ m₂)
    (himp : 0 = -a₁ + ((2 - 5 * m₁ - 2 * m₂) / (3 * (m₁ - m₂))) * a₂ +
      (8 * m₁ - m₂ - 2) / (9 * (m₁ - m₂))) :
    fixationProb galanisMatrix_mem_rowStochastic
      (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
      (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [fixationProb_galanisMatrix_eq_moranFixationProb_iff ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂]
  have h3 : 3 * (m₁ - m₂) ≠ 0 := mul_ne_zero (by norm_num) hsub
  have h9 : 9 * (m₁ - m₂) ≠ 0 := mul_ne_zero (by norm_num) hsub
  field_simp [h3, h9] at himp
  linarith

/-! #### Joint Non-Vacuity Interior Witnesses and One-vs-Two Mutant Separation -/

/-- Strictly positive non-stationary interior witness (`a₁ = 1 / 3`, `a₂ = 1 / 3`, `m₁ = 1 / 3`,
`m₂ = 1 / 3`) for the uniform-initialization Moran fixation regime on `galanisMatrix`. -/
theorem exists_galanisMatrix_case_one_interior :
    ∃ (a₁ a₂ m₁ m₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
      (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1),
      a₁ = 1 / 3 ∧ a₂ = 1 / 3 ∧
      (∀ x ∈ configSlice (Fin 3) 1,
        0 < (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} ∧
          (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} < 1) ∧
      (∀ v : Fin 3, 0 < galanisPolicy m₁ m₂ v ∧ galanisPolicy m₁ m₂ v < 1) ∧
      galanisPolicy m₁ m₂ ≠
        stationaryPolicy galanisMatrix_mem_rowStochastic isIrreducible_galanisMatrix ∧
      fixationProb galanisMatrix_mem_rowStochastic
        (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
        (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  have h0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h12 : (1 / 3 : ℝ) + 1 / 3 ≤ 1 := by norm_num
  refine ⟨1 / 3, 1 / 3, 1 / 3, 1 / 3, h0, h0, h12, h0, h0, h12, rfl, rfl, ?_, ?_, ?_,
    fixationProb_galanisMatrix_of_uniform_init h0 h0 h12 h0 h0 h12 rfl rfl⟩
  · intro x hx
    rw [configSlice_finThree_one] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> norm_num
  · intro v; fin_cases v <;> simp <;> norm_num
  · rw [stationaryPolicy_galanisMatrix]; intro h
    have hc := congrFun h 0; simp at hc; norm_num at hc

/-- Strictly positive non-stationary interior witness (`a₁ = 2 / 9 ≠ 1 / 3`, `a₂ = 1 / 6`,
`m₁ = 2 / 7`, `m₂ = 1 / 7`) for the `m₁ = 2 / 7` Moran fixation regime on `galanisMatrix`. -/
theorem exists_galanisMatrix_case_two_interior :
    ∃ (a₁ a₂ m₁ m₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
      (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1),
      m₁ = 2 / 7 ∧ a₁ ≠ 1 / 3 ∧ a₂ = (9 * a₁ - 1) / 6 ∧
      (∀ x ∈ configSlice (Fin 3) 1,
        0 < (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} ∧
          (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} < 1) ∧
      (∀ v : Fin 3, 0 < galanisPolicy m₁ m₂ v ∧ galanisPolicy m₁ m₂ v < 1) ∧
      galanisPolicy m₁ m₂ ≠
        stationaryPolicy galanisMatrix_mem_rowStochastic isIrreducible_galanisMatrix ∧
      fixationProb galanisMatrix_mem_rowStochastic
        (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
        (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  have ha₁ : (0 : ℝ) ≤ 2 / 9 := by norm_num
  have ha₂ : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have ha₁₂ : (2 / 9 : ℝ) + 1 / 6 ≤ 1 := by norm_num
  have hm₁ : (0 : ℝ) ≤ 2 / 7 := by norm_num
  have hm₂ : (0 : ℝ) ≤ 1 / 7 := by norm_num
  have hm₁₂ : (2 / 7 : ℝ) + 1 / 7 ≤ 1 := by norm_num
  refine ⟨2 / 9, 1 / 6, 2 / 7, 1 / 7, ha₁, ha₂, ha₁₂, hm₁, hm₂, hm₁₂,
    rfl, by norm_num, by norm_num, ?_, ?_, ?_,
    fixationProb_galanisMatrix_of_m1_eq_two_sevenths ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂ rfl (by norm_num)⟩
  · intro x hx
    rw [configSlice_finThree_one] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> norm_num
  · intro v; fin_cases v <;> simp <;> norm_num
  · rw [stationaryPolicy_galanisMatrix]; intro h
    have h1 := congrFun h 1; simp at h1; norm_num at h1

/-- Strictly positive non-stationary interior witness (`a₁ = 17 / 36`, `a₂ = 1 / 6`, `m₁ = 1 / 2`,
`m₂ = 1 / 6`) for the implicit `m₁ ≠ m₂` Moran fixation regime on `galanisMatrix`, lying strictly
outside both `a₁ = 1 / 3` and `m₁ = 2 / 7`. -/
theorem exists_galanisMatrix_case_three_interior :
    ∃ (a₁ a₂ m₁ m₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁₂ : a₁ + a₂ ≤ 1)
      (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ 1),
      a₁ ≠ 1 / 3 ∧ m₁ ≠ 2 / 7 ∧ m₁ ≠ m₂ ∧
      0 = -a₁ + ((2 - 5 * m₁ - 2 * m₂) / (3 * (m₁ - m₂))) * a₂ +
        (8 * m₁ - m₂ - 2) / (9 * (m₁ - m₂)) ∧
      (∀ x ∈ configSlice (Fin 3) 1,
        0 < (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} ∧
          (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂).real {x} < 1) ∧
      (∀ v : Fin 3, 0 < galanisPolicy m₁ m₂ v ∧ galanisPolicy m₁ m₂ v < 1) ∧
      galanisPolicy m₁ m₂ ≠
        stationaryPolicy galanisMatrix_mem_rowStochastic isIrreducible_galanisMatrix ∧
      fixationProb galanisMatrix_mem_rowStochastic
        (isProbDist_galanisPolicy hm₁ hm₂ hm₁₂) zero_lt_one
        (galanisInitOne a₁ a₂ ha₁ ha₂ ha₁₂) = moranFixationProb 3 1 1 := by
  have ha₁ : (0 : ℝ) ≤ 17 / 36 := by norm_num
  have ha₂ : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have ha₁₂ : (17 / 36 : ℝ) + 1 / 6 ≤ 1 := by norm_num
  have hm₁ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm₂ : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have hm₁₂ : (1 / 2 : ℝ) + 1 / 6 ≤ 1 := by norm_num
  refine ⟨17 / 36, 1 / 6, 1 / 2, 1 / 6, ha₁, ha₂, ha₁₂, hm₁, hm₂, hm₁₂,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    fixationProb_galanisMatrix_of_implicit_eq ha₁ ha₂ ha₁₂ hm₁ hm₂ hm₁₂ (by norm_num) (by norm_num)⟩
  · intro x hx
    rw [configSlice_finThree_one] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> norm_num
  · intro v; fin_cases v <;> simp <;> norm_num
  · rw [stationaryPolicy_galanisMatrix]; intro h
    have h0 := congrFun h 0; simp at h0; norm_num at h0

/-- On `Fin 3`, there exists an irreducible row-stochastic weight matrix (`galanisMatrix`) and a
strictly positive selection policy (`galanisPolicy (5 / 18) (2 / 9)`) under neutral fitness `r = 1`
such that starting from a single-mutant configuration (`threeConfig100`) yields the classic Moran
fixation probability `moranFixationProb 3 1 1` (`1 / 3`), whereas starting from a two-mutant
configuration (`threeConfig110`) gives `3 / 5 ≠ moranFixationProb 3 1 2` (`2 / 3`). -/
theorem exists_finThree_moranFixation_one_not_two :
    let hμ := isProbDist_galanisPolicy (m₁ := 5 / 18) (m₂ := 2 / 9)
      (by norm_num) (by norm_num) (by norm_num)
    (∀ v : Fin 3, 0 < galanisPolicy (5 / 18) (2 / 9) v) ∧
      threeConfig100 ∈ configSlice (Fin 3) 1 ∧
      threeConfig110 ∈ configSlice (Fin 3) 2 ∧
      fixationProbFrom galanisMatrix_mem_rowStochastic hμ zero_lt_one threeConfig100 =
        moranFixationProb 3 1 1 ∧
      fixationProbFrom galanisMatrix_mem_rowStochastic hμ zero_lt_one threeConfig110 = 3 / 5 ∧
      fixationProbFrom galanisMatrix_mem_rowStochastic hμ zero_lt_one threeConfig110 ≠
        moranFixationProb 3 1 2 := by
  intro hμ
  have hm₁ : (0 : ℝ) ≤ 5 / 18 := by norm_num
  have hm₂ : (0 : ℝ) ≤ 2 / 9 := by norm_num
  have hm₁₂ : (5 / 18 : ℝ) + 2 / 9 ≤ 1 := by norm_num
  refine ⟨fun v ↦ by fin_cases v <;> simp; norm_num, by simp, by simp, ?_, ?_, ?_⟩
  · rw [fixationProbFrom_galanisMatrix_neutral hm₁ hm₂ hm₁₂,
      galanisNeutralFixationCandidate_threeConfig100, moranFixationProb_three_one_neutral]
    norm_num
  · rw [fixationProbFrom_galanisMatrix_neutral hm₁ hm₂ hm₁₂,
      galanisNeutralFixationCandidate_threeConfig110]
    norm_num
  · rw [fixationProbFrom_galanisMatrix_neutral hm₁ hm₂ hm₁₂,
      galanisNeutralFixationCandidate_threeConfig110, moranFixationProb_three_two_neutral]
    norm_num

end GalanisNeutralFixation

end Papers.arxiv_2403_12598
