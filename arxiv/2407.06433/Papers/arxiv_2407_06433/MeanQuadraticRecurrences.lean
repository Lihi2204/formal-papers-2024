module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.CanonicalEnsemble
public import Papers.arxiv_2407_06433.DeterministicQuadratic
public import Papers.arxiv_2407_06433.QuadraticRecurrences
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Gluing, Mean Quadratic Recurrences, and Section 5.1 Examples

Formalizes the probabilistic Section 5.1 ensemble (`randomtree.tex:377–412`) of C. D. Sinclair,
"Electrostatics on branching processes" (`arXiv:2407.06433`):

## Main declarations

- `Papers.arxiv_2407_06433.randomTwoChildPartition`,
  `Papers.arxiv_2407_06433.randomTwoChildNumInPWeighted`: Ulam–Harris random variables for
  `twoChildCanonicalPartition` and `twoChildNumInPWeighted`, with measurability, integrability,
  and bounds on `(gwTreeMeasure μT).prod (gwTreeMeasure μP)`.
- `Papers.arxiv_2407_06433.meanTwoChildPartition`,
  `Papers.arxiv_2407_06433.annealedExpectedNumInP`: mean partition function
  $\overline Z_{N, \mathcal{U}}(\beta)$ and annealed expectation $\mathbb{E}[N_{\mathcal{P}}]$.
- `Papers.arxiv_2407_06433.meanTwoChildPartition_eq`,
  `Papers.arxiv_2407_06433.annealedExpectedNumInP_eq`,
  `Papers.arxiv_2407_06433.erratum383_387_witness`,
  `Papers.arxiv_2407_06433.erratum383_387_witness_dirac2`: repaired $2^{-N}$ identities and
  witnesses for the $2^N$ vs. $2^{-N}$ discrepancy at `randomtree.tex:383, 387`.
- `Papers.arxiv_2407_06433.random_quadratic_recurrence`: Theorem `thm:random quadratic recurrence`
  (`randomtree.tex:390–395`).
- `Papers.arxiv_2407_06433.annealedExpectedNumInP_iid_zero`,
  `Papers.arxiv_2407_06433.random_quadratic_recurrence_iid_zero_vacuous`: i.i.d. $E_n = 0$
  symmetry $\mathbb{E}[N_{\mathcal{P}}] = N/2$ and vacuity (`randomtree.tex:398–400`).
- `Papers.arxiv_2407_06433.randomGluedExpectedNumInP`,
  `Papers.arxiv_2407_06433.expectation_glued_quadratic_recursion`,
  `Papers.arxiv_2407_06433.erratum_remark405_counterexample`,
  `Papers.arxiv_2407_06433.erratum_remark405_counterexample_dirac2`: expectation of
  `thm: quadratic recursion` (`randomtree.tex:409`) and counterexamples confirming the negative
  remark at `randomtree.tex:402–412`.

## Source correspondence

Corresponds to `randomtree.tex`, Section 5.1 (lines 377–412),
building on `QuadraticRecurrences.lean` and `DeterministicQuadratic.lean`.

## Formalization Notes

- `randomtree.tex:383, 387` writes $2^N$ instead of $2^{-N}$ in the formulas for
  $\overline Z_{N, \mathcal{U}}(\beta)$ and $\mathbb{E}[N_{\mathcal{P}}]$; repaired in
  `meanTwoChildPartition_eq` and `annealedExpectedNumInP_eq`, with discrepancy witnesses
  `erratum383_387_witness` and `erratum383_387_witness_dirac2`.
- `randomtree.tex:402–412` asks rhetorically whether $E_n = \binom{n}{2} \log \mathbb{E}[Q]$
  yields $\mathbb{E}[N_{\mathcal{P}}] = N / (\mathbb{E}[Q] + 1)$ and an
  $\mathbb{E}[Q]$-weighted mean recurrence; `erratum_remark405_counterexample` and
  `erratum_remark405_counterexample_dirac2` explicitly refute both formulas at $N = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Random two-child partition, weighted numerator, and annealed expectation -/

section RandomTwoChild

private lemma ae_pos_prod_gwTreeMeasure (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (h0P : μP {0} = 0) :
    ∀ᵐ p : (List ℕ → ℕ) × (List ℕ → ℕ) ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP)),
      (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u) :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_pos_gwTreeMeasure μT h0T)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_gwTreeMeasure μP h0P))

private lemma aestronglyMeasurable_rcp_fst (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      randomCanonicalPartition p.1 n β) ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  (aestronglyMeasurable_randomCanonicalPartition μT h0T hp1T n hβ).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst

private lemma aestronglyMeasurable_rcp_snd (μT μP : Measure ℕ) [IsProbabilityMeasure μP]
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      randomCanonicalPartition p.2 n β) ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  (aestronglyMeasurable_randomCanonicalPartition μP h0P hp1P n hβ).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd

/-- Random two-child glued partition function on Ulam–Harris configurations `(p.1, p.2)`,
totalized to `0` when either tree has a `0`-offspring vertex. -/
def randomTwoChildPartition (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : ℝ := by
  classical
  exact if h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u) then
    twoChildCanonicalPartition (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
      (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h.1)
      (ulamHarris_children_nonempty p.2 h.2) E N β
  else 0

/-- Evaluation of `randomTwoChildPartition` on strictly positive offspring configurations. -/
theorem randomTwoChildPartition_of_pos (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    {p : (List ℕ → ℕ) × (List ℕ → ℕ)}
    (h1 : ∀ u : List ℕ, 0 < p.1 u) (h2 : ∀ u : List ℕ, 0 < p.2 u) :
    randomTwoChildPartition E N β p =
      twoChildCanonicalPartition (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
        (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h1)
        (ulamHarris_children_nonempty p.2 h2) E N β := by
  rw [randomTwoChildPartition, dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]

/-- Nonnegativity of `randomTwoChildPartition` for all parameters. -/
theorem randomTwoChildPartition_nonneg (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : 0 ≤ randomTwoChildPartition E N β p := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomTwoChildPartition_of_pos E N β h.1 h.2, twoChildCanonicalPartition_def]
    exact mul_nonneg (by positivity) (integral_nonneg fun v ↦
      mul_nonneg (Real.exp_pos _).le
        (boltzmannKernel_nonneg (twoChildDelta_nonneg _ _ _ _ _ _) β v))
  · rw [randomTwoChildPartition, dite_eq_right_of_eq_false (eq_false h)]

private lemma randomTwoChildPartition_eq_sum_of_pos (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {p : (List ℕ → ℕ) × (List ℕ → ℕ)}
    (h1 : ∀ u : List ℕ, 0 < p.1 u) (h2 : ∀ u : List ℕ, 0 < p.2 u) :
    randomTwoChildPartition E N β p =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        Real.exp (-β * E n) * randomCanonicalPartition p.2 n β *
          randomCanonicalPartition p.1 (N - n) β := by
  rw [randomTwoChildPartition_of_pos E N β h1 h2,
    twoChildCanonicalPartition_eq _ _ _ _ _ _ E N hβ]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [randomCanonicalPartition_of_pos h2, randomCanonicalPartition_of_pos h1]

/-- Uniform upper bound on `randomTwoChildPartition` for `0 ≤ β`. -/
theorem randomTwoChildPartition_le (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) :
    randomTwoChildPartition E N β p ≤
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        Real.exp (-β * E n) * (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹ := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomTwoChildPartition_eq_sum_of_pos E N hβ h.1 h.2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    have hp1 := randomCanonicalPartition_nonneg p.1 (N - n) β
    have he := (Real.exp_pos (-β * E n)).le
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (randomCanonicalPartition_le_inv_factorial p.2 n hβ) he)
      (randomCanonicalPartition_le_inv_factorial p.1 (N - n) hβ) hp1 (by positivity)
  · rw [randomTwoChildPartition, dite_eq_right_of_eq_false (eq_false h)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ by
      have := (Real.exp_pos (-β * E n)).le; positivity)

/-- Random $N_{\mathcal{P}}$-weighted two-child Boltzmann integral on `(p.1, p.2)`, totalized to
`0` when either tree has a `0`-offspring vertex. -/
def randomTwoChildNumInPWeighted (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : ℝ := by
  classical
  exact if h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u) then
    twoChildNumInPWeighted (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
      (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h.1)
      (ulamHarris_children_nonempty p.2 h.2) E N β
  else 0

/-- Evaluation of `randomTwoChildNumInPWeighted` on strictly positive offspring configurations. -/
theorem randomTwoChildNumInPWeighted_of_pos (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    {p : (List ℕ → ℕ) × (List ℕ → ℕ)}
    (h1 : ∀ u : List ℕ, 0 < p.1 u) (h2 : ∀ u : List ℕ, 0 < p.2 u) :
    randomTwoChildNumInPWeighted E N β p =
      twoChildNumInPWeighted (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
        (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h1)
        (ulamHarris_children_nonempty p.2 h2) E N β := by
  rw [randomTwoChildNumInPWeighted, dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]

/-- Nonnegativity of `randomTwoChildNumInPWeighted` for all parameters. -/
theorem randomTwoChildNumInPWeighted_nonneg (E : ℕ → ℝ) (N : ℕ) (β : ℝ)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : 0 ≤ randomTwoChildNumInPWeighted E N β p := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomTwoChildNumInPWeighted_of_pos E N β h.1 h.2, twoChildNumInPWeighted_def]
    exact mul_nonneg (by positivity) (integral_nonneg fun v ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (boltzmannKernel_nonneg (twoChildDelta_nonneg _ _ _ _ _ _) β v))
  · rw [randomTwoChildNumInPWeighted, dite_eq_right_of_eq_false (eq_false h)]

private lemma randomTwoChildNumInPWeighted_eq_sum_of_pos (E : ℕ → ℝ) (N : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) {p : (List ℕ → ℕ) × (List ℕ → ℕ)}
    (h1 : ∀ u : List ℕ, 0 < p.1 u) (h2 : ∀ u : List ℕ, 0 < p.2 u) :
    randomTwoChildNumInPWeighted E N β p =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * E n) * randomCanonicalPartition p.2 n β *
          randomCanonicalPartition p.1 (N - n) β := by
  rw [randomTwoChildNumInPWeighted_of_pos E N β h1 h2,
    twoChildNumInPWeighted_eq _ _ _ _ _ _ E N hβ]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [randomCanonicalPartition_of_pos h2, randomCanonicalPartition_of_pos h1]

/-- Uniform upper bound on `randomTwoChildNumInPWeighted` for `0 ≤ β`. -/
theorem randomTwoChildNumInPWeighted_le (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) :
    randomTwoChildNumInPWeighted E N β p ≤
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * E n) * (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹ := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomTwoChildNumInPWeighted_eq_sum_of_pos E N hβ h.1 h.2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    have hp1 := randomCanonicalPartition_nonneg p.1 (N - n) β
    have hne := mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos (-β * E n)).le
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (randomCanonicalPartition_le_inv_factorial p.2 n hβ) hne)
      (randomCanonicalPartition_le_inv_factorial p.1 (N - n) hβ) hp1 (by positivity)
  · rw [randomTwoChildNumInPWeighted, dite_eq_right_of_eq_false (eq_false h)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ by
      have := (Real.exp_pos (-β * E n)).le; positivity)

private lemma aestronglyMeasurable_term (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (N n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) :
    AEStronglyMeasurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      c * randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  ((aestronglyMeasurable_rcp_snd μT μP h0P hp1P n hβ).const_mul c).mul
    (aestronglyMeasurable_rcp_fst μT μP h0T hp1T (N - n) hβ)

private lemma integrable_term (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (N n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {c : ℝ}
    (hc : 0 ≤ c) :
    Integrable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      c * randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  refine Integrable.of_bound
    (aestronglyMeasurable_term μT μP h0T hp1T h0P hp1P N n hβ c)
    (c * (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹) (ae_of_all _ fun p ↦ ?_)
  have hp2 := randomCanonicalPartition_nonneg p.2 n β
  have hp1 := randomCanonicalPartition_nonneg p.1 (N - n) β
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc hp2) hp1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (randomCanonicalPartition_le_inv_factorial p.2 n hβ)
    hc) (randomCanonicalPartition_le_inv_factorial p.1 (N - n) hβ) hp1 (by positivity)

/-- `randomTwoChildPartition E N β` is `AEStronglyMeasurable` with respect to
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem aestronglyMeasurable_randomTwoChildPartition (μT μP : Measure ℕ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (randomTwoChildPartition E N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  refine ((Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
    aestronglyMeasurable_term μT μP h0T hp1T h0P hp1P N n hβ (Real.exp (-β * E n))).const_mul
      ((2 : ℝ) ^ (-(N : ℝ)))).congr ?_
  filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
  exact (randomTwoChildPartition_eq_sum_of_pos E N hβ h1 h2).symm

/-- `randomTwoChildPartition E N β` is integrable against
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem integrable_randomTwoChildPartition (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (randomTwoChildPartition E N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  Integrable.of_bound
    (aestronglyMeasurable_randomTwoChildPartition μT μP h0T hp1T h0P hp1P E N hβ)
    ((2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      Real.exp (-β * E n) * (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (randomTwoChildPartition_nonneg E N β p)]
      exact randomTwoChildPartition_le E N hβ p)

/-- `randomTwoChildNumInPWeighted E N β` is `AEStronglyMeasurable` with respect to
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem aestronglyMeasurable_randomTwoChildNumInPWeighted (μT μP : Measure ℕ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (randomTwoChildNumInPWeighted E N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  refine ((Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
    aestronglyMeasurable_term μT μP h0T hp1T h0P hp1P N n hβ
      ((n : ℝ) * Real.exp (-β * E n))).const_mul ((2 : ℝ) ^ (-(N : ℝ)))).congr ?_
  filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
  exact (randomTwoChildNumInPWeighted_eq_sum_of_pos E N hβ h1 h2).symm

/-- `randomTwoChildNumInPWeighted E N β` is integrable against
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem integrable_randomTwoChildNumInPWeighted (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (randomTwoChildNumInPWeighted E N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  Integrable.of_bound
    (aestronglyMeasurable_randomTwoChildNumInPWeighted μT μP h0T hp1T h0P hp1P E N hβ)
    ((2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      (n : ℝ) * Real.exp (-β * E n) * (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (randomTwoChildNumInPWeighted_nonneg E N β p)]
      exact randomTwoChildNumInPWeighted_le E N hβ p)

/-- Mean two-child glued canonical partition function
$\overline Z_{N, \mathcal{U}}(\beta) = \mathbb{E}[Z_{N, \mathcal{U}}(\beta)]$
(`randomtree.tex:379`). -/
def meanTwoChildPartition (μT μP : Measure ℕ) (E : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  ∫ p, randomTwoChildPartition E N β p ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP))

/-- Definitional unfolding of `meanTwoChildPartition`. -/
theorem meanTwoChildPartition_def (μT μP : Measure ℕ) (E : ℕ → ℝ) (N : ℕ) (β : ℝ) :
    meanTwoChildPartition μT μP E N β =
      ∫ p, randomTwoChildPartition E N β p ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  rw [meanTwoChildPartition]

/-- Annealed expected particle count $\mathbb{E}[N_{\mathcal{P}}]$ in the random two-child
ensemble (`randomtree.tex:387`). -/
def annealedExpectedNumInP (μT μP : Measure ℕ) (E : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  (meanTwoChildPartition μT μP E N β)⁻¹ *
    ∫ p, randomTwoChildNumInPWeighted E N β p ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP))

/-- Definitional unfolding of `annealedExpectedNumInP`. -/
theorem annealedExpectedNumInP_def (μT μP : Measure ℕ) (E : ℕ → ℝ) (N : ℕ) (β : ℝ) :
    annealedExpectedNumInP μT μP E N β =
      (meanTwoChildPartition μT μP E N β)⁻¹ *
        ∫ p, randomTwoChildNumInPWeighted E N β p
          ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  rw [annealedExpectedNumInP]

/-- Strict positivity of `meanTwoChildPartition` for `0 ≤ β`. -/
theorem meanTwoChildPartition_pos (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < meanTwoChildPartition μT μP E N β := by
  rw [meanTwoChildPartition_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun p ↦ randomTwoChildPartition_nonneg E N β p)
    (integrable_randomTwoChildPartition μT μP h0T hp1T h0P hp1P E N hβ)]
  have hsupp : ∀ᵐ p ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP)),
      p ∈ Function.support (randomTwoChildPartition E N β) := by
    filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
    rw [Function.mem_support, randomTwoChildPartition_of_pos E N β h1 h2]
    exact (twoChildCanonicalPartition_pos _ _ _ _ _ _ E N hβ).ne'
  rw [ae_iff] at hsupp
  by_contra hle
  have h0 : ((gwTreeMeasure μT).prod (gwTreeMeasure μP))
      (Function.support (randomTwoChildPartition E N β)) = 0 := le_antisymm (not_lt.mp hle) bot_le
  have hcompl : ((gwTreeMeasure μT).prod (gwTreeMeasure μP))
      (Function.support (randomTwoChildPartition E N β))ᶜ = 0 := hsupp
  have hle_univ : ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) Set.univ ≤
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP))
        (Function.support (randomTwoChildPartition E N β)) +
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP))
        (Function.support (randomTwoChildPartition E N β))ᶜ := by
    calc ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) Set.univ
        = ((gwTreeMeasure μT).prod (gwTreeMeasure μP))
            (Function.support (randomTwoChildPartition E N β) ∪
              (Function.support (randomTwoChildPartition E N β))ᶜ) := by
            rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  rw [h0, hcompl, add_zero, measure_univ] at hle_univ
  exact absurd hle_univ (by simp)

end RandomTwoChild

/-! ### 2. Repaired $2^{-N}$ identities and Erratum 5 (`randomtree.tex:379, 383, 387`) -/

section RepairedIdentitiesAndErratum5

private lemma integral_term_prod (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (N n : ℕ) (β c : ℝ) :
    ∫ p : (List ℕ → ℕ) × (List ℕ → ℕ),
        c * randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β
        ∂((gwTreeMeasure μT).prod (gwTreeMeasure μP)) =
      c * meanCanonicalPartition μP n β * meanCanonicalPartition μT (N - n) β := by
  have hfun : (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        c * randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β) =
      fun p ↦ c * (randomCanonicalPartition p.1 (N - n) β * randomCanonicalPartition p.2 n β) :=
    funext fun p ↦ by ring
  rw [hfun, integral_const_mul, integral_prod_mul (fun ω ↦ randomCanonicalPartition ω (N - n) β)
    (fun ω ↦ randomCanonicalPartition ω n β), ← meanCanonicalPartition_def,
    ← meanCanonicalPartition_def]
  ring

/-- Repaired $2^{-N}$ factorization of `meanTwoChildPartition` (`randomtree.tex:383`). -/
theorem meanTwoChildPartition_eq (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    meanTwoChildPartition μT μP E N β =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        Real.exp (-β * E n) * meanCanonicalPartition μP n β *
          meanCanonicalPartition μT (N - n) β := by
  have hae : randomTwoChildPartition E N β =ᵐ[(gwTreeMeasure μT).prod (gwTreeMeasure μP)]
      fun p ↦ (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        Real.exp (-β * E n) * randomCanonicalPartition p.2 n β *
          randomCanonicalPartition p.1 (N - n) β := by
    filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
    exact randomTwoChildPartition_eq_sum_of_pos E N hβ h1 h2
  rw [meanTwoChildPartition_def, integral_congr_ae hae, integral_const_mul,
    integral_finsetSum _ fun n _ ↦ integrable_term μT μP h0T hp1T h0P hp1P N n hβ
      (Real.exp_pos _).le]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact integral_term_prod μT μP N n β (Real.exp (-β * E n))

/-- Repaired $2^{-N}$ factorization of `annealedExpectedNumInP` (`randomtree.tex:387`). -/
theorem annealedExpectedNumInP_eq (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    annealedExpectedNumInP μT μP E N β = (meanTwoChildPartition μT μP E N β)⁻¹ *
      ((2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * E n) * meanCanonicalPartition μP n β *
          meanCanonicalPartition μT (N - n) β) := by
  have hae : randomTwoChildNumInPWeighted E N β =ᵐ[(gwTreeMeasure μT).prod (gwTreeMeasure μP)]
      fun p ↦ (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * E n) * randomCanonicalPartition p.2 n β *
          randomCanonicalPartition p.1 (N - n) β := by
    filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
    exact randomTwoChildNumInPWeighted_eq_sum_of_pos E N hβ h1 h2
  rw [annealedExpectedNumInP_def, integral_congr_ae hae, integral_const_mul,
    integral_finsetSum _ fun n _ ↦ integrable_term μT μP h0T hp1T h0P hp1P N n hβ
      (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)]
  congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact integral_term_prod μT μP N n β ((n : ℝ) * Real.exp (-β * E n))

/-- **Erratum 5 (`randomtree.tex:383, 387`)**: for any valid pair `(μT, μP)` at `N = 1`, `β = 0`,
`E = fun _ ↦ 0`, the true mean partition is `1` (vs. literal $2^N$-scaled `4`) and the true
annealed expectation is `1 / 2` (vs. literal $2^N$-scaled `2`). -/
theorem erratum383_387_witness (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) :
    let E : ℕ → ℝ := fun _ ↦ 0
    let lit383 := (2 : ℝ) ^ (1 : ℕ) * ∑ n ∈ Finset.range 2,
      Real.exp (-(0 : ℝ) * E n) * meanCanonicalPartition μP n 0 *
        meanCanonicalPartition μT (1 - n) 0
    let lit387 := ((2 : ℝ) ^ (1 : ℕ) / meanTwoChildPartition μT μP E 1 0) *
      ∑ n ∈ Finset.range 2, (n : ℝ) * Real.exp (-(0 : ℝ) * E n) *
        meanCanonicalPartition μP n 0 * meanCanonicalPartition μT (1 - n) 0
    meanTwoChildPartition μT μP E 1 0 = 1 ∧ lit383 = 4 ∧
      meanTwoChildPartition μT μP E 1 0 ≠ lit383 ∧
      annealedExpectedNumInP μT μP E 1 0 = 1 / 2 ∧ lit387 = 2 ∧
      annealedExpectedNumInP μT μP E 1 0 ≠ lit387 := by
  intro E lit383 lit387
  have hZ : meanTwoChildPartition μT μP E 1 0 = 1 := by
    rw [meanTwoChildPartition_eq μT μP h0T hp1T h0P hp1P E 1 le_rfl, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [E, meanCanonicalPartition_zero μP h0P, meanCanonicalPartition_one μP h0P,
      meanCanonicalPartition_zero μT h0T, meanCanonicalPartition_one μT h0T]
    norm_num [Real.rpow_neg]
  have hlit383 : lit383 = 4 := by
    dsimp only [lit383]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [E, meanCanonicalPartition_zero μP h0P, meanCanonicalPartition_one μP h0P,
      meanCanonicalPartition_zero μT h0T, meanCanonicalPartition_one μT h0T]
    norm_num
  have hE : annealedExpectedNumInP μT μP E 1 0 = 1 / 2 := by
    rw [annealedExpectedNumInP_eq μT μP h0T hp1T h0P hp1P E 1 le_rfl, hZ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [E, meanCanonicalPartition_zero μP h0P, meanCanonicalPartition_one μP h0P,
      meanCanonicalPartition_zero μT h0T, meanCanonicalPartition_one μT h0T]
    norm_num [Real.rpow_neg]
  have hlit387 : lit387 = 2 := by
    dsimp only [lit387]; rw [hZ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [E, meanCanonicalPartition_zero μP h0P, meanCanonicalPartition_one μP h0P,
      meanCanonicalPartition_zero μT h0T, meanCanonicalPartition_one μT h0T]
    norm_num
  refine ⟨hZ, hlit383, ?_, hE, hlit387, ?_⟩ <;> linarith

/-- Concrete `Measure.dirac 2` witness for Erratum 5 (`randomtree.tex:383, 387`). -/
theorem erratum383_387_witness_dirac2 :
    let μ := Measure.dirac (2 : ℕ)
    let E : ℕ → ℝ := fun _ ↦ 0
    let lit383 := (2 : ℝ) ^ (1 : ℕ) * ∑ n ∈ Finset.range 2,
      Real.exp (-(0 : ℝ) * E n) * meanCanonicalPartition μ n 0 *
        meanCanonicalPartition μ (1 - n) 0
    let lit387 := ((2 : ℝ) ^ (1 : ℕ) / meanTwoChildPartition μ μ E 1 0) *
      ∑ n ∈ Finset.range 2, (n : ℝ) * Real.exp (-(0 : ℝ) * E n) *
        meanCanonicalPartition μ n 0 * meanCanonicalPartition μ (1 - n) 0
    meanTwoChildPartition μ μ E 1 0 = 1 ∧ lit383 = 4 ∧
      meanTwoChildPartition μ μ E 1 0 ≠ lit383 ∧
      annealedExpectedNumInP μ μ E 1 0 = 1 / 2 ∧ lit387 = 2 ∧
      annealedExpectedNumInP μ μ E 1 0 ≠ lit387 :=
  erratum383_387_witness (Measure.dirac 2) (Measure.dirac 2)
    (by simp [Measure.dirac_apply' _ (measurableSet_singleton 0)])
    (by simp [Measure.dirac_apply' _ (measurableSet_singleton 1)])
    (by simp [Measure.dirac_apply' _ (measurableSet_singleton 0)])
    (by simp [Measure.dirac_apply' _ (measurableSet_singleton 1)])

end RepairedIdentitiesAndErratum5

/-! ### 3. Theorem `thm:random quadratic recurrence` and i.i.d. $E_n = 0$ vacuity -/

section RandomQuadraticRecurrence

/-- **Theorem (`thm:random quadratic recurrence`, `randomtree.tex:390–395`)**:
$\sum_{n=0}^N (\mathbb{E}[N_{\mathcal{P}}] - n)\, e^{-\beta E_n}\,
\overline Z_{n, \mathcal{P}}(\beta)\, \overline Z_{N-n, \mathcal{T}}(\beta) = 0$. -/
theorem random_quadratic_recurrence (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1),
      (annealedExpectedNumInP μT μP E N β - (n : ℝ)) * Real.exp (-β * E n) *
        meanCanonicalPartition μP n β * meanCanonicalPartition μT (N - n) β = 0 := by
  let Z := meanTwoChildPartition μT μP E N β
  let A := annealedExpectedNumInP μT μP E N β
  have hZpos : 0 < Z := meanTwoChildPartition_pos μT μP h0T hp1T h0P hp1P E N hβ
  have hZA : Z * A = (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      (n : ℝ) * Real.exp (-β * E n) * meanCanonicalPartition μP n β *
        meanCanonicalPartition μT (N - n) β := by
    dsimp only [Z, A]
    rw [annealedExpectedNumInP_eq μT μP h0T hp1T h0P hp1P E N hβ, ← mul_assoc,
      mul_inv_cancel₀ hZpos.ne', one_mul]
  have h0 : A * Z - Z * A = 0 := mul_comm A Z ▸ sub_self _
  rw [congrArg (A * ·) (meanTwoChildPartition_eq μT μP h0T hp1T h0P hp1P E N hβ), hZA] at h0
  have hsub : (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      (A - (n : ℝ)) * Real.exp (-β * E n) * meanCanonicalPartition μP n β *
        meanCanonicalPartition μT (N - n) β = 0 := by
    rw [← h0]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  exact (mul_eq_zero.mp hsub).resolve_left (by positivity)

/-- **Example 1 (`randomtree.tex:398–400`)**: for i.i.d. trees ($\mu_{\mathcal{T}} =
\mu_{\mathcal{P}} = \mu$) and $E_n = 0$, symmetry gives $\mathbb{E}[N_{\mathcal{P}}] = N/2$. -/
theorem annealedExpectedNumInP_iid_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    annealedExpectedNumInP μ μ (fun _ ↦ 0) N β = (N : ℝ) / 2 := by
  let S₁ := ∑ n ∈ Finset.range (N + 1),
    meanCanonicalPartition μ n β * meanCanonicalPartition μ (N - n) β
  let S₂ := ∑ n ∈ Finset.range (N + 1),
    (n : ℝ) * meanCanonicalPartition μ n β * meanCanonicalPartition μ (N - n) β
  have hrefl : ∑ n ∈ Finset.range (N + 1),
      ((N + 1 - 1 - n : ℕ) : ℝ) * meanCanonicalPartition μ (N + 1 - 1 - n) β *
        meanCanonicalPartition μ (N - (N + 1 - 1 - n)) β = S₂ :=
    Finset.sum_range_reflect (fun n ↦
      (n : ℝ) * meanCanonicalPartition μ n β * meanCanonicalPartition μ (N - n) β) (N + 1)
  have hsym : S₂ = (N : ℝ) * S₁ - S₂ := by
    conv_lhs => rw [← hrefl]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : N + 1 - 1 - n = N - n := by omega
    rw [hsub, Nat.sub_sub_self hle, Nat.cast_sub hle]; ring
  have hS2 : S₂ = ((N : ℝ) / 2) * S₁ := by linarith
  have hZpos := meanTwoChildPartition_pos μ μ h0 hp1 h0 hp1 (fun _ ↦ 0) N hβ
  have hZ : meanTwoChildPartition μ μ (fun _ ↦ 0) N β = (2 : ℝ) ^ (-(N : ℝ)) * S₁ := by
    rw [meanTwoChildPartition_eq μ μ h0 hp1 h0 hp1 (fun _ ↦ 0) N hβ]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by simp
  have hnum : (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      (n : ℝ) * Real.exp (-β * 0) * meanCanonicalPartition μ n β *
        meanCanonicalPartition μ (N - n) β =
      ((N : ℝ) / 2) * meanTwoChildPartition μ μ (fun _ ↦ 0) N β := by
    have hs : ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * 0) * meanCanonicalPartition μ n β *
          meanCanonicalPartition μ (N - n) β = S₂ :=
      Finset.sum_congr rfl fun n _ ↦ by simp
    rw [hs, hS2, hZ]; ring
  rw [annealedExpectedNumInP_eq μ μ h0 hp1 h0 hp1 (fun _ ↦ 0) N hβ, hnum, mul_left_comm,
    inv_mul_cancel₀ hZpos.ne', mul_one]

/-- **Example 1 (`randomtree.tex:398–400`)**: for any `f : ℕ → ℝ`, the symmetric sum with
weight `N / 2 - n` vanishes identically, and for `1 ≤ N` the `n = 0` and `n = N` coefficients
and `f 0 * f N` terms cancel identically so `f N` drops out of the recurrence. -/
theorem random_quadratic_recurrence_iid_zero_vacuous (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n) = 0) ∧
      (1 ≤ N → ((N : ℝ) / 2 - 0) + ((N : ℝ) / 2 - (N : ℝ)) = 0 ∧
        ((N : ℝ) / 2 - 0) * f 0 * f N + ((N : ℝ) / 2 - (N : ℝ)) * f N * f 0 = 0 ∧
        ∑ n ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n) =
          ∑ n ∈ Finset.Ico 1 N, ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n)) := by
  have hrefl : ∑ n ∈ Finset.range (N + 1),
      ((N : ℝ) / 2 - ((N + 1 - 1 - n : ℕ) : ℝ)) * f (N + 1 - 1 - n) *
        f (N - (N + 1 - 1 - n)) =
      ∑ n ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n) :=
    Finset.sum_range_reflect (fun n ↦ ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n)) (N + 1)
  have hneg : ∑ n ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n) =
      -∑ n ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (n : ℝ)) * f n * f (N - n) := by
    conv_lhs => rw [← hrefl]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : N + 1 - 1 - n = N - n := by omega
    rw [hsub, Nat.sub_sub_self hle, Nat.cast_sub hle]; ring
  refine ⟨by linarith, fun hN ↦ ?_⟩
  have hbd : ((N : ℝ) / 2 - 0) * f 0 * f N + ((N : ℝ) / 2 - (N : ℝ)) * f N * f 0 = 0 := by ring
  refine ⟨by ring, hbd, ?_⟩
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_add]
  linarith [hbd]

end RandomQuadraticRecurrence

/-! ### 4. Example 2: Expectation of `quadratic_recursion` and L405 counterexample -/

section GluedExpectationAndExample2

/-- Random quenched expectation $\mathbb{E}_{\mathcal{U}}[N_{\mathcal{P}}]$ from the asymmetric
tree gluing of Section 5, totalized to `0` when either tree has a `0`-offspring vertex. -/
def randomGluedExpectedNumInP (N : ℕ) (β : ℝ) (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : ℝ := by
  classical
  exact if h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u) then
    expectedNumInP (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
      (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h.1)
      (ulamHarris_children_nonempty p.2 h.2) N β
  else 0

/-- Evaluation of `randomGluedExpectedNumInP` on strictly positive offspring configurations. -/
theorem randomGluedExpectedNumInP_of_pos (N : ℕ) (β : ℝ) {p : (List ℕ → ℕ) × (List ℕ → ℕ)}
    (h1 : ∀ u : List ℕ, 0 < p.1 u) (h2 : ∀ u : List ℕ, 0 < p.2 u) :
    randomGluedExpectedNumInP N β p =
      expectedNumInP (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
        (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h1)
        (ulamHarris_children_nonempty p.2 h2) N β := by
  rw [randomGluedExpectedNumInP, dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]

/-- Nonnegativity of `randomGluedExpectedNumInP` for all parameters. -/
theorem randomGluedExpectedNumInP_nonneg (N : ℕ) (β : ℝ) (p : (List ℕ → ℕ) × (List ℕ → ℕ)) :
    0 ≤ randomGluedExpectedNumInP N β p := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomGluedExpectedNumInP_of_pos N β h.1 h.2, expectedNumInP_def]
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · rw [randomGluedExpectedNumInP, dite_eq_right_of_eq_false (eq_false h)]

/-- Upper bound `randomGluedExpectedNumInP N β p ≤ N` for `0 ≤ β`. -/
theorem randomGluedExpectedNumInP_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (p : (List ℕ → ℕ) × (List ℕ → ℕ)) : randomGluedExpectedNumInP N β p ≤ (N : ℝ) := by
  classical
  by_cases h : (∀ u : List ℕ, 0 < p.1 u) ∧ (∀ u : List ℕ, 0 < p.2 u)
  · rw [randomGluedExpectedNumInP_of_pos N β h.1 h.2]
    let hT := isTree_aliveTreeGraph p.1; let hP := isTree_aliveTreeGraph p.2
    let hneT := ulamHarris_children_nonempty p.1 h.1
    let hneP := ulamHarris_children_nonempty p.2 h.2
    have hZpos := gluedCanonicalPartition_pos hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ
    have hmul : gluedCanonicalPartition hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N β *
          expectedNumInP hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N β ≤
        gluedCanonicalPartition hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N β * (N : ℝ) := by
      rw [expectedNumInP_mul_partition_eq hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ,
        gluedCanonicalPartition_eq hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hterm_nn : 0 ≤
          (((hT.childrenFinset (aliveRoot p.1) (aliveRoot p.1)).card : ℝ) + 1) ^ (-(N : ℝ)) *
            ((hT.childrenFinset (aliveRoot p.1) (aliveRoot p.1)).card : ℝ) ^ (N : ℝ) *
            ((hT.childrenFinset (aliveRoot p.1) (aliveRoot p.1)).card : ℝ) ^
              (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
            canonicalPartition hP (aliveRoot p.2) hneP n β *
            canonicalPartition hT (aliveRoot p.1) hneT (N - n) β := by
        have := canonicalPartition_nonneg hP (aliveRoot p.2) hneP n β
        have := canonicalPartition_nonneg hT (aliveRoot p.1) hneT (N - n) β
        positivity
      nlinarith
    exact le_of_mul_le_mul_left hmul hZpos
  · rw [randomGluedExpectedNumInP, dite_eq_right_of_eq_false (eq_false h)]; positivity

private lemma alive_root_childrenFinset_card (ω : List ℕ → ℕ) :
    ((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω) (aliveRoot ω)).card = ω [] := by
  rw [ulamHarris_childrenFinset_card, aliveRoot_coe]

private lemma measurable_root_fst :
    Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ (p.1 [] : ℝ)) :=
  (measurable_of_countable fun k : ℕ ↦ (k : ℝ)).comp ((measurable_pi_apply []).comp measurable_fst)

private lemma aestronglyMeasurable_gluedTerm (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (N n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      ((p.1 [] : ℝ) + 1) ^ (-(N : ℝ)) * (p.1 [] : ℝ) ^ (N : ℝ) *
        (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  (((((measurable_root_fst.add measurable_const).pow_const (-(N : ℝ))).mul
    (measurable_root_fst.pow_const (N : ℝ))).mul
    (measurable_root_fst.pow_const (-β * (n.choose 2 : ℝ) - (n : ℝ)))).aestronglyMeasurable.mul
    (aestronglyMeasurable_rcp_snd μT μP h0P hp1P n hβ)).mul
    (aestronglyMeasurable_rcp_fst μT μP h0T hp1T (N - n) hβ)

/-- `randomGluedExpectedNumInP N β` is `AEStronglyMeasurable` with respect to
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem aestronglyMeasurable_randomGluedExpectedNumInP (μT μP : Measure ℕ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (randomGluedExpectedNumInP N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) := by
  let term : ℕ → (List ℕ → ℕ) × (List ℕ → ℕ) → ℝ := fun n p ↦
    ((p.1 [] : ℝ) + 1) ^ (-(N : ℝ)) * (p.1 [] : ℝ) ^ (N : ℝ) *
      (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
      randomCanonicalPartition p.2 n β * randomCanonicalPartition p.1 (N - n) β
  let num : (List ℕ → ℕ) × (List ℕ → ℕ) → ℝ := fun p ↦
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * term n p
  let den : (List ℕ → ℕ) × (List ℕ → ℕ) → ℝ := fun p ↦ ∑ n ∈ Finset.range (N + 1), term n p
  have hnum : AEStronglyMeasurable num ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (aestronglyMeasurable_gluedTerm μT μP h0T hp1T h0P hp1P N n hβ).const_mul (n : ℝ)
  have hden : AEStronglyMeasurable den ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      aestronglyMeasurable_gluedTerm μT μP h0T hp1T h0P hp1P N n hβ
  refine (hnum.mul hden.aemeasurable.inv.aestronglyMeasurable).congr ?_
  filter_upwards [ae_pos_prod_gwTreeMeasure μT μP h0T h0P] with p ⟨h1, h2⟩
  let hT := isTree_aliveTreeGraph p.1; let hP := isTree_aliveTreeGraph p.2
  let hneT := ulamHarris_children_nonempty p.1 h1
  let hneP := ulamHarris_children_nonempty p.2 h2
  have hcard : ((hT.childrenFinset (aliveRoot p.1) (aliveRoot p.1)).card : ℝ) = (p.1 [] : ℝ) := by
    rw [alive_root_childrenFinset_card p.1]
  have hden_eq : den p = gluedCanonicalPartition hT hP (aliveRoot p.1) (aliveRoot p.2)
      hneT hneP N β := by
    dsimp only [den, term]
    rw [gluedCanonicalPartition_eq hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [hcard, randomCanonicalPartition_of_pos h2, randomCanonicalPartition_of_pos h1]
  have hnum_eq : num p = gluedCanonicalPartition hT hP (aliveRoot p.1) (aliveRoot p.2)
      hneT hneP N β * randomGluedExpectedNumInP N β p := by
    dsimp only [num, term]
    rw [randomGluedExpectedNumInP_of_pos N β h1 h2,
      expectedNumInP_mul_partition_eq hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [hcard, randomCanonicalPartition_of_pos h2, randomCanonicalPartition_of_pos h1]
  have hZpos := gluedCanonicalPartition_pos hT hP (aliveRoot p.1) (aliveRoot p.2) hneT hneP N hβ
  change num p * (den p)⁻¹ = randomGluedExpectedNumInP N β p
  rw [hnum_eq, hden_eq, ← div_eq_mul_inv, mul_div_cancel_left₀ _ hZpos.ne']

/-- `randomGluedExpectedNumInP N β` is integrable against
`(gwTreeMeasure μT).prod (gwTreeMeasure μP)`. -/
theorem integrable_randomGluedExpectedNumInP (μT μP : Measure ℕ) [IsProbabilityMeasure μT]
    [IsProbabilityMeasure μP] (h0T : μT {0} = 0) (hp1T : μT {1} ≠ 1)
    (h0P : μP {0} = 0) (hp1P : μP {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (randomGluedExpectedNumInP N β)
      ((gwTreeMeasure μT).prod (gwTreeMeasure μP)) :=
  Integrable.of_bound
    (aestronglyMeasurable_randomGluedExpectedNumInP μT μP h0T hp1T h0P hp1P N hβ) (N : ℝ)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (randomGluedExpectedNumInP_nonneg N β p)]
      exact randomGluedExpectedNumInP_le N hβ p)

/-- **Example 2 expectation identity (`randomtree.tex:409`)**: taking expectation of the
quenched `quadratic_recursion` over i.i.d. $(\mathcal{T}, \mathcal{P})$. -/
theorem expectation_glued_quadratic_recursion (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1), ∫ p,
      (randomGluedExpectedNumInP N β p - (n : ℝ)) *
        (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        randomCanonicalPartition p.1 (N - n) β * randomCanonicalPartition p.2 n β
      ∂((gwTreeMeasure μ).prod (gwTreeMeasure μ)) = 0 := by
  let P := (gwTreeMeasure μ).prod (gwTreeMeasure μ)
  let g : ℕ → (List ℕ → ℕ) × (List ℕ → ℕ) → ℝ := fun n p ↦
    (randomGluedExpectedNumInP N β p - (n : ℝ)) *
      (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
      randomCanonicalPartition p.1 (N - n) β * randomCanonicalPartition p.2 n β
  have hg_int : ∀ n ∈ Finset.range (N + 1), Integrable (g n) P := fun n hn ↦ by
    have hm_exp : AEStronglyMeasurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ))) P :=
      (measurable_root_fst.pow_const (-β * (n.choose 2 : ℝ) - (n : ℝ))).aestronglyMeasurable
    have hmE := aestronglyMeasurable_randomGluedExpectedNumInP μ μ h0 hp1 h0 hp1 N hβ
    refine Integrable.of_bound
      ((((hmE.sub aestronglyMeasurable_const).mul hm_exp).mul
        (aestronglyMeasurable_rcp_fst μ μ h0 hp1 (N - n) hβ)).mul
        (aestronglyMeasurable_rcp_snd μ μ h0 hp1 n hβ)) (N : ℝ) ?_
    filter_upwards [ae_pos_prod_gwTreeMeasure μ μ h0 h0] with p ⟨h1, _⟩
    have hn_le : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hdiff : |randomGluedExpectedNumInP N β p - (n : ℝ)| ≤ N := by
      have h0E := randomGluedExpectedNumInP_nonneg N β p
      have hEN := randomGluedExpectedNumInP_le N hβ p
      rw [abs_le]; constructor <;> linarith
    have hpow_nn : 0 ≤ (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpow_le : (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h1 [])
        (by have : 0 ≤ β * (n.choose 2 : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _); linarith)
    have hp1_le : randomCanonicalPartition p.1 (N - n) β ≤ 1 :=
      (randomCanonicalPartition_le_inv_factorial p.1 (N - n) hβ).trans
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (N - n)))
    have hp2_le : randomCanonicalPartition p.2 n β ≤ 1 :=
      (randomCanonicalPartition_le_inv_factorial p.2 n hβ).trans
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n))
    have hp1_nn := randomCanonicalPartition_nonneg p.1 (N - n) β
    have hp2_nn := randomCanonicalPartition_nonneg p.2 n β
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpow_nn, abs_of_nonneg hp1_nn,
      abs_of_nonneg hp2_nn]
    calc |randomGluedExpectedNumInP N β p - (n : ℝ)| *
            (p.1 [] : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
            randomCanonicalPartition p.1 (N - n) β * randomCanonicalPartition p.2 n β
        ≤ (N : ℝ) * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul hdiff hpow_le hpow_nn (Nat.cast_nonneg N))
            hp1_le hp1_nn (by positivity)) hp2_le hp2_nn (by positivity)
      _ = N := by ring
  have hae_zero : (fun p ↦ ∑ n ∈ Finset.range (N + 1), g n p) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [ae_pos_prod_gwTreeMeasure μ μ h0 h0] with p ⟨h1, h2⟩
    have hrec := quadratic_recursion (isTree_aliveTreeGraph p.1) (isTree_aliveTreeGraph p.2)
      (aliveRoot p.1) (aliveRoot p.2) (ulamHarris_children_nonempty p.1 h1)
      (ulamHarris_children_nonempty p.2 h2) N hβ
    rw [← hrec]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [g]
    rw [randomGluedExpectedNumInP_of_pos N β h1 h2, alive_root_childrenFinset_card p.1,
      randomCanonicalPartition_of_pos h1, randomCanonicalPartition_of_pos h2]
    ring
  change ∑ n ∈ Finset.range (N + 1), ∫ p, g n p ∂P = 0
  rw [← integral_finsetSum _ hg_int, integral_congr_ae hae_zero, integral_zero]

/-- **Counterexample confirming the negative remark in Example 2 (`randomtree.tex:402–412`)**:
for any offspring law `μ` with `μ {0} = 0`, `μ {1} ≠ 1`, and finite mean
$m = \sum_q q\,p_q$, one has $1 < m$, the conjectured L405 sum at $N = 1$ equals
$(1 - m) / (m + 1) \neq 0$, and setting $E_n = \binom{n}{2} \log m$ gives
$\mathbb{E}[N_{\mathcal{P}}] = 1 / 2 \neq 1 / (m + 1)$ at $N = 1$. -/
theorem erratum_remark405_counterexample (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (hint : Integrable (fun q : ℕ ↦ (q : ℝ)) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    let m : ℝ := ∑' q : ℕ, μ.real {q} * (q : ℝ)
    let E : ℕ → ℝ := fun n ↦ (n.choose 2 : ℝ) * Real.log m
    let lit405 := ∑ n ∈ Finset.range 2,
      ((1 : ℝ) / (m + 1) - (n : ℝ)) * m ^ (-β * (n.choose 2 : ℝ)) *
        meanCanonicalPartition μ n β * meanCanonicalPartition μ (1 - n) β
    1 < m ∧ lit405 = (1 - m) / (m + 1) ∧ lit405 ≠ 0 ∧
      annealedExpectedNumInP μ μ E 1 β = 1 / 2 ∧
      annealedExpectedNumInP μ μ E 1 β ≠ 1 / (m + 1) := by
  intro m E lit405
  have hm_int : m = ∫ q : ℕ, (q : ℝ) ∂μ := by
    simpa [m, smul_eq_mul] using (integral_countable hint).symm
  have h1m : 1 < m := by
    let f : ℕ → ℝ := fun q ↦ 1 + (Set.Ici (2 : ℕ)).indicator (fun _ ↦ (1 : ℝ)) q
    have hf_int : Integrable f μ :=
      (integrable_const 1).add ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
    have hae_ne0 : ∀ᵐ q : ℕ ∂μ, q ≠ 0 := by rw [ae_iff]; simpa using h0
    have hae_le : f ≤ᵐ[μ] fun q : ℕ ↦ (q : ℝ) := by
      filter_upwards [hae_ne0] with q hq0
      dsimp only [f]
      by_cases h2 : 2 ≤ q
      · rw [Set.indicator_of_mem h2]; norm_num; exact_mod_cast h2
      · rw [Set.indicator_of_notMem h2, add_zero]; exact_mod_cast Nat.pos_of_ne_zero hq0
    have hmono : ∫ q : ℕ, f q ∂μ ≤ m := hm_int ▸ integral_mono_ae hf_int hint hae_le
    have hf_eval : ∫ q : ℕ, f q ∂μ = 1 + μ.real (Set.Ici 2) := by
      rw [show f = fun q ↦ 1 + (Set.Ici (2 : ℕ)).indicator (fun _ ↦ (1 : ℝ)) q from rfl,
        integral_add (integrable_const 1) ((integrable_const (1 : ℝ)).indicator measurableSet_Ici),
        integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Ici,
        setIntegral_const, smul_eq_mul, mul_one]
    have hcompl : (Set.Ici (2 : ℕ))ᶜ = ({0, 1} : Set ℕ) := by
      ext q; simp only [Set.mem_compl_iff, Set.mem_Ici, not_le, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
    have h01 : μ ({0, 1} : Set ℕ) = μ {1} := by
      rw [show ({0, 1} : Set ℕ) = {0} ∪ {1} from rfl,
        measure_union (by simp) (measurableSet_singleton 1), h0, zero_add]
    have hp1_lt : μ.real {1} < 1 := by
      simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
        (lt_of_le_of_ne prob_le_one hp1)
    have hIci_pos : 0 < μ.real (Set.Ici 2) := by
      have hc := probReal_compl_eq_one_sub (μ := μ) (s := (Set.Ici (2 : ℕ))ᶜ)
        measurableSet_Ici.compl
      rw [compl_compl, hcompl] at hc
      simp_rw [Measure.real, h01] at hc
      change μ.real (Set.Ici 2) = 1 - μ.real {1} at hc
      linarith
    linarith
  have hm1_ne : m + 1 ≠ 0 := by linarith
  have hlit : lit405 = (1 - m) / (m + 1) := by
    dsimp only [lit405]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : Nat.choose 0 2 = 0 := by decide
    have hc1 : Nat.choose 1 2 = 0 := by decide
    simp only [hc0, hc1, Nat.sub_zero, Nat.sub_self, meanCanonicalPartition_zero μ h0,
      meanCanonicalPartition_one μ h0]
    norm_num; field_simp [hm1_ne]; ring
  have hlit_ne : lit405 ≠ 0 := by rw [hlit, div_ne_zero_iff]; exact ⟨by linarith, hm1_ne⟩
  have hE0 : E 0 = 0 := by simp [E]
  have hE1 : E 1 = 0 := by simp [E]
  have hZ1 : meanTwoChildPartition μ μ E 1 β = 1 := by
    rw [meanTwoChildPartition_eq μ μ h0 hp1 h0 hp1 E 1 hβ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hE0, hE1, meanCanonicalPartition_zero μ h0, meanCanonicalPartition_one μ h0]
    norm_num [Real.rpow_neg]
  have hA1 : annealedExpectedNumInP μ μ E 1 β = 1 / 2 := by
    rw [annealedExpectedNumInP_eq μ μ h0 hp1 h0 hp1 E 1 hβ, hZ1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hE1, meanCanonicalPartition_zero μ h0, meanCanonicalPartition_one μ h0]
    norm_num [Real.rpow_neg]
  have hA1_ne : annealedExpectedNumInP μ μ E 1 β ≠ 1 / (m + 1) := by
    rw [hA1]; intro heq
    have hcross : (1 : ℝ) * (m + 1) = 1 * 2 := (div_eq_div_iff (by norm_num) hm1_ne).mp heq
    linarith
  exact ⟨h1m, hlit, hlit_ne, hA1, hA1_ne⟩

/-- Concrete `Measure.dirac 2` specialization of `erratum_remark405_counterexample`. -/
theorem erratum_remark405_counterexample_dirac2 {β : ℝ} (hβ : 0 ≤ β) :
    let μ := Measure.dirac (2 : ℕ)
    let m : ℝ := ∑' q : ℕ, μ.real {q} * (q : ℝ)
    let E : ℕ → ℝ := fun n ↦ (n.choose 2 : ℝ) * Real.log m
    let lit405 := ∑ n ∈ Finset.range 2,
      ((1 : ℝ) / (m + 1) - (n : ℝ)) * m ^ (-β * (n.choose 2 : ℝ)) *
        meanCanonicalPartition μ n β * meanCanonicalPartition μ (1 - n) β
    m = 2 ∧ lit405 = -(1 / 3) ∧ lit405 ≠ 0 ∧
      annealedExpectedNumInP μ μ E 1 β = 1 / 2 ∧
      annealedExpectedNumInP μ μ E 1 β ≠ 1 / 3 := by
  intro μ m E lit405
  have h0 : μ {0} = 0 := by simp [μ, Measure.dirac_apply' _ (measurableSet_singleton 0)]
  have hp1 : μ {1} ≠ 1 := by simp [μ, Measure.dirac_apply' _ (measurableSet_singleton 1)]
  have hint : Integrable (fun q : ℕ ↦ (q : ℝ)) μ := integrable_dirac (by simp)
  have hm : m = 2 := by
    have hi := integral_countable hint
    dsimp only [m]; simp_rw [← smul_eq_mul]; rw [← hi]; simp [μ]
  have hm' : (∑' q : ℕ, μ.real {q} * (q : ℝ)) = 2 := hm
  obtain ⟨_, hlit, hlit_ne, hA1, hA1_ne⟩ := erratum_remark405_counterexample μ h0 hp1 hint hβ
  dsimp only [m, E, lit405] at hlit hA1 hA1_ne ⊢
  refine ⟨hm, ?_, hlit_ne, hA1, ?_⟩
  · rw [hlit, hm']; norm_num
  · simpa [hm', show (2 : ℝ) + 1 = 3 by norm_num] using hA1_ne

end GluedExpectationAndExample2

end Papers.arxiv_2407_06433
