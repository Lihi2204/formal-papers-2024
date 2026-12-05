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
# Fixation Probability for Two Individuals on Directed Weighted Graphs

This module formalizes Section 4.1 ($n = 2$) of Peter Keller and Mert Ugurlu,
*Fixation probability in Moran-like Processes on graphs* (`arXiv:2403.12598v1`), in Lean with
standard axioms:

1. **Two-individual carriers and population structure**:
   the four binary configurations `twoConfig00`, `twoConfig01`, `twoConfig10`, `twoConfig11` on
   `Fin 2` with exhaustiveness (`twoConfig_eq_or`) and single-mutant slice decomposition
   (`configSlice_two_one`); the general $2 \times 2$ weight matrix `twoWeightMatrix w₁ w₂` with
   row-stochasticity, irreducibility on $(0, 1]^2$, isothermal characterization $w_1 = w_2$, and
   unique stationary selection policy; the selection policy `twoPolicy m`; and the single-mutant
   initial measure `twoInitMeasure a ha`.
2. **Exact $4 \times 4$ microscopic transition matrix**:
   explicit evaluation of all sixteen entries of
   `micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r` across `{twoConfig00, twoConfig01,
   twoConfig10, twoConfig11}`.
3. **Almost-sure absorption and exact fixation probability surface**:
   almost-sure finiteness of `absorptionTime` (`ae_absorptionTime_lt_top_twoWeightMatrix`),
   complementarity `fixationProbFrom + twoExtinctionProbFrom = 1` across all states, closed-form
   point-started fixation probabilities from `twoConfig01` and `twoConfig10` valid for all
   $m \in [0, 1]$ (including $m = 0$ and $m = 1$), and the two-individual fixation probability
   formula (`fixationProb_twoWeightMatrix_eq`).
4. **Stationary and non-stationary Moran fixation**:
   complete necessary and sufficient characterization of Moran fixation
   (`fixationProb_twoWeightMatrix_eq_moranFixationProb_iff`), the stationary policy branch
   (`fixationProb_twoWeightMatrix_of_stationary`), the neutral midpoint branch $r = 1, a = 1 / 2$
   (`fixationProb_twoWeightMatrix_neutral_half`), the non-stationary policy parameter
   `twoNonStationaryPolicyParam` for $r \ne 1$ (`fixationProb_twoNonStationaryPolicyParam`) with a
   concrete non-stationary Moran-fixation witness, and a counterexample to the unguarded $r = 1$
   denominator (`twoNonStationaryDenom_eq_zero_counterexample`).
5. **Fixation-to-Moran ratio and parameter symmetries**:
   the normalized fixation ratio `twoFixationRatio`, vertex-relabelling symmetry
   `(m, a, c, r) ↦ (1 - m, 1 - a, 1 / c, r)` (`twoFixationRatio_swap_vertices`), mutant-wildtype
   fitness-inversion duality `r * F(m, a | c, r) + F(m, 1 - a | c, 1 / r) = r + 1`
   (`twoFixationRatio_inv_fitness_duality`), invariance of the Moran-fixation locus `F = 1` under
   both transformations, and concrete counterexamples to the two printed global symmetry identities
   (`twoFixationRatio_ne_inv_fitness_printed`, `twoFixationRatio_ne_inv_ratio_printed`).

## Main declarations

* Two-individual carriers: `twoConfig00`, `twoConfig01`, `twoConfig10`, `twoConfig11`,
  `twoConfig_eq_or`, `configSlice_two_one`, `twoWeightMatrix`,
  `twoWeightMatrix_mem_rowStochastic`, `isIrreducible_twoWeightMatrix`,
  `isIsothermal_twoWeightMatrix_iff`, `stationaryPolicy_twoWeightMatrix`, `twoPolicy`,
  `isProbDist_twoPolicy`, `twoPolicy_vecMul_twoWeightMatrix_iff`, `twoInitMeasure`.
* Transition matrix & absorption: `micSMPMatrix_twoConfig01_twoConfig00`,
  `micSMPMatrix_twoConfig01_twoConfig01`, `micSMPMatrix_twoConfig01_twoConfig11`,
  `micSMPMatrix_twoConfig10_twoConfig00`, `micSMPMatrix_twoConfig10_twoConfig10`,
  `micSMPMatrix_twoConfig10_twoConfig11`, `ae_absorptionTime_lt_top_twoWeightMatrix`,
  `twoExtinctionProbFrom`, `fixationProbFrom_add_twoExtinctionProbFrom`,
  `fixationProbFrom_twoConfig01`, `fixationProbFrom_twoConfig10`,
  `fixationProb_twoWeightMatrix_eq`.
* Moran fixation & non-stationary family: `twoNonStationaryPolicyParam`,
  `fixationProb_twoWeightMatrix_eq_moranFixationProb_iff`,
  `fixationProb_twoWeightMatrix_of_stationary`, `fixationProb_twoWeightMatrix_neutral_half`,
  `twoNonStationaryDenom_ne_zero`, `twoNonStationaryPolicyParam_mem_Icc`,
  `fixationProb_twoNonStationaryPolicyParam`, `exists_nonStationary_moranFixation_two`,
  `twoNonStationaryDenom_eq_zero_counterexample`.
* Fixation ratio & symmetries: `twoFixationRatio`, `twoFixationRatio_eq`, `twoOneSub_mem_Icc`,
  `twoFixationRatio_swap_vertices`, `fixationProb_twoWeightMatrix_add_inv_fitness_compl`,
  `twoFixationRatio_inv_fitness_duality`, `twoFixationRatio_eq_one_iff_inv_fitness`,
  `twoFixationRatio_eq_one_iff_swap_vertices`, `twoFixationRatio_ne_inv_fitness_printed`,
  `twoFixationRatio_ne_inv_ratio_printed`.

## Source correspondence

* `article.tex`, Section 4.1:
  two-vertex weight matrix, configurations, selection policy, and initial distribution.
* `article.tex`, Section 4.1:
  $4 \times 4$ transition matrix of the two-individual microscopic spatial Moran process.
* `article.tex`, Section 4.1: closed-form fixation probability surface and stationary /
  non-stationary parameter families yielding Moran fixation.
* `article.tex`, Section 4.1: normalized fixation ratio $F(m, a \mid c, r)$, parameter
  symmetries, and
  Moran-fixation isolines $F = 1$.

## Formalization Notes

* In `arXiv:2403.12598v1`, Section 4.1, Proposition 4.1 (`\label{prop:moranfixation}`,
  `article.tex` lines 826–830), the non-stationary policy parameter
  $m = (a(r + 1) - r) / (a(r + 1)(1 - c) + c - r)$ on
  $a \in [\min(1, r)/(r + 1), \max(1, r)/(r + 1)]$ is guarded only by $\neg(c = 1 \wedge r = 1)$.
  When $r = 1$ and $c \ne 1$ (for instance $w_1 = 1, w_2 = 1 / 2, c = 2$), the admissible interval
  collapses to $\{1 / 2\}$, at which both numerator and denominator vanish simultaneously
  (`twoNonStationaryDenom_eq_zero_counterexample`), while Moran fixation holds for every
  $m \in [0, 1]$ (`fixationProb_twoWeightMatrix_neutral_half`). Under $r \ne 1$, the denominator is
  strictly nonzero across the entire interval for all $c > 0$ (`twoNonStationaryDenom_ne_zero`) and
  the formula yields a valid policy parameter in $[0, 1]$ achieving Moran fixation
  (`fixationProb_twoNonStationaryPolicyParam`).
* In `arXiv:2403.12598v1`, Section 4.1, Corollary 4.1 (`\label{cor:Fsym}`, `article.tex`
  lines 904–906), the two printed identities $F(m, a \mid c, r) = F(m, 1 - a \mid c, 1 / r)$ and
  $F(m, a \mid c, r) = F(1 - m, a \mid 1 / c, r)$ do not hold in general: at
  $(w_1, w_2, m, r, a) = (1, 1 / 2, 1 / 4, 2, 1 / 5)$ one has $F(1 / 4, 1 / 5 \mid 2, 2) = 51 / 56$
  whereas $F(1 / 4, 4 / 5 \mid 2, 1 / 2) = 33 / 28$ (`twoFixationRatio_ne_inv_fitness_printed`) and
  $F(3 / 4, 1 / 5 \mid 1 / 2, 2) = 15 / 14$ (`twoFixationRatio_ne_inv_ratio_printed`). Under
  mutant-wildtype fitness inversion $(r, a) \mapsto (1 / r, 1 - a)$ the fixation probabilities sum
  to $1$, giving the affine duality $r\,F(m, a \mid c, r) + F(m, 1 - a \mid c, 1 / r) = r + 1$
  (`twoFixationRatio_inv_fitness_duality`); under vertex relabelling one must also replace $a$ by
  $1 - a$, giving $F(m, a \mid c, r) = F(1 - m, 1 - a \mid 1 / c, r)$
  (`twoFixationRatio_swap_vertices`). Both transformations preserve the Moran-fixation isoline
  $F = 1$ (`twoFixationRatio_eq_one_iff_inv_fitness`, `twoFixationRatio_eq_one_iff_swap_vertices`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2403_12598

/-! ### Part 1: Two-Individual Configurations, Weight Matrix, Policy, and Initial Law -/

section TwoIndividualCarriers

/-- All-wildtype configuration $(0, 0)$ on `Fin 2`. -/
def twoConfig00 : Fin 2 → Bool := allWildtype (Fin 2)
lemma twoConfig00_def : twoConfig00 = allWildtype (Fin 2) := rfl

/-- Configuration $(0, 1)$ on `Fin 2` with wildtype at vertex $0$ and mutant at vertex $1$. -/
def twoConfig01 : Fin 2 → Bool := ![false, true]
lemma twoConfig01_def : twoConfig01 = ![false, true] := rfl

/-- Configuration $(1, 0)$ on `Fin 2` with mutant at vertex $0$ and wildtype at vertex $1$. -/
def twoConfig10 : Fin 2 → Bool := ![true, false]
lemma twoConfig10_def : twoConfig10 = ![true, false] := rfl

/-- All-mutant configuration $(1, 1)$ on `Fin 2`. -/
def twoConfig11 : Fin 2 → Bool := allMutant (Fin 2)
lemma twoConfig11_def : twoConfig11 = allMutant (Fin 2) := rfl

@[simp, grind =] lemma twoConfig00_apply (v : Fin 2) : twoConfig00 v = false := by
  rw [twoConfig00_def, allWildtype_apply]
@[simp, grind =] lemma twoConfig01_zero : twoConfig01 0 = false := rfl
@[simp, grind =] lemma twoConfig01_one : twoConfig01 1 = true := rfl
@[simp, grind =] lemma twoConfig10_zero : twoConfig10 0 = true := rfl
@[simp, grind =] lemma twoConfig10_one : twoConfig10 1 = false := rfl
@[simp, grind =] lemma twoConfig11_apply (v : Fin 2) : twoConfig11 v = true := by
  rw [twoConfig11_def, allMutant_apply]

lemma twoConfig00_ne_twoConfig01 : twoConfig00 ≠ twoConfig01 := fun h ↦ by
  have := congrFun h 1; simp at this
lemma twoConfig00_ne_twoConfig10 : twoConfig00 ≠ twoConfig10 := fun h ↦ by
  have := congrFun h 0; simp at this
lemma twoConfig00_ne_twoConfig11 : twoConfig00 ≠ twoConfig11 := fun h ↦ by
  have := congrFun h 0; simp at this
lemma twoConfig01_ne_twoConfig10 : twoConfig01 ≠ twoConfig10 := fun h ↦ by
  have := congrFun h 0; simp at this
lemma twoConfig01_ne_twoConfig11 : twoConfig01 ≠ twoConfig11 := fun h ↦ by
  have := congrFun h 0; simp at this
lemma twoConfig10_ne_twoConfig11 : twoConfig10 ≠ twoConfig11 := fun h ↦ by
  have := congrFun h 1; simp at this

@[simp, grind =] lemma mutantCount_twoConfig00 : mutantCount twoConfig00 = 0 := by
  rw [twoConfig00_def, mutantCount_allWildtype]

@[simp, grind =] lemma mutantCount_twoConfig01 : mutantCount twoConfig01 = 1 := by
  have h := sum_configVec twoConfig01
  rw [Fin.sum_univ_two] at h
  simp only [configVec_apply, twoConfig01_zero, twoConfig01_one, Bool.false_eq_true, ↓reduceIte,
    zero_add] at h
  exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_twoConfig10 : mutantCount twoConfig10 = 1 := by
  have h := sum_configVec twoConfig10
  rw [Fin.sum_univ_two] at h
  simp only [configVec_apply, twoConfig10_zero, twoConfig10_one, Bool.false_eq_true, ↓reduceIte,
    add_zero] at h
  exact_mod_cast h.symm

@[simp, grind =] lemma mutantCount_twoConfig11 : mutantCount twoConfig11 = 2 := by
  rw [twoConfig11_def, mutantCount_allMutant]; simp

/-- Every binary configuration on `Fin 2` is one of `twoConfig00`, `twoConfig01`, `twoConfig10`, or
`twoConfig11`. -/
theorem twoConfig_eq_or (x : Fin 2 → Bool) :
    x = twoConfig00 ∨ x = twoConfig01 ∨ x = twoConfig10 ∨ x = twoConfig11 := by
  cases hx0 : x 0 <;> cases hx1 : x 1
  · left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]

private lemma univ_twoConfig :
    (Finset.univ : Finset (Fin 2 → Bool)) =
      {twoConfig00, twoConfig01, twoConfig10, twoConfig11} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact twoConfig_eq_or x

private lemma sum_twoConfig {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ x : Fin 2 → Bool, f x) =
      f twoConfig00 + f twoConfig01 + f twoConfig10 + f twoConfig11 := by
  rw [univ_twoConfig,
    Finset.sum_insert (by simp [twoConfig00_ne_twoConfig01, twoConfig00_ne_twoConfig10,
      twoConfig00_ne_twoConfig11]),
    Finset.sum_insert (by simp [twoConfig01_ne_twoConfig10, twoConfig01_ne_twoConfig11]),
    Finset.sum_insert (by simp [twoConfig10_ne_twoConfig11]),
    Finset.sum_singleton, add_assoc, add_assoc]

/-- On `Fin 2`, the single-mutant slice `configSlice (Fin 2) 1` consists precisely of
`twoConfig01` and `twoConfig10`. -/
theorem configSlice_two_one : configSlice (Fin 2) 1 = {twoConfig01, twoConfig10} := by
  ext x
  rw [mem_configSlice_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases twoConfig_eq_or x with rfl | rfl | rfl | rfl <;>
    simp [twoConfig00_ne_twoConfig01, twoConfig00_ne_twoConfig10,
      twoConfig01_ne_twoConfig11.symm, twoConfig10_ne_twoConfig11.symm]

/-- General $2 \times 2$ directed graph weight matrix
$\begin{pmatrix} 1 - w_1 & w_1 \\ w_2 & 1 - w_2 \end{pmatrix}$ on `Fin 2`. -/
def twoWeightMatrix (w₁ w₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - w₁, w₁], ![w₂, 1 - w₂]]
lemma twoWeightMatrix_def (w₁ w₂ : ℝ) :
    twoWeightMatrix w₁ w₂ = Matrix.of ![![1 - w₁, w₁], ![w₂, 1 - w₂]] := rfl

@[simp, grind =] lemma twoWeightMatrix_zero_zero (w₁ w₂ : ℝ) :
    twoWeightMatrix w₁ w₂ 0 0 = 1 - w₁ := rfl
@[simp, grind =] lemma twoWeightMatrix_zero_one (w₁ w₂ : ℝ) :
    twoWeightMatrix w₁ w₂ 0 1 = w₁ := rfl
@[simp, grind =] lemma twoWeightMatrix_one_zero (w₁ w₂ : ℝ) :
    twoWeightMatrix w₁ w₂ 1 0 = w₂ := rfl
@[simp, grind =] lemma twoWeightMatrix_one_one (w₁ w₂ : ℝ) :
    twoWeightMatrix w₁ w₂ 1 1 = 1 - w₂ := rfl

/-- For $w_1, w_2 \in [0, 1]$, `twoWeightMatrix w₁ w₂` is row-stochastic. -/
theorem twoWeightMatrix_mem_rowStochastic {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) : twoWeightMatrix w₁ w₂ ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  · fin_cases i <;> simp [Fin.sum_univ_two]

/-- For $w_1, w_2 \in (0, 1]$, `twoWeightMatrix w₁ w₂` is irreducible. -/
theorem isIrreducible_twoWeightMatrix {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) : (twoWeightMatrix w₁ w₂).IsIrreducible := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  · let : Quiver (Fin 2) := Matrix.toQuiver (twoWeightMatrix w₁ w₂)
    have he01 : (0 : Fin 2) ⟶ 1 := PLift.up (by simpa using hw₁.1)
    have he10 : (1 : Fin 2) ⟶ 0 := PLift.up (by simpa using hw₂.1)
    fin_cases i <;> fin_cases j
    · exact ⟨(Quiver.Path.nil.cons he01).cons he10, by simp⟩
    · exact ⟨Quiver.Path.nil.cons he01, by simp⟩
    · exact ⟨Quiver.Path.nil.cons he10, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons he10).cons he01, by simp⟩

/-- The $2 \times 2$ weight matrix `twoWeightMatrix w₁ w₂` is isothermal if and only if
$w_1 = w_2$. -/
@[grind =] theorem isIsothermal_twoWeightMatrix_iff (w₁ w₂ : ℝ) :
    IsIsothermal (twoWeightMatrix w₁ w₂) ↔ w₁ = w₂ := by
  rw [isIsothermal_iff, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, twoWeightMatrix_zero_zero, twoWeightMatrix_zero_one,
    twoWeightMatrix_one_zero, twoWeightMatrix_one_one]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Unique stationary selection policy of `twoWeightMatrix w₁ w₂` in ratio form
$\bigl(\frac{1}{c + 1}, \frac{c}{c + 1}\bigr)$ with $c = w_1 / w_2$ for $w_1, w_2 \in (0, 1]$. -/
theorem stationaryPolicy_twoWeightMatrix {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) :
    stationaryPolicy (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isIrreducible_twoWeightMatrix hw₁ hw₂) =
      ![1 / (w₁ / w₂ + 1), (w₁ / w₂) / (w₁ / w₂ + 1)] := by
  have hc1 : w₁ / w₂ + 1 ≠ 0 := by have := div_pos hw₁.1 hw₂.1; linarith
  symm
  refine eq_stationaryPolicy_of_vecMul _ _ ?_ ?_
  · ext i
    fin_cases i <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hw₂.1.ne', hc1] <;> ring
  · simp [dotProduct, Fin.sum_univ_two]
    field_simp [hc1]; ring

/-- Unique stationary selection policy of `twoWeightMatrix w₁ w₂` in normalized weight form
$\bigl(\frac{w_2}{w_1 + w_2}, \frac{w_1}{w_1 + w_2}\bigr)$ for $w_1, w_2 \in (0, 1]$. -/
theorem stationaryPolicy_twoWeightMatrix_eq_div_add {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) :
    stationaryPolicy (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isIrreducible_twoWeightMatrix hw₁ hw₂) = ![w₂ / (w₁ + w₂), w₁ / (w₁ + w₂)] := by
  have hsum : w₁ + w₂ ≠ 0 := by linarith [hw₁.1, hw₂.1]
  rw [stationaryPolicy_twoWeightMatrix hw₁ hw₂]
  ext i
  fin_cases i <;> simp <;> field_simp [hw₂.1.ne', hsum]

/-- Two-individual selection policy $\mu = (m, 1 - m)$ on `Fin 2`. -/
def twoPolicy (m : ℝ) : Fin 2 → ℝ := ![m, 1 - m]
lemma twoPolicy_def (m : ℝ) : twoPolicy m = ![m, 1 - m] := rfl

@[simp, grind =] lemma twoPolicy_zero (m : ℝ) : twoPolicy m 0 = m := rfl
@[simp, grind =] lemma twoPolicy_one (m : ℝ) : twoPolicy m 1 = 1 - m := rfl

/-- For $m \in [0, 1]$, `twoPolicy m` is a probability distribution on `Fin 2`. -/
theorem isProbDist_twoPolicy {m : ℝ} (hm : m ∈ Set.Icc 0 1) : IsProbDist (twoPolicy m) := by
  rw [isProbDist_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  exact ⟨⟨hm.1, sub_nonneg.mpr hm.2⟩, by simp⟩

/-- Left-invariance of `twoPolicy m` with respect to `twoWeightMatrix w₁ w₂` is equivalent to the
detailed-balance relation $m w_1 = (1 - m) w_2$. -/
theorem twoPolicy_vecMul_twoWeightMatrix_iff_mul_eq (w₁ w₂ m : ℝ) :
    twoPolicy m ᵥ* twoWeightMatrix w₁ w₂ = twoPolicy m ↔ m * w₁ = (1 - m) * w₂ := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoPolicy_zero, twoPolicy_one,
    twoWeightMatrix_zero_zero, twoWeightMatrix_one_zero, twoWeightMatrix_zero_one,
    twoWeightMatrix_one_one]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- For $w_1 > 0$ and $w_2 > 0$, `twoPolicy m` is stationary for `twoWeightMatrix w₁ w₂` if and
only if $m = 1 / (w_1 / w_2 + 1)$. -/
theorem twoPolicy_vecMul_twoWeightMatrix_iff {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (m : ℝ) :
    twoPolicy m ᵥ* twoWeightMatrix w₁ w₂ = twoPolicy m ↔ m = 1 / (w₁ / w₂ + 1) := by
  have hsum : 0 < w₁ + w₂ := add_pos hw₁ hw₂
  have hc1 : w₁ / w₂ + 1 ≠ 0 := by have := div_pos hw₁ hw₂; linarith
  have hdiv : 1 / (w₁ / w₂ + 1) = w₂ / (w₁ + w₂) := by field_simp [hw₂.ne', hsum.ne', hc1]
  rw [twoPolicy_vecMul_twoWeightMatrix_iff_mul_eq, hdiv, eq_div_iff hsum.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Initial probability measure $\alpha = a\,\delta_{(0, 1)} + (1 - a)\,\delta_{(1, 0)}$ supported
on the single-mutant slice of `Fin 2 → Bool` for $a \in [0, 1]$. -/
noncomputable def twoInitMeasure (a : ℝ) (ha : a ∈ Set.Icc 0 1) : Measure (Fin 2 → Bool) :=
  ENNReal.ofNNReal ⟨a, (Set.mem_Icc.mp ha).1⟩ • Measure.dirac twoConfig01 +
    ENNReal.ofNNReal ⟨1 - a, sub_nonneg.mpr (Set.mem_Icc.mp ha).2⟩ • Measure.dirac twoConfig10

lemma twoInitMeasure_def (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    twoInitMeasure a ha =
      ENNReal.ofNNReal ⟨a, (Set.mem_Icc.mp ha).1⟩ • Measure.dirac twoConfig01 +
        ENNReal.ofNNReal ⟨1 - a, sub_nonneg.mpr (Set.mem_Icc.mp ha).2⟩ •
          Measure.dirac twoConfig10 := rfl

/-- `ENNReal.ofReal` representation of `twoInitMeasure a ha`. -/
theorem twoInitMeasure_eq_ofReal (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    twoInitMeasure a ha =
      ENNReal.ofReal a • Measure.dirac twoConfig01 +
        ENNReal.ofReal (1 - a) • Measure.dirac twoConfig10 := by
  rw [twoInitMeasure_def, ENNReal.ofReal_eq_coe_nnreal (Set.mem_Icc.mp ha).1,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (Set.mem_Icc.mp ha).2)]
  rfl

instance instIsProbabilityMeasureTwoInitMeasure (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (twoInitMeasure a ha) := by
  refine ⟨?_⟩
  rw [twoInitMeasure_eq_ofReal]
  simp [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2)]

/-- Real singleton mass of `twoInitMeasure a ha` at `twoConfig01` equals $a$. -/
@[simp, grind =] theorem twoInitMeasure_real_twoConfig01 (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (twoInitMeasure a ha).real {twoConfig01} = a := by
  rw [Measure.real_def, twoInitMeasure_eq_ofReal]
  simp [twoConfig01_ne_twoConfig10, ENNReal.toReal_ofReal ha.1]

/-- Real singleton mass of `twoInitMeasure a ha` at `twoConfig10` equals $1 - a$. -/
@[simp, grind =] theorem twoInitMeasure_real_twoConfig10 (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (twoInitMeasure a ha).real {twoConfig10} = 1 - a := by
  rw [Measure.real_def, twoInitMeasure_eq_ofReal]
  simp [twoConfig01_ne_twoConfig10.symm, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- `twoInitMeasure a ha` assigns zero measure outside the single-mutant slice
`configSlice (Fin 2) 1`. -/
@[simp, grind =] theorem twoInitMeasure_compl_configSlice_one (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    twoInitMeasure a ha (configSlice (Fin 2) 1)ᶜ = 0 := by
  rw [configSlice_two_one, twoInitMeasure_eq_ofReal]; simp

end TwoIndividualCarriers

/-! ### Part 2: Explicit $4 \times 4$ Transition Matrix -/

section TransitionMatrix

private lemma mutantMass_twoPolicy_twoConfig00 (m : ℝ) :
    mutantMass (twoPolicy m) twoConfig00 = 0 := by
  rw [twoConfig00_def, mutantMass_allWildtype]

private lemma mutantMass_twoPolicy_twoConfig01 (m : ℝ) :
    mutantMass (twoPolicy m) twoConfig01 = 1 - m := by
  rw [mutantMass_eq_sum, Fin.sum_univ_two]; simp

private lemma mutantMass_twoPolicy_twoConfig10 (m : ℝ) :
    mutantMass (twoPolicy m) twoConfig10 = m := by
  rw [mutantMass_eq_sum, Fin.sum_univ_two]; simp

private lemma mutantMass_twoPolicy_twoConfig11 (m : ℝ) :
    mutantMass (twoPolicy m) twoConfig11 = 1 := by
  rw [twoConfig11_def, mutantMass_allMutant, Fin.sum_univ_two]; simp

private lemma update_twoConfig00 (v' : Fin 2) :
    Function.update twoConfig00 v' false = twoConfig00 := by
  ext i; fin_cases v' <;> fin_cases i <;> rfl

private lemma update_twoConfig11 (v' : Fin 2) :
    Function.update twoConfig11 v' true = twoConfig11 := by
  ext i; fin_cases v' <;> fin_cases i <;> rfl

private lemma update_twoConfig01_0_f : Function.update twoConfig01 0 false = twoConfig01 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig01_1_f : Function.update twoConfig01 1 false = twoConfig00 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig01_0_t : Function.update twoConfig01 0 true = twoConfig11 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig01_1_t : Function.update twoConfig01 1 true = twoConfig01 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig10_0_t : Function.update twoConfig10 0 true = twoConfig10 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig10_1_t : Function.update twoConfig10 1 true = twoConfig11 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig10_0_f : Function.update twoConfig10 0 false = twoConfig00 := by
  ext i; fin_cases i <;> rfl
private lemma update_twoConfig10_1_f : Function.update twoConfig10 1 false = twoConfig10 := by
  ext i; fin_cases i <;> rfl

/-- Self-transition probability $1$ at the absorbing wildtype state `twoConfig00`. -/
@[grind =] theorem micSMPMatrix_twoConfig00_twoConfig00 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig00 twoConfig00 = 1 := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig00_apply, update_twoConfig00, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig00, mul_zero, add_zero, div_one, Bool.false_eq_true,
    twoPolicy_zero, twoPolicy_one, twoWeightMatrix_zero_zero, twoWeightMatrix_zero_one,
    twoWeightMatrix_one_zero, twoWeightMatrix_one_one]
  ring

/-- Zero transition probability from `twoConfig00` to `twoConfig01`. -/
@[grind =] theorem micSMPMatrix_twoConfig00_twoConfig01 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig00 twoConfig01 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig00, twoConfig00_ne_twoConfig01]

/-- Zero transition probability from `twoConfig00` to `twoConfig10`. -/
@[grind =] theorem micSMPMatrix_twoConfig00_twoConfig10 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig00 twoConfig10 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig00, twoConfig00_ne_twoConfig10]

/-- Zero transition probability from `twoConfig00` to `twoConfig11`. -/
@[grind =] theorem micSMPMatrix_twoConfig00_twoConfig11 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig00 twoConfig11 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig00, twoConfig00_ne_twoConfig11]

/-- Transition probability $\frac{m w_1}{1 + (r - 1)(1 - m)}$ from `twoConfig01` to `twoConfig00`.
-/
@[grind =] theorem micSMPMatrix_twoConfig01_twoConfig00 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig01 twoConfig00 =
      (m * w₁) / (1 + (r - 1) * (1 - m)) := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig01_zero, twoConfig01_one, update_twoConfig01_0_f, update_twoConfig01_1_f,
    update_twoConfig01_0_t, update_twoConfig01_1_t, twoConfig00_ne_twoConfig01.symm,
    twoConfig00_ne_twoConfig11.symm, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig01, Bool.false_eq_true, twoPolicy_zero, twoWeightMatrix_zero_one]
  ring

/-- Self-loop probability $1 - \frac{m w_1 + r(1 - m) w_2}{1 + (r - 1)(1 - m)}$ at `twoConfig01`
for $m \in [0, 1]$ and $0 < r$. -/
theorem micSMPMatrix_twoConfig01_twoConfig01 (w₁ w₂ : ℝ) {m r : ℝ} (hm : m ∈ Set.Icc 0 1)
    (hr : 0 < r) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig01 twoConfig01 =
      1 - (m * w₁ + r * (1 - m) * w₂) / (1 + (r - 1) * (1 - m)) := by
  have hpos := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig01
  rw [mutantMass_twoPolicy_twoConfig01] at hpos
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig01_zero, twoConfig01_one, update_twoConfig01_0_f, update_twoConfig01_1_f,
    update_twoConfig01_0_t, update_twoConfig01_1_t, twoConfig00_ne_twoConfig01,
    twoConfig01_ne_twoConfig11.symm, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig01, Bool.false_eq_true, twoPolicy_zero, twoPolicy_one,
    twoWeightMatrix_zero_zero, twoWeightMatrix_one_one, add_zero, zero_add]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff hpos.ne']
  ring

/-- Zero transition probability between the two single-mutant states `twoConfig01` and
`twoConfig10`. -/
@[grind =] theorem micSMPMatrix_twoConfig01_twoConfig10 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig01 twoConfig10 = 0 := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [twoConfig01_zero, twoConfig01_one, update_twoConfig01_0_f, update_twoConfig01_1_f,
    update_twoConfig01_0_t, update_twoConfig01_1_t, twoConfig01_ne_twoConfig10,
    twoConfig00_ne_twoConfig10, twoConfig10_ne_twoConfig11.symm]

/-- Transition probability $\frac{r(1 - m) w_2}{1 + (r - 1)(1 - m)}$ from `twoConfig01` to
`twoConfig11`. -/
@[grind =] theorem micSMPMatrix_twoConfig01_twoConfig11 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig01 twoConfig11 =
      (r * (1 - m) * w₂) / (1 + (r - 1) * (1 - m)) := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig01_zero, twoConfig01_one, update_twoConfig01_0_f, update_twoConfig01_1_f,
    update_twoConfig01_0_t, update_twoConfig01_1_t, twoConfig01_ne_twoConfig11,
    twoConfig00_ne_twoConfig11, ↓reduceIte, procreationProb_apply, mutantMass_twoPolicy_twoConfig01,
    twoPolicy_one, twoWeightMatrix_one_zero]
  ring

/-- Transition probability $\frac{(1 - m) w_2}{1 + (r - 1) m}$ from `twoConfig10` to `twoConfig00`.
-/
@[grind =] theorem micSMPMatrix_twoConfig10_twoConfig00 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig10 twoConfig00 =
      ((1 - m) * w₂) / (1 + (r - 1) * m) := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig10_zero, twoConfig10_one, update_twoConfig10_0_t, update_twoConfig10_1_t,
    update_twoConfig10_0_f, update_twoConfig10_1_f, twoConfig00_ne_twoConfig10.symm,
    twoConfig00_ne_twoConfig11.symm, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig10, Bool.false_eq_true, twoPolicy_one, twoWeightMatrix_one_zero]
  ring

/-- Zero transition probability between the two single-mutant states `twoConfig10` and
`twoConfig01`. -/
@[grind =] theorem micSMPMatrix_twoConfig10_twoConfig01 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig10 twoConfig01 = 0 := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [twoConfig10_zero, twoConfig10_one, update_twoConfig10_0_t, update_twoConfig10_1_t,
    update_twoConfig10_0_f, update_twoConfig10_1_f, twoConfig01_ne_twoConfig10.symm,
    twoConfig00_ne_twoConfig01, twoConfig01_ne_twoConfig11.symm]

/-- Self-loop probability $1 - \frac{(1 - m) w_2 + r m w_1}{1 + (r - 1) m}$ at `twoConfig10` for
$m \in [0, 1]$ and $0 < r$. -/
theorem micSMPMatrix_twoConfig10_twoConfig10 (w₁ w₂ : ℝ) {m r : ℝ} (hm : m ∈ Set.Icc 0 1)
    (hr : 0 < r) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig10 twoConfig10 =
      1 - ((1 - m) * w₂ + r * m * w₁) / (1 + (r - 1) * m) := by
  have hpos := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig10
  rw [mutantMass_twoPolicy_twoConfig10] at hpos
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig10_zero, twoConfig10_one, update_twoConfig10_0_t, update_twoConfig10_1_t,
    update_twoConfig10_0_f, update_twoConfig10_1_f, twoConfig00_ne_twoConfig10,
    twoConfig10_ne_twoConfig11.symm, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig10, Bool.false_eq_true, twoPolicy_zero, twoPolicy_one,
    twoWeightMatrix_zero_zero, twoWeightMatrix_one_one, add_zero, zero_add]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff hpos.ne']
  ring

/-- Transition probability $\frac{r m w_1}{1 + (r - 1) m}$ from `twoConfig10` to `twoConfig11`. -/
@[grind =] theorem micSMPMatrix_twoConfig10_twoConfig11 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig10 twoConfig11 =
      (r * m * w₁) / (1 + (r - 1) * m) := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig10_zero, twoConfig10_one, update_twoConfig10_0_t, update_twoConfig10_1_t,
    update_twoConfig10_0_f, update_twoConfig10_1_f, twoConfig10_ne_twoConfig11,
    twoConfig00_ne_twoConfig11, ↓reduceIte, procreationProb_apply, mutantMass_twoPolicy_twoConfig10,
    twoPolicy_zero, twoWeightMatrix_zero_one]
  ring

/-- Zero transition probability from `twoConfig11` to `twoConfig00`. -/
@[grind =] theorem micSMPMatrix_twoConfig11_twoConfig00 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig11 twoConfig00 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig11, twoConfig00_ne_twoConfig11.symm]

/-- Zero transition probability from `twoConfig11` to `twoConfig01`. -/
@[grind =] theorem micSMPMatrix_twoConfig11_twoConfig01 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig11 twoConfig01 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig11, twoConfig01_ne_twoConfig11.symm]

/-- Zero transition probability from `twoConfig11` to `twoConfig10`. -/
@[grind =] theorem micSMPMatrix_twoConfig11_twoConfig10 (w₁ w₂ m r : ℝ) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig11 twoConfig10 = 0 := by
  rw [micSMPMatrix_apply]; simp [update_twoConfig11, twoConfig10_ne_twoConfig11.symm]

/-- Self-transition probability $1$ at the absorbing mutant state `twoConfig11` for $0 < r$. -/
theorem micSMPMatrix_twoConfig11_twoConfig11 (w₁ w₂ m : ℝ) {r : ℝ} (hr : 0 < r) :
    micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r twoConfig11 twoConfig11 = 1 := by
  rw [micSMPMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoConfig11_apply, update_twoConfig11, ↓reduceIte, procreationProb_apply,
    mutantMass_twoPolicy_twoConfig11, mul_one, twoPolicy_zero, twoPolicy_one,
    twoWeightMatrix_zero_zero, twoWeightMatrix_zero_one, twoWeightMatrix_one_zero,
    twoWeightMatrix_one_one]
  field_simp [hr.ne']; ring

end TransitionMatrix

/-! ### Part 3: Almost-Sure Absorption and Exact Fixation Probability Formula -/

section FixationProbability

private lemma exit_num01_pos {w₁ w₂ m r : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) : 0 < m * w₁ + r * (1 - m) * w₂ := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm0
  · simp [mul_pos hr hw₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos hm0 hw₁)
      (mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hm.2)) hw₂.le)

private lemma exit_num10_pos {w₁ w₂ m r : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) : 0 < (1 - m) * w₂ + r * m * w₁ := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm0
  · simpa using hw₂
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm.2) hw₂.le)
      (mul_pos (mul_pos hr hm0) hw₁)

/-- Strict positivity of the denominator $m (w_1 / w_2) + r (1 - m)$ for $w_1, w_2 > 0$,
$m \in [0, 1]$, and $0 < r$. -/
theorem twoFixationDenom01_pos {w₁ w₂ m r : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) : 0 < m * (w₁ / w₂) + r * (1 - m) := by
  have h := div_pos (exit_num01_pos hw₁ hw₂ hm hr) hw₂
  rwa [show (m * w₁ + r * (1 - m) * w₂) / w₂ = m * (w₁ / w₂) + r * (1 - m) by
    field_simp [hw₂.ne']] at h

/-- Strict positivity of the denominator $(1 - m) / (w_1 / w_2) + r m$ for $w_1, w_2 > 0$,
$m \in [0, 1]$, and $0 < r$. -/
theorem twoFixationDenom10_pos {w₁ w₂ m r : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) : 0 < (1 - m) / (w₁ / w₂) + r * m := by
  have h := div_pos (exit_num10_pos hw₁ hw₂ hm hr) hw₁
  rwa [show ((1 - m) * w₂ + r * m * w₁) / w₁ = (1 - m) / (w₁ / w₂) + r * m by
    field_simp [hw₁.ne', hw₂.ne']] at h

private lemma measure_pair_pos_of_real_pos (ν : Measure (Fin 2 → Bool)) [IsFiniteMeasure ν]
    (h : 0 < ν.real {twoConfig00} + ν.real {twoConfig11}) :
    0 < ν {twoConfig00, twoConfig11} := by
  have hdisj : Disjoint ({twoConfig00} : Set (Fin 2 → Bool)) {twoConfig11} :=
    Set.disjoint_singleton.mpr twoConfig00_ne_twoConfig11
  have hunion : ({twoConfig00, twoConfig11} : Set (Fin 2 → Bool)) =
      {twoConfig00} ∪ {twoConfig11} := rfl
  have hreal : 0 < ν.real {twoConfig00, twoConfig11} := by
    rwa [hunion, measureReal_union hdisj MeasurableSet.of_discrete]
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real_def, h0] at hreal

/-- For $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$, and $0 < r$, every configuration reaches the
absorbing boundary `{twoConfig00, twoConfig11}` in at most one step with positive probability, so
`absorptionTime` is almost surely finite from any initial measure $\nu$. -/
theorem ae_absorptionTime_lt_top_twoWeightMatrix {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r)
    (ν : Measure (Fin 2 → Bool)) :
    ∀ᵐ ω ∂micSMPLaw (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr ν,
      absorptionTime (fun k w ↦ w k) ω < ⊤ := by
  let hW := twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩
  let hμ := isProbDist_twoPolicy hm
  let κ := micSMPKernel hW hμ hr
  have hreach : ∀ x : Fin 2 → Bool,
      ∃ n : ℕ, 0 < (κ ^ n) x {allWildtype (Fin 2), allMutant (Fin 2)} := fun x ↦ by
    rw [← twoConfig00_def, ← twoConfig11_def]
    rcases twoConfig_eq_or x with rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [pow_zero, Kernel.one_def, Kernel.id_apply]; simp⟩
    · refine ⟨1, ?_⟩
      rw [pow_one]
      refine measure_pair_pos_of_real_pos _ ?_
      rw [micSMPKernel_real_singleton, micSMPKernel_real_singleton,
        micSMPMatrix_twoConfig01_twoConfig00, micSMPMatrix_twoConfig01_twoConfig11, ← add_div]
      have hden := one_add_sub_mul_mutantMass_pos hμ hr twoConfig01
      rw [mutantMass_twoPolicy_twoConfig01] at hden
      exact div_pos (exit_num01_pos hw₁.1 hw₂.1 hm hr) hden
    · refine ⟨1, ?_⟩
      rw [pow_one]
      refine measure_pair_pos_of_real_pos _ ?_
      rw [micSMPKernel_real_singleton, micSMPKernel_real_singleton,
        micSMPMatrix_twoConfig10_twoConfig00, micSMPMatrix_twoConfig10_twoConfig11, ← add_div]
      have hden := one_add_sub_mul_mutantMass_pos hμ hr twoConfig10
      rw [mutantMass_twoPolicy_twoConfig10] at hden
      exact div_pos (exit_num10_pos hw₁.1 hw₂.1 hm hr) hden
    · exact ⟨0, by rw [pow_zero, Kernel.one_def, Kernel.id_apply]; simp⟩
  rw [micSMPLaw_def]
  filter_upwards [κ.ae_hittingAfter_ne_top_of_finite MeasurableSet.of_discrete hreach ν] with ω hω
  rwa [absorptionTime_def, lt_top_iff_ne_top]

/-- Extinction probability $\mathbb{P}(T_{\mathrm{ext}} < \infty \mid X_0 = x)$ of hitting the
all-wildtype state `twoConfig00` starting from $x$ in the two-individual spatial Moran process. -/
noncomputable def twoExtinctionProbFrom {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (x : Fin 2 → Bool) : ℝ :=
  (micSMPLaw (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
    (Measure.dirac x)).real {ω | hittingAfter (fun k w ↦ w k) {twoConfig00} 0 ω < ⊤}

lemma twoExtinctionProbFrom_def {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (x : Fin 2 → Bool) :
    twoExtinctionProbFrom hw₁ hw₂ hm hr x =
      (micSMPLaw (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
        (Measure.dirac x)).real {ω | hittingAfter (fun k w ↦ w k) {twoConfig00} 0 ω < ⊤} := rfl

private lemma fixationProbFrom_eq_toReal_entranceProb {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (x : Fin 2 → Bool) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr x =
      ((micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
        hr).entranceProb {twoConfig11} x).toReal := by
  rw [fixationProbFrom_def, fixationProb_def, micSMPLaw_def, Measure.real_def,
    Kernel.entranceProb_def]
  congr 2; ext ω; simp [fixationTime_def, twoConfig11_def, lt_top_iff_ne_top]

private lemma twoExtinctionProbFrom_eq_toReal_entranceProb {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (x : Fin 2 → Bool) :
    twoExtinctionProbFrom hw₁ hw₂ hm hr x =
      ((micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
        hr).entranceProb {twoConfig00} x).toReal := by
  rw [twoExtinctionProbFrom_def, micSMPLaw_def, Measure.real_def, Kernel.entranceProb_def]
  congr 2; ext ω; simp [lt_top_iff_ne_top]

private lemma toReal_entranceProb_eq_sum_of_ne {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r)
    {b x : Fin 2 → Bool} (hxb : x ≠ b) :
    ((micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
      hr).entranceProb {b} x).toReal =
      ∑ y : Fin 2 → Bool, micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r x y *
        ((micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
          hr).entranceProb {b} y).toReal := by
  let κ := micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
  have hharm := κ.entranceProb_eq_transitionOp_of_notMem (A := {b}) (x := x)
    MeasurableSet.of_discrete (Set.notMem_singleton_iff.mpr hxb)
  rw [hharm, Kernel.transitionOp_apply, lintegral_fintype,
    ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (κ.entranceProb_le_one {b} y)) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ← Measure.real_def, micSMPKernel_real_singleton, mul_comm]

private lemma entranceProb_eq_zero_of_absorbing {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) {a b : Fin 2 → Bool}
    (hab : a ≠ b)
    (habs : ∀ z, z ≠ a → micSMPMatrix (twoWeightMatrix w₁ w₂) (twoPolicy m) r a z = 0) :
    (micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
      hr).entranceProb {b} a = 0 := by
  let κ := micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
  let v : (Fin 2 → Bool) → ℝ≥0∞ := fun y ↦ if y = a then 0 else 1
  have hle : κ.entranceProb {b} a ≤ v a := by
    refine κ.entranceProb_le_of_exterior_dirichlet MeasurableSet.of_discrete
      (fun y hy ↦ ?_) (fun y _ ↦ ?_) a
    · rw [Set.mem_singleton_iff] at hy; subst hy; simp [v, hab.symm]
    · by_cases hya : y = a
      · subst hya
        dsimp only [v]
        rw [ite_eq_left rfl, nonpos_iff_eq_zero, Kernel.transitionOp_apply, lintegral_fintype]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hza : z = y
        · simp [hza]
        · have hreal : (κ y).real {z} = 0 := by
            rw [micSMPKernel_real_singleton]; exact habs z hza
          have h0 : κ y {z} = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
          simp [h0]
      · dsimp only [v]
        rw [ite_eq_right hya]
        exact (κ.transitionOp_mono (v := fun _ ↦ 1)
          (fun z ↦ by dsimp only [v]; split_ifs <;> norm_num) y).trans_eq (by simp)
  exact le_antisymm (by simpa [v] using hle) bot_le

/-- Starting from `twoConfig00`, the fixation probability is $0$. -/
theorem fixationProbFrom_twoConfig00 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
      twoConfig00 = 0 := by
  rw [fixationProbFrom_eq_toReal_entranceProb hw₁ hw₂ hm hr,
    entranceProb_eq_zero_of_absorbing hw₁ hw₂ hm hr twoConfig00_ne_twoConfig11 fun z hz ↦ by
      rw [twoConfig00_def, micSMPMatrix_allWildtype (twoWeightMatrix_mem_rowStochastic hw₁ hw₂)
        (isProbDist_twoPolicy hm) r z, ← twoConfig00_def, ite_eq_right hz],
    ENNReal.toReal_zero]

/-- Starting from `twoConfig11`, the fixation probability is $1$. -/
theorem fixationProbFrom_twoConfig11 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Icc 0 1)
    (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm) hr
      twoConfig11 = 1 := by
  rw [fixationProbFrom_eq_toReal_entranceProb hw₁ hw₂ hm hr,
    (micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
      hr).entranceProb_eq_one_of_mem MeasurableSet.of_discrete (Set.mem_singleton twoConfig11),
    ENNReal.toReal_one]

/-- Starting from `twoConfig00`, the extinction probability is $1$. -/
theorem twoExtinctionProbFrom_twoConfig00 {w₁ w₂ m r : ℝ}
    (hw₁ : w₁ ∈ Set.Icc 0 1) (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    twoExtinctionProbFrom hw₁ hw₂ hm hr twoConfig00 = 1 := by
  rw [twoExtinctionProbFrom_eq_toReal_entranceProb hw₁ hw₂ hm hr,
    (micSMPKernel (twoWeightMatrix_mem_rowStochastic hw₁ hw₂) (isProbDist_twoPolicy hm)
      hr).entranceProb_eq_one_of_mem MeasurableSet.of_discrete (Set.mem_singleton twoConfig00),
    ENNReal.toReal_one]

/-- Starting from `twoConfig11`, the extinction probability is $0$. -/
theorem twoExtinctionProbFrom_twoConfig11 {w₁ w₂ m r : ℝ}
    (hw₁ : w₁ ∈ Set.Icc 0 1) (hw₂ : w₂ ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    twoExtinctionProbFrom hw₁ hw₂ hm hr twoConfig11 = 0 := by
  rw [twoExtinctionProbFrom_eq_toReal_entranceProb hw₁ hw₂ hm hr,
    entranceProb_eq_zero_of_absorbing hw₁ hw₂ hm hr twoConfig00_ne_twoConfig11.symm fun z hz ↦ by
      rw [twoConfig11_def, micSMPMatrix_allMutant (twoWeightMatrix_mem_rowStochastic hw₁ hw₂)
        (isProbDist_twoPolicy hm) hr z, ← twoConfig11_def, ite_eq_right hz],
    ENNReal.toReal_zero]

private lemma solve_self_loop {p num den hit : ℝ} (hden : den ≠ 0) (hnum : num ≠ 0)
    (heq : p = (1 - num / den) * p + hit / den) : p = hit / num := by
  have hlin : (num * p) / den = hit / den := by rw [← div_mul_eq_mul_div]; linarith
  have hmul : num * p = hit := by
    simpa [div_mul_cancel₀ _ hden] using congrArg (· * den) hlin
  exact (eq_div_iff hnum).mpr (by linarith)

/-- Closed-form fixation probability $\frac{r(1 - m)}{m (w_1 / w_2) + r(1 - m)}$ starting from
`twoConfig01` for $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$, and $0 < r$. -/
theorem fixationProbFrom_twoConfig01 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr twoConfig01 =
      (r * (1 - m)) / (m * (w₁ / w₂) + r * (1 - m)) := by
  let hw₁_icc : w₁ ∈ Set.Icc 0 1 := ⟨hw₁.1.le, hw₁.2⟩
  let hw₂_icc : w₂ ∈ Set.Icc 0 1 := ⟨hw₂.1.le, hw₂.2⟩
  have heq := toReal_entranceProb_eq_sum_of_ne hw₁_icc hw₂_icc hm hr twoConfig01_ne_twoConfig11
  simp_rw [← fixationProbFrom_eq_toReal_entranceProb hw₁_icc hw₂_icc hm hr] at heq
  rw [sum_twoConfig, fixationProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr,
    fixationProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr,
    micSMPMatrix_twoConfig01_twoConfig01 w₁ w₂ hm hr, micSMPMatrix_twoConfig01_twoConfig10,
    micSMPMatrix_twoConfig01_twoConfig11] at heq
  have hden := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig01
  rw [mutantMass_twoPolicy_twoConfig01] at hden
  have hnum := (exit_num01_pos hw₁.1 hw₂.1 hm hr).ne'
  have hden_c := (twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr).ne'
  refine (solve_self_loop hden.ne' hnum (hit := r * (1 - m) * w₂) (by linarith)).trans ?_
  field_simp [hw₂.1.ne', hnum, hden_c]

/-- Closed-form fixation probability $\frac{r m}{(1 - m) / (w_1 / w_2) + r m}$ starting from
`twoConfig10` for $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$, and $0 < r$. -/
theorem fixationProbFrom_twoConfig10 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr twoConfig10 =
      (r * m) / ((1 - m) / (w₁ / w₂) + r * m) := by
  let hw₁_icc : w₁ ∈ Set.Icc 0 1 := ⟨hw₁.1.le, hw₁.2⟩
  let hw₂_icc : w₂ ∈ Set.Icc 0 1 := ⟨hw₂.1.le, hw₂.2⟩
  have heq := toReal_entranceProb_eq_sum_of_ne hw₁_icc hw₂_icc hm hr twoConfig10_ne_twoConfig11
  simp_rw [← fixationProbFrom_eq_toReal_entranceProb hw₁_icc hw₂_icc hm hr] at heq
  rw [sum_twoConfig, fixationProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr,
    fixationProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr, micSMPMatrix_twoConfig10_twoConfig01,
    micSMPMatrix_twoConfig10_twoConfig10 w₁ w₂ hm hr, micSMPMatrix_twoConfig10_twoConfig11] at heq
  have hden := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig10
  rw [mutantMass_twoPolicy_twoConfig10] at hden
  have hnum := (exit_num10_pos hw₁.1 hw₂.1 hm hr).ne'
  have hden_c := (twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr).ne'
  refine (solve_self_loop hden.ne' hnum (hit := r * m * w₁) (by linarith)).trans ?_
  field_simp [hw₁.1.ne', hw₂.1.ne', hnum, hden_c]

private lemma twoExtinctionProbFrom_twoConfig01 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    twoExtinctionProbFrom ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩ hm hr twoConfig01 =
      (m * (w₁ / w₂)) / (m * (w₁ / w₂) + r * (1 - m)) := by
  let hw₁_icc : w₁ ∈ Set.Icc 0 1 := ⟨hw₁.1.le, hw₁.2⟩
  let hw₂_icc : w₂ ∈ Set.Icc 0 1 := ⟨hw₂.1.le, hw₂.2⟩
  have heq := toReal_entranceProb_eq_sum_of_ne hw₁_icc hw₂_icc hm hr twoConfig00_ne_twoConfig01.symm
  simp_rw [← twoExtinctionProbFrom_eq_toReal_entranceProb hw₁_icc hw₂_icc hm hr] at heq
  rw [sum_twoConfig, twoExtinctionProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr,
    twoExtinctionProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr, micSMPMatrix_twoConfig01_twoConfig00,
    micSMPMatrix_twoConfig01_twoConfig01 w₁ w₂ hm hr, micSMPMatrix_twoConfig01_twoConfig10] at heq
  have hden := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig01
  rw [mutantMass_twoPolicy_twoConfig01] at hden
  have hnum := (exit_num01_pos hw₁.1 hw₂.1 hm hr).ne'
  have hden_c := (twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr).ne'
  refine (solve_self_loop hden.ne' hnum (hit := m * w₁) (by linarith)).trans ?_
  field_simp [hw₂.1.ne', hnum, hden_c]

private lemma twoExtinctionProbFrom_twoConfig10 {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) :
    twoExtinctionProbFrom ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩ hm hr twoConfig10 =
      ((1 - m) / (w₁ / w₂)) / ((1 - m) / (w₁ / w₂) + r * m) := by
  let hw₁_icc : w₁ ∈ Set.Icc 0 1 := ⟨hw₁.1.le, hw₁.2⟩
  let hw₂_icc : w₂ ∈ Set.Icc 0 1 := ⟨hw₂.1.le, hw₂.2⟩
  have heq := toReal_entranceProb_eq_sum_of_ne hw₁_icc hw₂_icc hm hr twoConfig00_ne_twoConfig10.symm
  simp_rw [← twoExtinctionProbFrom_eq_toReal_entranceProb hw₁_icc hw₂_icc hm hr] at heq
  rw [sum_twoConfig, twoExtinctionProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr,
    twoExtinctionProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr, micSMPMatrix_twoConfig10_twoConfig00,
    micSMPMatrix_twoConfig10_twoConfig01, micSMPMatrix_twoConfig10_twoConfig10 w₁ w₂ hm hr] at heq
  have hden := one_add_sub_mul_mutantMass_pos (isProbDist_twoPolicy hm) hr twoConfig10
  rw [mutantMass_twoPolicy_twoConfig10] at hden
  have hnum := (exit_num10_pos hw₁.1 hw₂.1 hm hr).ne'
  have hden_c := (twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr).ne'
  refine (solve_self_loop hden.ne' hnum (hit := (1 - m) * w₂) (by linarith)).trans ?_
  field_simp [hw₁.1.ne', hw₂.1.ne', hnum, hden_c]

/-- For $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$, and $0 < r$, fixation and extinction probabilities
sum to $1$ from every starting configuration $x : \mathrm{Fin}\,2 \to \mathrm{Bool}$. -/
theorem fixationProbFrom_add_twoExtinctionProbFrom {w₁ w₂ m r : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (x : Fin 2 → Bool) :
    fixationProbFrom (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr x +
      twoExtinctionProbFrom ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩ hm hr x = 1 := by
  let hw₁_icc : w₁ ∈ Set.Icc 0 1 := ⟨hw₁.1.le, hw₁.2⟩
  let hw₂_icc : w₂ ∈ Set.Icc 0 1 := ⟨hw₂.1.le, hw₂.2⟩
  rcases twoConfig_eq_or x with rfl | rfl | rfl | rfl
  · rw [fixationProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr,
      twoExtinctionProbFrom_twoConfig00 hw₁_icc hw₂_icc hm hr, zero_add]
  · rw [fixationProbFrom_twoConfig01 hw₁ hw₂ hm hr,
      twoExtinctionProbFrom_twoConfig01 hw₁ hw₂ hm hr, ← add_div,
      div_eq_iff (twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr).ne']
    ring
  · rw [fixationProbFrom_twoConfig10 hw₁ hw₂ hm hr,
      twoExtinctionProbFrom_twoConfig10 hw₁ hw₂ hm hr, ← add_div,
      div_eq_iff (twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr).ne']
    ring
  · rw [fixationProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr,
      twoExtinctionProbFrom_twoConfig11 hw₁_icc hw₂_icc hm hr, add_zero]

/-- Decomposition of `fixationProb` under `twoInitMeasure a ha` into a convex combination of
`fixationProbFrom` at `twoConfig01` and `twoConfig10`. -/
theorem fixationProb_twoInitMeasure {W : Matrix (Fin 2) (Fin 2) ℝ} {μ : Fin 2 → ℝ} {r a : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin 2)) (hμ : IsProbDist μ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 1) :
    fixationProb hW hμ hr (twoInitMeasure a ha) =
      a * fixationProbFrom hW hμ hr twoConfig01 +
        (1 - a) * fixationProbFrom hW hμ hr twoConfig10 := by
  let κ := micSMPKernel hW hμ hr
  let E : Set (ℕ → Fin 2 → Bool) := {ω | fixationTime (fun k w ↦ w k) ω < ⊤}
  have hE_eq : E = {ω | hittingAfter (fun k w ↦ w k) {allMutant (Fin 2)} 0 ω ≠ ⊤} := by
    ext ω; simp [E, fixationTime_def, lt_top_iff_ne_top]
  have hE_meas : MeasurableSet E :=
    hE_eq ▸ measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  have hmeas_fn : Measurable (fun x ↦ κ.markovChainKernel x E) :=
    κ.markovChainKernel.measurable_coe hE_meas
  rw [fixationProb_def, fixationProbFrom_def, fixationProbFrom_def, fixationProb_def,
    fixationProb_def, micSMPLaw_def, micSMPLaw_def, micSMPLaw_def, Measure.real_def,
    Measure.real_def, Measure.real_def]
  change (markovChainLaw (twoInitMeasure a ha) κ E).toReal =
    a * (markovChainLaw (Measure.dirac twoConfig01) κ E).toReal +
      (1 - a) * (markovChainLaw (Measure.dirac twoConfig10) κ E).toReal
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE_meas κ.markovChainKernel.aemeasurable,
    twoInitMeasure_eq_ofReal, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas_fn, lintegral_dirac' _ hmeas_fn, Kernel.markovChainKernel_apply,
    Kernel.markovChainKernel_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- Exact closed-form fixation probability formula
$\frac{r a (1 - m)}{m (w_1 / w_2) + r (1 - m)} +
\frac{r m (1 - a)}{(1 - m) / (w_1 / w_2) + r m}$
for the two-individual spatial Moran process with $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$,
$0 < r$, and $a \in [0, 1]$. -/
theorem fixationProb_twoWeightMatrix_eq {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) =
      (r * a * (1 - m)) / (m * (w₁ / w₂) + r * (1 - m)) +
        (r * m * (1 - a)) / ((1 - m) / (w₁ / w₂) + r * m) := by
  rw [fixationProb_twoInitMeasure, fixationProbFrom_twoConfig01 hw₁ hw₂ hm hr,
    fixationProbFrom_twoConfig10 hw₁ hw₂ hm hr]
  ring

end FixationProbability

/-! ### Part 4: Stationary and Non-Stationary Parameter Families for Moran Fixation -/

section MoranFixation

/-- Non-stationary selection-policy parameter
$m(c, r, a) = \frac{a(r + 1) - r}{a(r + 1)(1 - c) + c - r}$ associated with weight ratio $c$,
fitness $r$, and initial parameter $a$. -/
noncomputable def twoNonStationaryPolicyParam (c r a : ℝ) : ℝ :=
  (a * (r + 1) - r) / (a * (r + 1) * (1 - c) + c - r)

lemma twoNonStationaryPolicyParam_def (c r a : ℝ) :
    twoNonStationaryPolicyParam c r a =
      (a * (r + 1) - r) / (a * (r + 1) * (1 - c) + c - r) := rfl

/-- Necessary and sufficient condition for the two-individual spatial Moran process to have classic
Moran fixation probability `moranFixationProb 2 r 1` for $w_1, w_2 \in (0, 1]$, $m \in [0, 1]$,
$0 < r$, and $a \in [0, 1]$. -/
theorem fixationProb_twoWeightMatrix_eq_moranFixationProb_iff {w₁ w₂ m r a : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc 0 1) (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 1) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) = moranFixationProb 2 r 1 ↔
      m = 1 / (w₁ / w₂ + 1) ∨
        (1 - a) * (m * (w₁ / w₂) + r * (1 - m)) =
          a * ((1 - m) + (w₁ / w₂) * r * m) := by
  set c := w₁ / w₂
  have hc : 0 < c := div_pos hw₁.1 hw₂.1
  have hc1 : 0 < c + 1 := by linarith
  have hr1 : 0 < r + 1 := by linarith
  have hD₁ : 0 < m * c + r * (1 - m) := twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr
  have hD₂ : 0 < (1 - m) / c + r * m := twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr
  have hE₂ : 0 < (1 - m) + c * r * m := by
    have := mul_pos hc hD₂
    rwa [show c * ((1 - m) / c + r * m) = (1 - m) + c * r * m by field_simp [hc.ne']] at this
  have hterm₂ : (r * m * (1 - a)) / ((1 - m) / c + r * m) =
      (r * c * m * (1 - a)) / ((1 - m) + c * r * m) := by
    rw [div_eq_div_iff hD₂.ne' hE₂.ne']; field_simp [hc.ne']
  rw [fixationProb_twoWeightMatrix_eq hw₁ hw₂ hm hr ha, moranFixationProb_two_one hr, hterm₂,
    div_add_div _ _ hD₁.ne' hE₂.ne', div_eq_div_iff (mul_pos hD₁ hE₂).ne' hr1.ne', ← sub_eq_zero]
  have hfac :
      (r * a * (1 - m) * ((1 - m) + c * r * m) +
          (m * c + r * (1 - m)) * (r * c * m * (1 - a))) * (r + 1) -
        r * ((m * c + r * (1 - m)) * ((1 - m) + c * r * m)) =
      r * (1 - m * (c + 1)) *
        (a * ((1 - m) + c * r * m) - (1 - a) * (m * c + r * (1 - m))) := by ring
  rw [hfac, mul_assoc, mul_eq_zero, or_iff_right hr.ne', mul_eq_zero, eq_div_iff hc1.ne']
  exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Stationary branch: whenever `twoPolicy m` is stationary with respect to `twoWeightMatrix w₁ w₂`,
Moran fixation holds for every initial parameter $a \in [0, 1]$. -/
theorem fixationProb_twoWeightMatrix_of_stationary {w₁ w₂ m r a : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc 0 1) (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r)
    (hstat : twoPolicy m ᵥ* twoWeightMatrix w₁ w₂ = twoPolicy m) (ha : a ∈ Set.Icc 0 1) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) = moranFixationProb 2 r 1 :=
  (fixationProb_twoWeightMatrix_eq_moranFixationProb_iff hw₁ hw₂ hm hr ha).mpr
    (Or.inl ((twoPolicy_vecMul_twoWeightMatrix_iff hw₁.1 hw₂.1 m).mp hstat))

/-- Neutral midpoint branch: for $r = 1$ and $a = 1 / 2$, Moran fixation holds for every
$w_1, w_2 \in (0, 1]$ and every policy parameter $m \in [0, 1]$. -/
theorem fixationProb_twoWeightMatrix_neutral_half {w₁ w₂ m : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc 0 1) (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) zero_lt_one
      (twoInitMeasure (1 / 2) ⟨by norm_num, by norm_num⟩) = moranFixationProb 2 1 1 :=
  (fixationProb_twoWeightMatrix_eq_moranFixationProb_iff hw₁ hw₂ hm zero_lt_one
    ⟨by norm_num, by norm_num⟩).mpr (Or.inr (by ring))

/-- Any $a \in [\min(1, r) / (r + 1), \max(1, r) / (r + 1)]$ with $0 < r$ lies in $[0, 1]$. -/
theorem mem_Icc_of_mem_twoMoranInterval {r a : ℝ} (hr : 0 < r)
    (ha_int : a ∈ Set.Icc (min 1 r / (r + 1)) (max 1 r / (r + 1))) :
    a ∈ Set.Icc 0 1 := by
  have hr1 : 0 < r + 1 := by linarith
  exact ⟨le_trans (div_nonneg (le_min zero_le_one hr.le) hr1.le) ha_int.1,
    ha_int.2.trans ((div_le_one hr1).mpr (max_le (by linarith) (by linarith)))⟩

/-- For $w_1, w_2 \in (0, 1]$, $0 < r$, $r \ne 1$, and
$a \in [\min(1, r) / (r + 1), \max(1, r) / (r + 1)]$, the denominator
$a(r + 1)(1 - w_1 / w_2) + w_1 / w_2 - r$ of `twoNonStationaryPolicyParam` is strictly nonzero. -/
theorem twoNonStationaryDenom_ne_zero {w₁ w₂ r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hr : 0 < r) (hr1 : r ≠ 1)
    (ha_int : a ∈ Set.Icc (min 1 r / (r + 1)) (max 1 r / (r + 1))) :
    a * (r + 1) * (1 - w₁ / w₂) + w₁ / w₂ - r ≠ 0 := by
  set c := w₁ / w₂
  have hc : 0 < c := div_pos hw₁.1 hw₂.1
  have hr_pos : 0 < r + 1 := by linarith
  have ht_lo : min 1 r ≤ a * (r + 1) := (div_le_iff₀ hr_pos).mp ha_int.1
  have ht_hi : a * (r + 1) ≤ max 1 r := (le_div_iff₀ hr_pos).mp ha_int.2
  rw [show a * (r + 1) * (1 - c) + c - r = (a * (r + 1) - r) + c * (1 - a * (r + 1)) by ring]
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · rw [min_eq_right hlt.le] at ht_lo; rw [max_eq_left hlt.le] at ht_hi
    apply ne_of_gt
    rcases eq_or_lt_of_le ht_lo with heq | hstrict
    · rw [← heq]; have := mul_pos hc (by linarith : 0 < 1 - r); linarith
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hc.le (by linarith))
  · rw [min_eq_left hgt.le] at ht_lo; rw [max_eq_right hgt.le] at ht_hi
    apply ne_of_lt
    rcases eq_or_lt_of_le ht_hi with heq | hstrict
    · rw [heq]; have := mul_neg_of_pos_of_neg hc (by linarith : 1 - r < 0); linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith : 1 - a * (r + 1) ≤ 0); linarith

/-- For $w_1, w_2 \in (0, 1]$, $0 < r$, $r \ne 1$, and
$a \in [\min(1, r) / (r + 1), \max(1, r) / (r + 1)]$, `twoNonStationaryPolicyParam (w₁ / w₂) r a`
lies in $[0, 1]$. -/
theorem twoNonStationaryPolicyParam_mem_Icc {w₁ w₂ r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hr : 0 < r) (hr1 : r ≠ 1)
    (ha_int : a ∈ Set.Icc (min 1 r / (r + 1)) (max 1 r / (r + 1))) :
    twoNonStationaryPolicyParam (w₁ / w₂) r a ∈ Set.Icc 0 1 := by
  set c := w₁ / w₂
  have hc : 0 < c := div_pos hw₁.1 hw₂.1
  have hr_pos : 0 < r + 1 := by linarith
  have ht_lo : min 1 r ≤ a * (r + 1) := (div_le_iff₀ hr_pos).mp ha_int.1
  have ht_hi : a * (r + 1) ≤ max 1 r := (le_div_iff₀ hr_pos).mp ha_int.2
  have hden_ne := twoNonStationaryDenom_ne_zero hw₁ hw₂ hr hr1 ha_int
  have hdecomp : a * (r + 1) * (1 - c) + c - r =
      (a * (r + 1) - r) + c * (1 - a * (r + 1)) := by ring
  rw [twoNonStationaryPolicyParam_def]
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · rw [min_eq_right hlt.le] at ht_lo; rw [max_eq_left hlt.le] at ht_hi
    have hrem : 0 ≤ c * (1 - a * (r + 1)) := mul_nonneg hc.le (by linarith)
    have hden_pos : 0 < a * (r + 1) * (1 - c) + c - r := lt_of_le_of_ne (by linarith) hden_ne.symm
    exact ⟨div_nonneg (by linarith) hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
  · rw [min_eq_left hgt.le] at ht_lo; rw [max_eq_right hgt.le] at ht_hi
    have hrem : c * (1 - a * (r + 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
    have hden_neg : a * (r + 1) * (1 - c) + c - r < 0 := lt_of_le_of_ne (by linarith) hden_ne
    have hpos' : 0 < -(a * (r + 1) * (1 - c) + c - r) := neg_pos.mpr hden_neg
    rw [show (a * (r + 1) - r) / (a * (r + 1) * (1 - c) + c - r) =
      (r - a * (r + 1)) / (-(a * (r + 1) * (1 - c) + c - r)) by
      rw [div_eq_div_iff hden_ne hpos'.ne']; ring]
    exact ⟨div_nonneg (by linarith) hpos'.le, (div_le_one hpos').mpr (by linarith)⟩

/-- Non-stationary Moran-fixation branch (repaired for $r \ne 1$): for $w_1, w_2 \in (0, 1]$,
$0 < r$, $r \ne 1$, and $a \in [\min(1, r) / (r + 1), \max(1, r) / (r + 1)]$, choosing
`m = twoNonStationaryPolicyParam (w₁ / w₂) r a` yields `moranFixationProb 2 r 1`. -/
theorem fixationProb_twoNonStationaryPolicyParam {w₁ w₂ r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hr : 0 < r) (hr1 : r ≠ 1)
    (ha_int : a ∈ Set.Icc (min 1 r / (r + 1)) (max 1 r / (r + 1))) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy (twoNonStationaryPolicyParam_mem_Icc hw₁ hw₂ hr hr1 ha_int)) hr
      (twoInitMeasure a (mem_Icc_of_mem_twoMoranInterval hr ha_int)) =
      moranFixationProb 2 r 1 := by
  have ha := mem_Icc_of_mem_twoMoranInterval hr ha_int
  have hm := twoNonStationaryPolicyParam_mem_Icc hw₁ hw₂ hr hr1 ha_int
  have hden := twoNonStationaryDenom_ne_zero hw₁ hw₂ hr hr1 ha_int
  refine (fixationProb_twoWeightMatrix_eq_moranFixationProb_iff hw₁ hw₂ hm hr ha).mpr (Or.inr ?_)
  rw [twoNonStationaryPolicyParam_def]
  field_simp [hden]; ring

/-- Concrete non-stationary Moran-fixation witness: for $w_1 = 1$, $w_2 = 1 / 2$ ($c = 2$),
$r = 2$, and $a = 5 / 9$, `twoNonStationaryPolicyParam 2 2 (5 / 9) = 1 / 5` differs from the
stationary value $1 / 3$, so `twoPolicy (1 / 5)` is not stationary, yet `fixationProb` equals
`moranFixationProb 2 2 1 = 2 / 3`. -/
theorem exists_nonStationary_moranFixation_two :
    let w₁ : ℝ := 1
    let w₂ : ℝ := 1 / 2
    let r : ℝ := 2
    let a : ℝ := 5 / 9
    let m : ℝ := twoNonStationaryPolicyParam (w₁ / w₂) r a
    ∃ (hw₁ : w₁ ∈ Set.Ioc 0 1) (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1)
      (hr : 0 < r) (ha : a ∈ Set.Icc 0 1),
      m = 1 / 5 ∧
      twoPolicy m ᵥ* twoWeightMatrix w₁ w₂ ≠ twoPolicy m ∧
      fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
        (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) = moranFixationProb 2 r 1 ∧
      moranFixationProb 2 r 1 = 2 / 3 := by
  dsimp only
  have hw₁ : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hw₂ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hr : (0 : ℝ) < 2 := by norm_num
  have hr1 : (2 : ℝ) ≠ 1 := by norm_num
  have ha_int : (5 / 9 : ℝ) ∈ Set.Icc (min 1 2 / (2 + 1)) (max 1 2 / (2 + 1)) := by norm_num
  refine ⟨hw₁, hw₂, twoNonStationaryPolicyParam_mem_Icc hw₁ hw₂ hr hr1 ha_int, hr,
    mem_Icc_of_mem_twoMoranInterval hr ha_int, ?_, ?_,
    fixationProb_twoNonStationaryPolicyParam hw₁ hw₂ hr hr1 ha_int, ?_⟩
  · norm_num [twoNonStationaryPolicyParam_def]
  · rw [ne_eq, twoPolicy_vecMul_twoWeightMatrix_iff hw₁.1 hw₂.1]
    norm_num [twoNonStationaryPolicyParam_def]
  · rw [moranFixationProb_two_one hr]; norm_num

/-- Counterexample showing that the condition $\neg (w_1 / w_2 = 1 \wedge r = 1)$ does not prevent
simultaneous vanishing of the numerator and denominator of `twoNonStationaryPolicyParam`: at
$w_1 = 1 \in (0, 1]$, $w_2 = 1 / 2 \in (0, 1]$, $r = 1 > 0$, and
$a = 1 / 2 \in [\min(1, 1) / (1 + 1), \max(1, 1) / (1 + 1)]$, one has
$\neg (w_1 / w_2 = 1 \wedge r = 1)$ while both numerator and denominator equal $0$. -/
theorem twoNonStationaryDenom_eq_zero_counterexample :
    let w₁ : ℝ := 1
    let w₂ : ℝ := 1 / 2
    let r : ℝ := 1
    let a : ℝ := 1 / 2
    w₁ ∈ Set.Ioc 0 1 ∧ w₂ ∈ Set.Ioc 0 1 ∧ 0 < r ∧
      a ∈ Set.Icc (min 1 r / (r + 1)) (max 1 r / (r + 1)) ∧
      ¬ (w₁ / w₂ = 1 ∧ r = 1) ∧
      a * (r + 1) - r = 0 ∧
      a * (r + 1) * (1 - w₁ / w₂) + w₁ / w₂ - r = 0 := by
  dsimp only; norm_num

end MoranFixation

/-! ### Part 5: Fixation-to-Moran Ratio, Symmetries, and Counterexamples -/

section FixationRatioSymmetries

/-- Ratio $F(m, a \mid w_1 / w_2, r)$ between the two-individual spatial Moran fixation probability
and the classic Moran fixation probability `moranFixationProb 2 r 1`. -/
noncomputable def twoFixationRatio {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) : ℝ :=
  fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
    (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) / moranFixationProb 2 r 1

lemma twoFixationRatio_def {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    twoFixationRatio hw₁ hw₂ hm hr ha =
      fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
        (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) / moranFixationProb 2 r 1 := rfl

/-- Closed-form algebraic expression for `twoFixationRatio`. -/
theorem twoFixationRatio_eq {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    twoFixationRatio hw₁ hw₂ hm hr ha =
      (r + 1) * ((a * (1 - m)) / (m * (w₁ / w₂) + r * (1 - m)) +
        ((1 - a) * m) / ((1 - m) / (w₁ / w₂) + r * m)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hD₁ := (twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr).ne'
  have hD₂ := (twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr).ne'
  rw [twoFixationRatio_def, fixationProb_twoWeightMatrix_eq hw₁ hw₂ hm hr ha,
    moranFixationProb_two_one hr]
  field_simp [hr.ne', hr1, hD₁, hD₂]

/-- If $x \in [0, 1]$, then the complementary parameter $1 - x$ also lies in $[0, 1]$. -/
theorem twoOneSub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 1 - x ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩

/-- Vertex-relabelling symmetry of `twoFixationRatio`: swapping the two vertices sends
$(w_1, w_2, m, r, a)$ to $(w_2, w_1, 1 - m, r, 1 - a)$ (hence $c = w_1 / w_2 \mapsto 1 / c$) and
leaves `twoFixationRatio` invariant. -/
theorem twoFixationRatio_swap_vertices {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    twoFixationRatio hw₁ hw₂ hm hr ha =
      twoFixationRatio hw₂ hw₁ (twoOneSub_mem_Icc hm) hr (twoOneSub_mem_Icc ha) := by
  rw [twoFixationRatio_eq hw₁ hw₂ hm hr ha,
    twoFixationRatio_eq hw₂ hw₁ (twoOneSub_mem_Icc hm) hr (twoOneSub_mem_Icc ha)]
  rw [show 1 - (1 - m) = m by ring, show 1 - (1 - a) = a by ring,
    show w₂ / w₁ = (w₁ / w₂)⁻¹ from (inv_div w₁ w₂).symm, div_inv_eq_mul, ← div_eq_mul_inv,
    add_comm ((a * (1 - m)) / _)]

/-- Mutant-wildtype duality for `fixationProb`: inverting the fitness parameter $r \mapsto r^{-1}$
and complementing the initial parameter $a \mapsto 1 - a$ yields complementary fixation
probabilities summing to $1$. -/
theorem fixationProb_twoWeightMatrix_add_inv_fitness_compl {w₁ w₂ m r a : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc 0 1) (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 1) :
    fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
      (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha) +
      fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
        (isProbDist_twoPolicy hm) (inv_pos.mpr hr)
        (twoInitMeasure (1 - a) (twoOneSub_mem_Icc ha)) = 1 := by
  have hc : w₁ / w₂ ≠ 0 := (div_pos hw₁.1 hw₂.1).ne'
  have hD₁ := (twoFixationDenom01_pos hw₁.1 hw₂.1 hm hr).ne'
  have hD₂ := (twoFixationDenom10_pos hw₁.1 hw₂.1 hm hr).ne'
  have hD₁' := (twoFixationDenom01_pos hw₁.1 hw₂.1 hm (inv_pos.mpr hr)).ne'
  have hD₂' := (twoFixationDenom10_pos hw₁.1 hw₂.1 hm (inv_pos.mpr hr)).ne'
  rw [fixationProb_twoWeightMatrix_eq hw₁ hw₂ hm hr ha,
    fixationProb_twoWeightMatrix_eq hw₁ hw₂ hm (inv_pos.mpr hr) (twoOneSub_mem_Icc ha)]
  generalize w₁ / w₂ = c at hc hD₁ hD₂ hD₁' hD₂' ⊢
  have ht1 : (r⁻¹ * m * (1 - (1 - a))) / ((1 - m) / c + r⁻¹ * m) =
      (a * m * c) / (m * c + r * (1 - m)) := by
    rw [div_eq_div_iff hD₂' hD₁]; field_simp [hr.ne', hc]; ring
  have ht2 : (r⁻¹ * (1 - a) * (1 - m)) / (m * c + r⁻¹ * (1 - m)) =
      ((1 - a) * ((1 - m) / c)) / ((1 - m) / c + r * m) := by
    rw [div_eq_div_iff hD₁' hD₂]; field_simp [hr.ne', hc]; ring
  rw [ht1, ht2,
    show (r * a * (1 - m)) / (m * c + r * (1 - m)) +
      (r * m * (1 - a)) / ((1 - m) / c + r * m) +
      (((1 - a) * ((1 - m) / c)) / ((1 - m) / c + r * m) +
        (a * m * c) / (m * c + r * (1 - m))) =
      ((r * a * (1 - m) + a * m * c) / (m * c + r * (1 - m))) +
        ((r * m * (1 - a) + (1 - a) * ((1 - m) / c)) / ((1 - m) / c + r * m)) by ring,
    show r * a * (1 - m) + a * m * c = a * (m * c + r * (1 - m)) by ring,
    show r * m * (1 - a) + (1 - a) * ((1 - m) / c) = (1 - a) * ((1 - m) / c + r * m) by ring,
    mul_div_cancel_right₀ a hD₁, mul_div_cancel_right₀ (1 - a) hD₂]
  ring

/-- Mutant-wildtype fitness-inversion duality for `twoFixationRatio`:
$r\,F(m, a \mid c, r) + F(m, 1 - a \mid c, r^{-1}) = r + 1$. -/
theorem twoFixationRatio_inv_fitness_duality {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    r * twoFixationRatio hw₁ hw₂ hm hr ha +
      twoFixationRatio hw₁ hw₂ hm (inv_pos.mpr hr) (twoOneSub_mem_Icc ha) = r + 1 := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hrinv1 : r⁻¹ + 1 ≠ 0 := by have := inv_pos.mpr hr; linarith
  have hsum := fixationProb_twoWeightMatrix_add_inv_fitness_compl hw₁ hw₂ hm hr ha
  rw [twoFixationRatio_def, twoFixationRatio_def, moranFixationProb_two_one hr,
    moranFixationProb_two_one (inv_pos.mpr hr)]
  set P₁ := fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
    (isProbDist_twoPolicy hm) hr (twoInitMeasure a ha)
  set P₂ := fixationProb (twoWeightMatrix_mem_rowStochastic ⟨hw₁.1.le, hw₁.2⟩ ⟨hw₂.1.le, hw₂.2⟩)
    (isProbDist_twoPolicy hm) (inv_pos.mpr hr) (twoInitMeasure (1 - a) (twoOneSub_mem_Icc ha))
  have hlhs : r * (P₁ / (r / (r + 1))) + P₂ / (r⁻¹ / (r⁻¹ + 1)) = (r + 1) * (P₁ + P₂) := by
    field_simp [hr.ne', hr1, hrinv1]; ring
  rw [hlhs, hsum, mul_one]

/-- Invariance of the Moran-fixation locus `twoFixationRatio = 1` under fitness inversion
$(r, a) \mapsto (r^{-1}, 1 - a)$. -/
theorem twoFixationRatio_eq_one_iff_inv_fitness {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    twoFixationRatio hw₁ hw₂ hm hr ha = 1 ↔
      twoFixationRatio hw₁ hw₂ hm (inv_pos.mpr hr) (twoOneSub_mem_Icc ha) = 1 := by
  have hdual := twoFixationRatio_inv_fitness_duality hw₁ hw₂ hm hr ha
  constructor <;> intro h
  · rw [h, mul_one] at hdual
    exact add_left_cancel hdual
  · rw [h, add_left_inj] at hdual
    exact mul_left_cancel₀ hr.ne' (hdual.trans (mul_one r).symm)

/-- Invariance of the Moran-fixation locus `twoFixationRatio = 1` under vertex relabelling
$(w_1, w_2, m, a) \mapsto (w_2, w_1, 1 - m, 1 - a)$. -/
theorem twoFixationRatio_eq_one_iff_swap_vertices {w₁ w₂ m r a : ℝ} (hw₁ : w₁ ∈ Set.Ioc 0 1)
    (hw₂ : w₂ ∈ Set.Ioc 0 1) (hm : m ∈ Set.Icc 0 1) (hr : 0 < r) (ha : a ∈ Set.Icc 0 1) :
    twoFixationRatio hw₁ hw₂ hm hr ha = 1 ↔
      twoFixationRatio hw₂ hw₁ (twoOneSub_mem_Icc hm) hr (twoOneSub_mem_Icc ha) = 1 := by
  rw [twoFixationRatio_swap_vertices hw₁ hw₂ hm hr ha]

/-- Counterexample to the printed identity $F(m, a \mid c, r) = F(m, 1 - a \mid c, 1 / r)$: at
$w_1 = 1$, $w_2 = 1 / 2$ ($c = 2$), $m = 1 / 4$, $r = 2$, and $a = 1 / 5$, `twoFixationRatio`
evaluates to $51 / 56$ whereas at $(r' = 1 / 2, a' = 4 / 5)$ it evaluates to $33 / 28 \ne 51 / 56$.
-/
theorem twoFixationRatio_ne_inv_fitness_printed :
    let hw₁ : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    let hw₂ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    let hm : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let hr : (0 : ℝ) < 2 := by norm_num
    let hr_inv : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (1 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let ha_compl : (4 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    twoFixationRatio hw₁ hw₂ hm hr ha = 51 / 56 ∧
      twoFixationRatio hw₁ hw₂ hm hr_inv ha_compl = 33 / 28 ∧
      twoFixationRatio hw₁ hw₂ hm hr ha ≠ twoFixationRatio hw₁ hw₂ hm hr_inv ha_compl := by
  intro hw₁ hw₂ hm hr hr_inv ha ha_compl
  have h1 : twoFixationRatio hw₁ hw₂ hm hr ha = 51 / 56 := by
    rw [twoFixationRatio_eq]; norm_num
  have h2 : twoFixationRatio hw₁ hw₂ hm hr_inv ha_compl = 33 / 28 := by
    rw [twoFixationRatio_eq]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample to the printed identity $F(m, a \mid c, r) = F(1 - m, a \mid 1 / c, r)$ without
complementing $a$: at $(w_1, w_2, m, r, a) = (1, 1 / 2, 1 / 4, 2, 1 / 5)$ (`c = 2`),
`twoFixationRatio` equals $51 / 56$, whereas at $(w_1', w_2', m', r, a) =
(1 / 2, 1, 3 / 4, 2, 1 / 5)$ (`c' = 1 / 2 = 1 / c`, `m' = 1 - m`, unflipped `a = 1 / 5`) it equals
$15 / 14 \ne 51 / 56$. -/
theorem twoFixationRatio_ne_inv_ratio_printed :
    let hw₁ : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    let hw₂ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    let hm : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let hm_compl : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let hr : (0 : ℝ) < 2 := by norm_num
    let ha : (1 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    twoFixationRatio hw₁ hw₂ hm hr ha = 51 / 56 ∧
      twoFixationRatio hw₂ hw₁ hm_compl hr ha = 15 / 14 ∧
      twoFixationRatio hw₁ hw₂ hm hr ha ≠ twoFixationRatio hw₂ hw₁ hm_compl hr ha := by
  intro hw₁ hw₂ hm hm_compl hr ha
  have h1 : twoFixationRatio hw₁ hw₂ hm hr ha = 51 / 56 := by
    rw [twoFixationRatio_eq]; norm_num
  have h2 : twoFixationRatio hw₂ hw₁ hm_compl hr ha = 15 / 14 := by
    rw [twoFixationRatio_eq]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end FixationRatioSymmetries

end Papers.arxiv_2403_12598
