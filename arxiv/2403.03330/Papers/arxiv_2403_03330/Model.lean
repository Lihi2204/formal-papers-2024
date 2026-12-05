module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Model M for Assortment Optimization with Indifferent Attendees

This module formalizes Model $\mathcal{M}$ from Gutiérrez and Subercaseaux,
*Assortment Optimization for Conference Goodies with Indifferent Attendees*, as a homogeneous
Markov chain on stock vectors `Fin K → ℕ` using `TauCeti.Probability.markovChainLaw` and
`ProbabilityTheory.Kernel.ofPMF`.

At each step, if at least two goodie types have positive stock (`1 < (assortmentSupport n).card`),
the arriving attendee chooses one available type uniformly at random and decrements its stock by
one; otherwise the chain absorbs at `n`.

## Main declarations

- `Papers.arxiv_2403_03330.assortmentSupport`,
  `Papers.arxiv_2403_03330.assortmentStepPMF`,
  `Papers.arxiv_2403_03330.assortmentKernel`,
  `Papers.arxiv_2403_03330.assortmentLaw`: nonzero stock support, one-step uniform
  transition distribution, transition Markov kernel, and path law on `ℕ → Fin K → ℕ`.
- `Papers.arxiv_2403_03330.ValidStep`, `Papers.arxiv_2403_03330.ValidPath`,
  `Papers.arxiv_2403_03330.ae_validPath_assortmentLaw`: admissible one-step transitions and
  almost-sure path invariants (coordinatewise antitonicity, sum conservation before absorption,
  absorption stability, and termination by step `∑ i, n₀ i`).
- `Papers.arxiv_2403_03330.happyCount`, `Papers.arxiv_2403_03330.happyStoppingTime`,
  `Papers.arxiv_2403_03330.unhappyCount`, `Papers.arxiv_2403_03330.expectedHappy`,
  `Papers.arxiv_2403_03330.expectedUnhappy`: random variables $t$ (number of happy attendees)
  and $u = N - t$ (number of unhappy attendees), stopping-time and measurability properties,
  expectations `h` and `E[u]`, the conservation identity `h + E[u] = N`, the recursive relation
  `expectedHappy_eq_one_add_avg`, and permutation symmetry.
- `Papers.arxiv_2403_03330.firstEmptyTime`,
  `Papers.arxiv_2403_03330.firstEmptyStoppingTime`,
  `Papers.arxiv_2403_03330.firstEmptyType`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime`: first emptying time $\tau$, first
  emptying type $p$, stopping-time property of $\tau$, comparison $\tau \le h$ (with equality for
  $K = 2$), uniqueness of the emptied type, and the strong Markov identity
  `expectedHappy_eq_expectedFirstEmptyTime_add_expected_at_tau`.
- `Papers.arxiv_2403_03330.spread`, `Papers.arxiv_2403_03330.IsBalanced`,
  `Papers.arxiv_2403_03330.IsOptimalAssortment`,
  `Papers.arxiv_2403_03330.AssortmentConjecture`,
  `Papers.arxiv_2403_03330.exists_optimal_min_spread`: assortment spread $\sigma$, balanced
  and optimal assortments, Conjecture 1, and existence of minimum-spread optimal assortments.
- `Papers.arxiv_2403_03330.expectedHappy_two_two`,
  `Papers.arxiv_2403_03330.expectedUnhappy_two_two`,
  `Papers.arxiv_2403_03330.expectedHappy_one_three`,
  `Papers.arxiv_2403_03330.expectedHappy_fig_ex1_pos`: concrete Model $\mathcal{M}$
  evaluations and positivity witness on the running example `(3, 4, 2)`.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `intro.tex`: `\label{alg:model-M}` (`assortmentSupport`, `assortmentStepPMF`, `assortmentKernel`,
  `assortmentLaw`, `happyCount`, `unhappyCount`, `unhappyCount_eq_sum_remaining_of_validPath`),
  `\label{conjecture:main}` (`IsBalanced`, `IsOptimalAssortment`, `AssortmentConjecture`).
- `k-2.tex`: `expectedHappy` ($h$), `\label{eq:base-case}`
  (`expectedHappy_of_card_support_le_one`), `\label{eq:recursive}` and
  `\label{eq:general-recursive}` (`expectedHappy_eq_one_add_avg`), `spread` ($\sigma$),
  `exists_optimal_min_spread`.
- `k-3.tex`: first emptying time $\tau$ (`firstEmptyTime`), $K = 2$ equality
  `expectedHappy_fin_two_eq_expectedFirstEmptyTime`.
- `chernof-stuff.tex`: first emptying type $p$ (`firstEmptyType`), strong Markov identity
  `expectedHappy_eq_expectedFirstEmptyTime_add_expected_at_tau`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2403_03330

/-! ### Nonzero support of an assortment -/

/-- The finite set of goodie types whose stock in `n` is nonzero. -/
def assortmentSupport {K : ℕ} (n : Fin K → ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i ↦ n i ≠ 0)

/-- Definitional unfolding of `assortmentSupport`. -/
theorem assortmentSupport_def {K : ℕ} (n : Fin K → ℕ) :
    assortmentSupport n = Finset.univ.filter (fun i ↦ n i ≠ 0) := rfl

/-- Membership in `assortmentSupport n` holds if and only if type `i` has positive stock. -/
@[simp, grind =]
theorem mem_assortmentSupport {K : ℕ} {n : Fin K → ℕ} {i : Fin K} :
    i ∈ assortmentSupport n ↔ n i ≠ 0 := by
  simp [assortmentSupport_def]

/-- The support of an assortment on `Fin K` has cardinality at most `K`. -/
theorem card_assortmentSupport_le {K : ℕ} (n : Fin K → ℕ) :
    (assortmentSupport n).card ≤ K := by
  simpa [assortmentSupport_def] using
    (Finset.card_filter_le Finset.univ (fun i ↦ n i ≠ 0)).trans_eq (Finset.card_fin K)

/-- Decrementing type `i` by `1` either removes `i` from the support when `n i ≤ 1` or leaves
the support unchanged when `1 < n i`. -/
theorem assortmentSupport_update_sub_one {K : ℕ} (n : Fin K → ℕ) (i : Fin K) :
    assortmentSupport (Function.update n i (n i - 1)) =
      if n i ≤ 1 then (assortmentSupport n).erase i else assortmentSupport n := by
  split_ifs with h <;> ext j <;> by_cases hj : j = i
  · subst hj
    simp only [mem_assortmentSupport, Function.update_self, ne_eq, not_true_eq_false,
      Finset.mem_erase, false_and, iff_false, not_not]
    omega
  · simp [hj]
  · subst hj
    simp only [mem_assortmentSupport, Function.update_self, ne_eq]
    omega
  · simp [hj]

/-- Decrementing one coordinate never increases the support cardinality. -/
theorem card_assortmentSupport_update_sub_one_le {K : ℕ} (n : Fin K → ℕ) (i : Fin K) :
    (assortmentSupport (Function.update n i (n i - 1))).card ≤ (assortmentSupport n).card := by
  rw [assortmentSupport_update_sub_one]
  split_ifs
  · exact Finset.card_erase_le
  · exact le_rfl

/-- Total stock is zero if and only if the assortment support is empty. -/
theorem sum_eq_zero_iff_assortmentSupport_eq_empty {K : ℕ} (n : Fin K → ℕ) :
    ∑ i, n i = 0 ↔ assortmentSupport n = ∅ := by
  rw [Finset.sum_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  simp

/-- Permuting goodie types transforms `assortmentSupport` by the inverse permutation. -/
theorem assortmentSupport_comp_equiv {K : ℕ} (n : Fin K → ℕ) (σ : Fin K ≃ Fin K) :
    assortmentSupport (n ∘ σ) = (assortmentSupport n).map σ.symm.toEmbedding := by
  ext i
  simp only [mem_assortmentSupport, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hi ↦ ⟨σ i, hi, σ.symm_apply_apply i⟩, fun ⟨j, hj, h⟩ ↦ h ▸ by simpa using hj⟩

/-- Permuting goodie types preserves the cardinality of `assortmentSupport`. -/
@[simp]
theorem card_assortmentSupport_comp_equiv {K : ℕ} (n : Fin K → ℕ) (σ : Fin K ≃ Fin K) :
    (assortmentSupport (n ∘ σ)).card = (assortmentSupport n).card := by
  rw [assortmentSupport_comp_equiv, Finset.card_map]

/-! ### One-step transition PMF, kernel, and path law -/

/-- Uniform probability mass function on the nonempty support of an assortment `n`. -/
def assortmentChoicePMF {K : ℕ} (n : Fin K → ℕ) (h : 0 < (assortmentSupport n).card) :
    PMF (Fin K) :=
  PMF.ofFinset
    (fun i ↦ if i ∈ assortmentSupport n then ((assortmentSupport n).card : ℝ≥0∞)⁻¹ else 0)
    (assortmentSupport n)
    (by
      have hne : (assortmentSupport n).card ≠ 0 := h.ne'
      calc
        ∑ i ∈ assortmentSupport n,
            (if i ∈ assortmentSupport n then ((assortmentSupport n).card : ℝ≥0∞)⁻¹ else 0)
          = ∑ _i ∈ assortmentSupport n, ((assortmentSupport n).card : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
        _ = ((assortmentSupport n).card : ℝ≥0∞) * ((assortmentSupport n).card : ℝ≥0∞)⁻¹ := by
            simp
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
    (fun _ hi ↦ ite_eq_right hi)

/-- Pointwise evaluation of `assortmentChoicePMF`. -/
@[simp]
theorem assortmentChoicePMF_apply {K : ℕ} (n : Fin K → ℕ)
    (h : 0 < (assortmentSupport n).card) (i : Fin K) :
    assortmentChoicePMF n h i =
      if i ∈ assortmentSupport n then ((assortmentSupport n).card : ℝ≥0∞)⁻¹ else 0 := rfl

/-- The measure associated with `assortmentChoicePMF` equals `Measure.uniformOfFinset`. -/
theorem assortmentChoicePMF_toMeasure {K : ℕ} (n : Fin K → ℕ)
    (h : 0 < (assortmentSupport n).card) :
    (assortmentChoicePMF n h).toMeasure = Measure.uniformOfFinset (assortmentSupport n) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    assortmentChoicePMF_apply, Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

/-- One-step transition PMF of Model $\mathcal{M}$ from state `n`: if at least two types have
positive stock, pick one uniformly from `assortmentSupport n` and decrement it by `1`; otherwise
absorb at `n`. -/
def assortmentStepPMF {K : ℕ} (n : Fin K → ℕ) : PMF (Fin K → ℕ) :=
  if h : 1 < (assortmentSupport n).card then
    (assortmentChoicePMF n (Nat.zero_lt_of_lt h)).map (fun i ↦ Function.update n i (n i - 1))
  else
    PMF.pure n

/-- Definitional unfolding of `assortmentStepPMF`. -/
theorem assortmentStepPMF_def {K : ℕ} (n : Fin K → ℕ) :
    assortmentStepPMF n =
      if h : 1 < (assortmentSupport n).card then
        (assortmentChoicePMF n (Nat.zero_lt_of_lt h)).map (fun i ↦ Function.update n i (n i - 1))
      else
        PMF.pure n := rfl

/-- When at most one type has positive stock, `assortmentStepPMF n` is the point mass at `n`. -/
theorem assortmentStepPMF_of_card_le_one {K : ℕ} {n : Fin K → ℕ}
    (h : (assortmentSupport n).card ≤ 1) :
    assortmentStepPMF n = PMF.pure n := by
  rw [assortmentStepPMF_def, dite_eq_right (Nat.not_lt.mpr h)]

/-- When at least two types have positive stock, `assortmentStepPMF n` pushes the uniform choice
on `assortmentSupport n` through single-coordinate decrement. -/
theorem assortmentStepPMF_of_one_lt_card {K : ℕ} {n : Fin K → ℕ}
    (h : 1 < (assortmentSupport n).card) :
    assortmentStepPMF n =
      (assortmentChoicePMF n (Nat.zero_lt_of_lt h)).map
        (fun i ↦ Function.update n i (n i - 1)) := by
  rw [assortmentStepPMF_def, dite_eq_left h]

/-- Decrementing distinct positive coordinates of `n` produces distinct states. -/
theorem update_sub_one_injective {K : ℕ} (n : Fin K → ℕ) :
    Set.InjOn (fun i ↦ Function.update n i (n i - 1)) (assortmentSupport n) := by
  intro i hi j hj hij
  by_contra hne
  have hval := congrFun hij i
  dsimp only at hval
  rw [Function.update_self, Function.update_of_ne hne] at hval
  have hni : n i ≠ 0 := mem_assortmentSupport.mp hi
  omega

/-- Probability mass assigned by `assortmentStepPMF n` to decrementing a supported coordinate `i`
when `1 < (assortmentSupport n).card`. -/
@[simp]
theorem assortmentStepPMF_apply_update_sub_one {K : ℕ} {n : Fin K → ℕ}
    (h : 1 < (assortmentSupport n).card) {i : Fin K} (hi : i ∈ assortmentSupport n) :
    assortmentStepPMF n (Function.update n i (n i - 1)) =
      ((assortmentSupport n).card : ℝ≥0∞)⁻¹ := by
  rw [assortmentStepPMF_of_one_lt_card h, PMF.map_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans ?_
  · by_cases hjs : j ∈ assortmentSupport n
    · have hne : Function.update n i (n i - 1) ≠ Function.update n j (n j - 1) :=
        fun heq ↦ hj (update_sub_one_injective n hjs hi heq.symm)
      simp [hne]
    · simp [hjs]
  · simp [hi]

/-- Characterization of states given zero transition probability by `assortmentStepPMF n`. -/
theorem assortmentStepPMF_apply_eq_zero_iff {K : ℕ} {n y : Fin K → ℕ} :
    assortmentStepPMF n y = 0 ↔
      if 1 < (assortmentSupport n).card then
        ∀ i ∈ assortmentSupport n, y ≠ Function.update n i (n i - 1)
      else
        y ≠ n := by
  by_cases h : 1 < (assortmentSupport n).card
  · simp only [assortmentStepPMF_of_one_lt_card h, ite_eq_left h, PMF.map_apply, tsum_eq_zero_iff]
    constructor
    · intro hz i hi hy
      have hi0 := hz i
      simp [hy, hi, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top] at hi0
    · intro hy j
      by_cases heq : y = Function.update n j (n j - 1)
      · by_cases hjs : j ∈ assortmentSupport n
        · exact False.elim (hy j hjs heq)
        · simp [heq, hjs]
      · simp [heq]
  · simp only [assortmentStepPMF_of_card_le_one (Nat.not_lt.mp h), ite_eq_right h, PMF.pure_apply]
    split_ifs with hy <;> simp [hy]

/-- A state unreachable in one step from `n` receives transition probability `0`. -/
theorem assortmentStepPMF_apply_eq_zero {K : ℕ} {n y : Fin K → ℕ}
    (h1 : 1 < (assortmentSupport n).card →
      ∀ i ∈ assortmentSupport n, y ≠ Function.update n i (n i - 1))
    (h0 : (assortmentSupport n).card ≤ 1 → y ≠ n) :
    assortmentStepPMF n y = 0 := by
  rw [assortmentStepPMF_apply_eq_zero_iff]
  split_ifs with h
  · exact h1 h
  · exact h0 (Nat.not_lt.mp h)

/-- One-step Markov transition kernel of Model $\mathcal{M}$ on `Fin K → ℕ`. -/
def assortmentKernel (K : ℕ) : Kernel (Fin K → ℕ) (Fin K → ℕ) :=
  Kernel.ofPMF (assortmentStepPMF (K := K))

/-- Definitional unfolding of `assortmentKernel`. -/
theorem assortmentKernel_def (K : ℕ) :
    assortmentKernel K = Kernel.ofPMF (assortmentStepPMF (K := K)) := rfl

/-- `assortmentKernel K` is a Markov kernel. -/
instance instIsMarkovKernelAssortmentKernel (K : ℕ) : IsMarkovKernel (assortmentKernel K) := by
  rw [assortmentKernel_def]
  infer_instance

/-- Row evaluation of `assortmentKernel K` as the measure of `assortmentStepPMF n`. -/
theorem assortmentKernel_apply {K : ℕ} (n : Fin K → ℕ) :
    assortmentKernel K n = (assortmentStepPMF n).toMeasure := by
  rw [assortmentKernel_def, Kernel.ofPMF_apply]

/-- Singleton transition mass of `assortmentKernel K` equals `assortmentStepPMF n y`. -/
@[simp]
theorem assortmentKernel_apply_singleton {K : ℕ} (n y : Fin K → ℕ) :
    assortmentKernel K n {y} = assortmentStepPMF n y := by
  rw [assortmentKernel_def, Kernel.ofPMF_apply_singleton]

/-- When `1 < (assortmentSupport n).card`, `assortmentKernel K n` pushes
`Measure.uniformOfFinset (assortmentSupport n)` through single-coordinate decrement. -/
theorem assortmentKernel_apply_of_one_lt_card {K : ℕ} {n : Fin K → ℕ}
    (h : 1 < (assortmentSupport n).card) :
    assortmentKernel K n =
      (Measure.uniformOfFinset (assortmentSupport n)).map
        (fun i ↦ Function.update n i (n i - 1)) := by
  rw [assortmentKernel_apply, assortmentStepPMF_of_one_lt_card h,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _), assortmentChoicePMF_toMeasure]

/-- Permuting goodie types commutes with the transition kernel `assortmentKernel K`. -/
theorem assortmentKernel_map_comp_equiv {K : ℕ} (σ : Fin K ≃ Fin K) (n : Fin K → ℕ) :
    (assortmentKernel K n).map (fun x ↦ x ∘ σ) = assortmentKernel K (n ∘ σ) := by
  rw [assortmentKernel_apply, assortmentKernel_apply,
    PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.toMeasure_inj]
  ext y
  by_cases h : 1 < (assortmentSupport n).card
  · have hσ : 1 < (assortmentSupport (n ∘ σ)).card := by simpa using h
    rw [assortmentStepPMF_of_one_lt_card h, assortmentStepPMF_of_one_lt_card hσ, PMF.map_comp,
      PMF.map_apply, PMF.map_apply]
    simp only [Function.comp_apply]
    refine (tsum_congr fun i ↦ ?_).trans (Equiv.tsum_eq σ.symm _)
    have hupd : (Function.update n i (n i - 1)) ∘ σ =
        Function.update (n ∘ σ) (σ.symm i) ((n ∘ σ) (σ.symm i) - 1) := by
      ext k
      by_cases hk : σ k = i
      · have hks : k = σ.symm i := by simp [← hk]
        subst hks; simp
      · have hks : k ≠ σ.symm i := fun heq ↦ hk (by simp [heq])
        simp [hk, hks]
    have hmem : σ.symm i ∈ assortmentSupport (n ∘ σ) ↔ i ∈ assortmentSupport n := by
      simp [mem_assortmentSupport]
    simp only [hupd, assortmentChoicePMF_apply, card_assortmentSupport_comp_equiv, hmem]
    split_ifs <;> simp_all [Function.comp_apply]
  · have hσ : ¬ 1 < (assortmentSupport (n ∘ σ)).card := by simpa using h
    rw [assortmentStepPMF_of_card_le_one (Nat.not_lt.mp h),
      assortmentStepPMF_of_card_le_one (Nat.not_lt.mp hσ)]
    simp [PMF.pure_map]

/-- The path law on `ℕ → Fin K → ℕ` of Model $\mathcal{M}$ started from initial assortment `n₀`. -/
def assortmentLaw {K : ℕ} (n₀ : Fin K → ℕ) : Measure (ℕ → Fin K → ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac n₀) (assortmentKernel K)

/-- Definitional unfolding of `assortmentLaw`. -/
theorem assortmentLaw_def {K : ℕ} (n₀ : Fin K → ℕ) :
    assortmentLaw n₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac n₀) (assortmentKernel K) := rfl

/-- `assortmentLaw n₀` is a probability measure. -/
instance instIsProbabilityMeasureAssortmentLaw {K : ℕ} (n₀ : Fin K → ℕ) :
    IsProbabilityMeasure (assortmentLaw n₀) := by
  rw [assortmentLaw_def]
  infer_instance

/-- Permuting goodie types preserves the Markov-chain path law `assortmentLaw`. -/
theorem assortmentLaw_map_comp_equiv {K : ℕ} (n₀ : Fin K → ℕ) (σ : Fin K ≃ Fin K) :
    (assortmentLaw n₀).map (fun ω t ↦ (ω t) ∘ σ) = assortmentLaw (n₀ ∘ σ) := by
  rw [assortmentLaw_def, assortmentLaw_def,
    Measure.markovChainLaw_map_comp (Measure.dirac n₀) (assortmentKernel K)
      (assortmentKernel K) (measurable_of_countable _) (assortmentKernel_map_comp_equiv σ),
    Measure.map_dirac' (measurable_of_countable _) n₀]

/-! ### Valid steps and deterministic path invariants -/

/-- One-step admissibility in Model $\mathcal{M}$: if at least two types have positive stock in
`x`, `y` decrements one supported type by `1`; otherwise `y = x`. -/
def ValidStep {K : ℕ} (x y : Fin K → ℕ) : Prop :=
  if 1 < (assortmentSupport x).card then
    ∃ i ∈ assortmentSupport x, y = Function.update x i (x i - 1)
  else
    y = x

/-- Definitional unfolding of `ValidStep`. -/
theorem validStep_def {K : ℕ} (x y : Fin K → ℕ) :
    ValidStep x y ↔
      if 1 < (assortmentSupport x).card then
        ∃ i ∈ assortmentSupport x, y = Function.update x i (x i - 1)
      else
        y = x := Iff.rfl

/-- `ValidStep x y` characterizes positive transition probability in `assortmentStepPMF`. -/
theorem validStep_iff_assortmentStepPMF_ne_zero {K : ℕ} (x y : Fin K → ℕ) :
    ValidStep x y ↔ assortmentStepPMF x y ≠ 0 := by
  rw [ne_eq, assortmentStepPMF_apply_eq_zero_iff, validStep_def]
  split_ifs <;> simp

/-- A path `ω : ℕ → Fin K → ℕ` is valid from `n₀` if `ω 0 = n₀` and every consecutive pair is a
valid step of Model $\mathcal{M}$. -/
def ValidPath {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K → ℕ) : Prop :=
  ω 0 = n₀ ∧ ∀ t, ValidStep (ω t) (ω (t + 1))

/-- Definitional unfolding of `ValidPath`. -/
theorem validPath_def {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K → ℕ) :
    ValidPath n₀ ω ↔ ω 0 = n₀ ∧ ∀ t, ValidStep (ω t) (ω (t + 1)) := Iff.rfl

/-- Almost every trajectory under `assortmentLaw n₀` is a `ValidPath` from `n₀`. -/
theorem ae_validPath_assortmentLaw {K : ℕ} (n₀ : Fin K → ℕ) :
    ∀ᵐ ω ∂(assortmentLaw n₀), ValidPath n₀ ω := by
  have h0 : ∀ᵐ ω ∂(assortmentLaw n₀), ω 0 = n₀ := by
    rw [assortmentLaw_def]
    exact markovChainLaw_dirac_ae_apply_zero (assortmentKernel K) n₀
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂(assortmentLaw n₀), ValidStep (ω t) (ω (t + 1)) := by
    intro t
    have hS : MeasurableSet {p : (Fin K → ℕ) × (Fin K → ℕ) | ValidStep p.1 p.2} :=
      (Set.to_countable _).measurableSet
    have hpair : Measurable (fun ω : ℕ → Fin K → ℕ ↦ (ω t, ω (t + 1))) := by fun_prop
    rw [← ae_map_iff hpair.aemeasurable hS, assortmentLaw_def, markovChainLaw_map_pair_succ]
    refine (Measure.ae_compProd_iff hS).2 (ae_of_all _ fun x ↦ ?_)
    rw [ae_iff, assortmentKernel_apply,
      PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet, Set.disjoint_left]
    intro y hy
    simpa [PMF.mem_support_iff, validStep_iff_assortmentStepPMF_ne_zero] using hy
  filter_upwards [h0, ae_all_iff.2 hstep] with ω hω0 hωs
  exact ⟨hω0, hωs⟩

/-- A valid step decreases stocks coordinatewise. -/
theorem ValidStep.le {K : ℕ} {x y : Fin K → ℕ} (h : ValidStep x y) : y ≤ x := by
  intro j
  rw [validStep_def] at h
  split_ifs at h with hs
  · rcases h with ⟨i, _, rfl⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · simp [h]

/-- A valid step never increases the support size. -/
theorem ValidStep.card_support_le {K : ℕ} {x y : Fin K → ℕ} (h : ValidStep x y) :
    (assortmentSupport y).card ≤ (assortmentSupport x).card := by
  rw [validStep_def] at h
  split_ifs at h
  · rcases h with ⟨i, _, rfl⟩
    exact card_assortmentSupport_update_sub_one_le x i
  · subst h
    exact le_rfl

/-- Before absorption (`1 < (assortmentSupport x).card`), a valid step reduces total stock by
exactly `1`. -/
theorem ValidStep.sum_add_one {K : ℕ} {x y : Fin K → ℕ} (h : ValidStep x y)
    (hs : 1 < (assortmentSupport x).card) :
    (∑ i, y i) + 1 = ∑ i, x i := by
  rw [validStep_def, ite_eq_left hs] at h
  rcases h with ⟨i, hi, rfl⟩
  have hxi : 0 < x i := Nat.pos_of_ne_zero (mem_assortmentSupport.mp hi)
  have hsum : ∑ j, Function.update x i (x i - 1) j + 1 =
      (∑ j ∈ Finset.univ.erase i, Function.update x i (x i - 1) j) + (x i - 1) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    ring
  rw [hsum]
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update x i (x i - 1) j =
      ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [herase, add_assoc, Nat.sub_add_cancel hxi,
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]

/-- Once at most one type has positive stock, any valid step stays fixed. -/
theorem ValidStep.eq_of_card_le_one {K : ℕ} {x y : Fin K → ℕ} (h : ValidStep x y)
    (hs : (assortmentSupport x).card ≤ 1) : y = x := by
  rw [validStep_def, ite_eq_right (Nat.not_lt.mpr hs)] at h
  exact h

/-- A valid path is coordinatewise nonincreasing in time. -/
theorem ValidPath.antitone {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : Antitone ω :=
  antitone_nat_of_succ_le fun t ↦ (hω.2 t).le

/-- Each individual coordinate along a valid path is nonincreasing in time. -/
theorem ValidPath.coord_antitone {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) (i : Fin K) : Antitone (fun t ↦ ω t i) :=
  fun _ _ hst ↦ hω.antitone hst i

/-- The support cardinality along a valid path is nonincreasing in time. -/
theorem ValidPath.card_support_antitone {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : Antitone (fun t ↦ (assortmentSupport (ω t)).card) :=
  antitone_nat_of_succ_le fun t ↦ (hω.2 t).card_support_le

/-- Sum conservation while `1 < (assortmentSupport (ω s)).card` for all `s < t`. -/
theorem ValidPath.sum_add_eq_of_forall_one_lt_card {K : ℕ} {n₀ : Fin K → ℕ}
    {ω : ℕ → Fin K → ℕ} (hω : ValidPath n₀ ω) {t : ℕ}
    (ht : ∀ s < t, 1 < (assortmentSupport (ω s)).card) :
    (∑ i, ω t i) + t = ∑ i, n₀ i := by
  induction t with
  | zero => simp [hω.1]
  | succ t ih =>
    have iht := ih fun s hs ↦ ht s (Nat.lt_succ_of_lt hs)
    have hstep := (hω.2 t).sum_add_one (ht t (Nat.lt_succ_self t))
    omega

/-- Once a valid path reaches support cardinality at most `1`, it remains constant thereafter. -/
theorem ValidPath.eq_of_card_le_one {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) {t₀ : ℕ} (hs : (assortmentSupport (ω t₀)).card ≤ 1)
    {t : ℕ} (ht : t₀ ≤ t) : ω t = ω t₀ := by
  induction t with
  | zero =>
    obtain rfl : t₀ = 0 := Nat.le_zero.mp ht
    rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · rfl
    · have ih' := ih (Nat.lt_succ_iff.mp hlt)
      exact ((hω.2 t).eq_of_card_le_one (ih' ▸ hs)).trans ih'

/-- Every valid path from `n₀` reaches support cardinality at most `1` by time `∑ i, n₀ i`. -/
theorem ValidPath.card_support_sum_le_one {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : (assortmentSupport (ω (∑ i, n₀ i))).card ≤ 1 := by
  by_contra hgt
  have hlt : 1 < (assortmentSupport (ω (∑ i, n₀ i))).card := Nat.lt_of_not_le hgt
  have hsum := hω.sum_add_eq_of_forall_one_lt_card fun s hs ↦
    lt_of_lt_of_le hlt (hω.card_support_antitone hs.le)
  have hzero : ∑ i, ω (∑ j, n₀ j) i = 0 := by omega
  rw [sum_eq_zero_iff_assortmentSupport_eq_empty] at hzero
  simp [hzero] at hlt

/-- Shifting a valid path by one step gives a valid path from `ω 1`. -/
theorem ValidPath.shift {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : ValidPath (ω 1) (TauCeti.Probability.shift (Fin K → ℕ) ω) :=
  ⟨rfl, fun t ↦ hω.2 (t + 1)⟩

/-- Shifting a valid path by `k` steps gives a valid path from `ω k`. -/
theorem ValidPath.shift_iterate {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) (k : ℕ) :
    ValidPath (ω k) ((TauCeti.Probability.shift (Fin K → ℕ))^[k] ω) := by
  refine ⟨by simp, fun t ↦ ?_⟩
  simpa [shift_iterate_apply, Nat.add_assoc, Nat.add_comm 1 k] using hω.2 (t + k)

/-! ### Happy and unhappy attendee counts -/

/-- Number of happy attendees along path `ω`: the first time at which at most one goodie type
remains with positive stock. -/
def happyCount {K : ℕ} (ω : ℕ → Fin K → ℕ) : ℕ :=
  sInf {t : ℕ | (assortmentSupport (ω t)).card ≤ 1}

/-- Definitional unfolding of `happyCount`. -/
theorem happyCount_def {K : ℕ} (ω : ℕ → Fin K → ℕ) :
    happyCount ω = sInf {t : ℕ | (assortmentSupport (ω t)).card ≤ 1} := rfl

/-- Extended-valued stopping time for `happyCount`, taking `⊤` when no step reaches support size
at most `1`. -/
def happyStoppingTime {K : ℕ} : (ℕ → Fin K → ℕ) → WithTop ℕ :=
  hittingAfter (fun t ω ↦ ω t) {n : Fin K → ℕ | (assortmentSupport n).card ≤ 1} 0

/-- Definitional unfolding of `happyStoppingTime`. -/
theorem happyStoppingTime_def {K : ℕ} :
    happyStoppingTime (K := K) =
      hittingAfter (fun t ω ↦ ω t) {n : Fin K → ℕ | (assortmentSupport n).card ≤ 1} 0 := rfl

/-- `happyStoppingTime` agrees with `(happyCount ω : WithTop ℕ)` whenever termination occurs, and
its `untopD 0` recovers `happyCount` everywhere. -/
theorem happyStoppingTime_untopD {K : ℕ} (ω : ℕ → Fin K → ℕ) :
    (happyStoppingTime ω).untopD 0 = happyCount ω := by
  classical
  rw [happyStoppingTime_def, hittingAfter_def, happyCount_def]
  simp only [Nat.zero_le, true_and]
  split_ifs with h
  · rfl
  · have hempty : {t : ℕ | (assortmentSupport (ω t)).card ≤ 1} = ∅ := by
      ext t
      simpa using fun ht ↦ h ⟨t, ht⟩
    simp [hempty]

/-- `happyStoppingTime` is a stopping time for the natural filtration `Filtration.piLE`. -/
theorem isStoppingTime_happyCount {K : ℕ} :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin K → ℕ)) (happyStoppingTime (K := K)) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (Set.to_countable _).measurableSet

/-- `happyCount` is measurable on path space `ℕ → Fin K → ℕ`. -/
theorem measurable_happyCount {K : ℕ} :
    Measurable (happyCount (K := K)) := by
  have heq : happyCount (K := K) = fun ω ↦ (happyStoppingTime ω).untopD 0 :=
    funext fun ω ↦ (happyStoppingTime_untopD ω).symm
  rw [heq]
  exact (measurable_of_countable (fun x : WithTop ℕ ↦ x.untopD 0)).comp
    isStoppingTime_happyCount.measurable'

/-- On every valid path from `n₀`, `happyCount ω ≤ ∑ i, n₀ i`. -/
theorem happyCount_le_sum_of_validPath {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : happyCount ω ≤ ∑ i, n₀ i :=
  Nat.sInf_le hω.card_support_sum_le_one

/-- If at most one goodie type is initially positive, there are zero happy attendees. -/
theorem happyCount_eq_zero_of_card_le_one {K : ℕ} {ω : ℕ → Fin K → ℕ}
    (h : (assortmentSupport (ω 0)).card ≤ 1) : happyCount ω = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le h)

/-- On every valid path from `n₀`, at time `happyCount ω` at most one goodie type remains. -/
theorem card_assortmentSupport_happyCount_le_one_of_validPath {K : ℕ} {n₀ : Fin K → ℕ}
    {ω : ℕ → Fin K → ℕ} (hω : ValidPath n₀ ω) :
    (assortmentSupport (ω (happyCount ω))).card ≤ 1 := by
  rw [happyCount_def]
  exact Nat.sInf_mem (s := {t : ℕ | (assortmentSupport (ω t)).card ≤ 1})
    ⟨∑ i, n₀ i, hω.card_support_sum_le_one⟩

/-- Strictly before `happyCount ω`, at least two goodie types have positive stock. -/
theorem one_lt_card_assortmentSupport_of_lt_happyCount {K : ℕ} {ω : ℕ → Fin K → ℕ}
    {t : ℕ} (ht : t < happyCount ω) : 1 < (assortmentSupport (ω t)).card := by
  by_contra hle
  exact (Nat.sInf_le (Nat.not_lt.mp hle)).not_gt ht

private lemma sInf_nat_shift {P : ℕ → Prop} (hex : ∃ t, P t) (h0 : ¬ P 0) :
    sInf {t : ℕ | P t} = 1 + sInf {t : ℕ | P (t + 1)} := by
  let S : Set ℕ := {t : ℕ | P t}
  let T : Set ℕ := {t : ℕ | P (t + 1)}
  have hT : T.Nonempty := by
    rcases hex with ⟨t, ht⟩
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact False.elim (h0 ht)
    · exact ⟨t - 1, by simpa [T, Nat.sub_add_cancel hpos] using ht⟩
  have h1 : sInf S ≤ 1 + sInf T := by
    have hm : P (sInf T + 1) := Nat.sInf_mem hT
    simpa [Nat.add_comm] using Nat.sInf_le (s := S) hm
  have h2 : 1 + sInf T ≤ sInf S := by
    have hm : P (sInf S) := Nat.sInf_mem hex
    have hpos : 0 < sInf S := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ hm)
    have hle : sInf T ≤ sInf S - 1 := Nat.sInf_le (by simpa [T, Nat.sub_add_cancel hpos] using hm)
    omega
  exact le_antisymm h1 h2

/-- General shift identity for `happyCount` when termination occurs and `1 < card support (ω 0)`. -/
theorem happyCount_shift_of_exists {K : ℕ} {ω : ℕ → Fin K → ℕ}
    (hex : ∃ t, (assortmentSupport (ω t)).card ≤ 1)
    (h : 1 < (assortmentSupport (ω 0)).card) :
    happyCount ω = 1 + happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) := by
  simpa [happyCount_def, shift_apply] using sInf_nat_shift hex (Nat.not_le.mpr h)

/-- One-step shift recurrence for `happyCount` along a valid path with at least two initially
positive types. -/
theorem happyCount_shift_of_one_lt_card {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) (h : 1 < (assortmentSupport (ω 0)).card) :
    happyCount ω = 1 + happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) :=
  happyCount_shift_of_exists ⟨∑ i, n₀ i, hω.card_support_sum_le_one⟩ h

/-- Number of unhappy attendees along path `ω`: the total initial stock minus `happyCount ω`. -/
def unhappyCount {K : ℕ} (ω : ℕ → Fin K → ℕ) : ℕ :=
  (∑ i, ω 0 i) - happyCount ω

/-- Definitional unfolding of `unhappyCount`. -/
theorem unhappyCount_def {K : ℕ} (ω : ℕ → Fin K → ℕ) :
    unhappyCount ω = (∑ i, ω 0 i) - happyCount ω := rfl

/-- `unhappyCount` is measurable on path space `ℕ → Fin K → ℕ`. -/
theorem measurable_unhappyCount {K : ℕ} :
    Measurable (unhappyCount (K := K)) := by
  have hsum : Measurable (fun ω : ℕ → Fin K → ℕ ↦ ∑ i, ω 0 i) :=
    (measurable_of_countable (fun n : Fin K → ℕ ↦ ∑ i, n i)).comp (measurable_pi_apply 0)
  have hsub : Measurable (fun p : ℕ × ℕ ↦ p.1 - p.2) := measurable_of_countable _
  exact hsub.comp (hsum.prodMk measurable_happyCount)

/-- Along any valid path, `unhappyCount ω` equals the total stock remaining at time
`happyCount ω`. -/
theorem unhappyCount_eq_sum_remaining_of_validPath {K : ℕ} {n₀ : Fin K → ℕ}
    {ω : ℕ → Fin K → ℕ} (hω : ValidPath n₀ ω) :
    unhappyCount ω = ∑ i, ω (happyCount ω) i := by
  have hcons := hω.sum_add_eq_of_forall_one_lt_card fun _ hs ↦
    one_lt_card_assortmentSupport_of_lt_happyCount hs
  rw [unhappyCount_def, hω.1]
  omega

/-- Almost surely under `assortmentLaw n₀`, `unhappyCount ω` equals the total stock remaining at
time `happyCount ω`. -/
theorem ae_unhappyCount_eq_sum_remaining {K : ℕ} (n₀ : Fin K → ℕ) :
    ∀ᵐ ω ∂(assortmentLaw n₀), unhappyCount ω = ∑ i, ω (happyCount ω) i :=
  (ae_validPath_assortmentLaw n₀).mono fun _ hω ↦
    unhappyCount_eq_sum_remaining_of_validPath hω

/-! ### Expected happy/unhappy counts, recurrence, and permutation symmetry -/

/-- Expected number of happy attendees `h(n₀)` starting from initial assortment `n₀`. -/
def expectedHappy {K : ℕ} (n₀ : Fin K → ℕ) : ℝ :=
  ∫ ω, (happyCount ω : ℝ) ∂(assortmentLaw n₀)

/-- Definitional unfolding of `expectedHappy`. -/
theorem expectedHappy_def {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedHappy n₀ = ∫ ω, (happyCount ω : ℝ) ∂(assortmentLaw n₀) := rfl

/-- Expected number of unhappy attendees `E[u(n₀)]` starting from initial assortment `n₀`. -/
def expectedUnhappy {K : ℕ} (n₀ : Fin K → ℕ) : ℝ :=
  ∫ ω, (unhappyCount ω : ℝ) ∂(assortmentLaw n₀)

/-- Definitional unfolding of `expectedUnhappy`. -/
theorem expectedUnhappy_def {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedUnhappy n₀ = ∫ ω, (unhappyCount ω : ℝ) ∂(assortmentLaw n₀) := rfl

private lemma integrable_nat_of_ae_le {K : ℕ} (n₀ : Fin K → ℕ) {f : (ℕ → Fin K → ℕ) → ℕ}
    (hf : Measurable f) (hb : ∀ᵐ ω ∂(assortmentLaw n₀), f ω ≤ ∑ i, n₀ i) :
    Integrable (fun ω ↦ (f ω : ℝ)) (assortmentLaw n₀) := by
  refine ⟨((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp hf).aestronglyMeasurable,
    .of_bounded (C := (∑ i, n₀ i : ℝ)) ?_⟩
  filter_upwards [hb] with ω hω
  rw [Real.norm_natCast]
  exact_mod_cast hω

/-- `(happyCount · : ℝ)` is integrable under `assortmentLaw n₀`. -/
theorem integrable_happyCount {K : ℕ} (n₀ : Fin K → ℕ) :
    Integrable (fun ω ↦ (happyCount ω : ℝ)) (assortmentLaw n₀) :=
  integrable_nat_of_ae_le n₀ measurable_happyCount
    ((ae_validPath_assortmentLaw n₀).mono fun _ hω ↦ happyCount_le_sum_of_validPath hω)

/-- `(unhappyCount · : ℝ)` is integrable under `assortmentLaw n₀`. -/
theorem integrable_unhappyCount {K : ℕ} (n₀ : Fin K → ℕ) :
    Integrable (fun ω ↦ (unhappyCount ω : ℝ)) (assortmentLaw n₀) :=
  integrable_nat_of_ae_le n₀ measurable_unhappyCount
    ((ae_validPath_assortmentLaw n₀).mono fun _ hω ↦ by
      rw [unhappyCount_def, hω.1]
      exact Nat.sub_le _ _)

/-- Expected happy count is nonnegative. -/
theorem expectedHappy_nonneg {K : ℕ} (n₀ : Fin K → ℕ) : 0 ≤ expectedHappy n₀ :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Expected unhappy count is nonnegative. -/
theorem expectedUnhappy_nonneg {K : ℕ} (n₀ : Fin K → ℕ) : 0 ≤ expectedUnhappy n₀ :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Expected happy count is bounded above by the total initial stock. -/
theorem expectedHappy_le_sum {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedHappy n₀ ≤ (∑ i, n₀ i : ℝ) := by
  calc
    expectedHappy n₀ ≤ ∫ _, (∑ i, n₀ i : ℝ) ∂(assortmentLaw n₀) := by
      refine integral_mono_ae (integrable_happyCount n₀) (integrable_const _) ?_
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      exact_mod_cast happyCount_le_sum_of_validPath hω
    _ = (∑ i, n₀ i : ℝ) := by simp

/-- Conservation of total attendees in expectation: `h(n₀) + E[u(n₀)] = ∑ i, n₀ i`. -/
theorem expectedHappy_add_expectedUnhappy {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedHappy n₀ + expectedUnhappy n₀ = (∑ i, n₀ i : ℝ) := by
  rw [expectedHappy_def, expectedUnhappy_def,
    ← integral_add (integrable_happyCount n₀) (integrable_unhappyCount n₀)]
  calc
    ∫ ω, ((happyCount ω : ℝ) + (unhappyCount ω : ℝ)) ∂(assortmentLaw n₀)
      = ∫ _, (∑ i, n₀ i : ℝ) ∂(assortmentLaw n₀) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
        rw [unhappyCount_def, hω.1]
        exact_mod_cast Nat.add_sub_cancel' (happyCount_le_sum_of_validPath hω)
    _ = (∑ i, n₀ i : ℝ) := by simp

/-- Base case of the recurrence for `h`: when at most one type has positive stock,
`expectedHappy n₀ = 0`. -/
theorem expectedHappy_of_card_support_le_one {K : ℕ} {n₀ : Fin K → ℕ}
    (h : (assortmentSupport n₀).card ≤ 1) : expectedHappy n₀ = 0 := by
  rw [expectedHappy_def]
  calc
    ∫ ω, (happyCount ω : ℝ) ∂(assortmentLaw n₀) = ∫ _, (0 : ℝ) ∂(assortmentLaw n₀) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      rw [happyCount_eq_zero_of_card_le_one (hω.1 ▸ h)]
      simp
    _ = 0 := integral_zero _ _

/-- General recursive equation for `h` when `1 < (assortmentSupport n₀).card`. -/
theorem expectedHappy_eq_one_add_avg {K : ℕ} {n₀ : Fin K → ℕ}
    (h : 1 < (assortmentSupport n₀).card) :
    expectedHappy n₀ = 1 + ((assortmentSupport n₀).card : ℝ)⁻¹ *
      ∑ i ∈ assortmentSupport n₀, expectedHappy (Function.update n₀ i (n₀ i - 1)) := by
  have hae : (fun ω ↦ (happyCount ω : ℝ)) =ᵐ[assortmentLaw n₀]
      fun ω ↦ 1 + (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ) := by
    filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
    rw [happyCount_shift_of_one_lt_card hω (hω.1 ▸ h)]
    push_cast
    rfl
  have hint_shift : Integrable
      (fun ω ↦ (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ))
      (assortmentLaw n₀) := by
    refine integrable_nat_of_ae_le n₀ (measurable_happyCount.comp measurable_shift) ?_
    filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
    have hrec := happyCount_shift_of_one_lt_card hω (hω.1 ▸ h)
    have hle := happyCount_le_sum_of_validPath hω
    omega
  have hlaw_shift : (assortmentLaw n₀).map (TauCeti.Probability.shift (Fin K → ℕ)) =
      (assortmentKernel K n₀).bind (assortmentKernel K).markovChainKernel := by
    have h1 : TauCeti.Probability.shift (Fin K → ℕ) =
        (TauCeti.Probability.shift (Fin K → ℕ))^[1] := (Function.iterate_one _).symm
    rw [h1, assortmentLaw_def, Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind (assortmentKernel K).measurable, Measure.markovChainLaw_eq_comp]
  have hint_map : Integrable (fun ω ↦ (happyCount ω : ℝ))
      ((assortmentKernel K n₀).bind (assortmentKernel K).markovChainKernel) := by
    rw [← hlaw_shift]
    exact (integrable_map_measure
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
        measurable_happyCount).aestronglyMeasurable
      measurable_shift.aemeasurable).mpr hint_shift
  have hshift_int :
      ∫ ω, (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ) ∂(assortmentLaw n₀) =
        ((assortmentSupport n₀).card : ℝ)⁻¹ *
          ∑ i ∈ assortmentSupport n₀, expectedHappy (Function.update n₀ i (n₀ i - 1)) := by
    calc
      ∫ ω, (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ) ∂(assortmentLaw n₀)
        = ∫ ω, (happyCount ω : ℝ)
            ∂((assortmentLaw n₀).map (TauCeti.Probability.shift (Fin K → ℕ))) :=
          (integral_map measurable_shift.aemeasurable
            ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
              measurable_happyCount).aestronglyMeasurable).symm
      _ = ∫ ω, (happyCount ω : ℝ)
            ∂((assortmentKernel K n₀).bind (assortmentKernel K).markovChainKernel) := by
          rw [hlaw_shift]
      _ = ∫ y, expectedHappy y ∂(assortmentKernel K n₀) := by
          simpa [Kernel.markovChainKernel_apply, assortmentLaw_def, expectedHappy_def] using
            Measure.integral_bind (assortmentKernel K).markovChainKernel.measurable.aemeasurable
              hint_map
      _ = ∫ i, expectedHappy (Function.update n₀ i (n₀ i - 1))
            ∂(Measure.uniformOfFinset (assortmentSupport n₀)) := by
          rw [assortmentKernel_apply_of_one_lt_card h,
            integral_map (measurable_of_countable _).aemeasurable
              (measurable_of_countable _).aestronglyMeasurable]
      _ = ((assortmentSupport n₀).card : ℝ)⁻¹ *
            ∑ i ∈ assortmentSupport n₀, expectedHappy (Function.update n₀ i (n₀ i - 1)) := by
          rw [Measure.uniformOfFinset, integral_finsetSum_measure]
          · simp [Finset.mul_sum, smul_eq_mul, ENNReal.toReal_inv]
          · intro i _
            exact (integrable_dirac (by simp)).smul_measure
              (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
  calc
    expectedHappy n₀ = ∫ ω, (1 + (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ))
        ∂(assortmentLaw n₀) := by
      rw [expectedHappy_def]
      exact integral_congr_ae hae
    _ = 1 + ∫ ω, (happyCount (TauCeti.Probability.shift (Fin K → ℕ) ω) : ℝ)
        ∂(assortmentLaw n₀) := by
      rw [integral_add (integrable_const _) hint_shift, integral_const]
      simp
    _ = 1 + ((assortmentSupport n₀).card : ℝ)⁻¹ *
          ∑ i ∈ assortmentSupport n₀, expectedHappy (Function.update n₀ i (n₀ i - 1)) := by
      rw [hshift_int]

/-- Expected happy count is invariant under permuting the goodie types. -/
theorem expectedHappy_comp_equiv {K : ℕ} (n₀ : Fin K → ℕ) (σ : Fin K ≃ Fin K) :
    expectedHappy (n₀ ∘ σ) = expectedHappy n₀ := by
  have hf : Measurable (fun (ω : ℕ → Fin K → ℕ) t ↦ (ω t) ∘ σ) :=
    Measurable.of_eval fun t ↦
      (measurable_of_countable (fun x : Fin K → ℕ ↦ x ∘ σ)).comp (measurable_pi_apply t)
  have hg : AEStronglyMeasurable (fun ω : ℕ → Fin K → ℕ ↦ (happyCount ω : ℝ))
      ((assortmentLaw n₀).map fun ω t ↦ (ω t) ∘ σ) :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      measurable_happyCount).aestronglyMeasurable
  rw [expectedHappy_def, ← assortmentLaw_map_comp_equiv n₀ σ, integral_map hf.aemeasurable hg]
  simp [happyCount_def, expectedHappy_def]

/-- Expected unhappy count is invariant under permuting the goodie types. -/
theorem expectedUnhappy_comp_equiv {K : ℕ} (n₀ : Fin K → ℕ) (σ : Fin K ≃ Fin K) :
    expectedUnhappy (n₀ ∘ σ) = expectedUnhappy n₀ := by
  have h1 := expectedHappy_add_expectedUnhappy (n₀ ∘ σ)
  have h2 := expectedHappy_add_expectedUnhappy n₀
  have hsum : (∑ i, ((n₀ ∘ σ) i : ℝ)) = ∑ i, (n₀ i : ℝ) := by
    simpa only [← Nat.cast_sum, Function.comp_apply] using
      congrArg (Nat.cast (R := ℝ)) (Equiv.sum_comp σ n₀)
  linarith [expectedHappy_comp_equiv n₀ σ]

/-! ### First emptying time, first emptying type, and strong Markov identity -/

/-- First emptying time $\tau$: the first time step at which some goodie type with positive initial
stock reaches stock `0`. -/
def firstEmptyTime {K : ℕ} (ω : ℕ → Fin K → ℕ) : ℕ :=
  sInf {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0}

/-- Definitional unfolding of `firstEmptyTime`. -/
theorem firstEmptyTime_def {K : ℕ} (ω : ℕ → Fin K → ℕ) :
    firstEmptyTime ω = sInf {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0} := rfl

/-- Extended-valued stopping time for `firstEmptyTime`, taking `⊤` when no initially positive type
ever empties. -/
def firstEmptyStoppingTime {K : ℕ} : (ℕ → Fin K → ℕ) → WithTop ℕ :=
  hittingAfter (fun t ω ↦ (ω 0, ω t))
    {p : (Fin K → ℕ) × (Fin K → ℕ) | ∃ i, 0 < p.1 i ∧ p.2 i = 0} 0

/-- Definitional unfolding of `firstEmptyStoppingTime`. -/
theorem firstEmptyStoppingTime_def {K : ℕ} :
    firstEmptyStoppingTime (K := K) =
      hittingAfter (fun t ω ↦ (ω 0, ω t))
        {p : (Fin K → ℕ) × (Fin K → ℕ) | ∃ i, 0 < p.1 i ∧ p.2 i = 0} 0 := rfl

/-- `firstEmptyStoppingTime` agrees with `(firstEmptyTime ω : WithTop ℕ)` whenever some initially
positive type empties, and its `untopD 0` equals `firstEmptyTime` everywhere. -/
theorem firstEmptyStoppingTime_untopD {K : ℕ} (ω : ℕ → Fin K → ℕ) :
    (firstEmptyStoppingTime ω).untopD 0 = firstEmptyTime ω := by
  classical
  rw [firstEmptyStoppingTime_def, hittingAfter_def, firstEmptyTime_def]
  simp only [Nat.zero_le, true_and, Set.mem_ofPred_eq]
  split_ifs with h
  · rfl
  · have hempty : {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0} = ∅ := by
      ext t
      simpa using fun i hi ht ↦ h ⟨t, i, hi, ht⟩
    simp [hempty]

/-- When some initially positive type empties along `ω`, `firstEmptyStoppingTime ω` equals
`(firstEmptyTime ω : WithTop ℕ)`. -/
theorem firstEmptyStoppingTime_eq_coe_of_exists {K : ℕ} {ω : ℕ → Fin K → ℕ}
    (hex : ∃ t i, 0 < ω 0 i ∧ ω t i = 0) :
    firstEmptyStoppingTime ω = (firstEmptyTime ω : WithTop ℕ) := by
  classical
  rw [firstEmptyStoppingTime_def, hittingAfter_def, firstEmptyTime_def]
  simp only [Nat.zero_le, true_and, Set.mem_ofPred_eq]
  exact dite_eq_left (by rcases hex with ⟨t, i, hi⟩; exact ⟨t, i, hi⟩)

/-- First emptying type $p$: the smallest index `i : Fin K` with positive initial stock that reaches
`0` at `firstEmptyTime ω`, defaulting to `⟨0, hK⟩` when no such index exists. -/
def firstEmptyType {K : ℕ} (hK : 0 < K) (ω : ℕ → Fin K → ℕ) : Fin K :=
  if h : (Finset.univ.filter
      (fun i : Fin K ↦ 0 < ω 0 i ∧ ω (firstEmptyTime ω) i = 0)).Nonempty then
    (Finset.univ.filter (fun i : Fin K ↦ 0 < ω 0 i ∧ ω (firstEmptyTime ω) i = 0)).min' h
  else
    ⟨0, hK⟩

/-- Definitional unfolding of `firstEmptyType`. -/
theorem firstEmptyType_def {K : ℕ} (hK : 0 < K) (ω : ℕ → Fin K → ℕ) :
    firstEmptyType hK ω =
      if h : (Finset.univ.filter
          (fun i : Fin K ↦ 0 < ω 0 i ∧ ω (firstEmptyTime ω) i = 0)).Nonempty then
        (Finset.univ.filter
          (fun i : Fin K ↦ 0 < ω 0 i ∧ ω (firstEmptyTime ω) i = 0)).min' h
      else
        ⟨0, hK⟩ := rfl

/-- `firstEmptyStoppingTime` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_firstEmptyTime {K : ℕ} :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin K → ℕ))
      (firstEmptyStoppingTime (K := K)) := by
  have hadapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ Fin K → ℕ))
      (fun t ω ↦ (ω 0, ω t)) := fun t ↦
    ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin K → ℕ) 0).mono
      (Filtration.piLE.mono (Nat.zero_le t)) le_rfl).prodMk
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin K → ℕ) t)
  exact hadapt.isStoppingTime_hittingAfter (Set.to_countable _).measurableSet

/-- `firstEmptyTime` is measurable on path space `ℕ → Fin K → ℕ`. -/
theorem measurable_firstEmptyTime {K : ℕ} :
    Measurable (firstEmptyTime (K := K)) := by
  have heq : firstEmptyTime (K := K) = fun ω ↦ (firstEmptyStoppingTime ω).untopD 0 :=
    funext fun ω ↦ (firstEmptyStoppingTime_untopD ω).symm
  rw [heq]
  exact (measurable_of_countable (fun x : WithTop ℕ ↦ x.untopD 0)).comp
    isStoppingTime_firstEmptyTime.measurable'

/-- `firstEmptyType` is measurable on path space `ℕ → Fin K → ℕ`. -/
theorem measurable_firstEmptyType {K : ℕ} (hK : 0 < K) :
    Measurable (firstEmptyType (K := K) hK) := by
  let F : (Fin K → ℕ) × (Fin K → ℕ) → Fin K := fun p ↦
    if h : (Finset.univ.filter (fun i : Fin K ↦ 0 < p.1 i ∧ p.2 i = 0)).Nonempty then
      (Finset.univ.filter (fun i : Fin K ↦ 0 < p.1 i ∧ p.2 i = 0)).min' h
    else
      ⟨0, hK⟩
  have hstop : Measurable (fun ω : ℕ → Fin K → ℕ ↦ ω (firstEmptyTime ω)) := by
    have heq : (fun ω : ℕ → Fin K → ℕ ↦ ω (firstEmptyTime ω)) =
        stoppedValue (fun n x ↦ x n) (fun ω ↦ (firstEmptyTime ω : WithTop ℕ)) := rfl
    rw [heq]
    exact measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n)
      ((measurable_of_countable _).comp measurable_firstEmptyTime)
  have hcomp : firstEmptyType (K := K) hK =
      F ∘ (fun ω : ℕ → Fin K → ℕ ↦ (ω 0, ω (firstEmptyTime ω))) := rfl
  rw [hcomp]
  exact (measurable_of_countable F).comp ((measurable_pi_apply 0).prodMk hstop)

private lemma exists_empty_at_happyCount_of_one_lt_card {K : ℕ} {n₀ : Fin K → ℕ}
    {ω : ℕ → Fin K → ℕ} (hω : ValidPath n₀ ω) (h : 1 < (assortmentSupport n₀).card) :
    ∃ i, 0 < ω 0 i ∧ ω (happyCount ω) i = 0 := by
  by_contra hnone
  push Not at hnone
  have hsub : assortmentSupport n₀ ⊆ assortmentSupport (ω (happyCount ω)) := fun i hi ↦
    mem_assortmentSupport.mpr (hnone i (hω.1 ▸ Nat.pos_of_ne_zero (mem_assortmentSupport.mp hi)))
  have hle := Finset.card_le_card hsub
  have hhc := card_assortmentSupport_happyCount_le_one_of_validPath hω
  omega

/-- Along a valid path with at least two initially positive types, some initially positive type
empties at a positive time `1 ≤ firstEmptyTime ω`. -/
theorem one_le_firstEmptyTime_of_validPath {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) (h : 1 < (assortmentSupport n₀).card) :
    1 ≤ firstEmptyTime ω := by
  have hex : {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0}.Nonempty :=
    ⟨happyCount ω, exists_empty_at_happyCount_of_one_lt_card hω h⟩
  rcases Nat.sInf_mem hex with ⟨i, hi0, hiz⟩
  change ω (firstEmptyTime ω) i = 0 at hiz
  exact Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz] at hiz
    omega

/-- Along every valid path, `firstEmptyTime ω ≤ happyCount ω`. -/
theorem firstEmptyTime_le_happyCount_of_validPath {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) : firstEmptyTime ω ≤ happyCount ω := by
  by_cases h : 1 < (assortmentSupport n₀).card
  · exact Nat.sInf_le (exists_empty_at_happyCount_of_one_lt_card hω h)
  · have hcard : (assortmentSupport (ω 0)).card ≤ 1 := hω.1 ▸ Nat.not_lt.mp h
    have hempty : {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i hi0 hti
      rw [hω.eq_of_card_le_one hcard (Nat.zero_le t)] at hti
      omega
    simp [firstEmptyTime_def, hempty]

/-- For `K = 2` and positive initial stocks, `firstEmptyTime ω = happyCount ω` along every valid
path. -/
theorem firstEmptyTime_eq_happyCount_fin_two {n₀ : Fin 2 → ℕ} {ω : ℕ → Fin 2 → ℕ}
    (hpos : ∀ i, 0 < n₀ i) (hω : ValidPath n₀ ω) :
    firstEmptyTime ω = happyCount ω := by
  refine le_antisymm (firstEmptyTime_le_happyCount_of_validPath hω) ?_
  have hcard0 : 1 < (assortmentSupport n₀).card := by
    have huniv : assortmentSupport n₀ = Finset.univ := by ext i; simp [(hpos i).ne']
    rw [huniv, Finset.card_fin]
    omega
  have hex : {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0}.Nonempty :=
    ⟨happyCount ω, exists_empty_at_happyCount_of_one_lt_card hω hcard0⟩
  rcases Nat.sInf_mem hex with ⟨i₀, _, hi₀z⟩
  change ω (firstEmptyTime ω) i₀ = 0 at hi₀z
  have hnotmem : i₀ ∉ assortmentSupport (ω (firstEmptyTime ω)) := by simp [hi₀z]
  have hssub : assortmentSupport (ω (firstEmptyTime ω)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ hnotmem (heq ▸ Finset.mem_univ i₀)⟩
  have hlt : (assortmentSupport (ω (firstEmptyTime ω))).card < 2 := by
    simpa using Finset.card_lt_card hssub
  exact Nat.sInf_le (Nat.lt_succ_iff.mp hlt)

/-- For `1 < K` and positive initial stocks, at `firstEmptyTime ω` there is a unique empty
goodie type, and it coincides with `firstEmptyType hK ω`. -/
theorem unique_empty_at_firstEmptyTime_of_validPath {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ i, 0 < n₀ i) {ω : ℕ → Fin K → ℕ} (hω : ValidPath n₀ ω) :
    (∃! i, ω (firstEmptyTime ω) i = 0) ∧
      ω (firstEmptyTime ω) (firstEmptyType (Nat.zero_lt_of_lt hK) ω) = 0 := by
  have hcard0 : 1 < (assortmentSupport n₀).card := by
    have huniv : assortmentSupport n₀ = Finset.univ := by ext i; simp [(hpos i).ne']
    rw [huniv, Finset.card_fin]
    exact hK
  have hge1 : 1 ≤ firstEmptyTime ω := one_le_firstEmptyTime_of_validPath hω hcard0
  let m := firstEmptyTime ω - 1
  have hm_succ : m + 1 = firstEmptyTime ω := Nat.sub_add_cancel hge1
  have hm_lt : m < firstEmptyTime ω := by omega
  have hm_pos : ∀ j : Fin K, ω m j ≠ 0 := fun j hj ↦
    (Nat.sInf_le (s := {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0})
      ⟨j, hω.1 ▸ hpos j, hj⟩).not_gt hm_lt
  have hcard_m : 1 < (assortmentSupport (ω m)).card := by
    have hsup_m : assortmentSupport (ω m) = Finset.univ := by ext j; simp [hm_pos j]
    rw [hsup_m, Finset.card_fin]
    exact hK
  have hstep := hω.2 m
  rw [validStep_def, ite_eq_left hcard_m] at hstep
  rcases hstep with ⟨i₀, _, hi₀_upd⟩
  rw [hm_succ] at hi₀_upd
  have hex : {t : ℕ | ∃ i, 0 < ω 0 i ∧ ω t i = 0}.Nonempty :=
    ⟨happyCount ω, exists_empty_at_happyCount_of_one_lt_card hω hcard0⟩
  rcases Nat.sInf_mem hex with ⟨i₁, _, hi₁z⟩
  change ω (firstEmptyTime ω) i₁ = 0 at hi₁z
  obtain rfl : i₁ = i₀ := by
    by_contra hne
    have hval := congrFun hi₀_upd i₁
    rw [Function.update_of_ne hne] at hval
    exact hm_pos i₁ (hval.symm.trans hi₁z)
  have huniq : ∃! i, ω (firstEmptyTime ω) i = 0 := by
    refine ⟨i₁, hi₁z, fun j hj ↦ ?_⟩
    by_contra hne
    have hval := congrFun hi₀_upd j
    rw [Function.update_of_ne hne] at hval
    exact hm_pos j (hval.symm.trans hj)
  have hfilter : Finset.univ.filter
      (fun i : Fin K ↦ 0 < ω 0 i ∧ ω (firstEmptyTime ω) i = 0) = {i₁} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq.unique hj.2 hi₁z, fun hj ↦ hj ▸ ⟨hω.1 ▸ hpos i₁, hi₁z⟩⟩
  have htype : firstEmptyType (Nat.zero_lt_of_lt hK) ω = i₁ := by
    rw [firstEmptyType_def]
    split_ifs with hne
    · simp [hfilter]
    · rw [hfilter] at hne
      exact absurd ⟨i₁, Finset.mem_singleton_self i₁⟩ hne
  exact ⟨huniq, htype ▸ hi₁z⟩

/-- Splitting `happyCount ω` at the first emptying time along any valid path:
`happyCount ω = firstEmptyTime ω + happyCount ((shift _)^[firstEmptyTime ω] ω)`. -/
theorem happyCount_eq_firstEmptyTime_add_shift {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) :
    happyCount ω =
      firstEmptyTime ω +
        happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω) := by
  let τ := firstEmptyTime ω
  have hτ_le : τ ≤ happyCount ω := firstEmptyTime_le_happyCount_of_validPath hω
  have hshift_vp := hω.shift_iterate τ
  have h1 : happyCount ω ≤ τ + happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω) := by
    have hcard := card_assortmentSupport_happyCount_le_one_of_validPath hshift_vp
    have hcard' : (assortmentSupport
        (ω (happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω) + τ))).card ≤ 1 := by
      simpa [shift_iterate_apply] using hcard
    have hle : happyCount ω ≤ happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω) + τ :=
      Nat.sInf_le hcard'
    omega
  have h2 : τ + happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω) ≤ happyCount ω := by
    have hcard : (assortmentSupport (((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω)
        (happyCount ω - τ))).card ≤ 1 := by
      rw [shift_iterate_apply, Nat.sub_add_cancel hτ_le]
      exact card_assortmentSupport_happyCount_le_one_of_validPath hω
    have hle : happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[τ] ω) ≤ happyCount ω - τ :=
      Nat.sInf_le hcard
    omega
  exact le_antisymm h1 h2

/-- Expected first emptying time `E[τ(n₀)]` starting from initial assortment `n₀`. -/
def expectedFirstEmptyTime {K : ℕ} (n₀ : Fin K → ℕ) : ℝ :=
  ∫ ω, (firstEmptyTime ω : ℝ) ∂(assortmentLaw n₀)

/-- Definitional unfolding of `expectedFirstEmptyTime`. -/
theorem expectedFirstEmptyTime_def {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedFirstEmptyTime n₀ = ∫ ω, (firstEmptyTime ω : ℝ) ∂(assortmentLaw n₀) := rfl

/-- `(firstEmptyTime · : ℝ)` is integrable under `assortmentLaw n₀`. -/
theorem integrable_firstEmptyTime {K : ℕ} (n₀ : Fin K → ℕ) :
    Integrable (fun ω ↦ (firstEmptyTime ω : ℝ)) (assortmentLaw n₀) :=
  integrable_nat_of_ae_le n₀ measurable_firstEmptyTime
    ((ae_validPath_assortmentLaw n₀).mono fun _ hω ↦
      (firstEmptyTime_le_happyCount_of_validPath hω).trans (happyCount_le_sum_of_validPath hω))

/-- Expected first emptying time is nonnegative. -/
theorem expectedFirstEmptyTime_nonneg {K : ℕ} (n₀ : Fin K → ℕ) :
    0 ≤ expectedFirstEmptyTime n₀ :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- When `1 < K` and all initial stocks are positive, the expected first emptying time is at
least `1`. -/
theorem one_le_expectedFirstEmptyTime {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ i, 0 < n₀ i) : 1 ≤ expectedFirstEmptyTime n₀ := by
  have hcard0 : 1 < (assortmentSupport n₀).card := by
    have huniv : assortmentSupport n₀ = Finset.univ := by ext i; simp [(hpos i).ne']
    rw [huniv, Finset.card_fin]
    exact hK
  calc
    (1 : ℝ) = ∫ _, (1 : ℝ) ∂(assortmentLaw n₀) := by simp
    _ ≤ expectedFirstEmptyTime n₀ := by
      rw [expectedFirstEmptyTime_def]
      refine integral_mono_ae (integrable_const _) (integrable_firstEmptyTime n₀) ?_
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      exact_mod_cast one_le_firstEmptyTime_of_validPath hω hcard0

/-- The expected first emptying time never exceeds the expected happy count. -/
theorem expectedFirstEmptyTime_le_expectedHappy {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedFirstEmptyTime n₀ ≤ expectedHappy n₀ := by
  rw [expectedFirstEmptyTime_def, expectedHappy_def]
  refine integral_mono_ae (integrable_firstEmptyTime n₀) (integrable_happyCount n₀) ?_
  filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
  exact_mod_cast firstEmptyTime_le_happyCount_of_validPath hω

/-- For `K = 2`, `expectedHappy n₀ = expectedFirstEmptyTime n₀` for every initial assortment
`n₀ : Fin 2 → ℕ`. -/
theorem expectedHappy_fin_two_eq_expectedFirstEmptyTime (n₀ : Fin 2 → ℕ) :
    expectedHappy n₀ = expectedFirstEmptyTime n₀ := by
  by_cases hpos : ∀ i : Fin 2, 0 < n₀ i
  · rw [expectedHappy_def, expectedFirstEmptyTime_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
    rw [firstEmptyTime_eq_happyCount_fin_two hpos hω]
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have hi₀z : n₀ i₀ = 0 := Nat.le_zero.mp hi₀
    have hle1 : (assortmentSupport n₀).card ≤ 1 := by
      have hsub : assortmentSupport n₀ ⊆ {1 - i₀} := by
        intro j hj
        fin_cases i₀ <;> fin_cases j <;> simp_all [mem_assortmentSupport]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hL : expectedHappy n₀ = 0 := expectedHappy_of_card_support_le_one hle1
    have hR : expectedFirstEmptyTime n₀ = 0 := by
      refine le_antisymm ?_ (expectedFirstEmptyTime_nonneg n₀)
      simpa [hL] using expectedFirstEmptyTime_le_expectedHappy n₀
    exact hL.trans hR.symm

/-- Strong Markov identity at the first emptying time $\tau$:
`h(n₀) = E[τ(n₀)] + E[h(n^(τ))]`. -/
theorem expectedHappy_eq_expectedFirstEmptyTime_add_expected_at_tau {K : ℕ} (n₀ : Fin K → ℕ) :
    expectedHappy n₀ =
      expectedFirstEmptyTime n₀ +
        ∫ ω, expectedHappy (ω (firstEmptyTime ω)) ∂(assortmentLaw n₀) := by
  by_cases hcard : 1 < (assortmentSupport n₀).card
  · let τ : (ℕ → Fin K → ℕ) → WithTop ℕ := firstEmptyStoppingTime (K := K)
    have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin K → ℕ)) τ :=
      isStoppingTime_firstEmptyTime
    have hae_eq : ∀ᵐ ω ∂(assortmentLaw n₀), τ ω = (firstEmptyTime ω : WithTop ℕ) := by
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      exact firstEmptyStoppingTime_eq_coe_of_exists
        ⟨happyCount ω, exists_empty_at_happyCount_of_one_lt_card hω hcard⟩
    have hτ_fin : ∀ᵐ ω ∂(assortmentLaw n₀), τ ω ≠ ⊤ :=
      hae_eq.mono fun _ h ↦ h ▸ WithTop.coe_ne_top
    have hae_stop : ∀ᵐ ω ∂(assortmentLaw n₀),
        stoppedValue (fun n x ↦ x n) τ ω = ω (firstEmptyTime ω) ∧
          stoppedValue (fun n ↦ (TauCeti.Probability.shift (Fin K → ℕ))^[n]) τ ω =
            (TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω :=
      hae_eq.mono fun _ h ↦ ⟨stoppedValue_of_eq h, stoppedValue_of_eq h⟩
    let μ₀ : Measure (Fin K → ℕ) :=
      (assortmentLaw n₀).map (stoppedValue (fun n x ↦ x n) τ)
    have hY : Measurable (stoppedValue (fun n (x : ℕ → Fin K → ℕ) ↦ x n) τ) :=
      (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hμ₀_sum : ∀ᵐ z ∂μ₀, ∑ i, z i ≤ ∑ i, n₀ i := by
      rw [ae_map_iff hY.aemeasurable (Set.to_countable _).measurableSet]
      filter_upwards [ae_validPath_assortmentLaw n₀, hae_stop] with ω hω hstop
      rw [hstop.1]
      exact Finset.sum_le_sum fun i _ ↦ hω.1 ▸ hω.antitone (Nat.zero_le _) i
    have hf_int : Integrable (fun ω : ℕ → Fin K → ℕ ↦ (happyCount ω : ℝ))
        (markovChainLaw μ₀ (assortmentKernel K)) := by
      rw [Measure.markovChainLaw_eq_comp]
      have hf_sm : AEStronglyMeasurable (fun ω : ℕ → Fin K → ℕ ↦ (happyCount ω : ℝ))
          (μ₀.bind (assortmentKernel K).markovChainKernel) :=
        ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
          measurable_happyCount).aestronglyMeasurable
      refine (Measure.integrable_bind_iff (assortmentKernel K).markovChainKernel.measurable hf_sm).2
        ⟨ae_of_all _ fun z ↦ by rw [Kernel.markovChainKernel_apply]; exact integrable_happyCount z,
          ⟨(measurable_of_countable _).aestronglyMeasurable, .of_bounded (C := (∑ i, n₀ i : ℝ)) ?_⟩⟩
      filter_upwards [hμ₀_sum] with z hz
      have hnonneg : 0 ≤ ∫ y, ‖(happyCount y : ℝ)‖ ∂(assortmentKernel K).markovChainKernel z :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnonneg, Kernel.markovChainKernel_apply]
      have hcast : (fun y : ℕ → Fin K → ℕ ↦ ‖(happyCount y : ℝ)‖) = fun y ↦ (happyCount y : ℝ) :=
        funext fun y ↦ Real.norm_natCast _
      rw [hcast]
      exact (expectedHappy_le_sum z).trans (by exact_mod_cast hz)
    have hcond := Measure.condExp_stoppedValue_shift_iterate_markovChainLaw_of_ae_ne_top
      (Measure.dirac n₀) (assortmentKernel K) hτ hτ_fin hf_int
    have hshift_eq :
        ∫ ω, (happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω) : ℝ)
            ∂(assortmentLaw n₀) =
          ∫ ω, expectedHappy (ω (firstEmptyTime ω)) ∂(assortmentLaw n₀) := by
      calc
        ∫ ω, (happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω) : ℝ)
            ∂(assortmentLaw n₀)
          = ∫ ω, (happyCount (stoppedValue
              (fun n ↦ (TauCeti.Probability.shift (Fin K → ℕ))^[n]) τ ω) : ℝ)
              ∂(assortmentLaw n₀) :=
            integral_congr_ae (hae_stop.mono fun _ h ↦ by dsimp only; rw [h.2])
        _ = ∫ ω, expectedHappy (stoppedValue (fun n x ↦ x n) τ ω) ∂(assortmentLaw n₀) := by
            rw [← integral_condExp hτ.measurableSpace_le]
            exact integral_congr_ae (hcond.mono fun _ hωc ↦ by
              simpa [Kernel.markovChainKernel_apply, assortmentLaw_def, expectedHappy_def]
                using hωc)
        _ = ∫ ω, expectedHappy (ω (firstEmptyTime ω)) ∂(assortmentLaw n₀) :=
            integral_congr_ae (hae_stop.mono fun _ h ↦ by dsimp only; rw [h.1])
    have hmeas_shift : Measurable (fun ω : ℕ → Fin K → ℕ ↦
        happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω)) := by
      have heq : (fun ω : ℕ → Fin K → ℕ ↦
          (TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω) =
          stoppedValue (fun n ↦ (TauCeti.Probability.shift (Fin K → ℕ))^[n])
            (fun ω ↦ (firstEmptyTime ω : WithTop ℕ)) := rfl
      refine measurable_happyCount.comp ?_
      rw [heq]
      exact measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        ((measurable_of_countable _).comp measurable_firstEmptyTime)
    have hint_shift : Integrable (fun ω : ℕ → Fin K → ℕ ↦
        (happyCount ((TauCeti.Probability.shift (Fin K → ℕ))^[firstEmptyTime ω] ω) : ℝ))
        (assortmentLaw n₀) :=
      integrable_nat_of_ae_le n₀ hmeas_shift ((ae_validPath_assortmentLaw n₀).mono fun _ hω ↦ by
        have hsplit := happyCount_eq_firstEmptyTime_add_shift hω
        have hle := happyCount_le_sum_of_validPath hω
        omega)
    rw [expectedHappy_def, expectedFirstEmptyTime_def, ← hshift_eq,
      ← integral_add (integrable_firstEmptyTime n₀) hint_shift]
    exact integral_congr_ae ((ae_validPath_assortmentLaw n₀).mono fun _ hω ↦ by
      dsimp only
      exact_mod_cast happyCount_eq_firstEmptyTime_add_shift hω)
  · have hle1 : (assortmentSupport n₀).card ≤ 1 := Nat.not_lt.mp hcard
    have hL : expectedHappy n₀ = 0 := expectedHappy_of_card_support_le_one hle1
    have htau0 : ∀ᵐ ω ∂(assortmentLaw n₀), firstEmptyTime ω = 0 ∧ ω (firstEmptyTime ω) = n₀ := by
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      have h0 : firstEmptyTime ω = 0 :=
        Nat.le_zero.mp ((firstEmptyTime_le_happyCount_of_validPath hω).trans
          (happyCount_eq_zero_of_card_le_one (hω.1 ▸ hle1)).le)
      exact ⟨h0, by rw [h0, hω.1]⟩
    have hR1 : expectedFirstEmptyTime n₀ = 0 :=
      (integral_congr_ae (htau0.mono fun _ h ↦ by simp [h.1])).trans (integral_zero _ _)
    have hR2 : ∫ ω, expectedHappy (ω (firstEmptyTime ω)) ∂(assortmentLaw n₀) = 0 :=
      (integral_congr_ae (htau0.mono fun _ h ↦ by simp [h.2, hL])).trans (integral_zero _ _)
    rw [hL, hR1, hR2, add_zero]

/-! ### Spread, balance, optimality, and Conjecture 1 -/

/-- The spread $\sigma(n_0) = \max_i n_0(i) - \min_i n_0(i)$ of a nonempty assortment (`0 < K`). -/
def spread {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) : ℕ :=
  (Finset.univ.image n₀).max' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩ -
    (Finset.univ.image n₀).min' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩

/-- Definitional unfolding of `spread`. -/
theorem spread_def {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    spread hK n₀ =
      (Finset.univ.image n₀).max' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩ -
        (Finset.univ.image n₀).min' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩ :=
  rfl

/-- An assortment `n₀` is balanced if all pairwise coordinate differences are at most `1`. -/
def IsBalanced {K : ℕ} (n₀ : Fin K → ℕ) : Prop :=
  ∀ i j : Fin K, n₀ i ≤ n₀ j + 1

/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def {K : ℕ} (n₀ : Fin K → ℕ) :
    IsBalanced n₀ ↔ ∀ i j : Fin K, n₀ i ≤ n₀ j + 1 := Iff.rfl

/-- An assortment `nStar` is optimal for `(K, N)` if its stock sums to `N` and it minimizes
`expectedUnhappy` among all assortments of sum `N`. -/
def IsOptimalAssortment {K : ℕ} (N : ℕ) (nStar : Fin K → ℕ) : Prop :=
  ∑ i, nStar i = N ∧ ∀ n : Fin K → ℕ, ∑ i, n i = N → expectedUnhappy nStar ≤ expectedUnhappy n

/-- Definitional unfolding of `IsOptimalAssortment`. -/
theorem isOptimalAssortment_def {K : ℕ} (N : ℕ) (nStar : Fin K → ℕ) :
    IsOptimalAssortment N nStar ↔
      ∑ i, nStar i = N ∧ ∀ n : Fin K → ℕ, ∑ i, n i = N →
        expectedUnhappy nStar ≤ expectedUnhappy n := Iff.rfl

/-- Conjecture 1 (`conjecture:main`): for parameters `K` and `N` (intended for `0 < K`), there
exists a balanced optimal assortment of `N` goodies across `K` types. -/
def AssortmentConjecture (K N : ℕ) : Prop :=
  ∃ nStar : Fin K → ℕ, IsOptimalAssortment N nStar ∧ IsBalanced nStar

/-- Definitional unfolding of `AssortmentConjecture`. -/
theorem assortmentConjecture_def (K N : ℕ) :
    AssortmentConjecture K N ↔
      ∃ nStar : Fin K → ℕ, IsOptimalAssortment N nStar ∧ IsBalanced nStar := Iff.rfl

/-- An assortment has spread at most `1` if and only if it is balanced. -/
theorem spread_le_one_iff_isBalanced {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    spread hK n₀ ≤ 1 ↔ IsBalanced n₀ := by
  have hne : (Finset.univ.image n₀).Nonempty :=
    ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩
  constructor
  · intro hsp i j
    rw [spread_def] at hsp
    have hi := Finset.le_max' _ _ (Finset.mem_image_of_mem n₀ (Finset.mem_univ i))
    have hj := Finset.min'_le _ _ (Finset.mem_image_of_mem n₀ (Finset.mem_univ j))
    omega
  · intro hbal
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image n₀) hne)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image n₀) hne)
    rw [spread_def, ← hi, ← hj]
    have hij := hbal i j
    omega

/-- `IsBalanced n₀` holds if and only if `|(n₀ i : ℤ) - (n₀ j : ℤ)| ≤ 1` for all `i, j`. -/
theorem isBalanced_iff_abs_sub_le_one {K : ℕ} (n₀ : Fin K → ℕ) :
    IsBalanced n₀ ↔ ∀ i j : Fin K, |(n₀ i : ℤ) - (n₀ j : ℤ)| ≤ 1 := by
  rw [isBalanced_def]
  refine ⟨fun h i j ↦ abs_le.mpr ?_, fun h i j ↦ ?_⟩
  · have hij := h i j
    have hji := h j i
    omega
  · have hij := abs_le.mp (h i j)
    omega

/-- Minimizing expected unhappy attendees over assortments of sum `N` is equivalent to
maximizing expected happy attendees over assortments of sum `N`. -/
theorem isOptimalAssortment_iff_max_expectedHappy {K : ℕ} (N : ℕ) (nStar : Fin K → ℕ) :
    IsOptimalAssortment N nStar ↔
      ∑ i, nStar i = N ∧ ∀ n : Fin K → ℕ, ∑ i, n i = N → expectedHappy n ≤ expectedHappy nStar := by
  rw [isOptimalAssortment_def]
  refine and_congr_right fun hsumStar ↦ ⟨fun h n hsum ↦ ?_, fun h n hsum ↦ ?_⟩
  · have hn := h n hsum
    have hcast : (∑ i, (nStar i : ℝ)) = ∑ i, (n i : ℝ) := by
      simpa only [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (hsumStar.trans hsum.symm)
    linarith [expectedHappy_add_expectedUnhappy nStar, expectedHappy_add_expectedUnhappy n]
  · have hn := h n hsum
    have hcast : (∑ i, (nStar i : ℝ)) = ∑ i, (n i : ℝ) := by
      simpa only [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (hsumStar.trans hsum.symm)
    linarith [expectedHappy_add_expectedUnhappy nStar, expectedHappy_add_expectedUnhappy n]

/-- For `0 < K` and any `N : ℕ`, there exists an optimal assortment of sum `N` with minimum
spread among all optimal assortments of sum `N`. -/
theorem exists_optimal_min_spread {K : ℕ} (hK : 0 < K) (N : ℕ) :
    ∃ nStar : Fin K → ℕ, IsOptimalAssortment N nStar ∧
      ∀ n : Fin K → ℕ, IsOptimalAssortment N n → spread hK nStar ≤ spread hK n := by
  let A : Finset (Fin K → ℕ) :=
    (Fintype.piFinset fun _ : Fin K ↦ Finset.range (N + 1)).filter (fun n ↦ ∑ i, n i = N)
  have hmemA : ∀ n : Fin K → ℕ, n ∈ A ↔ ∑ i, n i = N := fun n ↦ by
    simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨fun i ↦ h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i), h⟩⟩
  have hAne : A.Nonempty := by
    let n₀ : Fin K → ℕ := Function.update (fun _ ↦ 0) ⟨0, hK⟩ N
    refine ⟨n₀, (hmemA n₀).mpr ?_⟩
    rw [← Finset.add_sum_erase Finset.univ n₀ (Finset.mem_univ ⟨0, hK⟩)]
    have hzero : ∑ i ∈ Finset.univ.erase ⟨0, hK⟩, n₀ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    simp [n₀, hzero]
  obtain ⟨nBest, hnBest_mem, hnBest_max⟩ := Finset.exists_max_image A expectedHappy hAne
  have hnBest_opt : IsOptimalAssortment N nBest :=
    (isOptimalAssortment_iff_max_expectedHappy N nBest).mpr
      ⟨(hmemA nBest).mp hnBest_mem, fun n hn ↦ hnBest_max n ((hmemA n).mpr hn)⟩
  let optSet : Finset (Fin K → ℕ) := A.filter (fun n ↦ expectedUnhappy n ≤ expectedUnhappy nBest)
  have hopt_ne : optSet.Nonempty := ⟨nBest, Finset.mem_filter.mpr ⟨hnBest_mem, le_rfl⟩⟩
  obtain ⟨nStar, hnStar_mem, hnStar_min⟩ := Finset.exists_min_image optSet (spread hK) hopt_ne
  have hnStar_A : nStar ∈ A := (Finset.mem_filter.mp hnStar_mem).1
  have hnStar_le : expectedUnhappy nStar ≤ expectedUnhappy nBest :=
    (Finset.mem_filter.mp hnStar_mem).2
  refine ⟨nStar, ⟨(hmemA nStar).mp hnStar_A, fun n hn ↦ hnStar_le.trans (hnBest_opt.2 n hn)⟩, ?_⟩
  intro n hn
  exact hnStar_min n (Finset.mem_filter.mpr ⟨(hmemA n).mpr hn.1, hn.2 nBest hnBest_opt.1⟩)

/-! ### Concrete Model $\mathcal{M}$ benchmark evaluations -/

private lemma assortmentSupport_fin2 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    assortmentSupport ![a, b] = Finset.univ := by
  ext i
  fin_cases i <;> simp [ha, hb]

private lemma update_fin2_zero (a b c : ℕ) :
    Function.update ![a, b] 0 c = ![c, b] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin2_one (a b c : ℕ) :
    Function.update ![a, b] 1 c = ![a, c] := by
  ext i
  fin_cases i <;> simp

private lemma expectedHappy_fin2_zero_left (b : ℕ) : expectedHappy ![0, b] = 0 := by
  apply expectedHappy_of_card_support_le_one
  have hsub : assortmentSupport ![0, b] ⊆ {1} := by
    intro i hi
    fin_cases i <;> simp_all [mem_assortmentSupport]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma expectedHappy_fin2_zero_right (a : ℕ) : expectedHappy ![a, 0] = 0 := by
  apply expectedHappy_of_card_support_le_one
  have hsub : assortmentSupport ![a, 0] ⊆ {0} := by
    intro i hi
    fin_cases i <;> simp_all [mem_assortmentSupport]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma expectedHappy_fin2_step {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expectedHappy ![a, b] = 1 + (expectedHappy ![a - 1, b] + expectedHappy ![a, b - 1]) / 2 := by
  have hsup := assortmentSupport_fin2 ha hb
  have hcard : 1 < (assortmentSupport ![a, b]).card := by rw [hsup, Finset.card_fin]; omega
  rw [expectedHappy_eq_one_add_avg hcard, hsup, Finset.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    update_fin2_zero, update_fin2_one]
  norm_num
  ring

private lemma expectedHappy_one_one : expectedHappy ![1, 1] = 1 := by
  rw [expectedHappy_fin2_step (by omega) (by omega),
    expectedHappy_fin2_zero_left 1, expectedHappy_fin2_zero_right 1]
  norm_num

private lemma expectedHappy_one_two : expectedHappy ![1, 2] = 3 / 2 := by
  rw [expectedHappy_fin2_step (by omega) (by omega),
    expectedHappy_fin2_zero_left 2, expectedHappy_one_one]
  norm_num

private lemma expectedHappy_two_one : expectedHappy ![2, 1] = 3 / 2 := by
  have heq : ![2, 1] = (![1, 2] ∘ Equiv.swap (0 : Fin 2) 1) := by
    ext i
    fin_cases i <;> rfl
  rw [heq, expectedHappy_comp_equiv]
  exact expectedHappy_one_two

/-- Benchmark evaluation: `expectedHappy ![2, 2] = 5 / 2`. -/
theorem expectedHappy_two_two : expectedHappy ![2, 2] = 5 / 2 := by
  rw [expectedHappy_fin2_step (by omega) (by omega),
    expectedHappy_one_two, expectedHappy_two_one]
  norm_num

/-- Benchmark evaluation: `expectedUnhappy ![2, 2] = 3 / 2`. -/
theorem expectedUnhappy_two_two : expectedUnhappy ![2, 2] = 3 / 2 := by
  have h := expectedHappy_add_expectedUnhappy ![2, 2]
  rw [expectedHappy_two_two, Fin.sum_univ_two] at h
  norm_num at h ⊢
  linarith

/-- Benchmark evaluation: `expectedHappy ![1, 3] = 7 / 4`. -/
theorem expectedHappy_one_three : expectedHappy ![1, 3] = 7 / 4 := by
  rw [expectedHappy_fin2_step (by omega) (by omega),
    expectedHappy_fin2_zero_left 3, expectedHappy_one_two]
  norm_num

/-- Non-degenerate benchmark witness on Figure 1 of the source paper (`(3, 4, 2)`):
`0 < expectedHappy ![3, 4, 2]`. -/
theorem expectedHappy_fig_ex1_pos : 0 < expectedHappy ![3, 4, 2] := by
  have huniv : assortmentSupport ![3, 4, 2] = Finset.univ := by
    ext i
    fin_cases i <;> simp
  have hcard : 1 < (assortmentSupport ![3, 4, 2]).card := by
    rw [huniv, Finset.card_fin]
    omega
  rw [expectedHappy_eq_one_add_avg hcard]
  have hnonneg : 0 ≤ ((assortmentSupport ![3, 4, 2]).card : ℝ)⁻¹ *
      ∑ i ∈ assortmentSupport ![3, 4, 2],
        expectedHappy (Function.update ![3, 4, 2] i (![3, 4, 2] i - 1)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ expectedHappy_nonneg _)
  linarith

end Papers.arxiv_2403_03330

end
