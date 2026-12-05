module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.OrderedAffinity
public import PaperLib.Probability.Coupling.PolishMonotoneCoupling
public import Papers.arxiv_2410_00472.Defs
public import Papers.arxiv_2410_00472.MonotoneTestFunctions

import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Order.IsLUB
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Ordered Component Pairs, Ordered Affinity, and Order-Maximal Couplings

This module formalizes Sections 3.2–3.5 (`tov4.tex` lines 553–831) and the Appendix proof of
Theorem 3.8 (`tov4.tex` lines 1815–1966) of Kamihigashi and Stachurski (`arXiv:2410.00472`),
under standard Lean axioms:

1. **Ordered component pairs (`Φ(μ, ν)`) and ordered affinity (`α_O(μ, ν)`)**:
   `IsOrderedComponentPair`, infimum and zero witnesses, `orderedAffinity` (`\eqref{eq:dsig}`),
   bridges to `ProbabilityTheory.IsPartiallyDominatedAt` and `ProbabilityTheory.orderedAffinity`,
   `IsMaxOrderedComponentPair` (`Φ*(μ, ν)`), Prokhorov existence on Polish spaces,
   lower bound by `affinity` (`\eqref{eq:aldbal}`), and collapse to `affinity` under the identity
   order.
2. **Properties of ordered affinity**: nonnegativity and marginal bounds,
   characterization of `α_O(μ, ν) = μ(S) = ν(S)` by `μ ≼_sd ν`, and positive homogeneity.
3. **Equivalent representations and order-maximal couplings (`\label{t:affido}`,
   `\eqref{eq:affco}`)**: duality with `upperSetDiscrepancy` (measurable upper, open upper, and
   closed lower sets), attainment by `IsOrderMaximalCoupling`, Dirac indicator evaluation and
   coupling integral bound, and recovery of the Nachbin–Strassen and classical maximal-coupling
   theorems.

## Main declarations

* `Papers.arxiv_2410_00472.IsOrderedComponentPair`,
  `Papers.arxiv_2410_00472.isPartiallyDominatedAt_iff_exists_isOrderedComponentPair`,
  `Papers.arxiv_2410_00472.orderedAffinity`,
  `Papers.arxiv_2410_00472.orderedAffinity_eq_probabilityTheory_orderedAffinity`,
  `Papers.arxiv_2410_00472.IsMaxOrderedComponentPair`,
  `Papers.arxiv_2410_00472.exists_isMaxOrderedComponentPair`,
  `Papers.arxiv_2410_00472.orderedAffinity_eq_affinity_of_le_iff_eq`,
  `Papers.arxiv_2410_00472.orderedAffinity_map_equalityOrder`
* `Papers.arxiv_2410_00472.orderedAffinity_nonneg_and_le_min`,
  `Papers.arxiv_2410_00472.orderedAffinity_eq_univ_iff`,
  `Papers.arxiv_2410_00472.orderedAffinity_eq_one_iff`,
  `Papers.arxiv_2410_00472.orderedAffinity_smul`
* `Papers.arxiv_2410_00472.IsOrderMaximalCoupling`,
  `Papers.arxiv_2410_00472.orderedAffinity_eq_one_sub_upperSetDiscrepancy`,
  `Papers.arxiv_2410_00472.exists_isCoupling_orderGraph_eq_orderedAffinity`,
  `Papers.arxiv_2410_00472.orderedAffinity_dirac`,
  `Papers.arxiv_2410_00472.integral_orderedAffinity_dirac_le`,
  `Papers.arxiv_2410_00472.exists_order_maximal_coupling_eq_one_of_isStochasticallyDominated`,
  `Papers.arxiv_2410_00472.exists_maximal_coupling_via_equalityOrder`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* Section 3.2 (lines 555–607): `IsOrderedComponentPair`, `isOrderedComponentPair_inf`,
  `isOrderedComponentPair_self_of_isStochasticallyDominated` (Example 3.3),
  `isOrderedComponentPair_bernoulli_example` (Example 3.4), `orderedAffinity` (`\eqref{eq:dsig}`),
  `isPartiallyDominatedAt_iff_exists_isOrderedComponentPair`,
  `orderedAffinity_eq_probabilityTheory_orderedAffinity`,
  `IsMaxOrderedComponentPair`, `isMaxOrderedComponentPair_iff_eq_orderedAffinity`.
* `\label{p:em}` (Proposition 3.5, lines 612–642): `exists_isMaxOrderedComponentPair`.
* `\label{eq:aldbal}` and Lemma 3.6 (lines 652–673): `affinity_le_orderedAffinity`,
  `orderedAffinity_eq_affinity_of_le_iff_eq`, `orderedAffinity_map_equalityOrder`.
* `\label{l:poaf2}` (Lemma 3.7, lines 687–726): `orderedAffinity_nonneg_and_le_min`,
  `orderedAffinity_eq_univ_iff`, `orderedAffinity_eq_one_iff`, `orderedAffinity_smul`.
* `\label{t:affido}`, `\eqref{eq:affco}` (Theorem 3.8, lines 738–780, 1815–1966):
  `isOrderedComponentPair_restrict_orderGraph`, `IsOrderMaximalCoupling`,
  `exists_isOrderMaximalCoupling_of_measure_univ_eq`,
  `orderedAffinity_eq_one_sub_upperSetDiscrepancy`,
  `orderedAffinity_eq_one_sub_sSup_isOpen_isUpperSet`,
  `orderedAffinity_eq_one_sub_sSup_isClosed_isLowerSet`,
  `exists_isCoupling_orderGraph_eq_orderedAffinity`.
* Example 3.9 (lines 784–803): `orderedAffinity_dirac`, `measurable_orderedAffinity_dirac`,
  `integral_orderedAffinity_dirac_eq`, `integral_orderedAffinity_dirac_le`.
* Section 3.5 (lines 810–830):
  `exists_order_maximal_coupling_eq_one_of_isStochasticallyDominated`,
  `exists_maximal_coupling_via_equalityOrder`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Ordered Component Pairs (`Φ(μ, ν)`) -/

section OrderedComponentPairs

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- A pair `(μ', ν')` is an **ordered component pair** for `(μ, ν)` if `μ' ≤ μ`, `ν' ≤ ν`, and
`μ' ≼_sd ν'`. -/
def IsOrderedComponentPair (μ ν μ' ν' : Measure S) : Prop :=
  μ' ≤ μ ∧ ν' ≤ ν ∧ IsStochasticallyDominated μ' ν'

theorem isOrderedComponentPair_def (μ ν μ' ν' : Measure S) :
    IsOrderedComponentPair μ ν μ' ν' = (μ' ≤ μ ∧ ν' ≤ ν ∧ IsStochasticallyDominated μ' ν') := by rfl

@[simp, grind =]
theorem isOrderedComponentPair_iff {μ ν μ' ν' : Measure S} :
    IsOrderedComponentPair μ ν μ' ν' ↔ μ' ≤ μ ∧ ν' ≤ ν ∧ IsStochasticallyDominated μ' ν' := by rfl

/-- Left submeasure bound `μ' ≤ μ` for an ordered component pair `(μ', ν')`. -/
theorem IsOrderedComponentPair.le_left {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') : μ' ≤ μ := by exact h.1

/-- Right submeasure bound `ν' ≤ ν` for an ordered component pair `(μ', ν')`. -/
theorem IsOrderedComponentPair.le_right {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') : ν' ≤ ν := by exact h.2.1

/-- Stochastic dominance `μ' ≼_sd ν'` for an ordered component pair `(μ', ν')`. -/
theorem IsOrderedComponentPair.isStochasticallyDominated {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') : IsStochasticallyDominated μ' ν' := by exact h.2.2

/-- Any ordered component pair `(μ', ν')` has equal `ℝ≥0∞` total mass. -/
theorem IsOrderedComponentPair.measure_univ_eq {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') : μ' Set.univ = ν' Set.univ :=
  h.isStochasticallyDominated.measure_univ_eq

/-- Any ordered component pair `(μ', ν')` has equal real total mass. -/
theorem IsOrderedComponentPair.measureReal_univ_eq {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') : μ'.real Set.univ = ν'.real Set.univ := by
  simp only [measureReal_def, h.measure_univ_eq]

/-- If `μ` is finite and `(μ', ν')` is an ordered component pair for `(μ, ν)`, then `μ'` is finite.
-/
theorem IsOrderedComponentPair.isFiniteMeasure_left {μ ν μ' ν' : Measure S} [IsFiniteMeasure μ]
    (h : IsOrderedComponentPair μ ν μ' ν') : IsFiniteMeasure μ' :=
  isFiniteMeasure_of_le μ h.le_left

/-- If `ν` is finite and `(μ', ν')` is an ordered component pair for `(μ, ν)`, then `ν'` is finite.
-/
theorem IsOrderedComponentPair.isFiniteMeasure_right {μ ν μ' ν' : Measure S} [IsFiniteMeasure ν]
    (h : IsOrderedComponentPair μ ν μ' ν') : IsFiniteMeasure ν' :=
  isFiniteMeasure_of_le ν h.le_right

/-- `(0, 0)` is an ordered component pair for every `(μ, ν)`. -/
theorem isOrderedComponentPair_zero (μ ν : Measure S) : IsOrderedComponentPair μ ν 0 0 := by
  exact ⟨Measure.zero_le μ, Measure.zero_le ν, IsStochasticallyDominated.refl 0⟩

/-- `(μ ⊓ ν, μ ⊓ ν)` is an ordered component pair for every `(μ, ν)`. -/
theorem isOrderedComponentPair_inf (μ ν : Measure S) :
    IsOrderedComponentPair μ ν (μ ⊓ ν) (μ ⊓ ν) := by
  exact ⟨inf_le_left, inf_le_right, IsStochasticallyDominated.refl (μ ⊓ ν)⟩

/-- Ordered component pairs are closed under scalar multiplication by `c : ℝ≥0∞`. -/
theorem IsOrderedComponentPair.smul {μ ν μ' ν' : Measure S}
    (h : IsOrderedComponentPair μ ν μ' ν') (c : ℝ≥0∞) :
    IsOrderedComponentPair (c • μ) (c • ν) (c • μ') (c • ν') := by
  refine ⟨Measure.le_iff.2 fun A _ ↦ ?_, Measure.le_iff.2 fun A _ ↦ ?_,
    h.isStochasticallyDominated.smul c⟩
  · simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul_right (Measure.measure_mono_left h.le_left A) c
  · simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul_right (Measure.measure_mono_left h.le_right A) c

/-- Ordered component pairs are closed under addition. -/
theorem IsOrderedComponentPair.add {μ₁ ν₁ μ₁' ν₁' μ₂ ν₂ μ₂' ν₂' : Measure S}
    (h₁ : IsOrderedComponentPair μ₁ ν₁ μ₁' ν₁') (h₂ : IsOrderedComponentPair μ₂ ν₂ μ₂' ν₂') :
    IsOrderedComponentPair (μ₁ + μ₂) (ν₁ + ν₂) (μ₁' + μ₂') (ν₁' + ν₂') := by
  rw [isOrderedComponentPair_iff] at h₁ h₂ ⊢
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2.1 h₂.2.1, h₁.2.2.add h₂.2.2⟩

/-- If `μ ≼_sd ν`, then `(μ, ν)` is an ordered component pair for `(μ, ν)`. -/
theorem isOrderedComponentPair_self_of_isStochasticallyDominated {μ ν : Measure S}
    (h : IsStochasticallyDominated μ ν) : IsOrderedComponentPair μ ν μ ν := by
  exact ⟨le_rfl, le_rfl, h⟩

/-- For the two-point laws `μ = (δ₁ + δ₂) / 2` and `ν = (δ₀ + δ₁) / 2` on `ℝ`, the common
submeasure `μ' = ν' = δ₁ / 2` forms an ordered component pair for `(μ, ν)`. -/
theorem isOrderedComponentPair_bernoulli_example :
    let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    let μ' : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    IsOrderedComponentPair μ ν μ' μ' := by
  refine ⟨Measure.le_iff.2 fun _ _ ↦ ?_, Measure.le_iff.2 fun _ _ ↦ ?_,
    IsStochasticallyDominated.refl _⟩
  · simp only [add_apply]; exact le_self_add
  · simp only [add_apply]; exact le_add_self

end OrderedComponentPairs

/-! ### Ordered Affinity (`α_O`), Maximal Component Pairs (`Φ*`), and Existence -/

section OrderedAffinityDef

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- The **ordered affinity** `α_O(μ, ν)` from `μ` to `ν`, defined as the supremum of
`μ'.real Set.univ` over all ordered component pairs `(μ', ν')` for `(μ, ν)`. -/
def orderedAffinity (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧ r = μ'.real Set.univ}

theorem orderedAffinity_def (μ ν : Measure S) :
    orderedAffinity μ ν =
      sSup {r : ℝ | ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧ r = μ'.real Set.univ} :=
  by rfl

/-- When `μ` is finite, the real masses of ordered component pairs for `(μ, ν)` are bounded above
by `μ.real Set.univ`. -/
theorem bddAbove_orderedComponentPair_masses (μ ν : Measure S) [IsFiniteMeasure μ] :
    BddAbove
      {r : ℝ | ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧ r = μ'.real Set.univ} := by
  refine ⟨μ.real Set.univ, ?_⟩; rintro _ ⟨μ', _, h, rfl⟩
  exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (Measure.measure_mono_left h.le_left .univ)

/-- Every ordered component pair for `(μ, ν)` has total mass at most `orderedAffinity μ ν` when `μ`
is finite. -/
theorem le_orderedAffinity_of_isOrderedComponentPair {μ ν μ' ν' : Measure S} [IsFiniteMeasure μ]
    (h : IsOrderedComponentPair μ ν μ' ν') : μ'.real Set.univ ≤ orderedAffinity μ ν := by
  exact le_csSup (bddAbove_orderedComponentPair_masses μ ν) ⟨μ', ν', h, rfl⟩

/-- Symmetric right-marginal formulation of `orderedAffinity` in terms of `ν'.real Set.univ`. -/
theorem orderedAffinity_eq_sSup_right (μ ν : Measure S) :
    orderedAffinity μ ν =
      sSup {r : ℝ | ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧ r = ν'.real Set.univ} :=
  by
  exact congrArg sSup <| Set.ext fun _ ↦
    ⟨fun ⟨μ', ν', h, hr⟩ ↦ ⟨μ', ν', h, hr.trans h.measureReal_univ_eq⟩,
      fun ⟨μ', ν', h, hr⟩ ↦ ⟨μ', ν', h, hr.trans h.measureReal_univ_eq.symm⟩⟩

/-- Bridge connecting `ProbabilityTheory.IsPartiallyDominatedAt` to `IsOrderedComponentPair`. -/
theorem isPartiallyDominatedAt_iff_exists_isOrderedComponentPair (μ ν : Measure S) (ε : ℝ) :
    ProbabilityTheory.IsPartiallyDominatedAt μ ν ε ↔
      ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧
        μ' Set.univ = ENNReal.ofReal ε ∧ ν' Set.univ = ENNReal.ofReal ε := by
  rw [ProbabilityTheory.isPartiallyDominatedAt_iff]
  exact ⟨fun ⟨μ', ν', h1, h2, h3, h4, h5⟩ ↦
      ⟨μ', ν', isOrderedComponentPair_iff.2 ⟨h1, h2, h5⟩, h3, h4⟩,
    fun ⟨μ', ν', hpair, h3, h4⟩ ↦
      ⟨μ', ν', hpair.le_left, hpair.le_right, h3, h4, hpair.isStochasticallyDominated⟩⟩

/-- Any ordered component pair `(μ', ν')` for `(μ, ν)` with `μ` finite witnesses partial
stochastic domination at level `μ'.real Set.univ`. -/
theorem IsOrderedComponentPair.isPartiallyDominatedAt {μ ν μ' ν' : Measure S}
    [IsFiniteMeasure μ] (h : IsOrderedComponentPair μ ν μ' ν') :
    ProbabilityTheory.IsPartiallyDominatedAt μ ν (μ'.real Set.univ) := by
  let _ : IsFiniteMeasure μ' := h.isFiniteMeasure_left
  rw [ProbabilityTheory.isPartiallyDominatedAt_iff]
  refine ⟨μ', ν', h.le_left, h.le_right, ?_, ?_, h.isStochasticallyDominated⟩
  · rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ' Set.univ)]
  · rw [← h.measure_univ_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ' Set.univ)]

/-- On Borel probability measures, `orderedAffinity (μ : Measure S) (ν : Measure S)` coincides with
the upstream canonical `ProbabilityTheory.orderedAffinity μ ν`. -/
theorem orderedAffinity_eq_probabilityTheory_orderedAffinity (μ ν : ProbabilityMeasure S) :
    orderedAffinity (μ : Measure S) (ν : Measure S) = ProbabilityTheory.orderedAffinity μ ν := by
  apply le_antisymm
  · rw [orderedAffinity_def]
    refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero _ _, by simp⟩ ?_
    rintro _ ⟨μ', ν', hpair, rfl⟩
    exact ProbabilityTheory.orderedAffinity_le_of_isPartiallyDominatedAt
      hpair.isPartiallyDominatedAt
  · rw [ProbabilityTheory.orderedAffinity_def]
    refine csSup_le ⟨0, le_rfl, ProbabilityTheory.isPartiallyDominatedAt_zero _ _⟩ ?_
    rintro ε ⟨hε0, hdom⟩
    obtain ⟨μ', ν', hpair, hμ', -⟩ :=
      (isPartiallyDominatedAt_iff_exists_isOrderedComponentPair _ _ _).1 hdom
    have hmass : μ'.real Set.univ = ε := by
      rw [measureReal_def, hμ', ENNReal.toReal_ofReal hε0]
    exact hmass ▸ le_orderedAffinity_of_isOrderedComponentPair hpair

/-- A pair `(μ', ν')` is a **maximal ordered component pair** for `(μ, ν)` if it is an ordered
component pair of maximum total mass. -/
def IsMaxOrderedComponentPair (μ ν μ' ν' : Measure S) : Prop :=
  IsOrderedComponentPair μ ν μ' ν' ∧
    ∀ μ'' ν'' : Measure S, IsOrderedComponentPair μ ν μ'' ν'' → μ''.real Set.univ ≤ μ'.real Set.univ

theorem isMaxOrderedComponentPair_def (μ ν μ' ν' : Measure S) :
    IsMaxOrderedComponentPair μ ν μ' ν' =
      (IsOrderedComponentPair μ ν μ' ν' ∧ ∀ μ'' ν'' : Measure S,
        IsOrderedComponentPair μ ν μ'' ν'' → μ''.real Set.univ ≤ μ'.real Set.univ) := by rfl

@[simp, grind =]
theorem isMaxOrderedComponentPair_iff {μ ν μ' ν' : Measure S} :
    IsMaxOrderedComponentPair μ ν μ' ν' ↔
      IsOrderedComponentPair μ ν μ' ν' ∧ ∀ μ'' ν'' : Measure S,
        IsOrderedComponentPair μ ν μ'' ν'' → μ''.real Set.univ ≤ μ'.real Set.univ := by rfl

/-- Underlying ordered component pair of a maximal ordered component pair. -/
theorem IsMaxOrderedComponentPair.isOrderedComponentPair {μ ν μ' ν' : Measure S}
    (h : IsMaxOrderedComponentPair μ ν μ' ν') : IsOrderedComponentPair μ ν μ' ν' := by exact h.1

/-- Mass-maximality bound of a maximal ordered component pair. -/
theorem IsMaxOrderedComponentPair.measureReal_univ_le {μ ν μ' ν' μ'' ν'' : Measure S}
    (h : IsMaxOrderedComponentPair μ ν μ' ν') (h'' : IsOrderedComponentPair μ ν μ'' ν'') :
    μ''.real Set.univ ≤ μ'.real Set.univ := by exact h.2 μ'' ν'' h''

/-- Equivalent right-marginal characterization of `IsMaxOrderedComponentPair`. -/
theorem isMaxOrderedComponentPair_iff_right {μ ν μ' ν' : Measure S} :
    IsMaxOrderedComponentPair μ ν μ' ν' ↔
      IsOrderedComponentPair μ ν μ' ν' ∧ ∀ μ'' ν'' : Measure S,
        IsOrderedComponentPair μ ν μ'' ν'' → ν''.real Set.univ ≤ ν'.real Set.univ := by
  rw [isMaxOrderedComponentPair_iff]
  refine ⟨fun ⟨h, hmax⟩ ↦ ⟨h, fun μ'' ν'' h'' ↦ ?_⟩, fun ⟨h, hmax⟩ ↦ ⟨h, fun μ'' ν'' h'' ↦ ?_⟩⟩
  · rw [← h''.measureReal_univ_eq, ← h.measureReal_univ_eq]; exact hmax μ'' ν'' h''
  · rw [h''.measureReal_univ_eq, h.measureReal_univ_eq]; exact hmax μ'' ν'' h''

/-- When `μ` is finite, `(μ', ν')` is a maximal ordered component pair for `(μ, ν)` if and only if
it is an ordered component pair with `μ'.real Set.univ = orderedAffinity μ ν`. -/
theorem isMaxOrderedComponentPair_iff_eq_orderedAffinity {μ ν μ' ν' : Measure S}
    [IsFiniteMeasure μ] :
    IsMaxOrderedComponentPair μ ν μ' ν' ↔
      IsOrderedComponentPair μ ν μ' ν' ∧ μ'.real Set.univ = orderedAffinity μ ν := by
  refine ⟨fun ⟨h, hmax⟩ ↦ ⟨h, le_antisymm (le_orderedAffinity_of_isOrderedComponentPair h) ?_⟩,
    fun ⟨h, heq⟩ ↦ ⟨h, fun _ _ h'' ↦ heq ▸ le_orderedAffinity_of_isOrderedComponentPair h''⟩⟩
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ'', ν'', h'', rfl⟩; exact hmax μ'' ν'' h''

/-- Classical affinity is nonnegative and bounded above by `orderedAffinity μ ν` when `μ` is finite.
-/
theorem affinity_le_orderedAffinity (μ ν : Measure S) [IsFiniteMeasure μ] :
    0 ≤ affinity μ ν ∧ affinity μ ν ≤ orderedAffinity μ ν := by
  rw [affinity_def]
  exact ⟨measureReal_nonneg,
    le_orderedAffinity_of_isOrderedComponentPair (isOrderedComponentPair_inf μ ν)⟩

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), `orderedAffinity μ ν` equals `affinity μ ν`.
-/
theorem orderedAffinity_eq_affinity_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y)
    (μ ν : Measure S) [IsFiniteMeasure μ] :
    orderedAffinity μ ν = affinity μ ν := by
  refine le_antisymm ?_ (affinity_le_orderedAffinity μ ν).2
  rw [orderedAffinity_def, affinity_def]
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ', ν', h, rfl⟩
  let _ : IsFiniteMeasure μ' := h.isFiniteMeasure_left
  have heq : μ' = ν' :=
    (isStochasticallyDominated_iff_eq_of_le_iff_eq h_id).1 h.isStochasticallyDominated
  have hle_inf : μ' ≤ μ ⊓ ν := le_inf h.le_left (heq ▸ h.le_right)
  have hfin_inf : (μ ⊓ ν) Set.univ ≠ ∞ :=
    ((Measure.measure_mono_left inf_le_left Set.univ).trans_lt (measure_lt_top μ Set.univ)).ne
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono hfin_inf (Measure.measure_mono_left hle_inf Set.univ)

end OrderedAffinityDef

section EqualityOrderTransfer

private lemma measure_map_mono {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : S → T} (hf : Measurable f) {ρ₁ ρ₂ : Measure S} (h : ρ₁ ≤ ρ₂) : ρ₁.map f ≤ ρ₂.map f :=
  Measure.le_iff.2 fun B hB ↦ by
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]; exact h (f ⁻¹' B)

private lemma map_measurableEquiv_inf {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (e : S ≃ᵐ T) (μ ν : Measure S) : (μ.map e) ⊓ (ν.map e) = (μ ⊓ ν).map e := by
  refine le_antisymm ?_ (le_inf (measure_map_mono e.measurable inf_le_left)
    (measure_map_mono e.measurable inf_le_right))
  have h1 : ((μ.map e) ⊓ (ν.map e)).map e.symm ≤ μ := by
    simpa [Measure.map_map e.symm.measurable e.measurable] using
      measure_map_mono e.symm.measurable (inf_le_left (a := μ.map e) (b := ν.map e))
  have h2 : ((μ.map e) ⊓ (ν.map e)).map e.symm ≤ ν := by
    simpa [Measure.map_map e.symm.measurable e.measurable] using
      measure_map_mono e.symm.measurable (inf_le_right (a := μ.map e) (b := ν.map e))
  simpa [Measure.map_map e.measurable e.symm.measurable] using
    measure_map_mono e.measurable (le_inf h1 h2)

/-- Pushing measures on `S` to `EqualityOrder S` identifies `orderedAffinity` with `affinity`. -/
theorem orderedAffinity_map_equalityOrder {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsFiniteMeasure μ] :
    orderedAffinity (μ.map (EqualityOrder.measurableEquiv S).symm)
      (ν.map (EqualityOrder.measurableEquiv S).symm) = affinity μ ν := by
  let e := (EqualityOrder.measurableEquiv S).symm
  rw [orderedAffinity_eq_affinity_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq), affinity_def,
    map_measurableEquiv_inf e μ ν, measureReal_def, Measure.map_apply e.measurable .univ,
    Set.preimage_univ, ← measureReal_def, ← affinity_def]

end EqualityOrderTransfer

section ExistencePolish

private lemma isTightMeasureSet_range_of_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {σ : ℕ → Measure S} {μ : Measure S} [IsFiniteMeasure μ] (hle : ∀ n, σ n ≤ μ) :
    IsTightMeasureSet (Set.range σ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ)) ε hε
  exact ⟨K, hK, fun _ ⟨n, hn⟩ ↦ hn ▸ (Measure.measure_mono_left (hle n) Kᶜ).trans (htail μ rfl)⟩

/-- On a preordered Polish Borel space with an order-closed topology, a maximal ordered component
pair `(μ', ν')` exists for every pair of finite measures `(μ, ν)`. -/
theorem exists_isMaxOrderedComponentPair {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ μ' ν' : Measure S, IsMaxOrderedComponentPair μ ν μ' ν' := by
  let A : Set ℝ :=
    {r : ℝ | ∃ μ' ν' : Measure S, IsOrderedComponentPair μ ν μ' ν' ∧ r = μ'.real Set.univ}
  have hA_ne : A.Nonempty := ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩
  have hA_bdd : BddAbove A := bddAbove_orderedComponentPair_masses μ ν
  obtain ⟨u, -, -, hu_tend, hu_mem⟩ :=
    (isLUB_csSup hA_ne hA_bdd).exists_seq_monotone_tendsto hA_ne
  choose μs νs hpair hu_eq using hu_mem
  let Cμ : ℝ≥0 := (μ Set.univ).toNNReal
  have hCμ : (Cμ : ℝ≥0∞) = μ Set.univ := ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)
  obtain ⟨μ', φ₁, hμ'_fin, hφ₁, -, hweak_μ⟩ := TauCeti.finite_measure_subseq_limit μs Cμ
    (fun n ↦ hCμ ▸ Measure.measure_mono_left (hpair n).le_left Set.univ)
    (isTightMeasureSet_range_of_le fun n ↦ (hpair n).le_left)
  let Cν : ℝ≥0 := (ν Set.univ).toNNReal
  have hCν : (Cν : ℝ≥0∞) = ν Set.univ := ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)
  obtain ⟨ν', φ₂, hν'_fin, hφ₂, -, hweak_ν⟩ :=
    TauCeti.finite_measure_subseq_limit (fun k ↦ νs (φ₁ k)) Cν
      (fun k ↦ hCν ▸ Measure.measure_mono_left (hpair (φ₁ k)).le_right Set.univ)
      (isTightMeasureSet_range_of_le fun k ↦ (hpair (φ₁ k)).le_right)
  let μsf : ℕ → FiniteMeasure S := fun k ↦ ⟨μs (φ₁ (φ₂ k)), (hpair _).isFiniteMeasure_left⟩
  let νsf : ℕ → FiniteMeasure S := fun k ↦ ⟨νs (φ₁ (φ₂ k)), (hpair _).isFiniteMeasure_right⟩
  have hμ_tend : Tendsto μsf atTop (𝓝 ⟨μ', hμ'_fin⟩) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ (hweak_μ g).comp hφ₂.tendsto_atTop
  have hν_tend : Tendsto νsf atTop (𝓝 ⟨ν', hν'_fin⟩) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ hweak_ν g
  have hμ'_le : μ' ≤ μ := le_of_tendsto_finiteMeasure_of_le_const (ν := ⟨μ, inferInstance⟩)
    hμ_tend (.of_forall fun k ↦ (hpair (φ₁ (φ₂ k))).le_left)
  have hν'_le : ν' ≤ ν := le_of_tendsto_finiteMeasure_of_le_const (ν := ⟨ν, inferInstance⟩)
    hν_tend (.of_forall fun k ↦ (hpair (φ₁ (φ₂ k))).le_right)
  have hdom : IsStochasticallyDominated μ' ν' :=
    isStochasticallyDominated_of_tendsto_finiteMeasure hμ_tend hν_tend
      fun k ↦ (hpair (φ₁ (φ₂ k))).isStochasticallyDominated
  have hmass_lim₁ :
      Tendsto (fun k ↦ (μs (φ₁ (φ₂ k))).real Set.univ) atTop (𝓝 (μ'.real Set.univ)) := by
    let _ : IsFiniteMeasure μ' := hμ'_fin
    have h1 : Tendsto (fun k ↦ ∫ x, (1 : S →ᵇ ℝ) x ∂μs (φ₁ (φ₂ k))) atTop
        (𝓝 (∫ x, (1 : S →ᵇ ℝ) x ∂μ')) := (hweak_μ 1).comp hφ₂.tendsto_atTop
    have hint : ∀ (ρ : Measure S) [IsFiniteMeasure ρ], ∫ x, (1 : S →ᵇ ℝ) x ∂ρ = ρ.real Set.univ :=
      fun ρ _ ↦ by simp
    have hfn : (fun k ↦ ∫ x, (1 : S →ᵇ ℝ) x ∂μs (φ₁ (φ₂ k))) =
        fun k ↦ (μs (φ₁ (φ₂ k))).real Set.univ := funext fun k ↦ by
      let _ : IsFiniteMeasure (μs (φ₁ (φ₂ k))) := (hpair _).isFiniteMeasure_left
      exact hint _
    rwa [hfn, hint μ'] at h1
  have hmass_lim₂ :
      Tendsto (fun k ↦ (μs (φ₁ (φ₂ k))).real Set.univ) atTop (𝓝 (orderedAffinity μ ν)) := by
    rw [show (fun k ↦ (μs (φ₁ (φ₂ k))).real Set.univ) = fun k ↦ u (φ₁ (φ₂ k)) from
      funext fun k ↦ (hu_eq (φ₁ (φ₂ k))).symm, orderedAffinity_def]
    exact hu_tend.comp (hφ₁.comp hφ₂).tendsto_atTop
  exact ⟨μ', ν', isMaxOrderedComponentPair_iff_eq_orderedAffinity.2
    ⟨⟨hμ'_le, hν'_le, hdom⟩, tendsto_nhds_unique hmass_lim₁ hmass_lim₂⟩⟩

end ExistencePolish

/-! ### Elementary Properties of Ordered Affinity -/

section OrderedAffinityProperties

private lemma isFiniteMeasure_ofReal_smul {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

section GeneralPreorder

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- `orderedAffinity μ ν` is nonnegative whenever `μ` is finite. -/
theorem orderedAffinity_nonneg (μ ν : Measure S) [IsFiniteMeasure μ] : 0 ≤ orderedAffinity μ ν :=
  (affinity_le_orderedAffinity μ ν).1.trans (affinity_le_orderedAffinity μ ν).2

/-- `orderedAffinity μ ν ≤ μ.real Set.univ` whenever `μ` is finite. -/
theorem orderedAffinity_le_left (μ ν : Measure S) [IsFiniteMeasure μ] :
    orderedAffinity μ ν ≤ μ.real Set.univ := by
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ', _, h, rfl⟩
  exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (Measure.measure_mono_left h.le_left .univ)

/-- `orderedAffinity μ ν ≤ ν.real Set.univ` whenever `ν` is finite. -/
theorem orderedAffinity_le_right (μ ν : Measure S) [IsFiniteMeasure ν] :
    orderedAffinity μ ν ≤ ν.real Set.univ := by
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ', ν', h, rfl⟩; rw [h.measureReal_univ_eq]
  exact ENNReal.toReal_mono (measure_ne_top ν Set.univ) (Measure.measure_mono_left h.le_right .univ)

/-- For finite measures `μ` and `ν`,
`0 ≤ orderedAffinity μ ν ≤ min (μ.real Set.univ) (ν.real Set.univ)`. -/
theorem orderedAffinity_nonneg_and_le_min (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ orderedAffinity μ ν ∧ orderedAffinity μ ν ≤ min (μ.real Set.univ) (ν.real Set.univ) :=
  ⟨orderedAffinity_nonneg μ ν, le_min (orderedAffinity_le_left μ ν) (orderedAffinity_le_right μ ν)⟩

/-- For a probability measure `μ`, `orderedAffinity μ ν ≤ 1`. -/
theorem orderedAffinity_le_one (μ ν : Measure S) [IsProbabilityMeasure μ] :
    orderedAffinity μ ν ≤ 1 :=
  (orderedAffinity_le_left μ ν).trans_eq probReal_univ

@[simp]
theorem orderedAffinity_self (μ : Measure S) [IsFiniteMeasure μ] :
    orderedAffinity μ μ = μ.real Set.univ :=
  le_antisymm (orderedAffinity_le_left μ μ)
    (le_orderedAffinity_of_isOrderedComponentPair
      (isOrderedComponentPair_self_of_isStochasticallyDominated (.refl μ)))

@[simp]
theorem orderedAffinity_zero_left (ν : Measure S) : orderedAffinity (0 : Measure S) ν = 0 :=
  le_antisymm ((orderedAffinity_le_left 0 ν).trans_eq (by simp)) (orderedAffinity_nonneg 0 ν)

@[simp]
theorem orderedAffinity_zero_right (μ : Measure S) : orderedAffinity μ (0 : Measure S) = 0 := by
  refine le_antisymm ((orderedAffinity_le_right μ 0).trans_eq (by simp))
    (le_csSup ⟨0, ?_⟩ ⟨0, 0, isOrderedComponentPair_zero μ 0, by simp⟩)
  rintro _ ⟨μ', ν', h, rfl⟩; rw [h.measureReal_univ_eq]
  exact ENNReal.toReal_mono (measure_ne_top (0 : Measure S) .univ)
    (Measure.measure_mono_left h.le_right .univ)

private lemma mul_orderedAffinity_le_smul {μ ν : Measure S} [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) :
    c * orderedAffinity μ ν ≤ orderedAffinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) := by
  let _ : IsFiniteMeasure (ENNReal.ofReal c • μ) := isFiniteMeasure_ofReal_smul μ c
  suffices orderedAffinity μ ν ≤
      c⁻¹ * orderedAffinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) by
    have hmul := mul_le_mul_of_nonneg_left this hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ', ν', h, rfl⟩
  have hsmul := le_orderedAffinity_of_isOrderedComponentPair (h.smul (ENNReal.ofReal c))
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ← measureReal_def] at hsmul
  have hmul := mul_le_mul_of_nonneg_left hsmul (inv_nonneg.2 hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

/-- Positive homogeneity of `orderedAffinity`: for `c ≥ 0` and finite measure `μ`,
`orderedAffinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * orderedAffinity μ ν`. -/
theorem orderedAffinity_smul (μ ν : Measure S) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    orderedAffinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * orderedAffinity μ ν := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · let _ : IsFiniteMeasure (ENNReal.ofReal c • μ) := isFiniteMeasure_ofReal_smul μ c
    refine le_antisymm ?_ (mul_orderedAffinity_le_smul hc_pos)
    have hinv := mul_orderedAffinity_le_smul (μ := ENNReal.ofReal c • μ)
      (ν := ENNReal.ofReal c • ν) (inv_pos.2 hc_pos)
    have hcancel : ∀ ρ : Measure S, ENNReal.ofReal c⁻¹ • (ENNReal.ofReal c • ρ) = ρ := fun ρ ↦ by
      rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hc), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one, one_smul]
    rw [hcancel μ, hcancel ν] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

end GeneralPreorder

section PolishCharacterization

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- On a preordered Polish Borel space with an order-closed topology, finite measures `μ` and `ν`
satisfy `orderedAffinity μ ν = μ.real Set.univ` and `orderedAffinity μ ν = ν.real Set.univ` if and
only if `IsStochasticallyDominated μ ν`. -/
theorem orderedAffinity_eq_univ_iff (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (orderedAffinity μ ν = μ.real Set.univ ∧ orderedAffinity μ ν = ν.real Set.univ) ↔
      IsStochasticallyDominated μ ν := by
  constructor
  · rintro ⟨hμ_eq, hν_eq⟩
    obtain ⟨μ', ν', hmax⟩ := exists_isMaxOrderedComponentPair μ ν
    obtain ⟨hpair, hmass_eq⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
    let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
    have hμ'_univ : μ' Set.univ = μ Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ' .univ) (measure_ne_top μ .univ)).1
        (hmass_eq.trans hμ_eq)
    have hsub : μ - μ' = 0 := Measure.measure_univ_eq_zero.1 <| by
      rw [Measure.sub_apply .univ hpair.le_left, hμ'_univ, tsub_self]
    have hμ'_eq_μ : μ' = μ := by simpa [hsub] using Measure.sub_add_cancel_of_le hpair.le_left
    have hμν_univ : μ Set.univ = ν Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ .univ) (measure_ne_top ν .univ)).1
        (hμ_eq.symm.trans hν_eq)
    refine isStochasticallyDominated_iff.2 ⟨hμν_univ, fun I hI hUp ↦ ?_⟩
    exact (hμ'_eq_μ ▸ hpair.isStochasticallyDominated.measure_upperSet_le hI hUp).trans
      (Measure.measure_mono_left hpair.le_right I)
  · intro hdom
    have hμ_eq : orderedAffinity μ ν = μ.real Set.univ := le_antisymm (orderedAffinity_le_left μ ν)
      (le_orderedAffinity_of_isOrderedComponentPair
        (isOrderedComponentPair_self_of_isStochasticallyDominated hdom))
    exact ⟨hμ_eq, hμ_eq.trans (by simp only [measureReal_def, hdom.measure_univ_eq])⟩

/-- For Borel probability measures `μ` and `ν` on a preordered Polish space with an order-closed
topology, `orderedAffinity μ ν = 1` holds if and only if `IsStochasticallyDominated μ ν`. -/
theorem orderedAffinity_eq_one_iff (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity μ ν = 1 ↔ IsStochasticallyDominated μ ν := by
  rw [← orderedAffinity_eq_univ_iff μ ν, probReal_univ, probReal_univ, and_self]

end PolishCharacterization

end OrderedAffinityProperties

/-! ### Equivalent Representations and Order-Maximal Couplings -/

section EquivalentRepresentations

section CouplingComponent

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- Restricting any coupling `π` of `(μ, ν)` to `orderGraph S` and taking marginals yields an
ordered component pair for `(μ, ν)`. -/
theorem isOrderedComponentPair_restrict_orderGraph {π : Measure (S × S)} {μ ν : Measure S}
    (hπ : TauCeti.IsCoupling π μ ν) :
    IsOrderedComponentPair μ ν (π.restrict (orderGraph S)).fst (π.restrict (orderGraph S)).snd := by
  have hfst_le : (π.restrict (orderGraph S)).fst ≤ μ := hπ.fst_eq ▸
    Measure.le_iff.2 fun B hB ↦ by
      rw [Measure.fst_apply hB, Measure.fst_apply hB]; exact Measure.restrict_le_self _
  have hsnd_le : (π.restrict (orderGraph S)).snd ≤ ν := hπ.snd_eq ▸
    Measure.le_iff.2 fun B hB ↦ by
      rw [Measure.snd_apply hB, Measure.snd_apply hB]; exact Measure.restrict_le_self _
  refine ⟨hfst_le, hsnd_le, isStochasticallyDominated_iff.2 ⟨?_, fun I hI hUp ↦ ?_⟩⟩
  · rw [Measure.fst_apply .univ, Measure.snd_apply .univ, Set.preimage_univ, Set.preimage_univ]
  · rw [Measure.fst_apply hI, Measure.snd_apply hI,
      Measure.restrict_apply (measurable_fst hI), Measure.restrict_apply (measurable_snd hI)]
    exact measure_mono fun p ⟨hpI, hple⟩ ↦ ⟨hUp (mem_orderGraph_iff.1 hple) hpI, hple⟩

/-- For any coupling `π` of `(μ, ν)` with `μ` finite, `π.real (orderGraph S) ≤ orderedAffinity μ ν`.
-/
theorem measureReal_orderGraph_le_orderedAffinity {π : Measure (S × S)} {μ ν : Measure S}
    [IsFiniteMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) :
    π.real (orderGraph S) ≤ orderedAffinity μ ν := by
  have hmass : ((π.restrict (orderGraph S)).fst).real Set.univ = π.real (orderGraph S) := by
    rw [measureReal_def, Measure.fst_apply .univ, Set.preimage_univ, Measure.restrict_apply .univ,
      Set.univ_inter, ← measureReal_def]
  exact hmass ▸ le_orderedAffinity_of_isOrderedComponentPair
    (isOrderedComponentPair_restrict_orderGraph hπ)

/-- A coupling `π` of `(μ, ν)` is an **order-maximal coupling** if
`π.real (orderGraph S) = orderedAffinity μ ν`. -/
def IsOrderMaximalCoupling (π : Measure (S × S)) (μ ν : Measure S) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ π.real (orderGraph S) = orderedAffinity μ ν

theorem isOrderMaximalCoupling_def (π : Measure (S × S)) (μ ν : Measure S) :
    IsOrderMaximalCoupling π μ ν =
      (TauCeti.IsCoupling π μ ν ∧ π.real (orderGraph S) = orderedAffinity μ ν) := by rfl

@[simp, grind =]
theorem isOrderMaximalCoupling_iff {π : Measure (S × S)} {μ ν : Measure S} :
    IsOrderMaximalCoupling π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ π.real (orderGraph S) = orderedAffinity μ ν := by rfl

/-- Underlying coupling property of an order-maximal coupling. -/
theorem IsOrderMaximalCoupling.isCoupling {π : Measure (S × S)} {μ ν : Measure S}
    (h : IsOrderMaximalCoupling π μ ν) : TauCeti.IsCoupling π μ ν := by exact h.1

/-- Order-graph probability identity of an order-maximal coupling. -/
theorem IsOrderMaximalCoupling.measureReal_orderGraph {π : Measure (S × S)} {μ ν : Measure S}
    (h : IsOrderMaximalCoupling π μ ν) : π.real (orderGraph S) = orderedAffinity μ ν := by exact h.2

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), `upperSetDiscrepancy` of probability
measures equals the classical total-variation event supremum. -/
theorem upperSetDiscrepancy_eq_sSup_abs_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = |μ.real B - ν.real B|} := by
  rw [upperSetDiscrepancy_def, ← sSup_measureReal_sub_eq_sSup_abs μ ν]
  congr 1; ext r; exact ⟨fun ⟨I, hI, _, hr⟩ ↦ ⟨I, hI, hr⟩,
    fun ⟨B, hB, hr⟩ ↦ ⟨B, hB, isUpperSet_of_le_iff_eq h_id B, hr⟩⟩

end CouplingComponent

section PolishDuality

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- Existence of an order-maximal coupling for equal-mass finite Borel measures on a preordered
Polish space with an order-closed topology, constructed by gluing a monotone coupling of a maximal
ordered component pair `(μ', ν')` with a coupling of `(μ - μ', ν - ν')`. -/
theorem exists_isOrderMaximalCoupling_of_measure_univ_eq {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (S × S), IsOrderMaximalCoupling π μ ν := by
  obtain ⟨μ', ν', hmax⟩ := exists_isMaxOrderedComponentPair μ ν
  obtain ⟨hpair, hmass_eq⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
  let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
  obtain ⟨π', hπ'_mono⟩ :=
    exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'.2
      hpair.isStochasticallyDominated
  have hπ'_cpl : TauCeti.IsCoupling π' μ' ν' := hπ'_mono.isCoupling
  obtain ⟨ρ, -, hπ_cpl, -⟩ := exists_isCoupling_add_of_le_marginals hmass
    (hπ'_cpl.fst_eq.trans_le hpair.le_left) (hπ'_cpl.snd_eq.trans_le hpair.le_right)
  let _ : IsFiniteMeasure (π' + ρ) := hπ_cpl.isFiniteMeasure
  refine ⟨π' + ρ, hπ_cpl, le_antisymm (measureReal_orderGraph_le_orderedAffinity hπ_cpl) ?_⟩
  have hπ'_G : π' (orderGraph S) = μ' Set.univ := by
    have hcompl : π' (orderGraph S)ᶜ = 0 := by rw [orderGraph_def]; exact ae_iff.1 hπ'_mono.ae_le
    have huniv : π' Set.univ = μ' Set.univ := by
      rw [← hπ'_cpl.fst_eq, Measure.fst_apply .univ, Set.preimage_univ]
    simpa [hcompl, huniv] using
      measure_add_measure_compl (μ := π') (s := orderGraph S) measurableSet_orderGraph
  have hle_enn : μ' Set.univ ≤ (π' + ρ) (orderGraph S) := by
    rw [← hπ'_G, add_apply]; exact le_self_add
  have hle_real := ENNReal.toReal_mono (measure_ne_top (π' + ρ) (orderGraph S)) hle_enn
  rwa [← measureReal_def, ← measureReal_def, hmass_eq] at hle_real

/-- For Borel probability measures `μ` and `ν` on a preordered Polish space with an order-closed
topology, `orderedAffinity μ ν = 1 - upperSetDiscrepancy μ ν`. -/
theorem orderedAffinity_eq_one_sub_upperSetDiscrepancy (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity μ ν = 1 - upperSetDiscrepancy μ ν := by
  apply le_antisymm
  · refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
    rintro _ ⟨μ', ν', hpair, rfl⟩
    let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
    let _ : IsFiniteMeasure ν' := hpair.isFiniteMeasure_right
    suffices upperSetDiscrepancy μ ν ≤ 1 - μ'.real Set.univ by linarith
    rw [upperSetDiscrepancy_def]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩ ?_
    rintro _ ⟨I, hI, hUp, rfl⟩
    have hsub_μ : (μ - μ').real I ≤ (μ - μ').real Set.univ := measureReal_mono (subset_univ I)
    have hsub_I : (μ - μ').real I = μ.real I - μ'.real I := by
      rw [measureReal_def, Measure.sub_apply hI hpair.le_left,
        ENNReal.toReal_sub_of_le (Measure.measure_mono_left hpair.le_left I) (measure_ne_top μ I),
        ← measureReal_def, ← measureReal_def]
    have hsub_univ : (μ - μ').real Set.univ = 1 - μ'.real Set.univ := by
      rw [measureReal_def, Measure.sub_apply .univ hpair.le_left,
        ENNReal.toReal_sub_of_le (Measure.measure_mono_left hpair.le_left .univ)
          (measure_ne_top μ .univ), ← measureReal_def, ← measureReal_def, probReal_univ]
    have hdom_I : μ'.real I ≤ ν'.real I := ENNReal.toReal_mono (measure_ne_top ν' I)
      (hpair.isStochasticallyDominated.measure_upperSet_le hI hUp)
    have hν_I : ν'.real I ≤ ν.real I :=
      ENNReal.toReal_mono (measure_ne_top ν I) (Measure.measure_mono_left hpair.le_right I)
    linarith
  · obtain ⟨π, hπ_cpl, hπ_eq, -⟩ := exists_max_order_coupling_polish μ ν
    exact hπ_eq ▸ measureReal_orderGraph_le_orderedAffinity hπ_cpl

/-- Representation of `orderedAffinity` via measurable upper sets for Borel probability measures. -/
theorem orderedAffinity_eq_one_sub_sSup_isUpperSet (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity μ ν =
      1 - sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by
  rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy, upperSetDiscrepancy_def]

/-- Representation of `orderedAffinity` via open upper sets for Borel probability measures. -/
theorem orderedAffinity_eq_one_sub_sSup_isOpen_isUpperSet (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity μ ν =
      1 - sSup {r : ℝ | ∃ I : Set S, IsOpen I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by
  rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy,
    upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet μ ν (by simp)]

/-- Representation of `orderedAffinity` via closed lower sets for Borel probability measures. -/
theorem orderedAffinity_eq_one_sub_sSup_isClosed_isLowerSet (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity μ ν =
      1 - sSup {r : ℝ | ∃ D : Set S, IsClosed D ∧ IsLowerSet D ∧ r = ν.real D - μ.real D} := by
  rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy,
    upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet μ ν (by simp)]

/-- For Borel probability measures `μ` and `ν` on a preordered Polish space with an order-closed
topology, `orderedAffinity μ ν` is attained by an order-maximal coupling and bounds
`π.real (orderGraph S)` above over all couplings `π` of `μ` and `ν`. -/
theorem exists_isCoupling_orderGraph_eq_orderedAffinity (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧
      π.real (orderGraph S) = orderedAffinity μ ν) ∧
      ∀ π : Measure (S × S), TauCeti.IsCoupling π μ ν →
        π.real (orderGraph S) ≤ orderedAffinity μ ν := by
  refine ⟨?_, fun _ hπ ↦ measureReal_orderGraph_le_orderedAffinity hπ⟩
  obtain ⟨π, hπ_cpl, hπ_eq, -⟩ := exists_max_order_coupling_polish μ ν
  exact ⟨π, hπ_cpl, hπ_eq.trans (orderedAffinity_eq_one_sub_upperSetDiscrepancy μ ν).symm⟩

/-! ### Dirac Ordered Affinity and Coupling Integral Bound -/

/-- For Dirac masses on `S`, `orderedAffinity (δ_x) (δ_y)` equals the indicator of `orderGraph S`
at `(x, y)`. -/
theorem orderedAffinity_dirac (x y : S) :
    orderedAffinity (Measure.dirac x) (Measure.dirac y) =
      (orderGraph S).indicator (1 : S × S → ℝ) (x, y) := by
  obtain ⟨⟨π, hπ_cpl, hπ_eq⟩, -⟩ :=
    exists_isCoupling_orderGraph_eq_orderedAffinity (Measure.dirac x) (Measure.dirac y)
  rw [← hπ_eq, hπ_cpl.eq_dirac, measureReal_def,
    Measure.dirac_apply' (x, y) measurableSet_orderGraph]
  by_cases hxy : (x, y) ∈ orderGraph S <;> simp [hxy]

/-- Conditional `ite` form of `orderedAffinity_dirac`. -/
theorem orderedAffinity_dirac_eq_ite (x y : S) [Decidable (x ≤ y)] :
    orderedAffinity (Measure.dirac x) (Measure.dirac y) = if x ≤ y then 1 else 0 := by
  rw [orderedAffinity_dirac]; by_cases hxy : x ≤ y <;> simp [hxy]

/-- The map `(x, y) ↦ orderedAffinity (δ_x) (δ_y)` is jointly measurable on `S × S`. -/
theorem measurable_orderedAffinity_dirac :
    Measurable (fun p : S × S ↦ orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2)) := by
  rw [show (fun p : S × S ↦ orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2)) =
    (orderGraph S).indicator (1 : S × S → ℝ) from funext fun p ↦ orderedAffinity_dirac p.1 p.2]
  exact measurable_const.indicator measurableSet_orderGraph

/-- Integrating `orderedAffinity (δ_{p.1}) (δ_{p.2})` against any measure `π` on `S × S` gives
`π.real (orderGraph S)`. -/
theorem integral_orderedAffinity_dirac_eq (π : Measure (S × S)) :
    ∫ p, orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2) ∂π = π.real (orderGraph S) := by
  rw [show (fun p : S × S ↦ orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2)) =
      (orderGraph S).indicator (1 : S × S → ℝ) from funext fun p ↦ orderedAffinity_dirac p.1 p.2,
    integral_indicator_one measurableSet_orderGraph]

/-- For any coupling `π` of `(μ, ν)` with `μ` finite,
`∫ p, orderedAffinity (δ_{p.1}) (δ_{p.2}) ∂π ≤ orderedAffinity μ ν`. -/
theorem integral_orderedAffinity_dirac_le {π : Measure (S × S)} {μ ν : Measure S}
    [IsFiniteMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2) ∂π ≤ orderedAffinity μ ν := by
  rw [integral_orderedAffinity_dirac_eq π]
  exact measureReal_orderGraph_le_orderedAffinity hπ

/-- For an order-maximal coupling `π` of `(μ, ν)`,
`∫ p, orderedAffinity (δ_{p.1}) (δ_{p.2}) ∂π = orderedAffinity μ ν`. -/
theorem IsOrderMaximalCoupling.integral_orderedAffinity_dirac {π : Measure (S × S)}
    {μ ν : Measure S} (hπ : IsOrderMaximalCoupling π μ ν) :
    ∫ p, orderedAffinity (Measure.dirac p.1) (Measure.dirac p.2) ∂π = orderedAffinity μ ν := by
  rw [integral_orderedAffinity_dirac_eq π, hπ.measureReal_orderGraph]

/-! ### Recovering Nachbin–Strassen and Classical Maximal Couplings -/

/-- Whenever `μ ≼_sd ν` for Borel probability measures on a preordered Polish space with an
order-closed topology, an order-maximal coupling has `π.real (orderGraph S) = 1` and is a monotone
coupling, recovering the Nachbin–Strassen theorem. -/
theorem exists_order_maximal_coupling_eq_one_of_isStochasticallyDominated
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : IsStochasticallyDominated μ ν) :
    ∃ π : Measure (S × S), IsOrderMaximalCoupling π μ ν ∧
      π.real (orderGraph S) = 1 ∧ IsMonotoneCoupling π μ ν := by
  obtain ⟨⟨π, hπ_cpl, hπ_eq⟩, -⟩ := exists_isCoupling_orderGraph_eq_orderedAffinity μ ν
  have hπ1 : π.real (orderGraph S) = 1 := hπ_eq.trans ((orderedAffinity_eq_one_iff μ ν).2 hdom)
  let _ : IsProbabilityMeasure π := hπ_cpl.isProbabilityMeasure
  have hmono : IsMonotoneCoupling π μ ν := by
    rw [isMonotoneCoupling_iff]; refine ⟨hπ_cpl, ?_⟩; rw [ae_iff]
    have hset : {a : S × S | ¬a.1 ≤ a.2} = (orderGraph S)ᶜ := by ext p; simp
    have hcompl : π.real (orderGraph S)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub measurableSet_orderGraph, hπ1, sub_self]
    rw [hset]; exact ((ENNReal.toReal_eq_zero_iff _).1 hcompl).resolve_right (measure_ne_top π _)
  exact ⟨π, ⟨hπ_cpl, hπ_eq⟩, hπ1, hmono⟩

end PolishDuality

section RecoverMaximalCoupling

/-- Specializing order-maximal couplings and `orderedAffinity_map_equalityOrder` to
`EqualityOrder S` recovers the existence and optimality of classical maximal couplings attaining
`affinity μ ν` on `Set.diagonal S`. -/
theorem exists_maximal_coupling_via_equalityOrder {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧ π.real (Set.diagonal S) = affinity μ ν) ∧
      ∀ π : Measure (S × S), TauCeti.IsCoupling π μ ν → π.real (Set.diagonal S) ≤ affinity μ ν := by
  let e := EqualityOrder.measurableEquiv S
  let μE : Measure (EqualityOrder S) := μ.map e.symm
  let νE : Measure (EqualityOrder S) := ν.map e.symm
  have : IsProbabilityMeasure μE :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure νE :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  obtain ⟨⟨πE, hπE_cpl, hπE_eq⟩, hπE_max⟩ := exists_isCoupling_orderGraph_eq_orderedAffinity μE νE
  have haff : orderedAffinity μE νE = affinity μ ν := orderedAffinity_map_equalityOrder μ ν
  let g : EqualityOrder S × EqualityOrder S → S × S := Prod.map e e
  let g_inv : S × S → EqualityOrder S × EqualityOrder S := Prod.map e.symm e.symm
  have hg : Measurable g := e.measurable.prodMap e.measurable
  have hg_inv : Measurable g_inv := e.symm.measurable.prodMap e.symm.measurable
  have hpre_diag : g ⁻¹' Set.diagonal S = orderGraph (EqualityOrder S) := by
    ext ⟨x, y⟩; simp [g, e, EqualityOrder.ext_iff]
  have hpre_symm : g_inv ⁻¹' orderGraph (EqualityOrder S) = Set.diagonal S := by
    ext ⟨x, y⟩; simp [g_inv, e, EqualityOrder.ext_iff]
  refine ⟨⟨πE.map g, ?_, ?_⟩, fun π hπ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hg,
        show Prod.fst ∘ g = (e : _ → _) ∘ Prod.fst from rfl,
        ← Measure.map_map e.measurable measurable_fst, ← Measure.fst, hπE_cpl.fst_eq]
      simp [μE, Measure.map_map e.measurable e.symm.measurable]
    · rw [Measure.snd, Measure.map_map measurable_snd hg,
        show Prod.snd ∘ g = (e : _ → _) ∘ Prod.snd from rfl,
        ← Measure.map_map e.measurable measurable_snd, ← Measure.snd, hπE_cpl.snd_eq]
      simp [νE, Measure.map_map e.measurable e.symm.measurable]
  · rw [measureReal_def, Measure.map_apply hg isClosed_diagonal.measurableSet, hpre_diag,
      ← measureReal_def, hπE_eq, haff]
  · have hπ_symm : TauCeti.IsCoupling (π.map g_inv) μE νE :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hg_inv,
            show Prod.fst ∘ g_inv = (e.symm : _ → _) ∘ Prod.fst from rfl,
            ← Measure.map_map e.symm.measurable measurable_fst, ← Measure.fst, hπ.fst_eq],
       by rw [Measure.snd, Measure.map_map measurable_snd hg_inv,
            show Prod.snd ∘ g_inv = (e.symm : _ → _) ∘ Prod.snd from rfl,
            ← Measure.map_map e.symm.measurable measurable_snd, ← Measure.snd, hπ.snd_eq]⟩
    have hle := hπE_max (π.map g_inv) hπ_symm
    rwa [measureReal_def, Measure.map_apply hg_inv measurableSet_orderGraph, hpre_symm,
      ← measureReal_def, haff] at hle

end RecoverMaximalCoupling

end EquivalentRepresentations

/-! ### Non-Vacuity Sanity Checks -/

section SanityChecks

/-- For the shifted two-point laws `μ = (δ₁ + δ₂) / 2` and `ν = (δ₀ + δ₁) / 2` on `ℝ`,
`orderedAffinity μ ν = 1 / 2` while `orderedAffinity ν μ = 1`. -/
theorem orderedAffinity_bernoulli_example_values :
    let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    orderedAffinity μ ν = 1 / 2 ∧ orderedAffinity ν μ = 1 := by
  intro μ ν
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy μ ν]
    have hle := measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν)
      (measurableSet_Ici (a := (2 : ℝ))) (IsUpperSet.Ici 2)
    have hμ2 : μ.real (Set.Ici 2) = 1 / 2 := by
      simp [μ, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    have hν2 : ν.real (Set.Ici 2) = 0 := by
      simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    linarith
  · have hle := le_orderedAffinity_of_isOrderedComponentPair (μ := μ) (ν := ν)
      isOrderedComponentPair_bernoulli_example
    have hm : ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)).real Set.univ = 1 / 2 := by
      simp [measureReal_def]
    linarith
  · rw [orderedAffinity_eq_one_iff ν μ]
    exact ((isStochasticallyDominated_dirac_of_le (by norm_num : (0 : ℝ) ≤ 1)).smul _).add
      ((isStochasticallyDominated_dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul _)

end SanityChecks

end Papers.arxiv_2410_00472
