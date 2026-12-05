module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2410_00472.MonotoneKernels
public import Papers.arxiv_2410_00472.TotalOrderedVariation

import Mathlib.MeasureTheory.Measure.Sub

/-!
# Nonexpansiveness, Order Coupling Bounds, and Uniform Ergodicity

This module formalizes Sections 5.3, 5.4, and 5.5 (`tov4.tex` lines 1242–1445) together with the
Appendix 6.3 proofs of Theorem 5.4 and Lemma 5.5 (`tov4.tex` lines 2227–2314) of Kamihigashi and
Stachurski (`arXiv:2410.00472`), under standard Lean axioms:

1. **Nonexpansiveness (`Section 5.3`)**: preservation of stochastic monotonicity under kernel
   composition and powers (`isStochasticallyMonotoneKernel_pow`), nonexpansiveness of
   `totalOrderedVariation` under monotone Markov kernels and their powers (`\eqref{eq:netov}`),
   and recovery of classical total-variation nonexpansiveness (`\eqref{eq:netv}`) by transporting
   to `EqualityOrder`.
2. **Order coupling bound for Markov chains (`Section 5.4`)**: directional ordered-affinity
   deficit bounds (`\eqref{eq:ido}`), existence of coupled Markov chains satisfying the
   bidirectional order coupling inequality (`\eqref{eq:do}`), and specialization via
   `EqualityOrder` to Doeblin's meeting-time total-variation inequality (`\eqref{eq:d}`).
3. **Uniform ergodicity and sharpness (`Section 5.5` and `Appendix 6.3`)**: residual-measure
   contraction for `orderedDeficit` and `totalOrderedVariation` (`\label{t:ue}`,
   `\eqref{eq:fbod}`), the `TotalOrderedVariationSpace` pushforward map
   `pushTotalOrderedVariation` and its Banach contraction property, unimprovability of the
   contraction rate `1 - σ(P)` when `S` is nontrivial and downward-directed (`\label{l:cbi}`,
   `\eqref{eq:ev}`, `\eqref{eq:ev2}`), and existence, uniqueness, and geometric
   `totalOrderedVariation` convergence to the stationary distribution when `σ(P^m) > 0`
   (`\label{c:ue}`, `\eqref{eq:ifbod}`).

## Main declarations

All declarations below live in `Papers.arxiv_2410_00472`:

* `isMarkovKernel_pow`, `isStochasticallyMonotoneKernel_comp`,
  `isStochasticallyMonotoneKernel_pow`, `totalOrderedVariation_comp_le`,
  `totalOrderedVariation_pow_comp_le`, `tvDist_comp_le_via_equalityOrder`
* `one_sub_orderedAffinity_pow_comp_le_absorbing`,
  `exists_coupled_markovChainLaw_totalOrderedVariation_le`,
  `exists_coupled_markovChainLaw_tvDist_le_via_equalityOrder`
* `invariant_pow`, `orderedDeficit_comp_le_mul`, `totalOrderedVariation_comp_le_mul`,
  `pushTotalOrderedVariation`, `contractingWith_pushTotalOrderedVariation`
* `exists_lt_orderedAffinity_of_orderedErgodicityCoeff_lt_one`,
  `exists_gt_mul_totalOrderedVariation_of_gt_orderedErgodicityCoeff`
* `totalOrderedVariation_pow_comp_le_stationary`,
  `tendsto_totalOrderedVariation_pow_comp_stationary`,
  `existsUnique_stationary_probabilityMeasure`,
  `exists_unique_stationary_and_geometric_totalOrderedVariation`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* Section 5.3, `\eqref{eq:netv}`, `\eqref{eq:netov}` (lines 1242–1271): `isMarkovKernel_pow`,
  `isStochasticallyMonotoneKernel_comp`, `isStochasticallyMonotoneKernel_pow`,
  `totalOrderedVariation_comp_le`, `totalOrderedVariation_pow_comp_le`,
  `totalOrderedVariation_comp_le_of_le_iff_eq`, `tvDist_comp_le_via_equalityOrder`,
  `tvDist_comp_le_polish_via_totalOrderedVariation`.
* Section 5.4, `\eqref{eq:d}`, `\eqref{eq:do}`, `\eqref{eq:ido}` (lines 1274–1358):
  `one_sub_orderedAffinity_pow_comp_le_absorbing`,
  `one_sub_orderedAffinity_pow_comp_le_absorbing_swap`,
  `exists_coupled_markovChainLaw_totalOrderedVariation_le_of_isCoupling`,
  `exists_coupled_markovChainLaw_totalOrderedVariation_le`,
  `exists_coupled_markovChainLaw_tvDist_le_via_equalityOrder`.
* `\label{t:ue}`, `\eqref{eq:fbod}` (Theorem 5.4, lines 1380–1394, 2227–2270):
  `orderedDeficit_comp_le_mul`, `totalOrderedVariation_eq_orderedDeficit_add`,
  `totalOrderedVariation_comp_le_mul`, `pushTotalOrderedVariation`,
  `contractingWith_pushTotalOrderedVariation`.
* `\label{l:cbi}`, `\eqref{eq:ev}`, `\eqref{eq:ev2}` (Lemma 5.5, lines 1398–1411, 2272–2314):
  `exists_lt_orderedAffinity_of_orderedErgodicityCoeff_lt_one`,
  `exists_gt_mul_totalOrderedVariation_of_gt_orderedErgodicityCoeff`.
* `\label{c:ue}`, `\eqref{eq:ifbod}` (Corollary 5.6, lines 1418–1445): `invariant_pow`,
  `totalOrderedVariation_pow_comp_le_stationary`,
  `tendsto_totalOrderedVariation_pow_comp_stationary`,
  `existsUnique_stationary_probabilityMeasure`,
  `exists_unique_stationary_and_geometric_totalOrderedVariation`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter Function MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity totalOrderedVariation
open scoped ENNReal NNReal

/-! ### Kernel Powers, Monotonicity, and Nonexpansiveness -/

section Nonexpansiveness

private lemma comp_dirac_local {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) (x : S₀) : P ∘ₘ Measure.dirac x = P x := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, lintegral_dirac' x (P.measurable_coe hB)]

private lemma isProbabilityMeasure_map_of_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

/-- Every power `P ^ t` of a Markov kernel `P : Kernel S S` is a Markov kernel. -/
theorem isMarkovKernel_pow {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) : IsMarkovKernel (P ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    change IsMarkovKernel Kernel.id
    infer_instance
  | succ t ih =>
    rw [Kernel.pow_add, pow_one]
    infer_instance

/-- Composition of a stochastically monotone Markov kernel `Q` with a stochastically monotone
kernel `P` is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_comp
    {S₀ S₁ S₂ : Type*} [MeasurableSpace S₀] [Preorder S₀]
    [MeasurableSpace S₁] [Preorder S₁] [MeasurableSpace S₂] [Preorder S₂]
    {P : Kernel S₀ S₁} {Q : Kernel S₁ S₂} [IsMarkovKernel Q]
    (hQ : IsStochasticallyMonotoneKernel Q) (hP : IsStochasticallyMonotoneKernel P) :
    IsStochasticallyMonotoneKernel (Q ∘ₖ P) :=
  isStochasticallyMonotoneKernel_iff.2 fun _ _ hxy ↦ by
    rw [Kernel.comp_apply, Kernel.comp_apply]
    exact hQ.comp_measure (hP.isStochasticallyDominated hxy)

/-- Every power `P ^ t` of a stochastically monotone Markov kernel `P` is stochastically monotone.
-/
theorem isStochasticallyMonotoneKernel_pow {S : Type*} [MeasurableSpace S] [Preorder S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P) (t : ℕ) :
    IsStochasticallyMonotoneKernel (P ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    change IsStochasticallyMonotoneKernel Kernel.id
    refine isStochasticallyMonotoneKernel_iff.2 fun x y hxy ↦ ?_
    rw [Kernel.id_apply, Kernel.id_apply]
    exact isStochasticallyDominated_dirac_of_le hxy
  | succ t ih =>
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    rw [Kernel.pow_add, pow_one]
    exact isStochasticallyMonotoneKernel_comp ih hP

/-- Nonexpansiveness of `totalOrderedVariation` under a monotone Markov kernel `P` from a
preordered Polish Borel space `S₀` into any preordered measurable space `S₁`. -/
theorem totalOrderedVariation_comp_le
    {S₀ S₁ : Type*} [TopologicalSpace S₀] [PolishSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [Preorder S₀] [OrderClosedTopology S₀] [MeasurableSpace S₁] [Preorder S₁]
    {P : Kernel S₀ S₁} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) ≤ totalOrderedVariation μ ν := by
  have h1 := orderedAffinity_le_comp hP μ ν
  have h2 := orderedAffinity_le_comp hP ν μ
  rw [totalOrderedVariation_def, totalOrderedVariation_def]
  linarith

/-- Iterated nonexpansiveness of `totalOrderedVariation` along powers `P ^ t` of a monotone Markov
kernel `P`. -/
theorem totalOrderedVariation_pow_comp_le
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℕ) :
    totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
      totalOrderedVariation μ ν := by
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  exact totalOrderedVariation_comp_le (isStochasticallyMonotoneKernel_pow hP t) μ ν

/-- Under the identity order on `S₀`, `totalOrderedVariation` is nonexpansive under any Markov
kernel `P : Kernel S₀ S₁` without topological assumptions. -/
theorem totalOrderedVariation_comp_le_of_le_iff_eq
    {S₀ S₁ : Type*} [MeasurableSpace S₀] [Preorder S₀] [MeasurableSpace S₁] [Preorder S₁]
    (h_id : ∀ x y : S₀, x ≤ y ↔ x = y) (P : Kernel S₀ S₁) [IsMarkovKernel P]
    (μ ν : Measure S₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) ≤ totalOrderedVariation μ ν := by
  have hP : IsStochasticallyMonotoneKernel P := isStochasticallyMonotoneKernel_of_le_iff_eq h_id P
  have haff : ∀ ρ₁ ρ₂ : Measure S₀, [IsFiniteMeasure ρ₁] →
      orderedAffinity ρ₁ ρ₂ ≤ orderedAffinity (P ∘ₘ ρ₁) (P ∘ₘ ρ₂) := fun ρ₁ ρ₂ _ ↦ by
    rw [orderedAffinity_eq_affinity_of_le_iff_eq h_id ρ₁ ρ₂, affinity_def]
    have hmass : (P ∘ₘ (ρ₁ ⊓ ρ₂)).real Set.univ = (ρ₁ ⊓ ρ₂).real Set.univ := by
      simp only [measureReal_def, Measure.comp_apply_univ]
    rw [← hmass]
    exact le_orderedAffinity_of_isOrderedComponentPair
      ((isOrderedComponentPair_inf ρ₁ ρ₂).comp_measure hP)
  have h1 := haff μ ν
  have h2 := haff ν μ
  rw [totalOrderedVariation_def, totalOrderedVariation_def]
  linarith

private def equalityOrderHeteroKernel {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) : Kernel (EqualityOrder S₀) (EqualityOrder S₁) :=
  (P.comap (EqualityOrder.measurableEquiv S₀)
    (EqualityOrder.measurableEquiv S₀).measurable).map
    (EqualityOrder.measurableEquiv S₁).symm

private lemma equalityOrderHeteroKernel_comp_map {S₀ S₁ : Type*}
    [MeasurableSpace S₀] [MeasurableSpace S₁] (P : Kernel S₀ S₁) (μ : Measure S₀) :
    equalityOrderHeteroKernel P ∘ₘ μ.map (EqualityOrder.measurableEquiv S₀).symm =
      (P ∘ₘ μ).map (EqualityOrder.measurableEquiv S₁).symm := by
  let e₀ := EqualityOrder.measurableEquiv S₀
  let e₁ := EqualityOrder.measurableEquiv S₁
  ext B hB
  rw [Measure.map_apply e₁.symm.measurable hB,
    Measure.bind_apply hB (equalityOrderHeteroKernel P).aemeasurable,
    Measure.bind_apply (e₁.symm.measurable hB) P.aemeasurable,
    lintegral_map ((equalityOrderHeteroKernel P).measurable_coe hB) e₀.symm.measurable]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [equalityOrderHeteroKernel]
  rw [Kernel.map_apply _ e₁.symm.measurable, Kernel.comap_apply,
    Measure.map_apply e₁.symm.measurable hB, e₀.apply_symm_apply x]

/-- Classical total-variation nonexpansiveness for an arbitrary Markov kernel `P : Kernel S₀ S₁`
and probability measures `μ, ν` on `S₀`, recovered by transporting `S₀` and `S₁` to
`EqualityOrder`. -/
theorem tvDist_comp_le_via_equalityOrder {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) [IsMarkovKernel P] (μ ν : Measure S₀)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist (P ∘ₘ μ) (P ∘ₘ ν) ≤ MeasureTheory.tvDist μ ν := by
  let e₀ := EqualityOrder.measurableEquiv S₀
  let e₁ := EqualityOrder.measurableEquiv S₁
  let P_eq := equalityOrderHeteroKernel P
  have _ : IsMarkovKernel P_eq := Kernel.IsMarkovKernel.map _ e₁.symm.measurable
  let _ : IsProbabilityMeasure (μ.map e₀.symm) :=
    isProbabilityMeasure_map_of_measurable μ e₀.symm.measurable
  let _ : IsProbabilityMeasure (ν.map e₀.symm) :=
    isProbabilityMeasure_map_of_measurable ν e₀.symm.measurable
  rw [← totalOrderedVariation_map_equalityOrder (P ∘ₘ μ) (P ∘ₘ ν),
    ← totalOrderedVariation_map_equalityOrder μ ν,
    ← equalityOrderHeteroKernel_comp_map P μ,
    ← equalityOrderHeteroKernel_comp_map P ν]
  exact totalOrderedVariation_comp_le_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq) P_eq _ _

/-- On a Polish Borel source space `S₀`, classical total-variation nonexpansiveness is a direct
instance of `totalOrderedVariation_comp_le` on `EqualityOrder S₀` and `EqualityOrder S₁`. -/
theorem tvDist_comp_le_polish_via_totalOrderedVariation
    {S₀ S₁ : Type*} [TopologicalSpace S₀] [PolishSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [MeasurableSpace S₁] (P : Kernel S₀ S₁) [IsMarkovKernel P] (μ ν : Measure S₀)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist (P ∘ₘ μ) (P ∘ₘ ν) ≤ MeasureTheory.tvDist μ ν := by
  let e₀ := EqualityOrder.measurableEquiv S₀
  let e₁ := EqualityOrder.measurableEquiv S₁
  let P_eq := equalityOrderHeteroKernel P
  have _ : IsMarkovKernel P_eq := Kernel.IsMarkovKernel.map _ e₁.symm.measurable
  let _ : IsProbabilityMeasure (μ.map e₀.symm) :=
    isProbabilityMeasure_map_of_measurable μ e₀.symm.measurable
  let _ : IsProbabilityMeasure (ν.map e₀.symm) :=
    isProbabilityMeasure_map_of_measurable ν e₀.symm.measurable
  have hP_mono : IsStochasticallyMonotoneKernel P_eq :=
    isStochasticallyMonotoneKernel_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq) P_eq
  rw [← totalOrderedVariation_map_equalityOrder (P ∘ₘ μ) (P ∘ₘ ν),
    ← totalOrderedVariation_map_equalityOrder μ ν,
    ← equalityOrderHeteroKernel_comp_map P μ,
    ← equalityOrderHeteroKernel_comp_map P ν]
  exact totalOrderedVariation_comp_le hP_mono _ _

end Nonexpansiveness

/-! ### Order Coupling Bound and Doeblin's Inequality for Markov Chains -/

section OrderCouplingBound

/-- Forward directional bound `1 - α_O(μ P^t, ν P^t) ≤ Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2}`
for any bivariate path law `Q` coupling the time-`t` laws and absorbing `orderGraph S`. -/
theorem one_sub_orderedAffinity_pow_comp_le_absorbing
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Preorder S] [OrderClosedTopology S]
    {P : Kernel S S} [IsMarkovKernel P] {μ ν : Measure S} [IsProbabilityMeasure μ]
    {Q : Measure (ℕ → S × S)} [IsProbabilityMeasure Q] {t : ℕ}
    (hcpl : TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
      ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν))
    (habs : Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} = Q.real {ω | ¬(ω t).1 ≤ (ω t).2}) :
    1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
      Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} := by
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  have haff := measureReal_orderGraph_le_orderedAffinity hcpl
  have hev : Measurable (fun ω : ℕ → S × S ↦ ω t) := measurable_pi_apply t
  have hmap : (Q.map fun ω ↦ ω t).real (orderGraph S) =
      Q.real ((fun ω : ℕ → S × S ↦ ω t) ⁻¹' orderGraph S) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hev measurableSet_orderGraph]
  have hcompl : Q.real ((fun ω : ℕ → S × S ↦ ω t) ⁻¹' orderGraph S)ᶜ =
      1 - Q.real ((fun ω : ℕ → S × S ↦ ω t) ⁻¹' orderGraph S) :=
    probReal_compl_eq_one_sub (measurableSet_orderGraph.preimage hev)
  have hset : ((fun ω : ℕ → S × S ↦ ω t) ⁻¹' orderGraph S)ᶜ =
      {ω : ℕ → S × S | ¬(ω t).1 ≤ (ω t).2} := by
    ext ω; simp [mem_orderGraph_iff]
  rw [habs, ← hset, hcompl, ← hmap]
  linarith

/-- Reverse directional bound `1 - α_O(ν P^t, μ P^t) ≤ Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1}`
for any bivariate path law `Q` coupling the time-`t` laws and absorbing `{q | q.2 ≤ q.1}`. -/
theorem one_sub_orderedAffinity_pow_comp_le_absorbing_swap
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Preorder S] [OrderClosedTopology S]
    {P : Kernel S S} [IsMarkovKernel P] {μ ν : Measure S} [IsProbabilityMeasure ν]
    {Q : Measure (ℕ → S × S)} [IsProbabilityMeasure Q] {t : ℕ}
    (hcpl : TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
      ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν))
    (habs : Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} = Q.real {ω | ¬(ω t).2 ≤ (ω t).1}) :
    1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ ν) ((P ^ t : Kernel S S) ∘ₘ μ) ≤
      Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} := by
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  have haff := measureReal_orderGraph_le_orderedAffinity hcpl.swap
  let ev_swap : (ℕ → S × S) → S × S := Prod.swap ∘ fun ω ↦ ω t
  have hev_swap : Measurable ev_swap := measurable_swap.comp (measurable_pi_apply t)
  have hmap : ((Q.map fun ω ↦ ω t).map Prod.swap).real (orderGraph S) =
      Q.real (ev_swap ⁻¹' orderGraph S) := by
    rw [Measure.map_map measurable_swap (measurable_pi_apply t), measureReal_def, measureReal_def,
      Measure.map_apply hev_swap measurableSet_orderGraph]
  have hcompl : Q.real (ev_swap ⁻¹' orderGraph S)ᶜ =
      1 - Q.real (ev_swap ⁻¹' orderGraph S) :=
    probReal_compl_eq_one_sub (measurableSet_orderGraph.preimage hev_swap)
  have hset : (ev_swap ⁻¹' orderGraph S)ᶜ = {ω : ℕ → S × S | ¬(ω t).2 ≤ (ω t).1} := by
    ext ω; simp [ev_swap, mem_orderGraph_iff]
  rw [habs, ← hset, hcompl, ← hmap]
  linarith

/-- Given any initial coupling `η` of probability measures `μ` and `ν` on a partially ordered
Polish Borel space `S` and a monotone Markov kernel `P`, there exists a coupled bivariate Markov
chain law `Q` satisfying both directional ordered-affinity bounds and the order coupling bound for
`totalOrderedVariation`. -/
theorem exists_coupled_markovChainLaw_totalOrderedVariation_le_of_isCoupling
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S]
    (P : Kernel S S) [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {η : Measure (S × S)} {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hη : TauCeti.IsCoupling η μ ν) :
    ∃ Q : Measure (ℕ → S × S), IsProbabilityMeasure Q ∧
      Q.map (fun ω t ↦ (ω t).1) = TauCeti.Probability.markovChainLaw μ P ∧
      Q.map (fun ω t ↦ (ω t).2) = TauCeti.Probability.markovChainLaw ν P ∧
      (∀ t : ℕ, TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
        ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν)) ∧
      (∀ t : ℕ, 1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2}) ∧
      (∀ t : ℕ, 1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ ν) ((P ^ t : Kernel S S) ∘ₘ μ) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1}) ∧
      (∀ t : ℕ, totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} +
          Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1}) := by
  obtain ⟨Q, hQ_prob, hQ_fst, hQ_snd, hQ_cpl, habs₁, habs₂⟩ :=
    exists_symm_absorbing_coupled_markovChainLaw P hP hη
  have hdir₁ : ∀ t : ℕ,
      1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} :=
    fun t ↦ one_sub_orderedAffinity_pow_comp_le_absorbing (hQ_cpl t) (habs₁ t)
  have hdir₂ : ∀ t : ℕ,
      1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ ν) ((P ^ t : Kernel S S) ∘ₘ μ) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} :=
    fun t ↦ one_sub_orderedAffinity_pow_comp_le_absorbing_swap (hQ_cpl t) (habs₂ t)
  refine ⟨Q, hQ_prob, hQ_fst, hQ_snd, hQ_cpl, hdir₁, hdir₂, fun t ↦ ?_⟩
  rw [totalOrderedVariation_def]
  linarith [hdir₁ t, hdir₂ t]

/-- Order coupling bound for monotone Markov chains: for any monotone Markov kernel `P` and Borel
probability measures `μ, ν` on a partially ordered Polish space `S` with an order-closed topology,
there exists a joint Markov chain law `Q` with coordinate path laws `markovChainLaw μ P` and
`markovChainLaw ν P` satisfying the directional and total-ordered-variation coupling bounds at all
times `t`. -/
theorem exists_coupled_markovChainLaw_totalOrderedVariation_le
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S]
    (P : Kernel S S) [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ Q : Measure (ℕ → S × S), IsProbabilityMeasure Q ∧
      Q.map (fun ω t ↦ (ω t).1) = TauCeti.Probability.markovChainLaw μ P ∧
      Q.map (fun ω t ↦ (ω t).2) = TauCeti.Probability.markovChainLaw ν P ∧
      (∀ t : ℕ, TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
        ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν)) ∧
      (∀ t : ℕ, 1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2}) ∧
      (∀ t : ℕ, 1 - orderedAffinity ((P ^ t : Kernel S S) ∘ₘ ν) ((P ^ t : Kernel S S) ∘ₘ μ) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1}) ∧
      (∀ t : ℕ, totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} +
          Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1}) :=
  exists_coupled_markovChainLaw_totalOrderedVariation_le_of_isCoupling P hP
    ⟨Measure.fst_prod, Measure.snd_prod⟩

private lemma markovChainLaw_equalityOrderKernel_map {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (μ : Measure S) [IsFiniteMeasure μ] :
    (TauCeti.Probability.markovChainLaw (μ.map (EqualityOrder.measurableEquiv S).symm)
        (equalityOrderKernel P)).map
      (fun ω t ↦ EqualityOrder.measurableEquiv S (ω t)) =
      TauCeti.Probability.markovChainLaw μ P := by
  let e := EqualityOrder.measurableEquiv S
  let μ_eq := μ.map e.symm
  have _ : IsFiniteMeasure μ_eq := ⟨by
    rw [Measure.map_apply e.symm.measurable .univ, preimage_univ]
    exact measure_lt_top μ .univ⟩
  let Q := TauCeti.Probability.markovChainLaw μ_eq (equalityOrderKernel P)
  have hπ_meas : Measurable (fun (ω : ℕ → EqualityOrder S) (t : ℕ) ↦ e (ω t)) :=
    measurable_pi_iff.2 fun t ↦ e.measurable.comp (measurable_pi_apply t)
  refine Measure.eq_markovChainLaw μ P ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ_meas,
      show ((fun x : ℕ → S ↦ x 0) ∘ fun (ω : ℕ → EqualityOrder S) (t : ℕ) ↦ e (ω t)) =
        e ∘ (fun ω : ℕ → EqualityOrder S ↦ ω 0) from rfl,
      ← Measure.map_map e.measurable (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.map_map e.measurable e.symm.measurable]
    simp
  · let f_pre : (Fin (n + 1) → EqualityOrder S) → (Fin (n + 1) → S) := fun u i ↦ e (u i)
    have hf_pre : Measurable f_pre :=
      measurable_pi_iff.2 fun i ↦ e.measurable.comp (measurable_pi_apply i)
    have hmap_lhs :
        ((Q.map fun ω t ↦ e (ω t)).map fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
          (Q.map fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))).map
            (Prod.map f_pre e) := by
      rw [Measure.map_map (by fun_prop) hπ_meas,
        Measure.map_map (hf_pre.prodMap e.measurable) (by fun_prop)]
      rfl
    have hmap_pre :
        ((Q.map fun ω t ↦ e (ω t)).map fun x (i : Fin (n + 1)) ↦ x i.1) =
          (Q.map fun ω (i : Fin (n + 1)) ↦ ω i.1).map f_pre := by
      rw [Measure.map_map (by fun_prop) hπ_meas, Measure.map_map hf_pre (by fun_prop)]
      rfl
    rw [hmap_lhs, hmap_pre, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    ext E hE
    rw [Measure.map_apply (hf_pre.prodMap e.measurable) hE,
      Measure.compProd_apply ((hf_pre.prodMap e.measurable) hE), Measure.compProd_apply hE,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf_pre]
    refine lintegral_congr fun u ↦ ?_
    have hpre_eq : Prod.mk u ⁻¹' (Prod.map f_pre e ⁻¹' E) =
        e ⁻¹' (Prod.mk (f_pre u) ⁻¹' E) := rfl
    rw [Kernel.comap_apply, Kernel.comap_apply, hpre_eq,
      ← Measure.map_apply e.measurable (measurable_prodMk_left hE), equalityOrderKernel_apply,
      Measure.map_map e.measurable e.symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
    dsimp only [e, f_pre]
    rw [EqualityOrder.coe_measurableEquiv]

/-- Doeblin's coupling inequality for Markov chains on a Polish Borel space `S`, recovered by
specializing `exists_coupled_markovChainLaw_totalOrderedVariation_le` to `EqualityOrder S`. -/
theorem exists_coupled_markovChainLaw_tvDist_le_via_equalityOrder
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ Q : Measure (ℕ → S × S), IsProbabilityMeasure Q ∧
      Q.map (fun ω t ↦ (ω t).1) = TauCeti.Probability.markovChainLaw μ P ∧
      Q.map (fun ω t ↦ (ω t).2) = TauCeti.Probability.markovChainLaw ν P ∧
      (∀ t : ℕ, TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
        ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν)) ∧
      (∀ t : ℕ, MeasureTheory.tvDist ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) ≤
        2 * Q.real {ω | ∀ j ≤ t, (ω j).1 ≠ (ω j).2}) := by
  let e := EqualityOrder.measurableEquiv S
  let μ_eq := μ.map e.symm
  let ν_eq := ν.map e.symm
  let _ : IsProbabilityMeasure μ_eq :=
    isProbabilityMeasure_map_of_measurable μ e.symm.measurable
  let _ : IsProbabilityMeasure ν_eq :=
    isProbabilityMeasure_map_of_measurable ν e.symm.measurable
  obtain ⟨Q_eq, hQ_prob, hQ_fst, hQ_snd, hQ_cpl, -, -, hQ_tov⟩ :=
    exists_coupled_markovChainLaw_totalOrderedVariation_le (equalityOrderKernel P)
      (isStochasticallyMonotoneKernel_equalityOrderKernel P) μ_eq ν_eq
  let Φ : (ℕ → EqualityOrder S × EqualityOrder S) → (ℕ → S × S) :=
    fun ω t ↦ (e (ω t).1, e (ω t).2)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.2 fun t ↦
      (e.measurable.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (e.measurable.comp (measurable_snd.comp (measurable_pi_apply t)))
  let Q : Measure (ℕ → S × S) := Q_eq.map Φ
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_map_of_measurable Q_eq hΦ
  have hQ_map_fst : Q.map (fun ω t ↦ (ω t).1) = TauCeti.Probability.markovChainLaw μ P := by
    have hcomp : ((fun (ω : ℕ → S × S) (t : ℕ) ↦ (ω t).1) ∘ Φ) =
        (fun x t ↦ e (x t)) ∘ (fun ω t ↦ (ω t).1) := rfl
    rw [Measure.map_map (by fun_prop) hΦ, hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop), hQ_fst,
      markovChainLaw_equalityOrderKernel_map]
  have hQ_map_snd : Q.map (fun ω t ↦ (ω t).2) = TauCeti.Probability.markovChainLaw ν P := by
    have hcomp : ((fun (ω : ℕ → S × S) (t : ℕ) ↦ (ω t).2) ∘ Φ) =
        (fun x t ↦ e (x t)) ∘ (fun ω t ↦ (ω t).2) := rfl
    rw [Measure.map_map (by fun_prop) hΦ, hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop), hQ_snd,
      markovChainLaw_equalityOrderKernel_map]
  have hQ_eval_cpl : ∀ t : ℕ, TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
      ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) := fun t ↦ by
    have hcomp_t : ((fun ω : ℕ → S × S ↦ ω t) ∘ Φ) =
        Prod.map e e ∘ (fun ω : ℕ → EqualityOrder S × EqualityOrder S ↦ ω t) := rfl
    rw [Measure.map_map (measurable_pi_apply t) hΦ, hcomp_t,
      ← Measure.map_map (e.measurable.prodMap e.measurable) (measurable_pi_apply t)]
    have hc := (hQ_cpl t).map e.measurable e.measurable
    have hm₁ : (((equalityOrderKernel P ^ t : Kernel _ _) ∘ₘ μ_eq).map e) =
        ((P ^ t : Kernel S S) ∘ₘ μ) := by
      rw [equalityOrderKernel_pow_comp_map, Measure.map_map e.measurable e.symm.measurable]
      simp
    have hm₂ : (((equalityOrderKernel P ^ t : Kernel _ _) ∘ₘ ν_eq).map e) =
        ((P ^ t : Kernel S S) ∘ₘ ν) := by
      rw [equalityOrderKernel_pow_comp_map, Measure.map_map e.measurable e.symm.measurable]
      simp
    rwa [hm₁, hm₂] at hc
  refine ⟨Q, inferInstance, hQ_map_fst, hQ_map_snd, hQ_eval_cpl, fun t ↦ ?_⟩
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  have hlhs : totalOrderedVariation ((equalityOrderKernel P ^ t : Kernel _ _) ∘ₘ μ_eq)
      ((equalityOrderKernel P ^ t : Kernel _ _) ∘ₘ ν_eq) =
      MeasureTheory.tvDist ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) := by
    rw [equalityOrderKernel_pow_comp_map, equalityOrderKernel_pow_comp_map,
      totalOrderedVariation_map_equalityOrder]
  have hneq_meas : MeasurableSet {ω : ℕ → S × S | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} := by
    have h_eq : {ω : ℕ → S × S | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} =
        ⋂ j : Fin (t + 1), (fun ω : ℕ → S × S ↦ ω j.1) ⁻¹' (Set.diagonal S)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_diagonal_iff]
      exact ⟨fun h j ↦ h j.1 (Nat.lt_succ_iff.1 j.2),
        fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩
    rw [h_eq]
    exact MeasurableSet.iInter fun j ↦
      isClosed_diagonal.measurableSet.compl.preimage (measurable_pi_apply j.1)
  have hpre₁ : Φ ⁻¹' {ω : ℕ → S × S | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} =
      {ω : ℕ → EqualityOrder S × EqualityOrder S | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} := by
    ext ω
    simp only [Φ, mem_preimage, mem_ofPred_eq, EqualityOrder.le_iff_eq, e.injective.ne_iff]
  have hpre₂ : Φ ⁻¹' {ω : ℕ → S × S | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} =
      {ω : ℕ → EqualityOrder S × EqualityOrder S | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} := by
    ext ω
    simp only [Φ, mem_preimage, mem_ofPred_eq, EqualityOrder.le_iff_eq, e.injective.ne_iff,
      ne_comm]
  have hrhs₁ : Q.real {ω | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} =
      Q_eq.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} := by
    rw [measureReal_def, Measure.map_apply hΦ hneq_meas, hpre₁, ← measureReal_def]
  have hrhs₂ : Q.real {ω | ∀ j ≤ t, (ω j).1 ≠ (ω j).2} =
      Q_eq.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} := by
    rw [measureReal_def, Measure.map_apply hΦ hneq_meas, hpre₂, ← measureReal_def]
  have hbound := hQ_tov t
  rw [hlhs, ← hrhs₁, ← hrhs₂] at hbound
  linarith

end OrderCouplingBound

/-! ### Contraction Theorem, Sharpness, and Uniform Ergodicity -/

section UniformErgodicity

/-- Invariance of a measure `π` under `P` implies invariance under `P ^ t` for every `t : ℕ`. -/
theorem invariant_pow {S : Type*} [MeasurableSpace S] {P : Kernel S S} {π : Measure S}
    (hπ : P.Invariant π) (t : ℕ) : (P ^ t).Invariant π := by
  induction t with
  | zero =>
    rw [pow_zero]
    change Kernel.id ∘ₘ π = π
    exact Measure.id_comp
  | succ t ih =>
    rw [Kernel.pow_add, pow_one]
    exact ih.comp hπ

private lemma measure_comp_smul {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) (c : ℝ≥0∞) (ρ : Measure S₀) : P ∘ₘ (c • ρ) = c • (P ∘ₘ ρ) := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, smul_apply, Measure.bind_apply hB P.aemeasurable,
    lintegral_smul_measure, smul_eq_mul]

/-- For probability measures `μ` and `ν`, `totalOrderedVariation μ ν` equals the sum of the two
directional ordered deficits `orderedDeficit μ ν + orderedDeficit ν μ`. -/
theorem totalOrderedVariation_eq_orderedDeficit_add {S : Type*} [MeasurableSpace S] [Preorder S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν = orderedDeficit μ ν + orderedDeficit ν μ := by
  rw [totalOrderedVariation_def, orderedDeficit_probMeasure, orderedDeficit_probMeasure]
  ring

/-- Directional deficit contraction: for a monotone Markov kernel `P` on a preordered Polish Borel
space `S` with an order-closed topology and Borel probability measures `μ, ν`,
`orderedDeficit (P ∘ₘ μ) (P ∘ₘ ν) ≤ (1 - orderedErgodicityCoeff P) * orderedDeficit μ ν`. -/
theorem orderedDeficit_comp_le_mul
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedDeficit (P ∘ₘ μ) (P ∘ₘ ν) ≤ (1 - orderedErgodicityCoeff P) * orderedDeficit μ ν := by
  obtain ⟨μ', ν', hmax⟩ := exists_isMaxOrderedComponentPair μ ν
  obtain ⟨hpair, hmass'⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
  let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
  let _ : IsFiniteMeasure ν' := hpair.isFiniteMeasure_right
  let μ_hat : Measure S := μ - μ'
  let ν_hat : Measure S := ν - ν'
  let _ : IsFiniteMeasure μ_hat := isFiniteMeasure_of_le μ Measure.sub_le
  let _ : IsFiniteMeasure ν_hat := isFiniteMeasure_of_le ν Measure.sub_le
  have hadd_μ : μ_hat + μ' = μ := Measure.sub_add_cancel_of_le hpair.le_left
  have hadd_ν : ν_hat + ν' = ν := Measure.sub_add_cancel_of_le hpair.le_right
  have hm_μ : μ_hat.real Set.univ = orderedDeficit μ ν := by
    have hsum : (μ_hat + μ').real Set.univ = 1 := by rw [hadd_μ, probReal_univ]
    rw [measureReal_add_apply, hmass'] at hsum
    rw [orderedDeficit_probMeasure]
    linarith
  have hm_ν : ν_hat.real Set.univ = μ_hat.real Set.univ := by
    have hsum_μ : (μ_hat + μ').real Set.univ = 1 := by rw [hadd_μ, probReal_univ]
    have hsum_ν : (ν_hat + ν').real Set.univ = 1 := by rw [hadd_ν, probReal_univ]
    rw [measureReal_add_apply, hpair.measureReal_univ_eq] at hsum_μ
    rw [measureReal_add_apply] at hsum_ν
    linarith
  have hcacher := orderedDeficit_comp_le_sub hP hpair
  refine hcacher.trans ?_
  rw [← hm_μ]
  set c := μ_hat.real Set.univ
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ c) with hc_zero | hc_pos
  · have hcomp_univ : (P ∘ₘ μ_hat).real Set.univ = 0 := by
      simp only [measureReal_def, Measure.comp_apply_univ]
      exact hc_zero.symm
    have hle := orderedDeficit_le_measureReal_univ (P ∘ₘ μ_hat) (P ∘ₘ ν_hat)
    rw [hcomp_univ] at hle
    have hc0 : c = 0 := hc_zero.symm
    rw [hc0, mul_zero]
    exact hle
  · let μ_norm : Measure S := ENNReal.ofReal c⁻¹ • μ_hat
    let ν_norm : Measure S := ENNReal.ofReal c⁻¹ • ν_hat
    have hprob_μ : IsProbabilityMeasure μ_norm := ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ_hat .univ),
        ← measureReal_def, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]⟩
    have hprob_ν : IsProbabilityMeasure ν_norm := ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ν_hat .univ),
        ← measureReal_def, hm_ν, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]⟩
    have hscale_μ : P ∘ₘ μ_hat = ENNReal.ofReal c • (P ∘ₘ μ_norm) := by
      rw [← measure_comp_smul, smul_smul, ← ENNReal.ofReal_mul hc_pos.le,
        mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul]
    have hscale_ν : P ∘ₘ ν_hat = ENNReal.ofReal c • (P ∘ₘ ν_norm) := by
      rw [← measure_comp_smul, smul_smul, ← ENNReal.ofReal_mul hc_pos.le,
        mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul]
    rw [hscale_μ, hscale_ν, orderedDeficit_smul (P ∘ₘ μ_norm) (P ∘ₘ ν_norm) hc_pos.le,
      orderedDeficit_probMeasure]
    have hσ_le := orderedErgodicityCoeff_le_comp_probMeasure P μ_norm ν_norm
    nlinarith

/-- Total-ordered-variation contraction bound: for a monotone Markov kernel `P` on a preordered
Polish Borel space `S` with an order-closed topology and Borel probability measures `μ, ν`,
`totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) ≤ (1 - orderedErgodicityCoeff P) *
totalOrderedVariation μ ν`. -/
theorem totalOrderedVariation_comp_le_mul
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) ≤
      (1 - orderedErgodicityCoeff P) * totalOrderedVariation μ ν := by
  calc totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν)
      = orderedDeficit (P ∘ₘ μ) (P ∘ₘ ν) + orderedDeficit (P ∘ₘ ν) (P ∘ₘ μ) :=
        totalOrderedVariation_eq_orderedDeficit_add (P ∘ₘ μ) (P ∘ₘ ν)
    _ ≤ (1 - orderedErgodicityCoeff P) * orderedDeficit μ ν +
          (1 - orderedErgodicityCoeff P) * orderedDeficit ν μ :=
        add_le_add (orderedDeficit_comp_le_mul hP μ ν) (orderedDeficit_comp_le_mul hP ν μ)
    _ = (1 - orderedErgodicityCoeff P) * totalOrderedVariation μ ν := by
        rw [totalOrderedVariation_eq_orderedDeficit_add μ ν]
        ring

/-- Pushforward operator `μ ↦ P ∘ₘ μ` on `TotalOrderedVariationSpace S` induced by a Markov kernel
`P : Kernel S S`. -/
def pushTotalOrderedVariation {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    (μ : TotalOrderedVariationSpace S) : TotalOrderedVariationSpace S :=
  ⟨⟨P ∘ₘ (μ.toProbabilityMeasure : Measure S), inferInstance⟩⟩

theorem pushTotalOrderedVariation_def {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] :
    pushTotalOrderedVariation P =
      fun μ : TotalOrderedVariationSpace S ↦
        ⟨⟨P ∘ₘ (μ.toProbabilityMeasure : Measure S), inferInstance⟩⟩ := by
  rfl

@[simp]
theorem toProbabilityMeasure_pushTotalOrderedVariation {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (μ : TotalOrderedVariationSpace S) :
    (pushTotalOrderedVariation P μ).toProbabilityMeasure =
      ⟨P ∘ₘ (μ.toProbabilityMeasure : Measure S), inferInstance⟩ := by
  rfl

theorem coe_toProbabilityMeasure_pushTotalOrderedVariation {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (μ : TotalOrderedVariationSpace S) :
    ((pushTotalOrderedVariation P μ).toProbabilityMeasure : Measure S) =
      P ∘ₘ (μ.toProbabilityMeasure : Measure S) := by
  rfl

/-- Iterates of `pushTotalOrderedVariation P` act on the underlying measure as `(P ^ t) ∘ₘ μ`. -/
theorem coe_toProbabilityMeasure_pushTotalOrderedVariation_iterate {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) (μ : TotalOrderedVariationSpace S) :
    (((pushTotalOrderedVariation P)^[t] μ).toProbabilityMeasure : Measure S) =
      (P ^ t : Kernel S S) ∘ₘ (μ.toProbabilityMeasure : Measure S) := by
  induction t with
  | zero =>
    rw [Function.iterate_zero, id_eq, pow_zero]
    exact Measure.id_comp.symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', coe_toProbabilityMeasure_pushTotalOrderedVariation, ih,
      Measure.comp_assoc, add_comm, Kernel.pow_add, pow_one]

/-- The `m`-fold iterate of `pushTotalOrderedVariation P` agrees with
`pushTotalOrderedVariation (P ^ m)`. -/
theorem pushTotalOrderedVariation_iterate {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (m : ℕ) :
    let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
    (pushTotalOrderedVariation P)^[m] = pushTotalOrderedVariation (P ^ m) := by
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  ext μ : 1
  apply TotalOrderedVariationSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_toProbabilityMeasure_pushTotalOrderedVariation_iterate,
    coe_toProbabilityMeasure_pushTotalOrderedVariation]

/-- When `orderedErgodicityCoeff P > 0`, `pushTotalOrderedVariation P` is a strict Banach
contraction on `TotalOrderedVariationSpace S` with constant
`Real.toNNReal (1 - orderedErgodicityCoeff P)`. -/
theorem contractingWith_pushTotalOrderedVariation
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (hσ : 0 < orderedErgodicityCoeff P) :
    ContractingWith (Real.toNNReal (1 - orderedErgodicityCoeff P))
      (pushTotalOrderedVariation P) := by
  have h1_nonneg : 0 ≤ 1 - orderedErgodicityCoeff P :=
    sub_nonneg.2 (orderedErgodicityCoeff_le_one P)
  have hK_lt_one : Real.toNNReal (1 - orderedErgodicityCoeff P) < 1 := by
    rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ h1_nonneg]
    linarith
  refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_totalOrderedVariationSpace, dist_totalOrderedVariationSpace,
    coe_toProbabilityMeasure_pushTotalOrderedVariation,
    coe_toProbabilityMeasure_pushTotalOrderedVariation, Real.coe_toNNReal _ h1_nonneg]
  exact totalOrderedVariation_comp_le_mul hP _ _

/-! ### Sharpness of the Ordered Ergodicity Contraction Rate -/

/-- Auxiliary infimum attainment lemma on ordered state pairs: if `P` is monotone, `σ(P) < 1`, and
every pair of states in `S` admits a common lower bound, then for every `ε > 0` there exist states
`x, y : S` with `y ≤ x`, `¬(x ≤ y)`, and `orderedAffinity (P x) (P y) < σ(P) + ε`. -/
theorem exists_lt_orderedAffinity_of_orderedErgodicityCoeff_lt_one
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (hσ_lt : orderedErgodicityCoeff P < 1) (hlb : ∀ x y : S, ∃ z : S, z ≤ x ∧ z ≤ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : S, y ≤ x ∧ ¬(x ≤ y) ∧ orderedAffinity (P x) (P y) < orderedErgodicityCoeff P + ε := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let δ : ℝ := min (ε / 2) ((1 - orderedErgodicityCoeff P) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.2 hσ_lt))
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hσδ_lt_one : orderedErgodicityCoeff P + δ < 1 := by
    have hle : δ ≤ (1 - orderedErgodicityCoeff P) / 2 := min_le_right _ _
    linarith
  have hlt_csInf :
      sInf (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2)) <
        orderedErgodicityCoeff P + δ := by
    rw [← orderedErgodicityCoeff_def]
    linarith
  have hne_range : (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2)).Nonempty :=
    ⟨_, ⟨(s₀, s₀), rfl⟩⟩
  obtain ⟨_, ⟨⟨x_bar, y_bar⟩, rfl⟩, haff_lt⟩ := exists_lt_of_csInf_lt hne_range hlt_csInf
  have hnot_le : ¬(x_bar ≤ y_bar) := fun hle ↦ by
    have h1 : orderedAffinity (P x_bar) (P y_bar) = 1 :=
      (orderedAffinity_eq_one_iff (P x_bar) (P y_bar)).2 (hP.isStochasticallyDominated hle)
    linarith
  obtain ⟨y, hyx, hyy⟩ := hlb x_bar y_bar
  refine ⟨x_bar, y, hyx, fun hxy ↦ hnot_le (hxy.trans hyy), ?_⟩
  have hmono_y : orderedAffinity (P x_bar) (P y) ≤ orderedAffinity (P x_bar) (P y_bar) := by
    simpa only [comp_dirac_local] using
      orderedAffinity_comp_le_of_isStochasticallyDominated hP
        (IsStochasticallyDominated.refl (Measure.dirac x_bar))
        (isStochasticallyDominated_dirac_of_le hyy)
  linarith

/-- Sharpness of the contraction coefficient `1 - orderedErgodicityCoeff P`: if `P` is monotone on
a nontrivial partially ordered Polish Borel space `S` in which every two points admit a common
lower bound, then for every `ξ > orderedErgodicityCoeff P` there exist Borel probability measures
`μ, ν` with `(1 - ξ) * totalOrderedVariation μ ν < totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν)`. -/
theorem exists_gt_mul_totalOrderedVariation_of_gt_orderedErgodicityCoeff
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [Nontrivial S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (hlb : ∀ x y : S, ∃ z : S, z ≤ x ∧ z ≤ y) {ξ : ℝ} (hξ : orderedErgodicityCoeff P < ξ) :
    ∃ μ ν : Measure S, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (1 - ξ) * totalOrderedVariation μ ν < totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) := by
  classical
  rcases lt_or_eq_of_le (orderedErgodicityCoeff_le_one P) with hσ_lt | hσ_eq
  · obtain ⟨x, y, hyx, hnxy, haff_lt⟩ :=
      exists_lt_orderedAffinity_of_orderedErgodicityCoeff_lt_one hP hσ_lt hlb (sub_pos.2 hξ)
    refine ⟨Measure.dirac x, Measure.dirac y, inferInstance, inferInstance, ?_⟩
    have hdirac_tov : totalOrderedVariation (Measure.dirac x) (Measure.dirac y) = 1 := by
      rw [totalOrderedVariation_def, orderedAffinity_dirac_eq_ite, orderedAffinity_dirac_eq_ite,
        ite_eq_right_iff.2 fun h ↦ (hnxy h).elim, ite_eq_left_iff.2 fun h ↦ (h hyx).elim]
      norm_num
    rw [hdirac_tov, mul_one, comp_dirac_local, comp_dirac_local, totalOrderedVariation_def]
    have hle1 := orderedAffinity_le_one (P y) (P x)
    linarith
  · obtain ⟨a, b, hab⟩ := exists_pair_ne S
    refine ⟨Measure.dirac a, Measure.dirac b, inferInstance, inferInstance, ?_⟩
    have hne_meas : (Measure.dirac a : Measure S) ≠ Measure.dirac b := by
      intro heq
      have hval := congrArg (fun m : Measure S ↦ m {a}) heq
      rw [Measure.dirac_apply' a (measurableSet_singleton a),
        Measure.dirac_apply' b (measurableSet_singleton a)] at hval
      simp [hab.symm] at hval
    have htov_ne : totalOrderedVariation (Measure.dirac a) (Measure.dirac b) ≠ 0 :=
      fun hz ↦ hne_meas ((totalOrderedVariation_eq_zero_iff _ _).1 hz)
    have htov_pos : 0 < totalOrderedVariation (Measure.dirac a) (Measure.dirac b) :=
      lt_of_le_of_ne (totalOrderedVariation_nonneg _ _) htov_ne.symm
    have hneg : (1 - ξ) * totalOrderedVariation (Measure.dirac a) (Measure.dirac b) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) htov_pos
    exact hneg.trans_le (totalOrderedVariation_nonneg _ _)

/-! ### Stationary Distribution Existence, Uniqueness, and Geometric Convergence -/

/-- Geometric convergence rate in `totalOrderedVariation` toward any stationary probability
measure `π` of a monotone Markov kernel `P`: for every `m : ℕ`, initial probability measure `μ`,
and time `t : ℕ`,
`totalOrderedVariation ((P ^ t) ∘ₘ μ) π ≤ (1 - σ(P ^ m)) ^ (t / m) *
totalOrderedVariation μ π`. -/
theorem totalOrderedVariation_pow_comp_le_stationary
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (m : ℕ) (μ : Measure S) [IsProbabilityMeasure μ] (t : ℕ) :
    totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) π ≤
      (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) * totalOrderedVariation μ π := by
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  have hPm_mono : IsStochasticallyMonotoneKernel (P ^ m) :=
    isStochasticallyMonotoneKernel_pow hP m
  have h1_nonneg : 0 ≤ 1 - orderedErgodicityCoeff (P ^ m) :=
    sub_nonneg.2 (orderedErgodicityCoeff_le_one (P ^ m))
  have hmul_step : ∀ q : ℕ,
      totalOrderedVariation ((P ^ (m * q) : Kernel S S) ∘ₘ μ) π ≤
        (1 - orderedErgodicityCoeff (P ^ m)) ^ q * totalOrderedVariation μ π := by
    intro q
    induction q with
    | zero =>
      rw [Nat.mul_zero, pow_zero, pow_zero, one_mul]
      change totalOrderedVariation (Kernel.id ∘ₘ μ) π ≤ totalOrderedVariation μ π
      rw [Measure.id_comp]
    | succ q ih =>
      let _ : IsMarkovKernel (P ^ (m * q)) := isMarkovKernel_pow P (m * q)
      have hpow_eq : P ^ (m * (q + 1)) = (P ^ m) ∘ₖ (P ^ (m * q)) := by
        rw [Nat.mul_succ, add_comm, Kernel.pow_add]
      have hπ_m : (P ^ m : Kernel S S) ∘ₘ π = π := invariant_pow hπ m
      rw [hpow_eq, ← Measure.comp_assoc]
      calc totalOrderedVariation ((P ^ m : Kernel S S) ∘ₘ ((P ^ (m * q) : Kernel S S) ∘ₘ μ)) π
          = totalOrderedVariation ((P ^ m : Kernel S S) ∘ₘ ((P ^ (m * q) : Kernel S S) ∘ₘ μ))
              ((P ^ m : Kernel S S) ∘ₘ π) := by rw [hπ_m]
        _ ≤ (1 - orderedErgodicityCoeff (P ^ m)) *
              totalOrderedVariation ((P ^ (m * q) : Kernel S S) ∘ₘ μ) π :=
            totalOrderedVariation_comp_le_mul hPm_mono _ _
        _ ≤ (1 - orderedErgodicityCoeff (P ^ m)) *
              ((1 - orderedErgodicityCoeff (P ^ m)) ^ q * totalOrderedVariation μ π) :=
            mul_le_mul_of_nonneg_left ih h1_nonneg
        _ = (1 - orderedErgodicityCoeff (P ^ m)) ^ (q + 1) * totalOrderedVariation μ π := by
            rw [pow_succ']
            ring
  set q := t / m
  set r := t % m
  let _ : IsMarkovKernel (P ^ (m * q)) := isMarkovKernel_pow P (m * q)
  have ht_decomp : P ^ t = (P ^ r) ∘ₖ (P ^ (m * q)) := by
    conv_lhs => rw [← Nat.div_add_mod t m, add_comm]
    exact Kernel.pow_add P r (m * q)
  have hπ_r : (P ^ r : Kernel S S) ∘ₘ π = π := invariant_pow hπ r
  rw [ht_decomp, ← Measure.comp_assoc]
  calc totalOrderedVariation ((P ^ r : Kernel S S) ∘ₘ ((P ^ (m * q) : Kernel S S) ∘ₘ μ)) π
      = totalOrderedVariation ((P ^ r : Kernel S S) ∘ₘ ((P ^ (m * q) : Kernel S S) ∘ₘ μ))
          ((P ^ r : Kernel S S) ∘ₘ π) := by rw [hπ_r]
    _ ≤ totalOrderedVariation ((P ^ (m * q) : Kernel S S) ∘ₘ μ) π :=
        totalOrderedVariation_pow_comp_le hP _ _ r
    _ ≤ (1 - orderedErgodicityCoeff (P ^ m)) ^ q * totalOrderedVariation μ π :=
        hmul_step q

/-- When `0 < m` and `0 < orderedErgodicityCoeff (P ^ m)`,
`totalOrderedVariation ((P ^ t) ∘ₘ μ) π` converges to `0` as `t → ∞` for every initial Borel
probability measure `μ`. -/
theorem tendsto_totalOrderedVariation_pow_comp_stationary
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {m : ℕ} (hm : 0 < m) (hσ : 0 < orderedErgodicityCoeff (P ^ m))
    (μ : Measure S) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℕ ↦ totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) π) atTop (𝓝 0) := by
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  have h1_nonneg : 0 ≤ 1 - orderedErgodicityCoeff (P ^ m) :=
    sub_nonneg.2 (orderedErgodicityCoeff_le_one (P ^ m))
  have h1_lt_one : 1 - orderedErgodicityCoeff (P ^ m) < 1 := by linarith
  have hgeom : Tendsto (fun t : ℕ ↦
      (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) * totalOrderedVariation μ π)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h1_nonneg h1_lt_one).comp
        (Nat.tendsto_div_const_atTop hm.ne')).mul_const (totalOrderedVariation μ π)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun t ↦ ?_) (fun t ↦ totalOrderedVariation_pow_comp_le_stationary hP hπ m μ t)
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  exact totalOrderedVariation_nonneg _ _

/-- Existence and uniqueness of a stationary Borel probability measure `π : ProbabilityMeasure S`
for a monotone Markov kernel `P` satisfying `orderedErgodicityCoeff (P ^ m) > 0` on a nonempty
partially ordered Polish Borel space with compact order intervals. -/
theorem existsUnique_stationary_probabilityMeasure
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [HasCompactOrderIntervals S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {m : ℕ} (hσ : 0 < orderedErgodicityCoeff (P ^ m)) :
    ∃! π : ProbabilityMeasure S, P.Invariant (π : Measure S) := by
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  have hPm_mono : IsStochasticallyMonotoneKernel (P ^ m) :=
    isStochasticallyMonotoneKernel_pow hP m
  let f : TotalOrderedVariationSpace S → TotalOrderedVariationSpace S :=
    pushTotalOrderedVariation P
  have hf_iter_eq : f^[m] = pushTotalOrderedVariation (P ^ m) :=
    pushTotalOrderedVariation_iterate P m
  have hf_contract : ContractingWith (Real.toNNReal (1 - orderedErgodicityCoeff (P ^ m))) f^[m] :=
    hf_iter_eq ▸ contractingWith_pushTotalOrderedVariation hPm_mono hσ
  let p_star : TotalOrderedVariationSpace S := hf_contract.fixedPoint f^[m]
  have hp_fix : IsFixedPt f p_star := hf_contract.isFixedPt_fixedPoint_iterate
  refine ⟨p_star.toProbabilityMeasure, ?_, fun π' hπ' ↦ ?_⟩
  · change P ∘ₘ (p_star.toProbabilityMeasure : Measure S) =
        (p_star.toProbabilityMeasure : Measure S)
    have hfix_meas := congrArg
      (fun z : TotalOrderedVariationSpace S ↦ (z.toProbabilityMeasure : Measure S)) hp_fix
    simpa only [f, coe_toProbabilityMeasure_pushTotalOrderedVariation] using hfix_meas
  · let p' : TotalOrderedVariationSpace S := ⟨π'⟩
    have hp'_fix_m : IsFixedPt f^[m] p' := by
      apply TotalOrderedVariationSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_toProbabilityMeasure_pushTotalOrderedVariation_iterate]
      exact invariant_pow hπ' m
    have hp'_eq : p' = p_star := hf_contract.fixedPoint_unique hp'_fix_m
    exact congrArg TotalOrderedVariationSpace.toProbabilityMeasure hp'_eq

/-- Uniform ergodicity of monotone Markov chains: if `P` is a monotone Markov kernel on a nonempty
partially ordered Polish Borel space `S` satisfying `HasCompactOrderIntervals S` and there exists
`m > 0` with `orderedErgodicityCoeff (P ^ m) > 0`, then `P` admits a unique stationary Borel
probability measure `π` and `(P ^ t) ∘ₘ μ` converges geometrically to `π` in
`totalOrderedVariation` at rate `(1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m)` (hence tending to
`0` as `t → ∞`). -/
theorem exists_unique_stationary_and_geometric_totalOrderedVariation
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [HasCompactOrderIntervals S] [Nonempty S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {m : ℕ} (hm : 0 < m) (hσ : 0 < orderedErgodicityCoeff (P ^ m)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      (∀ μ : Measure S, IsProbabilityMeasure μ → ∀ t : ℕ,
        totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) π ≤
          (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) * totalOrderedVariation μ π) ∧
      (∀ μ : Measure S, IsProbabilityMeasure μ →
        Tendsto (fun t : ℕ ↦ totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ μ) π)
          atTop (𝓝 0)) := by
  obtain ⟨π₀, hπ₀_inv, hπ₀_uniq⟩ := existsUnique_stationary_probabilityMeasure hP hσ
  refine ⟨(π₀ : Measure S), π₀.prop, hπ₀_inv, fun π' hπ'_prob hπ'_inv ↦ ?_,
    fun μ hμ_prob t ↦ ?_, fun μ hμ_prob ↦ ?_⟩
  · let q' : ProbabilityMeasure S := ⟨π', hπ'_prob⟩
    exact congrArg (fun q : ProbabilityMeasure S ↦ (q : Measure S)) (hπ₀_uniq q' hπ'_inv)
  · let _ : IsProbabilityMeasure μ := hμ_prob
    exact totalOrderedVariation_pow_comp_le_stationary hP hπ₀_inv m μ t
  · let _ : IsProbabilityMeasure μ := hμ_prob
    exact tendsto_totalOrderedVariation_pow_comp_stationary hP hπ₀_inv hm hσ μ

end UniformErgodicity

/-! ### Joint Non-Vacuity Sanity Check -/

section SanityChecks

/-- Concrete joint instantiation on `Bool` (`false ≤ true`) of contraction, sharpness of
`1 - σ(P)`, and unique stationary distribution with geometric convergence for a non-constant
monotone Markov kernel with `orderedErgodicityCoeff P = 1 / 2`. -/
theorem uniformErgodicity_bool_witness :
    ∃ (P : Kernel Bool Bool) (π : Measure Bool),
      IsMarkovKernel P ∧ IsStochasticallyMonotoneKernel P ∧ P false ≠ P true ∧
      orderedErgodicityCoeff P = 1 / 2 ∧
      (∀ μ ν : Measure Bool, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν) ≤ (1 / 2 : ℝ) * totalOrderedVariation μ ν) ∧
      (∀ ξ : ℝ, 1 / 2 < ξ → ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧
        IsProbabilityMeasure ν ∧
        (1 - ξ) * totalOrderedVariation μ ν < totalOrderedVariation (P ∘ₘ μ) (P ∘ₘ ν)) ∧
      IsProbabilityMeasure π ∧ P.Invariant π ∧
      (∀ π' : Measure Bool, IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      (∀ μ : Measure Bool, IsProbabilityMeasure μ → ∀ t : ℕ,
        totalOrderedVariation ((P ^ t : Kernel Bool Bool) ∘ₘ μ) π ≤
          (1 / 2 : ℝ) ^ t * totalOrderedVariation μ π) := by
  obtain ⟨P, hmarkov, hmono, hne, hσ⟩ := orderedErgodicityCoeff_bool_witness
  have hσ1 : 0 < orderedErgodicityCoeff (P ^ 1) := by
    rw [pow_one, hσ]
    norm_num
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hrate, _⟩ :=
    exists_unique_stationary_and_geometric_totalOrderedVariation hmono Nat.one_pos hσ1
  refine ⟨P, π, hmarkov, hmono, hne, hσ, fun μ ν hμ hν ↦ ?_, fun ξ hξ ↦ ?_,
    hπ_prob, hπ_inv, hπ_uniq, fun μ hμ t ↦ ?_⟩
  · let _ : IsProbabilityMeasure μ := hμ
    let _ : IsProbabilityMeasure ν := hν
    have hle := totalOrderedVariation_comp_le_mul hmono μ ν
    rw [hσ] at hle
    norm_num at hle
    exact hle
  · rw [← hσ] at hξ
    exact exists_gt_mul_totalOrderedVariation_of_gt_orderedErgodicityCoeff hmono
      (fun x y ↦ ⟨false, Bool.false_le x, Bool.false_le y⟩) hξ
  · have ht := hrate μ hμ t
    rw [pow_one, hσ, Nat.div_one] at ht
    norm_num at ht
    exact ht

end SanityChecks

end Papers.arxiv_2410_00472
