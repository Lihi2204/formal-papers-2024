module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.PolishMonotoneCoupling
public import Papers.arxiv_2410_00472.OrderedAffinity

import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Monotone Markov Kernels, Coupled Markov Chains, and the Ordered Ergodicity Coefficient

This module formalizes Sections 5.1 and 5.2 (`tov4.tex` lines 1074–1240), the symmetrized
absorbing bivariate coupling kernel and path-law absorption identity `\eqref{eq:oia}` of Section
5.4 (`tov4.tex` lines 1325–1358), the ordered ergodicity coefficient `\eqref{eq:odob}` (`tov4.tex`
lines 1370–1377), and the Appendix 6.3 auxiliary results (`tov4.tex` lines 1677–1679, 2118–2223)
of Kamihigashi and Stachurski (`arXiv:2410.00472`), under standard Lean axioms:

1. **Monotone Markov kernels and ordered affinity**: test-function (`iH₀`, `iH`) and measure
   pushforward characterizations of `IsStochasticallyMonotoneKernel`, collapse under the identity
   order via `equalityOrderKernel`, antitonicity of `α_O(μ P, ν P)` under reverse stochastic
   dominance, monotonicity `α_O(μ, ν) ≤ α_O(μ P, ν P)`, and
   preservation `α_O(μ ⊗ P, ν ⊗ P) = α_O(μ, ν)` on joint distributions.
2. **Monotone Markov chains**: preservation `α_O(Q_μ, Q_ν) = α_O(μ, ν)` on path space `ℕ → S`
   and existence of coupled Markov chains ordered at all times with probability `α_O(μ, ν)`.
3. **Symmetrized absorbing coupling kernel**: construction of a Markov coupling kernel `M_sym` on
   `S × S` absorbing both `orderGraph S` and its transpose `{q | q.2 ≤ q.1}`, together with
   path-space marginal identities and the bidirectional absorption law `\eqref{eq:oia}`.
4. **Ordered deficit and ordered ergodicity coefficient**: `orderedDeficit` (`g(μ, ν)`),
   `orderedErgodicityCoeff` (`σ(P)`, `\eqref{eq:odob}`), equality with the infimum over pushed
   probability measures, and the residual submeasure deficit bound.

## Main declarations

* `Papers.arxiv_2410_00472.isStochasticallyMonotoneKernel_iff_forall_isMonoUnitNonneg`,
  `Papers.arxiv_2410_00472.isStochasticallyMonotoneKernel_iff_comp_measure`,
  `Papers.arxiv_2410_00472.isStochasticallyMonotoneKernel_of_le_iff_eq`,
  `Papers.arxiv_2410_00472.equalityOrderKernel`
* `Papers.arxiv_2410_00472.orderedAffinity_comp_le_of_isStochasticallyDominated`,
  `Papers.arxiv_2410_00472.orderedAffinity_le_comp`,
  `Papers.arxiv_2410_00472.orderedAffinity_compProd_eq`
* `Papers.arxiv_2410_00472.orderedAffinity_markovChainLaw_eq`,
  `Papers.arxiv_2410_00472.exists_coupled_markovChainLaw_eq_orderedAffinity`
* `Papers.arxiv_2410_00472.exists_symm_absorbing_coupling_kernel`,
  `Papers.arxiv_2410_00472.markovChainLaw_absorbing_orderGraph_real`,
  `Papers.arxiv_2410_00472.markovChainLaw_absorbing_swap_orderGraph_real`,
  `Papers.arxiv_2410_00472.exists_symm_absorbing_coupled_markovChainLaw`
* `Papers.arxiv_2410_00472.orderedDeficit`,
  `Papers.arxiv_2410_00472.orderedErgodicityCoeff`,
  `Papers.arxiv_2410_00472.orderedErgodicityCoeff_eq_sInf_probMeasure`,
  `Papers.arxiv_2410_00472.orderedDeficit_comp_le_sub`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* Section 5.1 (lines 1074–1083): `isStochasticallyMonotoneKernel_iff_forall_isMonoUnitNonneg`,
  `isStochasticallyMonotoneKernel_iff_forall_isMonoUnitBounded`,
  `isStochasticallyMonotoneKernel_iff_comp_measure`,
  `isStochasticallyMonotoneKernel_of_le_iff_eq`, `equalityOrderKernel`,
  `isStochasticallyMonotoneKernel_equalityOrderKernel`, `equalityOrderKernel_pow`.
* `\label{l:mid}` (Lemma 5.1, lines 1084–1111):
  `orderedAffinity_comp_le_of_isStochasticallyDominated`.
* `\label{l:afup}` (Lemma 5.2, lines 1114–1140): `IsOrderedComponentPair.comp_measure`,
  `orderedAffinity_le_comp`.
* `\label{l:afk}` (Lemma 5.3, lines 1145–1187): `IsOrderedComponentPair.compProd_measure`,
  `orderedAffinity_compProd_eq`.
* Section 5.2 (lines 1191–1240): `orderedAffinity_markovChainLaw_eq_compProd_markovChainKernel`,
  `orderedAffinity_markovChainLaw_eq`, `exists_coupled_markovChainLaw_eq_orderedAffinity`,
  `exists_coupled_markovChainLaw_ae_le_of_isStochasticallyDominated`.
* Section 5.4, `\eqref{eq:oia}` (lines 1325–1358): `exists_symm_absorbing_coupling_kernel`,
  `markovChainLaw_couplingKernel_map_fst`, `markovChainLaw_couplingKernel_map_snd`,
  `isCoupling_markovChainLaw_couplingKernel_eval`, `markovChainLaw_absorbing_orderGraph_real`,
  `markovChainLaw_absorbing_swap_orderGraph_real`, `exists_symm_absorbing_coupled_markovChainLaw`.
* Section 5.5, `\eqref{eq:odob}` (lines 1370–1377) and Appendix 6.3 (lines 1677–1679):
  `orderedDeficit`, `orderedErgodicityCoeff`, `orderedErgodicityCoeff_equalityOrderKernel`.
* `\label{l:ed}` (Lemma A.2, lines 2118–2157): `orderedErgodicityCoeff_le_comp_probMeasure`,
  `orderedErgodicityCoeff_eq_sInf_probMeasure`.
* `\label{l:cacher}` (Lemma A.3, lines 2160–2223): `orderedDeficit_comp_le_sub`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity
open scoped ENNReal NNReal

/-! ### Characterizations of Monotone Markov Kernels and the Identity Order -/

section MonotoneKernelCharacterizations

private lemma comp_dirac_eq {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) (x : S₀) : P ∘ₘ Measure.dirac x = P x := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, lintegral_dirac' x (P.measurable_coe hB)]

private lemma measure_comp_mono {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) {μ₁ μ₂ : Measure S₀} (h : μ₁ ≤ μ₂) : P ∘ₘ μ₁ ≤ P ∘ₘ μ₂ :=
  Measure.le_iff.2 fun B hB ↦ by
    rw [Measure.bind_apply hB P.aemeasurable, Measure.bind_apply hB P.aemeasurable]
    exact lintegral_mono' h le_rfl

private lemma measure_compProd_mono {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) [IsSFiniteKernel P] {μ₁ μ₂ : Measure S₀} [SFinite μ₁] [SFinite μ₂]
    (h : μ₁ ≤ μ₂) : μ₁ ⊗ₘ P ≤ μ₂ ⊗ₘ P :=
  Measure.le_iff.2 fun B hB ↦ by
    rw [Measure.compProd_apply hB, Measure.compProd_apply hB]
    exact lintegral_mono' h le_rfl

section GeneralPreorder

variable {S₀ S₁ : Type*} [MeasurableSpace S₀] [Preorder S₀] [MeasurableSpace S₁] [Preorder S₁]

/-- A Markov kernel `P` is stochastically monotone if and only if integrating against `P` maps
every monotone measurable `[0, 1]`-valued test function (`IsMonoUnitNonneg`) into the same class.
-/
theorem isStochasticallyMonotoneKernel_iff_forall_isMonoUnitNonneg (P : Kernel S₀ S₁)
    [IsMarkovKernel P] :
    IsStochasticallyMonotoneKernel P ↔
      ∀ h : S₁ → ℝ, IsMonoUnitNonneg h → IsMonoUnitNonneg (fun x ↦ ∫ y, h y ∂P x) := by
  constructor
  · intro hP h hh
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    obtain ⟨hh_meas, hh_bds⟩ := isUnitNonneg_iff.1 hh_unit
    refine isMonoUnitNonneg_iff.2 ⟨fun x₁ x₂ hx ↦ ?_, isUnitNonneg_iff.2 ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩⟩
    · exact (hP.isStochasticallyDominated hx).integral_le_of_monotone hh_mono hh_meas
        (hh_unit.integrable (P x₁)) (hh_unit.integrable (P x₂))
    · exact hh_meas.stronglyMeasurable.integral_kernel.measurable
    · exact integral_nonneg fun y ↦ (hh_bds y).1
    · calc ∫ y, h y ∂P x ≤ ∫ _, (1 : ℝ) ∂P x :=
          integral_mono (hh_unit.integrable (P x)) (integrable_const 1) fun y ↦ (hh_bds y).2
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro hcond
    refine isStochasticallyMonotoneKernel_iff.2 fun x₁ x₂ hx ↦ ?_
    refine isStochasticallyDominated_iff.2 ⟨by rw [measure_univ, measure_univ], fun I hI hUp ↦ ?_⟩
    have hmono := (isMonoUnitNonneg_iff.1 (hcond _ (isMonoUnitNonneg_indicator hI hUp))).1 hx
    simp only [integral_indicator_one hI] at hmono
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ I) (measure_ne_top _ I)).1 hmono

/-- A Markov kernel `P` is stochastically monotone if and only if integrating against `P` maps
every monotone measurable `[-1, 1]`-valued test function (`IsMonoUnitBounded`) into the same class.
-/
theorem isStochasticallyMonotoneKernel_iff_forall_isMonoUnitBounded (P : Kernel S₀ S₁)
    [IsMarkovKernel P] :
    IsStochasticallyMonotoneKernel P ↔
      ∀ h : S₁ → ℝ, IsMonoUnitBounded h → IsMonoUnitBounded (fun x ↦ ∫ y, h y ∂P x) := by
  constructor
  · intro hP h hh
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
    obtain ⟨hh_meas, hh_bds⟩ := isUnitBounded_iff.1 hh_unit
    refine isMonoUnitBounded_iff.2 ⟨fun x₁ x₂ hx ↦ ?_, isUnitBounded_iff.2 ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩⟩
    · exact (hP.isStochasticallyDominated hx).integral_le_of_monotone hh_mono hh_meas
        (hh_unit.integrable (P x₁)) (hh_unit.integrable (P x₂))
    · exact hh_meas.stronglyMeasurable.integral_kernel.measurable
    · calc (-1 : ℝ) = ∫ _, (-1 : ℝ) ∂P x := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ y, h y ∂P x :=
            integral_mono (integrable_const (-1)) (hh_unit.integrable (P x)) fun y ↦ (hh_bds y).1
    · calc ∫ y, h y ∂P x ≤ ∫ _, (1 : ℝ) ∂P x :=
            integral_mono (hh_unit.integrable (P x)) (integrable_const 1) fun y ↦ (hh_bds y).2
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro hcond
    rw [isStochasticallyMonotoneKernel_iff_forall_isMonoUnitNonneg]
    intro h hh
    obtain ⟨hmono_int, _⟩ := isMonoUnitBounded_iff.1 (hcond h hh.isMonoUnitBounded)
    obtain ⟨_, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    obtain ⟨hh_meas, hh_bds⟩ := isUnitNonneg_iff.1 hh_unit
    refine isMonoUnitNonneg_iff.2 ⟨hmono_int, isUnitNonneg_iff.2
      ⟨hh_meas.stronglyMeasurable.integral_kernel.measurable, fun x ↦ ⟨?_, ?_⟩⟩⟩
    · exact integral_nonneg fun y ↦ (hh_bds y).1
    · calc ∫ y, h y ∂P x ≤ ∫ _, (1 : ℝ) ∂P x :=
          integral_mono (hh_unit.integrable (P x)) (integrable_const 1) fun y ↦ (hh_bds y).2
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- A Markov kernel `P` is stochastically monotone if and only if pushing forward probability
measures through `P` preserves stochastic dominance. -/
theorem isStochasticallyMonotoneKernel_iff_comp_measure (P : Kernel S₀ S₁) [IsMarkovKernel P] :
    IsStochasticallyMonotoneKernel P ↔
      ∀ (μ ν : Measure S₀) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        IsStochasticallyDominated μ ν → IsStochasticallyDominated (P ∘ₘ μ) (P ∘ₘ ν) := by
  rw [ProbabilityTheory.isStochasticallyMonotoneKernel_iff_comp_measure]
  exact ⟨fun h μ ν _ _ hμν ↦ h ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩ hμν,
    fun h μ ν hμν ↦ h (μ : Measure S₀) (ν : Measure S₀) hμν⟩

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`) on the source space, every kernel is
stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_of_le_iff_eq (h_id : ∀ x y : S₀, x ≤ y ↔ x = y)
    (P : Kernel S₀ S₁) : IsStochasticallyMonotoneKernel P :=
  isStochasticallyMonotoneKernel_iff.2 fun x y hxy ↦
    (h_id x y).1 hxy ▸ IsStochasticallyDominated.refl (P x)

/-- Pushing an ordered component pair `(μ', ν')` for `(μ, ν)` through a monotone Markov kernel `P`
yields an ordered component pair `(P ∘ₘ μ', P ∘ₘ ν')` for `(P ∘ₘ μ, P ∘ₘ ν)`. -/
theorem IsOrderedComponentPair.comp_measure {P : Kernel S₀ S₁} [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) {μ ν μ' ν' : Measure S₀}
    (h : IsOrderedComponentPair μ ν μ' ν') :
    IsOrderedComponentPair (P ∘ₘ μ) (P ∘ₘ ν) (P ∘ₘ μ') (P ∘ₘ ν') :=
  isOrderedComponentPair_iff.2 ⟨measure_comp_mono P h.le_left, measure_comp_mono P h.le_right,
    hP.comp_measure h.isStochasticallyDominated⟩

/-- Taking the composition-product of an ordered component pair `(μ', ν')` for `(μ, ν)` with a
monotone Markov kernel `P` yields an ordered component pair `(μ' ⊗ₘ P, ν' ⊗ₘ P)` for
`(μ ⊗ₘ P, ν ⊗ₘ P)`. -/
theorem IsOrderedComponentPair.compProd_measure {P : Kernel S₀ S₁} [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) {μ ν μ' ν' : Measure S₀}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : IsOrderedComponentPair μ ν μ' ν') :
    IsOrderedComponentPair (μ ⊗ₘ P) (ν ⊗ₘ P) (μ' ⊗ₘ P) (ν' ⊗ₘ P) := by
  let _ : IsFiniteMeasure μ' := h.isFiniteMeasure_left
  let _ : IsFiniteMeasure ν' := h.isFiniteMeasure_right
  exact isOrderedComponentPair_iff.2 ⟨measure_compProd_mono P h.le_left,
    measure_compProd_mono P h.le_right, hP.compProd_measure h.isStochasticallyDominated⟩

end GeneralPreorder

/-! ### Kernel Transport to `EqualityOrder S` -/

section EqualityOrderKernel

variable {S : Type*} [MeasurableSpace S]

/-- Conjugate of a kernel `P : Kernel S S` along `EqualityOrder.measurableEquiv S` onto the
identity-ordered carrier `EqualityOrder S`. -/
def equalityOrderKernel (P : Kernel S S) : Kernel (EqualityOrder S) (EqualityOrder S) :=
  (P.comap (EqualityOrder.measurableEquiv S)
    (EqualityOrder.measurableEquiv S).measurable).map
    (EqualityOrder.measurableEquiv S).symm

theorem equalityOrderKernel_def (P : Kernel S S) :
    equalityOrderKernel P =
      (P.comap (EqualityOrder.measurableEquiv S)
        (EqualityOrder.measurableEquiv S).measurable).map
        (EqualityOrder.measurableEquiv S).symm := by rfl

@[simp, grind =]
theorem equalityOrderKernel_apply (P : Kernel S S) (x : EqualityOrder S) :
    equalityOrderKernel P x = (P x.val).map (EqualityOrder.measurableEquiv S).symm := by
  rw [equalityOrderKernel_def, Kernel.map_apply _ (EqualityOrder.measurableEquiv S).symm.measurable,
    Kernel.comap_apply, EqualityOrder.coe_measurableEquiv]

instance instIsMarkovKernelEqualityOrderKernel (P : Kernel S S) [IsMarkovKernel P] :
    IsMarkovKernel (equalityOrderKernel P) := by
  rw [equalityOrderKernel_def]
  exact Kernel.IsMarkovKernel.map _ (EqualityOrder.measurableEquiv S).symm.measurable

/-- Every kernel transported to `EqualityOrder S` is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_equalityOrderKernel (P : Kernel S S) :
    IsStochasticallyMonotoneKernel (equalityOrderKernel P) :=
  isStochasticallyMonotoneKernel_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq)
    (equalityOrderKernel P)

/-- Pushing `μ.map (EqualityOrder.measurableEquiv S).symm` through `equalityOrderKernel P` agrees
with `(P ∘ₘ μ).map (EqualityOrder.measurableEquiv S).symm`. -/
theorem equalityOrderKernel_comp_map (P : Kernel S S) (μ : Measure S) :
    equalityOrderKernel P ∘ₘ μ.map (EqualityOrder.measurableEquiv S).symm =
      (P ∘ₘ μ).map (EqualityOrder.measurableEquiv S).symm := by
  let e := EqualityOrder.measurableEquiv S
  ext B hB
  rw [Measure.map_apply e.symm.measurable hB,
    Measure.bind_apply hB (equalityOrderKernel P).aemeasurable,
    Measure.bind_apply (e.symm.measurable hB) P.aemeasurable,
    lintegral_map ((equalityOrderKernel P).measurable_coe hB) e.symm.measurable]
  refine lintegral_congr fun x ↦ ?_
  rw [equalityOrderKernel_apply, Measure.map_apply e.symm.measurable hB,
    EqualityOrder.coe_measurableEquiv_symm]

/-- `equalityOrderKernel` respects kernel composition. -/
theorem equalityOrderKernel_comp (Q P : Kernel S S) :
    equalityOrderKernel Q ∘ₖ equalityOrderKernel P = equalityOrderKernel (Q ∘ₖ P) := by
  ext x B hB
  rw [Kernel.comp_apply, equalityOrderKernel_apply, equalityOrderKernel_comp_map,
    ← Kernel.comp_apply, ← equalityOrderKernel_apply]

/-- `equalityOrderKernel` commutes with kernel powers `(· ^ m)`. -/
@[simp]
theorem equalityOrderKernel_pow (P : Kernel S S) (m : ℕ) :
    equalityOrderKernel P ^ m = equalityOrderKernel (P ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x : 1
    change Kernel.id x = equalityOrderKernel Kernel.id x
    rw [Kernel.id_apply, equalityOrderKernel_apply, Kernel.id_apply,
      Measure.map_dirac' (EqualityOrder.measurableEquiv S).symm.measurable,
      EqualityOrder.coe_measurableEquiv_symm]
  | succ m ih =>
    rw [Kernel.pow_add, pow_one, ih, equalityOrderKernel_comp, Kernel.pow_add, pow_one]

/-- Iterated pushforward compatibility for `equalityOrderKernel P ^ m`. -/
theorem equalityOrderKernel_pow_comp_map (P : Kernel S S) (μ : Measure S) (m : ℕ) :
    (equalityOrderKernel P ^ m) ∘ₘ μ.map (EqualityOrder.measurableEquiv S).symm =
      ((P ^ m) ∘ₘ μ).map (EqualityOrder.measurableEquiv S).symm := by
  rw [equalityOrderKernel_pow, equalityOrderKernel_comp_map]

end EqualityOrderKernel

end MonotoneKernelCharacterizations

/-! ### Ordered Affinity under Monotone Markov Kernels -/

section OrderedAffinityMonotoneKernels

/-- If `P` is a monotone Markov kernel into a preordered Polish Borel space with an order-closed
topology and `μ' ≼_sd μ`, `ν ≼_sd ν'` for probability measures on `S₀`, then
`orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν) ≤ orderedAffinity (P ∘ₘ μ') (P ∘ₘ ν')`. -/
theorem orderedAffinity_comp_le_of_isStochasticallyDominated
    {S₀ S₁ : Type*} [MeasurableSpace S₀] [Preorder S₀]
    [TopologicalSpace S₁] [PolishSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [Preorder S₁] [OrderClosedTopology S₁]
    {P : Kernel S₀ S₁} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {μ μ' ν ν' : Measure S₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hμ : IsStochasticallyDominated μ' μ) (hν : IsStochasticallyDominated ν ν') :
    orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν) ≤ orderedAffinity (P ∘ₘ μ') (P ∘ₘ ν') := by
  rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy (P ∘ₘ μ) (P ∘ₘ ν),
    orderedAffinity_eq_one_sub_upperSetDiscrepancy (P ∘ₘ μ') (P ∘ₘ ν')]
  suffices upperSetDiscrepancy (P ∘ₘ μ') (P ∘ₘ ν') ≤ upperSetDiscrepancy (P ∘ₘ μ) (P ∘ₘ ν) by
    linarith
  rw [upperSetDiscrepancy_def]
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI, hUp, rfl⟩
  have hμ_le : (P ∘ₘ μ').real I ≤ (P ∘ₘ μ).real I := ENNReal.toReal_mono (measure_ne_top _ I)
    ((hP.comp_measure hμ).measure_upperSet_le hI hUp)
  have hν_le : (P ∘ₘ ν).real I ≤ (P ∘ₘ ν').real I := ENNReal.toReal_mono (measure_ne_top _ I)
    ((hP.comp_measure hν).measure_upperSet_le hI hUp)
  linarith [measureReal_sub_le_upperSetDiscrepancy (μ := P ∘ₘ μ) (ν := P ∘ₘ ν) hI hUp]

/-- Pushing finite measures `μ` and `ν` on a preordered Polish Borel space through a monotone
Markov kernel `P` does not decrease ordered affinity:
`orderedAffinity μ ν ≤ orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν)`. -/
theorem orderedAffinity_le_comp
    {S₀ S₁ : Type*} [TopologicalSpace S₀] [PolishSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [Preorder S₀] [OrderClosedTopology S₀] [MeasurableSpace S₁] [Preorder S₁]
    {P : Kernel S₀ S₁} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    orderedAffinity μ ν ≤ orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν) := by
  obtain ⟨μ', ν', hmax⟩ := exists_isMaxOrderedComponentPair μ ν
  obtain ⟨hpair, hmass_eq⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
  have hcomp_mass : (P ∘ₘ μ').real Set.univ = μ'.real Set.univ := by
    simp only [measureReal_def, Measure.comp_apply_univ]
  rw [← hmass_eq, ← hcomp_mass]
  exact le_orderedAffinity_of_isOrderedComponentPair (hpair.comp_measure hP)

/-- Taking joint distributions with a monotone Markov kernel `P` between preordered Polish Borel
spaces preserves ordered affinity:
`orderedAffinity (μ ⊗ₘ P) (ν ⊗ₘ P) = orderedAffinity μ ν`. -/
theorem orderedAffinity_compProd_eq
    {S₀ S₁ : Type*} [TopologicalSpace S₀] [PolishSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [Preorder S₀] [OrderClosedTopology S₀]
    [TopologicalSpace S₁] [PolishSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [Preorder S₁] [OrderClosedTopology S₁]
    {P : Kernel S₀ S₁} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    (μ ν : Measure S₀) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity (μ ⊗ₘ P) (ν ⊗ₘ P) = orderedAffinity μ ν := by
  apply le_antisymm
  · obtain ⟨⟨π, hπ_cpl, hπ_eq⟩, -⟩ :=
      exists_isCoupling_orderGraph_eq_orderedAffinity (μ ⊗ₘ P) (ν ⊗ₘ P)
    let _ : IsProbabilityMeasure π := hπ_cpl.isProbabilityMeasure
    let proj : (S₀ × S₁) × (S₀ × S₁) → S₀ × S₀ := Prod.map Prod.fst Prod.fst
    have hproj : Measurable proj := measurable_fst.prodMap measurable_fst
    have hπ₀_cpl : TauCeti.IsCoupling (π.map proj) μ ν := by
      have hc := hπ_cpl.map measurable_fst measurable_fst
      rwa [show (μ ⊗ₘ P).map Prod.fst = μ from Measure.fst_compProd μ P,
        show (ν ⊗ₘ P).map Prod.fst = ν from Measure.fst_compProd ν P] at hc
    have hsub : orderGraph (S₀ × S₁) ⊆ proj ⁻¹' orderGraph S₀ :=
      fun q hq ↦ mem_orderGraph_iff.2 (mem_orderGraph_iff.1 hq).1
    calc orderedAffinity (μ ⊗ₘ P) (ν ⊗ₘ P)
        = π.real (orderGraph (S₀ × S₁)) := hπ_eq.symm
      _ ≤ π.real (proj ⁻¹' orderGraph S₀) := measureReal_mono hsub
      _ = (π.map proj).real (orderGraph S₀) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hproj measurableSet_orderGraph]
      _ ≤ orderedAffinity μ ν := measureReal_orderGraph_le_orderedAffinity hπ₀_cpl
  · obtain ⟨μ', ν', hmax⟩ := exists_isMaxOrderedComponentPair μ ν
    obtain ⟨hpair, hmass_eq⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
    let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
    have hcomp_mass : (μ' ⊗ₘ P).real Set.univ = μ'.real Set.univ := by
      simp only [measureReal_def, Measure.compProd_apply_univ]
    rw [← hmass_eq, ← hcomp_mass]
    exact le_orderedAffinity_of_isOrderedComponentPair (hpair.compProd_measure hP)

end OrderedAffinityMonotoneKernels

/-! ### Monotone Markov Chains and Path-Space Couplings -/

section MonotoneMarkovChains

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

private lemma measure_map_mono_local {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {ρ₁ ρ₂ : Measure X} (h : ρ₁ ≤ ρ₂) : ρ₁.map f ≤ ρ₂.map f :=
  Measure.le_iff.2 fun B hB ↦ by
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]; exact h (f ⁻¹' B)

/-- For a monotone Markov kernel `P` and initial probability measures `μ, ν` on `S`, the path-space
ordered affinity equals the initial ordered affinity:
`orderedAffinity (markovChainLaw μ P) (markovChainLaw ν P) = orderedAffinity μ ν`. -/
theorem orderedAffinity_markovChainLaw_eq {P : Kernel S S} [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity (TauCeti.Probability.markovChainLaw μ P)
      (TauCeti.Probability.markovChainLaw ν P) = orderedAffinity μ ν := by
  apply le_antisymm
  · rw [orderedAffinity_def]
    refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero _ _, by simp⟩ ?_
    rintro _ ⟨M₁, M₂, hpair, rfl⟩
    have hev0 : Measurable (fun ω : ℕ → S ↦ ω 0) := measurable_pi_apply 0
    have hpair0 : IsOrderedComponentPair μ ν (M₁.map fun ω ↦ ω 0) (M₂.map fun ω ↦ ω 0) := by
      refine isOrderedComponentPair_iff.2
        ⟨?_, ?_, hpair.isStochasticallyDominated.map (fun _ _ hω ↦ hω 0) hev0⟩
      · simpa only [TauCeti.Probability.markovChainLaw_map_eval_zero] using
          measure_map_mono_local hev0 hpair.le_left
      · simpa only [TauCeti.Probability.markovChainLaw_map_eval_zero] using
          measure_map_mono_local hev0 hpair.le_right
    have hmass0 : (M₁.map fun ω ↦ ω 0).real Set.univ = M₁.real Set.univ := by
      rw [measureReal_def, Measure.map_apply hev0 .univ, preimage_univ, ← measureReal_def]
    exact hmass0 ▸ le_orderedAffinity_of_isOrderedComponentPair hpair0
  · rw [Measure.markovChainLaw_eq_comp μ P, Measure.markovChainLaw_eq_comp ν P]
    exact orderedAffinity_le_comp hP.markovChainKernel μ ν

/-- Joint initial-state and path-law formulation: `orderedAffinity` of `markovChainLaw μ P` and
`markovChainLaw ν P` also agrees with `orderedAffinity (μ ⊗ₘ P.markovChainKernel)
(ν ⊗ₘ P.markovChainKernel)`. -/
theorem orderedAffinity_markovChainLaw_eq_compProd_markovChainKernel {P : Kernel S S}
    [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedAffinity (TauCeti.Probability.markovChainLaw μ P)
      (TauCeti.Probability.markovChainLaw ν P) =
      orderedAffinity (μ ⊗ₘ P.markovChainKernel) (ν ⊗ₘ P.markovChainKernel) := by
  rw [orderedAffinity_markovChainLaw_eq hP μ ν,
    orderedAffinity_compProd_eq hP.markovChainKernel μ ν]

/-- For a monotone Markov kernel `P` and arbitrary initial Borel probability measures `μ, ν` on a
preordered Polish space `S` with an order-closed topology, there exists a path-space coupling `π`
of `markovChainLaw μ P` and `markovChainLaw ν P` such that
`π.real {q | ∀ t : ℕ, q.1 t ≤ q.2 t} = orderedAffinity μ ν`, and when `μ ≼_sd ν` the coupled chains
are ordered at all times `π`-almost surely. -/
theorem exists_coupled_markovChainLaw_eq_orderedAffinity {P : Kernel S S} [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure ((ℕ → S) × (ℕ → S)),
      TauCeti.IsCoupling π (TauCeti.Probability.markovChainLaw μ P)
        (TauCeti.Probability.markovChainLaw ν P) ∧
      π.real {q | ∀ t : ℕ, q.1 t ≤ q.2 t} = orderedAffinity μ ν ∧
      (IsStochasticallyDominated μ ν → ∀ᵐ q ∂π, ∀ t : ℕ, q.1 t ≤ q.2 t) := by
  obtain ⟨⟨π, hπ_cpl, hπ_eq⟩, -⟩ := exists_isCoupling_orderGraph_eq_orderedAffinity
    (TauCeti.Probability.markovChainLaw μ P) (TauCeti.Probability.markovChainLaw ν P)
  have hord : orderGraph (ℕ → S) = {q : (ℕ → S) × (ℕ → S) | ∀ t : ℕ, q.1 t ≤ q.2 t} :=
    orderGraph_def (ℕ → S)
  have hπ_val : π.real {q | ∀ t : ℕ, q.1 t ≤ q.2 t} = orderedAffinity μ ν := by
    rw [← hord, hπ_eq, orderedAffinity_markovChainLaw_eq hP μ ν]
  refine ⟨π, hπ_cpl, hπ_val, fun hdom ↦ ?_⟩
  let _ : IsProbabilityMeasure π := hπ_cpl.isProbabilityMeasure
  have h1 : π.real (orderGraph (ℕ → S)) = 1 := by
    rw [hord, hπ_val, (orderedAffinity_eq_one_iff μ ν).2 hdom]
  have hcompl : π.real (orderGraph (ℕ → S))ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub measurableSet_orderGraph, h1, sub_self]
  rw [ae_iff]
  have hset : {q : (ℕ → S) × (ℕ → S) | ¬∀ t : ℕ, q.1 t ≤ q.2 t} = (orderGraph (ℕ → S))ᶜ := by
    rw [hord]; rfl
  rw [hset]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hcompl).resolve_right (measure_ne_top π _)

/-- If `P` is a monotone Markov kernel and `μ ≼_sd ν` for Borel probability measures on `S`, there
exists a path-space coupling `π` of `markovChainLaw μ P` and `markovChainLaw ν P` whose
trajectories are ordered at all times `π`-almost surely. -/
theorem exists_coupled_markovChainLaw_ae_le_of_isStochasticallyDominated {P : Kernel S S}
    [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P) {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hdom : IsStochasticallyDominated μ ν) :
    ∃ π : Measure ((ℕ → S) × (ℕ → S)),
      TauCeti.IsCoupling π (TauCeti.Probability.markovChainLaw μ P)
        (TauCeti.Probability.markovChainLaw ν P) ∧
      (∀ᵐ q ∂π, ∀ t : ℕ, q.1 t ≤ q.2 t) := by
  obtain ⟨π, hπ_cpl, -, hae⟩ := exists_coupled_markovChainLaw_eq_orderedAffinity hP μ ν
  exact ⟨π, hπ_cpl, hae hdom⟩

end MonotoneMarkovChains

/-! ### Symmetrized Absorbing Bivariate Coupling Kernel and Path Absorption -/

section AbsorbingCouplingKernel

section GeneralProjectionAndAbsorption

private lemma markovChainLaw_map_proj_eq {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    {M : Kernel Z Z} [IsMarkovKernel M] {P : Kernel S S} [IsMarkovKernel P]
    {proj : Z → S} (hproj : Measurable proj) (hMP : ∀ z : Z, (M z).map proj = P (proj z))
    (η : Measure Z) [IsFiniteMeasure η] :
    (TauCeti.Probability.markovChainLaw η M).map (fun ω t ↦ proj (ω t)) =
      TauCeti.Probability.markovChainLaw (η.map proj) P := by
  let Q := TauCeti.Probability.markovChainLaw η M
  have hπ_meas : Measurable (fun (ω : ℕ → Z) (t : ℕ) ↦ proj (ω t)) :=
    measurable_pi_iff.2 fun t ↦ hproj.comp (measurable_pi_apply t)
  have _ : IsFiniteMeasure (η.map proj) :=
    ⟨by rw [Measure.map_apply hproj .univ, preimage_univ]; exact measure_lt_top η .univ⟩
  refine Measure.eq_markovChainLaw (η.map proj) P ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ_meas,
      show ((fun x : ℕ → S ↦ x 0) ∘ fun (ω : ℕ → Z) (t : ℕ) ↦ proj (ω t)) =
        proj ∘ (fun ω : ℕ → Z ↦ ω 0) from rfl,
      ← Measure.map_map hproj (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  · let f_pre : (Fin (n + 1) → Z) → (Fin (n + 1) → S) := fun u i ↦ proj (u i)
    have hf_pre : Measurable f_pre :=
      measurable_pi_iff.2 fun i ↦ hproj.comp (measurable_pi_apply i)
    have hmap_lhs :
        ((Q.map fun ω t ↦ proj (ω t)).map fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
          (Q.map fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))).map
            (Prod.map f_pre proj) := by
      rw [Measure.map_map (by fun_prop) hπ_meas,
        Measure.map_map (hf_pre.prodMap hproj) (by fun_prop)]
      rfl
    have hmap_pre :
        ((Q.map fun ω t ↦ proj (ω t)).map fun x (i : Fin (n + 1)) ↦ x i.1) =
          (Q.map fun ω (i : Fin (n + 1)) ↦ ω i.1).map f_pre := by
      rw [Measure.map_map (by fun_prop) hπ_meas, Measure.map_map hf_pre (by fun_prop)]
      rfl
    rw [hmap_lhs, hmap_pre, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    set R := Q.map fun ω (i : Fin (n + 1)) ↦ ω i.1
    ext E hE
    rw [Measure.map_apply (hf_pre.prodMap hproj) hE,
      Measure.compProd_apply ((hf_pre.prodMap hproj) hE), Measure.compProd_apply hE,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf_pre]
    refine lintegral_congr fun u ↦ ?_
    have hpre_eq : Prod.mk u ⁻¹' (Prod.map f_pre proj ⁻¹' E) =
        proj ⁻¹' (Prod.mk (f_pre u) ⁻¹' E) := rfl
    rw [Kernel.comap_apply, Kernel.comap_apply, hpre_eq,
      ← Measure.map_apply hproj (measurable_prodMk_left hE), hMP (u (Fin.last n))]

private lemma markovChainLaw_measure_forall_le_notMem_eq {Z : Type*} [MeasurableSpace Z]
    {M : Kernel Z Z} [IsMarkovKernel M] {G : Set Z} (hG : MeasurableSet G)
    (habs : ∀ z ∈ G, M z G = 1) (η : Measure Z) [IsFiniteMeasure η] (t : ℕ) :
    TauCeti.Probability.markovChainLaw η M {ω | ∀ j ≤ t, ω j ∉ G} =
      TauCeti.Probability.markovChainLaw η M {ω | ω t ∉ G} := by
  let Q := TauCeti.Probability.markovChainLaw η M
  induction t with
  | zero =>
    congr 1; ext ω; simp
  | succ t ih =>
    let A_le : Set (ℕ → Z) := {ω | ∀ j ≤ t, ω j ∉ G}
    let A_t : Set (ℕ → Z) := {ω | ω t ∉ G}
    let A_succ : Set (ℕ → Z) := {ω | ω (t + 1) ∉ G}
    have hA_le_meas : MeasurableSet A_le := by
      have : A_le = ⋂ j : Fin (t + 1), (fun ω : ℕ → Z ↦ ω j.1) ⁻¹' Gᶜ := by
        ext ω; simp only [A_le, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff]
        exact ⟨fun h j ↦ h j.1 (Nat.lt_succ_iff.1 j.2),
          fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun j ↦ hG.compl.preimage (measurable_pi_apply j.1)
    have hA_t_meas : MeasurableSet A_t := hG.compl.preimage (measurable_pi_apply t)
    have hA_succ_meas : MeasurableSet A_succ := hG.compl.preimage (measurable_pi_apply (t + 1))
    have hsub_le : A_le ⊆ A_t := fun ω h ↦ h t le_rfl
    have hsdiff_ih : Q (A_t \ A_le) = 0 := by
      have hunion : Q A_t = Q A_le + Q (A_t \ A_le) := by
        rw [← measure_union disjoint_sdiff_self_right (hA_t_meas.diff hA_le_meas),
          Set.union_sdiff_cancel hsub_le]
      rw [ih] at hunion
      exact (ENNReal.add_right_inj (measure_ne_top Q A_t)).1
        (by simpa only [add_zero] using hunion.symm)
    have hstep1 : Q (A_le ∩ A_succ) = Q (A_t ∩ A_succ) := by
      refine le_antisymm (measure_mono (inter_subset_inter_left A_succ hsub_le)) ?_
      calc Q (A_t ∩ A_succ) ≤ Q ((A_le ∩ A_succ) ∪ (A_t \ A_le)) :=
            measure_mono fun ω ⟨h1, h2⟩ ↦ by
              by_cases hle : ω ∈ A_le
              · exact .inl ⟨hle, h2⟩
              · exact .inr ⟨h1, hle⟩
        _ ≤ Q (A_le ∩ A_succ) + Q (A_t \ A_le) := measure_union_le _ _
        _ = Q (A_le ∩ A_succ) := by rw [hsdiff_ih, add_zero]
    have hcross_zero : Q ({ω | ω t ∈ G} ∩ A_succ) = 0 := by
      have hpair_meas : Measurable (fun ω : ℕ → Z ↦ (ω t, ω (t + 1))) := by fun_prop
      have hpre : {ω | ω t ∈ G} ∩ A_succ = (fun ω : ℕ → Z ↦ (ω t, ω (t + 1))) ⁻¹' (G ×ˢ Gᶜ) := rfl
      rw [hpre, ← Measure.map_apply hpair_meas (hG.prod hG.compl),
        TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply_prod hG hG.compl]
      refine (setLIntegral_eq_zero_iff hG (M.measurable_coe hG.compl)).2 <| .of_forall fun z hz ↦ ?_
      have hsum := measure_add_measure_compl (μ := M z) hG
      rw [habs z hz, measure_univ] at hsum
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (by simpa only [add_zero] using hsum)
    have hstep2 : Q (A_t ∩ A_succ) = Q A_succ := by
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hsplit : A_succ = (A_t ∩ A_succ) ∪ ({ω | ω t ∈ G} ∩ A_succ) := by
        ext ω; simp only [A_t, A_succ, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto
      calc Q A_succ = Q ((A_t ∩ A_succ) ∪ ({ω | ω t ∈ G} ∩ A_succ)) := by rw [← hsplit]
        _ ≤ Q (A_t ∩ A_succ) + Q ({ω | ω t ∈ G} ∩ A_succ) := measure_union_le _ _
        _ = Q (A_t ∩ A_succ) := by rw [hcross_zero, add_zero]
    have hgoal_set : {ω : ℕ → Z | ∀ j ≤ t + 1, ω j ∉ G} = A_le ∩ A_succ := by
      ext ω; simp only [A_le, A_succ, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (t + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ j hj ↦ by
          rcases Nat.of_le_succ hj with hjt | rfl
          · exact h1 j hjt
          · exact h2⟩
    rw [hgoal_set, hstep1, hstep2]

end GeneralProjectionAndAbsorption

section CouplingChainProperties

/-- First-coordinate path marginal of `markovChainLaw η M` for a bivariate Markov coupling kernel
`M` of `P`. -/
theorem markovChainLaw_couplingKernel_map_fst {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} [IsMarkovKernel P] {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (hM_cpl : ∀ p : S × S, TauCeti.IsCoupling (M p) (P p.1) (P p.2))
    {η : Measure (S × S)} {μ ν : Measure S} [IsFiniteMeasure μ] (hη : TauCeti.IsCoupling η μ ν) :
    (TauCeti.Probability.markovChainLaw η M).map (fun ω t ↦ (ω t).1) =
      TauCeti.Probability.markovChainLaw μ P := by
  let _ : IsFiniteMeasure η := hη.isFiniteMeasure
  exact (markovChainLaw_map_proj_eq measurable_fst (fun p ↦ (hM_cpl p).fst_eq) η).trans
    (congrArg (TauCeti.Probability.markovChainLaw · P) hη.fst_eq)

/-- Second-coordinate path marginal of `markovChainLaw η M` for a bivariate Markov coupling kernel
`M` of `P`. -/
theorem markovChainLaw_couplingKernel_map_snd {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} [IsMarkovKernel P] {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (hM_cpl : ∀ p : S × S, TauCeti.IsCoupling (M p) (P p.1) (P p.2))
    {η : Measure (S × S)} {μ ν : Measure S} [IsFiniteMeasure μ] (hη : TauCeti.IsCoupling η μ ν) :
    (TauCeti.Probability.markovChainLaw η M).map (fun ω t ↦ (ω t).2) =
      TauCeti.Probability.markovChainLaw ν P := by
  let _ : IsFiniteMeasure η := hη.isFiniteMeasure
  exact (markovChainLaw_map_proj_eq measurable_snd (fun p ↦ (hM_cpl p).snd_eq) η).trans
    (congrArg (TauCeti.Probability.markovChainLaw · P) hη.snd_eq)

/-- First-coordinate time-`t` marginal `(P ^ t) ∘ₘ μ` of `markovChainLaw η M`. -/
theorem markovChainLaw_couplingKernel_map_eval_fst {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} [IsMarkovKernel P] {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (hM_cpl : ∀ p : S × S, TauCeti.IsCoupling (M p) (P p.1) (P p.2))
    {η : Measure (S × S)} {μ ν : Measure S} [IsFiniteMeasure μ] (hη : TauCeti.IsCoupling η μ ν)
    (t : ℕ) :
    (TauCeti.Probability.markovChainLaw η M).map (fun ω ↦ (ω t).1) =
      (P ^ t : Kernel S S) ∘ₘ μ := by
  have hcomp : (fun ω : ℕ → S × S ↦ (ω t).1) =
      (fun x : ℕ → S ↦ x t) ∘ (fun ω s ↦ (ω s).1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply t) (by fun_prop),
    markovChainLaw_couplingKernel_map_fst hM_cpl hη, Measure.markovChainLaw_map_eval]

/-- Second-coordinate time-`t` marginal `(P ^ t) ∘ₘ ν` of `markovChainLaw η M`. -/
theorem markovChainLaw_couplingKernel_map_eval_snd {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} [IsMarkovKernel P] {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (hM_cpl : ∀ p : S × S, TauCeti.IsCoupling (M p) (P p.1) (P p.2))
    {η : Measure (S × S)} {μ ν : Measure S} [IsFiniteMeasure μ] (hη : TauCeti.IsCoupling η μ ν)
    (t : ℕ) :
    (TauCeti.Probability.markovChainLaw η M).map (fun ω ↦ (ω t).2) =
      (P ^ t : Kernel S S) ∘ₘ ν := by
  have hcomp : (fun ω : ℕ → S × S ↦ (ω t).2) =
      (fun x : ℕ → S ↦ x t) ∘ (fun ω s ↦ (ω s).2) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply t) (by fun_prop),
    markovChainLaw_couplingKernel_map_snd hM_cpl hη, Measure.markovChainLaw_map_eval]

/-- At each time `t`, `(markovChainLaw η M).map (fun ω ↦ ω t)` is a coupling of `(P ^ t) ∘ₘ μ` and
`(P ^ t) ∘ₘ ν`. -/
theorem isCoupling_markovChainLaw_couplingKernel_eval {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} [IsMarkovKernel P] {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (hM_cpl : ∀ p : S × S, TauCeti.IsCoupling (M p) (P p.1) (P p.2))
    {η : Measure (S × S)} {μ ν : Measure S} [IsFiniteMeasure μ] (hη : TauCeti.IsCoupling η μ ν)
    (t : ℕ) :
    TauCeti.IsCoupling ((TauCeti.Probability.markovChainLaw η M).map (fun ω ↦ ω t))
      ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (measurable_pi_apply t)]
    exact markovChainLaw_couplingKernel_map_eval_fst hM_cpl hη t
  · rw [Measure.snd, Measure.map_map measurable_snd (measurable_pi_apply t)]
    exact markovChainLaw_couplingKernel_map_eval_snd hM_cpl hη t

/-- Forward order-absorption identity for a bivariate Markov chain whose kernel `M` absorbs
`orderGraph S`: the probability of never entering `orderGraph S` up to time `t` equals the
probability of not lying in `orderGraph S` at time `t`. -/
theorem markovChainLaw_absorbing_orderGraph_real {S : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [Preorder S] [OrderClosedTopology S]
    {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (habs : ∀ p : S × S, p.1 ≤ p.2 → M p (orderGraph S) = 1)
    (η : Measure (S × S)) [IsFiniteMeasure η] (t : ℕ) :
    (TauCeti.Probability.markovChainLaw η M).real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} =
      (TauCeti.Probability.markovChainLaw η M).real {ω | ¬(ω t).1 ≤ (ω t).2} := by
  simp only [← mem_orderGraph_iff, measureReal_def]
  exact congrArg ENNReal.toReal (markovChainLaw_measure_forall_le_notMem_eq
    measurableSet_orderGraph (fun p hp ↦ habs p (mem_orderGraph_iff.1 hp)) η t)

/-- Reverse order-absorption identity for a bivariate Markov chain whose kernel `M` absorbs
`{q : S × S | q.2 ≤ q.1}`: the probability of never satisfying `Y_j ≤ X_j` up to time `t` equals
the probability of `¬ Y_t ≤ X_t`. -/
theorem markovChainLaw_absorbing_swap_orderGraph_real {S : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [Preorder S] [OrderClosedTopology S]
    {M : Kernel (S × S) (S × S)} [IsMarkovKernel M]
    (habs : ∀ p : S × S, p.2 ≤ p.1 → M p {q : S × S | q.2 ≤ q.1} = 1)
    (η : Measure (S × S)) [IsFiniteMeasure η] (t : ℕ) :
    (TauCeti.Probability.markovChainLaw η M).real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} =
      (TauCeti.Probability.markovChainLaw η M).real {ω | ¬(ω t).2 ≤ (ω t).1} := by
  have hswap_eq : {q : S × S | q.2 ≤ q.1} = Prod.swap ⁻¹' orderGraph S := by
    ext q; simp [mem_orderGraph_iff]
  have hG_swap : MeasurableSet {q : S × S | q.2 ≤ q.1} :=
    hswap_eq ▸ measurable_swap measurableSet_orderGraph
  simp only [measureReal_def]
  exact congrArg ENNReal.toReal
    (markovChainLaw_measure_forall_le_notMem_eq hG_swap habs η t)

end CouplingChainProperties

section SymmetrizedKernel

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [PartialOrder S] [OrderClosedTopology S]

/-- On a partially ordered Polish Borel space `S` with an order-closed topology, any monotone
Markov kernel `P : Kernel S S` admits a symmetrized bivariate Markov coupling kernel `M_sym` on
`S × S` for which both `orderGraph S` (`p.1 ≤ p.2`) and `{q | q.2 ≤ q.1}` (`p.2 ≤ p.1`) are
absorbing. -/
theorem exists_symm_absorbing_coupling_kernel (P : Kernel S S) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) :
    ∃ M_sym : Kernel (S × S) (S × S), IsMarkovKernel M_sym ∧
      (∀ p : S × S, TauCeti.IsCoupling (M_sym p) (P p.1) (P p.2)) ∧
      (∀ p : S × S, p.1 ≤ p.2 → M_sym p (orderGraph S) = 1) ∧
      (∀ p : S × S, p.2 ≤ p.1 → M_sym p {q : S × S | q.2 ≤ q.1} = 1) := by
  classical
  obtain ⟨M, hM_markov, hM_cpl, hM_abs⟩ := exists_markovKernel_isCoupling_absorbing_orderGraph P hP
  have hdiag_meas : Measurable (fun z : S ↦ (z, z)) := measurable_id.prodMk measurable_id
  let K_diag : Kernel (S × S) (S × S) := (P.comap Prod.fst measurable_fst).map (fun z ↦ (z, z))
  let K_rev : Kernel (S × S) (S × S) := (M.comap Prod.swap measurable_swap).map Prod.swap
  have _ : IsMarkovKernel K_diag := Kernel.IsMarkovKernel.map _ hdiag_meas
  have _ : IsMarkovKernel K_rev := Kernel.IsMarkovKernel.map _ measurable_swap
  have h_diag_set : MeasurableSet (Set.diagonal S) := isClosed_diagonal.measurableSet
  have h_ord_set : MeasurableSet (orderGraph S) := measurableSet_orderGraph
  let M_sym : Kernel (S × S) (S × S) :=
    Kernel.piecewise h_diag_set K_diag (Kernel.piecewise h_ord_set M K_rev)
  have hM_sym_markov : IsMarkovKernel M_sym := by dsimp only [M_sym]; infer_instance
  refine ⟨M_sym, hM_sym_markov, fun p ↦ ?_, fun p hle ↦ ?_, fun p hge ↦ ?_⟩
  · dsimp only [M_sym]
    rw [Kernel.piecewise_apply, Kernel.piecewise_apply]
    split_ifs with hp_diag hp_ord
    · rw [mem_diagonal_iff] at hp_diag
      simp only [K_diag, Kernel.map_apply _ hdiag_meas, Kernel.comap_apply, ← hp_diag]
      exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id,
        by rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id⟩
    · exact hM_cpl p
    · simp only [K_rev, Kernel.map_apply _ measurable_swap, Kernel.comap_apply]
      exact (hM_cpl p.swap).swap
  · dsimp only [M_sym]
    rw [Kernel.piecewise_apply, Kernel.piecewise_apply]
    split_ifs with hp_diag hp_ord
    · simp only [K_diag, Kernel.map_apply' _ hdiag_meas _ h_ord_set, Kernel.comap_apply']
      have hpre : (fun z : S ↦ (z, z)) ⁻¹' orderGraph S = Set.univ :=
        eq_univ_of_forall fun z ↦ mem_orderGraph_iff.2 le_rfl
      rw [hpre, measure_univ]
    · exact hM_abs p hle
    · exact (hp_ord (mem_orderGraph_iff.2 hle)).elim
  · dsimp only [M_sym]
    rw [Kernel.piecewise_apply, Kernel.piecewise_apply]
    have hswap_eq : {q : S × S | q.2 ≤ q.1} = Prod.swap ⁻¹' orderGraph S := by
      ext q; simp [mem_orderGraph_iff]
    have h_swap_set : MeasurableSet {q : S × S | q.2 ≤ q.1} :=
      hswap_eq ▸ measurable_swap h_ord_set
    split_ifs with hp_diag hp_ord
    · simp only [K_diag, Kernel.map_apply' _ hdiag_meas _ h_swap_set, Kernel.comap_apply']
      have hpre : (fun z : S ↦ (z, z)) ⁻¹' {q : S × S | q.2 ≤ q.1} = Set.univ :=
        eq_univ_of_forall fun z ↦ le_rfl
      rw [hpre, measure_univ]
    · exact (hp_diag (mem_diagonal_iff.2 (le_antisymm (mem_orderGraph_iff.1 hp_ord) hge))).elim
    · simp only [K_rev, Kernel.map_apply' _ measurable_swap _ h_swap_set, Kernel.comap_apply']
      have hpre_swap : Prod.swap ⁻¹' {q : S × S | q.2 ≤ q.1} = orderGraph S :=
        (orderGraph_def S).symm
      rw [hpre_swap]
      exact hM_abs p.swap hge

/-- Given any initial coupling `η` of probability measures `μ` and `ν` on a partially ordered
Polish Borel space `S` and a monotone Markov kernel `P`, there exists a joint Markov chain law `Q`
on `ℕ → S × S` whose coordinate processes have laws `markovChainLaw μ P` and `markovChainLaw ν P`,
whose time-`t` laws couple `((P ^ t) ∘ₘ μ, (P ^ t) ∘ₘ ν)`, and which satisfies the absorption
identity in both directions. -/
theorem exists_symm_absorbing_coupled_markovChainLaw (P : Kernel S S) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) {η : Measure (S × S)} {μ ν : Measure S}
    [IsProbabilityMeasure μ] (hη : TauCeti.IsCoupling η μ ν) :
    ∃ Q : Measure (ℕ → S × S), IsProbabilityMeasure Q ∧
      Q.map (fun ω t ↦ (ω t).1) = TauCeti.Probability.markovChainLaw μ P ∧
      Q.map (fun ω t ↦ (ω t).2) = TauCeti.Probability.markovChainLaw ν P ∧
      (∀ t : ℕ, TauCeti.IsCoupling (Q.map fun ω ↦ ω t)
        ((P ^ t : Kernel S S) ∘ₘ μ) ((P ^ t : Kernel S S) ∘ₘ ν)) ∧
      (∀ t : ℕ, Q.real {ω | ∀ j ≤ t, ¬(ω j).1 ≤ (ω j).2} = Q.real {ω | ¬(ω t).1 ≤ (ω t).2}) ∧
      (∀ t : ℕ, Q.real {ω | ∀ j ≤ t, ¬(ω j).2 ≤ (ω j).1} = Q.real {ω | ¬(ω t).2 ≤ (ω t).1}) := by
  obtain ⟨M_sym, _, hM_cpl, habs_le, habs_ge⟩ := exists_symm_absorbing_coupling_kernel P hP
  let _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
  refine ⟨TauCeti.Probability.markovChainLaw η M_sym, inferInstance,
    markovChainLaw_couplingKernel_map_fst hM_cpl hη,
    markovChainLaw_couplingKernel_map_snd hM_cpl hη,
    isCoupling_markovChainLaw_couplingKernel_eval hM_cpl hη,
    markovChainLaw_absorbing_orderGraph_real habs_le η,
    markovChainLaw_absorbing_swap_orderGraph_real habs_ge η⟩

end SymmetrizedKernel

end AbsorbingCouplingKernel

/-! ### Ordered Deficit, Ordered Ergodicity Coefficient, and Appendix Lemmas -/

section ErgodicityCoefficientAndDeficit

section GeneralDefinitions

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- The **ordered deficit** `g(μ, ν) := μ(S) - α_O(μ, ν)` of `μ` relative to `ν`. -/
def orderedDeficit (μ ν : Measure S) : ℝ :=
  μ.real Set.univ - orderedAffinity μ ν

theorem orderedDeficit_def (μ ν : Measure S) :
    orderedDeficit μ ν = μ.real Set.univ - orderedAffinity μ ν := by rfl

@[simp]
theorem orderedDeficit_self (μ : Measure S) [IsFiniteMeasure μ] :
    orderedDeficit μ μ = 0 := by
  rw [orderedDeficit_def, orderedAffinity_self, sub_self]

@[simp]
theorem orderedDeficit_zero_left (ν : Measure S) :
    orderedDeficit (0 : Measure S) ν = 0 := by
  simp [orderedDeficit_def]

/-- `orderedDeficit μ ν` is nonnegative whenever `μ` is finite. -/
theorem orderedDeficit_nonneg (μ ν : Measure S) [IsFiniteMeasure μ] :
    0 ≤ orderedDeficit μ ν :=
  sub_nonneg.2 (orderedAffinity_le_left μ ν)

/-- `orderedDeficit μ ν ≤ μ.real Set.univ` whenever `μ` is finite. -/
theorem orderedDeficit_le_measureReal_univ (μ ν : Measure S) [IsFiniteMeasure μ] :
    orderedDeficit μ ν ≤ μ.real Set.univ := by
  rw [orderedDeficit_def]
  linarith [orderedAffinity_nonneg μ ν]

/-- For a probability measure `μ`, `orderedDeficit μ ν = 1 - orderedAffinity μ ν`. -/
theorem orderedDeficit_probMeasure (μ ν : Measure S) [IsProbabilityMeasure μ] :
    orderedDeficit μ ν = 1 - orderedAffinity μ ν := by
  rw [orderedDeficit_def, probReal_univ]

/-- Positive homogeneity of `orderedDeficit` for `c ≥ 0` and finite measure `μ`. -/
theorem orderedDeficit_smul (μ ν : Measure S) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    orderedDeficit (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * orderedDeficit μ ν := by
  rw [orderedDeficit_def, orderedAffinity_smul μ ν hc, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, orderedDeficit_def]
  ring

/-- The **ordered ergodicity coefficient** `σ(P) := inf_{(x, y) ∈ S × S} α_O(P_x, P_y)` of a
kernel `P : Kernel S S`. -/
def orderedErgodicityCoeff (P : Kernel S S) : ℝ :=
  sInf (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2))

theorem orderedErgodicityCoeff_def (P : Kernel S S) :
    orderedErgodicityCoeff P =
      sInf (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2)) := by rfl

private lemma bddBelow_range_orderedAffinity_kernel (P : Kernel S S) [IsMarkovKernel P] :
    BddBelow (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact orderedAffinity_nonneg (P p.1) (P p.2)

/-- Pointwise lower bound `orderedErgodicityCoeff P ≤ orderedAffinity (P x) (P y)` for any Markov
kernel `P` and states `x, y : S`. -/
theorem orderedErgodicityCoeff_le_orderedAffinity (P : Kernel S S) [IsMarkovKernel P] (x y : S) :
    orderedErgodicityCoeff P ≤ orderedAffinity (P x) (P y) :=
  csInf_le (bddBelow_range_orderedAffinity_kernel P) ⟨(x, y), rfl⟩

/-- `orderedErgodicityCoeff P` is nonnegative for any Markov kernel `P`. -/
theorem orderedErgodicityCoeff_nonneg (P : Kernel S S) [IsMarkovKernel P] :
    0 ≤ orderedErgodicityCoeff P := by
  rw [orderedErgodicityCoeff_def]
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    refine le_csInf ⟨orderedAffinity (P x₀) (P x₀), ⟨(x₀, x₀), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact orderedAffinity_nonneg (P p.1) (P p.2)
  · have hemp : (Set.range fun p : S × S ↦ orderedAffinity (P p.1) (P p.2)) = ∅ := by
      ext r; simp [not_nonempty_iff.1 hS]
    rw [hemp, Real.sInf_empty]

/-- On a nonempty state space `S`, `orderedErgodicityCoeff P ≤ 1` for any Markov kernel `P`. -/
theorem orderedErgodicityCoeff_le_one [Nonempty S] (P : Kernel S S) [IsMarkovKernel P] :
    orderedErgodicityCoeff P ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty S›
  exact (orderedErgodicityCoeff_le_orderedAffinity P x x).trans (orderedAffinity_le_one (P x) (P x))

end GeneralDefinitions

section EqualityOrderErgodicityCoeff

/-- Transporting `P : Kernel S S` to `EqualityOrder S` identifies `orderedErgodicityCoeff` with the
classical Markov–Dobrushin coefficient `inf_{(x, y)} affinity (P x) (P y)`. -/
theorem orderedErgodicityCoeff_equalityOrderKernel {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] :
    orderedErgodicityCoeff (equalityOrderKernel P) =
      sInf (Set.range fun p : S × S ↦ affinity (P p.1) (P p.2)) := by
  rw [orderedErgodicityCoeff_def]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(x.val, y.val), ?_⟩
    dsimp only
    rw [equalityOrderKernel_apply, equalityOrderKernel_apply, orderedAffinity_map_equalityOrder]
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(⟨x⟩, ⟨y⟩), ?_⟩
    dsimp only
    rw [equalityOrderKernel_apply, equalityOrderKernel_apply, orderedAffinity_map_equalityOrder]

end EqualityOrderErgodicityCoeff

section PolishErgodicityLemmas

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- For any Markov kernel `P` on a preordered Polish Borel space `S` with an order-closed topology
and any Borel probability measures `μ, ν` on `S`,
`orderedErgodicityCoeff P ≤ orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν)`. -/
theorem orderedErgodicityCoeff_le_comp_probMeasure (P : Kernel S S) [IsMarkovKernel P]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderedErgodicityCoeff P ≤ orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν) := by
  rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy (P ∘ₘ μ) (P ∘ₘ ν)]
  suffices upperSetDiscrepancy (P ∘ₘ μ) (P ∘ₘ ν) ≤ 1 - orderedErgodicityCoeff P by linarith
  rw [upperSetDiscrepancy_def]
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI, hUp, rfl⟩
  have hpoint : ∀ x y : S, (P x).real I - (P y).real I ≤ 1 - orderedErgodicityCoeff P :=
    fun x y ↦ by
      have h1 := measureReal_sub_le_upperSetDiscrepancy (μ := P x) (ν := P y) hI hUp
      have h2 := orderedAffinity_eq_one_sub_upperSetDiscrepancy (P x) (P y)
      have h3 := orderedErgodicityCoeff_le_orderedAffinity P x y
      linarith
  have hmeas_I : Measurable (fun z : S ↦ (P z).real I) :=
    (P.measurable_coe hI).ennreal_toReal
  have hint_fn : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ], Integrable (fun z ↦ (P z).real I) ρ :=
    fun ρ _ ↦ Integrable.of_bound hmeas_I.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := P z)]
      exact measureReal_mono (subset_univ I))
  have hbind_μ : (P ∘ₘ μ).real I = ∫ x, (P x).real I ∂μ :=
    Measure.bind_apply_real P.aemeasurable hI (.of_forall fun x ↦ measure_ne_top (P x) I)
  have hbind_ν : (P ∘ₘ ν).real I = ∫ y, (P y).real I ∂ν :=
    Measure.bind_apply_real P.aemeasurable hI (.of_forall fun y ↦ measure_ne_top (P y) I)
  have hstep_x : ∀ y : S, (P ∘ₘ μ).real I - (1 - orderedErgodicityCoeff P) ≤ (P y).real I :=
    fun y ↦ by
      have hint := integral_mono (hint_fn μ) (integrable_const ((P y).real I +
        (1 - orderedErgodicityCoeff P))) fun x ↦ by linarith [hpoint x y]
      rw [← hbind_μ, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
      linarith
  have hint_y := integral_mono (integrable_const ((P ∘ₘ μ).real I -
    (1 - orderedErgodicityCoeff P))) (hint_fn ν) hstep_x
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ← hbind_ν] at hint_y
  linarith

/-- On a nonempty preordered Polish Borel space `S` with an order-closed topology, the ordered
ergodicity coefficient `orderedErgodicityCoeff P` of any Markov kernel `P` equals the infimum of
`orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν)` over all pairs of Borel probability measures `(μ, ν)`. -/
theorem orderedErgodicityCoeff_eq_sInf_probMeasure [Nonempty S] (P : Kernel S S)
    [IsMarkovKernel P] :
    orderedErgodicityCoeff P =
      sInf (Set.range fun q : ProbabilityMeasure S × ProbabilityMeasure S ↦
        orderedAffinity (P ∘ₘ (q.1 : Measure S)) (P ∘ₘ (q.2 : Measure S))) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  set R := Set.range fun q : ProbabilityMeasure S × ProbabilityMeasure S ↦
    orderedAffinity (P ∘ₘ (q.1 : Measure S)) (P ∘ₘ (q.2 : Measure S))
  let p₀ : ProbabilityMeasure S := ⟨Measure.dirac x₀, inferInstance⟩
  have hR_ne : R.Nonempty := ⟨_, ⟨(p₀, p₀), rfl⟩⟩
  have hR_bdd : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact orderedAffinity_nonneg (P ∘ₘ (q.1 : Measure S)) (P ∘ₘ (q.2 : Measure S))
  apply le_antisymm
  · refine le_csInf hR_ne ?_
    rintro _ ⟨q, rfl⟩
    exact orderedErgodicityCoeff_le_comp_probMeasure P (q.1 : Measure S) (q.2 : Measure S)
  · rw [orderedErgodicityCoeff_def]
    refine le_csInf ⟨_, ⟨(x₀, x₀), rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    let qx : ProbabilityMeasure S := ⟨Measure.dirac x, inferInstance⟩
    let qy : ProbabilityMeasure S := ⟨Measure.dirac y, inferInstance⟩
    have hmem : orderedAffinity (P ∘ₘ (qx : Measure S)) (P ∘ₘ (qy : Measure S)) ∈ R :=
      ⟨(qx, qy), rfl⟩
    have hqx : P ∘ₘ (qx : Measure S) = P x := comp_dirac_eq P x
    have hqy : P ∘ₘ (qy : Measure S) = P y := comp_dirac_eq P y
    simpa only [hqx, hqy] using csInf_le hR_bdd hmem

/-- Residual submeasure deficit inequality: for a monotone Markov kernel `P` on a preordered Polish
Borel space `S` with an order-closed topology, finite measures `μ, ν`, and any ordered component
pair `(μ', ν')` for `(μ, ν)`,
`orderedDeficit (P ∘ₘ μ) (P ∘ₘ ν) ≤ orderedDeficit (P ∘ₘ (μ - μ')) (P ∘ₘ (ν - ν'))`. -/
theorem orderedDeficit_comp_le_sub {P : Kernel S S} [IsMarkovKernel P]
    (hP : IsStochasticallyMonotoneKernel P) {μ ν μ' ν' : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hpair : IsOrderedComponentPair μ ν μ' ν') :
    orderedDeficit (P ∘ₘ μ) (P ∘ₘ ν) ≤ orderedDeficit (P ∘ₘ (μ - μ')) (P ∘ₘ (ν - ν')) := by
  let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
  let _ : IsFiniteMeasure ν' := hpair.isFiniteMeasure_right
  let _ : IsFiniteMeasure (μ - μ') := isFiniteMeasure_of_le μ Measure.sub_le
  let _ : IsFiniteMeasure (ν - ν') := isFiniteMeasure_of_le ν Measure.sub_le
  obtain ⟨μ₁, ν₁, hmax⟩ := exists_isMaxOrderedComponentPair (P ∘ₘ (μ - μ')) (P ∘ₘ (ν - ν'))
  obtain ⟨hpair₁, hmass₁⟩ := isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 hmax
  let _ : IsFiniteMeasure μ₁ := hpair₁.isFiniteMeasure_left
  have hdecomp_μ : P ∘ₘ (μ - μ') + P ∘ₘ μ' = P ∘ₘ μ := by
    rw [← Measure.comp_add, Measure.sub_add_cancel_of_le hpair.le_left]
  have hdecomp_ν : P ∘ₘ (ν - ν') + P ∘ₘ ν' = P ∘ₘ ν := by
    rw [← Measure.comp_add, Measure.sub_add_cancel_of_le hpair.le_right]
  have hpair_star : IsOrderedComponentPair (P ∘ₘ μ) (P ∘ₘ ν) (μ₁ + P ∘ₘ μ') (ν₁ + P ∘ₘ ν') := by
    rw [← hdecomp_μ, ← hdecomp_ν]
    exact hpair₁.add
      (isOrderedComponentPair_self_of_isStochasticallyDominated
        (hP.comp_measure hpair.isStochasticallyDominated))
  have haff_le : orderedAffinity (P ∘ₘ (μ - μ')) (P ∘ₘ (ν - ν')) + (P ∘ₘ μ').real Set.univ ≤
      orderedAffinity (P ∘ₘ μ) (P ∘ₘ ν) := by
    rw [← hmass₁, ← measureReal_add_apply]
    exact le_orderedAffinity_of_isOrderedComponentPair hpair_star
  have hmass_decomp :
      (P ∘ₘ μ).real Set.univ = (P ∘ₘ (μ - μ')).real Set.univ + (P ∘ₘ μ').real Set.univ := by
    rw [← hdecomp_μ, measureReal_add_apply]
  rw [orderedDeficit_def, orderedDeficit_def]
  linarith

end PolishErgodicityLemmas

end ErgodicityCoefficientAndDeficit

/-! ### Non-Vacuity Sanity Check -/

section SanityChecks

/-- Concrete non-constant, non-identity monotone Markov kernel on `Bool` (`false ≤ true`) with
strictly interior ordered ergodicity coefficient `orderedErgodicityCoeff P = 1 / 2`. -/
theorem orderedErgodicityCoeff_bool_witness :
    ∃ P : Kernel Bool Bool, IsMarkovKernel P ∧ IsStochasticallyMonotoneKernel P ∧
      P false ≠ P true ∧ orderedErgodicityCoeff P = 1 / 2 := by
  let μf : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let μt : Measure Bool := Measure.dirac true
  have hprob_f : IsProbabilityMeasure μf := ⟨by
    simp only [μf, add_apply, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let P : Kernel Bool Bool := ⟨fun b ↦ if b then μt else μf, Measurable.of_discrete⟩
  have hmarkov : IsMarkovKernel P := ⟨fun b ↦ by cases b <;> dsimp [P] <;> infer_instance⟩
  have hdom_ft : IsStochasticallyDominated μf μt := by
    have h1 : μt = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by
      ext s _
      simp only [μt, add_apply, smul_apply, smul_eq_mul, ← add_mul, ENNReal.inv_two_add_inv_two,
        one_mul]
    rw [h1]
    exact ((isStochasticallyDominated_dirac_of_le (Bool.false_le true)).smul _).add
      ((IsStochasticallyDominated.refl _).smul _)
  have hmono : IsStochasticallyMonotoneKernel P := isStochasticallyMonotoneKernel_iff.2
    fun x y hxy ↦ by
      cases x <;> cases y
      · exact IsStochasticallyDominated.refl _
      · exact hdom_ft
      · exact absurd hxy (by decide)
      · exact IsStochasticallyDominated.refl _
  have hne : P false ≠ P true := by
    intro heq
    have h := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp [P, μf, μt] at h
  have htf : orderedAffinity μt μf = 1 / 2 := by
    apply le_antisymm
    · rw [orderedAffinity_eq_one_sub_upperSetDiscrepancy μt μf]
      have hUp : IsUpperSet ({true} : Set Bool) := fun x y hxy hx ↦ by
        cases x <;> cases y <;> revert hxy hx <;> decide
      have hle := measureReal_sub_le_upperSetDiscrepancy (μ := μt) (ν := μf)
        (measurableSet_singleton true) hUp
      have h1 : μt.real {true} = 1 := by simp [μt, measureReal_def]
      have h2 : μf.real {true} = 1 / 2 := by simp [μf, measureReal_def]
      linarith
    · have hpair : IsOrderedComponentPair μt μf ((2⁻¹ : ℝ≥0∞) • Measure.dirac true)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
        refine isOrderedComponentPair_iff.2
          ⟨Measure.le_iff.2 fun s _ ↦ ?_, Measure.le_iff.2 fun s _ ↦ ?_,
            IsStochasticallyDominated.refl _⟩
        · have hhalf : (2⁻¹ : ℝ≥0∞) ≤ 1 := by norm_num
          simpa only [μt, smul_apply, smul_eq_mul] using
            mul_le_of_le_one_left' (a := Measure.dirac true s) hhalf
        · simp only [μf, add_apply]; exact le_add_self
      have hle := le_orderedAffinity_of_isOrderedComponentPair hpair
      have hm : ((2⁻¹ : ℝ≥0∞) • Measure.dirac true).real Set.univ = 1 / 2 := by
        simp [measureReal_def]
      linarith
  refine ⟨P, hmarkov, hmono, hne, le_antisymm ?_ ?_⟩
  · simpa [P, htf] using orderedErgodicityCoeff_le_orderedAffinity P true false
  · rw [orderedErgodicityCoeff_def]
    refine le_csInf ⟨_, ⟨(false, false), rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    cases x <;> cases y <;> dsimp [P]
    · rw [orderedAffinity_self, probReal_univ]; norm_num
    · rw [(orderedAffinity_eq_one_iff μf μt).2 hdom_ft]; norm_num
    · rw [htf]
    · rw [orderedAffinity_self, probReal_univ]; norm_num

end SanityChecks

end Papers.arxiv_2410_00472
