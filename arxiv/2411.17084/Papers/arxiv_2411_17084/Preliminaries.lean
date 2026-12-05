module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Invariance
public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.PseudoMinorization
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.MeasurableSpace.Selection
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Stability
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Preliminaries and Measurable Optimal Coupling Selection for Adaptive MCMC

This module formalizes the foundational definitions, probability-scale total variation and bounded
Wasserstein metrics, discrete-time adaptive Markov chain Monte Carlo trajectory laws, finite
freezing plans, and measurable optimal-coupling selection from Austin Brown and Jeffrey S.
Rosenthal, *Upper and lower bounds on the subgeometric convergence of adaptive Markov chain Monte
Carlo* (`arXiv:2411.17084`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.probTVDist`, `Papers.arxiv_2411_17084.boundedWassersteinDist`:
  probability-scale total variation (`MeasureTheory.tvDist μ ν / 2` under `[MeasurableEq X]`) and
  bounded Wasserstein distance (`min (dist x y) 1`), with Strassen's tail lower bound.
* `Papers.arxiv_2411_17084.kernelAt`, `Papers.arxiv_2411_17084.AdaptationPlan`,
  `Papers.arxiv_2411_17084.constAdaptationPlan`, `Papers.arxiv_2411_17084.adaptiveStepKernel`,
  `Papers.arxiv_2411_17084.adaptiveLaw`, `Papers.arxiv_2411_17084.paramCoord`,
  `Papers.arxiv_2411_17084.stateCoord`, `Papers.arxiv_2411_17084.adaptiveMarginal`,
  `Papers.arxiv_2411_17084.frozenAdaptationPlan`: Ionescu–Tulcea trajectory laws, one-step
  conditional integral identities, and finite-horizon frozen adaptation plans.
* `Papers.arxiv_2411_17084.exists_measurable_optimalCoupling_probabilityMeasure`,
  `Papers.arxiv_2411_17084.prop_measurable_selection`,
  `Papers.arxiv_2411_17084.exists_optimalTVCouplingKernel`: measurable selection of optimal
  couplings on Polish Borel spaces and joint optimal TV coupling kernels.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, `\label{section:prelim}`
  (lines 132–174), lines 338–342, lines 638–640 & 708–712, and Appendix
  `\label{prop:measurable_selection}` (lines 1400–1429): `probTVDist`, `boundedWassersteinDist`,
  `strassen_coupling_tail_lower_bound`, `AdaptationPlan`, `adaptiveLaw`, `adaptiveMarginal`,
  `frozenAdaptationPlan`, `exists_measurable_optimalCoupling_probabilityMeasure`,
  `prop_measurable_selection`, `exists_optimalTVCouplingKernel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

/-! ### Measurable Selection of Optimal Couplings -/

section MeasurableSelection

private lemma isClosed_setOf_exists_mem_isCoupling
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {C : Set (ProbabilityMeasure (X × X))} (hC : IsClosed C) :
    IsClosed {q : ProbabilityMeasure X × ProbabilityMeasure X |
      ∃ π ∈ C, TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure} := by
  refine IsSeqClosed.isClosed fun qs q hqs hq ↦ ?_
  choose πs hπsC hπscoup using hqs
  have hμlim : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have hνlim : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  have hμt : IsTightMeasureSet (range fun n ↦ ((qs n).1).toMeasure) :=
    TauCeti.isTightMeasureSet_range_of_tendsto hμlim
  have hνt : IsTightMeasureSet (range fun n ↦ ((qs n).2).toMeasure) :=
    TauCeti.isTightMeasureSet_range_of_tendsto hνlim
  obtain ⟨l', π, hne, _, hconv, hπcoup⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet
      ⟨univ, univ_mem, hμt.subset (by rintro - ⟨n, -, rfl⟩; exact mem_range_self n)⟩
      ⟨univ, univ_mem, hνt.subset (by rintro - ⟨n, -, rfl⟩; exact mem_range_self n)⟩
      hμlim hνlim (Eventually.of_forall hπscoup)
  have := hne
  exact ⟨π, hC.mem_of_tendsto hconv (Eventually.of_forall hπsC), hπcoup⟩

private def restrictedTransportCost {X : Type*} [MeasurableSpace X]
    (c : X × X → ℝ≥0∞) (C : Set (ProbabilityMeasure (X × X)))
    (q : ProbabilityMeasure X × ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨅ (π : ProbabilityMeasure (X × X))
    (_ : π ∈ C ∧ TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure),
    ∫⁻ z, c z ∂π.toMeasure

private lemma restrictedTransportCost_le {X : Type*} [MeasurableSpace X]
    {c : X × X → ℝ≥0∞} {C : Set (ProbabilityMeasure (X × X))}
    {q : ProbabilityMeasure X × ProbabilityMeasure X}
    {π : ProbabilityMeasure (X × X)} (hπC : π ∈ C)
    (hπc : TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure) :
    restrictedTransportCost c C q ≤ ∫⁻ z, c z ∂π.toMeasure :=
  iInf₂_le π ⟨hπC, hπc⟩

private lemma le_restrictedTransportCost {X : Type*} [MeasurableSpace X]
    {c : X × X → ℝ≥0∞} {C : Set (ProbabilityMeasure (X × X))}
    {q : ProbabilityMeasure X × ProbabilityMeasure X} {a : ℝ≥0∞}
    (h : ∀ π : ProbabilityMeasure (X × X),
      π ∈ C → TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure →
        a ≤ ∫⁻ z, c z ∂π.toMeasure) :
    a ≤ restrictedTransportCost c C q :=
  le_iInf₂ fun π ⟨hπC, hπc⟩ ↦ h π hπC hπc

private lemma lowerSemicontinuous_restrictedTransportCost
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {C : Set (ProbabilityMeasure (X × X))} (hC : IsClosed C) :
    LowerSemicontinuous (restrictedTransportCost c C) := by
  let _ : PseudoMetricSpace (X × X) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × X)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ IsSeqClosed.isClosed ?_
  intro qs q hqs hq
  rcases eq_or_ne a ⊤ with rfl | hatop
  · simp
  · have hex : ∀ n, ∃ π : ProbabilityMeasure (X × X),
        π ∈ C ∧ TauCeti.IsCoupling π.toMeasure (qs n).1.toMeasure (qs n).2.toMeasure ∧
          ∫⁻ z, c z ∂π.toMeasure ≤ a := by
      intro n
      have hlt_top : restrictedTransportCost c C (qs n) < ⊤ :=
        lt_of_le_of_lt (hqs n) hatop.lt_top
      have hK_ne : (C ∩ {π : ProbabilityMeasure (X × X) |
          TauCeti.IsCoupling π.toMeasure (qs n).1.toMeasure (qs n).2.toMeasure}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have htop : restrictedTransportCost c C (qs n) = ⊤ :=
          eq_top_iff.2 (le_restrictedTransportCost fun π hπC hπc ↦
            False.elim (Set.notMem_empty π (hemp ▸ ⟨hπC, hπc⟩)))
        exact hlt_top.ne htop
      have hK_comp : IsCompact (C ∩ {π : ProbabilityMeasure (X × X) |
          TauCeti.IsCoupling π.toMeasure (qs n).1.toMeasure (qs n).2.toMeasure}) :=
        (TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace (qs n).1 (qs n).2).inter_left hC
      obtain ⟨π, ⟨hπC, hπc⟩, hmin⟩ := TauCeti.exists_isMinOn_lintegral hK_ne hK_comp hc
      refine ⟨π, hπC, hπc, ?_⟩
      have hval : ∫⁻ z, c z ∂π.toMeasure ≤ restrictedTransportCost c C (qs n) :=
        le_restrictedTransportCost fun σ hσC hσc ↦ isMinOn_iff.mp hmin σ ⟨hσC, hσc⟩
      exact hval.trans (hqs n)
    choose πs hπsC hπscoup hπsle using hex
    have hμlim : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have hνlim : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    have hμt : IsTightMeasureSet (range fun n ↦ ((qs n).1).toMeasure) :=
      TauCeti.isTightMeasureSet_range_of_tendsto hμlim
    have hνt : IsTightMeasureSet (range fun n ↦ ((qs n).2).toMeasure) :=
      TauCeti.isTightMeasureSet_range_of_tendsto hνlim
    obtain ⟨l', π, hne, _, hconv, hπcoup⟩ :=
      TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet
        ⟨univ, univ_mem, hμt.subset (by rintro - ⟨n, -, rfl⟩; exact mem_range_self n)⟩
        ⟨univ, univ_mem, hνt.subset (by rintro - ⟨n, -, rfl⟩; exact mem_range_self n)⟩
        hμlim hνlim (Eventually.of_forall hπscoup)
    have := hne
    have hπC : π ∈ C := hC.mem_of_tendsto hconv (Eventually.of_forall hπsC)
    have hπle : ∫⁻ z, c z ∂π.toMeasure ≤ a :=
      (TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure hc a).mem_of_tendsto
        hconv (Eventually.of_forall hπsle)
    exact (restrictedTransportCost_le hπC hπcoup).trans hπle

/-- **Measurable optimal-coupling selector on Polish Borel spaces**: for any lower semicontinuous
extended-nonnegative cost `c : X × X → ℝ≥0∞` on a Polish Borel space `X`, there exists a Borel
(Giry) measurable map
`sel : ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure (X × X)` selecting an
optimal coupling `TauCeti.IsOptimalCoupling c (sel q).toMeasure q.1.toMeasure q.2.toMeasure` for
every pair of probability measures `q`. -/
theorem exists_measurable_optimalCoupling_probabilityMeasure
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    ∃ sel : ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure (X × X),
      Measurable sel ∧
        ∀ q, TauCeti.IsOptimalCoupling c (sel q).toMeasure q.1.toMeasure q.2.toMeasure := by
  let Z₀ := ProbabilityMeasure X × ProbabilityMeasure X
  let F : Z₀ → ℝ≥0∞ := fun q ↦ TauCeti.transportCost c q.1.toMeasure q.2.toMeasure
  have hF_meas : Measurable F := (TauCeti.lowerSemicontinuous_transportCost hc).measurable
  let M : Z₀ → Set (ProbabilityMeasure (X × X)) :=
    fun q ↦ {π | TauCeti.IsOptimalCoupling c π.toMeasure q.1.toMeasure q.2.toMeasure}
  have hclosed : ∀ q : Z₀, IsClosed (M q) := fun q ↦
    (TauCeti.isCompact_setOfPred_isOptimalCoupling
      isTightMeasureSet_singleton isTightMeasureSet_singleton hc).isClosed
  have hne : ∀ q : Z₀, (M q).Nonempty := fun q ↦ by
    obtain ⟨π, hπ⟩ := TauCeti.exists_coupling_isOptimalCoupling q.1 q.2 hc
    exact ⟨π.1, hπ⟩
  have hM_closed : ∀ C : Set (ProbabilityMeasure (X × X)), IsClosed C →
      MeasurableSet {q : Z₀ | (M q ∩ C).Nonempty} := by
    intro C hC
    let E_C : Set Z₀ :=
      {q | ∃ π ∈ C, TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}
    let F_C : Z₀ → ℝ≥0∞ := restrictedTransportCost c C
    have hEC_meas : MeasurableSet E_C := (isClosed_setOf_exists_mem_isCoupling hC).measurableSet
    have hFC_meas : Measurable F_C :=
      (lowerSemicontinuous_restrictedTransportCost hc hC).measurable
    have heq : {q : Z₀ | (M q ∩ C).Nonempty} = E_C ∩ {q : Z₀ | F_C q ≤ F q} := by
      ext q
      constructor
      · rintro ⟨π, hπM, hπC⟩
        exact ⟨⟨π, hπC, hπM.toIsCoupling⟩,
          (restrictedTransportCost_le hπC hπM.toIsCoupling).trans_eq hπM.lintegral_eq⟩
      · rintro ⟨⟨π₀, hπ₀C, hπ₀c⟩, hle⟩
        rcases eq_or_ne (F q) ⊤ with hFtop | _
        · refine ⟨π₀, ⟨hπ₀c, ?_⟩, hπ₀C⟩
          have hge : F q ≤ ∫⁻ z, c z ∂π₀.toMeasure :=
            TauCeti.transportCost_le_lintegral hπ₀c c
          rw [hFtop] at hge
          exact (eq_top_iff.mpr hge).trans hFtop.symm
        · let _ : PseudoMetricSpace (X × X) :=
            TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × X)
          have hK_ne : (C ∩ {π : ProbabilityMeasure (X × X) |
              TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}).Nonempty :=
            ⟨π₀, hπ₀C, hπ₀c⟩
          have hK_comp : IsCompact (C ∩ {π : ProbabilityMeasure (X × X) |
              TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}) :=
            (TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace q.1 q.2).inter_left hC
          obtain ⟨π, ⟨hπC, hπc⟩, hmin⟩ := TauCeti.exists_isMinOn_lintegral hK_ne hK_comp hc
          have hπ_eq_FC : ∫⁻ z, c z ∂π.toMeasure = F_C q :=
            le_antisymm
              (le_restrictedTransportCost fun σ hσC hσc ↦ isMinOn_iff.mp hmin σ ⟨hσC, hσc⟩)
              (restrictedTransportCost_le hπC hπc)
          exact ⟨π, ⟨hπc, le_antisymm (hπ_eq_FC.trans_le hle)
            (TauCeti.transportCost_le_lintegral hπc c)⟩, hπC⟩
    rw [heq]
    exact hEC_meas.inter (measurableSet_le hFC_meas hF_meas)
  have hM_open : ∀ U : Set (ProbabilityMeasure (X × X)), IsOpen U →
      MeasurableSet {q : Z₀ | (M q ∩ U).Nonempty} := by
    intro U hU
    let _ : PseudoMetricSpace (ProbabilityMeasure (X × X)) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (X × X))
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    have hUeq : {q : Z₀ | (M q ∩ U).Nonempty} = ⋃ n, {q : Z₀ | (M q ∩ C n).Nonempty} := by
      ext q
      simp only [Set.mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion, hCU]
    rw [hUeq]
    exact MeasurableSet.iUnion fun n ↦ hM_closed (C n) (hCc n)
  exact TauCeti.exists_measurable_forall_mem hclosed hne hM_open

/-- **Measurable selection of optimal couplings for parameterized probability laws** (Appendix
supporting proposition): for a Polish Borel space `X`, measurable space `Y` (in particular any
Polish Borel parameter space), a measurable map `K : X × Y → ProbabilityMeasure X`, and a lower
semicontinuous nonnegative real cost `c : X × X → ℝ`, there exists a Borel measurable map
`ξStar : (X × Y) × (X × Y) → ProbabilityMeasure (X × X)` such that for every `p, p' : X × Y`,
`ξStar (p, p')` is an optimal coupling of `K p` and `K p'` attaining the Kantorovich transport cost
of `fun z ↦ ENNReal.ofReal (c z)` (and of `c` in `ℝ` whenever `c` is integrable under the optimal
plan). -/
theorem prop_measurable_selection
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    {K : X × Y → ProbabilityMeasure X} (hK : Measurable K)
    {c : X × X → ℝ} (hc_lsc : LowerSemicontinuous c) (hc_nonneg : ∀ z, 0 ≤ c z) :
    ∃ ξStar : (X × Y) × (X × Y) → ProbabilityMeasure (X × X),
      Measurable ξStar ∧
        ∀ p p' : X × Y,
          TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z))
            (ξStar (p, p')).toMeasure (K p).toMeasure (K p').toMeasure ∧
          (Integrable c (ξStar (p, p')).toMeasure →
            ∀ ξ : Measure (X × X),
              TauCeti.IsCoupling ξ (K p).toMeasure (K p').toMeasure →
              Integrable c ξ →
              ∫ z, c z ∂(ξStar (p, p')).toMeasure ≤ ∫ z, c z ∂ξ) := by
  have hc_enn : LowerSemicontinuous (fun z : X × X ↦ ENNReal.ofReal (c z)) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc_lsc
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  obtain ⟨sel, hsel_meas, hsel_opt⟩ := exists_measurable_optimalCoupling_probabilityMeasure hc_enn
  let ψ : (X × Y) × (X × Y) → ProbabilityMeasure X × ProbabilityMeasure X :=
    fun q ↦ (K q.1, K q.2)
  have hψ : Measurable ψ := (hK.comp measurable_fst).prodMk (hK.comp measurable_snd)
  refine ⟨fun q ↦ sel (ψ q), hsel_meas.comp hψ, fun p p' ↦ ⟨hsel_opt (K p, K p'), ?_⟩⟩
  intro hint_opt ξ hξ hint_ξ
  have hle_enn := (hsel_opt (K p, K p')).lintegral_le hξ
  rw [← ofReal_integral_eq_lintegral_ofReal hint_opt (ae_of_all _ hc_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hint_ξ (ae_of_all _ hc_nonneg)] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hc_nonneg)).mp hle_enn

/-- Off-diagonal `{0, 1}` Hamming cost `(diagonal X)ᶜ.indicator 1 : X × X → ℝ≥0∞`. -/
def hammingCost (X : Type*) : X × X → ℝ≥0∞ :=
  (diagonal X)ᶜ.indicator 1

/-- Unfolding formula for `hammingCost`. -/
theorem hammingCost_def (X : Type*) :
    hammingCost X = (diagonal X)ᶜ.indicator (1 : X × X → ℝ≥0∞) := rfl

@[simp, grind =]
theorem hammingCost_apply_eq {X : Type*} (x : X) : hammingCost X (x, x) = 0 := by
  simp [hammingCost]

@[simp, grind =]
theorem hammingCost_apply_of_ne {X : Type*} {x y : X} (h : x ≠ y) :
    hammingCost X (x, y) = 1 := by
  simp [hammingCost, h]

/-- On any `T2Space`, `hammingCost X` is lower semicontinuous because `(diagonal X)ᶜ` is open. -/
theorem lowerSemicontinuous_hammingCost (X : Type*) [TopologicalSpace X] [T2Space X] :
    LowerSemicontinuous (hammingCost X) := by
  have hopen : IsOpen (diagonal X)ᶜ := isClosed_diagonal.isOpen_compl
  exact hopen.lowerSemicontinuous_indicator zero_le_one

/-- Integrating `hammingCost X` against any measure `ξ` on `X × X` yields the off-diagonal mass
`ξ {p | p.1 ≠ p.2}`. -/
theorem lintegral_hammingCost {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (ξ : Measure (X × X)) :
    ∫⁻ z, hammingCost X z ∂ξ = ξ {p : X × X | p.1 ≠ p.2} := by
  have hset : (diagonal X)ᶜ = {p : X × X | p.1 ≠ p.2} := by ext ⟨x, y⟩; simp
  rw [hammingCost, lintegral_indicator_one measurableSet_diagonal.compl, hset]

/-- Transport cost of `hammingCost X` between two probability measures equals half the extended
total variation distance `etvDist μ ν`. -/
theorem two_mul_transportCost_hammingCost {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * TauCeti.transportCost (hammingCost X) μ ν = MeasureTheory.etvDist μ ν := by
  refine le_antisymm ?_ ?_
  · have hdob := ProbabilityTheory.isCoupling_dobrushinCoupling (μ := μ) (ν := ν) (by simp)
    calc 2 * TauCeti.transportCost (hammingCost X) μ ν
        ≤ 2 * ∫⁻ z, hammingCost X z ∂ProbabilityTheory.dobrushinCoupling μ ν := by
          gcongr
          exact TauCeti.transportCost_le_lintegral hdob _
      _ = 2 * ProbabilityTheory.dobrushinCoupling μ ν (diagonal X)ᶜ := by
          rw [lintegral_hammingCost]; rfl
      _ = MeasureTheory.etvDist μ ν :=
          ProbabilityTheory.two_mul_dobrushinCoupling_compl_diagonal (by simp)
  · have hhalf : MeasureTheory.etvDist μ ν / 2 ≤ TauCeti.transportCost (hammingCost X) μ ν := by
      refine TauCeti.le_transportCost fun ξ hξ ↦ ?_
      rw [lintegral_hammingCost, ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero)
        (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact ProbabilityTheory.etvDist_le_two_mul_measure_compl_diagonal hξ
    calc MeasureTheory.etvDist μ ν
        = 2 * (MeasureTheory.etvDist μ ν / 2) := by
          rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ ≤ 2 * TauCeti.transportCost (hammingCost X) μ ν := by gcongr

/-- **Joint optimal total-variation coupling kernel**: for any Polish Borel state space `X`,
arbitrary measurable parameter space `Y`, and Markov family `P : Kernel (Y × X) X`, there exists a
Markov kernel `K : Kernel ((Y × Y) × (X × X)) (X × X)` such that for every `γ, γ' : Y` and
`x, x' : X`, `K ((γ, γ'), (x, x'))` is a maximal coupling of `P (γ, x)` and `P (γ', x')`. -/
theorem exists_optimalTVCouplingKernel
    {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] :
    ∃ K : Kernel ((Y × Y) × (X × X)) (X × X),
      IsMarkovKernel K ∧
        ∀ (γ γ' : Y) (x x' : X),
          TauCeti.IsCoupling (K ((γ, γ'), (x, x'))) (P (γ, x)) (P (γ', x')) ∧
          2 * (K ((γ, γ'), (x, x'))).real {p : X × X | p.1 ≠ p.2} =
            MeasureTheory.tvDist (P (γ, x)) (P (γ', x')) ∧
          2 * K ((γ, γ'), (x, x')) {p : X × X | p.1 ≠ p.2} =
            MeasureTheory.etvDist (P (γ, x)) (P (γ', x')) := by
  obtain ⟨sel, hsel_meas, hsel_opt⟩ :=
    exists_measurable_optimalCoupling_probabilityMeasure (lowerSemicontinuous_hammingCost X)
  let rowPM : Y × X → ProbabilityMeasure X := fun p ↦ ⟨P p, inferInstance⟩
  have hrow_meas : Measurable rowPM := P.measurable.subtype_mk
  let pairMap : (Y × Y) × (X × X) → ProbabilityMeasure X × ProbabilityMeasure X :=
    fun w ↦ (rowPM (w.1.1, w.2.1), rowPM (w.1.2, w.2.2))
  have hpair_meas : Measurable pairMap :=
    (hrow_meas.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (hrow_meas.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  let K : Kernel ((Y × Y) × (X × X)) (X × X) :=
    { toFun := fun w ↦ (sel (pairMap w)).toMeasure
      measurable' := (hsel_meas.comp hpair_meas).subtype_val }
  refine ⟨K, ⟨fun w ↦ (sel (pairMap w)).2⟩, fun γ γ' x x' ↦ ?_⟩
  have hopt := hsel_opt (rowPM (γ, x), rowPM (γ', x'))
  have hetv : 2 * K ((γ, γ'), (x, x')) {p : X × X | p.1 ≠ p.2} =
      MeasureTheory.etvDist (P (γ, x)) (P (γ', x')) := by
    change 2 * (sel (rowPM (γ, x), rowPM (γ', x'))).toMeasure {p : X × X | p.1 ≠ p.2} = _
    rw [← lintegral_hammingCost, hopt.lintegral_eq]
    exact two_mul_transportCost_hammingCost (P (γ, x)) (P (γ', x'))
  have htv : 2 * (K ((γ, γ'), (x, x'))).real {p : X × X | p.1 ≠ p.2} =
      MeasureTheory.tvDist (P (γ, x)) (P (γ', x')) := by
    have htr := congrArg ENNReal.toReal hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist] at htr
  exact ⟨hopt.toIsCoupling, htv, hetv⟩

end MeasurableSelection

/-! ### 2. Probability-Scale Total Variation & Bounded Wasserstein Distances -/

section Distances

/-- **Probability-scale total variation distance** (`‖μ - ν‖_TV` in the normalization of eq. (137)–
(138)): the infimum of the off-diagonal probability `ξ.real {p | p.1 ≠ p.2}` over all couplings
`ξ` of `μ` and `ν` (`TauCeti.IsCoupling ξ μ ν`). -/
def probTVDist {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | p.1 ≠ p.2}) ''
    {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν})

/-- Unfolding formula for `probTVDist`. -/
theorem probTVDist_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    probTVDist μ ν =
      sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | p.1 ≠ p.2}) ''
        {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) := rfl

private lemma bddBelow_probTVDist_image {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    BddBelow ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | p.1 ≠ p.2}) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩

@[simp]
theorem probTVDist_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ probTVDist μ ν :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_nonneg

/-- **Coupling upper bound for `probTVDist`**: any coupling `ξ` of `μ` and `ν` satisfies
`probTVDist μ ν ≤ ξ.real {p | p.1 ≠ p.2}`. -/
theorem probTVDist_le_of_isCoupling {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × X)} {μ ν : Measure X} (hξ : TauCeti.IsCoupling ξ μ ν) :
    probTVDist μ ν ≤ ξ.real {p : X × X | p.1 ≠ p.2} :=
  csInf_le (bddBelow_probTVDist_image μ ν) ⟨ξ, hξ, rfl⟩

/-- Greatest-lower-bound criterion for `probTVDist` when at least one coupling exists. -/
theorem le_probTVDist_of_forall_isCoupling {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hex : ∃ ξ, TauCeti.IsCoupling ξ μ ν) {c : ℝ}
    (hc : ∀ ξ, TauCeti.IsCoupling ξ μ ν → c ≤ ξ.real {p : X × X | p.1 ≠ p.2}) :
    c ≤ probTVDist μ ν := by
  obtain ⟨ξ₀, hξ₀⟩ := hex
  refine le_csInf ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hc ξ hξ

/-- Symmetry of `probTVDist` when `X` has measurable diagonal. -/
theorem probTVDist_comm {X : Type*} [MeasurableSpace X] [MeasurableEq X] (μ ν : Measure X) :
    probTVDist μ ν = probTVDist ν μ := by
  have hset : Prod.swap ⁻¹' {p : X × X | p.1 ≠ p.2} = {p : X × X | p.1 ≠ p.2} := by
    ext ⟨x, y⟩; simp [ne_comm]
  have hmeas_ne : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
    have hdiag : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
    rw [hdiag]; exact measurableSet_diagonal.compl
  have himg : ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | p.1 ≠ p.2}) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) =
      ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | p.1 ≠ p.2}) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ ν μ}) := by
    ext r
    constructor <;> (
      rintro ⟨ξ, hξ, rfl⟩
      refine ⟨ξ.map Prod.swap, hξ.swap, ?_⟩
      change (ξ.map Prod.swap).real {p : X × X | p.1 ≠ p.2} = ξ.real {p : X × X | p.1 ≠ p.2}
      rw [map_measureReal_apply measurable_swap hmeas_ne, hset])
  rw [probTVDist, probTVDist, himg]

/-- `probTVDist μ μ = 0` when `X` has measurable diagonal. -/
@[simp]
theorem probTVDist_self {X : Type*} [MeasurableSpace X] [MeasurableEq X] (μ : Measure X) :
    probTVDist μ μ = 0 := by
  refine le_antisymm ?_ (probTVDist_nonneg μ μ)
  refine (probTVDist_le_of_isCoupling μ.isCoupling_diagonalCoupling).trans_eq ?_
  have hset : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
  rw [measureReal_def, hset, μ.diagonalCoupling_apply measurableSet_diagonal.compl]
  simp

/-- For probability measures `μ` and `ν`, `probTVDist μ ν ≤ 1`. -/
theorem probTVDist_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTVDist μ ν ≤ 1 := by
  refine (probTVDist_le_of_isCoupling (TauCeti.isCoupling_prod μ ν)).trans ?_
  calc (μ.prod ν).real {p : X × X | p.1 ≠ p.2}
      ≤ (μ.prod ν).real univ := measureReal_mono (subset_univ _)
    _ = 1 := probReal_univ

/-- **Exact bridge to `MeasureTheory.tvDist / 2`**: on any measurable space with measurable
diagonal, `probTVDist μ ν = MeasureTheory.tvDist μ ν / 2` for probability measures `μ, ν`. -/
theorem probTVDist_eq_tvDist_div_two {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTVDist μ ν = MeasureTheory.tvDist μ ν / 2 := by
  have hset : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
  refine le_antisymm ?_ ?_
  · have hdob := ProbabilityTheory.isCoupling_dobrushinCoupling (μ := μ) (ν := ν) (by simp)
    have hle := probTVDist_le_of_isCoupling hdob
    have heq := ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal
      (μ := μ) (ν := ν) (by simp)
    rw [hset] at hle
    linarith
  · refine le_probTVDist_of_forall_isCoupling ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
      fun ξ hξ ↦ ?_
    rw [hset]
    exact ProbabilityTheory.tvDist_div_two_le_measureReal_compl_diagonal hξ

/-- **Triangle inequality for `probTVDist`** on probability measures over a measurable space with
measurable diagonal. -/
theorem probTVDist_triangle {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ η ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] :
    probTVDist μ ν ≤ probTVDist μ η + probTVDist η ν := by
  rw [probTVDist_eq_tvDist_div_two, probTVDist_eq_tvDist_div_two, probTVDist_eq_tvDist_div_two]
  have htri : MeasureTheory.etvDist μ ν ≤
      MeasureTheory.etvDist μ η + MeasureTheory.etvDist η ν := by
    simp only [etvDist_eq_etvDist_toSignedMeasure]
    exact VectorMeasure.etvDist_triangle μ.toSignedMeasure η.toSignedMeasure ν.toSignedMeasure
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨etvDist_ne_top μ η, etvDist_ne_top η ν⟩) htri
  rw [ENNReal.toReal_add (etvDist_ne_top μ η) (etvDist_ne_top η ν),
    ← tvDist, ← tvDist, ← tvDist] at htr
  linarith

/-- **Event discrepancy lower bound**: for any probability measures `μ, ν` and measurable event `A`,
`|μ.real A - ν.real A| ≤ probTVDist μ ν` (requiring no measurable-diagonal assumption!). -/
theorem abs_measureReal_sub_le_probTVDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ probTVDist μ ν := by
  refine le_probTVDist_of_forall_isCoupling ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩ fun ξ hξ ↦ ?_
  have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
  have h1 : μ A ≤ ν A + ξ {p : X × X | p.1 ≠ p.2} := by
    refine (ProbabilityTheory.measure_le_add_measure_prod_compl hξ hA).trans
      (add_le_add_right (measure_mono ?_) _)
    rintro ⟨x, y⟩ ⟨hxA, hyAc⟩
    intro hxy
    exact hyAc (hxy ▸ hxA)
  have h2 : ν A ≤ μ A + ξ {p : X × X | p.1 ≠ p.2} := by
    have h2' := ProbabilityTheory.measure_le_add_measure_prod_compl hξ.swap hA
    refine h2'.trans (add_le_add_right ?_ _)
    calc (ξ.map Prod.swap) (A ×ˢ Aᶜ)
        = ξ (Aᶜ ×ˢ A) := by
          rw [Measure.map_apply measurable_swap (hA.prod hA.compl)]
          congr 1; ext ⟨x, y⟩; simp
      _ ≤ ξ {p : X × X | p.1 ≠ p.2} := by
          refine measure_mono ?_
          rintro ⟨x, y⟩ ⟨hxAc, hyA⟩ hxy
          exact hxAc (hxy.symm ▸ hyA)
  have hr1 : μ.real A ≤ ν.real A + ξ.real {p : X × X | p.1 ≠ p.2} := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, measure_ne_top ξ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top ν A) (measure_ne_top ξ _),
      ← measureReal_def, ← measureReal_def, ← measureReal_def] at htr
  have hr2 : ν.real A ≤ μ.real A + ξ.real {p : X × X | p.1 ≠ p.2} := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top ξ _⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top ξ _),
      ← measureReal_def, ← measureReal_def, ← measureReal_def] at htr
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- One-sided event discrepancy bound `μ.real A - ν.real A ≤ probTVDist μ ν` for measurable `A`. -/
theorem measureReal_sub_le_probTVDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ probTVDist μ ν :=
  (le_abs_self _).trans (abs_measureReal_sub_le_probTVDist μ ν hA)

/-- **`[0, 1]`-valued test-function upper bound for `probTVDist`**: if every measurable function
`φ : X → ℝ` taking values in `[0, 1]` satisfies `|∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ c`, then
`probTVDist μ ν ≤ c` (on `[MeasurableEq X]`). -/
theorem probTVDist_le_of_forall_integral_Icc {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ}
    (hφ : ∀ φ : X → ℝ, Measurable φ → (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ c) :
    probTVDist μ ν ≤ c := by
  have hc0 : 0 ≤ c := by
    have h0 := hφ (fun _ ↦ 0) measurable_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    simpa using h0
  rw [probTVDist_eq_tvDist_div_two]
  refine (ProbabilityTheory.tvDist_div_two_le_iff (by simp) hc0).mpr fun A hA ↦ ?_
  let φ : X → ℝ := A.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hA
  have hφ_Icc : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [φ, hx]
  have hbound := hφ φ hφ_meas hφ_Icc
  rwa [integral_indicator_one hA, integral_indicator_one hA] at hbound

/-- Reverse `[0, 1]`-valued test-function inequality: for any measurable `φ : X → ℝ` with values in
`[0, 1]`, `|∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ probTVDist μ ν`. -/
theorem abs_integral_sub_le_probTVDist_of_Icc {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_Icc : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ probTVDist μ ν := by
  refine le_probTVDist_of_forall_isCoupling ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩ fun ξ hξ ↦ ?_
  have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
  have hint_μ : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_Icc x).1]; exact (hφ_Icc x).2)
  have hint_ν : Integrable φ ν :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_Icc x).1]; exact (hφ_Icc x).2)
  have hdiff : ∫ x, φ x ∂μ - ∫ x, φ x ∂ν = ∫ p, (φ p.1 - φ p.2) ∂ξ := by
    rw [← hξ.integral_comp_fst hint_μ.aestronglyMeasurable,
      ← hξ.integral_comp_snd hint_ν.aestronglyMeasurable,
      ← integral_sub (hξ.integrable_comp_fst hint_μ) (hξ.integrable_comp_snd hint_ν)]
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  let indNe : X × X → ℝ := {p : X × X | p.1 ≠ p.2}.indicator 1
  have hpoint : ∀ p : X × X, ‖φ p.1 - φ p.2‖ ≤ indNe p := fun ⟨x, y⟩ ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [indNe]
    · have hmem : (x, y) ∈ {p : X × X | p.1 ≠ p.2} := hxy
      rw [show indNe (x, y) = 1 from indicator_of_mem hmem 1, Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [(hφ_Icc x).2, (hφ_Icc y).1],
        by linarith [(hφ_Icc y).2, (hφ_Icc x).1]⟩
  have hle_lint : ENNReal.ofReal (∫ p, ‖φ p.1 - φ p.2‖ ∂ξ) ≤
      ENNReal.ofReal (ξ.real {p : X × X | p.1 ≠ p.2}) := by
    have hint_norm : Integrable (fun p : X × X ↦ ‖φ p.1 - φ p.2‖) ξ :=
      ((hξ.integrable_comp_fst hint_μ).sub (hξ.integrable_comp_snd hint_ν)).norm
    rw [ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _),
      ofReal_measureReal]
    calc ∫⁻ p, ENNReal.ofReal ‖φ p.1 - φ p.2‖ ∂ξ
        ≤ ∫⁻ p, ENNReal.ofReal (indNe p) ∂ξ :=
          lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hpoint p)
      _ = ∫⁻ p, ({p : X × X | p.1 ≠ p.2}).indicator (1 : X × X → ℝ≥0∞) p ∂ξ := by
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p.1 ≠ p.2 <;> simp [indNe, hp]
      _ ≤ ξ {p : X × X | p.1 ≠ p.2} := by
          have hsub := subset_toMeasurable ξ {p : X × X | p.1 ≠ p.2}
          calc ∫⁻ p, ({p : X × X | p.1 ≠ p.2}).indicator (1 : X × X → ℝ≥0∞) p ∂ξ
              ≤ ∫⁻ p, (toMeasurable ξ {p : X × X | p.1 ≠ p.2}).indicator 1 p ∂ξ :=
                lintegral_mono fun p ↦
                  indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) p
            _ = ξ (toMeasurable ξ {p : X × X | p.1 ≠ p.2}) :=
                lintegral_indicator_one (measurableSet_toMeasurable _ _)
            _ = ξ {p : X × X | p.1 ≠ p.2} := measure_toMeasurable _
  exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hle_lint

/-- Joint Giry measurability of `probTVDist` on `ProbabilityMeasure X × ProbabilityMeasure X` over a
Polish Borel space `X`. -/
theorem measurable_probTVDist_probabilityMeasure
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      probTVDist q.1.toMeasure q.2.toMeasure) := by
  have heq : (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      probTVDist q.1.toMeasure q.2.toMeasure) =
      fun q ↦ (TauCeti.transportCost (hammingCost X) q.1.toMeasure q.2.toMeasure).toReal := by
    ext q
    rw [probTVDist_eq_tvDist_div_two, tvDist, ← two_mul_transportCost_hammingCost,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    ring
  rw [heq]
  exact (TauCeti.lowerSemicontinuous_transportCost
    (lowerSemicontinuous_hammingCost X)).measurable.ennreal_toReal

/-- Measurability of `w ↦ probTVDist (κ₁ w) (κ₂ w)` for Markov kernels `κ₁, κ₂ : Kernel W X` into a
Polish Borel space `X`. -/
theorem measurable_probTVDist_kernel
    {W X : Type*} [MeasurableSpace W]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (κ₁ κ₂ : Kernel W X) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable (fun w : W ↦ probTVDist (κ₁ w) (κ₂ w)) := by
  let f : W → ProbabilityMeasure X × ProbabilityMeasure X :=
    fun w ↦ (⟨κ₁ w, inferInstance⟩, ⟨κ₂ w, inferInstance⟩)
  have hf : Measurable f := κ₁.measurable.subtype_mk.prodMk κ₂.measurable.subtype_mk
  exact measurable_probTVDist_probabilityMeasure.comp hf

/-- **Convexity / mixture bound for `probTVDist`** on a Polish Borel state space `X`: for any
probability measure `μ` on `W` and Markov kernels `κ₁, κ₂ : Kernel W X`,
`probTVDist (κ₁ ∘ₘ μ) (κ₂ ∘ₘ μ) ≤ ∫ w, probTVDist (κ₁ w) (κ₂ w) ∂μ`. -/
theorem probTVDist_comp_le_integral
    {W X : Type*} [MeasurableSpace W]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (κ₁ κ₂ : Kernel W X) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (μ : Measure W) [IsProbabilityMeasure μ] :
    probTVDist (κ₁ ∘ₘ μ) (κ₂ ∘ₘ μ) ≤ ∫ w, probTVDist (κ₁ w) (κ₂ w) ∂μ := by
  obtain ⟨sel, hsel_meas, hsel_opt⟩ :=
    exists_measurable_optimalCoupling_probabilityMeasure (lowerSemicontinuous_hammingCost X)
  let pairW : W → ProbabilityMeasure X × ProbabilityMeasure X :=
    fun w ↦ (⟨κ₁ w, inferInstance⟩, ⟨κ₂ w, inferInstance⟩)
  have hpair_meas : Measurable pairW := κ₁.measurable.subtype_mk.prodMk κ₂.measurable.subtype_mk
  let K : Kernel W (X × X) :=
    { toFun := fun w ↦ (sel (pairW w)).toMeasure
      measurable' := (hsel_meas.comp hpair_meas).subtype_val }
  have hK_markov : IsMarkovKernel K := ⟨fun w ↦ (sel (pairW w)).2⟩
  have hK_coup : ∀ w : W, TauCeti.IsCoupling (K w) (κ₁ w) (κ₂ w) :=
    fun w ↦ (hsel_opt (pairW w)).toIsCoupling
  have hmix_coup : TauCeti.IsCoupling (K ∘ₘ μ) (κ₁ ∘ₘ μ) (κ₂ ∘ₘ μ) := by
    refine ⟨?_, ?_⟩ <;> ext A hA
    · rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) K.aemeasurable,
        Measure.bind_apply hA κ₁.aemeasurable]
      exact lintegral_congr fun w ↦ by rw [← Measure.fst_apply hA, (hK_coup w).fst_eq]
    · rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) K.aemeasurable,
        Measure.bind_apply hA κ₂.aemeasurable]
      exact lintegral_congr fun w ↦ by rw [← Measure.snd_apply hA, (hK_coup w).snd_eq]
  refine (probTVDist_le_of_isCoupling hmix_coup).trans_eq ?_
  have hset : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
  have hmeas_ne : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    hset ▸ measurableSet_diagonal.compl
  rw [measureReal_def, Measure.bind_apply hmeas_ne K.aemeasurable]
  have hrow_eq : ∀ w : W, K w {p : X × X | p.1 ≠ p.2} =
      ENNReal.ofReal (probTVDist (κ₁ w) (κ₂ w)) := fun w ↦ by
    have hopt := hsel_opt (pairW w)
    have hetv : 2 * K w {p : X × X | p.1 ≠ p.2} = MeasureTheory.etvDist (κ₁ w) (κ₂ w) := by
      change 2 * (sel (pairW w)).toMeasure {p : X × X | p.1 ≠ p.2} = _
      rw [← lintegral_hammingCost, hopt.lintegral_eq]
      exact two_mul_transportCost_hammingCost (κ₁ w) (κ₂ w)
    have htr := congrArg ENNReal.toReal hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist] at htr
    have hp : probTVDist (κ₁ w) (κ₂ w) = (K w).real {p : X × X | p.1 ≠ p.2} := by
      rw [probTVDist_eq_tvDist_div_two]; linarith
    rw [hp, ofReal_measureReal]
  simp_rw [hrow_eq]
  have hint : Integrable (fun w ↦ probTVDist (κ₁ w) (κ₂ w)) μ :=
    Integrable.of_bound (measurable_probTVDist_kernel κ₁ κ₂).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (probTVDist_nonneg _ _)]
        exact probTVDist_le_one _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ probTVDist_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ probTVDist_nonneg _ _)]

/-- **Mixture bound against a fixed probability measure**: if `π` is a probability measure on Polish
Borel `X` and `κ : Kernel W X` is a Markov kernel, then
`probTVDist (κ ∘ₘ μ) π ≤ ∫ w, probTVDist (κ w) π ∂μ` for every probability measure `μ` on `W`. -/
theorem probTVDist_comp_le_integral_const
    {W X : Type*} [MeasurableSpace W]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (κ : Kernel W X) [IsMarkovKernel κ]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (π : Measure X) [IsProbabilityMeasure π] :
    probTVDist (κ ∘ₘ μ) π ≤ ∫ w, probTVDist (κ w) π ∂μ := by
  have hconst : Kernel.const W π ∘ₘ μ = π := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]; simp
  simpa [hconst] using probTVDist_comp_le_integral κ (Kernel.const W π) μ

/-- **Bounded Wasserstein distance** (`W_{d ∧ 1}(μ, ν)`): the infimum over all couplings `ξ` of
`μ` and `ν` of `∫ p, min (dist p.1 p.2) 1 ∂ξ`. -/
def boundedWassersteinDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sInf ((fun ξ : Measure (X × X) ↦ ∫ p, min (dist p.1 p.2) 1 ∂ξ) ''
    {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν})

/-- Unfolding formula for `boundedWassersteinDist`. -/
theorem boundedWassersteinDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    boundedWassersteinDist μ ν =
      sInf ((fun ξ : Measure (X × X) ↦ ∫ p, min (dist p.1 p.2) 1 ∂ξ) ''
        {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) := rfl

private lemma bddBelow_boundedWassersteinDist_image {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) :
    BddBelow ((fun ξ : Measure (X × X) ↦ ∫ p, min (dist p.1 p.2) 1 ∂ξ) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact integral_nonneg fun _ ↦ le_min dist_nonneg zero_le_one⟩

@[simp]
theorem boundedWassersteinDist_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    0 ≤ boundedWassersteinDist μ ν :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ integral_nonneg fun _ ↦ le_min dist_nonneg zero_le_one

/-- Coupling upper bound for `boundedWassersteinDist`. -/
theorem boundedWassersteinDist_le_of_isCoupling {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ξ : Measure (X × X)} {μ ν : Measure X}
    (hξ : TauCeti.IsCoupling ξ μ ν) :
    boundedWassersteinDist μ ν ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ :=
  csInf_le (bddBelow_boundedWassersteinDist_image μ ν) ⟨ξ, hξ, rfl⟩

/-- Greatest-lower-bound criterion for `boundedWassersteinDist` when at least one coupling exists.
-/
theorem le_boundedWassersteinDist_of_forall_isCoupling {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} (hex : ∃ ξ, TauCeti.IsCoupling ξ μ ν) {c : ℝ}
    (hc : ∀ ξ, TauCeti.IsCoupling ξ μ ν → c ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ) :
    c ≤ boundedWassersteinDist μ ν := by
  obtain ⟨ξ₀, hξ₀⟩ := hex
  refine le_csInf ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hc ξ hξ

/-- Symmetry of `boundedWassersteinDist` when `OpensMeasurableSpace (X × X)` holds. -/
theorem boundedWassersteinDist_comm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (X × X)] (μ ν : Measure X) :
    boundedWassersteinDist μ ν = boundedWassersteinDist ν μ := by
  have hcost_meas : Measurable (fun p : X × X ↦ min (dist p.1 p.2) 1) :=
    (continuous_dist.min continuous_const).measurable
  have himg : ((fun ξ : Measure (X × X) ↦ ∫ p, min (dist p.1 p.2) 1 ∂ξ) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) =
      ((fun ξ : Measure (X × X) ↦ ∫ p, min (dist p.1 p.2) 1 ∂ξ) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ ν μ}) := by
    ext r
    constructor <;> (
      rintro ⟨ξ, hξ, rfl⟩
      refine ⟨ξ.map Prod.swap, hξ.swap, ?_⟩
      change ∫ p, min (dist p.1 p.2) 1 ∂(ξ.map Prod.swap) = ∫ p, min (dist p.1 p.2) 1 ∂ξ
      rw [integral_map measurable_swap.aemeasurable hcost_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ by simp [dist_comm]))
  rw [boundedWassersteinDist, boundedWassersteinDist, himg]

/-- `boundedWassersteinDist μ μ = 0` when `OpensMeasurableSpace (X × X)` holds. -/
@[simp]
theorem boundedWassersteinDist_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (X × X)] (μ : Measure X) :
    boundedWassersteinDist μ μ = 0 := by
  refine le_antisymm ?_ (boundedWassersteinDist_nonneg μ μ)
  have hcost_meas : Measurable (fun p : X × X ↦ min (dist p.1 p.2) 1) :=
    (continuous_dist.min continuous_const).measurable
  refine (boundedWassersteinDist_le_of_isCoupling μ.isCoupling_diagonalCoupling).trans_eq ?_
  rw [← μ.measurePreserving_diagonal.map_eq,
    integral_map (measurable_id'.prodMk measurable_id').aemeasurable
      hcost_meas.aestronglyMeasurable]
  simp

/-- **Domination of `boundedWassersteinDist` by `probTVDist`**: since `min (dist x y) 1 ≤ 1` off the
diagonal and vanishes on the diagonal, `boundedWassersteinDist μ ν ≤ probTVDist μ ν`. -/
theorem boundedWassersteinDist_le_probTVDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] [OpensMeasurableSpace (X × X)]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedWassersteinDist μ ν ≤ probTVDist μ ν := by
  refine le_probTVDist_of_forall_isCoupling ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩ fun ξ hξ ↦ ?_
  have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
  refine (boundedWassersteinDist_le_of_isCoupling hξ).trans ?_
  have hcost_meas : Measurable (fun p : X × X ↦ min (dist p.1 p.2) 1) :=
    (continuous_dist.min continuous_const).measurable
  have hint_cost : Integrable (fun p : X × X ↦ min (dist p.1 p.2) 1) ξ :=
    Integrable.of_bound hcost_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _)
  have hmeas_ne : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
    have hdiag : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
    rw [hdiag]; exact measurableSet_diagonal.compl
  have hint_ind : Integrable ({p : X × X | p.1 ≠ p.2}.indicator (1 : X × X → ℝ)) ξ :=
    (integrable_const (1 : ℝ)).indicator hmeas_ne
  calc ∫ p, min (dist p.1 p.2) 1 ∂ξ
      ≤ ∫ p, {p : X × X | p.1 ≠ p.2}.indicator (1 : X × X → ℝ) p ∂ξ := by
        refine integral_mono hint_cost hint_ind fun ⟨x, y⟩ ↦ ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · have hmem : (x, y) ∈ {p : X × X | p.1 ≠ p.2} := hxy
          rw [indicator_of_mem hmem]
          exact min_le_right _ _
    _ = ξ.real {p : X × X | p.1 ≠ p.2} := integral_indicator_one hmeas_ne

/-- **Markov tail lower bound for a single coupling**: for `δ ≤ 1` and any finite measure `ξ` on
`X × X` with measurable opens, `δ * ξ.real {p | δ < dist p.1 p.2} ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ`.
-/
theorem mul_measureReal_tail_le_integral_min_dist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace (X × X)]
    (ξ : Measure (X × X)) [IsFiniteMeasure ξ] {δ : ℝ} (hδ1 : δ ≤ 1) :
    δ * ξ.real {p : X × X | δ < dist p.1 p.2} ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ := by
  have hcost_meas : Measurable (fun p : X × X ↦ min (dist p.1 p.2) 1) :=
    (continuous_dist.min continuous_const).measurable
  have hint_cost : Integrable (fun p : X × X ↦ min (dist p.1 p.2) 1) ξ :=
    Integrable.of_bound hcost_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _)
  let S : Set (X × X) := {p : X × X | δ < dist p.1 p.2}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_dist).measurableSet
  have hint_ind : Integrable (S.indicator fun _ ↦ δ) ξ := (integrable_const δ).indicator hS_meas
  calc δ * ξ.real S
      = ∫ p, S.indicator (fun _ ↦ δ) p ∂ξ := by
        rw [integral_indicator_const δ hS_meas, smul_eq_mul, mul_comm]
    _ ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ := by
        refine integral_mono hint_ind hint_cost fun p ↦ ?_
        by_cases hp : p ∈ S
        · simp only [S, mem_ofPred_eq] at hp
          rw [indicator_of_mem hp]
          exact le_min hp.le hδ1
        · rw [indicator_of_notMem hp]
          exact le_min dist_nonneg zero_le_one

/-- **Coupling-infimum tail lower bound for `boundedWassersteinDist`**: for probability measures
`μ, ν` and `0 ≤ δ ≤ 1`, `δ` times the infimum over couplings `ξ` of `ξ.real {p | δ < dist p.1 p.2}`
is bounded above by `boundedWassersteinDist μ ν`. -/
theorem boundedWassersteinDist_ge_mul_sInf_tail {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace (X × X)]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ * sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) ≤
      boundedWassersteinDist μ ν := by
  have hbdd : BddBelow ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
      {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ ν}) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩
  refine le_boundedWassersteinDist_of_forall_isCoupling ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
    fun ξ hξ ↦ ?_
  have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
  calc δ * sInf ((fun σ : Measure (X × X) ↦ σ.real {p : X × X | δ < dist p.1 p.2}) ''
        {σ : Measure (X × X) | TauCeti.IsCoupling σ μ ν})
      ≤ δ * ξ.real {p : X × X | δ < dist p.1 p.2} := by
        gcongr
        exact csInf_le hbdd ⟨ξ, hξ, rfl⟩
    _ ≤ ∫ p, min (dist p.1 p.2) 1 ∂ξ := mul_measureReal_tail_le_integral_min_dist ξ hδ1

/-- **Strassen's elementary coupling tail lower bound**: for any coupling `ξ` of a probability
measure `μ` and a measure `π` on a Borel pseudometric space `X`, any measurable set `T : Set X`,
and any `δ : ℝ`,
`π.real T - μ.real {y : X | Metric.infDist y T ≤ δ} ≤ ξ.real {p : X × X | δ < dist p.1 p.2}`. -/
theorem strassen_coupling_tail_lower_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ξ : Measure (X × X)} {μ π : Measure X} [IsProbabilityMeasure μ]
    (hξ : TauCeti.IsCoupling ξ μ π)
    {T : Set X} (hT : MeasurableSet T) (δ : ℝ) :
    π.real T - μ.real {y : X | Metric.infDist y T ≤ δ} ≤
      ξ.real {p : X × X | δ < dist p.1 p.2} := by
  have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
  let Tδ : Set X := {y : X | Metric.infDist y T ≤ δ}
  have hTδ_meas : MeasurableSet Tδ :=
    (isClosed_le (Metric.continuous_infDist_pt T) continuous_const).measurableSet
  have hcov : (univ : Set X) ×ˢ T ⊆
      {p : X × X | δ < dist p.1 p.2} ∪ (Tδ ×ˢ (univ : Set X)) := by
    rintro ⟨y, x⟩ ⟨-, hxT⟩
    rcases lt_or_ge δ (dist y x) with hgt | hle
    · exact Or.inl hgt
    · exact Or.inr ⟨(Metric.infDist_le_dist_of_mem hxT).trans hle, mem_univ x⟩
  have hmeas_bound : π T ≤ ξ {p : X × X | δ < dist p.1 p.2} + μ Tδ := by
    calc π T = ξ (univ ×ˢ T) := (hξ.measure_univ_prod hT).symm
      _ ≤ ξ ({p : X × X | δ < dist p.1 p.2} ∪ (Tδ ×ˢ univ)) := measure_mono hcov
      _ ≤ ξ {p : X × X | δ < dist p.1 p.2} + ξ (Tδ ×ˢ univ) := measure_union_le _ _
      _ = ξ {p : X × X | δ < dist p.1 p.2} + μ Tδ := by rw [hξ.measure_prod_univ hTδ_meas]
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ξ _, measure_ne_top μ Tδ⟩) hmeas_bound
  rw [ENNReal.toReal_add (measure_ne_top ξ _) (measure_ne_top μ Tδ),
    ← measureReal_def, ← measureReal_def, ← measureReal_def] at htr
  linarith

/-- Infimum form of Strassen's coupling tail lower bound for probability measures `μ, π` on a
Borel pseudometric space `X`, measurable `T : Set X`, and `δ : ℝ`. -/
theorem strassen_sInf_coupling_tail_lower_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ π : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    {T : Set X} (hT : MeasurableSet T) (δ : ℝ) :
    π.real T - μ.real {y : X | Metric.infDist y T ≤ δ} ≤
      sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
        {ξ : Measure (X × X) | TauCeti.IsCoupling ξ μ π}) := by
  refine le_csInf ⟨_, ⟨μ.prod π, TauCeti.isCoupling_prod μ π, rfl⟩⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact strassen_coupling_tail_lower_bound hξ hT δ

end Distances

/-! ### 3. Adaptive MCMC Process, One-Step Identities, and Frozen Adaptation Plans -/

section AdaptiveMCMC

/-- Slice kernel `P_γ : Kernel X X` extracted from `P : Kernel (Y × X) X` at fixed `γ : Y`. -/
def kernelAt {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (γ : Y) : Kernel X X :=
  P.comap (Prod.mk γ) measurable_prodMk_left

/-- Unfolding formula for `kernelAt`. -/
theorem kernelAt_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (γ : Y) :
    kernelAt P γ = P.comap (Prod.mk γ) measurable_prodMk_left := rfl

@[simp, grind =]
theorem kernelAt_apply {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (γ : Y) (x : X) : kernelAt P γ x = P (γ, x) := rfl

instance instIsMarkovKernelKernelAt {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (γ : Y) : IsMarkovKernel (kernelAt P γ) := by
  rw [kernelAt_def]; infer_instance

/-- **Adaptation plan** `Q ∈ S(X, Y)`: a sequence of history-dependent Markov kernels
`Q.kernel n : Kernel (Π _ : Finset.Iic n, Y × X) Y` updating `Γ_{n + 1}` given history. -/
structure AdaptationPlan (Y X : Type*) [MeasurableSpace Y] [MeasurableSpace X] where
  /-- Step-`n` adaptation kernel mapping `(Γ_s, X_s)_{0 ≤ s ≤ n}` to the law of `Γ_{n + 1}`. -/
  kernel : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y × X) Y
  /-- Every adaptation kernel is a Markov probability kernel. -/
  isMarkov : ∀ n, IsMarkovKernel (kernel n)

attribute [instance] AdaptationPlan.isMarkov

/-- Constant adaptation plan fixing the tuning parameter deterministically at `γ₀ : Y`. -/
def constAdaptationPlan {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (γ₀ : Y) : AdaptationPlan Y X where
  kernel n := Kernel.const (Π _ : Finset.Iic n, Y × X) (Measure.dirac γ₀)
  isMarkov _ := inferInstance

@[simp, grind =]
theorem constAdaptationPlan_kernel_apply {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (γ₀ : Y) (n : ℕ) (h : Π _ : Finset.Iic n, Y × X) :
    (constAdaptationPlan (X := X) γ₀).kernel n h = Measure.dirac γ₀ := rfl

/-- History-to-current-state projection `(Γ_s, X_s)_{0 ≤ s ≤ n} ↦ X_n`. -/
def lastState {Y X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, Y × X) : X :=
  (h (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)).2

/-- Unfolding formula for `lastState`. -/
theorem lastState_def {Y X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, Y × X) :
    lastState n h = (h (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)).2 := rfl

@[fun_prop]
theorem measurable_lastState {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (n : ℕ) :
    Measurable (lastState (Y := Y) (X := X) n) :=
  (measurable_pi_apply (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)).snd

/-- **One-step joint transition kernel** of the adaptive MCMC process `(Γ_t, X_t)`: draws
`γ' ~ Q.kernel n h` and `x' ~ P (γ', X_n)` via composition-product `⊗ₖ`. -/
def adaptiveStepKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (Q : AdaptationPlan Y X) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Y × X) (Y × X) :=
  Q.kernel n ⊗ₖ P.comap (fun p : (Π _ : Finset.Iic n, Y × X) × Y ↦ (p.2, lastState n p.1))
    (measurable_snd.prodMk ((measurable_lastState n).comp measurable_fst))

/-- Unfolding formula for `adaptiveStepKernel`. -/
theorem adaptiveStepKernel_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (Q : AdaptationPlan Y X) (n : ℕ) :
    adaptiveStepKernel P Q n = Q.kernel n ⊗ₖ
      P.comap (fun p : (Π _ : Finset.Iic n, Y × X) × Y ↦ (p.2, lastState n p.1))
        (measurable_snd.prodMk ((measurable_lastState n).comp measurable_fst)) := rfl

instance instIsMarkovKernelAdaptiveStepKernel {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (n : ℕ) : IsMarkovKernel (adaptiveStepKernel P Q n) := by
  rw [adaptiveStepKernel_def]; infer_instance

/-- Iterated `lintegral` evaluation of `adaptiveStepKernel P Q n h`. -/
theorem lintegral_adaptiveStepKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (n : ℕ)
    (h : Π _ : Finset.Iic n, Y × X) {F : Y × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂adaptiveStepKernel P Q n h =
      ∫⁻ γ', (∫⁻ x', F (γ', x') ∂P (γ', lastState n h)) ∂Q.kernel n h := by
  rw [adaptiveStepKernel_def, Kernel.lintegral_compProd _ _ _ hF]; rfl

/-- **Canonical trajectory law** `adaptiveLaw P Q γ₀ x₀` on `ℕ → Y × X` via Ionescu–Tulcea. -/
def adaptiveLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) : Measure (ℕ → Y × X) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Y × X)
    (Measure.dirac (γ₀, x₀)) (adaptiveStepKernel P Q)

/-- Unfolding formula for `adaptiveLaw`. -/
theorem adaptiveLaw_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) : adaptiveLaw P Q γ₀ x₀ =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Y × X)
        (Measure.dirac (γ₀, x₀)) (adaptiveStepKernel P Q) := rfl

instance instIsProbabilityMeasureAdaptiveLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) :
    IsProbabilityMeasure (adaptiveLaw P Q γ₀ x₀) := by
  rw [adaptiveLaw_def]; infer_instance

/-- Tuning-parameter coordinate projection `Γ_t(ω) = (ω t).1`. -/
def paramCoord {Y X : Type*} (t : ℕ) (ω : ℕ → Y × X) : Y := (ω t).1

/-- State-space coordinate projection `X_t(ω) = (ω t).2`. -/
def stateCoord {Y X : Type*} (t : ℕ) (ω : ℕ → Y × X) : X := (ω t).2

@[simp, grind =]
theorem paramCoord_apply {Y X : Type*} (t : ℕ) (ω : ℕ → Y × X) : paramCoord t ω = (ω t).1 := rfl

@[simp, grind =]
theorem stateCoord_apply {Y X : Type*} (t : ℕ) (ω : ℕ → Y × X) : stateCoord t ω = (ω t).2 := rfl

@[fun_prop]
theorem measurable_paramCoord {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (t : ℕ) :
    Measurable (paramCoord (Y := Y) (X := X) t) := (measurable_pi_apply t).fst

@[fun_prop]
theorem measurable_stateCoord {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (t : ℕ) :
    Measurable (stateCoord (Y := Y) (X := X) t) := (measurable_pi_apply t).snd

@[simp]
theorem lastState_frestrictLe {Y X : Type*} (t : ℕ) (ω : ℕ → Y × X) :
    lastState t (frestrictLe t ω) = stateCoord t ω := rfl

/-- **Time-`t` state marginal** `adaptiveMarginal P Q γ₀ x₀ t` (`A_Q^{(t)}((γ₀, x₀), ·)`). -/
def adaptiveMarginal {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (t : ℕ) : Measure X :=
  (adaptiveLaw P Q γ₀ x₀).map (stateCoord t)

/-- Unfolding formula for `adaptiveMarginal`. -/
theorem adaptiveMarginal_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (t : ℕ) :
    adaptiveMarginal P Q γ₀ x₀ t = (adaptiveLaw P Q γ₀ x₀).map (stateCoord t) := rfl

/-- `adaptiveMarginal P Q γ₀ x₀ t` is a probability measure on `X` for every `t : ℕ`. -/
instance instIsProbabilityMeasureAdaptiveMarginal {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ) :
    IsProbabilityMeasure (adaptiveMarginal P Q γ₀ x₀ t) :=
  ⟨by rw [adaptiveMarginal_def, Measure.map_apply (measurable_stateCoord t) .univ]; simp⟩

/-- Prefix law of `adaptiveLaw P Q γ₀ x₀` through time `t` expressed via `partialTraj`. -/
theorem map_frestrictLe_adaptiveLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (t : ℕ) :
    (adaptiveLaw P Q γ₀ x₀).map (frestrictLe t) =
      ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Y × X) (adaptiveStepKernel P Q) 0 t
        ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Y × X)).symm (γ₀, x₀)) := by
  rw [adaptiveLaw_def, ProbabilityTheory.Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe t),
    ProbabilityTheory.Kernel.traj_map_frestrictLe,
    Measure.map_dirac' (MeasurableEquiv.measurable _),
    Measure.dirac_bind (Kernel.measurable _)]

/-- At time `t = 0`, `(Γ_0, X_0)` under `adaptiveLaw P Q γ₀ x₀` has law `Measure.dirac (γ₀, x₀)`. -/
@[simp]
theorem map_eval_zero_adaptiveLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) :
    (adaptiveLaw P Q γ₀ x₀).map (fun ω ↦ ω 0) = Measure.dirac (γ₀, x₀) := by
  let eval0 : (Π _ : Finset.Iic 0, Y × X) → Y × X :=
    fun h ↦ h (⟨0, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic 0)
  have heval0 : Measurable eval0 :=
    measurable_pi_apply (⟨0, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic 0)
  have hcomp : (fun ω : ℕ → Y × X ↦ ω 0) = eval0 ∘ frestrictLe 0 := rfl
  rw [hcomp, ← Measure.map_map heval0 (measurable_frestrictLe 0),
    map_frestrictLe_adaptiveLaw, ProbabilityTheory.Kernel.partialTraj_self,
    Kernel.id_apply, Measure.map_dirac' heval0]
  rfl

/-- At time `t = 0`, `adaptiveMarginal P Q γ₀ x₀ 0 = Measure.dirac x₀`. -/
@[simp]
theorem adaptiveMarginal_zero {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) :
    adaptiveMarginal P Q γ₀ x₀ 0 = Measure.dirac x₀ := by
  have heq : (stateCoord 0 : (ℕ → Y × X) → X) = Prod.snd ∘ (fun ω ↦ ω 0) := rfl
  rw [adaptiveMarginal_def, heq, ← Measure.map_map measurable_snd (measurable_pi_apply 0),
    map_eval_zero_adaptiveLaw, Measure.map_dirac' measurable_snd]

/-- **One-step joint `lintegral` identity** under `adaptiveLaw P Q γ₀ x₀` for any measurable
`F : (Π _ : Finset.Iic t, Y × X) × (Y × X) → ℝ≥0∞`. -/
theorem lintegral_frestrictLe_succ_adaptiveLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (t : ℕ)
    {F : (Π _ : Finset.Iic t, Y × X) × (Y × X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (frestrictLe t ω, ω (t + 1)) ∂adaptiveLaw P Q γ₀ x₀ =
      ∫⁻ ω, (∫⁻ z, F (frestrictLe t ω, z) ∂adaptiveStepKernel P Q t (frestrictLe t ω))
        ∂adaptiveLaw P Q γ₀ x₀ := by
  have hproj : Measurable (fun ω : ℕ → Y × X ↦ (frestrictLe t ω, ω (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hcp := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ Y × X) (μ₀ := Measure.dirac (γ₀, x₀)) (κ := adaptiveStepKernel P Q) (a := t)
  calc ∫⁻ ω, F (frestrictLe t ω, ω (t + 1)) ∂adaptiveLaw P Q γ₀ x₀
      = ∫⁻ p, F p ∂((adaptiveLaw P Q γ₀ x₀).map (fun ω ↦ (frestrictLe t ω, ω (t + 1)))) :=
        (lintegral_map hF hproj).symm
    _ = ∫⁻ p, F p ∂((adaptiveLaw P Q γ₀ x₀).map (frestrictLe t) ⊗ₘ adaptiveStepKernel P Q t) := by
        rw [adaptiveLaw_def, ← hcp]
    _ = ∫⁻ h, (∫⁻ z, F (h, z) ∂adaptiveStepKernel P Q t h)
          ∂((adaptiveLaw P Q γ₀ x₀).map (frestrictLe t)) :=
        Measure.lintegral_compProd hF
    _ = ∫⁻ ω, (∫⁻ z, F (frestrictLe t ω, z) ∂adaptiveStepKernel P Q t (frestrictLe t ω))
          ∂adaptiveLaw P Q γ₀ x₀ := by
        have hinner_meas : Measurable
            (fun h : Π _ : Finset.Iic t, Y × X ↦ ∫⁻ z, F (h, z) ∂adaptiveStepKernel P Q t h) := by
          fun_prop
        exact lintegral_map hinner_meas (measurable_frestrictLe t)

/-- **Key one-step state `lintegral` identity** (via `adaptiveStepKernel`). -/
theorem lintegral_stateCoord_succ_eq_stepKernel {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (stateCoord (t + 1) ω) ∂adaptiveLaw P Q γ₀ x₀ =
      ∫⁻ ω, (∫⁻ h_next, f h_next.2 ∂adaptiveStepKernel P Q t (frestrictLe t ω))
        ∂adaptiveLaw P Q γ₀ x₀ :=
  lintegral_frestrictLe_succ_adaptiveLaw P Q γ₀ x₀ t (hf.comp (measurable_snd.comp measurable_snd))

/-- **Key one-step state `lintegral` identity** (unfolded through `Q.kernel t` and `P`). -/
theorem lintegral_stateCoord_succ {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (t : ℕ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (stateCoord (t + 1) ω) ∂adaptiveLaw P Q γ₀ x₀ =
      ∫⁻ ω, (∫⁻ γ', (∫⁻ y, f y ∂P (γ', stateCoord t ω))
        ∂Q.kernel t (frestrictLe t ω)) ∂adaptiveLaw P Q γ₀ x₀ := by
  rw [lintegral_stateCoord_succ_eq_stepKernel P Q γ₀ x₀ t hf]
  exact lintegral_congr fun ω ↦
    lintegral_adaptiveStepKernel P Q t (frestrictLe t ω) (F := fun z : Y × X ↦ f z.2)
      (hf.comp measurable_snd)

/-- **One-step expectation / drift upper bound** under `adaptiveLaw P Q γ₀ x₀`: if `f : X → ℝ` is
measurable and nonnegative, `g ∘ stateCoord t` is integrable under `adaptiveLaw P Q γ₀ x₀`, and
`∀ γ x, Integrable f (P (γ, x)) ∧ ∫ y, f y ∂P (γ, x) ≤ g x`, then `f ∘ stateCoord (t + 1)` is
integrable and its integral is at most that of `g ∘ stateCoord t`. -/
theorem integrable_and_integral_stateCoord_succ_le {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ)
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_int : Integrable (fun ω ↦ g (stateCoord t ω)) (adaptiveLaw P Q γ₀ x₀))
    (hstep : ∀ (γ : Y) (x : X), Integrable f (P (γ, x)) ∧ ∫ y, f y ∂P (γ, x) ≤ g x) :
    Integrable (fun ω ↦ f (stateCoord (t + 1) ω)) (adaptiveLaw P Q γ₀ x₀) ∧
      ∫ ω, f (stateCoord (t + 1) ω) ∂adaptiveLaw P Q γ₀ x₀ ≤
        ∫ ω, g (stateCoord t ω) ∂adaptiveLaw P Q γ₀ x₀ := by
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ (integral_nonneg hf_nonneg).trans (hstep γ₀ x).2
  have hpoint_lint : ∀ (γ : Y) (x : X),
      ∫⁻ y, ENNReal.ofReal (f y) ∂P (γ, x) ≤ ENNReal.ofReal (g x) := fun γ x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep γ x).1 (ae_of_all _ hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hstep γ x).2
  have hlint_le :
      ∫⁻ ω, ENNReal.ofReal (f (stateCoord (t + 1) ω)) ∂adaptiveLaw P Q γ₀ x₀ ≤
        ∫⁻ ω, ENNReal.ofReal (g (stateCoord t ω)) ∂adaptiveLaw P Q γ₀ x₀ := by
    rw [lintegral_stateCoord_succ P Q γ₀ x₀ t hf_meas.ennreal_ofReal]
    refine lintegral_mono fun ω ↦ ?_
    calc ∫⁻ γ', (∫⁻ y, ENNReal.ofReal (f y) ∂P (γ', stateCoord t ω))
          ∂Q.kernel t (frestrictLe t ω)
        ≤ ∫⁻ _γ', ENNReal.ofReal (g (stateCoord t ω)) ∂Q.kernel t (frestrictLe t ω) :=
          lintegral_mono fun γ' ↦ hpoint_lint γ' (stateCoord t ω)
      _ = ENNReal.ofReal (g (stateCoord t ω)) := by simp
  have hg_lint_lt : ∫⁻ ω, ENNReal.ofReal (g (stateCoord t ω)) ∂adaptiveLaw P Q γ₀ x₀ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ hg_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hf_int : Integrable (fun ω ↦ f (stateCoord (t + 1) ω)) (adaptiveLaw P Q γ₀ x₀) := by
    refine ⟨(hf_meas.comp (measurable_stateCoord (t + 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∀ ω : ℕ → Y × X,
        ‖f (stateCoord (t + 1) ω)‖ₑ = ENNReal.ofReal (f (stateCoord (t + 1) ω)) :=
      fun ω ↦ Real.eNorm_eq_ofReal (hf_nonneg (stateCoord (t + 1) ω))
    simp_rw [heq]
    exact lt_of_le_of_lt hlint_le hg_lint_lt
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ hf_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ hg_nonneg _)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ hg_nonneg _)).mp hlint_le

/-- Projection extracting `Γ_T` from a history through time `n ≥ T`. -/
def frozenParamProj {Y X : Type*} {T n : ℕ} (hn : T ≤ n)
    (hist : Π _ : Finset.Iic n, Y × X) : Y :=
  (hist (⟨T, Finset.mem_Iic.2 hn⟩ : Finset.Iic n)).1

@[fun_prop]
theorem measurable_frozenParamProj {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {T n : ℕ} (hn : T ≤ n) :
    Measurable (frozenParamProj (Y := Y) (X := X) hn) :=
  (measurable_pi_apply (⟨T, Finset.mem_Iic.2 hn⟩ : Finset.Iic n)).fst

/-- **Frozen adaptation plan** `frozenAdaptationPlan Q T` (`Q^T`): agrees with `Q` for `n < T` and
freezes `Γ_{n + 1} = Γ_T` via the Dirac measure at `Γ_T` for all `n ≥ T`. -/
def frozenAdaptationPlan {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (Q : AdaptationPlan Y X) (T : ℕ) : AdaptationPlan Y X where
  kernel n :=
    if h : n < T then
      Q.kernel n
    else
      Kernel.deterministic (frozenParamProj (Nat.le_of_not_lt h))
        (measurable_frozenParamProj (Nat.le_of_not_lt h))
  isMarkov n := by
    by_cases h : n < T
    · rw [dite_eq_left h]; infer_instance
    · rw [dite_eq_right h]; infer_instance

/-- For `n < T`, `frozenAdaptationPlan Q T` uses `Q.kernel n`. -/
theorem frozenAdaptationPlan_kernel_of_lt {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (Q : AdaptationPlan Y X) {T n : ℕ} (hn : n < T) :
    (frozenAdaptationPlan Q T).kernel n = Q.kernel n :=
  dite_eq_left hn

/-- For `T ≤ n`, `frozenAdaptationPlan Q T` deterministically outputs `Γ_T`. -/
theorem frozenAdaptationPlan_kernel_of_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (Q : AdaptationPlan Y X) {T n : ℕ} (hn : T ≤ n) :
    (frozenAdaptationPlan Q T).kernel n =
      Kernel.deterministic (frozenParamProj hn) (measurable_frozenParamProj hn) :=
  dite_eq_right (not_lt.mpr hn)

private lemma partialTraj_congr_of_lt {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    {κ₁ κ₂ : (n : ℕ) → Kernel (Π i : Finset.Iic n, Z i) (Z (n + 1))}
    (a b : ℕ) (h : ∀ k, a ≤ k → k < b → κ₁ k = κ₂ k) :
    ProbabilityTheory.Kernel.partialTraj κ₁ a b =
      ProbabilityTheory.Kernel.partialTraj κ₂ a b := by
  rcases le_or_gt b a with hba | hab
  · rw [ProbabilityTheory.Kernel.partialTraj_le hba,
      ProbabilityTheory.Kernel.partialTraj_le hba]
  · have hle : a ≤ b := hab.le
    induction b, hle using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [ProbabilityTheory.Kernel.partialTraj_succ_of_le hak,
        ProbabilityTheory.Kernel.partialTraj_succ_of_le hak]
      rcases eq_or_lt_of_le hak with rfl | hlt
      · simp [h a le_rfl (Nat.lt_succ_self a)]
      · rw [ih (fun j haj hjk ↦ h j haj (Nat.lt_succ_of_lt hjk)) hlt,
          h k hak (Nat.lt_succ_self k)]

/-- **Prefix law coincidence through time `T`**: up to time `T`, `(Γ_0, X_0, …, Γ_T, X_T)` under
`frozenAdaptationPlan Q T` has the exact same law as under `Q`. -/
theorem map_frestrictLe_adaptiveLaw_frozenAdaptationPlan {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (T : ℕ) :
    (adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀).map (frestrictLe T) =
      (adaptiveLaw P Q γ₀ x₀).map (frestrictLe T) := by
  rw [map_frestrictLe_adaptiveLaw, map_frestrictLe_adaptiveLaw]
  have hpt := partialTraj_congr_of_lt (Z := fun _ : ℕ ↦ Y × X)
    (κ₁ := adaptiveStepKernel P (frozenAdaptationPlan Q T))
    (κ₂ := adaptiveStepKernel P Q) 0 T fun k _ hkT ↦ by
      simp [adaptiveStepKernel_def, frozenAdaptationPlan_kernel_of_lt Q hkT]
  rw [hpt]

/-- Joint law of `(Γ_T, X_T)` under `frozenAdaptationPlan Q T` equals that under `Q`. -/
theorem map_eval_adaptiveLaw_frozenAdaptationPlan {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (T : ℕ) :
    (adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀).map (fun ω ↦ ω T) =
      (adaptiveLaw P Q γ₀ x₀).map (fun ω ↦ ω T) := by
  let evalT : (Π _ : Finset.Iic T, Y × X) → Y × X :=
    fun h ↦ h (⟨T, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic T)
  have hevalT : Measurable evalT :=
    measurable_pi_apply (⟨T, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic T)
  have heq : (fun ω : ℕ → Y × X ↦ ω T) = evalT ∘ frestrictLe T := rfl
  rw [heq, ← Measure.map_map hevalT (measurable_frestrictLe T),
    ← Measure.map_map hevalT (measurable_frestrictLe T),
    map_frestrictLe_adaptiveLaw_frozenAdaptationPlan]

private lemma lintegral_adaptiveStepKernel_frozen_of_le {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    {T n : ℕ} (hn : T ≤ n) (h : Π _ : Finset.Iic n, Y × X)
    {F : Y × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂adaptiveStepKernel P (frozenAdaptationPlan Q T) n h =
      ∫⁻ x', F (frozenParamProj hn h, x') ∂kernelAt P (frozenParamProj hn h) (lastState n h) := by
  have hinner : Measurable (fun γ' : Y ↦ ∫⁻ x', F (γ', x') ∂P (γ', lastState n h)) := by
    have hmeas_prod : Measurable (Function.uncurry fun (p : Y × X) (x' : X) ↦ F (p.1, x')) :=
      hF.comp (measurable_fst.fst.prodMk measurable_snd)
    have heq : (fun γ' : Y ↦ ∫⁻ x', F (γ', x') ∂P (γ', lastState n h)) =
        (fun p : Y × X ↦ ∫⁻ x', F (p.1, x') ∂P p) ∘ fun γ' : Y ↦ (γ', lastState n h) := rfl
    rw [heq]
    exact hmeas_prod.lintegral_kernel_prod_right.comp measurable_prodMk_right
  rw [lintegral_adaptiveStepKernel _ _ _ _ hF, frozenAdaptationPlan_kernel_of_le Q hn,
    Kernel.lintegral_deterministic' _ hinner]
  rfl

/-- Under `adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀`, for every `t : ℕ` and measurable
`G : Y × X → ℝ≥0∞`, integrating `G (paramCoord T ω, stateCoord (T + t) ω)` equals integrating
`∫⁻ y, G (paramCoord T ω, y) ∂(kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)` under
`adaptiveLaw P Q γ₀ x₀`. -/
theorem lintegral_frozenAdaptationPlan_add {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (T t : ℕ) {G : Y × X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (paramCoord T ω, stateCoord (T + t) ω)
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ =
      ∫⁻ ω, (∫⁻ y, G (paramCoord T ω, y) ∂(kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω))
        ∂adaptiveLaw P Q γ₀ x₀ := by
  induction t generalizing G with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Kernel.one_def, Kernel.id_apply]
    have hinner : ∀ ω : ℕ → Y × X,
        ∫⁻ y, G (paramCoord T ω, y) ∂Measure.dirac (stateCoord T ω) =
          G (paramCoord T ω, stateCoord T ω) :=
      fun ω ↦ lintegral_dirac' _ (hG.comp measurable_prodMk_left)
    simp_rw [hinner]
    have hmap := map_eval_adaptiveLaw_frozenAdaptationPlan P Q γ₀ x₀ T
    calc ∫⁻ ω, G (ω T) ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀
        = ∫⁻ p, G p ∂((adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀).map (fun ω ↦ ω T)) :=
          (lintegral_map hG (measurable_pi_apply T)).symm
      _ = ∫⁻ p, G p ∂((adaptiveLaw P Q γ₀ x₀).map (fun ω ↦ ω T)) := by rw [hmap]
      _ = ∫⁻ ω, G (ω T) ∂adaptiveLaw P Q γ₀ x₀ := lintegral_map hG (measurable_pi_apply T)
  | succ t ih =>
    let F : (Π _ : Finset.Iic (T + t), Y × X) × (Y × X) → ℝ≥0∞ :=
      fun p ↦ G (frozenParamProj (Nat.le_add_right T t) p.1, p.2.2)
    have hF : Measurable F :=
      hG.comp (((measurable_frozenParamProj (Nat.le_add_right T t)).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    have h1 := lintegral_frestrictLe_succ_adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀
      (T + t) hF
    change ∫⁻ ω, F (frestrictLe (T + t) ω, ω (T + t + 1))
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ = _
    rw [h1]
    have hstep_simpl : ∀ ω : ℕ → Y × X,
        ∫⁻ z, F (frestrictLe (T + t) ω, z)
          ∂adaptiveStepKernel P (frozenAdaptationPlan Q T) (T + t) (frestrictLe (T + t) ω) =
        ∫⁻ x', G (paramCoord T ω, x') ∂kernelAt P (paramCoord T ω) (stateCoord (T + t) ω) := by
      intro ω
      have hFz : Measurable (fun z : Y × X ↦ F (frestrictLe (T + t) ω, z)) :=
        hF.comp measurable_prodMk_left
      simpa [F, frozenParamProj] using lintegral_adaptiveStepKernel_frozen_of_le P Q
        (Nat.le_add_right T t) (frestrictLe (T + t) ω) hFz
    simp_rw [hstep_simpl]
    let G' : Y × X → ℝ≥0∞ := fun p ↦ ∫⁻ x', G (p.1, x') ∂P p
    have hG' : Measurable G' := by
      have hmeas_prod : Measurable (Function.uncurry fun (p : Y × X) (x' : X) ↦ G (p.1, x')) :=
        hG.comp (measurable_fst.fst.prodMk measurable_snd)
      exact hmeas_prod.lintegral_kernel_prod_right
    change ∫⁻ ω, G' (paramCoord T ω, stateCoord (T + t) ω)
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ = _
    rw [ih hG']
    refine lintegral_congr fun ω ↦ ?_
    have hpow : (kernelAt P (paramCoord T ω) ^ (t + 1) : Kernel X X) =
        kernelAt P (paramCoord T ω) ∘ₖ (kernelAt P (paramCoord T ω) ^ t) := by
      simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add (kernelAt P (paramCoord T ω)) 1 t
    have hcomp := Kernel.lintegral_comp (κ := kernelAt P (paramCoord T ω) ^ t)
      (η := kernelAt P (paramCoord T ω)) (stateCoord T ω)
      (g := fun x' ↦ G (paramCoord T ω, x')) (hG.comp measurable_prodMk_left)
    rw [hpow, hcomp]
    rfl

/-- `t`-step joint kernel `(γ, x) ↦ (kernelAt P γ ^ t) x` as a Markov `Kernel (Y × X) X`. -/
def iterSliceKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (t : ℕ) : Kernel (Y × X) X :=
  ((Kernel.id ×ₖ P).map (fun q : (Y × X) × X ↦ (q.1.1, q.2)) ^ t).snd

/-- Unfolding formula for `iterSliceKernel`. -/
theorem iterSliceKernel_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (t : ℕ) :
    iterSliceKernel P t =
      ((Kernel.id ×ₖ P).map (fun q : (Y × X) × X ↦ (q.1.1, q.2)) ^ t).snd := rfl

instance instIsMarkovKernelIterSliceKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (t : ℕ) :
    IsMarkovKernel (iterSliceKernel P t) := by
  rw [iterSliceKernel_def]
  have : IsMarkovKernel ((Kernel.id ×ₖ P).map (fun q : (Y × X) × X ↦ (q.1.1, q.2))) :=
    Kernel.IsMarkovKernel.map _ (measurable_fst.fst.prodMk measurable_snd)
  infer_instance

/-- Evaluation of `iterSliceKernel P t` at `(γ, x)` equals `(kernelAt P γ ^ t) x`. -/
@[simp]
theorem iterSliceKernel_apply {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (t : ℕ) (γ : Y) (x : X) :
    iterSliceKernel P t (γ, x) = (kernelAt P γ ^ t) x := by
  let L : Kernel (Y × X) (Y × X) :=
    (Kernel.id ×ₖ P).map (fun q : (Y × X) × X ↦ (q.1.1, q.2))
  let ι : X → Y × X := Prod.mk γ
  have hι : Measurable ι := measurable_prodMk_left
  have hintertwine : L ∘ₖ Kernel.deterministic ι hι =
      Kernel.deterministic ι hι ∘ₖ kernelAt P γ := by
    ext z s hs
    rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
      Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ hι _ hs,
      Kernel.map_apply' _ (measurable_fst.fst.prodMk measurable_snd) _ hs,
      Kernel.id_prod_apply' _ _ (hs.preimage (measurable_fst.fst.prodMk measurable_snd)),
      kernelAt_apply]; rfl
  have hpow := Kernel.comp_pow_eq_pow_comp_of_comp_eq hintertwine.symm t
  calc iterSliceKernel P t (γ, x)
      = ((L ^ t) ∘ₖ Kernel.deterministic ι hι).snd x := by
        rw [iterSliceKernel_def, Kernel.snd_comp, Kernel.comp_deterministic_eq_comap]; rfl
    _ = (Kernel.deterministic ι hι ∘ₖ (kernelAt P γ ^ t)).snd x := by rw [← hpow]
    _ = (kernelAt P γ ^ t) x := by
        rw [Kernel.deterministic_comp_eq_map, Kernel.snd_eq,
          ← Kernel.map_comp_right _ hι measurable_snd]
        rw [show Prod.snd ∘ ι = (id : X → X) from rfl, Kernel.map_id]

/-- **Post-freezing marginal mixture decomposition**: the state marginal at `T + t` under
`frozenAdaptationPlan Q T` equals the mixture of `(kernelAt P Γ_T ^ t) X_T` under `adaptiveLaw`. -/
theorem adaptiveMarginal_frozenAdaptationPlan_add {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (T t : ℕ) :
    adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t) =
      ((iterSliceKernel P t).comap (fun ω : ℕ → Y × X ↦ ω T) (measurable_pi_apply T)) ∘ₘ
        adaptiveLaw P Q γ₀ x₀ := by
  ext A hA
  rw [adaptiveMarginal_def, Measure.map_apply (measurable_stateCoord (T + t)) hA,
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  have h1 := lintegral_frozenAdaptationPlan_add P Q γ₀ x₀ T t
    (G := fun p : Y × X ↦ A.indicator (1 : X → ℝ≥0∞) p.2)
    ((measurable_const.indicator hA).comp measurable_snd)
  rw [← lintegral_indicator_one ((measurable_stateCoord (T + t)) hA)]
  have hlhs : ∫⁻ ω, ((stateCoord (T + t) ⁻¹' A).indicator (1 : (ℕ → Y × X) → ℝ≥0∞) ω)
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ =
      ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) (stateCoord (T + t) ω)
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ :=
    lintegral_congr fun ω ↦ by
      by_cases h : stateCoord (T + t) ω ∈ A
      · rw [indicator_of_mem (show ω ∈ stateCoord (T + t) ⁻¹' A from h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (show ω ∉ stateCoord (T + t) ⁻¹' A from h), indicator_of_notMem h]
  rw [hlhs, h1]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_indicator_one hA, Kernel.comap_apply,
    show ω T = (paramCoord T ω, stateCoord T ω) from rfl, iterSliceKernel_apply]

/-- Setwise evaluation of `adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t) A`. -/
theorem adaptiveMarginal_frozenAdaptationPlan_add_apply {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (T t : ℕ) {A : Set X} (hA : MeasurableSet A) :
    adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t) A =
      ∫⁻ ω, ((kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)) A
        ∂adaptiveLaw P Q γ₀ x₀ := by
  rw [adaptiveMarginal_frozenAdaptationPlan_add, Measure.bind_apply hA (Kernel.aemeasurable _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Kernel.comap_apply, show ω T = (paramCoord T ω, stateCoord T ω) from rfl,
    iterSliceKernel_apply]

/-- **Post-freezing conditional TV upper bound** on Polish Borel `X`: the TV distance of the frozen
marginal at `T + t` to `π` is bounded by the expectation of `probTVDist` under `adaptiveLaw`. -/
theorem probTVDist_adaptiveMarginal_frozenAdaptationPlan_le
    {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (π : Measure X) [IsProbabilityMeasure π] (T t : ℕ) :
    probTVDist (adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t)) π ≤
      ∫ ω, probTVDist ((kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)) π
        ∂adaptiveLaw P Q γ₀ x₀ := by
  rw [adaptiveMarginal_frozenAdaptationPlan_add]
  refine (probTVDist_comp_le_integral_const _ _ π).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, show ω T = (paramCoord T ω, stateCoord T ω) from rfl,
    iterSliceKernel_apply]

end AdaptiveMCMC

end Papers.arxiv_2411_17084
