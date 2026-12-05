module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.PointPatterns
public import Papers.arxiv_2404_00294.TsallisDivergence
public import TauCeti.MeasureTheory.Measure.NNReal

import Papers.arxiv_2404_00294.CompensatedIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Path-Space Simplicity, Cumulative Process, and Dyadic Comap Isometry

This module formalizes Section 6.4 (compound Poisson processes, simple nonzero-mark point patterns,
dyadic measurable reconstruction of point patterns from cumulative paths, and divergence
preservation under cumulative aggregation) from Lasse Leskelä, *Information divergences and
likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`,
`arXiv:2404.00294v2`, lines 1492–1612).

## Main declarations

- **Locally finite marked point patterns, cumulative process, and compound Poisson laws**:
  - `instSigmaFiniteCompProd`: sigma-finiteness of `μ ⊗ₘ κ` for sigma-finite `μ`
    and finite kernel `κ`.
  - `locallyFiniteMarkedPointPatterns`,
    `locallyFiniteMarkedPointPatterns_def`,
    `mem_locallyFiniteMarkedPointPatterns_iff`,
    `measurableSet_locallyFiniteMarkedPointPatterns`,
    `ae_mem_locallyFiniteMarkedPointPatterns_poissonPPLaw`,
    `poissonPPLaw_locallyFiniteMarkedPointPatterns_eq_one`,
    `integrableOn_snd_of_mem_locallyFiniteMarkedPointPatterns`: the subset of
    point patterns on $\mathbb{R}_+ \times \mathbb{R}^d$ finite on $[0, t] \times \mathbb{R}^d$ for
    all $t \in \mathbb{R}_+$, its measurability, full Poisson probability, and deterministic mark
    integrability.
  - `cumulativeProcess`, `cumulativeProcess_def`,
    `cumulativeProcess_apply`,
    `measurable_cumulativeProcess`: the cumulative aggregation map
    $\mathrm{agg}(\eta)_t = \int_{[0, t] \times \mathbb{R}^d} x \, \eta(\mathrm{d}s, \mathrm{d}x)$
    into $(\mathbb{R}_+ \to \mathbb{R}^d)$ with the product evaluation sigma-algebra.
  - `compoundPoissonLaw`, `compoundPoissonLaw_def`,
    `instIsProbabilityMeasureCompoundPoissonLaw`: the path-space distribution
    $P_{\lambda \otimes K} \circ \mathrm{agg}^{-1}$ of a compound Poisson process.
- **Simple nonzero-mark point patterns $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$**:
  - `simpleMarkedPointPatterns`,
    `simpleMarkedPointPatterns_def`,
    `mem_simpleMarkedPointPatterns_iff`,
    `mem_simpleMarkedPointPatterns_iff_zero_or_one`,
    `simpleMarkedPointPatterns_subset_locallyFiniteMarkedPointPatterns`,
    `SimpleMarkedPointPattern`,
    `simpleMarkedPointPattern_def`: locally finite marked point patterns with at
    most one jump per instant and no zero marks.
  - `measurableSet_simpleMarkedPointPatterns`,
    `ae_mem_simpleMarkedPointPatterns_poissonPPLaw`,
    `poissonPPLaw_simpleMarkedPointPatterns_eq_one`: measurability of
    $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$ via dyadic interval counts and full Poisson probability
    under diffuse locally finite event intensity $\lambda$ and zero-free mark kernel $K$.
- **Dyadic measurable reconstruction and divergence isometries**:
  - `comap_cumulativeProcess_simpleMarkedPointPattern`,
    `injective_cumulativeProcess_simpleMarkedPointPattern`: equality of the
    subspace Giry/evaluation sigma-algebra on $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$ with the
    pullback sigma-algebra along $\mathrm{agg}$, and injectivity of $\mathrm{agg}$ on
    $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$.
  - `renyiDiv_compoundPoissonLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_compoundPoissonLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_compoundPoissonLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_compoundPoissonLaw_eq_ehellingerDist_poissonPPLaw`:
    preservation of Rényi, Kullback–Leibler, squared Hellinger, and Hellinger divergences between
    compound Poisson laws and their underlying marked Poisson point pattern laws.
  - `exists_simpleMarkedPointPatterns_volume_real`: domain-authentic
    infinite-intensity witness on $\mathbb{R}_+$ with half-line Lebesgue intensity.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (Section 6.4,
  `\label{sec:CompoundPoissonProcesses}`, `lines 1492–1612`):
  - `\label{eq:CompoundProcess}` (`lines 1504–1527`):
    `locallyFiniteMarkedPointPatterns`,
    `measurableSet_locallyFiniteMarkedPointPatterns`,
    `poissonPPLaw_locallyFiniteMarkedPointPatterns_eq_one`,
    `integrableOn_snd_of_mem_locallyFiniteMarkedPointPatterns`,
    `cumulativeProcess`,
    `measurable_cumulativeProcess`,
    `compoundPoissonLaw`.
  - `lines 1533–1540`:
    `simpleMarkedPointPatterns`,
    `mem_simpleMarkedPointPatterns_iff_zero_or_one`,
    `SimpleMarkedPointPattern`,
    `measurableSet_simpleMarkedPointPatterns`,
    `poissonPPLaw_simpleMarkedPointPatterns_eq_one`.
  - `\label{the:CompoundPoissonRenyi}` proof (`lines 1542–1611`):
    `comap_cumulativeProcess_simpleMarkedPointPattern`,
    `injective_cumulativeProcess_simpleMarkedPointPattern`,
    `renyiDiv_compoundPoissonLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_compoundPoissonLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_compoundPoissonLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_compoundPoissonLaw_eq_ehellingerDist_poissonPPLaw`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function InformationTheory MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology


/-! ### 1. Locally finite marked point patterns, cumulative process, and compound Poisson laws -/

section CumulativeProcess

/-- The composition-product `μ ⊗ₘ κ` of a sigma-finite measure `μ` and a finite kernel `κ` is
sigma-finite. -/
scoped instance instSigmaFiniteCompProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (κ : Kernel α β) [IsFiniteKernel κ] :
    SigmaFinite (μ ⊗ₘ κ) := by
  refine ⟨⟨{
    set := fun n ↦ spanningSets μ n ×ˢ Set.univ
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := by
      rw [← Set.iUnion_prod_const, iUnion_spanningSets, Set.univ_prod_univ]
  }⟩⟩
  rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
  have hle :
      ∫⁻ a in spanningSets μ n, κ a Set.univ ∂μ ≤
        ∫⁻ _ in spanningSets μ n, κ.bound ∂μ :=
    lintegral_mono fun a ↦ κ.measure_le_bound a Set.univ
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top κ.bound_lt_top (measure_spanningSets_lt_top μ n)

private lemma prob_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (h : ∀ᵐ ω ∂P, ω ∈ s) :
    P s = 1 := by
  have hc : P sᶜ = 0 := ae_iff.mp h
  have hu : P s + P sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  simpa only [hc, add_zero] using hu

/-- The set of marked point patterns on $\mathbb{R}_+ \times \mathbb{R}^d$ assigning finite mass
to $[0, t] \times \mathbb{R}^d$ for every $t \in \mathbb{R}_+$. -/
def locallyFiniteMarkedPointPatterns (d : ℕ) :
    Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
  {η | ∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞}

/-- Defining equation for `locallyFiniteMarkedPointPatterns`. -/
theorem locallyFiniteMarkedPointPatterns_def (d : ℕ) :
    locallyFiniteMarkedPointPatterns d =
      {η | ∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞} :=
  (rfl)

@[simp, grind =]
theorem mem_locallyFiniteMarkedPointPatterns_iff {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} :
    η ∈ locallyFiniteMarkedPointPatterns d ↔
      ∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞ :=
  (Iff.rfl)

private lemma locallyFiniteMarkedPointPatterns_eq_iInter (d : ℕ) :
    locallyFiniteMarkedPointPatterns d =
      ⋂ n : ℕ, {η | η.1 (Set.Iic (n : ℝ≥0) ×ˢ Set.univ) < ∞} := by
  ext η
  simp only [mem_locallyFiniteMarkedPointPatterns_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨fun h n ↦ h n, fun h t ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub :
      (Set.Iic t ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        Set.Iic (n : ℝ≥0) ×ˢ Set.univ :=
    Set.prod_mono (Set.Iic_subset_Iic.mpr hn) Subset.rfl
  exact (measure_mono hsub).trans_lt (h n)

/-- `locallyFiniteMarkedPointPatterns d` is a measurable subset of
`PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))`. -/
@[measurability]
theorem measurableSet_locallyFiniteMarkedPointPatterns (d : ℕ) :
    MeasurableSet (locallyFiniteMarkedPointPatterns d) := by
  rw [locallyFiniteMarkedPointPatterns_eq_iInter]
  refine MeasurableSet.iInter fun n ↦ ?_
  simp_rw [← PointPattern.eval_def]
  exact measurableSet_lt (measurable_eval (measurableSet_Iic.prod MeasurableSet.univ))
    measurable_const

private lemma measure_Iic_lt_top_of_isLocallyFinite (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] (t : ℝ≥0) :
    la (Set.Iic t) < ∞ := by
  rw [← Set.Icc_bot]
  exact isCompact_Icc.measure_lt_top

/-- Under `poissonPPLaw (la ⊗ₘ K)` for a locally finite event intensity `la` on `ℝ≥0` and a
Markov kernel `K` into `EuclideanSpace ℝ (Fin d)`, almost every point pattern belongs to
`locallyFiniteMarkedPointPatterns d`. -/
theorem ae_mem_locallyFiniteMarkedPointPatterns_poissonPPLaw {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel K] :
    ∀ᵐ η ∂poissonPPLaw (la ⊗ₘ K), η ∈ locallyFiniteMarkedPointPatterns d := by
  have hfin (n : ℕ) :
      (la ⊗ₘ K) (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) < ∞ := by
    rw [Measure.compProd_apply_prod measurableSet_Iic MeasurableSet.univ]
    simp only [measure_univ, setLIntegral_one]
    exact measure_Iic_lt_top_of_isLocallyFinite la n
  filter_upwards [ae_forall_lt_top_poissonPPLaw (la ⊗ₘ K) hfin] with η hη
  rw [locallyFiniteMarkedPointPatterns_eq_iInter, mem_iInter]
  exact hη

/-- Under `poissonPPLaw (la ⊗ₘ K)` for a locally finite event intensity `la` on `ℝ≥0` and a
Markov kernel `K` into `EuclideanSpace ℝ (Fin d)`, `locallyFiniteMarkedPointPatterns d` has
probability `1`. -/
theorem poissonPPLaw_locallyFiniteMarkedPointPatterns_eq_one {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel K] :
    poissonPPLaw (la ⊗ₘ K) (locallyFiniteMarkedPointPatterns d) = 1 :=
  prob_eq_one_of_ae_mem (measurableSet_locallyFiniteMarkedPointPatterns d)
    (ae_mem_locallyFiniteMarkedPointPatterns_poissonPPLaw la K)

/-- For every marked point pattern `η ∈ locallyFiniteMarkedPointPatterns d` and every horizon
`t : ℝ≥0`, the mark projection `Prod.snd` is Bochner integrable on `Set.Iic t ×ˢ Set.univ` with
respect to `η.1`. -/
theorem integrableOn_snd_of_mem_locallyFiniteMarkedPointPatterns {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hη : η ∈ locallyFiniteMarkedPointPatterns d) (t : ℝ≥0) :
    IntegrableOn Prod.snd (Set.Iic t ×ˢ Set.univ) η.1 :=
  PointPattern.integrableOn_of_measure_lt_top η (measurableSet_Iic.prod MeasurableSet.univ)
    (hη t) measurable_snd

/-- The cumulative process $\mathrm{agg}(\eta)_t = \int_{[0, t] \times \mathbb{R}^d} x \,
\eta(\mathrm{d}s, \mathrm{d}x)$ aggregating the marks up to time $t$ of a marked point pattern
$\eta$ on $\mathbb{R}_+ \times \mathbb{R}^d$. -/
def cumulativeProcess {d : ℕ}
    (η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ p in Set.Iic t ×ˢ Set.univ, p.2 ∂η.1

/-- Function-level defining equation for `cumulativeProcess`. -/
theorem cumulativeProcess_def {d : ℕ} :
    cumulativeProcess (d := d) =
      fun η t ↦ ∫ p in Set.Iic t ×ˢ Set.univ, p.2 ∂η.1 :=
  (rfl)

@[simp, grind =]
theorem cumulativeProcess_apply {d : ℕ}
    (η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    cumulativeProcess η t = ∫ p in Set.Iic t ×ˢ Set.univ, p.2 ∂η.1 :=
  (rfl)

/-- The cumulative aggregation map `cumulativeProcess` is measurable from
`PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))` into `ℝ≥0 → EuclideanSpace ℝ (Fin d)` equipped
with the product evaluation sigma-algebra. -/
@[fun_prop]
theorem measurable_cumulativeProcess {d : ℕ} :
    Measurable (cumulativeProcess (d := d)) := by
  rw [measurable_pi_iff]
  intro t
  let B : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := Set.Iic t ×ˢ Set.univ
  have hB : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  let I : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    {η | IntegrableOn Prod.snd B η.1}
  have hI_eq :
      I = {η | (∫⁻ p, B.indicator (fun q ↦ ‖q.2‖ₑ) p ∂η.1) < ∞} := by
    ext η
    simp only [I, IntegrableOn, Integrable, hasFiniteIntegral_iff_eNorm,
      measurable_snd.aestronglyMeasurable, true_and, lintegral_indicator hB, mem_ofPred_eq]
  have hI : MeasurableSet I := by
    rw [hI_eq]
    exact measurableSet_lt
      ((Measure.measurable_lintegral (measurable_snd.eNorm.indicator hB)).comp
        measurable_subtype_coe)
      measurable_const
  have hcoord (i : Fin d) :
      Measurable (fun η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
        (cumulativeProcess η t).ofLp i) := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have heq :
        (fun η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
          (cumulativeProcess η t).ofLp i) =
          I.indicator (fun η ↦ ∫ p in B, L p.2 ∂η.1) := by
      ext η
      change L (∫ p in B, p.2 ∂η.1) = I.indicator (fun η ↦ ∫ p in B, L p.2 ∂η.1) η
      by_cases hη : η ∈ I
      · rw [indicator_of_mem hη]
        exact (L.integral_comp_comm hη).symm
      · rw [indicator_of_notMem hη, integral_undef hη, map_zero]
    rw [heq]
    exact (PointPattern.measurable_setIntegral (L.continuous.measurable.comp measurable_snd)
      hB).indicator hI
  have hpi :
      Measurable (fun η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
        (cumulativeProcess η t).ofLp) :=
    measurable_pi_iff.mpr hcoord
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi

/-- Path-space distribution $P_{\lambda \otimes K} \circ \mathrm{agg}^{-1}$ of a compound Poisson
process on $\mathbb{R}_+ \to \mathbb{R}^d$ with sigma-finite event intensity measure $\lambda$ on
$\mathbb{R}_+$ and increment Markov kernel $K$ into $\mathbb{R}^d$. -/
def compoundPoissonLaw {d : ℕ} (la : Measure ℝ≥0) [SigmaFinite la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] :
    Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  (poissonPPLaw (la ⊗ₘ K)).map cumulativeProcess

/-- Defining equation for `compoundPoissonLaw`. -/
theorem compoundPoissonLaw_def {d : ℕ} (la : Measure ℝ≥0) [SigmaFinite la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] :
    compoundPoissonLaw la K = (poissonPPLaw (la ⊗ₘ K)).map cumulativeProcess :=
  (rfl)

/-- The compound Poisson path distribution `compoundPoissonLaw la K` is a probability measure. -/
instance instIsProbabilityMeasureCompoundPoissonLaw {d : ℕ} (la : Measure ℝ≥0) [SigmaFinite la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] :
    IsProbabilityMeasure (compoundPoissonLaw la K) :=
  ⟨by
    rw [compoundPoissonLaw_def, Measure.map_apply measurable_cumulativeProcess .univ,
      Set.preimage_univ, measure_univ]⟩

end CumulativeProcess

/-! ### 2. Simple nonzero-mark point patterns $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$ -/

section SimpleMarkedPointPatterns

/-- The set $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$ of simple nonzero-mark locally finite point
patterns on $\mathbb{R}_+ \times \mathbb{R}^d$: point patterns assigning finite mass to every
bounded horizon $[0, t] \times \mathbb{R}^d$, at most mass $1$ to every temporal fiber
$\{t\} \times \mathbb{R}^d$, and zero mass to $\mathbb{R}_+ \times \{0\}$. -/
def simpleMarkedPointPatterns (d : ℕ) :
    Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
  {η | (∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞) ∧
    (∀ t : ℝ≥0, η.1 ({t} ×ˢ Set.univ) ≤ 1) ∧
    η.1 (Set.univ ×ˢ {0}) = 0}

/-- Defining equation for `simpleMarkedPointPatterns`. -/
theorem simpleMarkedPointPatterns_def (d : ℕ) :
    simpleMarkedPointPatterns d =
      {η | (∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞) ∧
        (∀ t : ℝ≥0, η.1 ({t} ×ˢ Set.univ) ≤ 1) ∧
        η.1 (Set.univ ×ˢ {0}) = 0} :=
  (rfl)

@[simp, grind =]
theorem mem_simpleMarkedPointPatterns_iff {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} :
    η ∈ simpleMarkedPointPatterns d ↔
      (∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞) ∧
        (∀ t : ℝ≥0, η.1 ({t} ×ˢ Set.univ) ≤ 1) ∧
        η.1 (Set.univ ×ˢ {0}) = 0 :=
  (Iff.rfl)

/-- Because every point pattern is integer-valued, the fiberplicity bound
`η.1 ({t} ×ˢ Set.univ) ≤ 1` in `simpleMarkedPointPatterns d` is equivalent to
`η.1 ({t} ×ˢ Set.univ) = 0 ∨ η.1 ({t} ×ˢ Set.univ) = 1`. -/
theorem mem_simpleMarkedPointPatterns_iff_zero_or_one {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} :
    η ∈ simpleMarkedPointPatterns d ↔
      (∀ t : ℝ≥0, η.1 (Set.Iic t ×ˢ Set.univ) < ∞) ∧
        (∀ t : ℝ≥0, η.1 ({t} ×ˢ Set.univ) = 0 ∨ η.1 ({t} ×ˢ Set.univ) = 1) ∧
        η.1 (Set.univ ×ˢ {0}) = 0 := by
  rw [mem_simpleMarkedPointPatterns_iff]
  refine and_congr_right' (and_congr_left' (forall_congr' fun t ↦ ?_))
  constructor
  · intro hle
    have hA : MeasurableSet (({t} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      (measurableSet_singleton t).prod MeasurableSet.univ
    obtain ⟨n, hn⟩ := η.2.isIntegerValued.exists_eq_natCast hA
      (hle.trans_lt ENNReal.one_lt_top)
    rw [hn] at hle ⊢
    have hn1 : n ≤ 1 := by exact_mod_cast hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp
  · rintro (h0 | h1)
    · simp [h0]
    · simp [h1]

/-- Every simple marked point pattern is locally finite in time. -/
theorem simpleMarkedPointPatterns_subset_locallyFiniteMarkedPointPatterns (d : ℕ) :
    simpleMarkedPointPatterns d ⊆ locallyFiniteMarkedPointPatterns d :=
  fun _ h ↦ h.1

/-- Carrier subtype $N_s(\mathbb{R}_+ \times \mathbb{R}^d)$ of simple nonzero-mark locally finite
point patterns, carrying the trace evaluation measurable structure. -/
abbrev SimpleMarkedPointPattern (d : ℕ) : Type :=
  {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)) // η ∈ simpleMarkedPointPatterns d}

/-- Defining equation for `SimpleMarkedPointPattern`. -/
theorem simpleMarkedPointPattern_def (d : ℕ) :
    SimpleMarkedPointPattern d =
      {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)) // η ∈ simpleMarkedPointPatterns d} :=
  (rfl)

/-! #### Dyadic partition of $(0, T]$ and finite Dirac decomposition on $[0, T]$ -/

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def dyadicPt (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * T / (2 ^ m : ℝ≥0)

private def dyadicIoc (T : ℝ≥0) (m k : ℕ) : Set ℝ≥0 :=
  Set.Ioc (dyadicPt T m k) (dyadicPt T m (k + 1))

private lemma dyadicPt_zero (T : ℝ≥0) (m : ℕ) : dyadicPt T m 0 = 0 := by
  simp [dyadicPt]

private lemma dyadicPt_two_pow (T : ℝ≥0) (m : ℕ) : dyadicPt T m (2 ^ m) = T := by
  have hne : ((2 : ℝ≥0) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
  dsimp [dyadicPt]
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ T hne]

private lemma dyadicPt_mono (T : ℝ≥0) (m : ℕ) : Monotone (dyadicPt T m) := by
  intro j k hjk
  dsimp [dyadicPt]
  gcongr

private lemma dyadicPt_le_self (T : ℝ≥0) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicPt T m k ≤ T :=
  (dyadicPt_mono T m hk).trans_eq (dyadicPt_two_pow T m)

private lemma dyadicIoc_subset_Iic (T : ℝ≥0) {m k : ℕ} (hk : k < 2 ^ m) :
    dyadicIoc T m k ⊆ Set.Iic T :=
  fun _ ht ↦ ht.2.trans (dyadicPt_le_self T (Nat.succ_le_of_lt hk))

private lemma disjoint_dyadicIoc (T : ℝ≥0) (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (dyadicIoc T m j) (dyadicIoc T m k) := by
  rw [Set.disjoint_left]
  intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact not_lt_of_ge (htj.2.trans (dyadicPt_mono T m (Nat.succ_le_of_lt hlt))) htk.1
  · exact not_lt_of_ge (htk.2.trans (dyadicPt_mono T m (Nat.succ_le_of_lt hgt))) htj.1

private lemma biUnion_range_dyadicIoc_aux (T : ℝ≥0) (m n : ℕ) :
    (⋃ k ∈ Finset.range n, dyadicIoc T m k) = Set.Ioc 0 (dyadicPt T m n) := by
  induction n with
  | zero => simp [dyadicPt_zero]
  | succ n ih =>
    have hsplit :
        (⋃ k ∈ Finset.range (n + 1), dyadicIoc T m k) =
          (⋃ k ∈ Finset.range n, dyadicIoc T m k) ∪ dyadicIoc T m n := by
      ext t
      simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨k, hk, htk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, htk⟩
        · exact Or.inr htk
      · rintro (⟨k, hlt, htk⟩ | htn)
        · exact ⟨k, Nat.lt_succ_of_lt hlt, htk⟩
        · exact ⟨n, Nat.lt_succ_self n, htn⟩
    rw [hsplit, ih]
    exact Set.Ioc_union_Ioc_eq_Ioc _root_.zero_le (dyadicPt_mono T m (Nat.le_succ n))

private lemma biUnion_range_dyadicIoc (T : ℝ≥0) (m : ℕ) :
    (⋃ k ∈ Finset.range (2 ^ m), dyadicIoc T m k) = Set.Ioc 0 T := by
  rw [biUnion_range_dyadicIoc_aux, dyadicPt_two_pow]

private lemma dyadicPt_succ_sub_coe (T : ℝ≥0) (m k : ℕ) :
    (dyadicPt T m (k + 1) : ℝ) - (dyadicPt T m k : ℝ) = (T : ℝ) / (2 : ℝ) ^ m := by
  simp only [dyadicPt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  push_cast
  ring

private lemma sub_le_of_mem_dyadicIoc {T : ℝ≥0} {m k : ℕ} {s t : ℝ≥0}
    (hs : s ∈ dyadicIoc T m k) (ht : t ∈ dyadicIoc T m k) :
    (t : ℝ) - (s : ℝ) ≤ (T : ℝ) / (2 : ℝ) ^ m := by
  have hs_gt : (dyadicPt T m k : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr hs.1
  have ht_le : (t : ℝ) ≤ (dyadicPt T m (k + 1) : ℝ) := NNReal.coe_le_coe.mpr ht.2
  linarith [dyadicPt_succ_sub_coe T m k]

private lemma exists_two_pow_gt (x : ℝ) : ∃ m : ℕ, x < (2 : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_ge x
  refine ⟨m, hm.trans_lt ?_⟩
  exact_mod_cast Nat.lt_two_pow_self

private lemma standardBorelSpace_markedSpace (d : ℕ) :
    StandardBorelSpace (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := by
  have hpol_nnreal : PolishSpace ℝ≥0 := isClosed_Ici.polishSpace
  have hpol_eucl : PolishSpace (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isClosedEmbedding.polishSpace
  infer_instance

private lemma exists_finset_restrict_Iic_eq_sum_smul_dirac {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    (hfin : η.1 (Set.Iic T ×ˢ Set.univ) < ∞) :
    ∃ (F : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
      (mult : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) → ℕ),
      (∀ p ∈ F, p.1 ≤ T ∧ 1 ≤ mult p) ∧
        η.1.restrict (Set.Iic T ×ˢ Set.univ) =
          ∑ p ∈ F, (mult p : ℝ≥0∞) • Measure.dirac p := by
  classical
  let S := ℝ≥0 × EuclideanSpace ℝ (Fin d)
  let _ : StandardBorelSpace S := standardBorelSpace_markedSpace d
  let W : Set S := Set.Iic T ×ˢ Set.univ
  let ν : Measure S := η.1.restrict W
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin.ne
  have hν_int : ν.IsIntegerValued := η.2.isIntegerValued.restrict
  have hdecomp := hν_int.eq_sum_smul_dirac
  have hsum_top : (∑' x : ν.positiveSingletons, ν {(x : S)}) ≠ ∞ := by
    have hu := congrArg (fun μ : Measure S ↦ μ Set.univ) hdecomp
    rw [Measure.sum_apply _ MeasurableSet.univ] at hu
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one] at hu
    exact hu ▸ measure_ne_top ν Set.univ
  have hsub_fin : {x : ν.positiveSingletons | (1 : ℝ≥0∞) ≤ ν {(x : S)}}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hsum_top one_ne_zero
  have huniv_fin : (Set.univ : Set ν.positiveSingletons).Finite :=
    hsub_fin.subset fun x _ ↦ hν_int.one_le_apply ((ν.mem_positiveSingletons_iff x.1).mp x.2)
  have hP_fin : ν.positiveSingletons.Finite := by
    simpa only [Set.image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
      huniv_fin.image (Subtype.val : ν.positiveSingletons → S)
  let F : Finset S := hP_fin.toFinset
  let mult : S → ℕ := fun p ↦ ⌊(ν {p}).toNNReal⌋₊
  refine ⟨F, mult, fun p hp ↦ ?_, ?_⟩
  · have hp_mem : p ∈ ν.positiveSingletons := hP_fin.mem_toFinset.mp hp
    have hp_ne : ν {p} ≠ 0 := (ν.mem_positiveSingletons_iff p).mp hp_mem
    have hpW : p ∈ W := by
      by_contra hnot
      have h0 : ν {p} = 0 := by
        dsimp [ν]
        rw [Measure.restrict_apply (measurableSet_singleton p)]
        simp [Set.singleton_inter_eq_empty.mpr hnot]
      exact hp_ne h0
    obtain ⟨n, hn⟩ := hν_int.exists_eq_natCast (measurableSet_singleton p)
      (measure_lt_top ν {p})
    have hn_pos : 1 ≤ n := by
      rcases n with _ | n
      · simp [hn] at hp_ne
      · omega
    refine ⟨hpW.1, ?_⟩
    dsimp [mult]
    simpa [hn] using hn_pos
  · ext A hA
    change ν A = (∑ p ∈ F, (mult p : ℝ≥0∞) • Measure.dirac p) A
    conv_lhs => rw [hdecomp]
    rw [Measure.sum_apply _ hA, finset_sum_measure_apply]
    let _ : Fintype ν.positiveSingletons := hP_fin.fintype
    rw [tsum_fintype]
    have hbij :
        ∑ x : ν.positiveSingletons, (ν {(x : S)} • Measure.dirac (x : S)) A =
          ∑ p ∈ F, (ν {p} • Measure.dirac p) A :=
      Finset.sum_bij (fun (x : ν.positiveSingletons) _ ↦ (x : S))
        (fun x _ ↦ hP_fin.mem_toFinset.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, hP_fin.mem_toFinset.mp hp⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain ⟨n, hn⟩ := hν_int.exists_eq_natCast (measurableSet_singleton p)
      (measure_lt_top ν {p})
    dsimp [mult]
    simp [hn]

private lemma exists_finset_restrict_Iic_eq_sum_dirac_of_simple {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    (hfin : η.1 (Set.Iic T ×ˢ Set.univ) < ∞)
    (hsingle : ∀ t ≤ T, η.1 ({t} ×ˢ Set.univ) ≤ 1) :
    ∃ F : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)),
      (∀ p ∈ F, p.1 ≤ T) ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) ∧
      η.1.restrict (Set.Iic T ×ˢ Set.univ) = ∑ p ∈ F, Measure.dirac p ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k < 2 ^ m,
        ∀ p ∈ F, ∀ q ∈ F, p.1 ∈ dyadicIoc T m k → q.1 ∈ dyadicIoc T m k → p = q := by
  classical
  obtain ⟨F, mult, hF, hν⟩ := exists_finset_restrict_Iic_eq_sum_smul_dirac hfin
  have hfiber_le (t : ℝ≥0) (ht : t ≤ T) :
      (∑ p ∈ F, (mult p : ℝ≥0∞) *
        (({t} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).indicator
          (1 : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p) ≤ 1 := by
    let A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {t} ×ˢ Set.univ
    have hA : MeasurableSet A := (measurableSet_singleton t).prod MeasurableSet.univ
    have heval : η.1 A = (∑ p ∈ F, (mult p : ℝ≥0∞) • Measure.dirac p) A := by
      calc
        η.1 A = η.1 (A ∩ (Set.Iic T ×ˢ Set.univ)) := by
          rw [Set.inter_eq_self_of_subset_left
            (Set.prod_mono (Set.singleton_subset_iff.mpr ht) Subset.rfl)]
        _ = (η.1.restrict (Set.Iic T ×ˢ Set.univ)) A := (Measure.restrict_apply hA).symm
        _ = (∑ p ∈ F, (mult p : ℝ≥0∞) • Measure.dirac p) A := by rw [hν]
    rw [finset_sum_measure_apply] at heval
    simp only [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, A] at heval
    exact heval ▸ hsingle t ht
  have hmult_one (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (hp : p ∈ F) : mult p = 1 := by
    have hle := (Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hp).trans
      (hfiber_le p.1 (hF p hp).1)
    have hmem : p ∈ ({p.1} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨mem_singleton p.1, mem_univ p.2⟩
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one] at hle
    exact le_antisymm (by exact_mod_cast hle) (hF p hp).2
  have hinj_fst : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q := fun p hp q hq hpq ↦ by
    by_contra hne
    have hpair : ({p, q} : Finset _) ⊆ F := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp
      · exact Finset.mem_singleton.mp hr ▸ hq
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ _root_.zero_le)).trans
      (hfiber_le p.1 (hF p hp).1)
    rw [Finset.sum_pair hne] at hle
    have hp_in : p ∈ ({p.1} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨mem_singleton p.1, mem_univ p.2⟩
    have hq_in : q ∈ ({p.1} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨hpq.symm, mem_univ q.2⟩
    simp only [indicator_of_mem hp_in, indicator_of_mem hq_in, Pi.one_apply, mul_one,
      hmult_one p hp, hmult_one q hq] at hle
    norm_num at hle
  have hν_dirac : η.1.restrict (Set.Iic T ×ˢ Set.univ) = ∑ p ∈ F, Measure.dirac p := by
    rw [hν]; exact Finset.sum_congr rfl fun p hp ↦ by rw [hmult_one p hp, Nat.cast_one, one_smul]
  refine ⟨F, fun p hp ↦ (hF p hp).1, hinj_fst, hν_dirac, ?_⟩
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨0, fun m _ k _ _ _ _ _ hpI _ ↦ ?_⟩
    have hempty : dyadicIoc 0 m k = ∅ := by simp [dyadicIoc, dyadicPt]
    rw [hempty] at hpI
    exact False.elim hpI
  let P := (F ×ˢ F).filter (fun pq ↦ pq.1.1 < pq.2.1)
  by_cases hP : P.Nonempty
  · let gaps : Finset ℝ := P.image (fun pq ↦ (pq.2.1 : ℝ) - (pq.1.1 : ℝ))
    let δ : ℝ := gaps.min' (hP.image _)
    have hδ_pos : 0 < δ := by
      obtain ⟨⟨p, q⟩, hpq_mem, hδ_eq⟩ := Finset.mem_image.mp (gaps.min'_mem (hP.image _))
      have hlt : (p.1 : ℝ) < (q.1 : ℝ) := NNReal.coe_lt_coe.mpr (Finset.mem_filter.mp hpq_mem).2
      linarith
    obtain ⟨m₀, hm₀⟩ := exists_two_pow_gt ((T : ℝ) / δ)
    refine ⟨m₀, fun m hm _ _ p hpF q hqF hpI hqI ↦ ?_⟩
    by_contra hne
    have hne_fst : p.1 ≠ q.1 := fun heq ↦ hne (hinj_fst p hpF q hqF heq)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
    have hwidth_lt : (T : ℝ) / (2 : ℝ) ^ m < δ :=
      (div_le_div_of_nonneg_left T.coe_nonneg hpow_pos (pow_le_pow_right₀ one_le_two hm)).trans_lt
        ((div_lt_iff₀ hpow_pos).mpr ((div_lt_iff₀ hδ_pos).mp hm₀ |>.trans_eq (mul_comm _ _)))
    rcases lt_or_gt_of_ne hne_fst with hlt | hgt
    · have hmemP : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpF, hqF⟩, hlt⟩
      exact not_lt_of_ge ((gaps.min'_le _ (Finset.mem_image_of_mem _ hmemP)).trans
        (sub_le_of_mem_dyadicIoc hpI hqI)) hwidth_lt
    · have hmemP : (q, p) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqF, hpF⟩, hgt⟩
      exact not_lt_of_ge ((gaps.min'_le _ (Finset.mem_image_of_mem _ hmemP)).trans
        (sub_le_of_mem_dyadicIoc hqI hpI)) hwidth_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨0, fun _ _ _ _ p hpF q hqF _ _ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun heq ↦ hne (hinj_fst p hpF q hqF heq)) with hlt | hgt
    · have hmem : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpF, hqF⟩, hlt⟩
      simp [hP] at hmem
    · have hmem : (q, p) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqF, hpF⟩, hgt⟩
      simp [hP] at hmem

private lemma forall_singleton_le_one_iff_exists_dyadic {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    (hfin : η.1 (Set.Iic T ×ˢ Set.univ) < ∞) :
    (∀ t ≤ T, η.1 ({t} ×ˢ Set.univ) ≤ 1) ↔
      η.1 ({0} ×ˢ Set.univ) ≤ 1 ∧
        ∃ m : ℕ, ∀ k ∈ Finset.range (2 ^ m), η.1 (dyadicIoc T m k ×ˢ Set.univ) ≤ 1 := by
  classical
  constructor
  · intro hsingle
    refine ⟨hsingle 0 _root_.zero_le, ?_⟩
    obtain ⟨F, _, _, hν, m₀, hm₀⟩ := exists_finset_restrict_Iic_eq_sum_dirac_of_simple hfin hsingle
    refine ⟨m₀, fun k hk ↦ ?_⟩
    have hk_lt : k < 2 ^ m₀ := Finset.mem_range.mp hk
    let A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := dyadicIoc T m₀ k ×ˢ Set.univ
    have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
    have hsub : A ⊆ Set.Iic T ×ˢ Set.univ :=
      Set.prod_mono (dyadicIoc_subset_Iic T hk_lt) Subset.rfl
    have heval : η.1 A = (∑ p ∈ F, Measure.dirac p) A := by
      conv_lhs => rw [← Set.inter_eq_self_of_subset_left hsub]
      rw [← Measure.restrict_apply hA, hν]
    rw [heval, finset_sum_measure_apply]
    have hsum : ∑ p ∈ F, Measure.dirac p A =
        ∑ p ∈ F, if p.1 ∈ dyadicIoc T m₀ k then (1 : ℝ≥0∞) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [Measure.dirac_apply' _ hA]
        by_cases hp : p.1 ∈ dyadicIoc T m₀ k
        · simp [hp, show p ∈ A from ⟨hp, mem_univ p.2⟩]
        · simp [hp, show p ∉ A from fun h ↦ hp h.1]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
    have hcard : (F.filter (fun p ↦ p.1 ∈ dyadicIoc T m₀ k)).card ≤ 1 :=
      Finset.card_le_one.mpr fun p hp q hq ↦
        hm₀ m₀ le_rfl k hk_lt p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
          (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    exact_mod_cast hcard
  · rintro ⟨h0, m, hm⟩ t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · exact h0
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      have ht_mem : t ∈ ⋃ k ∈ Finset.range (2 ^ m), dyadicIoc T m k := by
        rw [biUnion_range_dyadicIoc]
        exact ⟨ht_pos, ht⟩
      obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht_mem
      have hsub :
          (({t} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ⊆
            dyadicIoc T m k ×ˢ Set.univ :=
        Set.prod_mono (Set.singleton_subset_iff.mpr htk) Subset.rfl
      exact (measure_mono hsub).trans (hm k hk)

/-- The set `simpleMarkedPointPatterns d` of simple nonzero-mark locally finite point patterns is
measurable in `PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))`. -/
@[measurability]
theorem measurableSet_simpleMarkedPointPatterns (d : ℕ) :
    MeasurableSet (simpleMarkedPointPatterns d) := by
  let E_fin := locallyFiniteMarkedPointPatterns d
  let E_zero : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    {η | η.1 (Set.univ ×ˢ {0}) = 0}
  let E_t0 : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    {η | η.1 ({0} ×ˢ Set.univ) ≤ 1}
  let E_dyad (N m : ℕ) : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    ⋂ k ∈ Finset.range (2 ^ m), {η | η.1 (dyadicIoc (N : ℝ≥0) m k ×ˢ Set.univ) ≤ 1}
  have heq :
      simpleMarkedPointPatterns d =
        E_fin ∩ E_zero ∩ E_t0 ∩ ⋂ N : ℕ, ⋃ m : ℕ, E_dyad N m := by
    ext η
    simp only [mem_simpleMarkedPointPatterns_iff, E_fin, E_zero, E_t0, E_dyad,
      mem_locallyFiniteMarkedPointPatterns_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hfin, hsingle, hzero⟩
      refine ⟨⟨⟨hfin, hzero⟩, hsingle 0⟩, fun N ↦ ?_⟩
      obtain ⟨_, m, hm⟩ :=
        (forall_singleton_le_one_iff_exists_dyadic (hfin N)).mp (fun t _ ↦ hsingle t)
      exact ⟨m, fun k hk ↦ hm k (Finset.mem_range.mpr hk)⟩
    · rintro ⟨⟨⟨hfin, hzero⟩, ht0⟩, hdyad⟩
      refine ⟨hfin, fun t ↦ ?_, hzero⟩
      obtain ⟨N, hN⟩ := exists_nat_ge t
      obtain ⟨m, hm⟩ := hdyad N
      exact (forall_singleton_le_one_iff_exists_dyadic (hfin N)).mpr
        ⟨ht0, m, fun k hk ↦ hm k (Finset.mem_range.mp hk)⟩ t hN
  rw [heq]
  have hm_zero : MeasurableSet E_zero := by
    dsimp [E_zero]
    simp_rw [← PointPattern.eval_def]
    exact measurableSet_eq_fun
      (measurable_eval (MeasurableSet.univ.prod (measurableSet_singleton 0))) measurable_const
  have hm_t0 : MeasurableSet E_t0 := by
    dsimp [E_t0]
    simp_rw [← PointPattern.eval_def]
    exact measurableSet_le
      (measurable_eval ((measurableSet_singleton 0).prod MeasurableSet.univ)) measurable_const
  have hm_dyad (N m : ℕ) : MeasurableSet (E_dyad N m) := by
    refine Finset.measurableSet_biInter (Finset.range (2 ^ m)) fun k _ ↦ ?_
    simp_rw [← PointPattern.eval_def]
    exact measurableSet_le
      (measurable_eval (measurableSet_Ioc.prod MeasurableSet.univ)) measurable_const
  exact (((measurableSet_locallyFiniteMarkedPointPatterns d).inter hm_zero).inter hm_t0).inter
    (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦ hm_dyad N m)

/-! #### Full Poisson probability of `simpleMarkedPointPatterns d` -/

private lemma poissonMeasure_two_le (r : ℝ≥0) :
    poissonMeasure r {n : ℕ | 2 ≤ n} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
  let s01 : Set ℕ := ({0} : Set ℕ) ∪ {1}
  have hcompl : s01ᶜ = {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [s01, mem_compl_iff, mem_union, mem_singleton_iff, not_or, mem_ofPred_eq]
    omega
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hreal :
      (poissonMeasure r).real {n : ℕ | 2 ≤ n} =
        1 - Real.exp (-(r : ℝ)) * (1 + (r : ℝ)) := by
    have hprob := probReal_compl_eq_one_sub (μ := poissonMeasure r)
      (MeasurableSet.of_discrete (s := s01))
    have hunion :
        (poissonMeasure r).real s01 =
          (poissonMeasure r).real {0} + (poissonMeasure r).real {1} :=
      measureReal_union hdisj .of_discrete
    rw [hcompl] at hprob
    rw [hprob, hunion, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    norm_num
    ring
  have hbound : 1 - Real.exp (-(r : ℝ)) * (1 + (r : ℝ)) ≤ (r : ℝ) ^ 2 := by
    have hexp : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by
      linarith [Real.add_one_le_exp (-(r : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ 1 + (r : ℝ))
    nlinarith
  rw [← ofReal_measureReal (μ := poissonMeasure r), hreal]
  exact ENNReal.ofReal_le_ofReal hbound

private lemma ae_eval_eq_zero_poissonPPLaw {S : Type*} [MeasurableSpace S] (Λ : Measure S)
    [SigmaFinite Λ] {A : Set S} (hA : MeasurableSet A) (h0 : Λ A = 0) :
    ∀ᵐ η ∂poissonPPLaw Λ, η.1 A = 0 := by
  have hlaw := (isPoissonRandomMeasure_poissonPPLaw Λ).hasLaw hA (by simp [h0])
  have hmap :
      ((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) = Measure.dirac 0 := by
    simp [h0, Measure.map_dirac' Measurable.of_discrete]
  have hm : Measurable (fun η : PointPattern S ↦ η.1 A) := by
    simp_rw [← PointPattern.eval_def]
    exact measurable_eval hA
  rw [ae_iff]
  have hpre :
      {η : PointPattern S | ¬η.1 A = 0} = (fun η : PointPattern S ↦ η.1 A) ⁻¹' ({0}ᶜ) :=
    rfl
  rw [hpre, ← Measure.map_apply hm (measurableSet_singleton 0).compl, hlaw.map_eq, hmap]
  simp

private lemma exists_dyadicIoc_measure_toReal_le (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [NullSingletonClass la] (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ k ∈ Finset.range (2 ^ m), (la (dyadicIoc T m k)).toReal ≤ ε := by
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hempty : dyadicIoc 0 0 k = ∅ := by simp [dyadicIoc, dyadicPt]
    rw [hempty]
    simp [hε.le]
  let ν : Measure ℝ≥0 := la.restrict (Set.Iic T)
  have hT_fin : la (Set.Iic T) < ∞ := measure_Iic_lt_top_of_isLocallyFinite la T
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hT_fin.ne
  let F : ℝ≥0 → ℝ := fun t ↦ ∫ _ in Set.Iic t, (1 : ℝ) ∂ν
  have hF_cont : Continuous F := (integrable_const (1 : ℝ)).continuous_integral_Iic
  have hF_uc : UniformContinuousOn F (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_uc ε hε
  obtain ⟨m, hm⟩ := exists_two_pow_gt ((T : ℝ) / δ)
  refine ⟨m, fun k hk ↦ ?_⟩
  have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
  let a := dyadicPt T m k
  let b := dyadicPt T m (k + 1)
  have hab : a ≤ b := dyadicPt_mono T m (Nat.le_succ k)
  have hbT : b ≤ T := dyadicPt_le_self T (Nat.succ_le_of_lt hk_lt)
  have ha_mem : a ∈ Set.Icc 0 T := ⟨_root_.zero_le, hab.trans hbT⟩
  have hb_mem : b ∈ Set.Icc 0 T := ⟨_root_.zero_le, hbT⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdist_ab : dist b a < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)),
      dyadicPt_succ_sub_coe]
    exact (div_lt_iff₀ hpow_pos).mpr ((div_lt_iff₀ hδ_pos).mp hm |>.trans_eq (mul_comm _ _))
  have hF_eq (u : ℝ≥0) (hu : u ≤ T) : F u = (la (Set.Iic u)).toReal := by
    dsimp [F, ν]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply measurableSet_Iic,
      Set.inter_eq_self_of_subset_left (Set.Iic_subset_Iic.mpr hu)]
  have hdiff : F b - F a = (la (dyadicIoc T m k)).toReal := by
    rw [hF_eq b hbT, hF_eq a (hab.trans hbT)]
    have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    have hmeas_add : la (Set.Iic b) = la (Set.Iic a) + la (Set.Ioc a b) := by
      rw [← hunion, measure_union hdisj measurableSet_Ioc]
    have ha_ne : la (Set.Iic a) ≠ ∞ :=
      ((measure_mono (Set.Iic_subset_Iic.mpr (hab.trans hbT))).trans_lt hT_fin).ne
    have hoc_ne : la (Set.Ioc a b) ≠ ∞ :=
      ((measure_mono (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hbT))).trans_lt
        hT_fin).ne
    rw [hmeas_add, ENNReal.toReal_add ha_ne hoc_ne]
    dsimp [dyadicIoc, a, b]
    ring
  have hF_dist := hδ b hb_mem a ha_mem hdist_ab
  rw [Real.dist_eq] at hF_dist
  linarith [le_abs_self (F b - F a), hdiff]

private lemma ae_exists_dyadic_le_one_poissonPPLaw {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] (N : ℕ) :
    ∀ᵐ η ∂poissonPPLaw (la ⊗ₘ K),
      ∃ m : ℕ, ∀ k ∈ Finset.range (2 ^ m),
        η.1 (dyadicIoc (N : ℝ≥0) m k ×ˢ Set.univ) ≤ 1 := by
  let P := poissonPPLaw (la ⊗ₘ K)
  let T : ℝ≥0 := N
  let good (m : ℕ) : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    {η | ∀ k ∈ Finset.range (2 ^ m), η.1 (dyadicIoc T m k ×ˢ Set.univ) ≤ 1}
  let bad (m : ℕ) : Set (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))) := (good m)ᶜ
  have hT_fin : la (Set.Iic T) < ∞ := measure_Iic_lt_top_of_isLocallyFinite la T
  have hbad_bound {ε : ℝ} (hε : 0 < ε) :
      ∃ m : ℕ, P (bad m) ≤ ENNReal.ofReal (ε * (la (Set.Ioc 0 T)).toReal) := by
    obtain ⟨m, hm⟩ := exists_dyadicIoc_measure_toReal_le la T hε
    refine ⟨m, ?_⟩
    have hbad_eq : bad m = ⋃ k ∈ Finset.range (2 ^ m),
        {η | ¬η.1 (dyadicIoc T m k ×ˢ Set.univ) ≤ 1} := by ext η; simp [bad, good]
    rw [hbad_eq]
    refine (measure_biUnion_finset_le (Finset.range (2 ^ m)) _).trans ?_
    have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
        P {η | ¬η.1 (dyadicIoc T m k ×ˢ Set.univ) ≤ 1} ≤
          ENNReal.ofReal ((la (dyadicIoc T m k)).toReal ^ 2) := by
      let A := dyadicIoc T m k ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      have hm_dyad : MeasurableSet (dyadicIoc T m k) := measurableSet_Ioc
      have hA : MeasurableSet A := hm_dyad.prod MeasurableSet.univ
      have hrate : (la ⊗ₘ K) A = la (dyadicIoc T m k) := by
        dsimp only [A]
        rw [Measure.compProd_apply_prod hm_dyad MeasurableSet.univ]
        simp
      have hfinA : (la ⊗ₘ K) A < ∞ := by
        rw [hrate]
        exact (measure_mono (dyadicIoc_subset_Iic T (Finset.mem_range.mp hk))).trans_lt hT_fin
      have hlaw := (isPoissonRandomMeasure_poissonPPLaw (la ⊗ₘ K)).hasLaw hA hfinA
      have hmA : Measurable (fun η : PointPattern _ ↦ η.1 A) := by
        simp_rw [← PointPattern.eval_def]; exact measurable_eval hA
      have hset : {η : PointPattern _ | ¬η.1 A ≤ 1} = (fun η ↦ η.1 A) ⁻¹' Set.Ioi 1 := by
        ext η; simp
      have hnat_pre : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ioi 1) = {n : ℕ | 2 ≤ n} := by
        ext n; simp only [mem_preimage, mem_Ioi, Nat.one_lt_cast, mem_ofPred_eq]; omega
      rw [hset, ← Measure.map_apply hmA measurableSet_Ioi, hlaw.map_eq,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi, hnat_pre]
      refine (poissonMeasure_two_le _).trans_eq ?_
      rw [hrate, ENNReal.coe_toNNReal_eq_toReal]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_sq : ∑ k ∈ Finset.range (2 ^ m), (la (dyadicIoc T m k)).toReal ^ 2 ≤
        ∑ k ∈ Finset.range (2 ^ m), ε * (la (dyadicIoc T m k)).toReal :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hm k hk) ENNReal.toReal_nonneg
    refine hsum_sq.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsum_la : ∑ k ∈ Finset.range (2 ^ m), la (dyadicIoc T m k) = la (Set.Ioc 0 T) := by
      rw [← biUnion_range_dyadicIoc T m,
        measure_biUnion_finset (fun j _ k _ hjk ↦ disjoint_dyadicIoc T m hjk)
          (fun _ _ ↦ measurableSet_Ioc)]
    rw [← ENNReal.toReal_sum (fun k hk ↦
      ((measure_mono (dyadicIoc_subset_Iic T (Finset.mem_range.mp hk))).trans_lt hT_fin).ne),
      hsum_la]
  rw [ae_iff]
  have hcompl_eq : {η : PointPattern _ | ¬∃ m, ∀ k ∈ Finset.range (2 ^ m),
      η.1 (dyadicIoc T m k ×ˢ Set.univ) ≤ 1} = ⋂ m, bad m := by ext η; simp [bad, good]
  rw [hcompl_eq]
  apply le_antisymm _ _root_.zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let denom : ℝ := (la (Set.Ioc 0 T)).toReal + 1
  have hdenom_pos : 0 < denom := by positivity
  obtain ⟨m, hm⟩ := hbad_bound (div_pos hδ_pos hdenom_pos)
  have hprod_le : (δ : ℝ) / denom * (la (Set.Ioc 0 T)).toReal ≤ (δ : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hdenom_pos).mpr (by dsimp [denom]; nlinarith [hδ_pos.le])
  calc
    P (⋂ n, bad n) ≤ P (bad m) := measure_mono (Set.iInter_subset bad m)
    _ ≤ ENNReal.ofReal ((δ : ℝ) / denom * (la (Set.Ioc 0 T)).toReal) := hm
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hprod_le
    _ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Under `poissonPPLaw (la ⊗ₘ K)` for a diffuse locally finite event intensity `la` on `ℝ≥0` and
a Markov kernel `K` into `EuclideanSpace ℝ (Fin d)` assigning zero mass to `{0}`, almost every
marked point pattern belongs to `simpleMarkedPointPatterns d`. -/
theorem ae_mem_simpleMarkedPointPatterns_poissonPPLaw {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) :
    ∀ᵐ η ∂poissonPPLaw (la ⊗ₘ K), η ∈ simpleMarkedPointPatterns d := by
  have hae_fin := ae_mem_locallyFiniteMarkedPointPatterns_poissonPPLaw la K
  have hzero_mark :
      (la ⊗ₘ K) ((Set.univ : Set ℝ≥0) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton 0)]
    simp [hK0]
  have hae_mark := ae_eval_eq_zero_poissonPPLaw (la ⊗ₘ K)
    (MeasurableSet.univ.prod (measurableSet_singleton 0)) hzero_mark
  have hzero_t0 :
      (la ⊗ₘ K) (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [Measure.compProd_apply_prod (measurableSet_singleton 0) MeasurableSet.univ]
    simp
  have hae_t0 := ae_eval_eq_zero_poissonPPLaw (la ⊗ₘ K)
    ((measurableSet_singleton 0).prod MeasurableSet.univ) hzero_t0
  have hae_dyad :
      ∀ᵐ η ∂poissonPPLaw (la ⊗ₘ K), ∀ N : ℕ, ∃ m : ℕ, ∀ k ∈ Finset.range (2 ^ m),
        η.1 (dyadicIoc (N : ℝ≥0) m k ×ˢ Set.univ) ≤ 1 :=
    ae_all_iff.mpr (ae_exists_dyadic_le_one_poissonPPLaw la K)
  filter_upwards [hae_fin, hae_mark, hae_t0, hae_dyad] with η hfin hmark ht0 hdyad
  refine ⟨hfin, fun t ↦ ?_, hmark⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact (forall_singleton_le_one_iff_exists_dyadic (hfin N)).mpr
    ⟨by simp [ht0], hdyad N⟩ t hN

/-- Under `poissonPPLaw (la ⊗ₘ K)` for a diffuse locally finite event intensity `la` on `ℝ≥0` and
a Markov kernel `K` into `EuclideanSpace ℝ (Fin d)` assigning zero mass to `{0}`,
`simpleMarkedPointPatterns d` has probability `1`. -/
theorem poissonPPLaw_simpleMarkedPointPatterns_eq_one {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) :
    poissonPPLaw (la ⊗ₘ K) (simpleMarkedPointPatterns d) = 1 :=
  prob_eq_one_of_ae_mem (measurableSet_simpleMarkedPointPatterns d)
    (ae_mem_simpleMarkedPointPatterns_poissonPPLaw la K hK0)

end SimpleMarkedPointPatterns

/-! ### 3. Dyadic measurable reconstruction (`comap` identity) and divergence preservation -/

section DyadicComapAndDivergences

private def dyadicJumpCount {d : ℕ} (T : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (X : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X 0) +
    ∑ k ∈ Finset.range (2 ^ m),
      (B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (X (dyadicPt T m (k + 1)) - X (dyadicPt T m k))

private def jumpRectCount {d : ℕ} (T : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  liminf (fun m ↦ dyadicJumpCount T B m X) atTop

private lemma measurable_dyadicJumpCount {d : ℕ} (T : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (dyadicJumpCount T B m) := by
  have hB0 : MeasurableSet (B \ {0}) := hB.diff (measurableSet_singleton 0)
  have hind : Measurable ((B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    measurable_const.indicator hB0
  refine (hind.comp (measurable_pi_apply 0)).add ?_
  refine Finset.measurable_sum (Finset.range (2 ^ m)) fun k _ ↦ ?_
  exact hind.comp ((measurable_pi_apply (dyadicPt T m (k + 1))).sub
    (measurable_pi_apply (dyadicPt T m k)))

private lemma measurable_jumpRectCount {d : ℕ} (T : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    Measurable (jumpRectCount T B) :=
  Measurable.liminf fun m ↦ measurable_dyadicJumpCount T hB m

private lemma indicator_diff_zero_sum_of_card_le_one {d : ℕ}
    {F : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d))} (hF0 : ∀ p ∈ F, p.2 ≠ 0)
    (hcard : F.card ≤ 1) (B : Set (EuclideanSpace ℝ (Fin d))) :
    (B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (∑ p ∈ F, p.2) =
      ∑ p ∈ F, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp0 : p.2 ≠ 0 := hF0 p (Finset.mem_singleton_self p)
    simp only [Finset.sum_singleton]
    by_cases hpB : p.2 ∈ B
    · have hpB0 : p.2 ∈ B \ {0} := ⟨hpB, hp0⟩
      simp [hpB, hpB0]
    · have hpB0 : p.2 ∉ B \ {0} := fun h ↦ hpB h.1
      simp [hpB, hpB0]

private lemma restrict_finset_sum_measure {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (E : Set X) :
    (∑ i ∈ s, μ i).restrict E = ∑ i ∈ s, (μ i).restrict E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma integrable_finset_sum_measure' {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {f : X → E} {μ : ι → Measure X} {s : Finset ι}
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {μ : ι → Measure X} {s : Finset ι}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int := integrable_finset_sum_measure' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma cumulativeProcess_eq_sum_filter_of_sum_dirac {d : ℕ}
    {η : PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {F : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hν : η.1.restrict (Set.Iic T ×ˢ Set.univ) = ∑ p ∈ F, Measure.dirac p)
    {t : ℝ≥0} (ht : t ≤ T) :
    cumulativeProcess η t = ∑ p ∈ F with p.1 ≤ t, p.2 := by
  classical
  let E : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := Set.Iic t ×ˢ Set.univ
  have hE : MeasurableSet E := measurableSet_Iic.prod MeasurableSet.univ
  have hsub : E ⊆ Set.Iic T ×ˢ Set.univ := Set.prod_mono (Set.Iic_subset_Iic.mpr ht) Subset.rfl
  have hrest : η.1.restrict E = (∑ p ∈ F, Measure.dirac p).restrict E := by
    rw [← Measure.restrict_restrict_of_subset hsub, hν]
  rw [cumulativeProcess_apply]
  change ∫ p, p.2 ∂(η.1.restrict E) = _
  rw [hrest, restrict_finset_sum_measure,
    integral_finset_sum_measure' (fun p _ ↦ (integrable_dirac (by simp)).restrict)]
  have hterm (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
      ∫ q, q.2 ∂(Measure.dirac p).restrict E = if p.1 ≤ t then p.2 else 0 := by
    have hdir : (Measure.dirac p).restrict E = if p ∈ E then Measure.dirac p else 0 := by
      ext B hB
      rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter hE)]
      by_cases hpE : p ∈ E <;> by_cases hpB : p ∈ B <;> simp [hpE, hpB, Measure.dirac_apply' _ hB]
    rw [hdir]
    by_cases hp : p.1 ≤ t
    · simp [hp, show p ∈ E from ⟨hp, mem_univ p.2⟩]
    · simp [hp, show p ∉ E from fun h ↦ hp h.1]
  simp_rw [hterm]
  rw [Finset.sum_filter]

private lemma jumpRectCount_cumulativeProcess_eq {d : ℕ}
    (η : SimpleMarkedPointPattern d) (T : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    jumpRectCount T B (cumulativeProcess η.1) = η.1.1 (Set.Iic T ×ˢ B) := by
  classical
  obtain ⟨hfin, hsingle, hzero⟩ := η.2
  obtain ⟨F, hFT, hinj, hν, m₀, hm₀⟩ :=
    exists_finset_restrict_Iic_eq_sum_dirac_of_simple (hfin T) (fun t _ ↦ hsingle t)
  let oneB : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := 1
  have hF_ne0 (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (hp : p ∈ F) : p.2 ≠ 0 := by
    intro hp0
    have hA : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin d)))) :=
      MeasurableSet.univ.prod (measurableSet_singleton 0)
    have hle : (∑ q ∈ F, Measure.dirac q) (Set.univ ×ˢ {0}) ≤ η.1.1 (Set.univ ×ˢ {0}) := by
      rw [← hν]; exact Measure.restrict_apply_le _ _
    rw [hzero, nonpos_iff_eq_zero, finset_sum_measure_apply] at hle
    have hp_le := (Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hp).trans_eq hle
    have hp_mem : p ∈ (Set.univ : Set ℝ≥0) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨mem_univ p.1, hp0⟩
    simp [Measure.dirac_apply' _ hA, hp_mem] at hp_le
  have htarget : η.1.1 (Set.Iic T ×ˢ B) = ∑ p ∈ F, B.indicator oneB p.2 := by
    have hAB : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ B) := MeasurableSet.univ.prod hB
    have hinter : (Set.univ ×ˢ B) ∩ (Set.Iic T ×ˢ Set.univ) = Set.Iic T ×ˢ B := by
      ext p; simp [and_comm]
    rw [← hinter, ← Measure.restrict_apply hAB, hν, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.dirac_apply' _ hAB]
    by_cases hpB : p.2 ∈ B <;> simp [oneB, hpB]
  have hF0_card : (F.filter (fun p ↦ p.1 = 0)).card ≤ 1 :=
    Finset.card_le_one.mpr fun p hp q hq ↦
      hinj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hX0 : cumulativeProcess η.1 0 = ∑ p ∈ F with p.1 = 0, p.2 := by
    rw [cumulativeProcess_eq_sum_filter_of_sum_dirac hν _root_.zero_le]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp [nonpos_iff_eq_zero]
  have hev : ∀ m ≥ m₀, dyadicJumpCount T B m (cumulativeProcess η.1) =
      ∑ p ∈ F, B.indicator oneB p.2 := by
    intro m hm
    dsimp [dyadicJumpCount, oneB]
    rw [hX0, indicator_diff_zero_sum_of_card_le_one
      (fun p hp ↦ hF_ne0 p (Finset.mem_filter.mp hp).1) hF0_card B]
    rcases eq_or_ne T 0 with rfl | hT0
    · have hsum0 : ∑ k ∈ Finset.range (2 ^ m),
          (B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (cumulativeProcess η.1 (dyadicPt 0 m (k + 1)) -
              cumulativeProcess η.1 (dyadicPt 0 m k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hd0 : dyadicPt 0 m (k + 1) = dyadicPt 0 m k := by simp [dyadicPt]
          simp [hd0]
      rw [hsum0, add_zero]
      refine Finset.sum_subset (Finset.filter_subset _ F) fun p hp hnot ↦ ?_
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hp, nonpos_iff_eq_zero.mp (hFT p hp)⟩))
    · have hinc (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          (B \ {0}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
              (cumulativeProcess η.1 (dyadicPt T m (k + 1)) -
                cumulativeProcess η.1 (dyadicPt T m k)) =
            ∑ p ∈ F with p.1 ∈ dyadicIoc T m k,
              B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2 := by
        have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
        have haT : dyadicPt T m k ≤ T := dyadicPt_le_self T hk_lt.le
        have hbT : dyadicPt T m (k + 1) ≤ T := dyadicPt_le_self T (Nat.succ_le_of_lt hk_lt)
        have hab : dyadicPt T m k ≤ dyadicPt T m (k + 1) := dyadicPt_mono T m (Nat.le_succ k)
        have hdiff_sum : cumulativeProcess η.1 (dyadicPt T m (k + 1)) -
            cumulativeProcess η.1 (dyadicPt T m k) =
              ∑ p ∈ F with p.1 ∈ dyadicIoc T m k, p.2 := by
          rw [cumulativeProcess_eq_sum_filter_of_sum_dirac hν hbT,
            cumulativeProcess_eq_sum_filter_of_sum_dirac hν haT,
            Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpa : p.1 ≤ dyadicPt T m k
          · simp [hpa, hpa.trans hab, show p.1 ∉ dyadicIoc T m k from fun h ↦ not_lt_of_ge hpa h.1]
          · by_cases hpb : p.1 ≤ dyadicPt T m (k + 1)
            · simp [hpa, hpb, show p.1 ∈ dyadicIoc T m k from ⟨lt_of_not_ge hpa, hpb⟩]
            · simp [hpa, hpb, show p.1 ∉ dyadicIoc T m k from fun h ↦ hpb h.2]
        rw [hdiff_sum]
        have hcard_k : (F.filter (fun p ↦ p.1 ∈ dyadicIoc T m k)).card ≤ 1 :=
          Finset.card_le_one.mpr fun p hp q hq ↦
            hm₀ m hm k hk_lt p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
              (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        exact indicator_diff_zero_sum_of_card_le_one
          (fun p hp ↦ hF_ne0 p (Finset.mem_filter.mp hp).1) hcard_k B
      rw [Finset.sum_congr rfl hinc]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases eq_or_ne p.1 0 with hp0 | hne0
      · have hnot (k : ℕ) : (0 : ℝ≥0) ∉ dyadicIoc T m k :=
          fun h ↦ not_lt_of_ge _root_.zero_le h.1
        simp [hp0, hnot]
      · have hp_pos : 0 < p.1 := pos_iff_ne_zero.mpr hne0
        have hp_mem : p.1 ∈ ⋃ k ∈ Finset.range (2 ^ m), dyadicIoc T m k := by
          rw [biUnion_range_dyadicIoc]
          exact ⟨hp_pos, hFT p hp⟩
        obtain ⟨k₀, hk₀, hpk₀⟩ := mem_iUnion₂.mp hp_mem
        rw [ite_eq_right hne0, zero_add, Finset.sum_eq_single k₀]
        · simp [hpk₀]
        · intro k _ hkk₀
          have hnot : p.1 ∉ dyadicIoc T m k :=
            Set.disjoint_left.mp (disjoint_dyadicIoc T m hkk₀.symm) hpk₀
          simp [hnot]
        · intro hk₀'
          exact False.elim (hk₀' hk₀)
  rw [htarget]
  dsimp [jumpRectCount]
  have htend :
      Tendsto (fun m ↦ dyadicJumpCount T B m (cumulativeProcess η.1)) atTop
        (𝓝 (∑ p ∈ F, B.indicator oneB p.2)) :=
    tendsto_atTop_of_eventually_const hev
  exact htend.liminf_eq

private lemma measurableSpace_marked_eq_generateFrom_Iic_prod (d : ℕ) :
    (inferInstance : MeasurableSpace (ℝ≥0 × EuclideanSpace ℝ (Fin d))) =
      MeasurableSpace.generateFrom
        {C | ∃ (t : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))),
          MeasurableSet B ∧ C = Set.Iic t ×ˢ B} := by
  let S_rect : Set (Set (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
    {C | ∃ (t : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))),
      MeasurableSet B ∧ C = Set.Iic t ×ˢ B}
  apply le_antisymm
  · refine sup_le ?_ ?_
    · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ≥0) ≤
        MeasurableSpace.generateFrom S_rect
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic,
        MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le fun A ⟨U, ⟨t, ht⟩, hA⟩ ↦ ?_
      rw [← hA, ← ht]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨t, Set.univ, MeasurableSet.univ, Set.prod_univ.symm⟩
    · intro A ⟨B, hB, hA⟩
      rw [← hA]
      have hunion :
          Prod.snd ⁻¹' B = ⋃ n : ℕ, Set.Iic (n : ℝ≥0) ×ˢ B := by
        ext p
        simp only [mem_preimage, mem_iUnion, mem_prod, mem_Iic]
        refine ⟨fun hpB ↦ ?_, fun ⟨_, _, hpB⟩ ↦ hpB⟩
        obtain ⟨n, hn⟩ := exists_nat_ge p.1
        exact ⟨n, hn, hpB⟩
      rw [hunion]
      exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom ⟨n, B, hB, rfl⟩
  · refine MeasurableSpace.generateFrom_le fun C ⟨t, B, hB, hC⟩ ↦ ?_
    rw [hC]
    exact measurableSet_Iic.prod hB

private lemma isPiSystem_Iic_prod (d : ℕ) :
    IsPiSystem
      {C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) |
        ∃ (t : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))),
          MeasurableSet B ∧ C = Set.Iic t ×ˢ B} := by
  rintro C₁ ⟨t₁, B₁, hB₁, rfl⟩ C₂ ⟨t₂, B₂, hB₂, rfl⟩ _
  refine ⟨min t₁ t₂, B₁ ∩ B₂, hB₁.inter hB₂, ?_⟩
  rw [Set.prod_inter_prod, Set.Iic_inter_Iic]

private lemma exists_measurable_eval_comp_cumulativeProcess (d : ℕ)
    {A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∃ G : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞,
      Measurable G ∧
        ∀ η : SimpleMarkedPointPattern d, η.1.1 A = G (cumulativeProcess η.1) := by
  have hwin (N : ℕ) :
      ∃ g : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞,
        Measurable g ∧
          ∀ η : SimpleMarkedPointPattern d,
            η.1.1 (A ∩ (Set.Iic (N : ℝ≥0) ×ˢ Set.univ)) = g (cumulativeProcess η.1) := by
    let W : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := Set.Iic (N : ℝ≥0) ×ˢ Set.univ
    have hW : MeasurableSet W := measurableSet_Iic.prod MeasurableSet.univ
    induction A, hA using MeasurableSpace.induction_on_inter
        (measurableSpace_marked_eq_generateFrom_Iic_prod d) (isPiSystem_Iic_prod d) with
    | empty =>
      exact ⟨0, measurable_const, fun _ ↦ by simp⟩
    | basic C hC =>
      obtain ⟨t, B, hB, rfl⟩ := hC
      refine ⟨jumpRectCount (min t (N : ℝ≥0)) B,
        measurable_jumpRectCount (min t (N : ℝ≥0)) hB, fun η ↦ ?_⟩
      have hinter : (Set.Iic t ×ˢ B) ∩ W = Set.Iic (min t (N : ℝ≥0)) ×ˢ B := by
        dsimp [W]
        rw [Set.prod_inter_prod, Set.Iic_inter_Iic, inter_univ]
      rw [hinter, jumpRectCount_cumulativeProcess_eq η (min t (N : ℝ≥0)) hB]
    | compl C hC ih =>
      obtain ⟨gC, hgC, hC_eq⟩ := ih
      refine ⟨fun X ↦ jumpRectCount (N : ℝ≥0) Set.univ X - gC X,
        (measurable_jumpRectCount (N : ℝ≥0) MeasurableSet.univ).sub hgC, fun η ↦ ?_⟩
      have heq_set : Cᶜ ∩ W = W \ (C ∩ W) := by
        ext p
        simp [and_comm]
      have hfin_sub : η.1.1 (C ∩ W) ≠ ∞ :=
        ((measure_mono inter_subset_right).trans_lt (η.2.1 N)).ne
      rw [heq_set, measure_sdiff inter_subset_right (hC.inter hW).nullMeasurableSet hfin_sub,
        hC_eq η, ← jumpRectCount_cumulativeProcess_eq η (N : ℝ≥0) MeasurableSet.univ]
    | iUnion Cs hdisj hCs ih =>
      choose g hg h_eq using ih
      refine ⟨fun X ↦ ∑' k, g k X, Measurable.tsum hg, fun η ↦ ?_⟩
      rw [Set.iUnion_inter,
        measure_iUnion (fun j k hjk ↦ (hdisj hjk).mono inter_subset_left inter_subset_left)
          (fun k ↦ (hCs k).inter hW)]
      exact tsum_congr fun k ↦ h_eq k η
  choose gN hgN hN_eq using hwin
  refine ⟨fun X ↦ ⨆ N : ℕ, gN N X, Measurable.iSup hgN, fun η ↦ ?_⟩
  let E (N : ℕ) : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
    A ∩ (Set.Iic (N : ℝ≥0) ×ˢ Set.univ)
  have hmono : Monotone E := fun m n hmn p hp ↦
    ⟨hp.1, hp.2.1.trans (Nat.cast_le.mpr hmn), trivial⟩
  have hunion : (⋃ N : ℕ, E N) = A := by
    ext p
    simp only [E, mem_iUnion, mem_inter_iff, mem_prod, mem_Iic, mem_univ, and_true]
    refine ⟨fun ⟨_, hpA, _⟩ ↦ hpA, fun hpA ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge p.1
    exact ⟨N, hpA, hN⟩
  rw [← hunion, hmono.measure_iUnion]
  exact iSup_congr fun N ↦ hN_eq N η

/-- On `SimpleMarkedPointPattern d`, the trace Giry/evaluation sigma-algebra coincides with the
pullback sigma-algebra `MeasurableSpace.comap (cumulativeProcess ∘ Subtype.val) inferInstance`
induced by cumulative path evaluations. -/
theorem comap_cumulativeProcess_simpleMarkedPointPattern (d : ℕ) :
    (inferInstance : MeasurableSpace (SimpleMarkedPointPattern d)) =
      MeasurableSpace.comap
        (cumulativeProcess ∘ (Subtype.val : SimpleMarkedPointPattern d → _)) inferInstance := by
  let f : SimpleMarkedPointPattern d → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    cumulativeProcess ∘ Subtype.val
  apply le_antisymm
  · change MeasurableSpace.comap Subtype.val
        (inferInstance : MeasurableSpace (PointPattern (ℝ≥0 × EuclideanSpace ℝ (Fin d)))) ≤
      MeasurableSpace.comap f inferInstance
    rw [measurableSpace_pointPattern_eq_generateFrom_eval, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro D ⟨C, ⟨A, hA, U, hU, rfl⟩, rfl⟩
    obtain ⟨G, hG_meas, hG_eq⟩ := exists_measurable_eval_comp_cumulativeProcess d hA
    refine ⟨G ⁻¹' U, hG_meas hU, ?_⟩
    ext η
    simp [f, hG_eq η]
  · exact (measurable_cumulativeProcess.comp measurable_subtype_coe).comap_le

/-- The cumulative aggregation map `cumulativeProcess ∘ Subtype.val` is injective on
`SimpleMarkedPointPattern d`. -/
theorem injective_cumulativeProcess_simpleMarkedPointPattern (d : ℕ) :
    Injective (cumulativeProcess ∘ (Subtype.val : SimpleMarkedPointPattern d → _)) := by
  intro η₁ η₂ h
  apply Subtype.ext
  apply Subtype.ext
  ext A hA
  obtain ⟨G, _, hG_eq⟩ := exists_measurable_eval_comp_cumulativeProcess d hA
  rw [hG_eq η₁, hG_eq η₂]
  exact congrArg G h

/-! #### Divergence preservation for compound Poisson laws -/

private lemma exists_prob_simpleMarkedPointPattern_eq_map {d : ℕ} (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    (K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) :
    ∃ P₀ : Measure (SimpleMarkedPointPattern d),
      IsProbabilityMeasure P₀ ∧
      P₀.map Subtype.val = poissonPPLaw (la ⊗ₘ K) ∧
      P₀.map (cumulativeProcess ∘ Subtype.val) = compoundPoissonLaw la K := by
  let U := simpleMarkedPointPatterns d
  have hU : MeasurableSet U := measurableSet_simpleMarkedPointPatterns d
  have hemb : MeasurableEmbedding (Subtype.val : SimpleMarkedPointPattern d → _) :=
    MeasurableEmbedding.subtype_coe hU
  let P := poissonPPLaw (la ⊗ₘ K)
  have hPU : P U = 1 := poissonPPLaw_simpleMarkedPointPatterns_eq_one la K hK0
  let P₀ : Measure (SimpleMarkedPointPattern d) := P.comap Subtype.val
  have hP₀_univ : P₀ Set.univ = 1 := by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
    exact hPU
  have hprob : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  have hmap_val : P₀.map Subtype.val = P := by
    rw [hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq]
    have hae : ∀ᵐ η ∂P, η ∈ U := ae_mem_simpleMarkedPointPatterns_poissonPPLaw la K hK0
    exact Measure.restrict_eq_self_of_ae_mem hae
  refine ⟨P₀, hprob, hmap_val, ?_⟩
  rw [compoundPoissonLaw_def]
  change P₀.map (cumulativeProcess ∘ Subtype.val) = P.map cumulativeProcess
  rw [← hmap_val, Measure.map_map measurable_cumulativeProcess measurable_subtype_coe]

/-- For compound Poisson processes with diffuse locally finite event intensity measures `la` and
`μ` on `ℝ≥0` and increment Markov kernels `K` and `L` into `EuclideanSpace ℝ (Fin d)` assigning
zero mass to `{0}`, the extended-order Rényi divergence of their path laws equals the Rényi
divergence of the underlying marked Poisson point pattern laws `poissonPPLaw (la ⊗ₘ K)` and
`poissonPPLaw (μ ⊗ₘ L)`. -/
theorem renyiDiv_compoundPoissonLaw_eq_renyiDiv_poissonPPLaw {d : ℕ} (α : ℝ≥0∞)
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    renyiDiv α (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      renyiDiv α (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) := by
  obtain ⟨P₀, _, hP₀_val, hP₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map la K hK0
  obtain ⟨Q₀, _, hQ₀_val, hQ₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map μ L hL0
  rw [← hP₀_cum, ← hQ₀_cum, ← hP₀_val, ← hQ₀_val,
    renyiDiv_map_of_comap α (comap_cumulativeProcess_simpleMarkedPointPattern d),
    renyiDiv_map_of_comap α rfl]

/-- For compound Poisson processes with diffuse locally finite event intensity measures `la` and
`μ` on `ℝ≥0` and increment Markov kernels `K` and `L` into `EuclideanSpace ℝ (Fin d)` assigning
zero mass to `{0}`, the Kullback–Leibler divergence of their path laws equals the Kullback–Leibler
divergence of `poissonPPLaw (la ⊗ₘ K)` and `poissonPPLaw (μ ⊗ₘ L)`. -/
theorem klDiv_compoundPoissonLaw_eq_klDiv_poissonPPLaw {d : ℕ}
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    klDiv (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      klDiv (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) := by
  obtain ⟨P₀, _, hP₀_val, hP₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map la K hK0
  obtain ⟨Q₀, _, hQ₀_val, hQ₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map μ L hL0
  rw [← hP₀_cum, ← hQ₀_cum, ← hP₀_val, ← hQ₀_val,
    klDiv_map_of_comap (comap_cumulativeProcess_simpleMarkedPointPattern d),
    klDiv_map_of_comap rfl]

/-- For compound Poisson processes with diffuse locally finite event intensity measures `la` and
`μ` on `ℝ≥0` and increment Markov kernels `K` and `L` into `EuclideanSpace ℝ (Fin d)` assigning
zero mass to `{0}`, the squared Hellinger distance of their path laws equals the squared Hellinger
distance of `poissonPPLaw (la ⊗ₘ K)` and `poissonPPLaw (μ ⊗ₘ L)`. -/
theorem ehellingerSq_compoundPoissonLaw_eq_ehellingerSq_poissonPPLaw {d : ℕ}
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    ehellingerSq (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      ehellingerSq (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) := by
  obtain ⟨P₀, _, hP₀_val, hP₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map la K hK0
  obtain ⟨Q₀, _, hQ₀_val, hQ₀_cum⟩ := exists_prob_simpleMarkedPointPattern_eq_map μ L hL0
  rw [← hP₀_cum, ← hQ₀_cum, ← hP₀_val, ← hQ₀_val,
    ehellingerSq_map_of_comap (comap_cumulativeProcess_simpleMarkedPointPattern d),
    ehellingerSq_map_of_comap rfl]

/-- For compound Poisson processes with diffuse locally finite event intensity measures `la` and
`μ` on `ℝ≥0` and increment Markov kernels `K` and `L` into `EuclideanSpace ℝ (Fin d)` assigning
zero mass to `{0}`, the extended Hellinger distance of their path laws equals the extended
Hellinger distance of `poissonPPLaw (la ⊗ₘ K)` and `poissonPPLaw (μ ⊗ₘ L)`. -/
theorem ehellingerDist_compoundPoissonLaw_eq_ehellingerDist_poissonPPLaw {d : ℕ}
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    ehellingerDist (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      ehellingerDist (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) := by
  rw [ehellingerDist_def, ehellingerDist_def,
    ehellingerSq_compoundPoissonLaw_eq_ehellingerSq_poissonPPLaw la μ K L hK0 hL0]

end DyadicComapAndDivergences

/-! ### 4. Intended-domain infinite-intensity non-vacuity witness on $\mathbb{R}_+$ -/

section Witness

/-- Domain-authentic non-vacuity witness in positive Euclidean mark dimension (`[NeZero d]`):
taking half-line Lebesgue measure $\lambda = \mathrm{Leb}_{\mathbb{R}_+}$ (locally finite, atomless,
with infinite total mass $\lambda(\mathbb{R}_+) = \infty$) and a nonzero-mark constant unit-jump
Markov kernel $K_t = \delta_{e_0}$ on $\mathbb{R}^d$ yields $K_t(\{0\}) = 0$ for all $t$ and full
probability $P_{\lambda \otimes K}(N_s(\mathbb{R}_+ \times \mathbb{R}^d)) = 1$. -/
theorem exists_simpleMarkedPointPatterns_volume_real (d : ℕ) [NeZero d] :
    ∃ x : EuclideanSpace ℝ (Fin d),
      x ≠ 0 ∧
        IsLocallyFiniteMeasure TauCeti.nnvolume ∧
        NullSingletonClass TauCeti.nnvolume ∧
        TauCeti.nnvolume Set.univ = ∞ ∧
        IsMarkovKernel (Kernel.const ℝ≥0 (Measure.dirac x)) ∧
        (∀ t : ℝ≥0, Kernel.const ℝ≥0 (Measure.dirac x) t {0} = 0) ∧
        poissonPPLaw (TauCeti.nnvolume ⊗ₘ Kernel.const ℝ≥0 (Measure.dirac x))
          (simpleMarkedPointPatterns d) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp 0) h0
    simp [e₀] at hcoord
  have hK0 (t : ℝ≥0) : Kernel.const ℝ≥0 (Measure.dirac e₀) t {0} = 0 := by
    simp [he₀_ne]
  have hla_univ : TauCeti.nnvolume Set.univ = ∞ := by
    have hset : (Set.univ : Set ℝ≥0) = {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ∞} := by simp
    rw [hset]
    exact TauCeti.nnvolume_setOf_coe_le ∞
  exact ⟨e₀, he₀_ne, inferInstance, inferInstance, hla_univ, inferInstance, hK0,
    poissonPPLaw_simpleMarkedPointPatterns_eq_one TauCeti.nnvolume
      (Kernel.const ℝ≥0 (Measure.dirac e₀)) hK0⟩

end Witness

end Papers.arxiv_2404_00294

end
