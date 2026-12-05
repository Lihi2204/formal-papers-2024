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

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.IntegerValued.Stieltjes

/-!
# Counting Process Path Bijection, Comap Isometries, and Non-Locally-Integrable Counterexample

This module formalizes the half-line counting process maps, Poisson process pushforward laws,
locally finite point patterns, càdlàg counting paths, the measurable path-space bijection,
divergence preservation between Poisson process laws and Poisson point pattern distributions, and
the non-locally-integrable explosion counterexample for Section 6.1 of Lasse Leskelä,
*Information divergences and likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`).

## Main declarations

- **Counting process maps and Poisson process laws**:
  - `countingProcess`, `countingProcess_def`,
    `countingProcess_apply`, `measurable_countingProcess`,
    `coe_countingProcess_of_lt_top`: the $\mathbb{N}$-valued cumulative count
    $X_t = \eta([0, t])$ on $\mathbb{R}_+$, its measurability into the product evaluation
    $\sigma$-algebra on $\mathbb{R}_+ \to \mathbb{N}$, and exact recovery of finite interval counts.
  - `extCountingProcess`, `extCountingProcess_def`,
    `extCountingProcess_apply`,
    `measurable_extCountingProcess`: the extended $[0, \infty]$-valued cumulative
    count $t \mapsto \eta([0, t])$ and its measurability.
  - `poissonProcessLaw`, `poissonProcessLaw_def`,
    `extPoissonProcessLaw`, `extPoissonProcessLaw_def`:
    pushforward laws of a Poisson point pattern under `countingProcess` and `extCountingProcess`.
- **Locally finite point patterns, càdlàg counting paths, and measurable bijection**:
  - `locallyFinitePointPatterns`,
    `measurableSet_locallyFinitePointPatterns`,
    `LocallyFinitePointPattern`,
    `ae_mem_locallyFinitePointPatterns_poissonPPLaw`,
    `poissonPPLaw_locallyFinitePointPatterns_eq_one`: the measurable event of
    point patterns finite on bounded initial intervals $[0, t]$ and its full mass under locally
    finite intensities.
  - `IsCadlagCountingPath`,
    `IsCadlagCountingPath.exists_tendsto_nhdsLT`,
    `CadlagCountingPath`: monotone right-continuous $\mathbb{N}$-valued paths on
    $\mathbb{R}_+$ and automatic existence of left limits at all $t > 0$.
  - `countingProcessEquiv`, `countingProcessEquiv_def`,
    `countingProcessEquiv_apply`,
    `countingProcessEquiv_symm_apply_Iic`,
    `countingProcessEquiv_symm_apply_Ioc`: measurable bijection between
    `LocallyFinitePointPattern` and `CadlagCountingPath` reconstructed via initial-atom plus
    Stieltjes measure.
- **Divergence preservation for locally finite intensities**:
  - `renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_poissonProcessLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_poissonProcessLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_poissonProcessLaw_eq_ehellingerDist_poissonPPLaw`:
    equality of Rényi, Kullback–Leibler, and Hellinger divergences of `poissonProcessLaw` with
    those of `poissonPPLaw` for locally finite intensity measures on $\mathbb{R}_+$.
  - `renyiDiv_extPoissonProcessLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_extPoissonProcessLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_extPoissonProcessLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_extPoissonProcessLaw_eq_ehellingerDist_poissonPPLaw`:
    corresponding divergence preservation for `extPoissonProcessLaw`.
- **Local integrability characterization and non-locally-integrable explosion disproof**:
  - `isLocallyFiniteMeasure_withDensity_nnvolume_iff`: characterization of
    local finiteness of $f(t) \, dt$ on $\mathbb{R}_+$ by $\int_0^t f(s) \, ds < \infty$ for all
    $t \ge 0$.
  - `ae_Iic_eq_top_poissonPPLaw_of_forall_pos_Iic_eq_top`,
    `poissonProcessLaw_eq_dirac_zero_of_forall_pos_Iic_eq_top`,
    `extPoissonProcessLaw_eq_dirac_of_forall_pos_Iic_eq_top`,
    `exists_nonLocallyIntegrable_poissonProcessLaw_eq_and_tsallisDiv_pos`:
    almost-sure immediate explosion and collapse of both `poissonProcessLaw` and
    `extPoissonProcessLaw` to point masses when $\lambda(\{0\}) = 0$ and
    $\lambda([0, t]) = \infty$ for all $t > 0$, refuting the unamended Section 6.1 divergence
    formulas without local integrability.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`):
  - Section 6.1 (`\label{sec:PoissonProcesses}`, `\label{eq:CountingProcess}`, `lines 1333–1348`):
    `countingProcess`, `extCountingProcess`,
    `poissonProcessLaw`, `extPoissonProcessLaw`.
  - Section 6.1 (`\label{the:PoissonProcessRenyi}`, proof `lines 1385–1400`):
    `LocallyFinitePointPattern`, `IsCadlagCountingPath`,
    `CadlagCountingPath`, `countingProcessEquiv`,
    `renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_poissonProcessLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_poissonProcessLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_poissonProcessLaw_eq_ehellingerDist_poissonPPLaw`,
    `renyiDiv_extPoissonProcessLaw_eq_renyiDiv_poissonPPLaw`,
    `klDiv_extPoissonProcessLaw_eq_klDiv_poissonPPLaw`,
    `ehellingerSq_extPoissonProcessLaw_eq_ehellingerSq_poissonPPLaw`,
    `ehellingerDist_extPoissonProcessLaw_eq_ehellingerDist_poissonPPLaw`.

## Formalization notes

- **Section 6.1, Theorem 6.1 (`\label{the:PoissonProcessRenyi}`, lines 1333–1400 of
  `arXiv:2404.00294v2`)**: The source defines a Poisson process for an arbitrary $\sigma$-finite
  intensity measure $\lambda$ on $\mathbb{R}_+$ via $X_t = \eta([0, t])$ (`lines 1333–1348`) and
  states at `lines 1358–1384` (compare Section 6.4 `line 1521`) that for
  any inhomogeneous Poisson processes with intensity functions $f, g \colon \mathbb{R}_+ \to
  \mathbb{R}_+$, $\mathrm{KL}(\mathrm{Law}(X) \Vert \mathrm{Law}(Y))$,
  $D_\alpha(\mathrm{Law}(X) \Vert \mathrm{Law}(Y))$, and
  $H(\mathrm{Law}(X), \mathrm{Law}(Y))$ are given by the Tsallis density integrals over
  $(0, \infty)$, arguing at `lines 1386–1388` that $\eta \mapsto X$ maps $N(\mathbb{R}_+)$
  bijectively onto càdlàg paths $F(\mathbb{R}_+, \mathbb{Z}_+)$. Without local integrability
  ($\int_0^t f(s) \, ds < \infty$ and $\int_0^t g(s) \, ds < \infty$ for all $t \in \mathbb{R}_+$,
  equivalently local finiteness of $\lambda(dt) = f(t) \, dt$ and $\mu(dt) = g(t) \, dt$), both the
  càdlàg path bijection and the divergence formulas fail even if $X_t = \eta([0, t])$ is allowed to
  take extended values in $[0, \infty]$: taking $f(t) = g(t) = t^{-1}$ on $(0, 1]$, $f(t) = 1$ and
  $g(t) = 2$ on $(1, 2]$, and $f(t) = g(t) = 0$ elsewhere defines $\sigma$-finite intensity
  measures $\lambda, \mu$ on $\mathbb{R}_+$ under which almost surely $\eta([0, 0]) = 0$ and
  $\eta([0, t]) = \infty$ for every $t > 0$. Consequently $\mathrm{Law}(X) = \mathrm{Law}(Y)$ under
  both `poissonProcessLaw` and `extPoissonProcessLaw` (so their Kullback–Leibler, Rényi, and
  Hellinger divergences all vanish), whereas $0 < T_\alpha(\lambda \Vert \mu) < \infty$ for every
  $\alpha > 0$ and $0 < H(\lambda, \mu) < \infty$
  (`exists_nonLocallyIntegrable_poissonProcessLaw_eq_and_tsallisDiv_pos`). Under
  local finiteness of $\lambda$ and $\mu$, `poissonPPLaw` concentrates on
  `locallyFinitePointPatterns`, where `countingProcessEquiv`
  establishes the measurable bijection onto `CadlagCountingPath` and preserves all
  divergences.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology


/-! ### 1. Counting process maps and Poisson process pushforward laws -/

section CountingProcessMaps

/-- The $\mathbb{N}$-valued counting process $X_t = \lfloor \eta([0, t]) \rfloor_+$ of a point
pattern $\eta$ on $\mathbb{R}_+$, which coincides with $\eta([0, t])$ when $\eta([0, t]) < \infty$
and defaults to $0$ when $\eta([0, t]) = \infty$. -/
def countingProcess (η : PointPattern ℝ≥0) (t : ℝ≥0) : ℕ :=
  ⌊(η.1 (Set.Iic t)).toNNReal⌋₊

/-- Defining equation for `countingProcess`. -/
theorem countingProcess_def (η : PointPattern ℝ≥0) :
    countingProcess η = fun t ↦ ⌊(η.1 (Set.Iic t)).toNNReal⌋₊ :=
  (rfl)

@[simp, grind =]
theorem countingProcess_apply (η : PointPattern ℝ≥0) (t : ℝ≥0) :
    countingProcess η t = ⌊(η.1 (Set.Iic t)).toNNReal⌋₊ :=
  (rfl)

/-- The counting process map `countingProcess : PointPattern ℝ≥0 → (ℝ≥0 → ℕ)` is measurable with
respect to the Giry evaluation $\sigma$-algebra on `PointPattern ℝ≥0` and the product evaluation
$\sigma$-algebra on `ℝ≥0 → ℕ`. -/
@[fun_prop]
theorem measurable_countingProcess : Measurable countingProcess := by
  rw [measurable_pi_iff]
  intro t
  have hfloor : Measurable (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) := by fun_prop
  simpa only [countingProcess_apply, ← PointPattern.eval_def, Function.comp_def] using
    hfloor.comp (measurable_eval (B := Set.Iic t) measurableSet_Iic)

/-- Whenever a point pattern $\eta$ assigns finite mass to $[0, t]$, casting `countingProcess η t`
back to `ℝ≥0∞` recovers $\eta([0, t])$ exactly. -/
theorem coe_countingProcess_of_lt_top {η : PointPattern ℝ≥0} {t : ℝ≥0}
    (hfin : η.1 (Set.Iic t) < ∞) :
    (countingProcess η t : ℝ≥0∞) = η.1 (Set.Iic t) := by
  obtain ⟨n, hn⟩ := η.2.isIntegerValued.exists_eq_natCast measurableSet_Iic hfin
  simp [countingProcess_apply, hn]

/-- The extended $[0, \infty]$-valued counting process $X_t = \eta([0, t])$ of a point pattern
$\eta$ on $\mathbb{R}_+$. -/
def extCountingProcess (η : PointPattern ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  η.1 (Set.Iic t)

/-- Defining equation for `extCountingProcess`. -/
theorem extCountingProcess_def (η : PointPattern ℝ≥0) :
    extCountingProcess η = fun t ↦ η.1 (Set.Iic t) :=
  (rfl)

@[simp, grind =]
theorem extCountingProcess_apply (η : PointPattern ℝ≥0) (t : ℝ≥0) :
    extCountingProcess η t = η.1 (Set.Iic t) :=
  (rfl)

/-- The extended counting process map `extCountingProcess : PointPattern ℝ≥0 → (ℝ≥0 → ℝ≥0∞)` is
measurable with respect to the product evaluation $\sigma$-algebra on `ℝ≥0 → ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_extCountingProcess : Measurable extCountingProcess :=
  measurable_pi_iff.mpr fun t ↦ by
    simpa only [extCountingProcess_apply, ← PointPattern.eval_def] using
      measurable_eval (B := Set.Iic t) measurableSet_Iic

/-- The law $\mathrm{Law}(X) = P_\lambda \circ \mathrm{cou}^{-1}$ on $\mathbb{R}_+ \to \mathbb{N}$
of the $\mathbb{N}$-valued Poisson counting process with $\sigma$-finite intensity measure
$\lambda$ on $\mathbb{R}_+$. -/
def poissonProcessLaw (la : Measure ℝ≥0) [SigmaFinite la] : Measure (ℝ≥0 → ℕ) :=
  (poissonPPLaw la).map countingProcess

/-- Defining equation for `poissonProcessLaw`. -/
theorem poissonProcessLaw_def (la : Measure ℝ≥0) [SigmaFinite la] :
    poissonProcessLaw la = (poissonPPLaw la).map countingProcess :=
  (rfl)

/-- `poissonProcessLaw la` is a probability measure on `ℝ≥0 → ℕ` for any $\sigma$-finite intensity
measure `la` on `ℝ≥0`. -/
instance instIsProbabilityMeasurePoissonProcessLaw (la : Measure ℝ≥0) [SigmaFinite la] :
    IsProbabilityMeasure (poissonProcessLaw la) :=
  ⟨by rw [poissonProcessLaw_def, Measure.map_apply measurable_countingProcess .univ]; simp⟩

/-- The law on $\mathbb{R}_+ \to [0, \infty]$ of the extended counting process $t \mapsto
\eta([0, t])$ of a Poisson point pattern with $\sigma$-finite intensity measure $\lambda$ on
$\mathbb{R}_+$. -/
def extPoissonProcessLaw (la : Measure ℝ≥0) [SigmaFinite la] : Measure (ℝ≥0 → ℝ≥0∞) :=
  (poissonPPLaw la).map extCountingProcess

/-- Defining equation for `extPoissonProcessLaw`. -/
theorem extPoissonProcessLaw_def (la : Measure ℝ≥0) [SigmaFinite la] :
    extPoissonProcessLaw la = (poissonPPLaw la).map extCountingProcess :=
  (rfl)

/-- `extPoissonProcessLaw la` is a probability measure on `ℝ≥0 → ℝ≥0∞` for any $\sigma$-finite
intensity measure `la` on `ℝ≥0`. -/
instance instIsProbabilityMeasureExtPoissonProcessLaw (la : Measure ℝ≥0) [SigmaFinite la] :
    IsProbabilityMeasure (extPoissonProcessLaw la) :=
  ⟨by rw [extPoissonProcessLaw_def, Measure.map_apply measurable_extCountingProcess .univ]; simp⟩

end CountingProcessMaps

/-! ### 2. Locally finite point patterns, càdlàg counting paths, and measurable bijection -/

section PathSpaceBijection

/-- The measurable subset of point patterns on $\mathbb{R}_+$ assigning finite mass to every
bounded initial interval $[0, t]$. -/
def locallyFinitePointPatterns : Set (PointPattern ℝ≥0) :=
  {η | ∀ t : ℝ≥0, η.1 (Set.Iic t) < ∞}

/-- Defining equation for `locallyFinitePointPatterns`. -/
theorem locallyFinitePointPatterns_def :
    locallyFinitePointPatterns = {η : PointPattern ℝ≥0 | ∀ t : ℝ≥0, η.1 (Set.Iic t) < ∞} :=
  (rfl)

@[simp, grind =]
theorem mem_locallyFinitePointPatterns_iff {η : PointPattern ℝ≥0} :
    η ∈ locallyFinitePointPatterns ↔ ∀ t : ℝ≥0, η.1 (Set.Iic t) < ∞ :=
  Iff.rfl

/-- `locallyFinitePointPatterns` is a measurable subset of `PointPattern ℝ≥0`, since finiteness on
all $[0, t]$ is equivalent to finiteness on $[0, n]$ for all $n \in \mathbb{N}$. -/
@[measurability]
theorem measurableSet_locallyFinitePointPatterns :
    MeasurableSet locallyFinitePointPatterns := by
  have heq : locallyFinitePointPatterns =
      ⋂ n : ℕ, {η : PointPattern ℝ≥0 | PointPattern.eval (Set.Iic (n : ℝ≥0)) η < ∞} := by
    ext η
    simp only [mem_locallyFinitePointPatterns_iff, mem_iInter, mem_ofPred_eq,
      PointPattern.eval_def]
    refine ⟨fun h n ↦ h n, fun h t ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (measure_mono (Set.Iic_subset_Iic.mpr hn)).trans_lt (h n)
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt (measurable_eval measurableSet_Iic) measurable_const

/-- The subspace of locally finite point patterns on $\mathbb{R}_+$, equipped with the trace Giry
evaluation $\sigma$-algebra. -/
abbrev LocallyFinitePointPattern : Type :=
  {η : PointPattern ℝ≥0 // η ∈ locallyFinitePointPatterns}

/-- Defining equation for `LocallyFinitePointPattern`. -/
theorem locallyFinitePointPattern_def :
    LocallyFinitePointPattern = {η : PointPattern ℝ≥0 // η ∈ locallyFinitePointPatterns} :=
  (rfl)

/-- For any locally finite intensity measure `la` on `ℝ≥0`, almost every point pattern sampled from
`poissonPPLaw la` lies in `locallyFinitePointPatterns`. -/
theorem ae_mem_locallyFinitePointPatterns_poissonPPLaw (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] :
    ∀ᵐ η ∂poissonPPLaw la, η ∈ locallyFinitePointPatterns := by
  have hfin (n : ℕ) : la (Set.Iic (n : ℝ≥0)) < ∞ := by
    have hIcc : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by
      ext t
      simp
    rw [hIcc]
    exact isCompact_Icc.measure_lt_top
  filter_upwards [ae_forall_lt_top_poissonPPLaw la hfin] with η hη t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (measure_mono (Set.Iic_subset_Iic.mpr hn)).trans_lt (hη n)

/-- For any locally finite intensity measure `la` on `ℝ≥0`, `poissonPPLaw la` assigns full
probability `1` to `locallyFinitePointPatterns`. -/
theorem poissonPPLaw_locallyFinitePointPatterns_eq_one (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] :
    poissonPPLaw la locallyFinitePointPatterns = 1 :=
  (prob_compl_eq_zero_iff measurableSet_locallyFinitePointPatterns).mp
    (ae_iff.mp (ae_mem_locallyFinitePointPatterns_poissonPPLaw la))

/-- Predicate characterizing nondecreasing right-continuous $\mathbb{N}$-valued paths on
$\mathbb{R}_+$; since the codomain $\mathbb{N}$ is discrete and bounded below, monotonicity
automatically guarantees left limits at every $t > 0$. -/
def IsCadlagCountingPath (X : ℝ≥0 → ℕ) : Prop :=
  Monotone X ∧ ∀ t : ℝ≥0, ContinuousWithinAt X (Set.Ici t) t

/-- Defining characterization of `IsCadlagCountingPath`. -/
theorem isCadlagCountingPath_def (X : ℝ≥0 → ℕ) :
    IsCadlagCountingPath X ↔ Monotone X ∧ ∀ t : ℝ≥0, ContinuousWithinAt X (Set.Ici t) t :=
  Iff.rfl

@[simp, grind =]
theorem isCadlagCountingPath_iff {X : ℝ≥0 → ℕ} :
    IsCadlagCountingPath X ↔ Monotone X ∧ ∀ t : ℝ≥0, ContinuousWithinAt X (Set.Ici t) t :=
  Iff.rfl

private lemma exists_tendsto_nhdsLT_of_monotone {X : ℝ≥0 → ℕ} (hmono : Monotone X)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ l : ℕ, Tendsto X (𝓝[<] t) (𝓝 l) := by
  let s : Set ℕ := X '' Set.Iio t
  have hs_ne : s.Nonempty := ⟨X 0, 0, ht, rfl⟩
  have hs_bdd : BddAbove s := ⟨X t, by rintro _ ⟨u, hu, rfl⟩; exact hmono hu.le⟩
  obtain ⟨u₀, hu₀, hXu₀⟩ := Nat.sSup_mem hs_ne hs_bdd
  refine ⟨sSup s, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hu₀] with u hu
  apply le_antisymm
  · rw [← hXu₀]
    exact hmono hu.1.le
  · exact le_csSup hs_bdd ⟨u, hu.2, rfl⟩

/-- Every càdlàg counting path $X \colon \mathbb{R}_+ \to \mathbb{N}$ possesses a finite left limit
$\lim_{s \uparrow t} X_s \in \mathbb{N}$ at every strictly positive time $t > 0$. -/
theorem IsCadlagCountingPath.exists_tendsto_nhdsLT {X : ℝ≥0 → ℕ}
    (hX : IsCadlagCountingPath X) {t : ℝ≥0} (ht : 0 < t) :
    ∃ l : ℕ, Tendsto X (𝓝[<] t) (𝓝 l) :=
  exists_tendsto_nhdsLT_of_monotone hX.1 ht

/-- The space $F(\mathbb{R}_+, \mathbb{Z}_+)$ of càdlàg counting paths on $\mathbb{R}_+$, carrying
the subspace measurable structure induced from the product evaluation $\sigma$-algebra on
$\mathbb{R}_+ \to \mathbb{N}$. -/
abbrev CadlagCountingPath : Type :=
  {X : ℝ≥0 → ℕ // IsCadlagCountingPath X}

/-- Defining equation for `CadlagCountingPath`. -/
theorem cadlagCountingPath_def :
    CadlagCountingPath = {X : ℝ≥0 → ℕ // IsCadlagCountingPath X} :=
  (rfl)

private lemma isCadlagCountingPath_countingProcess (η : LocallyFinitePointPattern) :
    IsCadlagCountingPath (countingProcess η.1) := by
  have hcoe (t : ℝ≥0) : (countingProcess η.1 t : ℝ≥0∞) = η.1.1 (Set.Iic t) :=
    coe_countingProcess_of_lt_top (η.2 t)
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · exact Nat.cast_le (α := ℝ≥0∞).mp
      (by rw [hcoe s, hcoe t]; exact measure_mono (Set.Iic_subset_Iic.mpr hst))
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    have hlim : Tendsto (fun s : ℝ≥0 ↦ η.1.1 (Set.Iic s)) (𝓝[>] t) (𝓝 (η.1.1 (Set.Iic t))) :=
      tendsto_measure_Iic_nhdsGT ⟨t + 1, lt_add_one t, (η.2 (t + 1)).ne⟩
    have hreal : Tendsto (fun s : ℝ≥0 ↦ (countingProcess η.1 s : ℝ)) (𝓝[>] t)
        (𝓝 (countingProcess η.1 t : ℝ)) := by
      have h1 := (ENNReal.tendsto_toReal (η.2 t).ne).comp hlim
      simpa only [Function.comp_def, ← hcoe, ENNReal.toReal_natCast] using h1
    have hev : ∀ᶠ s in 𝓝[>] t, countingProcess η.1 s = countingProcess η.1 t := by
      filter_upwards [Metric.tendsto_nhds.mp hreal (1 / 2) (by positivity)] with s hs
      rw [Real.dist_eq] at hs
      have hlt1 : (countingProcess η.1 s : ℝ) < (countingProcess η.1 t : ℝ) + 1 := by
        linarith [(abs_lt.mp hs).2]
      have hgt1 : (countingProcess η.1 t : ℝ) < (countingProcess η.1 s : ℝ) + 1 := by
        linarith [(abs_lt.mp hs).1]
      have hle1 : countingProcess η.1 s < countingProcess η.1 t + 1 := by exact_mod_cast hlt1
      have hle2 : countingProcess η.1 t < countingProcess η.1 s + 1 := by exact_mod_cast hgt1
      omega
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ hs.symm)

private def cadlagStieltjes (X : CadlagCountingPath) : StieltjesFunction ℝ≥0 where
  toFun t := (X.1 t : ℝ)
  mono' _ _ h := Nat.cast_le.mpr (X.2.1 h)
  right_continuous' t :=
    (continuous_of_discreteTopology (f := fun n : ℕ ↦ (n : ℝ))).continuousAt
      |>.comp_continuousWithinAt (X.2.2 t)

private def measureOfCadlag (X : CadlagCountingPath) : Measure ℝ≥0 :=
  (X.1 0 : ℝ≥0∞) • Measure.dirac (0 : ℝ≥0) + (cadlagStieltjes X).measure

private lemma measureOfCadlag_Iic (X : CadlagCountingPath) (t : ℝ≥0) :
    measureOfCadlag X (Set.Iic t) = (X.1 t : ℝ≥0∞) := by
  have h0t : (0 : ℝ≥0) ≤ t := zero_le
  have h0le : X.1 0 ≤ X.1 t := X.2.1 h0t
  have hsub : (X.1 t : ℝ) - (X.1 0 : ℝ) = ((X.1 t - X.1 0 : ℕ) : ℝ) :=
    (Nat.cast_sub h0le).symm
  simp only [measureOfCadlag, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr h0t),
    Pi.one_apply, mul_one, StieltjesFunction.measure_Iic_nnreal, cadlagStieltjes, hsub,
    ENNReal.ofReal_natCast]
  exact_mod_cast Nat.add_sub_of_le h0le

private lemma measureOfCadlag_Ioc (X : CadlagCountingPath) (a b : ℝ≥0) :
    measureOfCadlag X (Set.Ioc a b) = ((X.1 b - X.1 a : ℕ) : ℝ≥0∞) := by
  have h0not : (0 : ℝ≥0) ∉ Set.Ioc a b := fun h ↦ not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ a) h.1
  simp only [measureOfCadlag, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem h0not, mul_zero, zero_add,
    StieltjesFunction.measure_Ioc, cadlagStieltjes]
  by_cases hab : a ≤ b
  · rw [← Nat.cast_sub (X.2.1 hab), ENNReal.ofReal_natCast]
  · have hba : X.1 b ≤ X.1 a := X.2.1 (le_of_not_ge hab)
    simp [Nat.sub_eq_zero_of_le hba, ENNReal.ofReal_eq_zero, hba]

private lemma isPointPattern_measureOfCadlag (X : CadlagCountingPath) :
    IsPointPattern (measureOfCadlag X) := by
  have hint_st : (cadlagStieltjes X).measure.IsIntegerValued :=
    (cadlagStieltjes X).isIntegerValued_measure fun t ↦
      ⟨X.1 t - X.1 0, (Nat.cast_sub (X.2.1 (zero_le : (0 : ℝ≥0) ≤ t))).symm⟩
  have hint_dirac : ((X.1 0 : ℝ≥0∞) • Measure.dirac (0 : ℝ≥0)).IsIntegerValued :=
    (Measure.isIntegerValued_smul_dirac_iff _ _).mpr (.inl ⟨X.1 0, rfl⟩)
  have hint : (measureOfCadlag X).IsIntegerValued := hint_dirac.add hint_st
  let B : ℕ → Set ℝ≥0 := fun n ↦ Set.Iic (n : ℝ≥0)
  have hBmeas : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_Iic
  have hcover : ⋃ n, B n = Set.univ := by
    ext t
    simp only [B, mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge t
  have hdecomp : measureOfCadlag X =
      Measure.sum (fun n ↦ (measureOfCadlag X).restrict (disjointed B n)) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed B) (MeasurableSet.disjointed hBmeas),
      iUnion_disjointed, hcover, Measure.restrict_univ]
  rw [hdecomp]
  refine IsPointPattern.sum fun n ↦ ?_
  have hfin_n : measureOfCadlag X (disjointed B n) < ∞ :=
    (measure_mono (disjointed_subset B n)).trans_lt
      (by simp [B, measureOfCadlag_Iic])
  let _ : IsFiniteMeasure ((measureOfCadlag X).restrict (disjointed B n)) :=
    isFiniteMeasure_restrict.mpr hfin_n.ne
  exact isPointPattern_of_isFiniteMeasure hint.restrict

private lemma measurable_measureOfCadlag : Measurable measureOfCadlag := by
  refine Measurable.measure_of_isPiSystem_of_iUnion
    (C := Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0))
    (B := fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ≥0)))
    isPiSystem_Iic (fun _ ↦ Set.mem_range_self _) ?_ ?_ ?_
  · ext t
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge t
  · intro X n
    simp [measureOfCadlag_Iic]
  · rintro _ ⟨t, rfl⟩
    simp only [measureOfCadlag_Iic]
    exact Measurable.of_discrete.comp ((measurable_pi_apply t).comp measurable_subtype_coe)

/-- Measurable bijection between `LocallyFinitePointPattern` and `CadlagCountingPath` sending a
locally finite point pattern $\eta$ on $\mathbb{R}_+$ to its cumulative counting path
$t \mapsto \eta([0, t])$ and reconstructing $\eta$ as $X_0 \delta_0 + dX$. -/
def countingProcessEquiv : LocallyFinitePointPattern ≃ᵐ CadlagCountingPath where
  toFun η := ⟨countingProcess η.1, isCadlagCountingPath_countingProcess η⟩
  invFun X := ⟨⟨measureOfCadlag X, isPointPattern_measureOfCadlag X⟩,
    fun t ↦ by simp [measureOfCadlag_Iic]⟩
  left_inv η := by
    apply Subtype.ext
    apply Subtype.ext
    refine Measure.ext_of_Iic' _ _ (fun t ↦ by simp [measureOfCadlag_Iic]) fun t ↦ ?_
    simpa only [measureOfCadlag_Iic] using coe_countingProcess_of_lt_top (η.2 t)
  right_inv X := by
    apply Subtype.ext
    funext t
    simp [countingProcess_apply, measureOfCadlag_Iic]
  measurable_toFun := (measurable_countingProcess.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := measurable_measureOfCadlag.subtype_mk.subtype_mk

/-- Defining forward-map equation for `countingProcessEquiv`. -/
theorem countingProcessEquiv_def (η : LocallyFinitePointPattern) :
    (countingProcessEquiv η : ℝ≥0 → ℕ) = countingProcess η.1 :=
  (rfl)

@[simp, grind =]
theorem countingProcessEquiv_apply (η : LocallyFinitePointPattern) (t : ℝ≥0) :
    (countingProcessEquiv η).1 t = countingProcess η.1 t :=
  (rfl)

/-- Evaluating the inverse of `countingProcessEquiv` at `X : CadlagCountingPath` on any closed
initial interval $[0, t]$ recovers `(X.1 t : ℝ≥0∞)`. -/
@[simp, grind =]
theorem countingProcessEquiv_symm_apply_Iic (X : CadlagCountingPath) (t : ℝ≥0) :
    (countingProcessEquiv.symm X).1.1 (Set.Iic t) = (X.1 t : ℝ≥0∞) :=
  measureOfCadlag_Iic X t

/-- Evaluating the inverse of `countingProcessEquiv` at `X : CadlagCountingPath` on any half-open
interval $(a, b]$ recovers the path increment `((X.1 b - X.1 a : ℕ) : ℝ≥0∞)`. -/
theorem countingProcessEquiv_symm_apply_Ioc (X : CadlagCountingPath) (a b : ℝ≥0) :
    (countingProcessEquiv.symm X).1.1 (Set.Ioc a b) = ((X.1 b - X.1 a : ℕ) : ℝ≥0∞) :=
  measureOfCadlag_Ioc X a b

end PathSpaceBijection

/-! ### 3. Divergence preservation under `poissonProcessLaw` and `extPoissonProcessLaw` -/

section DivergencePreservation

private lemma comap_countingProcess_comp_val :
    (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (countingProcess ∘ Subtype.val) inferInstance := by
  have heq : (countingProcess ∘ (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)) =
      (Subtype.val : CadlagCountingPath → ℝ≥0 → ℕ) ∘ countingProcessEquiv := rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  change (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
    MeasurableSpace.comap countingProcessEquiv (inferInstance : MeasurableSpace CadlagCountingPath)
  apply le_antisymm
  · intro s hs
    exact ⟨countingProcessEquiv.symm ⁻¹' s, countingProcessEquiv.symm.measurable hs, by ext x; simp⟩
  · exact countingProcessEquiv.measurable.comap_le

private lemma comap_extCountingProcess_comp_val :
    (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (extCountingProcess ∘ Subtype.val) inferInstance := by
  apply le_antisymm
  · let trunc : (ℝ≥0 → ℝ≥0∞) → (ℝ≥0 → ℕ) := fun Y t ↦ ⌊(Y t).toNNReal⌋₊
    have htrunc : Measurable trunc :=
      measurable_pi_iff.mpr fun t ↦
        (by fun_prop : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊).comp (measurable_pi_apply t)
    have hcomp : trunc ∘ (extCountingProcess ∘ Subtype.val) =
        (countingProcess ∘ (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)) := rfl
    rw [comap_countingProcess_comp_val, ← hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono htrunc.comap_le
  · exact (measurable_extCountingProcess.comp measurable_subtype_coe).comap_le

private def locallyFinitePoissonPPLaw (la : Measure ℝ≥0) [IsLocallyFiniteMeasure la] :
    Measure LocallyFinitePointPattern :=
  (poissonPPLaw la).comap Subtype.val

private lemma map_val_locallyFinitePoissonPPLaw (la : Measure ℝ≥0) [IsLocallyFiniteMeasure la] :
    (locallyFinitePoissonPPLaw la).map Subtype.val = poissonPPLaw la := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_locallyFinitePointPatterns
  rw [locallyFinitePoissonPPLaw, hemb.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_locallyFinitePointPatterns_poissonPPLaw la)

private instance instIsProbabilityMeasureLocallyFinitePoissonPPLaw (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] :
    IsProbabilityMeasure (locallyFinitePoissonPPLaw la) := by
  have hemb := MeasurableEmbedding.subtype_coe measurableSet_locallyFinitePointPatterns
  refine ⟨?_⟩
  rw [locallyFinitePoissonPPLaw, hemb.comap_apply, image_univ, Subtype.range_coe,
    poissonPPLaw_locallyFinitePointPatterns_eq_one]

private lemma map_countingProcess_locallyFinitePoissonPPLaw (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] :
    (locallyFinitePoissonPPLaw la).map (countingProcess ∘ Subtype.val) = poissonProcessLaw la := by
  rw [← Measure.map_map measurable_countingProcess measurable_subtype_coe,
    map_val_locallyFinitePoissonPPLaw, poissonProcessLaw_def]

private lemma map_extCountingProcess_locallyFinitePoissonPPLaw (la : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] :
    (locallyFinitePoissonPPLaw la).map (extCountingProcess ∘ Subtype.val) =
      extPoissonProcessLaw la := by
  rw [← Measure.map_map measurable_extCountingProcess measurable_subtype_coe,
    map_val_locallyFinitePoissonPPLaw, extPoissonProcessLaw_def]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$ and any extended order
$\alpha \in [0, \infty]$, the Rényi divergence between `poissonProcessLaw la` and
`poissonProcessLaw μ` equals the Rényi divergence between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw (α : ℝ≥0∞)
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.renyiDiv α (poissonProcessLaw la) (poissonProcessLaw μ) =
      InformationTheory.renyiDiv α (poissonPPLaw la) (poissonPPLaw μ) := by
  have hval : (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)
        inferInstance := rfl
  rw [← map_countingProcess_locallyFinitePoissonPPLaw la,
    ← map_countingProcess_locallyFinitePoissonPPLaw μ,
    renyiDiv_map_of_comap α comap_countingProcess_comp_val,
    ← renyiDiv_map_of_comap α hval,
    map_val_locallyFinitePoissonPPLaw la, map_val_locallyFinitePoissonPPLaw μ]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the Kullback–Leibler
divergence between `poissonProcessLaw la` and `poissonProcessLaw μ` equals the Kullback–Leibler
divergence between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem klDiv_poissonProcessLaw_eq_klDiv_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.klDiv (poissonProcessLaw la) (poissonProcessLaw μ) =
      InformationTheory.klDiv (poissonPPLaw la) (poissonPPLaw μ) := by
  simpa only [InformationTheory.renyiDiv_one] using
    renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw 1 la μ

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the squared Hellinger
distance between `poissonProcessLaw la` and `poissonProcessLaw μ` equals the squared Hellinger
distance between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem ehellingerSq_poissonProcessLaw_eq_ehellingerSq_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.ehellingerSq (poissonProcessLaw la) (poissonProcessLaw μ) =
      InformationTheory.ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) := by
  have hval : (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)
        inferInstance := rfl
  rw [← map_countingProcess_locallyFinitePoissonPPLaw la,
    ← map_countingProcess_locallyFinitePoissonPPLaw μ,
    ehellingerSq_map_of_comap comap_countingProcess_comp_val,
    ← ehellingerSq_map_of_comap hval,
    map_val_locallyFinitePoissonPPLaw la, map_val_locallyFinitePoissonPPLaw μ]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the extended Hellinger
distance between `poissonProcessLaw la` and `poissonProcessLaw μ` equals the extended Hellinger
distance between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem ehellingerDist_poissonProcessLaw_eq_ehellingerDist_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    ehellingerDist (poissonProcessLaw la) (poissonProcessLaw μ) =
      ehellingerDist (poissonPPLaw la) (poissonPPLaw μ) := by
  rw [ehellingerDist_def, ehellingerDist_def,
    ehellingerSq_poissonProcessLaw_eq_ehellingerSq_poissonPPLaw]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$ and any extended order
$\alpha \in [0, \infty]$, the Rényi divergence between `extPoissonProcessLaw la` and
`extPoissonProcessLaw μ` equals the Rényi divergence between `poissonPPLaw la` and
`poissonPPLaw μ`. -/
theorem renyiDiv_extPoissonProcessLaw_eq_renyiDiv_poissonPPLaw (α : ℝ≥0∞)
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.renyiDiv α (extPoissonProcessLaw la) (extPoissonProcessLaw μ) =
      InformationTheory.renyiDiv α (poissonPPLaw la) (poissonPPLaw μ) := by
  have hval : (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)
        inferInstance := rfl
  rw [← map_extCountingProcess_locallyFinitePoissonPPLaw la,
    ← map_extCountingProcess_locallyFinitePoissonPPLaw μ,
    renyiDiv_map_of_comap α comap_extCountingProcess_comp_val,
    ← renyiDiv_map_of_comap α hval,
    map_val_locallyFinitePoissonPPLaw la, map_val_locallyFinitePoissonPPLaw μ]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the Kullback–Leibler
divergence between `extPoissonProcessLaw la` and `extPoissonProcessLaw μ` equals the
Kullback–Leibler divergence between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem klDiv_extPoissonProcessLaw_eq_klDiv_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.klDiv (extPoissonProcessLaw la) (extPoissonProcessLaw μ) =
      InformationTheory.klDiv (poissonPPLaw la) (poissonPPLaw μ) := by
  simpa only [InformationTheory.renyiDiv_one] using
    renyiDiv_extPoissonProcessLaw_eq_renyiDiv_poissonPPLaw 1 la μ

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the squared Hellinger
distance between `extPoissonProcessLaw la` and `extPoissonProcessLaw μ` equals the squared
Hellinger distance between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem ehellingerSq_extPoissonProcessLaw_eq_ehellingerSq_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    InformationTheory.ehellingerSq (extPoissonProcessLaw la) (extPoissonProcessLaw μ) =
      InformationTheory.ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) := by
  have hval : (inferInstance : MeasurableSpace LocallyFinitePointPattern) =
      MeasurableSpace.comap (Subtype.val : LocallyFinitePointPattern → PointPattern ℝ≥0)
        inferInstance := rfl
  rw [← map_extCountingProcess_locallyFinitePoissonPPLaw la,
    ← map_extCountingProcess_locallyFinitePoissonPPLaw μ,
    ehellingerSq_map_of_comap comap_extCountingProcess_comp_val,
    ← ehellingerSq_map_of_comap hval,
    map_val_locallyFinitePoissonPPLaw la, map_val_locallyFinitePoissonPPLaw μ]

/-- For locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$, the extended Hellinger
distance between `extPoissonProcessLaw la` and `extPoissonProcessLaw μ` equals the extended
Hellinger distance between `poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem ehellingerDist_extPoissonProcessLaw_eq_ehellingerDist_poissonPPLaw
    (la μ : Measure ℝ≥0) [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    ehellingerDist (extPoissonProcessLaw la) (extPoissonProcessLaw μ) =
      ehellingerDist (poissonPPLaw la) (poissonPPLaw μ) := by
  rw [ehellingerDist_def, ehellingerDist_def,
    ehellingerSq_extPoissonProcessLaw_eq_ehellingerSq_poissonPPLaw]

end DivergencePreservation

/-! ### 4. Local integrability characterization and non-locally-integrable explosion disproof -/

section ExplosionCounterexample

/-- An intensity measure on $\mathbb{R}_+$ with density $f \colon \mathbb{R}_+ \to \mathbb{R}_+$
against half-line Lebesgue measure `TauCeti.nnvolume` is locally finite if and only if
$\int_{[0, t]} f(s) \, ds < \infty$ for every $t \in \mathbb{R}_+$. -/
theorem isLocallyFiniteMeasure_withDensity_nnvolume_iff {f : ℝ≥0 → ℝ≥0} :
    IsLocallyFiniteMeasure (TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))) ↔
      ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞ := by
  let la := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
  refine ⟨fun _ t ↦ ?_, fun hfin ↦ ⟨fun t ↦ ?_⟩⟩
  · rw [← withDensity_apply _ measurableSet_Iic]
    have hIcc : Set.Iic t = Set.Icc 0 t := by ext s; simp
    rw [hIcc]
    exact isCompact_Icc.measure_lt_top
  · refine ⟨Set.Iic (t + 1), Iic_mem_nhds (lt_add_one t), ?_⟩
    rw [withDensity_apply _ measurableSet_Iic]
    exact hfin (t + 1)

/-- If a $\sigma$-finite intensity measure $\lambda$ on $\mathbb{R}_+$ satisfies
$\lambda(\{0\}) = 0$ and $\lambda([0, t]) = \infty$ for every $t > 0$, then under
`poissonPPLaw la` almost every point pattern satisfies $\eta([0, 0]) = 0$ and
$\eta([0, t]) = \infty$ for all $t > 0$. -/
theorem ae_Iic_eq_top_poissonPPLaw_of_forall_pos_Iic_eq_top {la : Measure ℝ≥0} [SigmaFinite la]
    (h0 : la {0} = 0) (htop : ∀ t : ℝ≥0, 0 < t → la (Set.Iic t) = ∞) :
    ∀ᵐ η ∂poissonPPLaw la, η.1 (Set.Iic 0) = 0 ∧ ∀ t : ℝ≥0, 0 < t → η.1 (Set.Iic t) = ∞ := by
  have hIic0 : Set.Iic (0 : ℝ≥0) = {0} := by ext t; simp
  have hla0 : la (Set.Iic 0) = 0 := by rw [hIic0, h0]
  have hlaw0 := (isPoissonRandomMeasure_poissonPPLaw la).hasLaw (A := Set.Iic 0)
    measurableSet_Iic (by simp [hla0])
  have hmap0 : (poissonPPLaw la).map (fun η ↦ η.1 (Set.Iic 0)) = Measure.dirac 0 := by
    rw [hlaw0.map_eq, hla0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero]
  have hae0 : ∀ᵐ η ∂poissonPPLaw la, η.1 (Set.Iic 0) = 0 := by
    have hdirac : ∀ᵐ x ∂(Measure.dirac (0 : ℝ≥0∞)), x = 0 := by simp
    rwa [← hmap0, ae_map_iff hlaw0.aemeasurable (measurableSet_singleton 0)] at hdirac
  have hae_seq : ∀ᵐ η ∂poissonPPLaw la,
      ∀ n : ℕ, η.1 (Set.Iic (1 / ((n : ℝ≥0) + 1))) = ∞ := by
    rw [ae_all_iff]
    intro n
    exact (isPoissonRandomMeasure_poissonPPLaw la).ae_eq_top measurableSet_Iic
      (htop _ (by positivity))
  filter_upwards [hae0, hae_seq] with η hη0 hηseq
  refine ⟨hη0, fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
  have hpos_n : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have hle : 1 / ((n : ℝ≥0) + 1) ≤ t := by
    rw [div_le_iff₀ hpos_n]
    have hlt : t⁻¹ < (n : ℝ≥0) + 1 := hn.trans (lt_add_one _)
    have hmul := mul_lt_mul_of_pos_left hlt ht
    rw [mul_inv_cancel₀ ht.ne'] at hmul
    exact hmul.le
  exact top_le_iff.mp ((hηseq n).symm.trans_le (measure_mono (Set.Iic_subset_Iic.mpr hle)))

/-- If a $\sigma$-finite intensity measure $\lambda$ on $\mathbb{R}_+$ satisfies
$\lambda(\{0\}) = 0$ and $\lambda([0, t]) = \infty$ for every $t > 0$, then `poissonProcessLaw la`
collapses to the Dirac point mass at the identically zero path `0 : ℝ≥0 → ℕ`. -/
theorem poissonProcessLaw_eq_dirac_zero_of_forall_pos_Iic_eq_top {la : Measure ℝ≥0} [SigmaFinite la]
    (h0 : la {0} = 0) (htop : ∀ t : ℝ≥0, 0 < t → la (Set.Iic t) = ∞) :
    poissonProcessLaw la = Measure.dirac 0 := by
  rw [poissonProcessLaw_def]
  have hae : countingProcess =ᵐ[poissonPPLaw la] fun _ ↦ (0 : ℝ≥0 → ℕ) := by
    filter_upwards [ae_Iic_eq_top_poissonPPLaw_of_forall_pos_Iic_eq_top h0 htop] with η ⟨hη0, hηt⟩
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [countingProcess_apply, hη0]
    · simp [countingProcess_apply, hηt t (pos_iff_ne_zero.mpr ht)]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- If a $\sigma$-finite intensity measure $\lambda$ on $\mathbb{R}_+$ satisfies
$\lambda(\{0\}) = 0$ and $\lambda([0, t]) = \infty$ for every $t > 0$, then
`extPoissonProcessLaw la` collapses to the Dirac point mass at the deterministic path taking value
`0` at `0` and `∞` at every `t > 0`. -/
theorem extPoissonProcessLaw_eq_dirac_of_forall_pos_Iic_eq_top {la : Measure ℝ≥0} [SigmaFinite la]
    (h0 : la {0} = 0) (htop : ∀ t : ℝ≥0, 0 < t → la (Set.Iic t) = ∞) :
    extPoissonProcessLaw la = Measure.dirac (fun t : ℝ≥0 ↦ if t = 0 then (0 : ℝ≥0∞) else ∞) := by
  let Y₀ : ℝ≥0 → ℝ≥0∞ := fun t ↦ if t = 0 then 0 else ∞
  rw [extPoissonProcessLaw_def]
  have hae : extCountingProcess =ᵐ[poissonPPLaw la] fun _ ↦ Y₀ := by
    filter_upwards [ae_Iic_eq_top_poissonPPLaw_of_forall_pos_Iic_eq_top h0 htop] with η ⟨hη0, hηt⟩
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Y₀, extCountingProcess_apply, hη0]
    · simp [Y₀, extCountingProcess_apply, ht, hηt t (pos_iff_ne_zero.mpr ht)]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

private lemma withDensity_nnvolume_Iic_eq_top_of_inv_on_Ioc {φ : ℝ≥0 → ℝ≥0}
    (hφ : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, φ s = s⁻¹) {t : ℝ≥0} (ht : 0 < t) :
    TauCeti.nnvolume.withDensity (fun s ↦ (φ s : ℝ≥0∞)) (Set.Iic t) = ∞ := by
  let ν := TauCeti.nnvolume.withDensity (fun s ↦ (φ s : ℝ≥0∞))
  let r : ℝ≥0 := min t 1
  have hr : 0 < r := lt_min ht zero_lt_one
  have hrt : r ≤ t := min_le_left t 1
  have hr1 : r ≤ 1 := min_le_right t 1
  let J : ℕ → Set ℝ≥0 := fun k ↦ Set.Ioc (r / 2 ^ (k + 1)) (r / 2 ^ k)
  have hJ_meas (k : ℕ) : MeasurableSet (J k) := measurableSet_Ioc
  have hJ_disj : Pairwise (Disjoint on J) := by
    have hanti : ∀ {i j : ℕ}, i < j → Disjoint (J i) (J j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro s hsi hsj
      have hpow : (2 : ℝ≥0) ^ (i + 1) ≤ 2 ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hij
      have hle : r / 2 ^ j ≤ r / 2 ^ (i + 1) :=
        div_le_div_of_nonneg_left hr.le (by positivity) hpow
      exact not_lt_of_ge (hsj.2.trans hle) hsi.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hanti h
    · exact (hanti h).symm
  have hJ_sub : ⋃ k : ℕ, J k ⊆ Set.Iic t := by
    refine Set.iUnion_subset fun k s hs ↦ Set.mem_Iic.mpr ?_
    have hle_r : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    exact hs.2.trans (hle_r.trans hrt)
  have hJ_half (k : ℕ) : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ν (J k) := by
    have hlen : r / 2 ^ k - r / 2 ^ (k + 1) = r / 2 ^ (k + 1) := by
      refine tsub_eq_of_eq_add ?_
      have h2k : (2 : ℝ≥0) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      rw [pow_succ]
      field_simp [h2k]
      ring
    have hprod : (2 ^ k / r) * (r / 2 ^ (k + 1)) = (2⁻¹ : ℝ≥0) := by
      have h2k : (2 : ℝ≥0) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      rw [pow_succ]
      field_simp [hr.ne', h2k]
    have hbound : ∀ s ∈ J k, ((2 ^ k / r : ℝ≥0) : ℝ≥0∞) ≤ (φ s : ℝ≥0∞) := by
      intro s hs
      have hs_pos : 0 < s := (div_pos hr (by positivity)).trans hs.1
      have hs_le1 : s ≤ 1 := hs.2.trans
        ((div_le_self hr.le (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))).trans hr1)
      rw [hφ s ⟨hs_pos, hs_le1⟩, ENNReal.coe_le_coe]
      have hinv : (r / 2 ^ k)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hs.2
      simpa only [inv_div] using hinv
    calc
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 ^ k / r : ℝ≥0) : ℝ≥0∞) * TauCeti.nnvolume (J k) := by
        rw [TauCeti.nnvolume_Ioc, hlen, ← ENNReal.coe_mul, hprod]
      _ = ∫⁻ _ in J k, ((2 ^ k / r : ℝ≥0) : ℝ≥0∞) ∂TauCeti.nnvolume :=
        (setLIntegral_const (J k) _).symm
      _ ≤ ∫⁻ s in J k, (φ s : ℝ≥0∞) ∂TauCeti.nnvolume := setLIntegral_mono' (hJ_meas k) hbound
      _ = ν (J k) := (withDensity_apply _ (hJ_meas k)).symm
  rw [← top_le_iff]
  calc
    (∞ : ℝ≥0∞) = ∑' _ : ℕ, ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ ∑' k : ℕ, ν (J k) := tsum_le_tsum hJ_half
    _ = ν (⋃ k : ℕ, J k) := (measure_iUnion hJ_disj hJ_meas).symm
    _ ≤ ν (Set.Iic t) := measure_mono hJ_sub

private def explosionDensity (c : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t ∈ Set.Ioc 0 1 then t⁻¹ else if t ∈ Set.Ioc 1 2 then c else 0

private lemma measurable_explosionDensity (c : ℝ≥0) : Measurable (explosionDensity c) :=
  Measurable.ite measurableSet_Ioc measurable_inv
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

private def explosionMeasure (c : ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun t ↦ (explosionDensity c t : ℝ≥0∞))

private instance instSigmaFiniteExplosionMeasure (c : ℝ≥0) :
    SigmaFinite (explosionMeasure c) := by
  dsimp only [explosionMeasure]; infer_instance

private lemma explosionMeasure_singleton_zero (c : ℝ≥0) :
    explosionMeasure c {0} = 0 :=
  withDensity_absolutelyContinuous TauCeti.nnvolume _ (measure_singleton (0 : ℝ≥0))

private lemma explosionMeasure_Iic_eq_top (c : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    explosionMeasure c (Set.Iic t) = ∞ :=
  withDensity_nnvolume_Iic_eq_top_of_inv_on_Ioc
    (fun s hs ↦ by dsimp only [explosionDensity]; rw [ite_eq_left hs]) ht

private lemma explosionMeasure_Ioc_one_two (c : ℝ≥0) :
    explosionMeasure c (Set.Ioc 1 2) = (c : ℝ≥0∞) := by
  have h21 : (2 - 1 : ℝ≥0) = 1 := tsub_eq_of_eq_add (by norm_num)
  rw [explosionMeasure, withDensity_apply _ measurableSet_Ioc]
  have hcongr : ∫⁻ t in Set.Ioc (1 : ℝ≥0) 2, (explosionDensity c t : ℝ≥0∞) ∂TauCeti.nnvolume =
      ∫⁻ _ in Set.Ioc (1 : ℝ≥0) 2, (c : ℝ≥0∞) ∂TauCeti.nnvolume :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      have hnot1 : t ∉ Set.Ioc (0 : ℝ≥0) 1 := fun h ↦ not_lt_of_ge h.2 ht.1
      dsimp only [explosionDensity]
      rw [ite_eq_right hnot1, ite_eq_left ht]
  rw [hcongr, setLIntegral_const, TauCeti.nnvolume_Ioc, h21, ENNReal.coe_one, mul_one]

private lemma explosionMeasure_one_ne_two :
    explosionMeasure 1 ≠ explosionMeasure 2 := by
  intro heq
  have hval := congrArg (fun ν : Measure ℝ≥0 ↦ ν (Set.Ioc 1 2)) heq
  rw [explosionMeasure_Ioc_one_two 1, explosionMeasure_Ioc_one_two 2, ENNReal.coe_one,
    ENNReal.coe_ofNat] at hval
  norm_num at hval

private lemma tsallisDiv_explosionMeasure_one_two (α : ℝ≥0) :
    tsallisDiv α (explosionMeasure 1) (explosionMeasure 2) =
      tsallisIntegrand α 1 2 := by
  have h21 : (2 - 1 : ℝ≥0) = 1 := tsub_eq_of_eq_add (by norm_num)
  rw [tsallisDiv_eq_lintegral_of_densities α
    (la := explosionMeasure 1) (μ := explosionMeasure 2) (ν := TauCeti.nnvolume)
    (measurable_explosionDensity 1) (measurable_explosionDensity 2) rfl rfl]
  have hind : (fun t : ℝ≥0 ↦
        tsallisIntegrand α (explosionDensity 1 t) (explosionDensity 2 t)) =
      (Set.Ioc (1 : ℝ≥0) 2).indicator (fun _ ↦ tsallisIntegrand α 1 2) := by
    ext t
    by_cases h1 : t ∈ Set.Ioc (0 : ℝ≥0) 1
    · have hnot2 : t ∉ Set.Ioc (1 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h1.2 h.1
      dsimp only [explosionDensity]
      rw [ite_eq_left h1, ite_eq_left h1, Set.indicator_of_notMem hnot2,
        tsallisIntegrand_self]
    · by_cases h2 : t ∈ Set.Ioc (1 : ℝ≥0) 2
      · dsimp only [explosionDensity]
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          Set.indicator_of_mem h2]
      · dsimp only [explosionDensity]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
          Set.indicator_of_notMem h2, tsallisIntegrand_self]
  rw [hind, lintegral_indicator measurableSet_Ioc, setLIntegral_const, TauCeti.nnvolume_Ioc,
    h21, ENNReal.coe_one, mul_one]

private lemma tsallisIntegrand_one_two_lt_top (α : ℝ≥0) :
    tsallisIntegrand α 1 2 < ∞ := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simp
  rcases eq_or_ne α 1 with rfl | hα1
  · simp [tsallisIntegrand_one]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · simp [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.mpr hα0) hlt]
  · simp [tsallisIntegrand_of_one_lt hgt]

private lemma tsallisDiv_explosionMeasure_one_two_pos {α : ℝ≥0} (hα : 0 < α) :
    0 < tsallisDiv α (explosionMeasure 1) (explosionMeasure 2) := by
  have hsq_pos : 0 < InformationTheory.ehellingerSq (explosionMeasure 1) (explosionMeasure 2) :=
    pos_iff_ne_zero.mpr
      (mt InformationTheory.ehellingerSq_eq_zero_iff.mp explosionMeasure_one_ne_two)
  have hhalf_pos :
      0 < tsallisDiv (1 / 2) (explosionMeasure 1) (explosionMeasure 2) := by
    rw [tsallisDiv_half_eq_two_mul_ehellingerSq]
    exact ENNReal.mul_pos two_ne_zero hsq_pos.ne'
  rcases le_or_gt (1 / 2 : ℝ≥0) α with hge | hlt
  · exact hhalf_pos.trans_le (tsallisDiv_mono hge)
  · obtain ⟨hlow, _⟩ := tsallisDiv_bounds hα hlt.le
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (explosionMeasure 1) (explosionMeasure 2)
    have h1a_ne_top : (1 - (α : ℝ≥0∞)) ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have h1h_ne0 : (1 - ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
      refine ENNReal.coe_ne_zero.mpr fun h ↦ ?_
      have h' : (1 : ℝ) - 1 / 2 = 0 := by simpa using congrArg NNReal.toReal h
      norm_num at h'
    have hcoef_pos :
        0 < ((α : ℝ≥0∞) / ((1 / 2 : ℝ≥0) : ℝ≥0∞)) *
          ((1 - ((1 / 2 : ℝ≥0) : ℝ≥0∞)) / (1 - (α : ℝ≥0∞))) :=
      ENNReal.mul_pos (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hα.ne') ENNReal.coe_ne_top).ne'
        (ENNReal.div_pos h1h_ne0 h1a_ne_top).ne'
    exact (ENNReal.mul_pos hcoef_pos.ne' hhalf_pos.ne').trans_le hlow

/-- **Counterexample without local integrability**: there exist measurable intensity functions
$f, g \colon \mathbb{R}_+ \to \mathbb{R}_+$ whose induced $\sigma$-finite intensity measures
$\lambda = f \, dt$ and $\mu = g \, dt$ against `TauCeti.nnvolume` satisfy
$\lambda(\{0\}) = \mu(\{0\}) = 0$ and $\lambda([0, t]) = \mu([0, t]) = \infty$ for every $t > 0$,
so that `poissonProcessLaw la = poissonProcessLaw μ` and
`extPoissonProcessLaw la = extPoissonProcessLaw μ` (making their Kullback–Leibler, Rényi, and
Hellinger divergences vanish identically), whereas $0 < H(\lambda, \mu) < \infty$ and
$0 < T_\alpha(\lambda \Vert \mu) < \infty$ for every $\alpha > 0$. -/
theorem exists_nonLocallyIntegrable_poissonProcessLaw_eq_and_tsallisDiv_pos :
    ∃ (f g : ℝ≥0 → ℝ≥0),
      Measurable f ∧ Measurable g ∧
      let la := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
      let μ := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
      SigmaFinite la ∧ SigmaFinite μ ∧
        la {0} = 0 ∧ μ {0} = 0 ∧
        (∀ t : ℝ≥0, 0 < t → la (Set.Iic t) = ∞) ∧
        (∀ t : ℝ≥0, 0 < t → μ (Set.Iic t) = ∞) ∧
        poissonProcessLaw la = poissonProcessLaw μ ∧
        extPoissonProcessLaw la = extPoissonProcessLaw μ ∧
        InformationTheory.klDiv (poissonProcessLaw la) (poissonProcessLaw μ) = 0 ∧
        (∀ α : ℝ≥0∞,
          InformationTheory.renyiDiv α (poissonProcessLaw la) (poissonProcessLaw μ) = 0) ∧
        ehellingerDist (poissonProcessLaw la) (poissonProcessLaw μ) = 0 ∧
        InformationTheory.klDiv (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = 0 ∧
        (∀ α : ℝ≥0∞,
          InformationTheory.renyiDiv α (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = 0) ∧
        ehellingerDist (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = 0 ∧
        0 < ehellingerDist la μ ∧
        ehellingerDist la μ < ∞ ∧
        ∀ {α : ℝ≥0}, 0 < α →
          0 < tsallisDiv α la μ ∧ tsallisDiv α la μ < ∞ := by
  have hproc_eq : poissonProcessLaw (explosionMeasure 1) =
      poissonProcessLaw (explosionMeasure 2) := by
    rw [poissonProcessLaw_eq_dirac_zero_of_forall_pos_Iic_eq_top
        (explosionMeasure_singleton_zero 1) (fun _ ↦ explosionMeasure_Iic_eq_top 1),
      poissonProcessLaw_eq_dirac_zero_of_forall_pos_Iic_eq_top
        (explosionMeasure_singleton_zero 2) (fun _ ↦ explosionMeasure_Iic_eq_top 2)]
  have hext_eq : extPoissonProcessLaw (explosionMeasure 1) =
      extPoissonProcessLaw (explosionMeasure 2) := by
    rw [extPoissonProcessLaw_eq_dirac_of_forall_pos_Iic_eq_top
        (explosionMeasure_singleton_zero 1) (fun _ ↦ explosionMeasure_Iic_eq_top 1),
      extPoissonProcessLaw_eq_dirac_of_forall_pos_Iic_eq_top
        (explosionMeasure_singleton_zero 2) (fun _ ↦ explosionMeasure_Iic_eq_top 2)]
  have hhell_pos :
      0 < ehellingerDist (explosionMeasure 1) (explosionMeasure 2) :=
    pos_iff_ne_zero.mpr
      (mt ehellingerDist_eq_zero_iff.mp explosionMeasure_one_ne_two)
  have hhell_fin :
      ehellingerDist (explosionMeasure 1) (explosionMeasure 2) < ∞ := by
    have hsq :
        2 * InformationTheory.ehellingerSq (explosionMeasure 1) (explosionMeasure 2) < ∞ := by
      rw [← tsallisDiv_half_eq_two_mul_ehellingerSq,
        tsallisDiv_explosionMeasure_one_two]
      exact tsallisIntegrand_one_two_lt_top (1 / 2)
    have hsq' : InformationTheory.ehellingerSq (explosionMeasure 1) (explosionMeasure 2) < ∞ :=
      (le_mul_of_one_le_left' one_le_two).trans_lt hsq
    rw [ehellingerDist_def]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq'.ne
  refine ⟨explosionDensity 1, explosionDensity 2,
    measurable_explosionDensity 1, measurable_explosionDensity 2,
    instSigmaFiniteExplosionMeasure 1, instSigmaFiniteExplosionMeasure 2,
    explosionMeasure_singleton_zero 1, explosionMeasure_singleton_zero 2,
    fun _ ↦ explosionMeasure_Iic_eq_top 1, fun _ ↦ explosionMeasure_Iic_eq_top 2,
    hproc_eq, hext_eq, ?_, ?_, ?_, ?_, ?_, ?_, hhell_pos, hhell_fin,
    fun hα ↦ ⟨tsallisDiv_explosionMeasure_one_two_pos hα,
      (tsallisDiv_explosionMeasure_one_two _).trans_lt (tsallisIntegrand_one_two_lt_top _)⟩⟩
  · change InformationTheory.klDiv (poissonProcessLaw (explosionMeasure 1))
      (poissonProcessLaw (explosionMeasure 2)) = 0
    rw [hproc_eq, InformationTheory.klDiv_self]
  · intro α
    change InformationTheory.renyiDiv α (poissonProcessLaw (explosionMeasure 1))
      (poissonProcessLaw (explosionMeasure 2)) = 0
    rw [hproc_eq, InformationTheory.renyiDiv_self]
  · change ehellingerDist (poissonProcessLaw (explosionMeasure 1))
      (poissonProcessLaw (explosionMeasure 2)) = 0
    rw [hproc_eq, ehellingerDist_self]
  · change InformationTheory.klDiv (extPoissonProcessLaw (explosionMeasure 1))
      (extPoissonProcessLaw (explosionMeasure 2)) = 0
    rw [hext_eq, InformationTheory.klDiv_self]
  · intro α
    change InformationTheory.renyiDiv α (extPoissonProcessLaw (explosionMeasure 1))
      (extPoissonProcessLaw (explosionMeasure 2)) = 0
    rw [hext_eq, InformationTheory.renyiDiv_self]
  · change ehellingerDist (extPoissonProcessLaw (explosionMeasure 1))
      (extPoissonProcessLaw (explosionMeasure 2)) = 0
    rw [hext_eq, ehellingerDist_self]

end ExplosionCounterexample

end Papers.arxiv_2404_00294

end
