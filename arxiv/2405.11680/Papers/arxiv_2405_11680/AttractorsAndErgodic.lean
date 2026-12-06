module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Dynamics.Ergodic.BilateralExtension
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Probability.Ergodic.ErgodicDecomposition
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2405_11680.FiberDynamics

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Attractors, Ergodic Measures, Natural Extension, and Krylov–Bogolyubov (`arXiv:2405.11680v1`)

This module formalizes the topological attractor definitions, measure-theoretic physical-measure
and Lyapunov-exponent definitions, the bilateral natural extension
$(\Theta, \tilde{g}, \tilde{\mathbb{P}})$ of the circle tripling map, the ergodic decomposition
filter (`lemma:App_ergdec`), and the random Krylov–Bogolyubov existence theorem from Section 3 and
Appendix A of Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `IsInvariantSet`, `IsPosInvariantSet`, `basinOfAttraction`, `IsUniformlyAttracted`,
  `IsLocalAttractor`, `IsGlobalAttractor`, `IsEdgeStateOn`: topological attractor notions and
  openness of attractor basins (`isOpen_basinOfAttraction`).
* `measureBasin`, `IsPhysicalMeasure`, `fiberLE`: measure basin of attraction, physical measures,
  and fiber Lyapunov exponent $\lambda_{\beta,\sigma}(\mu) = \int \ln f'(x)\,d\mu$ (with
  Birkhoff-average identification `ae_tendsto_deriv_fiberIter_eq_fiberLE`).
* `Theta`, `thetaShift`, `thetaProbMeasure`, `thetaProb`: compact Polish bilateral extension of
  `triplingMap`, with `ergodic_thetaShift` and `instIsOpenPosMeasureThetaProbMeasure`.
* `exists_ergodic_invariant_of_invariant`, `exists_pair_ergodic_invariant_of_ne`: ergodic
  decomposition for skew-product invariant measures with $\theta$-marginal $\mathbb{P}$
  (`lemma:App_ergdec`).
* `exists_ergodic_invariant_supported_in_box`: random Krylov–Bogolyubov existence of an ergodic
  invariant probability measure with $\theta$-marginal $\mathbb{P}$ inside any compact
  positively invariant strip.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Invariant sets, basins of attraction, local/global attractors, and edge states -/

/-- A nonempty compact subset $A \subseteq \mathbb{R} \times \mathbb{S}^1$ is invariant under
$f$ if $f(A) = A$ (Section 3, line 195). -/
@[expose]
def IsInvariantSet (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ f '' A = A

lemma isInvariantSet_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) :
    IsInvariantSet f A = (A.Nonempty ∧ IsCompact A ∧ f '' A = A) := by rfl

/-- A compact subset $S \subseteq \mathbb{R} \times \mathbb{S}^1$ is positively invariant under
$f$ if $f(S) \subseteq S$ (Appendix A.16, line 1047). -/
@[expose]
def IsPosInvariantSet (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (S : Set (ℝ × Circle2Pi)) : Prop :=
  IsCompact S ∧ f '' S ⊆ S

lemma isPosInvariantSet_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (S : Set (ℝ × Circle2Pi)) :
    IsPosInvariantSet f S = (IsCompact S ∧ f '' S ⊆ S) := by rfl

lemma isPosInvariantSet_iff_mapsTo {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {S : Set (ℝ × Circle2Pi)} :
    IsPosInvariantSet f S ↔ IsCompact S ∧ MapsTo f S S := by
  simp only [IsPosInvariantSet, image_subset_iff]
  rfl

/-- The basin of attraction of $A \subseteq \mathbb{R} \times \mathbb{S}^1$ under $f$: initial
conditions whose forward trajectory approaches $A$ in distance (Section 3, line 195). -/
@[expose]
def basinOfAttraction (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) :
    Set (ℝ × Circle2Pi) :=
  {p | Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] p) A) atTop (𝓝 0)}

lemma basinOfAttraction_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) :
    basinOfAttraction f A = {p | Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] p) A) atTop (𝓝 0)} := by
  rfl

@[simp, grind =]
lemma mem_basinOfAttraction_iff {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {A : Set (ℝ × Circle2Pi)} {p : ℝ × Circle2Pi} :
    p ∈ basinOfAttraction f A ↔
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] p) A) atTop (𝓝 0) :=
  Iff.rfl

/-- $U$ is uniformly attracted to $A$ under $f$ if $A$ is compact and invariant and there exists
$\varphi_n \ge 0$ with $\varphi_n \to 0$ bounding $\mathrm{dist}(f^n(p), A) \le \varphi_n$ for
every $p \in U$ and every $n \ge 0$ (Section 3, line 195). -/
@[expose]
def IsUniformlyAttracted (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (U A : Set (ℝ × Circle2Pi)) : Prop :=
  IsInvariantSet f A ∧
    ∃ φ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ φ n) ∧ Tendsto φ atTop (𝓝 0) ∧
      ∀ p ∈ U, ∀ n : ℕ, Metric.infDist (f^[n] p) A ≤ φ n

lemma isUniformlyAttracted_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (U A : Set (ℝ × Circle2Pi)) :
    IsUniformlyAttracted f U A =
      (IsInvariantSet f A ∧
        ∃ φ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ φ n) ∧ Tendsto φ atTop (𝓝 0) ∧
          ∀ p ∈ U, ∀ n : ℕ, Metric.infDist (f^[n] p) A ≤ φ n) := by rfl

/-- A local attractor is a compact invariant set admitting a neighborhood $U \in \mathcal{N}^s(A)$
that is uniformly attracted to $A$ (Section 3, line 195). -/
@[expose]
def IsLocalAttractor (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) : Prop :=
  IsInvariantSet f A ∧ ∃ U : Set (ℝ × Circle2Pi), U ∈ 𝓝ˢ A ∧ IsUniformlyAttracted f U A

lemma isLocalAttractor_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) :
    IsLocalAttractor f A =
      (IsInvariantSet f A ∧ ∃ U : Set (ℝ × Circle2Pi), U ∈ 𝓝ˢ A ∧ IsUniformlyAttracted f U A) := by
  rfl

/-- A global attractor is a local attractor whose basin is all of $\mathbb{R} \times \mathbb{S}^1$
(Section 3, line 195). -/
@[expose]
def IsGlobalAttractor (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) : Prop :=
  IsLocalAttractor f A ∧ basinOfAttraction f A = Set.univ

lemma isGlobalAttractor_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi) (A : Set (ℝ × Circle2Pi)) :
    IsGlobalAttractor f A = (IsLocalAttractor f A ∧ basinOfAttraction f A = Set.univ) := by rfl

/-- An edge state $C$ relative to a basin-boundary set $B$ is a compact invariant subset of $B$
admitting a neighborhood $U$ of $C$ such that $U \cap B$ is uniformly attracted to $C$ under $f$
(Section 3, line 207). -/
@[expose]
def IsEdgeStateOn (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (B C : Set (ℝ × Circle2Pi)) : Prop :=
  IsInvariantSet f C ∧ C ⊆ B ∧
    ∃ U : Set (ℝ × Circle2Pi), U ∈ 𝓝ˢ C ∧
      ∃ φ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ φ n) ∧ Tendsto φ atTop (𝓝 0) ∧
        ∀ p ∈ U ∩ B, ∀ n : ℕ, Metric.infDist (f^[n] p) C ≤ φ n

lemma isEdgeStateOn_self {f : ℝ × Circle2Pi → ℝ × Circle2Pi} {C : Set (ℝ × Circle2Pi)}
    (hC : IsInvariantSet f C) : IsEdgeStateOn f C C := by
  refine ⟨hC, Subset.rfl, Set.univ, Filter.univ_mem, fun _ ↦ 0, fun _ ↦ le_rfl,
    tendsto_const_nhds, fun p hp n ↦ ?_⟩
  have hin : f^[n] p ∈ C := by
    induction n with
    | zero => exact hp.2
    | succ k ih =>
      rw [iterate_succ_apply', ← hC.2.2]
      exact ⟨f^[k] p, ih, rfl⟩
  rw [Metric.infDist_zero_of_mem hin]

lemma subset_basinOfAttraction_of_isUniformlyAttracted
    {f : ℝ × Circle2Pi → ℝ × Circle2Pi} {U A : Set (ℝ × Circle2Pi)}
    (hU : IsUniformlyAttracted f U A) :
    U ⊆ basinOfAttraction f A := by
  rcases hU with ⟨_, φ, _, hφ_lim, hbound⟩
  intro p hp
  rw [mem_basinOfAttraction_iff]
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ hbound p hp n) hφ_lim

lemma mem_basinOfAttraction_of_iterate_mem {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {A : Set (ℝ × Circle2Pi)} {p : ℝ × Circle2Pi} {N : ℕ}
    (hN : f^[N] p ∈ basinOfAttraction f A) :
    p ∈ basinOfAttraction f A := by
  rw [mem_basinOfAttraction_iff] at hN ⊢
  rw [← tendsto_add_atTop_iff_nat N]
  refine hN.congr fun k ↦ ?_
  rw [iterate_add_apply]

/-- An attractor's basin of attraction is always an open set in $\mathbb{R} \times \mathbb{S}^1$
(Section 3, line 195). -/
theorem isOpen_basinOfAttraction {f : ℝ × Circle2Pi → ℝ × Circle2Pi} (hf : Continuous f)
    {A : Set (ℝ × Circle2Pi)} (hA : IsLocalAttractor f A) :
    IsOpen (basinOfAttraction f A) := by
  rcases hA with ⟨⟨hAne, hAcpt, _⟩, U, hU_nhds, hU_attr⟩
  obtain ⟨V, hV_open, hAV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU_nhds
  obtain ⟨δ, hδ_pos, hthick⟩ := hAcpt.exists_thickening_subset_open hV_open hAV
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  rw [mem_basinOfAttraction_iff, Metric.tendsto_atTop] at hp
  obtain ⟨N, hN⟩ := hp (δ / 2) (half_pos hδ_pos)
  have hdistN : Metric.infDist (f^[N] p) A < δ / 2 := by
    have h1 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
  let W : Set (ℝ × Circle2Pi) :=
    (fun q : ℝ × Circle2Pi ↦ dist (f^[N] q) (f^[N] p)) ⁻¹' Set.Iio (δ / 2)
  have hW_open : IsOpen W := isOpen_Iio.preimage ((hf.iterate N).dist continuous_const)
  have hpW : p ∈ W := by simpa [W, dist_self] using half_pos hδ_pos
  refine ⟨W, fun q hq ↦ ?_, hW_open, hpW⟩
  have hq_dist : dist (f^[N] q) (f^[N] p) < δ / 2 := hq
  have hinf_lt : Metric.infDist (f^[N] q) A < δ := by
    calc Metric.infDist (f^[N] q) A
        ≤ Metric.infDist (f^[N] p) A + dist (f^[N] q) (f^[N] p) :=
          Metric.infDist_le_infDist_add_dist
      _ < δ / 2 + δ / 2 := add_lt_add hdistN hq_dist
      _ = δ := add_halves δ
  have hmemU : f^[N] q ∈ U :=
    hVU (hthick ((Metric.mem_thickening_iff_infDist_lt hAne).mpr hinf_lt))
  exact mem_basinOfAttraction_of_iterate_mem
    (subset_basinOfAttraction_of_isUniformlyAttracted hU_attr hmemU)

/-- Distance from $(x, \theta)$ to a horizontal strip $S \times \mathbb{S}^1$ in the product
metric equals $\mathrm{infDist}(x, S)$. -/
lemma infDist_prod_univ {S : Set ℝ} (hS : S.Nonempty) (x : ℝ) (θ : Circle2Pi) :
    Metric.infDist (x, θ) (S ×ˢ (Set.univ : Set Circle2Pi)) = Metric.infDist x S := by
  have : Nonempty S := hS.to_subtype
  have : Nonempty ↑(S ×ˢ (Set.univ : Set Circle2Pi)) := (hS.prod Set.univ_nonempty).to_subtype
  have hbd₁ : BddBelow (Set.range fun y : ↑(S ×ˢ (Set.univ : Set Circle2Pi)) ↦ dist (x, θ) y.1) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  have hbd₂ : BddBelow (Set.range fun y : S ↦ dist x y.1) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  refine le_antisymm ?_ ?_
  · rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ciInf_le_of_le hbd₁ ⟨(y.1, θ), y.2, mem_univ θ⟩ ?_
    simp [Prod.dist_eq, dist_self]
  · rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
    refine le_ciInf fun p ↦ ciInf_le_of_le hbd₂ ⟨p.1.1, p.2.1⟩ ?_
    rw [Prod.dist_eq]
    exact le_max_left _ _

/-! ### Measure-theoretic basins, physical measures, and fiber Lyapunov exponent -/

/-- The basin of attraction of a probability measure $\mu$ under $f$: initial conditions whose
empirical occupation measures converge weakly to $\mu$ (Section 3.1, line 247). -/
@[expose] def measureBasin (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (μ : ProbabilityMeasure (ℝ × Circle2Pi)) : Set (ℝ × Circle2Pi) :=
  {p | Tendsto (fun N : ℕ ↦ occupationProbMeasure (fun n ↦ f^[n] p) N) atTop (𝓝 μ)}

lemma measureBasin_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (μ : ProbabilityMeasure (ℝ × Circle2Pi)) :
    measureBasin f μ =
      {p | Tendsto (fun N : ℕ ↦ occupationProbMeasure (fun n ↦ f^[n] p) N) atTop (𝓝 μ)} := by rfl

@[simp, grind =]
lemma mem_measureBasin_iff {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {μ : ProbabilityMeasure (ℝ × Circle2Pi)} {p : ℝ × Circle2Pi} :
    p ∈ measureBasin f μ ↔
      Tendsto (fun N : ℕ ↦ occupationProbMeasure (fun n ↦ f^[n] p) N) atTop (𝓝 μ) := Iff.rfl

/-- Weak-integral characterization of `measureBasin`. -/
theorem mem_measureBasin_iff_forall_integral {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {μ : ProbabilityMeasure (ℝ × Circle2Pi)} {p : ℝ × Circle2Pi} :
    p ∈ measureBasin f μ ↔
      ∀ g : (ℝ × Circle2Pi) →ᵇ ℝ,
        Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), g (f^[n] p))
          atTop (𝓝 (∫ z, g z ∂(μ : Measure (ℝ × Circle2Pi)))) := by
  rw [mem_measureBasin_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun g ↦ ?_
  have heq : (fun N : ℕ ↦ ∫ z, g z ∂(occupationProbMeasure (fun n ↦ f^[n] p) N :
      Measure (ℝ × Circle2Pi))) =
      fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), g (f^[n] p) := by
    ext N
    rw [coe_occupationProbMeasure,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable]
    push_cast
    rfl
  rw [heq]

/-- An invariant probability measure $\mu$ on $\mathbb{R} \times \mathbb{S}^1$ is a physical
measure for $f$ if its basin of attraction has positive Lebesgue measure (Section 3.1, line 247). -/
@[expose] def IsPhysicalMeasure (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (μ : ProbabilityMeasure (ℝ × Circle2Pi)) : Prop :=
  MeasurePreserving f (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) ∧
    0 < ((volume : Measure ℝ).prod circleProbMeasure) (measureBasin f μ)

lemma isPhysicalMeasure_def (f : ℝ × Circle2Pi → ℝ × Circle2Pi)
    (μ : ProbabilityMeasure (ℝ × Circle2Pi)) :
    IsPhysicalMeasure f μ =
      (MeasurePreserving f (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) ∧
        0 < ((volume : Measure ℝ).prod circleProbMeasure) (measureBasin f μ)) := by rfl

lemma prod_volume_pos_iff_prod_circleProbMeasure_pos (S : Set (ℝ × Circle2Pi)) :
    0 < ((volume : Measure ℝ).prod (volume : Measure Circle2Pi)) S ↔
      0 < ((volume : Measure ℝ).prod circleProbMeasure) S := by
  have hc : 0 < (ENNReal.ofReal (2 * Real.pi))⁻¹ :=
    pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have heq : (volume : Measure ℝ).prod circleProbMeasure =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ •
        ((volume : Measure ℝ).prod (volume : Measure Circle2Pi)) := by
    rw [circleProbMeasure_def, Measure.prod_smul_right]
  rw [heq, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff]
  exact ⟨fun h ↦ ⟨hc, h⟩, fun h ↦ h.2⟩

/-- Every `skewMap α β σ`-invariant probability measure ($\alpha > 0$) assigns full measure $1$ to
the compact absorbing rectangle `closedRangeBox α β σ`. -/
lemma skewMap_invariant_compl_closedRangeBox_eq_zero {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    μ (closedRangeBox α β σ)ᶜ = 0 := by
  have hm : MeasurableSet (closedRangeBox α β σ)ᶜ :=
    (isCompact_closedRangeBox α β σ).isClosed.measurableSet.compl
  rw [← hmp.map_eq, Measure.map_apply (measurable_skewMap α β σ) hm]
  have hpre : skewMap α β σ ⁻¹' (closedRangeBox α β σ)ᶜ = ∅ := by
    ext p
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact skewMap_mem_closedRangeBox hα β σ p
  rw [hpre, measure_empty]

/-- Every `skewMap α β σ`-invariant measure ($\alpha > 0$) has topological support contained in
`closedRangeBox α β σ`. -/
lemma support_subset_closedRangeBox_of_measurePreserving {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    μ.support ⊆ closedRangeBox α β σ :=
  Measure.support_subset_of_isClosed (isCompact_closedRangeBox α β σ).isClosed
    (ae_iff.mpr (skewMap_invariant_compl_closedRangeBox_eq_zero hα hmp))

/-- Every `skewMap α β σ`-invariant measure ($\alpha > 0$) has compact topological support. -/
lemma isCompact_support_of_measurePreserving {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    IsCompact μ.support :=
  (isCompact_closedRangeBox α β σ).of_isClosed_subset Measure.isClosed_support
    (support_subset_closedRangeBox_of_measurePreserving hα hmp)

/-- The fiberwise Lyapunov exponent
$\lambda_{\beta,\sigma}(\mu) = \int \ln f'(x)\,d\mu(x,\theta)$ (Section 3.1 / Appendix A.6). -/
noncomputable def fiberLE (α : ℝ) (μ : Measure (ℝ × Circle2Pi)) : ℝ :=
  ∫ p : ℝ × Circle2Pi, Real.log (fiberDeriv α p.1) ∂μ

lemma fiberLE_def (α : ℝ) (μ : Measure (ℝ × Circle2Pi)) :
    fiberLE α μ = ∫ p : ℝ × Circle2Pi, Real.log (fiberDeriv α p.1) ∂μ := by rfl

lemma integrable_log_fiberDeriv_of_measurePreserving {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    Integrable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) μ := by
  have hcont : Continuous (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    ((continuous_fiberDeriv α).comp continuous_fst).log fun p ↦ (fiberDeriv_pos hα p.1).ne'
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedRangeBox α β σ).image hcont).isBounded.subset_closedBall 0
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr (skewMap_invariant_compl_closedRangeBox_eq_zero hα hmp)] with p hp
  have hx := hC ⟨p, hp, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx

/-- Under an ergodic `skewMap α β σ`-invariant probability measure $\mu$ ($\alpha > 0$), for
$\mu$-a.e. $(x, \theta)$ the logarithmic expansion rate of $\partial_x f_{\beta,\sigma,\theta,N}(x)$
converges to `fiberLE α μ` (Appendix A.6, line 788). -/
theorem ae_tendsto_deriv_fiberIter_eq_fiberLE {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hErg : Ergodic (skewMap α β σ) μ) :
    ∀ᵐ p : ℝ × Circle2Pi ∂μ,
      Tendsto (fun N : ℕ ↦
          (N : ℝ)⁻¹ * Real.log (∏ k ∈ Finset.range N, fiberDeriv α (fiberIter α β σ p.2 k p.1)))
        atTop (𝓝 (fiberLE α μ)) := by
  have hint := integrable_log_fiberDeriv_of_measurePreserving hα hErg.toMeasurePreserving
  filter_upwards [hErg.ae_tendsto_birkhoffAverage_integral hint] with p hp
  refine hp.congr fun N ↦ ?_
  have hlog := Real.log_prod
    (fun k (_ : k ∈ Finset.range N) ↦ (fiberDeriv_pos hα (fiberIter α β σ p.2 k p.1)).ne')
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, hlog]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [skewMap_iterate α β σ k p.1 p.2]

/-! ### Conjugacy transport under $\iota(x, \theta) = (-x, \theta + \pi)$ -/

@[simp]
lemma conjInvolution_conjInvolution (p : ℝ × Circle2Pi) :
    conjInvolution (conjInvolution p) = p := by
  rcases p with ⟨x, θ⟩
  simp [conjInvolution_apply, add_assoc]

lemma conjInvolution_image_conjInvolution (S : Set (ℝ × Circle2Pi)) :
    conjInvolution '' (conjInvolution '' S) = S := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨conjInvolution p, ⟨p, hp, rfl⟩, by simp⟩⟩
  rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
  simpa using hr

lemma isInvariantSet_conjInvolution_iff (α β σ : ℝ) (A : Set (ℝ × Circle2Pi)) :
    IsInvariantSet (skewMap α (-β) σ) A ↔
      IsInvariantSet (skewMap α β σ) (conjInvolution '' A) := by
  have hsemi := conjInvolution_semiconj_skewMap α β σ
  constructor
  · rintro ⟨hAne, hAcpt, himg⟩
    refine ⟨hAne.image _, hAcpt.image conjInvolution.continuous, ?_⟩
    rw [← Set.image_comp, ← hsemi.comp_eq, Set.image_comp, himg]
  · rintro ⟨hne, hcpt, himg⟩
    have hpre := conjInvolution_image_conjInvolution A
    refine ⟨?_, ?_, ?_⟩
    · rcases hne with ⟨_, ⟨q, hq, rfl⟩⟩; exact ⟨q, hq⟩
    · rw [← hpre]; exact hcpt.image conjInvolution.continuous
    · have hcomp : (conjInvolution ∘ skewMap α β σ) ∘ conjInvolution = skewMap α (-β) σ := by
        funext p
        have hp := hsemi.eq p
        simpa using congrArg conjInvolution hp.symm
      have h1 := congrArg (conjInvolution '' ·) himg
      rw [← Set.image_comp, ← Set.image_comp, hcomp, hpre] at h1
      exact h1

lemma isometry_conjInvolution : Isometry conjInvolution := by
  intro ⟨x₁, θ₁⟩ ⟨x₂, θ₂⟩
  rw [Prod.edist_eq, Prod.edist_eq]
  simp only [conjInvolution_apply, edist_neg_neg, edist_add_right]

lemma basinOfAttraction_conjInvolution (α β σ : ℝ) (A : Set (ℝ × Circle2Pi)) :
    basinOfAttraction (skewMap α β σ) (conjInvolution '' A) =
      conjInvolution '' basinOfAttraction (skewMap α (-β) σ) A := by
  have hsemi := conjInvolution_semiconj_skewMap α β σ
  ext q
  simp only [mem_image, mem_basinOfAttraction_iff]
  constructor
  · intro hq
    refine ⟨conjInvolution q, ?_, by simp⟩
    refine hq.congr fun n ↦ ?_
    have hit : (skewMap α β σ)^[n] q =
        conjInvolution ((skewMap α (-β) σ)^[n] (conjInvolution q)) := by
      simpa using (hsemi.iterate_right n (conjInvolution q)).symm
    rw [hit, Metric.infDist_image isometry_conjInvolution]
  · rintro ⟨p, hp, rfl⟩
    refine hp.congr fun n ↦ ?_
    rw [← hsemi.iterate_right n p, Metric.infDist_image isometry_conjInvolution]

private lemma isLocalAttractor_conjInvolution_mp (α β σ : ℝ) (A : Set (ℝ × Circle2Pi))
    (hA : IsLocalAttractor (skewMap α (-β) σ) A) :
    IsLocalAttractor (skewMap α β σ) (conjInvolution '' A) := by
  have hsemi := conjInvolution_semiconj_skewMap α β σ
  rcases hA with ⟨hAinv, U, hU_nhds, _, φ, hφ0, hφ_lim, hbound⟩
  have hinv_inv : IsInvariantSet (skewMap α β σ) (conjInvolution '' A) :=
    (isInvariantSet_conjInvolution_iff α β σ A).mp hAinv
  refine ⟨hinv_inv, conjInvolution '' U, ?_, hinv_inv, φ, hφ0, hφ_lim, ?_⟩
  · obtain ⟨V, hV_open, hAV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU_nhds
    refine mem_nhdsSet_iff_exists.mpr ⟨conjInvolution '' V,
      conjInvolution.isOpenMap V hV_open, image_mono hAV, image_mono hVU⟩
  · rintro _ ⟨p, hpU, rfl⟩ n
    rw [← hsemi.iterate_right n p, Metric.infDist_image isometry_conjInvolution]
    exact hbound p hpU n

lemma isLocalAttractor_conjInvolution_iff (α β σ : ℝ) (A : Set (ℝ × Circle2Pi)) :
    IsLocalAttractor (skewMap α (-β) σ) A ↔
      IsLocalAttractor (skewMap α β σ) (conjInvolution '' A) := by
  refine ⟨isLocalAttractor_conjInvolution_mp α β σ A, fun h ↦ ?_⟩
  have h1 := isLocalAttractor_conjInvolution_mp α (-β) σ (conjInvolution '' A)
  rw [neg_neg, conjInvolution_image_conjInvolution] at h1
  exact h1 h

lemma fiberLE_conjInvolution_eq (α : ℝ) (μ : Measure (ℝ × Circle2Pi)) :
    fiberLE α (μ.map conjInvolution) = fiberLE α μ := by
  have hm : Measurable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    Real.measurable_log.comp ((continuous_fiberDeriv α).comp continuous_fst).measurable
  rw [fiberLE_def, fiberLE_def,
    integral_map conjInvolution.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  cases p
  simp [fiberDeriv_neg_eq]

/-! ### Bilateral natural extension $\Theta = \mathrm{BilateralExtension}(g)$ -/

/-- The compact Polish space $\Theta$ of two-sided orbits of $g(\theta) = 3\theta \pmod{2\pi}$. -/
abbrev Theta : Type := BilateralExtension triplingMap

/-- Left shift $\tilde{g} : \Theta \to \Theta$ on two-sided $g$-orbits. -/
noncomputable def thetaShift : Theta → Theta := bilateralShift triplingMap

lemma thetaShift_def : thetaShift = bilateralShift triplingMap := by rfl

@[simp, grind =]
lemma thetaShift_apply_val (θ : Theta) (k : ℤ) :
    (thetaShift θ).1 k = θ.1 (k + 1) := by rfl

/-- Unique shift-invariant probability measure $\tilde{\mathbb{P}}$ on $\Theta$ whose
coordinate marginals equal $\mathbb{P}$. -/
@[expose]
noncomputable def thetaProbMeasure : Measure Theta :=
  bilateralExtensionMeasure measurePreserving_triplingMap

/-- Bundled shift-invariant probability measure $\tilde{\mathbb{P}}$ on $\Theta$. -/
@[expose]
noncomputable def thetaProb : ProbabilityMeasure Theta :=
  ⟨thetaProbMeasure, isProbabilityMeasure_bilateralExtensionMeasure measurePreserving_triplingMap⟩

instance instIsProbabilityMeasureThetaProbMeasure :
    IsProbabilityMeasure thetaProbMeasure :=
  isProbabilityMeasure_bilateralExtensionMeasure measurePreserving_triplingMap

lemma isClosed_bilateralOrbitSet_triplingMap :
    IsClosed (bilateralOrbitSet triplingMap) := by
  have heq : bilateralOrbitSet triplingMap =
      ⋂ k : ℤ, {x : ℤ → Circle2Pi | triplingMap (x k) = x (k + 1)} := by
    ext x
    simp only [mem_bilateralOrbitSet_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq (continuous_triplingMap.comp (continuous_apply k)) (continuous_apply (k + 1))

instance instCompactSpaceTheta : CompactSpace Theta :=
  isCompact_iff_compactSpace.mp isClosed_bilateralOrbitSet_triplingMap.isCompact

instance instPolishSpaceTheta : PolishSpace Theta :=
  isClosed_bilateralOrbitSet_triplingMap.polishSpace

lemma measurePreserving_thetaShift :
    MeasurePreserving thetaShift thetaProbMeasure thetaProbMeasure :=
  measurePreserving_bilateralShift measurePreserving_triplingMap

lemma ergodic_thetaShift : Ergodic thetaShift thetaProbMeasure :=
  ergodic_triplingMap.bilateralShift

lemma measurePreserving_thetaProj (k : ℤ) :
    MeasurePreserving (bilateralProj triplingMap k) thetaProbMeasure circleProbMeasure :=
  measurePreserving_bilateralProj measurePreserving_triplingMap k

@[fun_prop]
lemma continuous_thetaShift : Continuous thetaShift := by
  change Continuous fun θ : Theta ↦
    (⟨fun k ↦ θ.1 (k + 1), fun k ↦ θ.2 (k + 1)⟩ : Theta)
  exact (continuous_pi fun k ↦
    (continuous_apply (k + 1) : Continuous fun x : ℤ → Circle2Pi ↦ x (k + 1)).comp
      continuous_subtype_val).subtype_mk _

@[fun_prop]
lemma continuous_thetaProj (k : ℤ) : Continuous (bilateralProj triplingMap k) :=
  (continuous_apply k).comp continuous_subtype_val

/-- Constant two-sided orbit at the fixed point $0 \in \mathbb{S}^1$. -/
noncomputable def constZeroTheta : Theta :=
  ⟨fun _ ↦ (0 : Circle2Pi), fun _ ↦ triplingMap_zero⟩

@[simp]
lemma constZeroTheta_apply (k : ℤ) : constZeroTheta.1 k = (0 : Circle2Pi) := by rfl

/-- Constant two-sided orbit at the fixed point $\pi \in \mathbb{S}^1$. -/
noncomputable def constCirclePiTheta : Theta :=
  ⟨fun _ ↦ circlePi, fun _ ↦ triplingMap_circlePi⟩

@[simp]
lemma constCirclePiTheta_apply (k : ℤ) : constCirclePiTheta.1 k = circlePi := by rfl

instance instNonemptyTheta : Nonempty Theta := ⟨constZeroTheta⟩

/-- $\tilde{\mathbb{P}}$ has full topological support on $\Theta$: every nonempty open set
$U \subseteq \Theta$ has strictly positive measure (Appendix A.5, line 752). -/
instance instIsOpenPosMeasureThetaProbMeasure :
    Measure.IsOpenPosMeasure thetaProbMeasure := by
  classical
  refine ⟨fun U hUo ⟨θ₀, hθ₀U⟩ ↦ ?_⟩
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hUo
  have hθ₀V : θ₀.1 ∈ V := by rw [← hVeq] at hθ₀U; exact hθ₀U
  obtain ⟨I, t, ht_open, hIsub⟩ := isOpen_pi_iff.mp hVo θ₀.1 hθ₀V
  let m₀ : ℤ := if hI : I.Nonempty then I.min' hI else 0
  have hm₀_le : ∀ i ∈ I, m₀ ≤ i := fun i hi ↦ by
    dsimp [m₀]
    split_ifs with hI
    · exact I.min'_le i hi
    · exact absurd ⟨i, hi⟩ hI
  let W : Set Circle2Pi :=
    ⋂ i ∈ I, (triplingMap^[(i - m₀).toNat]) ⁻¹' t i
  have hWo : IsOpen W := isOpen_biInter_finset fun i hi ↦
    (ht_open i hi).1.preimage (continuous_triplingMap.iterate _)
  have hθ₀W : θ₀.1 m₀ ∈ W := by
    simp only [W, mem_iInter, mem_preimage]
    intro i hi
    have hproj := bilateralProj_eq_iterate_of_le (hm₀_le i hi) θ₀
    simp only [bilateralProj_apply] at hproj
    rw [← hproj]
    exact (ht_open i hi).2
  have hW_pos : 0 < circleProbMeasure W := hWo.measure_pos circleProbMeasure ⟨θ₀.1 m₀, hθ₀W⟩
  have hpre_sub : bilateralProj triplingMap m₀ ⁻¹' W ⊆ U := by
    intro θ hθ
    rw [← hVeq]
    refine hIsub fun i hi ↦ ?_
    have hmem := mem_iInter₂.mp hθ i hi
    rw [mem_preimage] at hmem
    have hproj := bilateralProj_eq_iterate_of_le (hm₀_le i hi) θ
    simp only [bilateralProj_apply] at hproj
    rw [hproj]
    exact hmem
  exact ne_of_gt <| calc (0 : ℝ≥0∞) < circleProbMeasure W := hW_pos
    _ = thetaProbMeasure (bilateralProj triplingMap m₀ ⁻¹' W) :=
        ((measurePreserving_thetaProj m₀).measure_preimage hWo.measurableSet.nullMeasurableSet).symm
    _ ≤ thetaProbMeasure U := measure_mono hpre_sub

/-! ### Ergodic decomposition filter (`lemma:App_ergdec`) and random Krylov–Bogolyubov -/

/-- Projection of a `skewMap`-invariant probability measure onto `Circle2Pi` is `triplingMap`-
invariant. -/
private lemma measurePreserving_triplingMap_map_snd {α β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    MeasurePreserving triplingMap (μ.map Prod.snd) (μ.map Prod.snd) := by
  refine ⟨measurable_triplingMap, ?_⟩
  rw [Measure.map_map measurable_triplingMap measurable_snd]
  have hcomp : triplingMap ∘ Prod.snd = Prod.snd ∘ skewMap α β σ := by
    ext p; simp [skewMap_def]
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_skewMap α β σ), hmp.map_eq]

/-- For any `skewMap α β σ`-invariant probability measure `μ` with `θ`-marginal `ℙ`, the
ergodic-mixing-measure fibers are $\mu$-a.e. `skewMap`-ergodic and have `θ`-marginal `ℙ`. -/
private lemma ae_ergodic_and_marginal_ergodicMixingMeasure {α β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (skewMap α β σ) μ μ)
    (hmarg : μ.map Prod.snd = circleProbMeasure) :
    ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi)
        ∂(ProbabilityTheory.ergodicMixingMeasure μ (skewMap α β σ)),
      Ergodic (skewMap α β σ) (P : Measure (ℝ × Circle2Pi)) ∧
        (P : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  let π := ProbabilityTheory.ergodicMixingMeasure μ (skewMap α β σ)
  let proj : ProbabilityMeasure (ℝ × Circle2Pi) → ProbabilityMeasure Circle2Pi :=
    fun P ↦ P.map Prod.snd
  have hproj_meas : Measurable proj :=
    ((Measure.measurable_map Prod.snd measurable_snd).comp measurable_subtype_coe).subtype_mk
  have hae_erg : ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi) ∂π,
      Ergodic (skewMap α β σ) (P : Measure (ℝ × Circle2Pi)) :=
    ProbabilityTheory.ae_ergodic_ergodicMixingMeasure hmp
  let π' : Measure (ProbabilityMeasure Circle2Pi) := π.map proj
  have hbary : ∀ B : Set Circle2Pi, MeasurableSet B →
      ∫⁻ Q : ProbabilityMeasure Circle2Pi, (Q : Measure Circle2Pi) B ∂π' =
        circleProbMeasure B := by
    intro B hB
    have hmeasQ : Measurable (fun Q : ProbabilityMeasure Circle2Pi ↦ (Q : Measure Circle2Pi) B) :=
      TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hB
    rw [lintegral_map hmeasQ hproj_meas]
    have hcongr : (fun P : ProbabilityMeasure (ℝ × Circle2Pi) ↦
          (proj P : Measure Circle2Pi) B) =
        fun P : ProbabilityMeasure (ℝ × Circle2Pi) ↦
          (P : Measure (ℝ × Circle2Pi)) (Prod.snd ⁻¹' B) := by
      ext P
      simp [proj, ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd hB]
    have hcoe : Measurable
        (ProbabilityMeasure.toMeasure : ProbabilityMeasure (ℝ × Circle2Pi) →
          Measure (ℝ × Circle2Pi)) := measurable_subtype_coe
    have hbind := congrArg (fun ν : Measure (ℝ × Circle2Pi) ↦ ν (Prod.snd ⁻¹' B))
      (ProbabilityTheory.ergodicMixingMeasure_bind μ (skewMap α β σ))
    rw [Measure.bind_apply (measurable_snd hB) hcoe.aemeasurable] at hbind
    rw [hcongr, hbind, ← Measure.map_apply measurable_snd hB, hmarg]
  have hae_erg' : ∀ᵐ Q : ProbabilityMeasure Circle2Pi ∂π',
      Ergodic triplingMap (Q : Measure Circle2Pi) := by
    rw [ae_map_iff hproj_meas.aemeasurable
      (ProbabilityTheory.measurableSet_ergodic_probabilityMeasure measurable_triplingMap)]
    filter_upwards [hae_erg] with P hP
    have hmp_snd : MeasurePreserving Prod.snd (P : Measure (ℝ × Circle2Pi))
        ((P : Measure (ℝ × Circle2Pi)).map Prod.snd) :=
      ⟨measurable_snd, rfl⟩
    exact hmp_snd.ergodic_of_ergodic_semiconj hP measurable_triplingMap
      (semiconj_snd_skewMap α β σ)
  have hπ'_eq : π' = ProbabilityTheory.ergodicMixingMeasure circleProbMeasure triplingMap :=
    ProbabilityTheory.eq_ergodicMixingMeasure_of_forall_lintegral_eq_of_ae_ergodic
      measurePreserving_triplingMap hbary hae_erg'
  have hπ'_dirac : π' = Measure.dirac circleProb := by
    rw [hπ'_eq, ProbabilityTheory.ergodicMixingMeasure_eq_dirac_of_ergodic ergodic_triplingMap]
    exact congrArg Measure.dirac (ProbabilityMeasure.toMeasure_injective coe_circleProb.symm)
  have hae_dirac : ∀ᵐ Q : ProbabilityMeasure Circle2Pi ∂π', Q = circleProb := by
    refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq (ν := fun Q ↦ Q)
      (ν' := fun _ ↦ circleProb) fun s hs ↦ ?_
    have hms : MeasurableSet {Q : ProbabilityMeasure Circle2Pi |
        (Q : Measure Circle2Pi) s = (circleProb : Measure Circle2Pi) s} :=
      measurableSet_eq_fun (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hs)
        measurable_const
    dsimp only [Filter.EventuallyEq]
    rw [hπ'_dirac, ae_dirac_iff hms]
  have hae_marg : ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi) ∂π,
      (P : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
    have h1 := ae_of_ae_map hproj_meas.aemeasurable hae_dirac
    filter_upwards [h1] with P hP
    have hP' := congrArg ProbabilityMeasure.toMeasure hP
    simpa [proj, ProbabilityMeasure.toMeasure_map, coe_circleProb] using hP'
  exact hae_erg.and hae_marg

/-- **Lemma 1 (`lemma:App_ergdec`), Part 1**: If there exists a $G_{\beta,\sigma}$-invariant
probability measure with $\theta$-marginal $\mathbb{P}$ assigning full measure to a Borel set $A$,
then there exists a $G_{\beta,\sigma}$-ergodic invariant probability measure with $\theta$-marginal
$\mathbb{P}$ assigning full measure to $A$. -/
theorem exists_ergodic_invariant_of_invariant {α β σ : ℝ}
    {A : Set (ℝ × Circle2Pi)} (hA : MeasurableSet A)
    {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (skewMap α β σ) μ μ)
    (hmarg : μ.map Prod.snd = circleProbMeasure)
    (hfull : μ A = 1) :
    ∃ ν : ProbabilityMeasure (ℝ × Circle2Pi),
      Ergodic (skewMap α β σ) (ν : Measure (ℝ × Circle2Pi)) ∧
        (ν : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
        (ν : Measure (ℝ × Circle2Pi)) A = 1 := by
  let π := ProbabilityTheory.ergodicMixingMeasure μ (skewMap α β σ)
  have hcoe : Measurable
      (ProbabilityMeasure.toMeasure : ProbabilityMeasure (ℝ × Circle2Pi) →
        Measure (ℝ × Circle2Pi)) := measurable_subtype_coe
  have hbary_compl : ∫⁻ P : ProbabilityMeasure (ℝ × Circle2Pi),
      (P : Measure (ℝ × Circle2Pi)) Aᶜ ∂π = 0 := by
    have hbind := congrArg (fun ν : Measure (ℝ × Circle2Pi) ↦ ν Aᶜ)
      (ProbabilityTheory.ergodicMixingMeasure_bind μ (skewMap α β σ))
    rw [Measure.bind_apply hA.compl hcoe.aemeasurable] at hbind
    rw [hbind, measure_compl hA (measure_ne_top μ A), hfull, measure_univ, tsub_self]
  have hae_compl : ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi) ∂π,
      (P : Measure (ℝ × Circle2Pi)) Aᶜ = 0 :=
    (lintegral_eq_zero_iff
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hA.compl)).mp hbary_compl
  have hae_both := (ae_ergodic_and_marginal_ergodicMixingMeasure hmp hmarg).and hae_compl
  obtain ⟨P, ⟨hErg, hPmarg⟩, hPcompl⟩ := hae_both.exists
  have hPA : (P : Measure (ℝ × Circle2Pi)) A = 1 := by
    rw [← compl_compl A, measure_compl hA.compl (measure_ne_top _ _), hPcompl, measure_univ,
      tsub_zero]
  exact ⟨P, hErg, hPmarg, hPA⟩

/-- **Lemma 1 (`lemma:App_ergdec`), Part 2**: If there exist two distinct
$G_{\beta,\sigma}$-invariant probability measures with $\theta$-marginal $\mathbb{P}$ both assigning
full measure to a Borel set $A$, then there exist two distinct $G_{\beta,\sigma}$-ergodic
invariant probability measures with $\theta$-marginal $\mathbb{P}$ assigning full measure to $A$. -/
theorem exists_pair_ergodic_invariant_of_ne {α β σ : ℝ}
    {A : Set (ℝ × Circle2Pi)} (hA : MeasurableSet A)
    {μ₁ μ₂ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmp₁ : MeasurePreserving (skewMap α β σ) μ₁ μ₁)
    (hmp₂ : MeasurePreserving (skewMap α β σ) μ₂ μ₂)
    (hmarg₁ : μ₁.map Prod.snd = circleProbMeasure)
    (hmarg₂ : μ₂.map Prod.snd = circleProbMeasure)
    (hfull₁ : μ₁ A = 1) (hfull₂ : μ₂ A = 1) (hne : μ₁ ≠ μ₂) :
    ∃ ν₁ ν₂ : ProbabilityMeasure (ℝ × Circle2Pi),
      ν₁ ≠ ν₂ ∧
      Ergodic (skewMap α β σ) (ν₁ : Measure (ℝ × Circle2Pi)) ∧
      Ergodic (skewMap α β σ) (ν₂ : Measure (ℝ × Circle2Pi)) ∧
      (ν₁ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
      (ν₂ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
      (ν₁ : Measure (ℝ × Circle2Pi)) A = 1 ∧
      (ν₂ : Measure (ℝ × Circle2Pi)) A = 1 := by
  obtain ⟨ν₁, hE₁, hm₁, hA₁⟩ := exists_ergodic_invariant_of_invariant hA hmp₁ hmarg₁ hfull₁
  by_contra hnone
  push Not at hnone
  have huniq : ∀ P : ProbabilityMeasure (ℝ × Circle2Pi),
      Ergodic (skewMap α β σ) (P : Measure (ℝ × Circle2Pi)) →
      (P : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure →
      (P : Measure (ℝ × Circle2Pi)) A = 1 → P = ν₁ := by
    intro P hPE hPm hPA
    by_contra hPne
    exact hnone P ν₁ hPne hPE hE₁ hPm hm₁ hPA hA₁
  have hbind_eq : ∀ (μ : Measure (ℝ × Circle2Pi)) [IsProbabilityMeasure μ],
      MeasurePreserving (skewMap α β σ) μ μ → μ.map Prod.snd = circleProbMeasure → μ A = 1 →
      μ = (ν₁ : Measure (ℝ × Circle2Pi)) := by
    intro μ _ hmp hmarg hfull
    let π := ProbabilityTheory.ergodicMixingMeasure μ (skewMap α β σ)
    have hcoe : Measurable
        (ProbabilityMeasure.toMeasure : ProbabilityMeasure (ℝ × Circle2Pi) →
          Measure (ℝ × Circle2Pi)) := measurable_subtype_coe
    have hbary_compl : ∫⁻ P : ProbabilityMeasure (ℝ × Circle2Pi),
        (P : Measure (ℝ × Circle2Pi)) Aᶜ ∂π = 0 := by
      have hbind := congrArg (fun ν : Measure (ℝ × Circle2Pi) ↦ ν Aᶜ)
        (ProbabilityTheory.ergodicMixingMeasure_bind μ (skewMap α β σ))
      rw [Measure.bind_apply hA.compl hcoe.aemeasurable] at hbind
      rw [hbind, measure_compl hA (measure_ne_top μ A), hfull, measure_univ, tsub_self]
    have hae_compl : ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi) ∂π,
        (P : Measure (ℝ × Circle2Pi)) Aᶜ = 0 :=
      (lintegral_eq_zero_iff
        (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hA.compl)).mp
        hbary_compl
    have hae_eq : ∀ᵐ P : ProbabilityMeasure (ℝ × Circle2Pi) ∂π, P = ν₁ := by
      filter_upwards [(ae_ergodic_and_marginal_ergodicMixingMeasure hmp hmarg).and hae_compl] with
        P ⟨⟨hPE, hPm⟩, hPc⟩
      apply huniq P hPE hPm
      rw [← compl_compl A, measure_compl hA.compl (measure_ne_top _ _), hPc, measure_univ,
        tsub_zero]
    ext S hS
    have hbind := congrArg (fun ν : Measure (ℝ × Circle2Pi) ↦ ν S)
      (ProbabilityTheory.ergodicMixingMeasure_bind μ (skewMap α β σ))
    rw [Measure.bind_apply hS hcoe.aemeasurable] at hbind
    have hcongr : (fun P : ProbabilityMeasure (ℝ × Circle2Pi) ↦ (P : Measure _) S) =ᵐ[π]
        fun _ ↦ (ν₁ : Measure _) S := by
      filter_upwards [hae_eq] with P hP
      rw [hP]
    rw [← hbind, lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  exact hne ((hbind_eq μ₁ hmp₁ hmarg₁ hfull₁).trans (hbind_eq μ₂ hmp₂ hmarg₂ hfull₂).symm)

private lemma eq_of_mapClusterPt_of_tendsto {α Z Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] [T2Space Y]
    {f : Filter α} {u : α → Z} {z : Z} (hz : MapClusterPt z f u)
    {Φ : Z → Y} (hΦ : Continuous Φ) {y : Y} (hy : Tendsto (Φ ∘ u) f (𝓝 y)) :
    Φ z = y := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hΦU, hyV, hUV⟩ := t2_separation hne
  have h1 : f.map (Φ ∘ u) ≤ 𝓝 y := hy
  have hV_ev : ∀ᶠ a in f, Φ (u a) ∈ V := h1 (hVo.mem_nhds hyV)
  have hpre_U : Φ ⁻¹' U ∈ 𝓝 z := hΦ.continuousAt.preimage_mem_nhds (hUo.mem_nhds hΦU)
  have hfreq : ∃ᶠ a in f, Φ (u a) ∈ U := mapClusterPt_iff_frequently.mp hz (Φ ⁻¹' U) hpre_U
  obtain ⟨a, haU, haV⟩ := (hfreq.and_eventually hV_ev).exists
  exact Set.disjoint_left.mp hUV haU haV

/-- **Random Krylov–Bogolyubov Theorem** (Crauel Corollary 6.13, Appendix A.16 line 1065):
for any compact positively invariant strip $K = [a, b] \times \mathbb{S}^1$ ($a \le b$) under
`skewMap α β σ`, there exists an ergodic `skewMap α β σ`-invariant probability measure $\mu$
with $\theta$-marginal $\mathbb{P}$ assigning full measure $1$ to $K$. -/
theorem exists_ergodic_invariant_supported_in_box {α β σ a b : ℝ} (hab : a ≤ b)
    (hinv : IsPosInvariantSet (skewMap α β σ) (Set.Icc a b ×ˢ (Set.univ : Set Circle2Pi))) :
    ∃ μ : ProbabilityMeasure (ℝ × Circle2Pi),
      Ergodic (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi)) ∧
        (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
        (μ : Measure (ℝ × Circle2Pi)) (Set.Icc a b ×ˢ (Set.univ : Set Circle2Pi)) = 1 := by
  let K : Set (ℝ × Circle2Pi) := Set.Icc a b ×ˢ (Set.univ : Set Circle2Pi)
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_univ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hmaps : MapsTo (skewMap α β σ) K K := (isPosInvariantSet_iff_mapsTo.mp hinv).2
  let GK : K → K := hmaps.restrict (skewMap α β σ) K K
  have hGK_cont : Continuous GK :=
    ((continuous_skewMap α β σ).comp continuous_subtype_val).subtype_mk _
  let s₀ : Circle2Pi → K := fun θ ↦ ⟨(a, θ), ⟨le_rfl, hab⟩, mem_univ θ⟩
  have hs₀_cont : Continuous s₀ :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  let ν₀ : ProbabilityMeasure K := circleProb.map s₀
  let avgMeas (N : ℕ) : Measure K :=
    ((N + 1 : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1), (ν₀ : Measure K).map (GK^[n])
  have hinv_ne_top (N : ℕ) : (N : ℝ≥0∞) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩
  have havg_prob (N : ℕ) : IsProbabilityMeasure (avgMeas N) := by
    refine ⟨?_⟩
    simp only [avgMeas, smul_apply, sum_apply,
      Measure.map_apply (hGK_cont.measurable.iterate _) MeasurableSet.univ,
      preimage_univ, measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, smul_eq_mul, Nat.cast_succ]
    exact ENNReal.inv_mul_cancel (by positivity) (hinv_ne_top N)
  let avgProb (N : ℕ) : ProbabilityMeasure K := ⟨avgMeas N, havg_prob N⟩
  obtain ⟨μK, hμK_pt⟩ := exists_clusterPt_of_compactSpace (Filter.map avgProb atTop)
  have hμK_map : MapClusterPt μK atTop avgProb := hμK_pt
  let projK : K → Circle2Pi := Prod.snd ∘ Subtype.val
  have hprojK_cont : Continuous projK := continuous_snd.comp continuous_subtype_val
  have hGK_semi_proj : Semiconj projK GK triplingMap := fun x ↦ by
    simp [projK, GK, skewMap_def]
  have hGK_iter_semi_proj (n : ℕ) : Semiconj projK (GK^[n]) (triplingMap^[n]) :=
    hGK_semi_proj.iterate_right n
  have hmarg_avg (N : ℕ) : (avgProb N).map projK = circleProb := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map projK (avgMeas N) = (circleProb : Measure Circle2Pi)
    rw [Measure.map_smul _ hprojK_cont.measurable.aemeasurable,
      Measure.map_finset_sum hprojK_cont.measurable.aemeasurable]
    have hterm : ∀ n : ℕ, ((ν₀ : Measure K).map (GK^[n])).map projK = circleProbMeasure := by
      intro n
      have hcomp1 : projK ∘ GK^[n] = triplingMap^[n] ∘ projK := by
        ext z; exact hGK_iter_semi_proj n z
      rw [Measure.map_map hprojK_cont.measurable (hGK_cont.measurable.iterate n), hcomp1,
        ← Measure.map_map (measurable_triplingMap.iterate n) hprojK_cont.measurable]
      have hν₀_proj : (ν₀ : Measure K).map projK = circleProbMeasure := by
        have hid : projK ∘ s₀ = id := by ext θ; rfl
        calc (ν₀ : Measure K).map projK
            = (circleProbMeasure.map s₀).map projK := by
              rw [ProbabilityMeasure.toMeasure_map, coe_circleProb]
          _ = circleProbMeasure.map (projK ∘ s₀) :=
              Measure.map_map hprojK_cont.measurable hs₀_cont.measurable
          _ = circleProbMeasure := by rw [hid, Measure.map_id]
      rw [hν₀_proj, (measurePreserving_triplingMap.iterate n).map_eq]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const, Finset.card_range]
    ext B _
    rw [smul_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (hinv_ne_top N), one_mul, coe_circleProb]
  have hμK_marg : μK.map projK = circleProb := by
    have htend : Tendsto ((fun P : ProbabilityMeasure K ↦ P.map projK) ∘ avgProb) atTop
        (𝓝 circleProb) :=
      tendsto_const_nhds.congr fun N ↦ (hmarg_avg N).symm
    exact eq_of_mapClusterPt_of_tendsto hμK_map (ProbabilityMeasure.continuous_map hprojK_cont)
      htend
  have hμK_inv : μK.map GK = μK := by
    apply ProbabilityMeasure.eq_of_forall_integral_eq
    intro f
    have hcomp_f : Continuous (fun P : ProbabilityMeasure K ↦
        ∫ z, f (GK z) ∂(P : Measure K) - ∫ z, f z ∂(P : Measure K)) := by
      have hf1 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (f.compContinuous ⟨GK, hGK_cont⟩)
      have hf2 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
      exact hf1.sub hf2
    have htend_zero : Tendsto (fun N : ℕ ↦
        ∫ z, f (GK z) ∂(avgProb N : Measure K) - ∫ z, f z ∂(avgProb N : Measure K))
        atTop (𝓝 0) := by
      have hterm_eq (N : ℕ) :
          ∫ z, f (GK z) ∂(avgProb N : Measure K) - ∫ z, f z ∂(avgProb N : Measure K) =
            (N + 1 : ℝ)⁻¹ * (∫ z, f (GK^[N + 1] z) ∂(ν₀ : Measure K) -
              ∫ z, f z ∂(ν₀ : Measure K)) := by
        have hsm (g : K →ᵇ ℝ) :
            ∫ z, g z ∂(avgProb N : Measure K) =
              (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
                ∫ z, g (GK^[n] z) ∂(ν₀ : Measure K) := by
          change ∫ z, g z ∂(((N + 1 : ℝ≥0∞)⁻¹) •
              ∑ n ∈ Finset.range (N + 1), (ν₀ : Measure K).map (GK^[n])) = _
          rw [integral_smul_measure, ENNReal.toReal_inv,
            ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
            ENNReal.toReal_natCast, ENNReal.toReal_one, integral_finsetSum_measure, smul_eq_mul]
          · congr 1
            exact Finset.sum_congr rfl fun n _ ↦
              integral_map (hGK_cont.measurable.iterate n).aemeasurable
                g.continuous.aestronglyMeasurable
          · intro n _
            exact g.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hf1 :
            ∫ z, f (GK z) ∂(avgProb N : Measure K) =
              (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
                ∫ z, (f.compContinuous ⟨GK, hGK_cont⟩) (GK^[n] z) ∂(ν₀ : Measure K) :=
          hsm (f.compContinuous ⟨GK, hGK_cont⟩)
        rw [hf1, hsm f, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        have hsucc (n : ℕ) :
            ∫ z, (f.compContinuous ⟨GK, hGK_cont⟩) (GK^[n] z) ∂(ν₀ : Measure K) =
              ∫ z, f (GK^[n + 1] z) ∂(ν₀ : Measure K) := by
          congr 1; ext z; simp [iterate_succ_apply']
        simp_rw [hsucc]
        rw [Finset.sum_range_sub (fun n ↦ ∫ z, f (GK^[n] z) ∂(ν₀ : Measure K)) (N + 1)]
        simp
      have hbound (N : ℕ) :
          ‖∫ z, f (GK z) ∂(avgProb N : Measure K) - ∫ z, f z ∂(avgProb N : Measure K)‖ ≤
            (2 * ‖f‖) / (N + 1 : ℝ) := by
        rw [hterm_eq N, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ N + 1)), inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc |∫ z, f (GK^[N + 1] z) ∂(ν₀ : Measure K) - ∫ z, f z ∂(ν₀ : Measure K)|
            ≤ |∫ z, f (GK^[N + 1] z) ∂(ν₀ : Measure K)| + |∫ z, f z ∂(ν₀ : Measure K)| :=
              abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := by
              refine add_le_add ?_ ?_
              · calc |∫ z, f (GK^[N + 1] z) ∂(ν₀ : Measure K)|
                    ≤ ∫ z, |f (GK^[N + 1] z)| ∂(ν₀ : Measure K) := abs_integral_le_integral_abs
                  _ ≤ ∫ _z : K, ‖f‖ ∂(ν₀ : Measure K) :=
                      integral_mono
                        ((f.continuous.comp (hGK_cont.iterate _)).integrable_of_hasCompactSupport
                          (HasCompactSupport.of_compactSpace _)).abs
                        (integrable_const _)
                        fun z ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (GK^[N + 1] z)
                  _ = ‖f‖ := by simp
              · calc |∫ z, f z ∂(ν₀ : Measure K)|
                    ≤ ∫ z, |f z| ∂(ν₀ : Measure K) := abs_integral_le_integral_abs
                  _ ≤ ∫ _z : K, ‖f‖ ∂(ν₀ : Measure K) :=
                      integral_mono (f.integrable _).abs (integrable_const _)
                        fun z ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z
                  _ = ‖f‖ := by simp
          _ = 2 * ‖f‖ := by ring
      refine squeeze_zero_norm hbound ?_
      have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop ht
    have hval := eq_of_mapClusterPt_of_tendsto hμK_map hcomp_f htend_zero
    rw [sub_eq_zero] at hval
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hGK_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable, hval]
  let μ₀ : Measure (ℝ × Circle2Pi) := (μK : Measure K).map Subtype.val
  have : IsProbabilityMeasure μ₀ :=
    show IsProbabilityMeasure ((μK : Measure K).map Subtype.val) from inferInstance
  have hmp₀ : MeasurePreserving (skewMap α β σ) μ₀ μ₀ := by
    refine ⟨measurable_skewMap α β σ, ?_⟩
    have hcomp : skewMap α β σ ∘ Subtype.val = Subtype.val ∘ GK := rfl
    rw [Measure.map_map (measurable_skewMap α β σ) measurable_subtype_coe, hcomp,
      ← Measure.map_map measurable_subtype_coe hGK_cont.measurable]
    have hμK_eq : (μK : Measure K).map GK = (μK : Measure K) :=
      congrArg ProbabilityMeasure.toMeasure hμK_inv
    rw [hμK_eq]
  have hmarg₀ : μ₀.map Prod.snd = circleProbMeasure := by
    rw [Measure.map_map measurable_snd measurable_subtype_coe]
    have h1 := congrArg ProbabilityMeasure.toMeasure hμK_marg
    simpa [projK, ProbabilityMeasure.toMeasure_map, coe_circleProb] using h1
  have hfull₀ : μ₀ K = 1 := by
    rw [Measure.map_apply measurable_subtype_coe hK_cpt.measurableSet,
      Subtype.coe_preimage_self, measure_univ]
  exact exists_ergodic_invariant_of_invariant hK_cpt.measurableSet hmp₀ hmarg₀ hfull₀

end Papers.arxiv_2405_11680
