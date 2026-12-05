module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. García-Naranjo, R. Ortega, A. J.
   Ureña, "Invariant measures as obstructions to attractors in dynamical systems and their role
   in nonholonomic mechanics", arXiv:2404.14156, https://arxiv.org/abs/2404.14156, DOI:
   https://doi.org/10.1134/s156035472456003x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Invariant Measures of Class A as Obstructions to Attractors

This module formalizes Section 2 of García-Naranjo, Ortega, and Ureña
(`arXiv:2404.14156`): measures of class $\mathcal{A}$ having locally integrable, almost-everywhere
strictly positive densities, complete continuous and vector-field flows, attractors, and the
obstruction theorems proving that no invariant measure of class $\mathcal{A}$ can exist in the
presence of an attractor or a zero-measure partial attractor, together with the 2D linear saddle
and 1D $\sin^2 x$ examples.

## Main declarations

* `Papers.arxiv_2404_14156.densityMeasure`: the measure `ν.withDensity (fun x ↦ .ofReal (M x))`
  associated with a real-valued density `M`.
* `Papers.arxiv_2404_14156.InClassA`: predicate stating that a measure `μ` is given by
  `densityMeasure ν M` for a measurable, locally integrable, `ν`-a.e. strictly positive `M`.
* `Papers.arxiv_2404_14156.CompleteFlow` and `Papers.arxiv_2404_14156.IsVectorFieldFlow`:
  complete one-parameter topological and ODE flows on a phase space.
* `Papers.arxiv_2404_14156.IsFlowInvariantMeasure`: invariance of a measure under a complete
  flow (`∀ t, MeasurePreserving (φ t) μ μ`).
* `Papers.arxiv_2404_14156.IsAttractor`: compact invariant set attracting an open neighborhood.
* `Papers.arxiv_2404_14156.not_inClassA_invariant_of_isAttractor`: non-existence of invariant
  measures in class $\mathcal{A}$ when an attractor exists (`\ref{P:attractor-measure}`).
* `Papers.arxiv_2404_14156.not_inClassA_invariant_of_partial_attractor`: extension to zero-measure
  compact sets attracting a nonempty open set (`\ref{rmk:measurezeroW}`).
* `Papers.arxiv_2404_14156.linear2D_inClassA_invariant` and
  `Papers.arxiv_2404_14156.linear2D_no_strictly_pos_liouville`: the 2D linear system
  `\eqref{eq:2Dexample}` admitting an invariant class $\mathcal{A}$ measure with vanishing density
  on the axes, while admitting no strictly positive $C^1$ invariant density.
* `Papers.arxiv_2404_14156.sinSq1DFlow_isVectorFieldFlow` and
  `Papers.arxiv_2404_14156.sinSq1D_no_inClassA_invariant`: completeness of the flow of
  $x' = \sin^2 x$ on $\mathbb{R}$ and non-existence of an invariant class $\mathcal{A}$ measure
  due to the zero-measure partial attractor $K = \{0\}$ (`\ref{rmk:measurezeroW}`).

## Source correspondence

* Equation `\eqref{eq:in}` (lines 222–227): `densityMeasure`, `InClassA`.
* Equation `\eqref{eq:de}` (lines 267–278): `CompleteFlow`, `IsVectorFieldFlow`,
  `IsFlowInvariantMeasure`.
* Equation `\eqref{eq:2Dexample}` (lines 293–304): `linear2DField`, `linear2DFlow`,
  `linear2DDensity`, `linear2D_inClassA_invariant`, `linear2D_no_strictly_pos_liouville`.
* Proposition `\ref{P:attractor-measure}` (lines 322–359):
  `not_inClassA_invariant_of_isAttractor`.
* Remark `\ref{rmk:measurezeroW}` (lines 371–380):
  `not_inClassA_invariant_of_partial_attractor`, `sinSq1DFlow_isVectorFieldFlow`,
  `sinSq1D_no_inClassA_invariant`.
* Manifold extension `\mathcal{A}(\mathcal{M})` (lines 382–405): `InClassA` parameterized by an
  arbitrary reference measure `ν` (such as Riemannian volume `μ_g`) and general metric-space
  obstruction `not_inClassA_invariant_of_isAttractor_metric`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14156

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ClassAMeasures

variable {X : Type*} [MeasurableSpace X]

/-- The measure `ν.withDensity (fun x ↦ ENNReal.ofReal (M x))` induced by a real-valued density
`M : X → ℝ` with respect to a reference measure `ν`. -/
noncomputable def densityMeasure (ν : Measure X) (M : X → ℝ) : Measure X :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (M x))

lemma densityMeasure_def (ν : Measure X) (M : X → ℝ) :
    densityMeasure ν M = ν.withDensity (fun x ↦ ENNReal.ofReal (M x)) := rfl

@[simp]
lemma densityMeasure_apply (ν : Measure X) (M : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    densityMeasure ν M s = ∫⁻ x in s, ENNReal.ofReal (M x) ∂ν :=
  withDensity_apply _ hs

/-- A measure `μ` belongs to class $\mathcal{A}$ with respect to a reference measure `ν` if
`μ = M ν` for a measurable, locally integrable function `M : X → ℝ` that is strictly positive
`ν`-almost everywhere (`\eqref{eq:in}`). -/
def InClassA [TopologicalSpace X] (ν μ : Measure X) : Prop :=
  ∃ M : X → ℝ, Measurable M ∧ LocallyIntegrable M ν ∧ (∀ᵐ x ∂ν, 0 < M x) ∧
    μ = densityMeasure ν M

lemma inClassA_iff [TopologicalSpace X] {ν μ : Measure X} :
    InClassA ν μ ↔ ∃ M : X → ℝ, Measurable M ∧ LocallyIntegrable M ν ∧ (∀ᵐ x ∂ν, 0 < M x) ∧
      μ = densityMeasure ν M := Iff.rfl

/-- Every measure in class $\mathcal{A}$ assigns strictly positive measure to every nonempty open
set whenever the reference measure `ν` does. -/
lemma InClassA.isOpenPosMeasure [TopologicalSpace X] [BorelSpace X] {ν μ : Measure X}
    [Measure.IsOpenPosMeasure ν] (hμ : InClassA ν μ) : Measure.IsOpenPosMeasure μ := by
  rcases hμ with ⟨M, hM_meas, _, hM_pos, rfl⟩
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [densityMeasure_apply _ _ hU.measurableSet]
  intro hzero
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (M x) := ENNReal.measurable_ofReal.comp hM_meas
  rw [setLIntegral_eq_zero_iff hU.measurableSet hmeas] at hzero
  have hae : ∀ᵐ x ∂ν, x ∉ U := by
    filter_upwards [hM_pos, hzero] with x hx_pos hx_zero hxU
    exact (ENNReal.ofReal_pos.mpr hx_pos).ne' (hx_zero hxU)
  have hU_zero : ν U = 0 := by
    have h1 : ν {a | ¬ a ∉ U} = 0 := ae_iff.mp hae
    have heq : {a : X | ¬ a ∉ U} = U := by
      ext a
      exact Classical.not_not
    rwa [heq] at h1
  exact (hU.measure_pos ν hne).ne' hU_zero

/-- Every measure in class $\mathcal{A}$ is finite on compact sets (`IsFiniteMeasureOnCompacts`). -/
lemma InClassA.isFiniteMeasureOnCompacts [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {ν μ : Measure X} (hμ : InClassA ν μ) : IsFiniteMeasureOnCompacts μ := by
  rcases hμ with ⟨M, _, hM_loc, _, rfl⟩
  refine ⟨fun K hK ↦ ?_⟩
  have h_int : IntegrableOn M K ν := hM_loc.integrableOn_isCompact hK
  rw [densityMeasure_apply _ _ hK.measurableSet]
  have hle : ∫⁻ x in K, ENNReal.ofReal (M x) ∂ν ≤ ∫⁻ x in K, ‖M x‖ₑ ∂ν :=
    lintegral_mono (μ := ν.restrict K) fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (M x))
  exact hle.trans_lt h_int.2

/-- A measure in class $\mathcal{A}$ is absolutely continuous with respect to `ν`, hence vanishes on
every `ν`-null set. -/
lemma InClassA.measure_eq_zero_of_null [TopologicalSpace X] {ν μ : Measure X} (hμ : InClassA ν μ)
    {s : Set X} (hs : ν s = 0) : μ s = 0 := by
  rcases hμ with ⟨M, _, _, _, rfl⟩
  exact withDensity_absolutelyContinuous ν _ hs

end ClassAMeasures

section FlowsAndAttractors

/-- A complete continuous one-parameter flow $\{\phi_t\}_{t \in \mathbb{R}}$ on a topological space
`X`. -/
structure CompleteFlow (X : Type*) [TopologicalSpace X] (φ : ℝ → X → X) : Prop where
  /-- Identity at `t = 0`. -/
  map_zero : ∀ x : X, φ 0 x = x
  /-- Semigroup / group law `φ (t + s) x = φ t (φ s x)`. -/
  map_add : ∀ (t s : ℝ) (x : X), φ (t + s) x = φ t (φ s x)
  /-- Continuity of each time-`t` map `φ t`. -/
  continuous_apply : ∀ t : ℝ, Continuous (φ t)

lemma CompleteFlow.left_inv {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) (t : ℝ) (x : X) : φ (-t) (φ t x) = x := by
  rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]

lemma CompleteFlow.right_inv {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) (t : ℝ) (x : X) : φ t (φ (-t) x) = x := by
  rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]

lemma CompleteFlow.bijective {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) (t : ℝ) : Function.Bijective (φ t) :=
  ⟨fun x y hxy ↦ by rw [← hφ.left_inv t x, ← hφ.left_inv t y, hxy],
   fun y ↦ ⟨φ (-t) y, hφ.right_inv t y⟩⟩

/-- Each time-`t` map of a complete flow is a homeomorphism. -/
def CompleteFlow.homeomorph {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) (t : ℝ) : X ≃ₜ X where
  toFun := φ t
  invFun := φ (-t)
  left_inv := hφ.left_inv t
  right_inv := hφ.right_inv t
  continuous_toFun := hφ.continuous_apply t
  continuous_invFun := hφ.continuous_apply (-t)

/-- A complete flow $\{\phi_t\}_{t \in \mathbb{R}}$ generated by an autonomous vector field
`X : E → E` on a real normed space `E` (`\eqref{eq:de}`). -/
structure IsVectorFieldFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (φ : ℝ → E → E) : Prop extends CompleteFlow E φ where
  /-- Differential equation `d/dt φ t x = X (φ t x)`. -/
  hasDerivAt : ∀ (t : ℝ) (x : E), HasDerivAt (fun s ↦ φ s x) (X (φ t x)) t

/-- Invariance of a measure `μ` under a flow $\{\phi_t\}_{t \in \mathbb{R}}$: each `φ t` is
measure-preserving (`MeasurePreserving (φ t) μ μ`). -/
def IsFlowInvariantMeasure {X : Type*} [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) :
    Prop :=
  ∀ t : ℝ, MeasurePreserving (φ t) μ μ

/-- For a complete Borel flow, `IsFlowInvariantMeasure φ μ` is equivalent to the set-image
formulation `μ (φ t '' A) = μ A` for all measurable `A` (lines 273–276). -/
lemma isFlowInvariantMeasure_iff_image {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {φ : ℝ → X → X} (hφ : CompleteFlow X φ) {μ : Measure X} :
    IsFlowInvariantMeasure φ μ ↔ ∀ (t : ℝ) (A : Set X), MeasurableSet A → μ (φ t '' A) = μ A := by
  constructor
  · intro hinv t A hA
    have heq : φ t '' A = φ (-t) ⁻¹' A := (hφ.homeomorph t).image_eq_preimage_symm A
    rw [heq]
    exact (hinv (-t)).measure_preimage hA.nullMeasurableSet
  · intro himg t
    refine ⟨(hφ.continuous_apply t).measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (hφ.continuous_apply t).measurable hA]
    have heq : φ t ⁻¹' A = φ (-t) '' A := by
      simpa [CompleteFlow.homeomorph] using ((hφ.homeomorph (-t)).image_eq_preimage_symm A).symm
    rw [heq]
    exact himg (-t) A hA

/-- A nonempty compact invariant set `K` is an *attractor* for `φ` if it attracts all points in
some open neighborhood `W ⊇ K` as `t → +∞` (lines 306–315). -/
def IsAttractor {X : Type*} [PseudoMetricSpace X] (φ : ℝ → X → X) (K : Set X) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (∀ t : ℝ, φ t '' K = K) ∧
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧
      ∀ x ∈ W, Tendsto (fun t ↦ Metric.infDist (φ t x) K) atTop (𝓝 0)

/-- Core Egorov obstruction lemma (lines 326–359): if `K` is nonempty compact, `W` is nonempty open
with `dist (φ t x) K → 0` for all `x ∈ W`, `μ` is finite on compacts and invariant under `φ`, and
some closed `r`-neighborhood `K_r = Metric.cthickening r K` (`r > 0`) has strictly smaller measure
than a bounded open subset `W' ⊆ W`, then `False`. -/
theorem not_flowInvariant_of_attracts_with_small_cthickening {X : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (hinv : IsFlowInvariantMeasure φ μ) {K W W' : Set X} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hW'_open : IsOpen W') (hW'_sub : W' ⊆ W)
    (hW'_bdd : Bornology.IsBounded W')
    (hatt : ∀ x ∈ W, Tendsto (fun t ↦ Metric.infDist (φ t x) K) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hsmall : μ (Metric.cthickening r K) < μ W') : False := by
  let Kr : Set X := Metric.cthickening r K
  have hKr_comp : IsCompact Kr := hK_comp.cthickening
  have hKr_meas : MeasurableSet Kr := hKr_comp.measurableSet
  have hW'_meas : MeasurableSet W' := hW'_open.measurableSet
  have hW'_fin : μ W' < ⊤ := hW'_bdd.isCompact_closure.measure_lt_top.trans_le'
    (measure_mono subset_closure)
  set δ_enn : ℝ≥0∞ := (μ W' - μ Kr) / 2
  have hdiff_pos : 0 < μ W' - μ Kr := tsub_pos_of_lt hsmall
  have hδ_pos : 0 < δ_enn := ENNReal.div_pos hdiff_pos.ne' (by norm_num)
  have hδ_lt : δ_enn < μ W' - μ Kr := ENNReal.half_lt_self hdiff_pos.ne'
    (ne_top_of_le_ne_top hW'_fin.ne tsub_le_self)
  -- Sequence of indicator functions `f n = indicator Kr 1 ∘ φ n` on `W'`
  let f : ℕ → X → ℝ := fun n x ↦ Kr.indicator (fun _ ↦ (1 : ℝ)) (φ (n : ℝ) x)
  have hf_meas : ∀ n : ℕ, StronglyMeasurable (f n) := fun n ↦
    (stronglyMeasurable_const.indicator hKr_meas).comp_measurable
      (hφ.continuous_apply (n : ℝ)).measurable
  have hf_lim : ∀ x ∈ W', Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 1) := by
    intro x hxW'
    have hdist := (hatt x (hW'_sub hxW')).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, Metric.infDist (φ (n : ℝ) x) K < r :=
      (tendsto_order.mp hdist).2 r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hmem : φ (n : ℝ) x ∈ Kr := by
      dsimp [Kr]
      rw [Metric.cthickening_eq_preimage_infEDist, mem_preimage, mem_Iic]
      rw [Metric.infDist_eq_iInf] at hn
      have hne : Nonempty K := hK_ne.to_subtype
      rcases exists_lt_of_ciInf_lt hn with ⟨⟨y, hyK⟩, hy_lt⟩
      calc
        Metric.infEDist (φ (n : ℝ) x) K ≤ edist (φ (n : ℝ) x) y :=
          Metric.infEDist_le_edist_of_mem hyK
        _ = ENNReal.ofReal (dist (φ (n : ℝ) x) y) := edist_dist _ _
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hy_lt.le
    simp [f, hmem]
  -- Apply Egorov's theorem on `W'`
  obtain ⟨E, _, hE_meas, hE_lt, hE_unif⟩ := tendstoUniformlyOn_of_ae_tendsto hf_meas
    stronglyMeasurable_const hW'_meas hW'_fin.ne
    (Eventually.of_forall fun x hx ↦ hf_lim x hx) hδ_pos
  let Wstar : Set X := W' \ E
  have hWstar_meas : MeasurableSet Wstar := hW'_meas.diff hE_meas
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hE_unif (1 / 2) (by norm_num)).exists
  have hsub_Kr : φ (N : ℝ) '' Wstar ⊆ Kr := by
    rintro _ ⟨x, ⟨hxW', hxnotE⟩, rfl⟩
    have hx_diff := hN x ⟨hxW', hxnotE⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hx_diff
    by_contra hnot
    have hzero : f N x = 0 := indicator_of_notMem hnot _
    linarith [hx_diff.1]
  have hmeas_Wstar : μ Wstar ≤ μ Kr := by
    calc
      μ Wstar = μ (φ (N : ℝ) '' Wstar) :=
        ((isFlowInvariantMeasure_iff_image hφ).mp hinv N Wstar hWstar_meas).symm
      _ ≤ μ Kr := measure_mono hsub_Kr
  have hsplit : μ W' ≤ μ Wstar + μ E := by
    calc
      μ W' ≤ μ (Wstar ∪ E) := measure_mono (fun x hx ↦ by
        by_cases hxE : x ∈ E
        · exact Or.inr hxE
        · exact Or.inl ⟨hx, hxE⟩)
      _ ≤ μ Wstar + μ E := measure_union_le _ _
  have hlt_W' : μ Wstar + μ E < μ W' := by
    calc
      μ Wstar + μ E ≤ μ Kr + δ_enn := add_le_add hmeas_Wstar hE_lt
      _ < μ Kr + (μ W' - μ Kr) := ENNReal.add_lt_add_left hKr_comp.measure_lt_top.ne hδ_lt
      _ = μ W' := add_tsub_cancel_of_le hsmall.le
  exact lt_irrefl _ (hsplit.trans_lt hlt_W')

/-- **Proposition `\ref{P:attractor-measure}`** (metric/manifold version): on any connected,
noncompact proper metric space `X` (including $\mathbb{R}^N$ for $N \ge 1$ and connected noncompact
Riemannian manifolds), if a complete flow $\{\phi_t\}_{t \in \mathbb{R}}$ has an attractor `K`, then
there is no invariant measure in class $\mathcal{A}$ with respect to any open-positive locally
finite reference measure `ν`. -/
theorem not_inClassA_invariant_of_isAttractor_metric {X : Type*} [MetricSpace X] [ProperSpace X]
    [ConnectedSpace X] [NoncompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [Measure.IsOpenPosMeasure ν] {φ : ℝ → X → X}
    (hφ : CompleteFlow X φ) {K : Set X} (hatt : IsAttractor φ K) :
    ¬ ∃ μ : Measure X, InClassA ν μ ∧ IsFlowInvariantMeasure φ μ := by
  rintro ⟨μ, hμA, hinv⟩
  have : Measure.IsOpenPosMeasure μ := hμA.isOpenPosMeasure
  have : IsFiniteMeasureOnCompacts μ := hμA.isFiniteMeasureOnCompacts
  rcases hatt with ⟨hK_ne, hK_comp, _, W, hW_open, hKW, hattW⟩
  -- Shrink `W` to a bounded open neighborhood `W'` of `K`
  let W' : Set X := W ∩ Metric.thickening 1 K
  have hW'_open : IsOpen W' := hW_open.inter Metric.isOpen_thickening
  have hKW' : K ⊆ W' := subset_inter hKW (Metric.self_subset_thickening (by norm_num) K)
  have hW'_bdd : Bornology.IsBounded W' :=
    (hK_comp.isBounded.thickening).subset inter_subset_right
  -- Choose `r > 0` with `Metric.cthickening r K ⊆ W'`
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_cthickening_subset_open hW'_open hKW'
  -- Since `X` is connected and noncompact while `Metric.cthickening r K` is compact (and nonempty),
  -- `W' \ Metric.cthickening r K` is nonempty open, hence has positive `μ`-measure.
  have hKr_comp : IsCompact (Metric.cthickening r K) := hK_comp.cthickening
  have hKr_closed : IsClosed (Metric.cthickening r K) := Metric.isClosed_cthickening
  have hdiff_open : IsOpen (W' \ Metric.cthickening r K) := hW'_open.sdiff hKr_closed
  have hdiff_ne : (W' \ Metric.cthickening r K).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have h_eq : Metric.cthickening r K = W' := subset_antisymm hr_sub hempty
    have hclopen : IsClopen (Metric.cthickening r K) := ⟨hKr_closed, h_eq ▸ hW'_open⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exact hK_ne.ne_empty (eq_empty_of_subset (Metric.self_subset_cthickening K) hemp)
    · exact NoncompactSpace.noncompact_univ (huniv ▸ hKr_comp)
  have hW'_fin : μ W' < ⊤ := hW'_bdd.isCompact_closure.measure_lt_top.trans_le'
    (measure_mono subset_closure)
  have hsmall : μ (Metric.cthickening r K) < μ W' := by
    have hpos : 0 < μ (W' \ Metric.cthickening r K) := hdiff_open.measure_pos μ hdiff_ne
    rw [measure_sdiff hr_sub hKr_comp.nullMeasurableSet hKr_comp.measure_lt_top.ne] at hpos
    exact tsub_pos_iff_lt.mp hpos
  exact not_flowInvariant_of_attracts_with_small_cthickening hφ hinv hK_ne hK_comp
    hW'_open inter_subset_left hW'_bdd hattW hr_pos hsmall

/-- **Proposition `\ref{P:attractor-measure}`** on $\mathbb{R}^N$ ($N \ge 1$): if a complete flow
$\{\phi_t\}_{t \in \mathbb{R}}$ on $\mathbb{R}^N$ has an attractor `K`, then there are no
invariant measures in class $\mathcal{A}$ with respect to Lebesgue measure. -/
theorem not_inClassA_invariant_of_isAttractor {N : ℕ} [NeZero N]
    {φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} (hφ : CompleteFlow (Fin N → ℝ) φ)
    {K : Set (Fin N → ℝ)} (hatt : IsAttractor φ K) :
    ¬ ∃ μ : Measure (Fin N → ℝ), InClassA volume μ ∧ IsFlowInvariantMeasure φ μ :=
  not_inClassA_invariant_of_isAttractor_metric hφ hatt

/-- **Remark `\ref{rmk:measurezeroW}`**: if `K` is a nonempty compact set of `ν`-measure zero and
there exists a nonempty open set `W` such that `dist (φ t x) K → 0` as `t → +∞` for every `x ∈ W`,
then there is no invariant measure in class $\mathcal{A}$ (even if `K` is not contained in `W`). -/
theorem not_inClassA_invariant_of_partial_attractor {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [Measure.IsOpenPosMeasure ν]
    {φ : ℝ → X → X} (hφ : CompleteFlow X φ) {K W : Set X}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_null : ν K = 0)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hatt : ∀ x ∈ W, Tendsto (fun t ↦ Metric.infDist (φ t x) K) atTop (𝓝 0)) :
    ¬ ∃ μ : Measure X, InClassA ν μ ∧ IsFlowInvariantMeasure φ μ := by
  rintro ⟨μ, hμA, hinv⟩
  have : Measure.IsOpenPosMeasure μ := hμA.isOpenPosMeasure
  have : IsFiniteMeasureOnCompacts μ := hμA.isFiniteMeasureOnCompacts
  obtain ⟨w₀, hw₀⟩ := hW_ne
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open w₀ hw₀
  let W' : Set X := Metric.ball w₀ ε
  have hW'_open : IsOpen W' := Metric.isOpen_ball
  have hW'_ne : W'.Nonempty := ⟨w₀, Metric.mem_ball_self hε_pos⟩
  have hW'_bdd : Bornology.IsBounded W' := Metric.isBounded_ball
  have hW'_pos : 0 < μ W' := hW'_open.measure_pos μ hW'_ne
  have hμK_zero : μ K = 0 := hμA.measure_eq_zero_of_null hK_null
  -- As `n → ∞`, `Metric.cthickening (1 / (n + 1 : ℝ)) K` shrinks to `K`, so its `μ`-measure
  -- tends to `μ K = 0` and eventually drops below `μ W' > 0`.
  let seq : ℕ → Set X := fun n ↦ Metric.cthickening (1 / ((n : ℝ) + 1)) K
  have hseq_anti : Antitone seq := fun m n hmn ↦
    Metric.cthickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) K
  have hseq_null : ∀ n : ℕ, NullMeasurableSet (seq n) μ := fun n ↦
    (hK_comp.cthickening).nullMeasurableSet
  have hseq_fin : ∃ n : ℕ, μ (seq n) ≠ ⊤ := ⟨0, (hK_comp.cthickening).measure_lt_top.ne⟩
  have hinter : (⋂ n : ℕ, seq n) = K := by
    ext x
    simp only [mem_iInter, seq, Metric.cthickening_eq_preimage_infEDist, mem_preimage, mem_Iic]
    constructor
    · intro hx
      have h0 : Metric.infEDist x K = 0 := by
        refine le_antisymm ?_ zero_le
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ : ℝ))
        have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : 1 / ((n : ℝ) + 1) ≤ (δ : ℝ) := by
          rw [div_le_iff₀ hpos_n]
          have h1 : 1 < (n : ℝ) * (δ : ℝ) := (div_lt_iff₀ hδ_pos).mp hn
          nlinarith
        calc
          Metric.infEDist x K ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hx n
          _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hle
          _ = 0 + δ := by rw [zero_add, ENNReal.ofReal_coe_nnreal]
      exact (Metric.mem_iff_infEDist_zero_of_closed hK_comp.isClosed).mpr h0
    · intro hxK n
      rw [Metric.infEDist_zero_of_mem hxK]
      exact zero_le
  have htend : Tendsto (fun n : ℕ ↦ μ (seq n)) atTop (𝓝 (μ K)) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop hseq_null hseq_anti hseq_fin
  rw [hμK_zero] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (μ W') hW'_pos).exists
  exact not_flowInvariant_of_attracts_with_small_cthickening hφ hinv hK_ne hK_comp
    hW'_open hball_sub hW'_bdd hatt (by positivity) hn

end FlowsAndAttractors

section SectionTwoExamples

/-- The 2D linear saddle vector field `X(x₁, x₂) = (-x₁, 2 x₂)` (`\eqref{eq:2Dexample}`). -/
def linear2DField (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 0, 2 * x 1]

/-- Complete flow `φ_t(x₁, x₂) = (e^{-t} x₁, e^{2t} x₂)` of `linear2DField`. -/
noncomputable def linear2DFlow (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-t) * x 0, Real.exp (2 * t) * x 1]

/-- Density `M(x₁, x₂) = |x₁|^5 x₂^2` from `\eqref{eq:2Dexample}`. -/
def linear2DDensity (x : Fin 2 → ℝ) : ℝ := |x 0| ^ 5 * (x 1) ^ 2

lemma linear2DFlow_isVectorFieldFlow : IsVectorFieldFlow linear2DField linear2DFlow where
  map_zero x := by
    ext i; fin_cases i <;> simp [linear2DFlow]
  map_add t s x := by
    ext i
    fin_cases i
    · dsimp [linear2DFlow]
      rw [neg_add, Real.exp_add]
      ring
    · dsimp [linear2DFlow]
      rw [mul_add, Real.exp_add]
      ring
  continuous_apply t := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> dsimp [linear2DFlow] <;> fun_prop
  hasDerivAt t x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · dsimp [linear2DFlow, linear2DField]
      have h1 : HasDerivAt (fun s ↦ Real.exp (-s) * x 0) (-Real.exp (-t) * x 0) t := by
        simpa using ((hasDerivAt_neg t).exp.mul_const (x 0))
      convert h1 using 1; ring
    · dsimp [linear2DFlow, linear2DField]
      have h2 : HasDerivAt (fun s ↦ Real.exp (2 * s) * x 1) (2 * Real.exp (2 * t) * x 1) t := by
        have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        simpa [mul_comm, mul_left_comm] using (hd.exp.mul_const (x 1))
      convert h2 using 1; ring

/-- The density `M(x₁, x₂) = |x₁|^5 x₂^2` satisfies the Liouville equation
`-x₁ ∂₁M + 2 x₂ ∂₂M + M = 0` at every point `(x₁, x₂) ∈ ℝ²` (`\eqref{eq:2Dexample}`). -/
theorem linear2DDensity_liouville_pde (x : Fin 2 → ℝ) :
    -x 0 * fderiv ℝ linear2DDensity x (Pi.single 0 1) +
      2 * x 1 * fderiv ℝ linear2DDensity x (Pi.single 1 1) +
      linear2DDensity x = 0 := by
  have habs5 : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ |y| ^ 5) (5 * |u| ^ 3 * u) u := by
    intro u
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hev : (fun y : ℝ ↦ |y| ^ 5) =ᶠ[𝓝 u] (fun y : ℝ ↦ (-y) ^ 5) := by
        filter_upwards [eventually_lt_nhds hu] with y hy
        rw [abs_of_neg hy]
      refine (((hasDerivAt_neg u).pow 5).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hu]; ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, mul_zero]
      have hev : (fun t : ℝ ↦ t⁻¹ • |t| ^ 5) =ᶠ[𝓝[≠] 0] (fun t : ℝ ↦ t ^ 3 * |t|) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        rw [smul_eq_mul, inv_mul_eq_div]
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        calc
          |t| ^ 5 / t = (|t| ^ 2) ^ 2 * |t| / t := by ring
          _ = (t ^ 2) ^ 2 * |t| / t := by rw [hsq]
          _ = t ^ 3 * |t| := by field_simp [ht]
      refine Tendsto.congr' hev.symm ?_
      have hcont : Continuous (fun t : ℝ ↦ t ^ 3 * |t|) := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ t ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · have hev : (fun y : ℝ ↦ |y| ^ 5) =ᶠ[𝓝 u] (fun y : ℝ ↦ y ^ 5) := by
        filter_upwards [eventually_gt_nhds hu] with y hy
        rw [abs_of_pos hy]
      refine (((hasDerivAt_id u).pow 5).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [id_eq]; rw [abs_of_pos hu]; ring
  have h1 : HasDerivAt (fun s : ℝ ↦ linear2DDensity (x + s • Pi.single (0 : Fin 2) (1 : ℝ)))
      (5 * |x 0| ^ 3 * x 0 * (x 1) ^ 2) 0 := by
    have hfun : (fun s : ℝ ↦ linear2DDensity (x + s • Pi.single (0 : Fin 2) (1 : ℝ))) =
        (fun s : ℝ ↦ |x 0 + s| ^ 5 * (x 1) ^ 2) := by
      ext s; simp [linear2DDensity]
    rw [hfun]
    have harg : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have habs5_0 : HasDerivAt (fun y : ℝ ↦ |y| ^ 5) (5 * |x 0| ^ 3 * x 0) (x 0 + 0) := by
      simpa only [add_zero] using habs5 (x 0)
    simpa using (habs5_0.comp (0 : ℝ) harg).mul_const ((x 1) ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ linear2DDensity (x + s • Pi.single (1 : Fin 2) (1 : ℝ)))
      (|x 0| ^ 5 * (2 * x 1)) 0 := by
    have hfun : (fun s : ℝ ↦ linear2DDensity (x + s • Pi.single (1 : Fin 2) (1 : ℝ))) =
        (fun s : ℝ ↦ |x 0| ^ 5 * (x 1 + s) ^ 2) := by
      ext s; simp [linear2DDensity]
    rw [hfun]
    have harg : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    simpa using (((harg.pow 2).const_mul (|x 0| ^ 5)))
  have hd : DifferentiableAt ℝ linear2DDensity x := by
    have hcont0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ |y 0| ^ 5) x :=
      DifferentiableAt.comp (g := fun u : ℝ ↦ |u| ^ 5) (f := fun y : Fin 2 → ℝ ↦ y 0) x
        (habs5 (x 0)).differentiableAt (differentiableAt_pi.mp differentiableAt_id 0)
    have hcont1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) x :=
      ((differentiableAt_pi.mp differentiableAt_id 1).pow 2)
    exact hcont0.mul hcont1
  have hf1 : fderiv ℝ linear2DDensity x (Pi.single 0 1) = 5 * |x 0| ^ 3 * x 0 * (x 1) ^ 2 := by
    have hd0 : HasFDerivAt linear2DDensity (fderiv ℝ linear2DDensity x)
        (x + id (0 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have hcomp := hd0.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 2) (1 : ℝ)) |>.const_add x)
    simp only [id_eq, one_smul] at hcomp
    exact hcomp.unique h1
  have hf2 : fderiv ℝ linear2DDensity x (Pi.single 1 1) = |x 0| ^ 5 * (2 * x 1) := by
    have hd1 : HasFDerivAt linear2DDensity (fderiv ℝ linear2DDensity x)
        (x + id (0 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have hcomp := hd1.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (1 : Fin 2) (1 : ℝ)) |>.const_add x)
    simp only [id_eq, one_smul] at hcomp
    exact hcomp.unique h2
  rw [hf1, hf2]
  dsimp [linear2DDensity]
  have habs5_eq : |x 0| ^ 5 = |x 0| ^ 3 * (x 0) ^ 2 := by
    calc
      |x 0| ^ 5 = |x 0| ^ 3 * |x 0| ^ 2 := by ring
      _ = |x 0| ^ 3 * (x 0) ^ 2 := by rw [sq_abs]
  rw [habs5_eq]
  ring

private lemma volume_coord_eq_zero (i : Fin 2) :
    volume {x : Fin 2 → ℝ | x i = 0} = 0 := by
  let S : Submodule ℝ (Fin 2 → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S] at hmem
  exact Measure.addHaar_submodule volume S hne

/-- The measure `|x₁|^5 x₂^2 dx₁ dx₂` belongs to class $\mathcal{A}$ and is invariant under the 2D
linear flow `\eqref{eq:2Dexample}`. -/
theorem linear2D_inClassA_invariant :
    InClassA volume (densityMeasure volume linear2DDensity) ∧
      IsFlowInvariantMeasure linear2DFlow (densityMeasure volume linear2DDensity) := by
  have hcont : Continuous linear2DDensity := by
    unfold linear2DDensity; fun_prop
  have hpos_ae : ∀ᵐ x : Fin 2 → ℝ ∂volume, 0 < linear2DDensity x := by
    have hzero_set : {x : Fin 2 → ℝ | ¬ 0 < linear2DDensity x} ⊆
        {x : Fin 2 → ℝ | x 0 = 0} ∪ {x : Fin 2 → ℝ | x 1 = 0} := by
      intro x hx
      simp only [mem_ofPred_eq, linear2DDensity, not_lt] at hx
      by_cases h0 : x 0 = 0
      · exact Or.inl h0
      · right
        by_contra h1
        have hp : 0 < |x 0| ^ 5 * (x 1) ^ 2 :=
          mul_pos (pow_pos (abs_pos.mpr h0) 5) (sq_pos_of_ne_zero h1)
        linarith
    rw [ae_iff]
    exact measure_mono_null hzero_set
      (measure_union_null (volume_coord_eq_zero 0) (volume_coord_eq_zero 1))
  refine ⟨⟨linear2DDensity, hcont.measurable, hcont.locallyIntegrable, hpos_ae, rfl⟩, ?_⟩
  rw [isFlowInvariantMeasure_iff_image linear2DFlow_isVectorFieldFlow.toCompleteFlow]
  intro t A hA
  have himg_meas : MeasurableSet (linear2DFlow t '' A) :=
    (linear2DFlow_isVectorFieldFlow.homeomorph
      t).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hA
  rw [densityMeasure_apply _ _ himg_meas, densityMeasure_apply _ _ hA]
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi
      ![Real.exp (-t) • LinearMap.proj (0 : Fin 2),
        Real.exp (2 * t) • LinearMap.proj (1 : Fin 2)]).toContinuousLinearMap
  have hL_apply : ∀ x : Fin 2 → ℝ, L x = linear2DFlow t x := by
    intro x; ext i; fin_cases i <;> simp [L, linear2DFlow]
  have hfderiv : ∀ x ∈ A, HasFDerivWithinAt (linear2DFlow t) L A x := by
    intro x _
    have heq : linear2DFlow t = L := (funext hL_apply).symm
    rw [heq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hfderiv
    (linear2DFlow_isVectorFieldFlow.bijective t).1.injOn]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  have hdet : L.det = Real.exp t := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
        !![Real.exp (-t), 0; 0, Real.exp (2 * t)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    rw [hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, sub_zero, ← Real.exp_add]
    ring_nf
  rw [hdet, abs_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_nonneg t)]
  congr 1
  dsimp [linear2DDensity, linear2DFlow]
  rw [abs_mul, abs_of_pos (Real.exp_pos (-t)), mul_pow, mul_pow]
  calc
    Real.exp t * (Real.exp (-t) ^ 5 * |x 0| ^ 5 * (Real.exp (2 * t) ^ 2 * (x 1) ^ 2)) =
        (Real.exp t * Real.exp (-t) ^ 5 * Real.exp (2 * t) ^ 2) * (|x 0| ^ 5 * (x 1) ^ 2) := by
          ring
    _ = 1 * (|x 0| ^ 5 * (x 1) ^ 2) := by
          congr 1
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          have hexp : t + (5 : ℕ) * -t + (2 : ℕ) * (2 * t) = 0 := by push_cast; ring
          rw [hexp, Real.exp_zero]
    _ = |x 0| ^ 5 * (x 1) ^ 2 := one_mul _

/-- No strictly positive `C^1` function `M : (Fin 2 → ℝ) → ℝ` satisfies the Liouville equation
`-x₁ ∂₁M + 2 x₂ ∂₂M + M = 0` for the 2D linear saddle `\eqref{eq:2Dexample}`, because evaluation at
the origin yields `M(0, 0) = 0` (lines 299–304). -/
theorem linear2D_no_strictly_pos_liouville (M : (Fin 2 → ℝ) → ℝ)
    (hpos : ∀ x : Fin 2 → ℝ, 0 < M x) :
    ¬ ∀ x : Fin 2 → ℝ,
      -x 0 * fderiv ℝ M x (Pi.single 0 1) + 2 * x 1 * fderiv ℝ M x (Pi.single 1 1) + M x = 0 := by
  intro hpde
  have h0 := hpde 0
  simp only [Pi.zero_apply, neg_zero, zero_mul, mul_zero, zero_add] at h0
  linarith [hpos 0]

/-- The 1D vector field `X(x) = sin^2(x)` from Remark `\ref{rmk:measurezeroW}` (line 379). -/
noncomputable def sinSq1DField (x : ℝ) : ℝ := Real.sin x ^ 2

/-- Complete flow of `x' = sin^2(x)` on `ℝ`: fixes multiples of `π` and moves each open interval
`(kπ, (k+1)π)` monotonically toward `(k+1)π` via `kπ + π / 2 + arctan (t - cot (x - kπ))`. -/
noncomputable def sinSq1DFlow (t x : ℝ) : ℝ := by
  classical
  exact if ∃ k : ℤ, x = k * Real.pi then x
  else
    let k : ℤ := ⌊x / Real.pi⌋
    (k : ℝ) * Real.pi + Real.pi / 2 +
      Real.arctan (t - 1 / Real.tan (x - (k : ℝ) * Real.pi))

private lemma sinSq1DFlow_int_mul_pi (t : ℝ) (k : ℤ) :
    sinSq1DFlow t ((k : ℝ) * Real.pi) = (k : ℝ) * Real.pi := by
  classical
  dsimp [sinSq1DFlow]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, rfl⟩ h)

private lemma not_exists_int_mul_pi_of_mem_Ioo {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :
    ¬ ∃ m : ℤ, x = (m : ℝ) * Real.pi := by
  rintro ⟨m, rfl⟩
  rcases hx with ⟨hlo, hhi⟩
  have h1 : (k : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
  have h2 : (m : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
  have hm1 : k < m := by exact_mod_cast h1
  have hm2 : m < k + 1 := by exact_mod_cast h2
  omega

private lemma floor_div_pi_of_mem_Ioo {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :
    ⌊x / Real.pi⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    exact hx.1.le
  · rw [div_lt_iff₀ Real.pi_pos]
    exact hx.2

private lemma sinSq1DFlow_eq_of_mem_Ioo (t : ℝ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :
    sinSq1DFlow t x = (k : ℝ) * Real.pi + Real.pi / 2 +
      Real.arctan (t - 1 / Real.tan (x - (k : ℝ) * Real.pi)) := by
  classical
  dsimp [sinSq1DFlow]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_exists_int_mul_pi_of_mem_Ioo hx)),
    floor_div_pi_of_mem_Ioo hx]

private lemma sinSq1DFlow_mem_Ioo (t : ℝ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :
    sinSq1DFlow t x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
  rw [sinSq1DFlow_eq_of_mem_Ioo t hx]
  set z := t - 1 / Real.tan (x - (k : ℝ) * Real.pi)
  have hlo := Real.neg_pi_div_two_lt_arctan z
  have hhi := Real.arctan_lt_pi_div_two z
  constructor <;> linarith

private lemma one_div_tan_pi_div_two_add_arctan (z : ℝ) :
    1 / Real.tan (Real.pi / 2 + Real.arctan z) = -z := by
  rw [Real.tan_eq_sin_div_cos, one_div_div]
  have hcos_shift : Real.cos (Real.pi / 2 + Real.arctan z) = -Real.sin (Real.arctan z) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hsin_shift : Real.sin (Real.pi / 2 + Real.arctan z) = Real.cos (Real.arctan z) := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [hcos_shift, hsin_shift]
  have hcos_ne : Real.cos (Real.arctan z) ≠ 0 := (Real.cos_arctan_pos z).ne'
  have htan : Real.sin (Real.arctan z) / Real.cos (Real.arctan z) = z := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsin : Real.sin (Real.arctan z) = z * Real.cos (Real.arctan z) :=
    (div_eq_iff hcos_ne).mp htan
  rw [hsin]
  field_simp [hcos_ne]

private lemma sinSq1DFlow_map_zero (x : ℝ) : sinSq1DFlow 0 x = x := by
  by_cases hmult : ∃ k : ℤ, x = (k : ℝ) * Real.pi
  · rcases hmult with ⟨k, rfl⟩
    exact sinSq1DFlow_int_mul_pi 0 k
  · set k : ℤ := ⌊x / Real.pi⌋
    have hk_le : (k : ℝ) * Real.pi ≤ x := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hk_lt : x < ((k : ℝ) + 1) * Real.pi := by
      have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x / Real.pi))
      linarith
    have hk_ne : (k : ℝ) * Real.pi ≠ x := fun h ↦ hmult ⟨k, h.symm⟩
    have hxIoo : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) :=
      ⟨lt_of_le_of_ne hk_le hk_ne, hk_lt⟩
    rw [sinSq1DFlow_eq_of_mem_Ioo 0 hxIoo]
    set u := x - (k : ℝ) * Real.pi
    have hu_pos : 0 < u := sub_pos.mpr hxIoo.1
    have hu_lt : u < Real.pi := sub_lt_iff_lt_add'.mpr (by linarith [hxIoo.2])
    have hcot_eq : 0 - 1 / Real.tan u = Real.tan (u - Real.pi / 2) := by
      rw [zero_sub, Real.tan_eq_sin_div_cos, one_div_div, Real.tan_eq_sin_div_cos]
      have hsin_s : Real.sin (u - Real.pi / 2) = -Real.cos u := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      have hcos_s : Real.cos (u - Real.pi / 2) = Real.sin u := by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [hsin_s, hcos_s, neg_div]
    rw [hcot_eq, Real.arctan_tan (by linarith) (by linarith)]
    simp only [u]; ring

private lemma sinSq1DFlow_map_add (t s x : ℝ) :
    sinSq1DFlow (t + s) x = sinSq1DFlow t (sinSq1DFlow s x) := by
  by_cases hmult : ∃ k : ℤ, x = (k : ℝ) * Real.pi
  · rcases hmult with ⟨k, rfl⟩
    simp only [sinSq1DFlow_int_mul_pi]
  · set k : ℤ := ⌊x / Real.pi⌋
    have hk_le : (k : ℝ) * Real.pi ≤ x := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hk_lt : x < ((k : ℝ) + 1) * Real.pi := by
      have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x / Real.pi))
      linarith
    have hk_ne : (k : ℝ) * Real.pi ≠ x := fun h ↦ hmult ⟨k, h.symm⟩
    have hxIoo : x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) :=
      ⟨lt_of_le_of_ne hk_le hk_ne, hk_lt⟩
    have hyIoo : sinSq1DFlow s x ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) :=
      sinSq1DFlow_mem_Ioo s hxIoo
    rw [sinSq1DFlow_eq_of_mem_Ioo (t + s) hxIoo, sinSq1DFlow_eq_of_mem_Ioo t hyIoo,
      sinSq1DFlow_eq_of_mem_Ioo s hxIoo]
    set z := s - 1 / Real.tan (x - (k : ℝ) * Real.pi)
    have hsub : (k : ℝ) * Real.pi + Real.pi / 2 + Real.arctan z - (k : ℝ) * Real.pi =
        Real.pi / 2 + Real.arctan z := by ring
    rw [hsub, one_div_tan_pi_div_two_add_arctan z]
    congr 1
    simp only [z]; ring_nf

private lemma sinSq1DFlow_monotone_Icc (t : ℝ) (k : ℤ) :
    MonotoneOn (sinSq1DFlow t) (Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rw [sinSq1DFlow_int_mul_pi]
    rcases eq_or_lt_of_le hy.1 with h_eq | hy_gt
    · rw [← h_eq, sinSq1DFlow_int_mul_pi]
    · rcases eq_or_lt_of_le hy.2 with h_eq2 | hy_lt
      · rw [h_eq2]
        have h_eq3 : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; rfl
        rw [h_eq3, sinSq1DFlow_int_mul_pi]
        nlinarith [Real.pi_pos]
      · exact (sinSq1DFlow_mem_Ioo t ⟨hy_gt, hy_lt⟩).1.le
  · rcases eq_or_lt_of_le hy.2 with h_eq2 | hy_lt
    · rw [h_eq2]
      have h_eq3 : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; rfl
      rw [h_eq3, sinSq1DFlow_int_mul_pi]
      rcases eq_or_lt_of_le hx.2 with h_eq4 | hx_lt
      · rw [h_eq4, h_eq3, sinSq1DFlow_int_mul_pi]
      · rw [← h_eq3]
        exact (sinSq1DFlow_mem_Ioo t ⟨hx_gt, hx_lt⟩).2.le
    · have hy_gt : (k : ℝ) * Real.pi < y := lt_of_lt_of_le hx_gt hxy
      have hx_lt : x < ((k : ℝ) + 1) * Real.pi := lt_of_le_of_lt hxy hy_lt
      rw [sinSq1DFlow_eq_of_mem_Ioo t ⟨hx_gt, hx_lt⟩, sinSq1DFlow_eq_of_mem_Ioo t ⟨hy_gt, hy_lt⟩]
      set u₁ := x - (k : ℝ) * Real.pi
      set u₂ := y - (k : ℝ) * Real.pi
      have hu₁_pos : 0 < u₁ := sub_pos.mpr hx_gt
      have hu₂_pos : 0 < u₂ := sub_pos.mpr hy_gt
      have hu₂_lt : u₂ < Real.pi := sub_lt_iff_lt_add'.mpr (by linarith)
      have hu_le : u₁ ≤ u₂ := sub_le_sub_right hxy _
      have hcot_anti : 1 / Real.tan u₂ ≤ 1 / Real.tan u₁ := by
        rw [Real.tan_eq_sin_div_cos, one_div_div, Real.tan_eq_sin_div_cos, one_div_div]
        have hsin₁ : 0 < Real.sin u₁ :=
          Real.sin_pos_of_pos_of_lt_pi hu₁_pos (lt_of_le_of_lt hu_le hu₂_lt)
        have hsin₂ : 0 < Real.sin u₂ := Real.sin_pos_of_pos_of_lt_pi hu₂_pos hu₂_lt
        rw [div_le_div_iff₀ hsin₂ hsin₁]
        have hsin_sub : 0 ≤ Real.sin (u₂ - u₁) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu_le) (by linarith)
        rw [Real.sin_sub] at hsin_sub
        linarith
      exact add_le_add_right (Real.arctan_mono (sub_le_sub_left hcot_anti t)) _

private lemma sinSq1DFlow_monotone (t : ℝ) : Monotone (sinSq1DFlow t) := by
  intro x y hxy
  set k₁ : ℤ := ⌊x / Real.pi⌋
  set k₂ : ℤ := ⌊y / Real.pi⌋
  have hk_le : k₁ ≤ k₂ := Int.floor_mono (div_le_div_of_nonneg_right hxy Real.pi_pos.le)
  have hx_mem : x ∈ Icc ((k₁ : ℝ) * Real.pi) (((k₁ : ℝ) + 1) * Real.pi) := by
    refine ⟨(le_div_iff₀ Real.pi_pos).mp (Int.floor_le _), ?_⟩
    have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x / Real.pi))
    linarith
  have hy_mem : y ∈ Icc ((k₂ : ℝ) * Real.pi) (((k₂ : ℝ) + 1) * Real.pi) := by
    refine ⟨(le_div_iff₀ Real.pi_pos).mp (Int.floor_le _), ?_⟩
    have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (y / Real.pi))
    linarith
  rcases eq_or_lt_of_le hk_le with h_eq | hk_lt
  · simp only [h_eq] at hx_mem
    exact sinSq1DFlow_monotone_Icc t k₂ hx_mem hy_mem hxy
  · have hk1_le : ((k₁ : ℝ) + 1) * Real.pi ≤ (k₂ : ℝ) * Real.pi := by
      have h1 : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := Int.cast_le.mpr hk_lt
      push_cast at h1
      nlinarith [Real.pi_pos]
    have h_up : sinSq1DFlow t x ≤ ((k₁ : ℝ) + 1) * Real.pi := by
      have h_eq3 : ((k₁ : ℝ) + 1) * Real.pi = ((k₁ + 1 : ℤ) : ℝ) * Real.pi := by push_cast; rfl
      have h_end : ((k₁ : ℝ) + 1) * Real.pi ∈
          Icc ((k₁ : ℝ) * Real.pi) (((k₁ : ℝ) + 1) * Real.pi) :=
        ⟨by nlinarith [Real.pi_pos], le_rfl⟩
      calc
        sinSq1DFlow t x ≤ sinSq1DFlow t (((k₁ : ℝ) + 1) * Real.pi) :=
          sinSq1DFlow_monotone_Icc t k₁ hx_mem h_end hx_mem.2
        _ = ((k₁ : ℝ) + 1) * Real.pi := by rw [h_eq3, sinSq1DFlow_int_mul_pi]
    have h_lo : (k₂ : ℝ) * Real.pi ≤ sinSq1DFlow t y := by
      have h_start : (k₂ : ℝ) * Real.pi ∈
          Icc ((k₂ : ℝ) * Real.pi) (((k₂ : ℝ) + 1) * Real.pi) :=
        ⟨le_rfl, by nlinarith [Real.pi_pos]⟩
      calc
        (k₂ : ℝ) * Real.pi = sinSq1DFlow t ((k₂ : ℝ) * Real.pi) :=
          (sinSq1DFlow_int_mul_pi t k₂).symm
        _ ≤ sinSq1DFlow t y :=
          sinSq1DFlow_monotone_Icc t k₂ h_start hy_mem hy_mem.1
    exact h_up.trans (hk1_le.trans h_lo)

/-- The piecewise-arctangent flow `sinSq1DFlow` is a complete vector-field flow generated by
`X(x) = sin^2(x)` on `ℝ`. -/
lemma sinSq1DFlow_isVectorFieldFlow : IsVectorFieldFlow sinSq1DField sinSq1DFlow where
  map_zero := sinSq1DFlow_map_zero
  map_add := sinSq1DFlow_map_add
  continuous_apply t :=
    (sinSq1DFlow_monotone t).continuous_of_surjective fun y ↦
      ⟨sinSq1DFlow (-t) y, by
        rw [← sinSq1DFlow_map_add, add_neg_cancel, sinSq1DFlow_map_zero]⟩
  hasDerivAt t x := by
    classical
    by_cases hmult : ∃ k : ℤ, x = (k : ℝ) * Real.pi
    · rcases hmult with ⟨k, rfl⟩
      have hfun : (fun s : ℝ ↦ sinSq1DFlow s ((k : ℝ) * Real.pi)) = fun _ ↦ (k : ℝ) * Real.pi :=
        funext fun s ↦ sinSq1DFlow_int_mul_pi s k
      rw [hfun, sinSq1DFlow_int_mul_pi]
      have hfield : sinSq1DField ((k : ℝ) * Real.pi) = 0 := by
        simp [sinSq1DField, Real.sin_int_mul_pi]
      rw [hfield]
      exact hasDerivAt_const t ((k : ℝ) * Real.pi)
    · set k : ℤ := ⌊x / Real.pi⌋
      set c : ℝ := 1 / Real.tan (x - (k : ℝ) * Real.pi)
      have hfun : (fun s : ℝ ↦ sinSq1DFlow s x) =
          fun s : ℝ ↦ (k : ℝ) * Real.pi + Real.pi / 2 + Real.arctan (s - c) := by
        ext s
        dsimp [sinSq1DFlow]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmult)]
      rw [hfun]
      have hd_arg : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
      have hd_atan : HasDerivAt (fun s : ℝ ↦ Real.arctan (s - c)) (1 / (1 + (t - c) ^ 2) * 1) t :=
        hd_arg.arctan
      have hd_all : HasDerivAt
          (fun s : ℝ ↦ (k : ℝ) * Real.pi + Real.pi / 2 + Real.arctan (s - c))
          (1 / (1 + (t - c) ^ 2)) t := by
        simpa using hd_atan.const_add ((k : ℝ) * Real.pi + Real.pi / 2)
      refine hd_all.congr_deriv ?_
      dsimp [sinSq1DField]
      rw [congr_fun hfun t]
      have hshift : (k : ℝ) * Real.pi + Real.pi / 2 + Real.arctan (t - c) =
          (Real.pi / 2 + Real.arctan (t - c)) + (k : ℝ) * Real.pi := by ring
      rw [hshift, Real.sin_add_int_mul_pi]
      have hsin_pi2 : Real.sin (Real.pi / 2 + Real.arctan (t - c)) =
          Real.cos (Real.arctan (t - c)) := by
        rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]
        norm_num
      rw [hsin_pi2, mul_pow, hneg1, one_mul, Real.cos_sq_arctan]

/-- On `(-π, 0)`, `sinSq1DFlow t x = -π/2 + arctan (t + cot x) → 0` as `t → +∞`, so `K = {0}` is a
zero-measure partial attractor on `W = (-π, 0)` (Remark `\ref{rmk:measurezeroW}`, line 379). -/
theorem sinSq1DFlow_partial_attractor_zero :
    ∀ x ∈ Ioo (-Real.pi) 0,
      Tendsto (fun t ↦ Metric.infDist (sinSq1DFlow t x) {0}) atTop (𝓝 0) := by
  intro x hx
  have hxIoo : x ∈ Ioo (((-1 : ℤ) : ℝ) * Real.pi) ((((-1 : ℤ) : ℝ) + 1) * Real.pi) := by
    push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq : ∀ t : ℝ, sinSq1DFlow t x =
      -Real.pi / 2 + Real.arctan (t - 1 / Real.tan (x + Real.pi)) := by
    intro t
    rw [sinSq1DFlow_eq_of_mem_Ioo t hxIoo]
    push_cast
    ring_nf
  have htend_arg : Tendsto (fun t : ℝ ↦ t - 1 / Real.tan (x + Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have htend_atan : Tendsto (fun t : ℝ ↦ Real.arctan (t - 1 / Real.tan (x + Real.pi)))
      atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htend_arg
  have htend_flow : Tendsto (fun t : ℝ ↦ sinSq1DFlow t x) atTop (𝓝 0) := by
    have hsum := htend_atan.const_add (-Real.pi / 2)
    have h0 : -Real.pi / 2 + Real.pi / 2 = (0 : ℝ) := by ring
    rw [h0] at hsum
    exact hsum.congr (fun t ↦ (heq t).symm)
  simpa [Metric.infDist_singleton, Real.dist_eq] using htend_flow.norm

/-- The 1D system `x' = sin^2(x)` admits no invariant measure of class $\mathcal{A}$ with respect
to Lebesgue measure, because `K = {0}` is a compact set of Lebesgue measure zero that attracts the
nonempty open interval `W = (-π, 0)` (Remark `\ref{rmk:measurezeroW}`, line 379). -/
theorem sinSq1D_no_inClassA_invariant :
    ¬ ∃ μ : Measure ℝ, InClassA volume μ ∧ IsFlowInvariantMeasure sinSq1DFlow μ :=
  not_inClassA_invariant_of_partial_attractor sinSq1DFlow_isVectorFieldFlow.toCompleteFlow
    (singleton_nonempty 0) isCompact_singleton (measure_singleton 0)
    isOpen_Ioo (nonempty_Ioo.mpr (by linarith [Real.pi_pos]))
    sinSq1DFlow_partial_attractor_zero

end SectionTwoExamples

end Papers.arxiv_2404_14156
