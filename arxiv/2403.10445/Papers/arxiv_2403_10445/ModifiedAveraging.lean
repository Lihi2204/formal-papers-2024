module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Caldera, "Boundedness
   properties of modified averaging operators and geometrically doubling metric spaces",
   arXiv:2403.10445, https://arxiv.org/abs/2403.10445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ScaleLoci
public import PaperLib.MeasureTheory.Measure.TauAdditive
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Integral.ComapSubtype

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Modified Averaging Operators and Conjugate Function

This module formalizes Sections 2 and 3 of J. M. Aldaz and A. Caldera, "Boundedness properties of
modified averaging operators and geometrically doubling metric spaces" (`arXiv:2403.10445`) in
standard Lean axioms.

## Main declarations

1. **Ball kind (`BallKind`, `ballOfKind`)**: unified parametrization of metric open balls
   `Metric.ball x r` and metric closed balls `Metric.closedBall x r`.
2. **Metric measure space carrier (`IsFiniteMeasureOnBounded`)**: $\tau$-additive Borel measures
   assigning finite measure to all bounded sets, with instances for finite measures and
   locally-finite-on-compacts measures on proper spaces, together with separability, second
   countability, and $\sigma$-finiteness on `μ.support`.
3. **Modified averaging operators (`modifiedAverage`)**: for $t, r > 0$ and
   $x \in \mathrm{supp}\,\mu$,
   $$
     A_{t,r,\mu} g(x) := \frac{1}{\mu(B(x, r))} \int_{B(x, tr)} g(y)\, d\mu(y),
   $$
   extended by `0` off `μ.support`, with basic linearity, monotonicity, absolute-value bounds, and
   the almost-everywhere positivity remark.
4. **Conjugate function and Tonelli identities (`conjugateFn`)**:
   $$
     a_{t,r,\mu}(y) := \int_X \frac{\mathbf{1}_{B(y, tr)}(x)}{\mu(B(x, r))}\, d\mu(x),
   $$
   measurability on `X` via descent to `(↥μ.support, μ.comap (↑))`, Tonelli duality for
   nonnegative `ℝ≥0∞`- and `ℝ`-valued functions, measurability of `modifiedAverage k μ t r g` for
   integrable `g`, and the Bochner $L^1$ integral identity when `a_{t,r,\mu} ∈ L^∞(μ)`.
5. **$L^1$ boundedness criterion and operator norm (`modifiedAverageCLM`)**: $A_{t,r,\mu}$ defines
   a bounded linear operator on $L^1(\mu)$ if and only if $a_{t,r,\mu} \in L^\infty(\mu)$, with
   operator norm $\|A_{t,r,\mu}\|_{L^1(\mu) \to L^1(\mu)} = \|a_{t,r,\mu}\|_\infty$.
6. **Subaveraging contraction for $t \le 1/2$**: $a_{t,r,\mu} \le 1$ everywhere and
   $\|A_{t,r,\mu}\|_{L^1(\mu) \to L^1(\mu)} \le 1$.

## Source correspondence

- `main.tex` (Sections 2 and 3, lines 170–310):
  - Ball notation and metric measure space carrier: `BallKind`, `ballOfKind`,
    `IsFiniteMeasureOnBounded`, `separableSpace_support`, `sigmaFinite_comap_support`.
  - Definition `\ref{modaver}` and Remark: `modifiedAverage`,
    `notMem_support_of_measure_ballOfKind_eq_zero`, `ae_measure_ballOfKind_pos`.
  - Definition `\ref{conjugate}`: `conjugateFn`, `measurable_conjugateFn`,
    `lintegral_modifiedAverage_ennreal`, `lintegral_modifiedAverage_of_nonneg`,
    `integral_modifiedAverage_eq_integral_mul_conjugateFn`, `integral_modifiedAverage_lp`.
  - Theorem `\ref{Thrmconj}`: `modifiedAverageCLM`, `modifiedAverageCLM_apply`,
    `l1_bound_iff_conjugateFn_essSup_le`, `l1_bounded_iff_conjugateFn_essSup_lt_top`,
    `opNorm_modifiedAverageCLM_eq`.
  - Corollary `\ref{sub}`: `conjugateFn_le_one_of_le_half`,
    `eLpNormEssSup_conjugateFn_le_one_of_le_half`, `modifiedAverageCLM_opNorm_le_one`,
    `memLp_and_eLpNorm_modifiedAverage_le_of_le_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_10445

/-! ### 1. Ball Kind (`openBall | closedBall`) -/

section BallKind

/-- Selection of metric ball kind: metrically open balls or metrically closed balls. -/
inductive BallKind : Type
  | openBall
  | closedBall
  deriving DecidableEq

/-- Metric ball of kind `k` centered at `x` with radius `r`: `Metric.ball x r` when
`k = .openBall` and `Metric.closedBall x r` when `k = .closedBall`. -/
def ballOfKind (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) : Set X :=
  match k with
  | .openBall => Metric.ball x r
  | .closedBall => Metric.closedBall x r

/-- Definitional unfolding of `ballOfKind`. -/
theorem ballOfKind_def (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    ballOfKind k x r =
      match k with
      | .openBall => Metric.ball x r
      | .closedBall => Metric.closedBall x r := rfl

/-- Open-ball specialization of `ballOfKind`. -/
@[simp, grind =]
theorem ballOfKind_openBall {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    ballOfKind .openBall x r = Metric.ball x r := rfl

/-- Closed-ball specialization of `ballOfKind`. -/
@[simp, grind =]
theorem ballOfKind_closedBall {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    ballOfKind .closedBall x r = Metric.closedBall x r := rfl

/-- Membership characterization for `ballOfKind`. -/
@[simp, grind =]
theorem mem_ballOfKind {k : BallKind} {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ} :
    y ∈ ballOfKind k x r ↔
      match k with
      | .openBall => dist y x < r
      | .closedBall => dist y x ≤ r := by
  cases k <;> simp

/-- Every `ballOfKind` is Borel measurable when open sets are measurable. -/
@[measurability, simp]
theorem measurableSet_ballOfKind (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) (r : ℝ) :
    MeasurableSet (ballOfKind k x r) := by
  cases k
  · exact Metric.isOpen_ball.measurableSet
  · exact Metric.isClosed_closedBall.measurableSet

/-- Monotonicity of `ballOfKind` in the radius. -/
@[gcongr]
theorem ballOfKind_mono (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : ballOfKind k x r₁ ⊆ ballOfKind k x r₂ := by
  cases k
  · exact Metric.ball_subset_ball h
  · exact Metric.closedBall_subset_closedBall h

/-- Every `ballOfKind` is bounded in the bornology induced by the pseudometric. -/
@[simp]
theorem isBounded_ballOfKind (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Bornology.IsBounded (ballOfKind k x r) := by
  cases k
  · exact Metric.isBounded_ball
  · exact Metric.isBounded_closedBall

/-- The open ball `Metric.ball x r` is contained in `ballOfKind k x r` for either ball kind. -/
theorem ball_subset_ballOfKind (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ball x r ⊆ ballOfKind k x r := by
  cases k
  · exact Subset.rfl
  · exact Metric.ball_subset_closedBall

/-- Every `ballOfKind k x r` is contained in the closed ball `Metric.closedBall x r`. -/
theorem ballOfKind_subset_closedBall (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    (x : X) (r : ℝ) : ballOfKind k x r ⊆ Metric.closedBall x r := by
  cases k
  · exact Metric.ball_subset_closedBall
  · exact Subset.rfl

/-- Symmetry of membership in `ballOfKind`. -/
theorem mem_ballOfKind_comm {k : BallKind} {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ} :
    y ∈ ballOfKind k x r ↔ x ∈ ballOfKind k y r := by
  cases k <;> simp [dist_comm]

/-- A center belongs to `ballOfKind k x r` whenever `0 < r`. -/
theorem mem_ballOfKind_self (k : BallKind) {X : Type*} [PseudoMetricSpace X] (x : X)
    {r : ℝ} (hr : 0 < r) : x ∈ ballOfKind k x r := by
  cases k <;> simp [hr, hr.le]

/-- Triangle-inequality inclusion for radii scaled by `t ≤ 1 / 2`: if `x ∈ B(y, t * r)`, then
`B(y, t * r) ⊆ B(x, r)`. -/
theorem ballOfKind_subset_of_le_half (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    {t r : ℝ} (ht2 : t ≤ 1 / 2) (hr : 0 ≤ r) {x y : X} (hx : x ∈ ballOfKind k y (t * r)) :
    ballOfKind k y (t * r) ⊆ ballOfKind k x r := by
  intro z hz
  have h2tr : 2 * (t * r) ≤ r := by
    calc 2 * (t * r) = (2 * t) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr
      _ = r := one_mul r
  cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
    Metric.mem_closedBall] at hx hz ⊢
  · have htri : dist z x ≤ dist z y + dist x y := by
      simpa only [dist_comm y x] using dist_triangle z y x
    linarith
  · have htri : dist z x ≤ dist z y + dist x y := by
      simpa only [dist_comm y x] using dist_triangle z y x
    linarith

end BallKind

/-! ### 2. Metric Measure Space Carrier and Support Properties -/

section Carrier

/-- A measure `μ` on a pseudometric measurable space is finite on bounded sets if every bounded
set has finite `μ`-measure. -/
class IsFiniteMeasureOnBounded {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop where
  /-- Every bounded set has finite measure. -/
  protected lt_top_of_isBounded : ∀ ⦃s : Set X⦄, Bornology.IsBounded s → μ s < ⊤

/-- Definitional unfolding of `IsFiniteMeasureOnBounded`. -/
theorem isFiniteMeasureOnBounded_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IsFiniteMeasureOnBounded μ = ∀ ⦃s : Set X⦄, Bornology.IsBounded s → μ s < ⊤ :=
  propext ⟨fun h ↦ h.lt_top_of_isBounded, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `IsFiniteMeasureOnBounded`. -/
@[simp, grind =]
theorem isFiniteMeasureOnBounded_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    IsFiniteMeasureOnBounded μ ↔ ∀ ⦃s : Set X⦄, Bornology.IsBounded s → μ s < ⊤ :=
  ⟨fun h ↦ h.lt_top_of_isBounded, fun h ↦ ⟨h⟩⟩

/-- A measure satisfying `IsFiniteMeasureOnBounded` assigns finite measure to every bounded set. -/
theorem measure_lt_top_of_isBounded {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnBounded μ] {s : Set X} (hs : Bornology.IsBounded s) :
    μ s < ⊤ :=
  IsFiniteMeasureOnBounded.lt_top_of_isBounded hs

/-- Every `ballOfKind` has finite `μ`-measure under `IsFiniteMeasureOnBounded`. -/
theorem measure_ballOfKind_lt_top (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] (x : X) (r : ℝ) :
    μ (ballOfKind k x r) < ⊤ :=
  measure_lt_top_of_isBounded μ (isBounded_ballOfKind k x r)

/-- Every `ballOfKind` has measure not equal to `⊤` under `IsFiniteMeasureOnBounded`. -/
theorem measure_ballOfKind_ne_top (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] (x : X) (r : ℝ) :
    μ (ballOfKind k x r) ≠ ⊤ :=
  (measure_ballOfKind_lt_top k μ x r).ne

/-- Every ball of positive radius centered in `μ.support` has strictly positive `μ`-measure. -/
theorem measure_ballOfKind_pos (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {x : X} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (ballOfKind k x r) := by
  have hopen : 0 < μ (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
  exact hopen.trans_le (measure_mono (ball_subset_ballOfKind k x r))

/-- Every ball of positive radius centered in `μ.support` has strictly positive real `μ`-measure
under `IsFiniteMeasureOnBounded`. -/
theorem measureReal_ballOfKind_pos (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] {x : X}
    (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (ballOfKind k x r) :=
  ENNReal.toReal_pos (measure_ballOfKind_pos k μ hx hr).ne'
    (measure_ballOfKind_ne_top k μ x r)

/-- Every finite measure is finite on bounded sets. -/
instance instIsFiniteMeasureOnBoundedOfIsFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasureOnBounded μ :=
  ⟨fun _ _ ↦ measure_lt_top μ _⟩

/-- Every measure finite on compacts on a proper pseudometric space is finite on bounded sets. -/
instance instIsFiniteMeasureOnBoundedOfProper {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnBounded μ :=
  ⟨fun _ hs ↦ hs.measure_lt_top⟩

/-- Every measure finite on bounded sets is locally finite. -/
theorem isLocallyFiniteMeasure_of_isFiniteMeasureOnBounded {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    measure_lt_top_of_isBounded μ Metric.isBounded_ball⟩⟩

section SupportSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasureOnBounded μ]

/-- Under `IsFiniteMeasureOnBounded`, `↥μ.support` is separable. -/
theorem separableSpace_support : SeparableSpace (↥μ.support) :=
  IsTauAdditive.separableSpace_support μ fun _ _ ↦
    measure_lt_top_of_isBounded μ Metric.isBounded_closedBall

/-- Under `IsFiniteMeasureOnBounded`, `↥μ.support` is second countable. -/
theorem secondCountableTopology_support : SecondCountableTopology (↥μ.support) := by
  have : SeparableSpace (↥μ.support) := separableSpace_support μ
  exact UniformSpace.secondCountable_of_separable (↥μ.support)

/-- The product `↥μ.support × ↥μ.support` satisfies `OpensMeasurableSpace`. -/
theorem opensMeasurableSpace_support_prod :
    OpensMeasurableSpace (↥μ.support × ↥μ.support) := by
  have : SecondCountableTopology (↥μ.support) := secondCountableTopology_support μ
  infer_instance

/-- The product `↥μ.support × X` satisfies `OpensMeasurableSpace`. -/
theorem opensMeasurableSpace_support_prod_left :
    OpensMeasurableSpace (↥μ.support × X) := by
  have : SecondCountableTopology (↥μ.support) := secondCountableTopology_support μ
  infer_instance

/-- When `μ.support` is nonempty, it can be covered by countably many closed balls of radius `1`
centered at points of `μ.support`. -/
theorem exists_countable_cover_support_closedBall (hne : μ.support.Nonempty) :
    ∃ c : ℕ → ↥μ.support, μ.support ⊆ ⋃ n : ℕ, Metric.closedBall (c n : X) 1 := by
  have : SeparableSpace (↥μ.support) := separableSpace_support μ
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense (↥μ.support)
  have : Nonempty (↥μ.support) := ⟨⟨hne.some, hne.some_mem⟩⟩
  have hDne : D.Nonempty := hDdense.nonempty
  obtain ⟨f, hf⟩ := hDcnt.exists_eq_range hDne
  refine ⟨fun n ↦ f n, fun x hx ↦ ?_⟩
  obtain ⟨y, hyD, hydist⟩ := Metric.mem_closure_iff.mp
    (hDdense (⟨x, hx⟩ : ↥μ.support)) 1 zero_lt_one
  have hy_range : y ∈ Set.range f := by rw [← hf]; exact hyD
  obtain ⟨n, hn⟩ := hy_range
  refine mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr ?_⟩
  dsimp only
  rw [hn]
  exact hydist.le

/-- The pullback measure `μ.comap (Subtype.val : ↥μ.support → X)` is `σ`-finite. -/
theorem sigmaFinite_comap_support :
    SigmaFinite (μ.comap (Subtype.val : ↥μ.support → X)) := by
  by_cases hne : μ.support.Nonempty
  · obtain ⟨c, hcov⟩ := exists_countable_cover_support_closedBall μ hne
    let ν : Measure (↥μ.support) := μ.comap (Subtype.val : ↥μ.support → X)
    let S : ℕ → Set (↥μ.support) := fun n ↦ Metric.closedBall (c n) 1
    have hfin : ∀ n : ℕ, ν (S n) < ⊤ := fun n ↦ by
      have hmeas : MeasurableSet (S n) := Metric.isClosed_closedBall.measurableSet
      have hsub : (Subtype.val '' S n) ⊆ Metric.closedBall (c n : X) 1 := by
        rintro z ⟨w, hw, rfl⟩
        exact hw
      have hle : ν (S n) ≤ μ (Metric.closedBall (c n : X) 1) := by
        dsimp only [ν]
        rw [Measure.comap_apply _ Subtype.coe_injective
          (fun t ht ↦ (MeasurableEmbedding.subtype_coe
            Measure.isClosed_support.measurableSet).measurableSet_image.mpr ht) _ hmeas]
        exact measure_mono hsub
      exact hle.trans_lt (measure_lt_top_of_isBounded μ Metric.isBounded_closedBall)
    have huniv : ⋃ n : ℕ, S n = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true, S, Metric.mem_closedBall]
      have hx := hcov x.2
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      exact ⟨n, Metric.mem_closedBall.mp hn⟩
    exact Measure.sigmaFinite_of_countable (Set.countable_range S)
      (by rintro _ ⟨n, rfl⟩; exact hfin n) (by rwa [sUnion_range])
  · rw [not_nonempty_iff_eq_empty] at hne
    have : IsEmpty (↥μ.support) := by rw [hne]; infer_instance
    rw [Subsingleton.elim (μ.comap (Subtype.val : ↥μ.support → X)) 0]
    infer_instance

end SupportSpace

/-- When `X` is a `BorelSpace`, `↥μ.support × ↥μ.support` is also a `BorelSpace`. -/
theorem borelSpace_support_prod {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] :
    BorelSpace (↥μ.support × ↥μ.support) := by
  have : SecondCountableTopology (↥μ.support) := secondCountableTopology_support μ
  infer_instance

end Carrier

/-! ### 3. Modified Averaging Operators (`modaver` and Remark) -/

section ModifiedAverage

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The modified averaging operator $A_{t,r,\mu}$ acting on $g : X \to \mathbb{R}$, defined for
$x \in \mathrm{supp}\,\mu$ by
$$
  A_{t,r,\mu} g(x) = \frac{1}{\mu(B(x, r))} \int_{B(x, tr)} g(y)\, d\mu(y)
$$
and extended by `0` outside `μ.support`. -/
noncomputable def modifiedAverage (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ)
    (x : X) : ℝ :=
  μ.support.indicator
    (fun x ↦ (μ.real (ballOfKind k x r))⁻¹ * ∫ y in ballOfKind k x (t * r), g y ∂μ) x

/-- Definitional unfolding of `modifiedAverage`. -/
theorem modifiedAverage_def (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ) (x : X) :
    modifiedAverage k μ t r g x =
      μ.support.indicator
        (fun x ↦ (μ.real (ballOfKind k x r))⁻¹ * ∫ y in ballOfKind k x (t * r), g y ∂μ) x :=
  rfl

/-- Evaluation of `modifiedAverage` at a point of `μ.support`. -/
@[simp, grind =]
theorem modifiedAverage_of_mem_support (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ)
    {x : X} (hx : x ∈ μ.support) :
    modifiedAverage k μ t r g x =
      (μ.real (ballOfKind k x r))⁻¹ * ∫ y in ballOfKind k x (t * r), g y ∂μ :=
  Set.indicator_of_mem hx _

/-- Evaluation of `modifiedAverage` outside `μ.support`. -/
@[simp, grind =]
theorem modifiedAverage_of_notMem_support (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ)
    {x : X} (hx : x ∉ μ.support) : modifiedAverage k μ t r g x = 0 :=
  Set.indicator_of_notMem hx _

/-- `modifiedAverage` maps the zero function to zero. -/
@[simp]
theorem modifiedAverage_zero (k : BallKind) (μ : Measure X) (t r : ℝ) (x : X) :
    modifiedAverage k μ t r 0 x = 0 := by
  classical
  by_cases hx : x ∈ μ.support <;> simp [hx]

/-- Additivity of `modifiedAverage` for functions integrable on `ballOfKind k x (t * r)`. -/
theorem modifiedAverage_add (k : BallKind) (μ : Measure X) (t r : ℝ) {g h : X → ℝ} {x : X}
    (hg : IntegrableOn g (ballOfKind k x (t * r)) μ)
    (hh : IntegrableOn h (ballOfKind k x (t * r)) μ) :
    modifiedAverage k μ t r (g + h) x =
      modifiedAverage k μ t r g x + modifiedAverage k μ t r h x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx, Pi.add_apply]
    rw [integral_add hg hh, mul_add]
  · simp [hx]

/-- Scalar multiplication compatibility of `modifiedAverage`. -/
theorem modifiedAverage_const_mul (k : BallKind) (μ : Measure X) (t r c : ℝ) (g : X → ℝ)
    (x : X) :
    modifiedAverage k μ t r (fun y ↦ c * g y) x = c * modifiedAverage k μ t r g x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx]
    rw [integral_const_mul]
    ring
  · simp [hx]

/-- Scalar multiplication compatibility of `modifiedAverage` in `•` notation. -/
theorem modifiedAverage_smul (k : BallKind) (μ : Measure X) (t r c : ℝ) (g : X → ℝ) (x : X) :
    modifiedAverage k μ t r (c • g) x = c • modifiedAverage k μ t r g x :=
  modifiedAverage_const_mul k μ t r c g x

/-- Negation compatibility of `modifiedAverage`. -/
theorem modifiedAverage_neg (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ) (x : X) :
    modifiedAverage k μ t r (-g) x = -modifiedAverage k μ t r g x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx, Pi.neg_apply]
    rw [integral_neg, mul_neg]
  · simp [hx]

/-- Subtraction compatibility of `modifiedAverage` for functions integrable on
`ballOfKind k x (t * r)`. -/
theorem modifiedAverage_sub (k : BallKind) (μ : Measure X) (t r : ℝ) {g h : X → ℝ} {x : X}
    (hg : IntegrableOn g (ballOfKind k x (t * r)) μ)
    (hh : IntegrableOn h (ballOfKind k x (t * r)) μ) :
    modifiedAverage k μ t r (g - h) x =
      modifiedAverage k μ t r g x - modifiedAverage k μ t r h x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx, Pi.sub_apply]
    rw [integral_sub hg hh, mul_sub]
  · simp [hx]

/-- Nonnegativity of `modifiedAverage` from `μ`-almost-everywhere nonnegativity of `g`. -/
theorem modifiedAverage_nonneg_of_ae (k : BallKind) (μ : Measure X) (t r : ℝ) {g : X → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (x : X) : 0 ≤ modifiedAverage k μ t r g x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg_of_ae (ae_restrict_of_ae hg))
  · simp [hx]

/-- Nonnegativity of `modifiedAverage` from pointwise nonnegativity of `g`. -/
theorem modifiedAverage_nonneg (k : BallKind) (μ : Measure X) (t r : ℝ) {g : X → ℝ}
    (hg : ∀ y, 0 ≤ g y) (x : X) : 0 ≤ modifiedAverage k μ t r g x :=
  modifiedAverage_nonneg_of_ae k μ t r (Eventually.of_forall hg) x

/-- Pointwise monotonicity of `modifiedAverage` on integrable functions. -/
theorem modifiedAverage_mono (k : BallKind) (μ : Measure X) (t r : ℝ) {g h : X → ℝ} {x : X}
    (hg : IntegrableOn g (ballOfKind k x (t * r)) μ)
    (hh : IntegrableOn h (ballOfKind k x (t * r)) μ)
    (hle : ∀ y, g y ≤ h y) :
    modifiedAverage k μ t r g x ≤ modifiedAverage k μ t r h x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono hg hh hle)
      (inv_nonneg.mpr measureReal_nonneg)
  · simp [hx]

/-- Absolute-value domination bound for `modifiedAverage`. -/
theorem abs_modifiedAverage_le (k : BallKind) (μ : Measure X) (t r : ℝ) (g : X → ℝ) (x : X) :
    |modifiedAverage k μ t r g x| ≤ modifiedAverage k μ t r (fun y ↦ |g y|) x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ.restrict (ballOfKind k x (t * r))) g)
      (inv_nonneg.mpr measureReal_nonneg)
  · simp [hx]

/-- Almost-everywhere agreement of `g₁` and `g₂` implies everywhere equality of their modified
averages. -/
theorem modifiedAverage_congr_ae (k : BallKind) (μ : Measure X) (t r : ℝ) {g₁ g₂ : X → ℝ}
    (h : g₁ =ᵐ[μ] g₂) (x : X) :
    modifiedAverage k μ t r g₁ x = modifiedAverage k μ t r g₂ x := by
  classical
  by_cases hx : x ∈ μ.support
  · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hx]
    rw [integral_congr_ae (ae_restrict_of_ae h)]
  · simp [hx]

/-- Action of `modifiedAverage` on the constant function `1` at a support point. -/
theorem modifiedAverage_const_one_of_mem_support (k : BallKind) (μ : Measure X)
    (t r : ℝ) {x : X} (hx : x ∈ μ.support) :
    modifiedAverage k μ t r (fun _ ↦ 1) x =
      μ.real (ballOfKind k x (t * r)) / μ.real (ballOfKind k x r) := by
  rw [modifiedAverage_of_mem_support _ _ _ _ _ hx, setIntegral_const, smul_eq_mul, mul_one,
    inv_mul_eq_div]

/-- Action of `modifiedAverage` on the constant function `1`. -/
theorem modifiedAverage_const_one (k : BallKind) (μ : Measure X) (t r : ℝ) (x : X) :
    modifiedAverage k μ t r (fun _ ↦ 1) x =
      μ.support.indicator
        (fun x ↦ μ.real (ballOfKind k x (t * r)) / μ.real (ballOfKind k x r)) x := by
  classical
  by_cases hx : x ∈ μ.support
  · rw [Set.indicator_of_mem hx, modifiedAverage_const_one_of_mem_support k μ t r hx]
  · simp [hx]

/-- If a ball of positive radius centered at `y` has zero `μ`-measure, then `y ∉ μ.support`. -/
theorem notMem_support_of_measure_ballOfKind_eq_zero (k : BallKind) (μ : Measure X) {y : X}
    {r : ℝ} (hr : 0 < r) (hzero : μ (ballOfKind k y r) = 0) : y ∉ μ.support := by
  intro hysupp
  exact (measure_ballOfKind_pos k μ hysupp hr).ne' hzero

/-- Under `IsTauAdditive`, balls of positive radius have strictly positive `μ`-measure almost
everywhere. -/
theorem ae_measure_ballOfKind_pos (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    {r : ℝ} (hr : 0 < r) : ∀ᵐ y ∂μ, 0 < μ (ballOfKind k y r) := by
  filter_upwards [mem_ae_iff.mpr (IsTauAdditive.measure_compl_support μ)] with y hy
  exact measure_ballOfKind_pos k μ hy hr

/-- Under `IsTauAdditive` and `IsFiniteMeasureOnBounded`, balls of positive radius have strictly
positive real `μ`-measure almost everywhere. -/
theorem ae_measureReal_ballOfKind_pos (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂μ, 0 < μ.real (ballOfKind k y r) := by
  filter_upwards [mem_ae_iff.mpr (IsTauAdditive.measure_compl_support μ)] with y hy
  exact measureReal_ballOfKind_pos k μ hy hr

end ModifiedAverage

/-! ### 4. Conjugate Function, Measurability, and Tonelli Identities -/

section ConjugateAndTonelli

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The conjugate function $a_{t,r,\mu}$ to the modified averaging operator $A_{t,r,\mu}$:
$$
  a_{t,r,\mu}(y) := \int_X \frac{\mathbf{1}_{B(y, tr)}(x)}{\mu(B(x, r))}\, d\mu(x).
$$ -/
noncomputable def conjugateFn (k : BallKind) (μ : Measure X) (t r : ℝ) (y : X) : ℝ≥0∞ :=
  ∫⁻ x, (ballOfKind k y (t * r)).indicator (fun x ↦ (μ (ballOfKind k x r))⁻¹) x ∂μ

/-- Definitional unfolding of `conjugateFn`. -/
theorem conjugateFn_def (k : BallKind) (μ : Measure X) (t r : ℝ) (y : X) :
    conjugateFn k μ t r y =
      ∫⁻ x, (ballOfKind k y (t * r)).indicator (fun x ↦ (μ (ballOfKind k x r))⁻¹) x ∂μ := rfl

/-- Borel measurability of `x ↦ μ (ballOfKind k x r)` under `[OpensMeasurableSpace X]` and
`[IsFiniteMeasureOnBounded μ]`. -/
theorem measurable_measure_ballOfKind (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] (r : ℝ) :
    Measurable fun x : X ↦ μ (ballOfKind k x r) := by
  cases k
  · exact measurable_measure_ball μ r
  · exact measurable_measure_closedBall μ
      (fun _ _ ↦ measure_lt_top_of_isBounded μ Metric.isBounded_closedBall) r

private lemma measurable_support_ballIndicator [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] (k : BallKind) (r : ℝ) :
    Measurable fun p : ↥μ.support × X ↦
      (ballOfKind k p.2 r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 : X) := by
  have : OpensMeasurableSpace (↥μ.support × X) := opensMeasurableSpace_support_prod_left μ
  have hdist : Measurable fun p : ↥μ.support × X ↦ dist (p.1 : X) p.2 :=
    (continuous_dist.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).measurable
  have hmset : MeasurableSet {p : ↥μ.support × X | (p.1 : X) ∈ ballOfKind k p.2 r} := by
    cases k
    · exact hdist measurableSet_Iio
    · exact hdist measurableSet_Iic
  exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hmset

private lemma measurable_support_prod_ballIndicator [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] (k : BallKind) (r : ℝ) :
    Measurable fun p : ↥μ.support × ↥μ.support ↦
      (ballOfKind k (p.1 : X) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 : X) := by
  have : OpensMeasurableSpace (↥μ.support × ↥μ.support) := opensMeasurableSpace_support_prod μ
  have hdist : Measurable fun p : ↥μ.support × ↥μ.support ↦ dist (p.2 : X) (p.1 : X) :=
    (continuous_dist.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).measurable
  have hmset :
      MeasurableSet {p : ↥μ.support × ↥μ.support | (p.2 : X) ∈ ballOfKind k (p.1 : X) r} := by
    cases k
    · exact hdist measurableSet_Iio
    · exact hdist measurableSet_Iic
  exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hmset

private lemma lintegral_eq_comap_support [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] (h : X → ℝ≥0∞) :
    ∫⁻ x, h x ∂μ = ∫⁻ x : ↥μ.support, h (x : X) ∂(μ.comap (Subtype.val : ↥μ.support → X)) := by
  refine lintegral_eq_subtype_comap_of_ae_eq_zero Measure.isClosed_support.measurableSet ?_
  rw [Measure.restrict_eq_zero.mpr (IsTauAdditive.measure_compl_support μ), Filter.EventuallyEq,
    ae_iff]
  rfl

/-- Borel measurability of `conjugateFn k μ t r` on `X`. -/
theorem measurable_conjugateFn (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ) :
    Measurable (conjugateFn k μ t r) := by
  have : SigmaFinite (μ.comap (Subtype.val : ↥μ.support → X)) := sigmaFinite_comap_support μ
  have h_eq : conjugateFn k μ t r = fun y : X ↦
      ∫⁻ x : ↥μ.support,
        (ballOfKind k y (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x : X) *
          (μ (ballOfKind k (x : X) r))⁻¹ ∂(μ.comap (Subtype.val : ↥μ.support → X)) := by
    ext y
    rw [conjugateFn_def, lintegral_eq_comap_support μ]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (x : X) ∈ ballOfKind k y (t * r) <;> simp [hx]
  rw [h_eq]
  have hm_ind := measurable_support_ballIndicator μ k (t * r)
  have hm_inv : Measurable fun p : ↥μ.support × X ↦ (μ (ballOfKind k (p.1 : X) r))⁻¹ :=
    ((measurable_measure_ballOfKind k μ r).comp
      (measurable_subtype_coe.comp measurable_fst)).inv
  exact (hm_ind.mul hm_inv).lintegral_prod_left'

/-- Pure `ℝ≥0∞` Tonelli identity for the modified averaging kernel and `conjugateFn`. -/
theorem lintegral_modifiedAverage_ennreal (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) :
    ∫⁻ x, μ.support.indicator (fun x ↦
        (μ (ballOfKind k x r))⁻¹ * ∫⁻ y in ballOfKind k x (t * r), g y ∂μ) x ∂μ =
      ∫⁻ y, g y * conjugateFn k μ t r y ∂μ := by
  let g' : X → ℝ≥0∞ := hg.mk g
  have hgg' : g =ᵐ[μ] g' := hg.ae_eq_mk
  have hg'_meas : Measurable g' := hg.measurable_mk
  let ν : Measure (↥μ.support) := μ.comap (Subtype.val : ↥μ.support → X)
  have : SigmaFinite ν := sigmaFinite_comap_support μ
  have hL : ∫⁻ x, μ.support.indicator (fun x ↦
      (μ (ballOfKind k x r))⁻¹ * ∫⁻ y in ballOfKind k x (t * r), g y ∂μ) x ∂μ =
      ∫⁻ x : ↥μ.support, ∫⁻ y : ↥μ.support,
        (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
          ((μ (ballOfKind k (x : X) r))⁻¹ * g' (y : X)) ∂ν ∂ν := by
    rw [lintegral_eq_comap_support μ]
    refine lintegral_congr fun x ↦ ?_
    rw [Set.indicator_of_mem x.2,
      ← lintegral_indicator (measurableSet_ballOfKind k (x : X) (t * r))]
    have h_ind_ae : (ballOfKind k (x : X) (t * r)).indicator g =ᵐ[μ]
        (ballOfKind k (x : X) (t * r)).indicator g' :=
      hgg'.mono fun y hy ↦ by by_cases hyB : y ∈ ballOfKind k (x : X) (t * r) <;> simp [hyB, hy]
    rw [lintegral_congr_ae h_ind_ae, lintegral_eq_comap_support μ]
    have hm_y : Measurable fun y : ↥μ.support ↦
        (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
          g' (y : X) := by
      have hm_set : MeasurableSet {y : ↥μ.support | (y : X) ∈ ballOfKind k (x : X) (t * r)} :=
        (measurableSet_ballOfKind k (x : X) (t * r)).preimage measurable_subtype_coe
      have hm_ind : Measurable fun y : ↥μ.support ↦
          (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) :=
        (measurable_const (a := (1 : ℝ≥0∞))).indicator hm_set
      exact hm_ind.mul (hg'_meas.comp measurable_subtype_coe)
    have h_inner : ∫⁻ y : ↥μ.support,
        (ballOfKind k (x : X) (t * r)).indicator g' (y : X) ∂ν =
        ∫⁻ y : ↥μ.support,
          (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
            g' (y : X) ∂ν :=
      lintegral_congr fun y ↦ by
        by_cases hy : (y : X) ∈ ballOfKind k (x : X) (t * r) <;> simp [hy]
    rw [h_inner, ← lintegral_const_mul _ hm_y]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (y : X) ∈ ballOfKind k (x : X) (t * r) <;> simp [hy]
  have hF_meas : Measurable fun p : ↥μ.support × ↥μ.support ↦
      (ballOfKind k (p.1 : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 : X) *
        ((μ (ballOfKind k (p.1 : X) r))⁻¹ * g' (p.2 : X)) := by
    have hm1 := measurable_support_prod_ballIndicator μ k (t * r)
    have hm2 : Measurable fun p : ↥μ.support × ↥μ.support ↦ (μ (ballOfKind k (p.1 : X) r))⁻¹ :=
      ((measurable_measure_ballOfKind k μ r).comp
        (measurable_subtype_coe.comp measurable_fst)).inv
    have hm3 : Measurable fun p : ↥μ.support × ↥μ.support ↦ g' (p.2 : X) :=
      hg'_meas.comp (measurable_subtype_coe.comp measurable_snd)
    exact hm1.mul (hm2.mul hm3)
  have hR : ∫⁻ y : ↥μ.support, ∫⁻ x : ↥μ.support,
      (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
        ((μ (ballOfKind k (x : X) r))⁻¹ * g' (y : X)) ∂ν ∂ν =
      ∫⁻ y, g y * conjugateFn k μ t r y ∂μ := by
    have h_ae_eq : ∫⁻ y, g y * conjugateFn k μ t r y ∂μ =
        ∫⁻ y, g' y * conjugateFn k μ t r y ∂μ :=
      lintegral_congr_ae (hgg'.mono fun y hy ↦ by simp [hy])
    rw [h_ae_eq, lintegral_eq_comap_support μ]
    refine lintegral_congr fun y ↦ ?_
    rw [conjugateFn_def, lintegral_eq_comap_support μ]
    have hm_x : Measurable fun x : ↥μ.support ↦
        (ballOfKind k (y : X) (t * r)).indicator (fun z ↦ (μ (ballOfKind k z r))⁻¹) (x : X) := by
      have hm_set : MeasurableSet {x : ↥μ.support | (x : X) ∈ ballOfKind k (y : X) (t * r)} :=
        (measurableSet_ballOfKind k (y : X) (t * r)).preimage measurable_subtype_coe
      have hm_inv : Measurable fun x : ↥μ.support ↦ (μ (ballOfKind k (x : X) r))⁻¹ :=
        ((measurable_measure_ballOfKind k μ r).comp measurable_subtype_coe).inv
      exact hm_inv.indicator hm_set
    rw [← lintegral_const_mul _ hm_x]
    refine lintegral_congr fun x ↦ ?_
    by_cases hyx : (y : X) ∈ ballOfKind k (x : X) (t * r)
    · have hxy : (x : X) ∈ ballOfKind k (y : X) (t * r) := mem_ballOfKind_comm.mp hyx
      simp [hyx, hxy, mul_comm]
    · have hxy : (x : X) ∉ ballOfKind k (y : X) (t * r) := fun h ↦ hyx (mem_ballOfKind_comm.mp h)
      simp [hyx, hxy]
  exact hL.trans ((lintegral_lintegral_swap hF_meas.aemeasurable).trans hR)

private lemma aestronglyMeasurable_modifiedAverage_of_nonneg [OpensMeasurableSpace X]
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (k : BallKind) (t r : ℝ)
    {h : X → ℝ} (hh_int : Integrable h μ) (hh_nn : ∀ y, 0 ≤ h y) :
    AEStronglyMeasurable (modifiedAverage k μ t r h) μ := by
  let ν : Measure (↥μ.support) := μ.comap (Subtype.val : ↥μ.support → X)
  have : SigmaFinite ν := sigmaFinite_comap_support μ
  let h' : X → ℝ := fun y ↦ max (hh_int.aemeasurable.mk h y) 0
  have hh'_meas : Measurable h' := (hh_int.aemeasurable.measurable_mk).max measurable_const
  have hh_eq : h =ᵐ[μ] h' := hh_int.aemeasurable.ae_eq_mk.mono fun y hy ↦ by
    dsimp only [h']
    rw [← hy, max_eq_left (hh_nn y)]
  have hh'_int : Integrable h' μ := hh_int.congr hh_eq
  have hm_int : Measurable fun x : ↥μ.support ↦
      ∫⁻ y : ↥μ.support,
        (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
          ENNReal.ofReal (h' (y : X)) ∂ν := by
    have hm1 := measurable_support_prod_ballIndicator μ k (t * r)
    have hm2 : Measurable fun p : ↥μ.support × ↥μ.support ↦ ENNReal.ofReal (h' (p.2 : X)) :=
      ENNReal.measurable_ofReal.comp
        (hh'_meas.comp (measurable_subtype_coe.comp measurable_snd))
    exact (hm1.mul hm2).lintegral_prod_right'
  have hm_sub : Measurable fun x : ↥μ.support ↦ modifiedAverage k μ t r h (x : X) := by
    have h_eq : (fun x : ↥μ.support ↦ modifiedAverage k μ t r h (x : X)) = fun x : ↥μ.support ↦
        (μ.real (ballOfKind k (x : X) r))⁻¹ *
          (∫⁻ y : ↥μ.support,
            (ballOfKind k (x : X) (t * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y : X) *
              ENNReal.ofReal (h' (y : X)) ∂ν).toReal := by
      ext x
      rw [modifiedAverage_of_mem_support _ _ _ _ _ x.2]
      congr 1
      rw [integral_congr_ae (ae_restrict_of_ae hh_eq)]
      have h_int_eq : ENNReal.ofReal (∫ y in ballOfKind k (x : X) (t * r), h' y ∂μ) =
          ∫⁻ y in ballOfKind k (x : X) (t * r), ENNReal.ofReal (h' y) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hh'_int.integrableOn
          (ae_of_all _ fun y ↦ le_max_right _ _)
      have h_nn : 0 ≤ ∫ y in ballOfKind k (x : X) (t * r), h' y ∂μ :=
        integral_nonneg fun y ↦ le_max_right _ _
      rw [← ENNReal.toReal_ofReal h_nn, h_int_eq,
        ← lintegral_indicator (measurableSet_ballOfKind k (x : X) (t * r)),
        lintegral_eq_comap_support μ]
      congr 1
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (y : X) ∈ ballOfKind k (x : X) (t * r) <;> simp [hy]
    rw [h_eq]
    have hm_inv : Measurable fun x : ↥μ.support ↦ (μ.real (ballOfKind k (x : X) r))⁻¹ :=
      ((ENNReal.measurable_toReal.comp
        ((measurable_measure_ballOfKind k μ r).comp measurable_subtype_coe)).inv)
    exact hm_inv.mul (ENNReal.measurable_toReal.comp hm_int)
  refine (aestronglyMeasurable_iff_comap_subtypeVal_of_ae_eq_zero
    Measure.isClosed_support.measurableSet ?_).mpr hm_sub.aestronglyMeasurable
  rw [Measure.restrict_eq_zero.mpr (IsTauAdditive.measure_compl_support μ), Filter.EventuallyEq,
    ae_iff]
  rfl

/-- Almost-everywhere strong measurability of `modifiedAverage k μ t r g` for any integrable
`g : X → ℝ`. -/
theorem aestronglyMeasurable_modifiedAverage (k : BallKind) [OpensMeasurableSpace X]
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ)
    {g : X → ℝ} (hg : Integrable g μ) :
    AEStronglyMeasurable (modifiedAverage k μ t r g) μ := by
  let gp : X → ℝ := fun y ↦ max (g y) 0
  let gn : X → ℝ := fun y ↦ max (-g y) 0
  have hgp_int : Integrable gp μ := hg.pos_part
  have hgn_int : Integrable gn μ := hg.neg_part
  have heq : modifiedAverage k μ t r g =
      modifiedAverage k μ t r gp - modifiedAverage k μ t r gn := by
    ext x
    have hg_eq : g = gp - gn := by
      ext y
      dsimp only [Pi.sub_apply, gp, gn]
      linarith [max_zero_sub_max_neg_zero_eq_self (g y)]
    rw [Pi.sub_apply, hg_eq]
    exact modifiedAverage_sub k μ t r hgp_int.integrableOn hgn_int.integrableOn
  rw [heq]
  exact (aestronglyMeasurable_modifiedAverage_of_nonneg μ k t r hgp_int
      (fun y ↦ le_max_right _ _)).sub
    (aestronglyMeasurable_modifiedAverage_of_nonneg μ k t r hgn_int
      (fun y ↦ le_max_right _ _))

/-- Tonelli identity for `modifiedAverage` applied to a nonnegative integrable real function. -/
theorem lintegral_modifiedAverage_of_nonneg (k : BallKind) [OpensMeasurableSpace X]
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ}
    (hr : 0 < r) {f : X → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r f x) ∂μ =
      ∫⁻ y, ENNReal.ofReal (f y) * conjugateFn k μ t r y ∂μ := by
  have hL : ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r f x) ∂μ =
      ∫⁻ x, μ.support.indicator (fun x ↦
        (μ (ballOfKind k x r))⁻¹ *
          ∫⁻ y in ballOfKind k x (t * r), ENNReal.ofReal (f y) ∂μ) x ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ μ.support
    · simp only [Set.indicator_of_mem hx, modifiedAverage_of_mem_support _ _ _ _ _ hx]
      have hpos : 0 < μ.real (ballOfKind k x r) := measureReal_ballOfKind_pos k μ hx hr
      have hinv : ENNReal.ofReal (μ.real (ballOfKind k x r))⁻¹ = (μ (ballOfKind k x r))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
          ENNReal.ofReal_toReal (measure_ballOfKind_ne_top k μ x r)]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), hinv,
        ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn)]
    · simp [hx]
  exact hL.trans
    (lintegral_modifiedAverage_ennreal k μ t r (ENNReal.measurable_ofReal.comp_aemeasurable
      hf_int.aemeasurable))

/-- Tonelli identity for `modifiedAverage` applied to a nonnegative element `f : Lp ℝ 1 μ`. -/
theorem lintegral_modifiedAverage_lp (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r)
    {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r f x) ∂μ =
      ∫⁻ y, ENNReal.ofReal (f y) * conjugateFn k μ t r y ∂μ :=
  lintegral_modifiedAverage_of_nonneg k μ t hr (memLp_one_iff_integrable.mp (Lp.memLp f))
    ((Lp.coeFn_nonneg f).2 hf)

/-- Upper `L¹` bound for `modifiedAverage`: if `eLpNormEssSup (conjugateFn k μ t r) μ ≤ C`, then
`modifiedAverage k μ t r f ∈ L¹(μ)` and `‖A_{t,r} f‖₁ ≤ C ‖f‖₁`. -/
theorem memLp_and_eLpNorm_modifiedAverage_le_of_le (k : BallKind) [OpensMeasurableSpace X]
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ}
    (hr : 0 < r) {C : ℝ≥0} (hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C)
    (f : Lp ℝ 1 μ) :
    MemLp (modifiedAverage k μ t r f) 1 μ ∧
      eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ C * eLpNorm f 1 μ := by
  have hf_int : Integrable (⇑f) μ := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hm : AEStronglyMeasurable (modifiedAverage k μ t r f) μ :=
    aestronglyMeasurable_modifiedAverage k μ t r hf_int
  let absf : X → ℝ := fun y ↦ |f y|
  have habsf_int : Integrable absf μ := hf_int.norm
  have hbound : eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ (C : ℝ≥0∞) * eLpNorm f 1 μ := by
    calc eLpNorm (modifiedAverage k μ t r f) 1 μ
        = ∫⁻ x, ‖modifiedAverage k μ t r f x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm hm
      _ ≤ ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r absf x) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_modifiedAverage_le k μ t r f x)
      _ = ∫⁻ y, ENNReal.ofReal (absf y) * conjugateFn k μ t r y ∂μ :=
          lintegral_modifiedAverage_of_nonneg k μ t hr habsf_int (ae_of_all _ fun y ↦ abs_nonneg _)
      _ ≤ ∫⁻ y, ENNReal.ofReal (absf y) * (C : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μ t r) (μ := μ)] with y hy
          rw [eNorm_eq_self] at hy
          exact mul_le_mul_right (hy.trans hC) _
      _ = (C : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (absf y) ∂μ := by
          simp_rw [mul_comm (ENNReal.ofReal (absf _)) (C : ℝ≥0∞)]
          exact lintegral_const_mul'' (C : ℝ≥0∞)
            (ENNReal.measurable_ofReal.comp_aemeasurable habsf_int.aemeasurable)
      _ = (C : ℝ≥0∞) * eLpNorm f 1 μ := by
          congr 1
          have h_enorm : ∫⁻ y, ENNReal.ofReal (absf y) ∂μ = ∫⁻ y, ‖f y‖ₑ ∂μ :=
            lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs]
          rw [h_enorm, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)),
    hbound⟩

private lemma integral_modifiedAverage_eq_of_nonneg [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (k : BallKind) (t : ℝ) {r : ℝ}
    (hr : 0 < r) (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ x, modifiedAverage k μ t r f x ∂μ = ∫ y, f y * (conjugateFn k μ t r y).toReal ∂μ := by
  let C : ℝ≥0 := (eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal
  have hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := (ENNReal.coe_toNNReal ha.ne).ge
  have hmeas_a : Measurable (conjugateFn k μ t r) := measurable_conjugateFn k μ t r
  have hle_top : ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r f x) ∂μ < ⊤ := by
    rw [lintegral_modifiedAverage_of_nonneg k μ t hr hf_int (ae_of_all _ hf_nn)]
    calc ∫⁻ y, ENNReal.ofReal (f y) * conjugateFn k μ t r y ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal (f y) * (C : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μ t r) (μ := μ)] with y hy
          rw [eNorm_eq_self] at hy
          exact mul_le_mul_right (hy.trans hC) _
      _ = (C : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
          simp_rw [mul_comm (ENNReal.ofReal (f _)) (C : ℝ≥0∞)]
          exact lintegral_const_mul'' (C : ℝ≥0∞)
            (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable)
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
          simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (hf_nn _)] using hf_int.hasFiniteIntegral
  have hA_int : Integrable (modifiedAverage k μ t r f) μ := by
    refine ⟨aestronglyMeasurable_modifiedAverage k μ t r hf_int, ?_⟩
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (modifiedAverage_nonneg k μ t r hf_nn _)] using hle_top
  have hfa_int : Integrable (fun y ↦ f y * (conjugateFn k μ t r y).toReal) μ := by
    have hbdd : ∀ᵐ y ∂μ, ‖(conjugateFn k μ t r y).toReal‖ ≤ (C : ℝ) := by
      filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μ t r) (μ := μ)] with y hy
      rw [eNorm_eq_self] at hy
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hy.trans hC)
    exact Integrable.mul_bdd hf_int
      (ENNReal.measurable_toReal.comp hmeas_a).aestronglyMeasurable hbdd
  have hae_lt : ∀ᵐ y ∂μ, conjugateFn k μ t r y < ⊤ := by
    filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μ t r) (μ := μ)] with y hy
    rw [eNorm_eq_self] at hy
    exact hy.trans_lt ha
  have hofReal_eq : ENNReal.ofReal (∫ x, modifiedAverage k μ t r f x ∂μ) =
      ENNReal.ofReal (∫ y, f y * (conjugateFn k μ t r y).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hA_int
        (ae_of_all _ (modifiedAverage_nonneg k μ t r hf_nn)),
      ofReal_integral_eq_lintegral_ofReal hfa_int
        (ae_of_all _ fun y ↦ mul_nonneg (hf_nn y) ENNReal.toReal_nonneg),
      lintegral_modifiedAverage_of_nonneg k μ t hr hf_int (ae_of_all _ hf_nn)]
    refine lintegral_congr_ae (hae_lt.mono fun y hy ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_mul (hf_nn y), ENNReal.ofReal_toReal hy.ne]
  have hL_nn : 0 ≤ ∫ x, modifiedAverage k μ t r f x ∂μ :=
    integral_nonneg (modifiedAverage_nonneg k μ t r hf_nn)
  have hR_nn : 0 ≤ ∫ y, f y * (conjugateFn k μ t r y).toReal ∂μ :=
    integral_nonneg fun y ↦ mul_nonneg (hf_nn y) ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff hL_nn hR_nn).mp hofReal_eq

/-- Bochner $L^1$ integral identity for `modifiedAverage` and `conjugateFn` when
`eLpNormEssSup (conjugateFn k μ t r) μ < ⊤`. -/
theorem integral_modifiedAverage_eq_integral_mul_conjugateFn (k : BallKind)
    [OpensMeasurableSpace X] (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ]
    (t : ℝ) {r : ℝ} (hr : 0 < r) (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, modifiedAverage k μ t r f x ∂μ = ∫ y, f y * (conjugateFn k μ t r y).toReal ∂μ := by
  let fp : X → ℝ := fun y ↦ max (f y) 0
  let fn : X → ℝ := fun y ↦ max (-f y) 0
  have hfp_int : Integrable fp μ := hf.pos_part
  have hfn_int : Integrable fn μ := hf.neg_part
  let C : ℝ≥0 := (eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal
  have hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := (ENNReal.coe_toNNReal ha.ne).ge
  have hmeas_a : Measurable (conjugateFn k μ t r) := measurable_conjugateFn k μ t r
  have h_prod_int : ∀ {g : X → ℝ}, Integrable g μ →
      Integrable (fun y ↦ g y * (conjugateFn k μ t r y).toReal) μ := fun {g} hg ↦ by
    have hbdd : ∀ᵐ y ∂μ, ‖(conjugateFn k μ t r y).toReal‖ ≤ (C : ℝ) := by
      filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μ t r) (μ := μ)] with y hy
      rw [eNorm_eq_self] at hy
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hy.trans hC)
    exact Integrable.mul_bdd hg
      (ENNReal.measurable_toReal.comp hmeas_a).aestronglyMeasurable hbdd
  have h_avg_int : ∀ {g : X → ℝ}, Integrable g μ →
      Integrable (modifiedAverage k μ t r g) μ := fun {g} hg ↦ by
    have hg_mem : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
    have hm := memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC (hg_mem.toLp g)
    have hae : modifiedAverage k μ t r g =ᵐ[μ] modifiedAverage k μ t r (hg_mem.toLp g) :=
      ae_of_all _ fun x ↦ modifiedAverage_congr_ae k μ t r hg_mem.coeFn_toLp.symm x
    exact (memLp_one_iff_integrable.mp hm.1).congr hae.symm
  have hf_split : f = fp - fn := by
    ext y; dsimp only [Pi.sub_apply, fp, fn]
    linarith [max_zero_sub_max_neg_zero_eq_self (f y)]
  have hA_split : modifiedAverage k μ t r f =
      fun x ↦ modifiedAverage k μ t r fp x - modifiedAverage k μ t r fn x := by
    ext x; rw [hf_split]
    exact modifiedAverage_sub k μ t r hfp_int.integrableOn hfn_int.integrableOn
  have hR_split : (fun y ↦ f y * (conjugateFn k μ t r y).toReal) =
      fun y ↦ fp y * (conjugateFn k μ t r y).toReal - fn y * (conjugateFn k μ t r y).toReal := by
    ext y; rw [hf_split, Pi.sub_apply, sub_mul]
  rw [hA_split, integral_sub (h_avg_int hfp_int) (h_avg_int hfn_int),
    hR_split, integral_sub (h_prod_int hfp_int) (h_prod_int hfn_int),
    integral_modifiedAverage_eq_of_nonneg μ k t hr ha hfp_int (fun _ ↦ le_max_right _ _),
    integral_modifiedAverage_eq_of_nonneg μ k t hr ha hfn_int (fun _ ↦ le_max_right _ _)]

/-- Bochner $L^1$ integral identity for `modifiedAverage` applied to `f : Lp ℝ 1 μ` when
`eLpNormEssSup (conjugateFn k μ t r) μ < ⊤`. -/
theorem integral_modifiedAverage_lp (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r)
    (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤) (f : Lp ℝ 1 μ) :
    ∫ x, modifiedAverage k μ t r f x ∂μ = ∫ y, f y * (conjugateFn k μ t r y).toReal ∂μ :=
  integral_modifiedAverage_eq_integral_mul_conjugateFn k μ t hr ha
    (memLp_one_iff_integrable.mp (Lp.memLp f))

end ConjugateAndTonelli

/-! ### 5. $L^1$ Boundedness Criterion and Operator Norm (`Thrmconj`) -/

section Boundedness

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The modified averaging operator as a bounded linear operator `Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ`
whenever `eLpNormEssSup (conjugateFn k μ t r) μ < ⊤`. -/
noncomputable def modifiedAverageCLM (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  let C : ℝ≥0 := (eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal
  have hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := (ENNReal.coe_toNNReal ha.ne).ge
  let T : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun f ↦
        (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.toLp
          (modifiedAverage k μ t r f)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        have h1 := (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC (f + g)).1.coeFn_toLp
        have h2 := (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.coeFn_toLp
        have h3 := (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC g).1.coeFn_toLp
        filter_upwards [h1, h2, h3, Lp.coeFn_add
          ((memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.toLp
            (modifiedAverage k μ t r f))
          ((memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC g).1.toLp
            (modifiedAverage k μ t r g))] with x hx1 hx2 hx3 hxadd
        rw [hx1, hxadd, Pi.add_apply, hx2, hx3,
          modifiedAverage_congr_ae k μ t r (Lp.coeFn_add f g) x]
        exact modifiedAverage_add k μ t r
          (memLp_one_iff_integrable.mp (Lp.memLp f)).integrableOn
          (memLp_one_iff_integrable.mp (Lp.memLp g)).integrableOn
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h1 := (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC (c • f)).1.coeFn_toLp
        have h2 := (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.coeFn_toLp
        filter_upwards [h1, h2, Lp.coeFn_smul c
          ((memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.toLp
            (modifiedAverage k μ t r f))] with x hx1 hx2 hxsmul
        rw [RingHom.id_apply, hx1, hxsmul, Pi.smul_apply, hx2,
          modifiedAverage_congr_ae k μ t r (Lp.coeFn_smul c f) x]
        exact modifiedAverage_smul k μ t r c f x }
  T.mkContinuous (C : ℝ) fun f ↦ by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    calc (eLpNorm (modifiedAverage k μ t r f) 1 μ).toReal
        ≤ ((C : ℝ≥0∞) * eLpNorm f 1 μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_lt_top.ne (Lp.eLpNorm_ne_top f))
            (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).2
      _ = (C : ℝ) * (eLpNorm f 1 μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Almost-everywhere representative of `modifiedAverageCLM`. -/
theorem modifiedAverageCLM_apply (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤) (f : Lp ℝ 1 μ) :
    (modifiedAverageCLM k μ t r hr ha f : X → ℝ) =ᵐ[μ] modifiedAverage k μ t r f := by
  let C : ℝ≥0 := (eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal
  have hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := (ENNReal.coe_toNNReal ha.ne).ge
  exact (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).1.coeFn_toLp

private lemma essSup_conjugateFn_le_of_l1_bound (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r) {C : ℝ≥0}
    (hbound : ∀ f : Lp ℝ 1 μ, eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ C * eLpNorm f 1 μ) :
    eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨L, hCL, hLess⟩ := exists_between hlt
  let E : Set X := {y : X | L < conjugateFn k μ t r y}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_conjugateFn k μ t r)
  have hE_pos : 0 < μ E := by
    rw [pos_iff_ne_zero]
    intro hE0
    have hae : ∀ᵐ y ∂μ, ‖conjugateFn k μ t r y‖ₑ ≤ L := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE0] with y hy
      rw [eNorm_eq_self]
      exact le_of_not_gt hy
    exact hLess.not_ge (eLpNormEssSup_le_of_ae_eNorm_bound hae)
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hμ0 : μ E = 0 := by
      have hsub : E ⊆ μ.supportᶜ := by rw [hne, compl_empty]; exact subset_univ E
      exact measure_mono_null hsub (IsTauAdditive.measure_compl_support μ)
    exact hE_pos.ne' hμ0
  obtain ⟨c, hcov⟩ := exists_countable_cover_support_closedBall μ hsupp_ne
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, 0 < μ (E ∩ Metric.closedBall (c n : X) 1) := by
    by_contra hnone
    push Not at hnone
    have hnull_n : ∀ n : ℕ, μ (E ∩ Metric.closedBall (c n : X) 1) = 0 :=
      fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
    have hE_sub : E ⊆ (⋃ n : ℕ, E ∩ Metric.closedBall (c n : X) 1) ∪ μ.supportᶜ := fun y hy ↦ by
      by_cases hys : y ∈ μ.support
      · rcases mem_iUnion.mp (hcov hys) with ⟨n, hn⟩
        exact Or.inl (mem_iUnion.mpr ⟨n, hy, hn⟩)
      · exact Or.inr hys
    have hE0 : μ E = 0 :=
      measure_mono_null hE_sub (measure_union_null (measure_iUnion_null hnull_n)
        (IsTauAdditive.measure_compl_support μ))
    exact hE_pos.ne' hE0
  let A : Set X := E ∩ Metric.closedBall (c n : X) 1
  have hA_meas : MeasurableSet A := hE_meas.inter Metric.isClosed_closedBall.measurableSet
  have hA_top : μ A < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt
      (measure_ballOfKind_lt_top .closedBall μ (c n : X) 1)
  let f₀ : X → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf₀_mem : MemLp f₀ 1 μ :=
    memLp_indicator_const 1 hA_meas.nullMeasurableSet (1 : ℝ) (Or.inr hA_top.ne)
  let f : Lp ℝ 1 μ := hf₀_mem.toLp f₀
  have hf_eq : (f : X → ℝ) =ᵐ[μ] f₀ := hf₀_mem.coeFn_toLp
  have hf_ae_nn : 0 ≤ᵐ[μ] (f : X → ℝ) := hf_eq.mono fun y hy ↦ by
    dsimp only [Pi.zero_apply]
    rw [hy]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hf_nn : 0 ≤ f := (Lp.coeFn_nonneg f).1 hf_ae_nn
  have hf_norm : eLpNorm f 1 μ = μ A := by
    rw [eLpNorm_congr_ae hf_eq, eLpNorm_indicator_const hA_meas.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top]
    simp
  have hA_lower : L * μ A ≤ eLpNorm (modifiedAverage k μ t r f) 1 μ := by
    have hf_int : Integrable (⇑f) μ := memLp_one_iff_integrable.mp (Lp.memLp f)
    have hm_avg : AEStronglyMeasurable (modifiedAverage k μ t r f) μ :=
      aestronglyMeasurable_modifiedAverage k μ t r hf_int
    have h_avg_nn : ∀ x, 0 ≤ modifiedAverage k μ t r f x :=
      modifiedAverage_nonneg_of_ae k μ t r hf_ae_nn
    rw [eLpNorm_one_eq_lintegral_eNorm hm_avg]
    have h_enorm_eq : ∫⁻ x, ‖modifiedAverage k μ t r f x‖ₑ ∂μ =
        ∫⁻ x, ENNReal.ofReal (modifiedAverage k μ t r f x) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_avg_nn x)]
    rw [h_enorm_eq, lintegral_modifiedAverage_lp k μ t hr hf_nn]
    have h_rhs_eq : ∫⁻ y, ENNReal.ofReal (f y) * conjugateFn k μ t r y ∂μ =
        ∫⁻ y in A, conjugateFn k μ t r y ∂μ := by
      have h_ae : (fun y ↦ ENNReal.ofReal (f y) * conjugateFn k μ t r y) =ᵐ[μ]
          (fun y ↦ A.indicator (conjugateFn k μ t r) y) := by
        filter_upwards [hf_eq] with y hy
        rw [hy]
        by_cases hyA : y ∈ A <;> simp [f₀, hyA]
      rw [lintegral_congr_ae h_ae, lintegral_indicator hA_meas]
    rw [h_rhs_eq, ← setLIntegral_const (μ := μ) A L]
    exact setLIntegral_mono' hA_meas fun y hy ↦ (hy.1).le
  have hstrict : (C : ℝ≥0∞) * μ A < L * μ A :=
    ENNReal.mul_lt_mul_left hn_pos.ne' hA_top.ne hCL
  have hle := hbound f
  rw [hf_norm] at hle
  exact (hstrict.trans_le hA_lower).not_ge hle

/-- Exact constant equivalence for `L¹` boundedness of `modifiedAverage`: for `C : ℝ≥0`,
`A_{t,r}` maps `L¹(μ)` into itself with bound `≤ C` if and only if
`eLpNormEssSup (conjugateFn k μ t r) μ ≤ C`. -/
theorem l1_bound_iff_conjugateFn_essSup_le (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r) (C : ℝ≥0) :
    (∀ f : Lp ℝ 1 μ,
      MemLp (modifiedAverage k μ t r f) 1 μ ∧
        eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ C * eLpNorm f 1 μ) ↔
      eLpNormEssSup (conjugateFn k μ t r) μ ≤ C :=
  ⟨fun h ↦ essSup_conjugateFn_le_of_l1_bound k μ t hr fun f ↦ (h f).2,
   fun hC f ↦ memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f⟩

/-- `L¹` boundedness characterization for `modifiedAverage`: `A_{t,r}` is bounded on `L¹(μ)` if
and only if `conjugateFn k μ t r ∈ L^∞(μ)`. -/
theorem l1_bounded_iff_conjugateFn_essSup_lt_top (k : BallKind) (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (∃ C : ℝ≥0, ∀ f : Lp ℝ 1 μ,
      MemLp (modifiedAverage k μ t r f) 1 μ ∧
        eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ C * eLpNorm f 1 μ) ↔
      eLpNormEssSup (conjugateFn k μ t r) μ < ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ((l1_bound_iff_conjugateFn_essSup_le k μ t hr C).mp hC).trans_lt ENNReal.coe_lt_top
  · intro ha
    refine ⟨(eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal, ?_⟩
    exact (l1_bound_iff_conjugateFn_essSup_le k μ t hr _).mpr (ENNReal.coe_toNNReal ha.ne).ge

/-- Exact operator norm identity for `modifiedAverageCLM`:
`‖modifiedAverageCLM k μ t r hr ha‖ = (eLpNormEssSup (conjugateFn k μ t r) μ).toReal`. -/
theorem opNorm_modifiedAverageCLM_eq (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤) :
    ‖modifiedAverageCLM k μ t r hr ha‖ =
      (eLpNormEssSup (conjugateFn k μ t r) μ).toReal := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
    let C : ℝ≥0 := (eLpNormEssSup (conjugateFn k μ t r) μ).toNNReal
    have hC : eLpNormEssSup (conjugateFn k μ t r) μ ≤ C := (ENNReal.coe_toNNReal ha.ne).ge
    rw [Lp.norm_eq_lpNorm_of_ae_eq (modifiedAverageCLM_apply k μ t r hr ha f), Lp.norm_def,
      ← toReal_eLpNorm]
    calc (eLpNorm (modifiedAverage k μ t r f) 1 μ).toReal
        ≤ ((C : ℝ≥0∞) * eLpNorm f 1 μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_lt_top.ne (Lp.eLpNorm_ne_top f))
            (memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr hC f).2
      _ = (eLpNormEssSup (conjugateFn k μ t r) μ).toReal * (eLpNorm f 1 μ).toReal := by
          dsimp only [C]
          rw [ENNReal.toReal_mul, ENNReal.coe_toNNReal ha.ne]
  · let M : ℝ≥0 := ‖modifiedAverageCLM k μ t r hr ha‖₊
    have hbound : ∀ f : Lp ℝ 1 μ, eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ M * eLpNorm f 1 μ := by
      intro f
      have hnorm : (eLpNorm (modifiedAverage k μ t r f) 1 μ).toReal ≤
          (M : ℝ) * (eLpNorm f 1 μ).toReal := by
        rw [toReal_eLpNorm,
          ← Lp.norm_eq_lpNorm_of_ae_eq (modifiedAverageCLM_apply k μ t r hr ha f),
          ← Lp.norm_def]
        exact (modifiedAverageCLM k μ t r hr ha).le_opNorm f
      have hf_mem := memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr
        (ENNReal.coe_toNNReal ha.ne).ge f
      have hne_top : eLpNorm (modifiedAverage k μ t r f) 1 μ ≠ ⊤ := hf_mem.1.eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hnorm
    have hess := essSup_conjugateFn_le_of_l1_bound k μ t hr hbound
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
      (by simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using hess)

end Boundedness

/-! ### 6. Subaveraging Contraction for $t \le 1/2$ (`Corollary \ref{sub}`) -/

section Subaveraging

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Pointwise bound `conjugateFn k μ t r y ≤ 1` when `t ≤ 1 / 2` and `0 < r`. -/
theorem conjugateFn_le_one_of_le_half (k : BallKind) (μ : Measure X) {t r : ℝ}
    (ht2 : t ≤ 1 / 2) (hr : 0 < r) (y : X) :
    conjugateFn k μ t r y ≤ 1 := by
  rw [conjugateFn_def]
  by_cases hy0 : μ (ballOfKind k y (t * r)) = 0
  · rw [lintegral_indicator (measurableSet_ballOfKind k y (t * r)),
      Measure.restrict_eq_zero.mpr hy0, lintegral_zero_measure]
    exact zero_le_one
  have hmono : ∀ x ∈ ballOfKind k y (t * r),
      (μ (ballOfKind k x r))⁻¹ ≤ (μ (ballOfKind k y (t * r)))⁻¹ := by
    intro x hx
    exact ENNReal.inv_le_inv.mpr
      (measure_mono (ballOfKind_subset_of_le_half k ht2 hr.le hx))
  calc ∫⁻ x, (ballOfKind k y (t * r)).indicator (fun x ↦ (μ (ballOfKind k x r))⁻¹) x ∂μ
      ≤ ∫⁻ x, (ballOfKind k y (t * r)).indicator
          (fun _ ↦ (μ (ballOfKind k y (t * r)))⁻¹) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ ballOfKind k y (t * r)
        · simp only [Set.indicator_of_mem hx]; exact hmono x hx
        · simp [hx]
    _ = (μ (ballOfKind k y (t * r)))⁻¹ * μ (ballOfKind k y (t * r)) := by
        rw [lintegral_indicator (measurableSet_ballOfKind k y (t * r)), setLIntegral_const]
    _ ≤ 1 := ENNReal.inv_mul_le_one _

/-- Essential supremum bound `eLpNormEssSup (conjugateFn k μ t r) μ ≤ 1` when `t ≤ 1 / 2`
and `0 < r`. -/
theorem eLpNormEssSup_conjugateFn_le_one_of_le_half (k : BallKind) (μ : Measure X)
    {t r : ℝ} (ht2 : t ≤ 1 / 2) (hr : 0 < r) :
    eLpNormEssSup (conjugateFn k μ t r) μ ≤ 1 :=
  eLpNormEssSup_le_of_ae_eNorm_bound <| ae_of_all _ fun y ↦ by
    simpa only [eNorm_eq_self] using conjugateFn_le_one_of_le_half k μ ht2 hr y

/-- Operator norm contraction `‖modifiedAverageCLM k μ t r hr ha‖ ≤ 1` for `t ≤ 1 / 2`. -/
theorem modifiedAverageCLM_opNorm_le_one (k : BallKind) (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] {t r : ℝ} (ht2 : t ≤ 1 / 2) (hr : 0 < r)
    (ha : eLpNormEssSup (conjugateFn k μ t r) μ < ⊤ :=
      (eLpNormEssSup_conjugateFn_le_one_of_le_half k μ ht2 hr).trans_lt ENNReal.one_lt_top) :
    ‖modifiedAverageCLM k μ t r hr ha‖ ≤ 1 := by
  rw [opNorm_modifiedAverageCLM_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using
      eLpNormEssSup_conjugateFn_le_one_of_le_half k μ ht2 hr)

/-- Direct `L¹` contraction bound for `modifiedAverage` when `t ≤ 1 / 2` and `0 < r`. -/
theorem memLp_and_eLpNorm_modifiedAverage_le_of_le_half (k : BallKind) (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {t r : ℝ} (ht2 : t ≤ 1 / 2)
    (hr : 0 < r) (f : Lp ℝ 1 μ) :
    MemLp (modifiedAverage k μ t r f) 1 μ ∧
      eLpNorm (modifiedAverage k μ t r f) 1 μ ≤ eLpNorm f 1 μ := by
  have h := memLp_and_eLpNorm_modifiedAverage_le_of_le k μ t hr
    (C := 1) (by simpa only [ENNReal.coe_one] using
      eLpNormEssSup_conjugateFn_le_one_of_le_half k μ ht2 hr) f
  simpa only [ENNReal.coe_one, one_mul] using h

end Subaveraging

end Papers.arxiv_2403_10445
