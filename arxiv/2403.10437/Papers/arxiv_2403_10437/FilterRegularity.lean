module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10437.Defs
public import TauCeti.SetTheory.Descriptive.Vitali

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Adapted Filter Regularity, Closed-Set Domination, and Non-Measurability Witness

This module formalizes the necessity of an adaptation condition between a signed ball filter and
the ambient measure, Zorn extraction of equal-radius Besicovitch subcovers, the measure-theoretic
closed-set domination lemma for adapted $\tau$-additive filters on general (not necessarily
separable) metric measure spaces, closed inner regularity, measurable-set domination and absolute
continuity $|\mu_{x, r}| \ll \mu|_{B(x, r)}$, and a Vitali-set witness on $[0, 1]$ illustrating the
role of measurable $x$-dependence for filter convolutions, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_10437.tinyBallsSpace`, `Papers.arxiv_2403_10437.tinyBallsMeasure`,
  `Papers.arxiv_2403_10437.tinyBallsFilter`, `Papers.arxiv_2403_10437.tinyBallsTestFn`,
  `Papers.arxiv_2403_10437.eLpNorm_tinyBallsTestFn`,
  `Papers.arxiv_2403_10437.closedFilterConv_tinyBallsTestFn`,
  `Papers.arxiv_2403_10437.eLpNorm_closedFilterConv_tinyBallsTestFn`, and
  `Papers.arxiv_2403_10437.not_exists_isClosedAdaptedFilter_tinyBallsFilter`: two-point example
  where $\|g\|_{L^1(\mu)} = 0$ yet $\|g * \mu_{\cdot, 1}\|_{L^1(\mu)} = 1$ for an unadapted filter.
* `Papers.arxiv_2403_10437.exists_openEqualRadiusBesicovitch_subcover`,
  `Papers.arxiv_2403_10437.isOpenEqualRadiusBesicovitchFamily_image_ball`,
  `Papers.arxiv_2403_10437.exists_openEqualRadiusBesicovitchFamily_subcover`, and closed-ball
  counterparts `exists_closedEqualRadiusBesicovitch_subcover`,
  `isClosedEqualRadiusBesicovitchFamily_image_closedBall`,
  `exists_closedEqualRadiusBesicovitchFamily_subcover`: Zorn extraction of equal-radius Besicovitch
  subcovers.
* `Papers.arxiv_2403_10437.IsOpenAdaptedFilter.totalVariation_lt_of_isClosed`,
  `Papers.arxiv_2403_10437.IsOpenAdaptedFilter.totalVariationReal_lt_of_isClosed`,
  `Papers.arxiv_2403_10437.IsClosedAdaptedFilter.totalVariation_lt_of_isClosed`, and
  `Papers.arxiv_2403_10437.IsClosedAdaptedFilter.totalVariationReal_lt_of_isClosed`: strict
  bound $|\mu_{x, r}|(F) < E M \mu(F) + \varepsilon$ on relatively closed subsets $F \subseteq
  B(x, r)$ without separability hypotheses on $X$.
* `Papers.arxiv_2403_10437.measure_eq_iSup_isClosed_of_isFiniteMeasure`,
  `Papers.arxiv_2403_10437.IsOpenAdaptedFilter.totalVariation_le_mul_measure`,
  `Papers.arxiv_2403_10437.IsOpenAdaptedFilter.totalVariationReal_le_mul_measureReal`,
  `Papers.arxiv_2403_10437.IsOpenAdaptedFilter.absolutelyContinuous_totalVariation`, and closed
  counterparts: inner regularity by closed sets, $|\mu_{x, r}|(S) \le E M \mu(S)$ on all Borel
  subsets $S \subseteq B(x, r)$, and absolute continuity $|\mu_{x, r}| \ll \mu|_{B(x, r)}$.
* `Papers.arxiv_2403_10437.vitaliSpace`, `Papers.arxiv_2403_10437.vitaliMeasure`,
  `Papers.arxiv_2403_10437.vitaliTransversal`, `Papers.arxiv_2403_10437.vitaliOpenFilter`,
  `Papers.arxiv_2403_10437.vitaliClosedFilter`,
  `Papers.arxiv_2403_10437.not_aestronglyMeasurable_openFilterConv_vitali`,
  `Papers.arxiv_2403_10437.not_aestronglyMeasurable_closedFilterConv_vitali`,
  `Papers.arxiv_2403_10437.vitaliOpenFilter_counterexample`, and
  `Papers.arxiv_2403_10437.vitaliClosedFilter_counterexample`: adapted $\tau$-additive signed
  filters on $[0, 1]$ whose filter convolution against $g \equiv 1$ is non-measurable.

## Source correspondence

* Example 2.9: `tinyBallsSpace`, `closedBall_tinyBallsSpace_one`,
  `tinyBallsMeasure`, `isMetricMeasure_tinyBallsMeasure`,
  `hasEqualRadiusBesicovitch_tinyBallsSpace`, `tinyBallsFilter`,
  `isTauAdditiveSigned_tinyBallsFilter`, `tinyBallsTestFn`, `eLpNorm_tinyBallsTestFn`,
  `closedFilterConv_tinyBallsTestFn`, `eLpNorm_closedFilterConv_tinyBallsTestFn`,
  `not_exists_isClosedAdaptedFilter_tinyBallsFilter`.
* Lemma 2.11, Zorn Besicovitch subcover claim:
  `exists_openEqualRadiusBesicovitch_subcover`, `isOpenEqualRadiusBesicovitchFamily_image_ball`,
  `exists_openEqualRadiusBesicovitchFamily_subcover`,
  `exists_closedEqualRadiusBesicovitch_subcover`,
  `isClosedEqualRadiusBesicovitchFamily_image_closedBall`,
  `exists_closedEqualRadiusBesicovitchFamily_subcover`.
* Lemma 2.11:
  `IsOpenAdaptedFilter.totalVariation_lt_of_isClosed`,
  `IsOpenAdaptedFilter.totalVariationReal_lt_of_isClosed`,
  `IsClosedAdaptedFilter.totalVariation_lt_of_isClosed`,
  `IsClosedAdaptedFilter.totalVariationReal_lt_of_isClosed`.
* Theorem 2.12, closed inner regularity and absolute continuity step:
  `measure_eq_iSup_isClosed_of_isFiniteMeasure`,
  `IsOpenAdaptedFilter.totalVariation_le_mul_measure`,
  `IsOpenAdaptedFilter.totalVariationReal_le_mul_measureReal`,
  `IsOpenAdaptedFilter.absolutelyContinuous_totalVariation`,
  `IsClosedAdaptedFilter.totalVariation_le_mul_measure`,
  `IsClosedAdaptedFilter.totalVariationReal_le_mul_measureReal`,
  `IsClosedAdaptedFilter.absolutelyContinuous_totalVariation`.

## Formalization Notes

* In `arXiv:2403.10437v1`, Definition 1.3 and Definition 2.10 specify $\{\mu_{x, r}\}_{x \in X}$
  as an arbitrary pointwise family of
  $\tau$-additive signed measures on $B(x, r)$ satisfying the ball ratio bound
  $|\mu_{x, r}|(B(y, s) \cap B(x, r)) \le M\,\mu(B(y, s) \cap B(x, r))$, without imposing
  measurable dependence on $x \in X$. On $X = [0, 1]$ with restricted Lebesgue measure $\mu$,
  radius $r = 2$, and a Vitali transversal $V \subseteq [0, 1)$, setting $\mu_{x, 2} = \mu$ for
  $x \in V$ and $\mu_{x, 2} = 0$ for $x \notin V$ produces a $\tau$-additive filter adapted to
  $\mu$ with $M = 1$ (`isOpenAdaptedFilter_vitaliOpenFilter`,
  `isClosedAdaptedFilter_vitaliClosedFilter`) for which $(1 * \mu_{\cdot, 2}) = \mathbf{1}_V$ is
  not $\mu$-a.e. strongly measurable (`vitaliOpenFilter_counterexample`,
  `vitaliClosedFilter_counterexample`). Under Mathlib's `eLpNorm` convention (assigning $\infty$ to
  functions that are not $\mu$-a.e. strongly measurable), $\|1 * \mu_{\cdot, 2}\|_{L^p(\mu)} =
  \infty$ for all $1 \le p \le \infty$, whereas the right-hand side of Theorem 2.12 is finite.
  Adding $\mu$-a.e. strong measurability of $g * \mu_{\cdot, r}$
  (or measurable kernel structure in $x$) restores the $L^p$ norm inequality via the pointwise
  bound $|g * \mu_{x, r}| \le M (|g| * \mathbf{1}_{B(x, r)})$.
-/

@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma totalVariation_toSignedMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] : μ.toSignedMeasure.totalVariation = μ := by
  let j : JordanDecomposition α := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : μ.toSignedMeasure = j.toSignedMeasure := by
    ext1 i _
    simp [JordanDecomposition.toSignedMeasure, j]
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj]
  simp [j]

private lemma integral_mul_zero_signedMeasure {α : Type*} [MeasurableSpace α] (f : α → ℝ) :
    ∫ᵛ x : α, f x ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : SignedMeasure α)] = 0 := by
  simp

/-! ### Unadapted filter failure on the two-point space $\{0, 1\} \subseteq \mathbb{R}$ -/

/-- The two-point metric subspace $\{0, 1\} \subseteq \mathbb{R}$ with inherited Euclidean
distance. -/
abbrev tinyBallsSpace : Type := ↥({0, 1} : Set ℝ)

/-- The point $0 \in \{0, 1\}$ in `tinyBallsSpace`. -/
def tinyBallsPt0 : tinyBallsSpace := ⟨0, mem_insert 0 {1}⟩

/-- Explicit unfolding of `tinyBallsPt0`. -/
theorem tinyBallsPt0_def : tinyBallsPt0 = ⟨0, mem_insert 0 {1}⟩ := rfl

/-- Real coercion of `tinyBallsPt0`. -/
@[simp, grind =]
theorem coe_tinyBallsPt0 : (tinyBallsPt0 : ℝ) = 0 := rfl

/-- The point $1 \in \{0, 1\}$ in `tinyBallsSpace`. -/
def tinyBallsPt1 : tinyBallsSpace := ⟨1, mem_insert_of_mem 0 (mem_singleton 1)⟩

/-- Explicit unfolding of `tinyBallsPt1`. -/
theorem tinyBallsPt1_def : tinyBallsPt1 = ⟨1, mem_insert_of_mem 0 (mem_singleton 1)⟩ := rfl

/-- Real coercion of `tinyBallsPt1`. -/
@[simp, grind =]
theorem coe_tinyBallsPt1 : (tinyBallsPt1 : ℝ) = 1 := rfl

/-- The two points `tinyBallsPt0` and `tinyBallsPt1` are distinct. -/
theorem tinyBallsPt0_ne_tinyBallsPt1 : tinyBallsPt0 ≠ tinyBallsPt1 := by
  intro h
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

/-- Every element of `tinyBallsSpace` is either `tinyBallsPt0` or `tinyBallsPt1`. -/
theorem eq_tinyBallsPt0_or_eq_tinyBallsPt1 (x : tinyBallsSpace) :
    x = tinyBallsPt0 ∨ x = tinyBallsPt1 := by
  rcases x.2 with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext (mem_singleton_iff.mp h1))

/-- Every closed ball of radius $1$ in `tinyBallsSpace` equals the whole space $\{0, 1\}$. -/
@[simp, grind =]
theorem closedBall_tinyBallsSpace_one (x : tinyBallsSpace) :
    Metric.closedBall x 1 = Set.univ := by
  ext y
  simp only [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, mem_univ, iff_true]
  rcases eq_tinyBallsPt0_or_eq_tinyBallsPt1 x with rfl | rfl <;>
    rcases eq_tinyBallsPt0_or_eq_tinyBallsPt1 y with rfl | rfl <;> norm_num

/-- Point mass $\delta_0$ at $0 \in \{0, 1\}$ on `tinyBallsSpace`. -/
noncomputable def tinyBallsMeasure : Measure tinyBallsSpace :=
  Measure.dirac tinyBallsPt0

/-- Explicit unfolding of `tinyBallsMeasure`. -/
theorem tinyBallsMeasure_def : tinyBallsMeasure = Measure.dirac tinyBallsPt0 := rfl

/-- `tinyBallsMeasure` is a probability measure on `tinyBallsSpace`. -/
instance isProbabilityMeasure_tinyBallsMeasure : IsProbabilityMeasure tinyBallsMeasure := by
  rw [tinyBallsMeasure_def]
  infer_instance

/-- `(tinyBallsSpace, d, tinyBallsMeasure)` is a metric measure space. -/
theorem isMetricMeasure_tinyBallsMeasure : IsMetricMeasure tinyBallsMeasure :=
  IsMetricMeasure.of_isFiniteMeasure_of_separableSpace tinyBallsMeasure

/-- `tinyBallsSpace` satisfies the equal-radius Besicovitch intersection property with constant
$2$. -/
theorem hasEqualRadiusBesicovitch_tinyBallsSpace :
    HasEqualRadiusBesicovitch tinyBallsSpace 2 :=
  hasEqualRadiusBesicovitch_real.subtype ({0, 1} : Set ℝ)

/-- Inclusion of `tinyBallsPt0` into $B^{cl}(x, 1)$ on `tinyBallsSpace`. -/
def tinyBallsClosedBallPt0 (x : tinyBallsSpace) : ↥(Metric.closedBall x 1) :=
  ⟨tinyBallsPt0, by simp⟩

/-- Explicit unfolding of `tinyBallsClosedBallPt0`. -/
theorem tinyBallsClosedBallPt0_def (x : tinyBallsSpace) :
    tinyBallsClosedBallPt0 x = ⟨tinyBallsPt0, by simp⟩ := rfl

/-- Underlying point of `tinyBallsClosedBallPt0`. -/
@[simp, grind =]
theorem coe_tinyBallsClosedBallPt0 (x : tinyBallsSpace) :
    (tinyBallsClosedBallPt0 x : tinyBallsSpace) = tinyBallsPt0 := rfl

/-- Inclusion of `tinyBallsPt1` into $B^{cl}(x, 1)$ on `tinyBallsSpace`. -/
def tinyBallsClosedBallPt1 (x : tinyBallsSpace) : ↥(Metric.closedBall x 1) :=
  ⟨tinyBallsPt1, by simp⟩

/-- Explicit unfolding of `tinyBallsClosedBallPt1`. -/
theorem tinyBallsClosedBallPt1_def (x : tinyBallsSpace) :
    tinyBallsClosedBallPt1 x = ⟨tinyBallsPt1, by simp⟩ := rfl

/-- Underlying point of `tinyBallsClosedBallPt1`. -/
@[simp, grind =]
theorem coe_tinyBallsClosedBallPt1 (x : tinyBallsSpace) :
    (tinyBallsClosedBallPt1 x : tinyBallsSpace) = tinyBallsPt1 := rfl

/-- Closed-ball signed filter $\mu_{x, 1} = \delta_0 + \delta_1$ on $B^{cl}(x, 1) = \{0, 1\}$. -/
noncomputable def tinyBallsFilter (x : tinyBallsSpace) :
    SignedMeasure ↥(Metric.closedBall x 1) :=
  (Measure.dirac (tinyBallsClosedBallPt0 x) +
    Measure.dirac (tinyBallsClosedBallPt1 x)).toSignedMeasure

/-- Function-level unfolding of `tinyBallsFilter`. -/
theorem tinyBallsFilter_def :
    tinyBallsFilter = fun x : tinyBallsSpace ↦
      (Measure.dirac (tinyBallsClosedBallPt0 x) +
        Measure.dirac (tinyBallsClosedBallPt1 x)).toSignedMeasure := rfl

/-- Pointwise unfolding of `tinyBallsFilter`. -/
@[simp, grind =]
theorem tinyBallsFilter_apply (x : tinyBallsSpace) :
    tinyBallsFilter x =
      (Measure.dirac (tinyBallsClosedBallPt0 x) +
        Measure.dirac (tinyBallsClosedBallPt1 x)).toSignedMeasure := rfl

/-- Every measure in `tinyBallsFilter` is $\tau$-additive. -/
theorem isTauAdditiveSigned_tinyBallsFilter (x : tinyBallsSpace) :
    IsTauAdditiveSigned (tinyBallsFilter x) :=
  IsTauAdditive.of_separableSpace (tinyBallsFilter x).totalVariation

/-- Indicator function $\mathbf{1}_{\{1\}} : \{0, 1\} \to \mathbb{R}$ on `tinyBallsSpace`. -/
noncomputable def tinyBallsTestFn : tinyBallsSpace → ℝ :=
  Set.indicator {tinyBallsPt1} 1

/-- Function-level unfolding of `tinyBallsTestFn`. -/
theorem tinyBallsTestFn_def : tinyBallsTestFn = Set.indicator {tinyBallsPt1} 1 := rfl

/-- Value of `tinyBallsTestFn` at $0 \in \{0, 1\}$. -/
@[simp, grind =]
theorem tinyBallsTestFn_pt0 : tinyBallsTestFn tinyBallsPt0 = 0 := by
  simp [tinyBallsTestFn_def, tinyBallsPt0_ne_tinyBallsPt1]

/-- Value of `tinyBallsTestFn` at $1 \in \{0, 1\}$. -/
@[simp, grind =]
theorem tinyBallsTestFn_pt1 : tinyBallsTestFn tinyBallsPt1 = 1 := by
  simp [tinyBallsTestFn_def]

/-- Measurability of `tinyBallsTestFn`. -/
theorem measurable_tinyBallsTestFn : Measurable tinyBallsTestFn :=
  (measurable_const : Measurable (1 : tinyBallsSpace → ℝ)).indicator
    (measurableSet_singleton tinyBallsPt1)

/-- `tinyBallsTestFn` is boundedly locally integrable with respect to `tinyBallsMeasure`. -/
theorem isBoundedLocallyIntegrable_tinyBallsTestFn :
    IsBoundedLocallyIntegrable tinyBallsTestFn tinyBallsMeasure := by
  have hm : MemLp tinyBallsTestFn 1 tinyBallsMeasure := by
    rw [tinyBallsTestFn_def]
    exact (memLp_const (1 : ℝ)).indicator (measurableSet_singleton tinyBallsPt1).nullMeasurableSet
  exact MemLp.isBoundedLocallyIntegrable
    isMetricMeasure_tinyBallsMeasure.isBoundedFiniteMeasure le_rfl hm

/-- The $L^1(\delta_0)$-norm of $\mathbf{1}_{\{1\}}$ on `tinyBallsSpace` is $0$. -/
theorem eLpNorm_tinyBallsTestFn :
    eLpNorm tinyBallsTestFn 1 tinyBallsMeasure = 0 := by
  have hmeas_eq : MeasurableSet {x : tinyBallsSpace | tinyBallsTestFn x = 0} :=
    measurableSet_eq_fun measurable_tinyBallsTestFn measurable_const
  have hae : tinyBallsTestFn =ᵐ[tinyBallsMeasure] fun _ ↦ (0 : ℝ) := by
    rw [tinyBallsMeasure_def, Filter.EventuallyEq, ae_dirac_iff hmeas_eq]
    exact tinyBallsTestFn_pt0
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_zero

/-- Convolving $\mathbf{1}_{\{1\}}$ with $\mu_{x, 1} = \delta_0 + \delta_1$ yields $1$ at every
point $x \in \{0, 1\}$. -/
theorem closedFilterConv_tinyBallsTestFn (x : tinyBallsSpace) :
    closedFilterConv tinyBallsTestFn tinyBallsFilter x = 1 := by
  let p₀ := tinyBallsClosedBallPt0 x
  let p₁ := tinyBallsClosedBallPt1 x
  let f : ↥(Metric.closedBall x 1) → ℝ := fun y ↦ tinyBallsTestFn y.1
  have hf_meas : Measurable f := measurable_tinyBallsTestFn.comp measurable_subtype_coe
  have hf_int₀ : Integrable f (Measure.dirac p₀) := integrable_dirac (by simp)
  have hf_int₁ : Integrable f (Measure.dirac p₁) := integrable_dirac (by simp)
  rw [closedFilterConv_apply, tinyBallsFilter_apply, VectorMeasure.integral_mul_toSignedMeasure,
    integral_add_measure hf_int₀ hf_int₁, integral_dirac' f p₀ hf_meas.stronglyMeasurable,
    integral_dirac' f p₁ hf_meas.stronglyMeasurable]
  simp [f, p₀, p₁, tinyBallsClosedBallPt0, tinyBallsClosedBallPt1]

/-- The $L^1(\delta_0)$-norm of $\mathbf{1}_{\{1\}} * \mu_{\cdot, 1}$ on `tinyBallsSpace` equals
$1$. -/
theorem eLpNorm_closedFilterConv_tinyBallsTestFn :
    eLpNorm (closedFilterConv tinyBallsTestFn tinyBallsFilter) 1 tinyBallsMeasure = 1 := by
  have hfn : closedFilterConv tinyBallsTestFn tinyBallsFilter = fun _ ↦ (1 : ℝ) := by
    ext x
    exact closedFilterConv_tinyBallsTestFn x
  have hne0 : tinyBallsMeasure ≠ 0 := IsProbabilityMeasure.ne_zero tinyBallsMeasure
  rw [hfn, eLpNorm_const (1 : ℝ) one_ne_zero hne0]
  simp [measure_univ]

/-- The filter $\mu_{x, 1} = \delta_0 + \delta_1$ on `tinyBallsSpace` is not adapted to
$\mu = \delta_0$ for any real constant $M$. -/
theorem not_exists_isClosedAdaptedFilter_tinyBallsFilter :
    ¬ ∃ M : ℝ, IsClosedAdaptedFilter tinyBallsMeasure 1 tinyBallsFilter M := by
  rintro ⟨M, hadapt⟩
  have hstep := hadapt.2 tinyBallsPt0 tinyBallsPt1 (1 / 2) (by norm_num) (by norm_num)
  have hd01 : dist tinyBallsPt0 tinyBallsPt1 = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num [coe_tinyBallsPt0, coe_tinyBallsPt1]
  have hnot : tinyBallsPt0 ∉
      Metric.closedBall tinyBallsPt1 (1 / 2) ∩ Metric.closedBall tinyBallsPt0 1 := by
    intro hmem
    have hd : dist tinyBallsPt0 tinyBallsPt1 ≤ 1 / 2 := Metric.mem_closedBall.mp hmem.1
    linarith
  have hmu0 : tinyBallsMeasure
      (Metric.closedBall tinyBallsPt1 (1 / 2) ∩ Metric.closedBall tinyBallsPt0 1) = 0 := by
    rw [tinyBallsMeasure_def, Measure.dirac_apply' _
      (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).measurableSet,
      indicator_of_notMem hnot]
  have htv_eq : (tinyBallsFilter tinyBallsPt0).totalVariation =
      Measure.dirac (tinyBallsClosedBallPt0 tinyBallsPt0) +
        Measure.dirac (tinyBallsClosedBallPt1 tinyBallsPt0) := by
    rw [tinyBallsFilter_apply, totalVariation_toSignedMeasure]
  have hp1_mem : tinyBallsClosedBallPt1 tinyBallsPt0 ∈
      (Subtype.val : ↥(Metric.closedBall tinyBallsPt0 1) → tinyBallsSpace) ⁻¹'
        Metric.closedBall tinyBallsPt1 (1 / 2) := by
    change tinyBallsPt1 ∈ Metric.closedBall tinyBallsPt1 (1 / 2)
    exact Metric.mem_closedBall_self (by norm_num)
  have hmeas_pre : MeasurableSet
      ((Subtype.val : ↥(Metric.closedBall tinyBallsPt0 1) → tinyBallsSpace) ⁻¹'
        Metric.closedBall tinyBallsPt1 (1 / 2)) :=
    Metric.isClosed_closedBall.measurableSet.preimage measurable_subtype_coe
  have htv_ge : (1 : ℝ≥0∞) ≤ (tinyBallsFilter tinyBallsPt0).totalVariation
      ((Subtype.val : ↥(Metric.closedBall tinyBallsPt0 1) → tinyBallsSpace) ⁻¹'
        Metric.closedBall tinyBallsPt1 (1 / 2)) := by
    rw [htv_eq, add_apply]
    refine le_add_left ?_
    rw [Measure.dirac_apply' _ hmeas_pre, indicator_of_mem hp1_mem, Pi.one_apply]
  rw [hmu0, mul_zero] at hstep
  exact one_ne_zero (nonpos_iff_eq_zero.mp (htv_ge.trans hstep))

/-! ### Zorn extraction of equal-radius Besicovitch subcovers -/

/-- On any metric space $(Y, d)$, for every subset $F \subseteq Y$ and radius $s > 0$, Zorn's
lemma extracts a subset $C \subseteq F$ of $s$-separated centers whose open $s$-balls cover $F$. -/
theorem exists_openEqualRadiusBesicovitch_subcover {Y : Type*} [MetricSpace Y] (F : Set Y)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : Set Y, C ⊆ F ∧ (C.Pairwise fun u v ↦ s ≤ dist u v) ∧
      F ⊆ ⋃ u ∈ C, Metric.ball u s := by
  let P : Set (Set Y) := {C | C ⊆ F ∧ C.Pairwise fun u v ↦ s ≤ dist u v}
  obtain ⟨C, hCmax⟩ := zorn_subset P fun K hKP hKchain ↦ by
    refine ⟨⋃₀ K, ⟨sUnion_subset fun D hD ↦ (hKP hD).1, ?_⟩, fun D hD ↦ subset_sUnion_of_mem hD⟩
    intro u ⟨Du, hDu, huD⟩ v ⟨Dv, hDv, hvD⟩ huv
    rcases hKchain.total hDu hDv with hsub | hsub
    · exact (hKP hDv).2 (hsub huD) hvD huv
    · exact (hKP hDu).2 huD (hsub hvD) huv
  have hCP : C ∈ P := hCmax.prop
  refine ⟨C, hCP.1, hCP.2, fun y hyF ↦ ?_⟩
  by_contra hycov
  have hfar : ∀ u ∈ C, s ≤ dist y u := by
    intro u huC
    by_contra hlt
    exact hycov (mem_iUnion₂.mpr ⟨u, huC, Metric.mem_ball.mpr (not_le.mp hlt)⟩)
  have hyC : y ∉ C := fun hy ↦ by
    have h0 := hfar y hy
    rw [dist_self] at h0
    linarith
  have hins : insert y C ∈ P := ⟨insert_subset hyF hCP.1, hCP.2.insert fun u hu _ ↦
    ⟨hfar u hu, by rw [dist_comm]; exact hfar u hu⟩⟩
  exact hyC (hCmax.le_of_ge hins (subset_insert y C) (mem_insert y C))

/-- Any $s$-separated center set $C \subseteq Y$ ($s > 0$) generates an open equal-radius
Besicovitch family $\{B^o(u, s) : u \in C\}$. -/
theorem isOpenEqualRadiusBesicovitchFamily_image_ball {Y : Type*} [MetricSpace Y] {C : Set Y}
    {s : ℝ} (hs : 0 < s) (hsep : C.Pairwise fun u v ↦ s ≤ dist u v) :
    IsOpenEqualRadiusBesicovitchFamily ((fun u ↦ Metric.ball u s) '' C) := by
  let 𝒞' : Set (Set Y) := (fun u ↦ Metric.ball u s) '' C
  choose c hcC hcB using fun B : 𝒞' ↦ B.2
  refine ⟨s, c, hs, fun B ↦ (hcB B).symm, fun B₁ B₂ hne ↦ ?_⟩
  have hcne : c B₁ ≠ c B₂ := fun hEq ↦
    hne (Subtype.ext (by rw [← hcB B₁, ← hcB B₂, hEq]))
  have hd : s ≤ dist (c B₁) (c B₂) := hsep (hcC B₁) (hcC B₂) hcne
  refine ⟨fun hmem₁ ↦ ?_, fun hmem₂ ↦ ?_⟩
  · rw [← hcB B₂, Metric.mem_ball] at hmem₁
    linarith
  · rw [← hcB B₁, Metric.mem_ball, dist_comm] at hmem₂
    linarith

/-- Given $F \subseteq Y$ and $s > 0$, the open-ball cover $\{B^o(y, s) : y \in F\}$ admits an
open equal-radius Besicovitch subfamily covering $F$. -/
theorem exists_openEqualRadiusBesicovitchFamily_subcover {Y : Type*} [MetricSpace Y] (F : Set Y)
    {s : ℝ} (hs : 0 < s) :
    ∃ 𝒞' : Set (Set Y), 𝒞' ⊆ (fun u ↦ Metric.ball u s) '' F ∧
      IsOpenEqualRadiusBesicovitchFamily 𝒞' ∧ F ⊆ ⋃₀ 𝒞' := by
  obtain ⟨C, hCF, hsep, hcov⟩ := exists_openEqualRadiusBesicovitch_subcover F hs
  refine ⟨(fun u ↦ Metric.ball u s) '' C, image_mono hCF,
    isOpenEqualRadiusBesicovitchFamily_image_ball hs hsep, ?_⟩
  rwa [sUnion_image]

/-- On any metric space $(Y, d)$, for every subset $F \subseteq Y$ and radius $s > 0$, Zorn's
lemma extracts a subset $C \subseteq F$ of strictly $s$-separated centers ($d(u, v) > s$) whose
closed $s$-balls cover $F$. -/
theorem exists_closedEqualRadiusBesicovitch_subcover {Y : Type*} [MetricSpace Y] (F : Set Y)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : Set Y, C ⊆ F ∧ (C.Pairwise fun u v ↦ s < dist u v) ∧
      F ⊆ ⋃ u ∈ C, Metric.closedBall u s := by
  let P : Set (Set Y) := {C | C ⊆ F ∧ C.Pairwise fun u v ↦ s < dist u v}
  obtain ⟨C, hCmax⟩ := zorn_subset P fun K hKP hKchain ↦ by
    refine ⟨⋃₀ K, ⟨sUnion_subset fun D hD ↦ (hKP hD).1, ?_⟩, fun D hD ↦ subset_sUnion_of_mem hD⟩
    intro u ⟨Du, hDu, huD⟩ v ⟨Dv, hDv, hvD⟩ huv
    rcases hKchain.total hDu hDv with hsub | hsub
    · exact (hKP hDv).2 (hsub huD) hvD huv
    · exact (hKP hDu).2 huD (hsub hvD) huv
  have hCP : C ∈ P := hCmax.prop
  refine ⟨C, hCP.1, hCP.2, fun y hyF ↦ ?_⟩
  by_contra hycov
  have hfar : ∀ u ∈ C, s < dist y u := by
    intro u huC
    by_contra hle
    exact hycov (mem_iUnion₂.mpr ⟨u, huC, Metric.mem_closedBall.mpr (not_lt.mp hle)⟩)
  have hyC : y ∉ C := fun hy ↦ by
    have h0 := hfar y hy
    rw [dist_self] at h0
    linarith
  have hins : insert y C ∈ P := ⟨insert_subset hyF hCP.1, hCP.2.insert fun u hu _ ↦
    ⟨hfar u hu, by rw [dist_comm]; exact hfar u hu⟩⟩
  exact hyC (hCmax.le_of_ge hins (subset_insert y C) (mem_insert y C))

/-- Any strictly $s$-separated center set $C \subseteq Y$ ($s > 0$) generates a closed
equal-radius Besicovitch family $\{B^{cl}(u, s) : u \in C\}$. -/
theorem isClosedEqualRadiusBesicovitchFamily_image_closedBall {Y : Type*} [MetricSpace Y]
    {C : Set Y} {s : ℝ} (hs : 0 < s) (hsep : C.Pairwise fun u v ↦ s < dist u v) :
    IsClosedEqualRadiusBesicovitchFamily ((fun u ↦ Metric.closedBall u s) '' C) := by
  let 𝒞' : Set (Set Y) := (fun u ↦ Metric.closedBall u s) '' C
  choose c hcC hcB using fun B : 𝒞' ↦ B.2
  refine ⟨s, c, hs, fun B ↦ (hcB B).symm, fun B₁ B₂ hne ↦ ?_⟩
  have hcne : c B₁ ≠ c B₂ := fun hEq ↦
    hne (Subtype.ext (by rw [← hcB B₁, ← hcB B₂, hEq]))
  have hd : s < dist (c B₁) (c B₂) := hsep (hcC B₁) (hcC B₂) hcne
  refine ⟨fun hmem₁ ↦ ?_, fun hmem₂ ↦ ?_⟩
  · rw [← hcB B₂, Metric.mem_closedBall] at hmem₁
    linarith
  · rw [← hcB B₁, Metric.mem_closedBall, dist_comm] at hmem₂
    linarith

/-- Given $F \subseteq Y$ and $s > 0$, the closed-ball cover $\{B^{cl}(y, s) : y \in F\}$ admits a
closed equal-radius Besicovitch subfamily covering $F$. -/
theorem exists_closedEqualRadiusBesicovitchFamily_subcover {Y : Type*} [MetricSpace Y] (F : Set Y)
    {s : ℝ} (hs : 0 < s) :
    ∃ 𝒞' : Set (Set Y), 𝒞' ⊆ (fun u ↦ Metric.closedBall u s) '' F ∧
      IsClosedEqualRadiusBesicovitchFamily 𝒞' ∧ F ⊆ ⋃₀ 𝒞' := by
  obtain ⟨C, hCF, hsep, hcov⟩ := exists_closedEqualRadiusBesicovitch_subcover F hs
  refine ⟨(fun u ↦ Metric.closedBall u s) '' C, image_mono hCF,
    isClosedEqualRadiusBesicovitchFamily_image_closedBall hs hsep, ?_⟩
  rwa [sUnion_image]

/-! ### Closed-set measure domination for adapted $\tau$-additive filters -/

private lemma exists_infDist_neighborhood_measure_lt {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μY : Measure Y) [IsFiniteMeasure μY]
    {F : Set Y} (hF : IsClosed F) (hFne : F.Nonempty) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (O : Set Y) (s : ℝ), IsOpen O ∧ 0 < s ∧ s ≤ r ∧
      (∀ u ∈ F, Metric.closedBall u s ⊆ O) ∧ μY O < μY F + ENNReal.ofReal η := by
  let Oseq : ℕ → Set Y := fun n ↦ {u : Y | Metric.infDist u F < 1 / ((n : ℝ) + 1)}
  have hOopen : ∀ n, IsOpen (Oseq n) := fun n ↦
    isOpen_lt (Metric.continuous_infDist_pt F) continuous_const
  have hOanti : Antitone Oseq := fun m n hmn u hu ↦ by
    simp only [Oseq, Set.mem_ofPred_eq] at hu ⊢
    refine hu.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hOinter : (⋂ n : ℕ, Oseq n) = F := by
    ext u
    simp only [mem_iInter, Oseq, Set.mem_ofPred_eq]
    refine ⟨fun hall ↦ (hF.mem_iff_infDist_zero hFne).mpr ?_, fun huF n ↦ ?_⟩
    · refine le_antisymm ?_ Metric.infDist_nonneg
      by_contra hpos
      have hdpos : 0 < Metric.infDist u F := lt_of_not_ge hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (Metric.infDist u F)⁻¹
      have hlt : 1 / ((n : ℝ) + 1) < Metric.infDist u F := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [(inv_lt_iff_one_lt_mul₀ hdpos).mp hn]
      exact not_lt_of_ge hlt.le (hall n)
    · rw [Metric.infDist_zero_of_mem huF]
      positivity
  have hiInf : (⨅ n : ℕ, μY (Oseq n)) < μY F + ENNReal.ofReal η := by
    rw [← hOanti.measure_iInter (fun n ↦ (hOopen n).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μY _⟩, hOinter]
    exact ENNReal.lt_add_right (measure_ne_top μY F) (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨N₁, hN₁⟩ := iInf_lt_iff.mp hiInf
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt r⁻¹
  let N : ℕ := max N₁ N₂
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  have hδle_r : δ ≤ r := by
    have hrN : r⁻¹ < (N : ℝ) + 1 :=
      hN₂.trans_le (by exact_mod_cast le_add_of_le_left (le_max_right N₁ N₂))
    dsimp only [δ]
    rw [one_div]
    exact ((inv_lt_comm₀ hr (by positivity)).mp hrN).le
  refine ⟨Oseq N, δ / 2, hOopen N, half_pos hδpos, (half_le_self hδpos.le).trans hδle_r, ?_,
    (measure_mono (hOanti (le_max_left N₁ N₂))).trans_lt hN₁⟩
  intro u huF z hz
  simp only [Oseq, Set.mem_ofPred_eq]
  exact (Metric.infDist_le_dist_of_mem huF).trans_lt
    ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδpos))

private lemma finset_sum_tv_le_mul_measure {Y : Type*} [MeasurableSpace Y]
    (σ μY : Measure Y) {C O : Set Y} {B : Y → Set Y} {E M : ℝ} (hE0 : 0 ≤ E)
    (hOmeas : MeasurableSet O) (hBmeas : ∀ u : ↥C, MeasurableSet (B u.1))
    (hBO : ∀ u : ↥C, B u.1 ⊆ O) (hadapt : ∀ u : ↥C, σ (B u.1) ≤ ENNReal.ofReal M * μY (B u.1))
    (hBinj : Set.InjOn B C)
    (hmult : ∀ z : Y, ∑' V : ↥(B '' C), V.1.indicator (1 : Y → ℝ≥0∞) z ≤ ENNReal.ofReal E)
    (s₀ : Finset ↥C) :
    ∑ u ∈ s₀, σ (B u.1) ≤ ENNReal.ofReal (E * M) * μY O := by
  classical
  let emb : ↥C ↪ ↥(B '' C) :=
    ⟨fun u ↦ ⟨B u.1, mem_image_of_mem B u.2⟩,
      fun u v huv ↦ Subtype.ext (hBinj u.2 v.2 (congrArg Subtype.val huv))⟩
  have hpt : ∀ z : Y, ∑ u ∈ s₀, (B u.1).indicator (1 : Y → ℝ≥0∞) z ≤
      O.indicator (fun _ ↦ ENNReal.ofReal E) z := by
    intro z
    by_cases hzO : z ∈ O
    · rw [indicator_of_mem hzO]
      calc
        ∑ u ∈ s₀, (B u.1).indicator (1 : Y → ℝ≥0∞) z
          = ∑ V ∈ s₀.map emb, V.1.indicator (1 : Y → ℝ≥0∞) z :=
            (Finset.sum_map s₀ emb (fun V : ↥(B '' C) ↦ V.1.indicator (1 : Y → ℝ≥0∞) z)).symm
        _ ≤ ∑' V : ↥(B '' C), V.1.indicator (1 : Y → ℝ≥0∞) z := sum_le_tsum (s₀.map emb)
        _ ≤ ENNReal.ofReal E := hmult z
    · have h0 : ∀ u ∈ s₀, (B u.1).indicator (1 : Y → ℝ≥0∞) z = 0 := fun u _ ↦
        indicator_of_notMem (fun hzB ↦ hzO (hBO u hzB)) _
      simp [hzO, Finset.sum_eq_zero h0]
  have hle_lint : ∫⁻ z, (∑ u ∈ s₀, (B u.1).indicator (1 : Y → ℝ≥0∞) z) ∂μY ≤
      ∫⁻ z, O.indicator (fun _ ↦ ENNReal.ofReal E) z ∂μY := lintegral_mono hpt
  calc
    ∑ u ∈ s₀, σ (B u.1)
      ≤ ∑ u ∈ s₀, ENNReal.ofReal M * μY (B u.1) := Finset.sum_le_sum fun u _ ↦ hadapt u
    _ = ENNReal.ofReal M * ∑ u ∈ s₀, μY (B u.1) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal M * ∑ u ∈ s₀, ∫⁻ z, (B u.1).indicator (1 : Y → ℝ≥0∞) z ∂μY := by
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦ (lintegral_indicator_one (hBmeas u)).symm
    _ = ENNReal.ofReal M * ∫⁻ z, (∑ u ∈ s₀, (B u.1).indicator (1 : Y → ℝ≥0∞) z) ∂μY := by
        rw [← lintegral_finsetSum s₀ fun u _ ↦ measurable_one.indicator (hBmeas u)]
    _ ≤ ENNReal.ofReal M * ∫⁻ z, O.indicator (fun _ ↦ ENNReal.ofReal E) z ∂μY := by gcongr
    _ = ENNReal.ofReal M * (ENNReal.ofReal E * μY O) := by
        rw [lintegral_indicator hOmeas, setLIntegral_const]
    _ = ENNReal.ofReal (E * M) * μY O := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal M) (ENNReal.ofReal E), ← ENNReal.ofReal_mul hE0]

private lemma real_strict_bound_of_ennreal {a b : ℝ≥0∞} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hlt : a < ENNReal.ofReal K * b + ENNReal.ofReal ε) :
    a.toReal < K * b.toReal + ε := by
  have hrhs : ENNReal.ofReal K * b + ENNReal.ofReal ε = ENNReal.ofReal (K * b.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    rw [← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_add (mul_nonneg hK ENNReal.toReal_nonneg) hε.le]
  have hpos : 0 < K * b.toReal + ε :=
    add_pos_of_nonneg_of_pos (mul_nonneg hK ENNReal.toReal_nonneg) hε
  rw [← ENNReal.ofReal_toReal ha, hrhs, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
  exact hlt

/-- For an open-ball filter $\{\mu_{x, r}\}_{x \in X}$ ($r > 0$) of $\tau$-additive signed measures
adapted to a metric measure $\mu$ with constant $M$, if $(X, d)$ has the equal-radius Besicovitch
intersection property with constant $E$, then for every $x \in X$, $\varepsilon > 0$, and
relatively closed subset $F \subseteq B^o(x, r)$,
$|\mu_{x, r}|(F) < E M \mu(F) + \varepsilon$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem IsOpenAdaptedFilter.totalVariation_lt_of_isClosed {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) {ε : ℝ} (hε : 0 < ε)
    {F : Set ↥(Metric.ball x r)} (hF : IsClosed F) :
    (ν x).totalVariation F <
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.ball x r) → X) '' F) +
        ENNReal.ofReal ε := by
  have _ : BorelSpace X := hμ.borelSpace
  let Y := ↥(Metric.ball x r)
  let μx : Measure Y := μ.comap Subtype.val
  have hball_meas : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  have hμx_apply : ∀ S : Set Y, μx S = μ ((Subtype.val : Y → X) '' S) :=
    (MeasurableEmbedding.subtype_coe hball_meas).comap_apply μ
  have hμx_fin : IsFiniteMeasure μx := ⟨by
    rw [hμx_apply, image_univ, Subtype.range_coe]
    exact isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r⟩
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [hε_pos]
  rcases eq_or_lt_of_le hadapt.1 with rfl | hMpos
  · have huniv0 : (ν x).totalVariation (Set.univ : Set Y) = 0 := by
      have h0 := hadapt.2 x x r hr le_rfl
      have hpre : (Subtype.val : Y → X) ⁻¹' Metric.ball x r = Set.univ := by ext y; simp
      rw [hpre, ENNReal.ofReal_zero, zero_mul] at h0
      exact nonpos_iff_eq_zero.mp h0
    have hF0 : (ν x).totalVariation F = 0 :=
      measure_mono_null (subset_univ F) huniv0
    rw [hF0]
    exact hε_pos.trans_le le_add_self
  have _ : Nonempty X := ⟨x⟩
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one hE.one_le
  have hEMpos : 0 < E * M := mul_pos hEpos hMpos
  obtain ⟨O, s, hOopen, hs, hsr, hsubO, hμO⟩ := exists_infDist_neighborhood_measure_lt μx hF hFne
    hr (div_pos hε (mul_pos two_pos hEMpos))
  obtain ⟨C, hCF, hsep, hcov⟩ := exists_openEqualRadiusBesicovitch_subcover F hs
  have hBinj : Set.InjOn (fun u : Y ↦ Metric.ball u s) C := fun u hu v hv hEq ↦ by
    by_contra huv
    have hu_in : u ∈ Metric.ball v s := by
      change u ∈ (fun w : Y ↦ Metric.ball w s) v
      rw [← hEq]
      exact Metric.mem_ball_self hs
    exact not_lt_of_ge (hsep hu hv huv) (Metric.mem_ball.mp hu_in)
  have hEY : HasEqualRadiusBesicovitch Y E := hE.subtype (Metric.ball x r)
  have h𝒞' : IsOpenEqualRadiusBesicovitchFamily ((fun u : Y ↦ Metric.ball u s) '' C) :=
    isOpenEqualRadiusBesicovitchFamily_image_ball hs hsep
  have hadaptY : ∀ u : ↥C, (ν x).totalVariation (Metric.ball u.1 s) ≤
      ENNReal.ofReal M * μx (Metric.ball u.1 s) := by
    intro u
    have hball_eq : (Metric.ball u.1 s : Set Y) =
        (Subtype.val : Y → X) ⁻¹' Metric.ball u.1.1 s := by ext z; rfl
    rw [hball_eq, hμx_apply, image_preimage_eq_inter_range, Subtype.range_coe]
    exact hadapt.2 x u.1.1 s hs hsr
  have hcov' : F ⊆ ⋃ u : ↥C, Metric.ball u.1 s := fun z hz ↦ by
    rcases mem_iUnion₂.mp (hcov hz) with ⟨u, huC, hzu⟩
    exact mem_iUnion.mpr ⟨⟨u, huC⟩, hzu⟩
  have htv_le : (ν x).totalVariation F ≤ ENNReal.ofReal (E * M) * μx O := by
    calc
      (ν x).totalVariation F
        ≤ (ν x).totalVariation (⋃ u : ↥C, Metric.ball u.1 s) := measure_mono hcov'
      _ = ⨆ s₀ : Finset ↥C, (ν x).totalVariation (⋃ u ∈ s₀, Metric.ball u.1 s) :=
          (hν x).measure_iUnion (fun u : ↥C ↦ Metric.ball u.1 s) (fun _ ↦ Metric.isOpen_ball)
      _ ≤ ⨆ s₀ : Finset ↥C, ∑ u ∈ s₀, (ν x).totalVariation (Metric.ball u.1 s) :=
          iSup_mono fun s₀ ↦ measure_biUnion_finset_le s₀ _
      _ ≤ ENNReal.ofReal (E * M) * μx O := iSup_le fun s₀ ↦
          finset_sum_tv_le_mul_measure (ν x).totalVariation μx hE.1 hOopen.measurableSet
            (fun _ ↦ Metric.isOpen_ball.measurableSet)
            (fun u ↦ Metric.ball_subset_closedBall.trans (hsubO u.1 (hCF u.2)))
            hadaptY hBinj (hEY.tsum_open_le h𝒞') s₀
  rw [← hμx_apply F]
  have herr : ENNReal.ofReal (E * M) * ENNReal.ofReal (ε / (2 * (E * M))) =
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul hEMpos.le]
    congr 1
    field_simp [hEMpos.ne']
  have hμO_le : μx O ≤ μx F + ENNReal.ofReal (ε / (2 * (E * M))) := hμO.le
  calc
    (ν x).totalVariation F
      ≤ ENNReal.ofReal (E * M) * μx O := htv_le
    _ ≤ ENNReal.ofReal (E * M) * (μx F + ENNReal.ofReal (ε / (2 * (E * M)))) := by gcongr
    _ = ENNReal.ofReal (E * M) * μx F + ENNReal.ofReal (ε / 2) := by rw [mul_add, herr]
    _ < ENNReal.ofReal (E * M) * μx F + ENNReal.ofReal ε :=
        ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μx F))
          (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))

/-- Real-valued strict closed-set bound $|\mu_{x, r}|(F) < E M \mu(F) + \varepsilon$ for an
open-ball adapted $\tau$-additive filter. -/
theorem IsOpenAdaptedFilter.totalVariationReal_lt_of_isClosed {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) {ε : ℝ} (hε : 0 < ε)
    {F : Set ↥(Metric.ball x r)} (hF : IsClosed F) :
    (ν x).totalVariation.real F <
      E * M * μ.real ((Subtype.val : ↥(Metric.ball x r) → X) '' F) + ε := by
  have _ : BorelSpace X := hμ.borelSpace
  have hfin : μ ((Subtype.val : ↥(Metric.ball x r) → X) '' F) ≠ ∞ :=
    ((measure_mono (Subtype.coe_image_subset _ F)).trans_lt
      (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)).ne
  exact real_strict_bound_of_ennreal (mul_nonneg hE.1 hadapt.1) hε (measure_ne_top _ F) hfin
    (hadapt.totalVariation_lt_of_isClosed hμ hE hr hν x hε hF)

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.totalVariation_lt_of_isClosed`: for every
relatively closed subset $F \subseteq B^{cl}(x, r)$ and $\varepsilon > 0$,
$|\mu_{x, r}|(F) < E M \mu(F) + \varepsilon$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem IsClosedAdaptedFilter.totalVariation_lt_of_isClosed {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X)
    {ε : ℝ} (hε : 0 < ε) {F : Set ↥(Metric.closedBall x r)} (hF : IsClosed F) :
    (ν x).totalVariation F <
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' F) +
        ENNReal.ofReal ε := by
  have _ : BorelSpace X := hμ.borelSpace
  let Y := ↥(Metric.closedBall x r)
  let σ : Measure Y := (ν x).totalVariation
  let μx : Measure Y := μ.comap Subtype.val
  have hball_meas : MeasurableSet (Metric.closedBall x r) :=
    Metric.isClosed_closedBall.measurableSet
  have hμx_apply : ∀ S : Set Y, μx S = μ ((Subtype.val : Y → X) '' S) :=
    (MeasurableEmbedding.subtype_coe hball_meas).comap_apply μ
  have hμx_fin : IsFiniteMeasure μx := ⟨by
    rw [hμx_apply, image_univ, Subtype.range_coe]
    exact isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r⟩
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  let F₀ : Set Y := F ∩ σ.support
  have hF₀_closed : IsClosed F₀ := hF.inter Measure.isClosed_support
  have hσF_le : σ F ≤ σ F₀ := by
    classical
    have hcovF : F ⊆ F₀ ∪ (σ.support)ᶜ := fun y hy ↦
      if hys : y ∈ σ.support then Or.inl ⟨hy, hys⟩ else Or.inr hys
    calc
      σ F ≤ σ (F₀ ∪ (σ.support)ᶜ) := measure_mono hcovF
      _ ≤ σ F₀ + σ (σ.support)ᶜ := measure_union_le _ _
      _ = σ F₀ := by rw [(hν x).hasFullSupport, add_zero]
  rcases F₀.eq_empty_or_nonempty with hF₀emp | hF₀ne
  · have hσF0 : σ F = 0 := nonpos_iff_eq_zero.mp (by simpa [hF₀emp] using hσF_le)
    change σ F < _
    rw [hσF0]
    exact hε_pos.trans_le le_add_self
  rcases eq_or_lt_of_le hadapt.1 with rfl | hMpos
  · have huniv0 : σ Set.univ = 0 := by
      have h0 := hadapt.2 x x r hr le_rfl
      have hpre : (Subtype.val : Y → X) ⁻¹' Metric.closedBall x r = Set.univ := by
        ext y; simp
      rw [hpre, ENNReal.ofReal_zero, zero_mul] at h0
      exact nonpos_iff_eq_zero.mp h0
    have hσF0 : σ F = 0 := measure_mono_null (subset_univ F) huniv0
    change σ F < _
    rw [hσF0]
    exact hε_pos.trans_le le_add_self
  have _ : Nonempty X := ⟨x⟩
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one hE.one_le
  have hEMpos : 0 < E * M := mul_pos hEpos hMpos
  obtain ⟨O, s, hOopen, hs, hsr, hsubO, hμO⟩ := exists_infDist_neighborhood_measure_lt μx
    hF₀_closed hF₀ne hr (div_pos hε (mul_pos two_pos hEMpos))
  obtain ⟨C, hCF₀, hsep, hcov⟩ := exists_closedEqualRadiusBesicovitch_subcover F₀ hs
  have _ : SeparableSpace ↥σ.support :=
    separableSpace_support_of_isBoundedFiniteMeasure (IsBoundedFiniteMeasure.of_isFiniteMeasure σ)
  have hCcnt : C.Countable := by
    let Bsupp : Y → Set ↥σ.support :=
      fun u ↦ (Subtype.val : ↥σ.support → Y) ⁻¹' Metric.ball u (s / 2)
    have hdisj : C.PairwiseDisjoint Bsupp := fun u hu v hv huv ↦
      (Metric.ball_disjoint_ball (by linarith [hsep hu hv huv])).preimage Subtype.val
    refine hdisj.countable_of_isOpen
      (fun _ _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val) (fun u hu ↦ ?_)
    exact ⟨⟨u, (hCF₀ hu).2⟩, Metric.mem_ball_self (half_pos hs)⟩
  have _ : Countable ↥C := hCcnt.to_subtype
  have hBinj : Set.InjOn (fun u : Y ↦ Metric.closedBall u s) C := fun u hu v hv hEq ↦ by
    by_contra huv
    have hu_in : u ∈ Metric.closedBall v s := by
      change u ∈ (fun w : Y ↦ Metric.closedBall w s) v
      rw [← hEq]
      exact Metric.mem_closedBall_self hs.le
    exact not_le_of_gt (hsep hu hv huv) (Metric.mem_closedBall.mp hu_in)
  have hEY : HasEqualRadiusBesicovitch Y E := hE.subtype (Metric.closedBall x r)
  have h𝒞' : IsClosedEqualRadiusBesicovitchFamily ((fun u : Y ↦ Metric.closedBall u s) '' C) :=
    isClosedEqualRadiusBesicovitchFamily_image_closedBall hs hsep
  have hadaptY : ∀ u : ↥C, σ (Metric.closedBall u.1 s) ≤
      ENNReal.ofReal M * μx (Metric.closedBall u.1 s) := by
    intro u
    have hball_eq : (Metric.closedBall u.1 s : Set Y) =
        (Subtype.val : Y → X) ⁻¹' Metric.closedBall u.1.1 s := by ext z; rfl
    rw [hball_eq, hμx_apply, image_preimage_eq_inter_range, Subtype.range_coe]
    exact hadapt.2 x u.1.1 s hs hsr
  have hcov' : F₀ ⊆ ⋃ u : ↥C, Metric.closedBall u.1 s := fun z hz ↦ by
    rcases mem_iUnion₂.mp (hcov hz) with ⟨u, huC, hzu⟩
    exact mem_iUnion.mpr ⟨⟨u, huC⟩, hzu⟩
  have htv_le : σ F ≤ ENNReal.ofReal (E * M) * μx O := by
    calc
      σ F ≤ σ F₀ := hσF_le
      _ ≤ σ (⋃ u : ↥C, Metric.closedBall u.1 s) := measure_mono hcov'
      _ ≤ ∑' u : ↥C, σ (Metric.closedBall u.1 s) := measure_iUnion_le _
      _ = ⨆ s₀ : Finset ↥C, ∑ u ∈ s₀, σ (Metric.closedBall u.1 s) := tsum_eq_iSup_sum
      _ ≤ ENNReal.ofReal (E * M) * μx O := iSup_le fun s₀ ↦
          finset_sum_tv_le_mul_measure σ μx hE.1 hOopen.measurableSet
            (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
            (fun u ↦ hsubO u.1 (hCF₀ u.2)) hadaptY hBinj (hEY.tsum_closed_le h𝒞') s₀
  rw [← hμx_apply F]
  have herr : ENNReal.ofReal (E * M) * ENNReal.ofReal (ε / (2 * (E * M))) =
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul hEMpos.le]
    congr 1
    field_simp [hEMpos.ne']
  have hμO_le : μx O ≤ μx F₀ + ENNReal.ofReal (ε / (2 * (E * M))) := hμO.le
  have hμF₀_le : μx F₀ ≤ μx F := measure_mono inter_subset_left
  calc
    σ F ≤ ENNReal.ofReal (E * M) * μx O := htv_le
    _ ≤ ENNReal.ofReal (E * M) * (μx F₀ + ENNReal.ofReal (ε / (2 * (E * M)))) := by gcongr
    _ ≤ ENNReal.ofReal (E * M) * (μx F + ENNReal.ofReal (ε / (2 * (E * M)))) := by gcongr
    _ = ENNReal.ofReal (E * M) * μx F + ENNReal.ofReal (ε / 2) := by rw [mul_add, herr]
    _ < ENNReal.ofReal (E * M) * μx F + ENNReal.ofReal ε :=
        ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μx F))
          (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))

/-- Real-valued strict closed-set bound $|\mu_{x, r}|(F) < E M \mu(F) + \varepsilon$ for a
closed-ball adapted $\tau$-additive filter. -/
theorem IsClosedAdaptedFilter.totalVariationReal_lt_of_isClosed {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X)
    {ε : ℝ} (hε : 0 < ε) {F : Set ↥(Metric.closedBall x r)} (hF : IsClosed F) :
    (ν x).totalVariation.real F <
      E * M * μ.real ((Subtype.val : ↥(Metric.closedBall x r) → X) '' F) + ε := by
  have _ : BorelSpace X := hμ.borelSpace
  have hfin : μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' F) ≠ ∞ :=
    ((measure_mono (Subtype.coe_image_subset _ F)).trans_lt
      (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)).ne
  exact real_strict_bound_of_ennreal (mul_nonneg hE.1 hadapt.1) hε (measure_ne_top _ F) hfin
    (hadapt.totalVariation_lt_of_isClosed hμ hE hr hν x hε hF)

/-! ### Inner regularity by closed sets, measurable domination, and absolute continuity -/

/-- Every finite Borel measure $\sigma$ on a metric space $Y$ is inner regular on all Borel sets
with respect to closed subsets: $\sigma(S) = \sup\{\sigma(F) : F \subseteq S,\; F \text{ closed}\}$
for every measurable set $S \subseteq Y$. -/
theorem measure_eq_iSup_isClosed_of_isFiniteMeasure {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (σ : Measure Y) [IsFiniteMeasure σ] {S : Set Y}
    (hS : MeasurableSet S) :
    σ S = ⨆ (F : Set Y) (_ : F ⊆ S) (_ : IsClosed F), σ F :=
  hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top σ S)

/-- For an open-ball adapted $\tau$-additive filter on a metric measure space with equal-radius
Besicovitch constant $E$, $|\mu_{x, r}|(S) \le E M \mu(S)$ holds for every Borel subset
$S \subseteq B^o(x, r)$. -/
theorem IsOpenAdaptedFilter.totalVariation_le_mul_measure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) {S : Set ↥(Metric.ball x r)}
    (hS : MeasurableSet S) :
    (ν x).totalVariation S ≤
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.ball x r) → X) '' S) := by
  have _ : BorelSpace X := hμ.borelSpace
  rw [measure_eq_iSup_isClosed_of_isFiniteMeasure (ν x).totalVariation hS]
  refine iSup₂_le fun F hFS ↦ iSup_le fun hF ↦ ?_
  have hclosed : (ν x).totalVariation F ≤
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.ball x r) → X) '' F) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt := hadapt.totalVariation_lt_of_isClosed hμ hE hr hν x (ε := (ε : ℝ))
      (NNReal.coe_pos.mpr hε) hF
    rw [ENNReal.ofReal_coe_nnreal] at hlt
    exact hlt.le
  have hmono : μ ((Subtype.val : ↥(Metric.ball x r) → X) '' F) ≤
      μ ((Subtype.val : ↥(Metric.ball x r) → X) '' S) := measure_mono (image_mono hFS)
  exact hclosed.trans (by gcongr)

/-- Real-valued measurable-set bound $|\mu_{x, r}|(S) \le E M \mu(S)$ for an open-ball adapted
$\tau$-additive filter. -/
theorem IsOpenAdaptedFilter.totalVariationReal_le_mul_measureReal {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) {S : Set ↥(Metric.ball x r)}
    (hS : MeasurableSet S) :
    (ν x).totalVariation.real S ≤
      E * M * μ.real ((Subtype.val : ↥(Metric.ball x r) → X) '' S) := by
  have _ : BorelSpace X := hμ.borelSpace
  have hfin : μ ((Subtype.val : ↥(Metric.ball x r) → X) '' S) ≠ ∞ :=
    ((measure_mono (Subtype.coe_image_subset _ S)).trans_lt
      (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)).ne
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hadapt.totalVariation_le_mul_measure hμ hE hr hν x hS)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hE.1 hadapt.1)] at hle

/-- Absolute continuity $|\mu_{x, r}| \ll \mu|_{B^o(x, r)}$ for an open-ball adapted $\tau$-additive
filter on a metric measure space with the equal-radius Besicovitch intersection property. -/
theorem IsOpenAdaptedFilter.absolutelyContinuous_totalVariation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) :
    Measure.AbsolutelyContinuous (ν x).totalVariation
      (μ.comap (Subtype.val : ↥(Metric.ball x r) → X)) := by
  have _ : BorelSpace X := hμ.borelSpace
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [(MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).comap_apply] at h0
  have hle := hadapt.totalVariation_le_mul_measure hμ hE hr hν x hS
  rw [h0, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.totalVariation_le_mul_measure`: for every Borel
subset $S \subseteq B^{cl}(x, r)$, $|\mu_{x, r}|(S) \le E M \mu(S)$. -/
theorem IsClosedAdaptedFilter.totalVariation_le_mul_measure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X)
    {S : Set ↥(Metric.closedBall x r)} (hS : MeasurableSet S) :
    (ν x).totalVariation S ≤
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' S) := by
  have _ : BorelSpace X := hμ.borelSpace
  rw [measure_eq_iSup_isClosed_of_isFiniteMeasure (ν x).totalVariation hS]
  refine iSup₂_le fun F hFS ↦ iSup_le fun hF ↦ ?_
  have hclosed : (ν x).totalVariation F ≤
      ENNReal.ofReal (E * M) * μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' F) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt := hadapt.totalVariation_lt_of_isClosed hμ hE hr hν x (ε := (ε : ℝ))
      (NNReal.coe_pos.mpr hε) hF
    rw [ENNReal.ofReal_coe_nnreal] at hlt
    exact hlt.le
  have hmono : μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' F) ≤
      μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' S) := measure_mono (image_mono hFS)
  exact hclosed.trans (by gcongr)

/-- Real-valued measurable-set bound $|\mu_{x, r}|(S) \le E M \mu(S)$ for a closed-ball adapted
$\tau$-additive filter. -/
theorem IsClosedAdaptedFilter.totalVariationReal_le_mul_measureReal {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X)
    {S : Set ↥(Metric.closedBall x r)} (hS : MeasurableSet S) :
    (ν x).totalVariation.real S ≤
      E * M * μ.real ((Subtype.val : ↥(Metric.closedBall x r) → X) '' S) := by
  have _ : BorelSpace X := hμ.borelSpace
  have hfin : μ ((Subtype.val : ↥(Metric.closedBall x r) → X) '' S) ≠ ∞ :=
    ((measure_mono (Subtype.coe_image_subset _ S)).trans_lt
      (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)).ne
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hadapt.totalVariation_le_mul_measure hμ hE hr hν x hS)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hE.1 hadapt.1)] at hle

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.absolutelyContinuous_totalVariation`:
$|\mu_{x, r}| \ll \mu|_{B^{cl}(x, r)}$ for every $x \in X$. -/
theorem IsClosedAdaptedFilter.absolutelyContinuous_totalVariation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X) :
    Measure.AbsolutelyContinuous (ν x).totalVariation
      (μ.comap (Subtype.val : ↥(Metric.closedBall x r) → X)) := by
  have _ : BorelSpace X := hμ.borelSpace
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply] at h0
  have hle := hadapt.totalVariation_le_mul_measure hμ hE hr hν x hS
  rw [h0, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### Vitali non-measurable adapted filter witness on $[0, 1]$ -/

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ as a metric subspace. -/
abbrev vitaliSpace : Type := ↥(Set.Icc (0 : ℝ) 1)

/-- Restricted Lebesgue measure on $[0, 1]$, defined as `volume.comap Subtype.val` on
`vitaliSpace`. -/
noncomputable def vitaliMeasure : Measure vitaliSpace :=
  volume.comap Subtype.val

/-- Explicit unfolding of `vitaliMeasure`. -/
theorem vitaliMeasure_def : vitaliMeasure = volume.comap Subtype.val := rfl

/-- Set evaluation formula for `vitaliMeasure`. -/
@[simp, grind =]
theorem vitaliMeasure_apply (s : Set vitaliSpace) :
    vitaliMeasure s = volume ((Subtype.val : vitaliSpace → ℝ) '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

/-- Total mass of `vitaliMeasure` on $[0, 1]$ equals $1$. -/
theorem vitaliMeasure_univ : vitaliMeasure Set.univ = 1 := by
  rw [vitaliMeasure_apply, image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- `vitaliMeasure` is a probability measure on `vitaliSpace`. -/
instance isProbabilityMeasure_vitaliMeasure : IsProbabilityMeasure vitaliMeasure :=
  ⟨vitaliMeasure_univ⟩

/-- `(vitaliSpace, d, vitaliMeasure)` is a metric measure space. -/
theorem isMetricMeasure_vitaliMeasure : IsMetricMeasure vitaliMeasure :=
  IsMetricMeasure.of_isFiniteMeasure_of_separableSpace vitaliMeasure

/-- `vitaliSpace` satisfies the equal-radius Besicovitch intersection property with constant $2$. -/
theorem hasEqualRadiusBesicovitch_vitaliSpace : HasEqualRadiusBesicovitch vitaliSpace 2 :=
  hasEqualRadiusBesicovitch_real.subtype (Set.Icc (0 : ℝ) 1)

/-- Every open ball of radius $2$ in `vitaliSpace` equals the whole space $[0, 1]$. -/
@[simp, grind =]
theorem ball_vitaliSpace_two (x : vitaliSpace) : Metric.ball x 2 = Set.univ := by
  ext y
  simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, mem_univ, iff_true]
  exact abs_lt.mpr ⟨by linarith [x.2.1, x.2.2, y.2.1, y.2.2],
    by linarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩

/-- Every closed ball of radius $2$ in `vitaliSpace` equals the whole space $[0, 1]$. -/
@[simp, grind =]
theorem closedBall_vitaliSpace_two (x : vitaliSpace) : Metric.closedBall x 2 = Set.univ :=
  univ_subset_iff.mp ((ball_vitaliSpace_two x).symm.subset.trans Metric.ball_subset_closedBall)

/-- Bounded Vitali transversal in $[0, 1)$ formed by the fractional parts of coset representatives
of `TauCeti.vitaliRel`. -/
noncomputable def vitaliTransversal : Set ℝ :=
  Set.range fun c : Quotient TauCeti.vitaliRel ↦ Int.fract (Quotient.out c)

/-- Explicit unfolding of `vitaliTransversal`. -/
theorem vitaliTransversal_def :
    vitaliTransversal =
      Set.range fun c : Quotient TauCeti.vitaliRel ↦ Int.fract (Quotient.out c) := rfl

/-- Membership characterization for `vitaliTransversal`. -/
@[simp, grind =]
theorem mem_vitaliTransversal_iff {t : ℝ} :
    t ∈ vitaliTransversal ↔
      ∃ c : Quotient TauCeti.vitaliRel, Int.fract (Quotient.out c) = t := Iff.rfl

/-- `vitaliTransversal` is contained in $[0, 1)$. -/
theorem vitaliTransversal_subset_Ico : vitaliTransversal ⊆ Set.Ico 0 1 := by
  rintro _ ⟨c, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `vitaliTransversal` is contained in $[0, 1]$. -/
theorem vitaliTransversal_subset_Icc : vitaliTransversal ⊆ Set.Icc 0 1 :=
  vitaliTransversal_subset_Ico.trans Set.Ico_subset_Icc_self

private lemma mk_fract_out_vitaliRel (c : Quotient TauCeti.vitaliRel) :
    Quotient.mk TauCeti.vitaliRel (Int.fract (Quotient.out c)) = c := by
  have hrel : TauCeti.vitaliRel (Int.fract (Quotient.out c)) (Quotient.out c) :=
    TauCeti.vitaliRel_iff.mpr ⟨⌊Quotient.out c⌋, by
      push_cast; linarith [Int.self_sub_fract (Quotient.out c)]⟩
  exact (Quotient.sound hrel).trans (Quotient.out_eq c)

private lemma eq_of_mem_vitaliTransversal_sub_rat {x y : ℝ} (hx : x ∈ vitaliTransversal)
    (hy : y ∈ vitaliTransversal) {q : ℚ} (hq : x - y = q) : x = y := by
  rcases hx with ⟨c₁, rfl⟩
  rcases hy with ⟨c₂, rfl⟩
  have hrel : TauCeti.vitaliRel (Int.fract (Quotient.out c₁)) (Int.fract (Quotient.out c₂)) :=
    TauCeti.vitaliRel_iff.mpr ⟨-q, by push_cast; linarith⟩
  have hc : c₁ = c₂ := by
    rw [← mk_fract_out_vitaliRel c₁, ← mk_fract_out_vitaliRel c₂]
    exact Quotient.sound hrel
  rw [hc]

private lemma iUnion_rat_add_vitaliTransversal :
    (⋃ q : ℚ, (· + (q : ℝ)) '' vitaliTransversal) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  let c := Quotient.mk TauCeti.vitaliRel x
  have hmk : Quotient.mk TauCeti.vitaliRel (Int.fract (Quotient.out c)) =
      Quotient.mk TauCeti.vitaliRel x := mk_fract_out_vitaliRel c
  obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp (Quotient.exact hmk)
  exact ⟨q, Int.fract (Quotient.out c), ⟨c, rfl⟩, by linarith⟩

/-- `vitaliTransversal` is not Lebesgue null-measurable on $\mathbb{R}$. -/
theorem not_nullMeasurableSet_vitaliTransversal : ¬ NullMeasurableSet vitaliTransversal volume := by
  intro hVm
  have hVpos : 0 < volume vitaliTransversal := by
    rw [pos_iff_ne_zero]
    intro hV0
    have huniv0 : volume (Set.univ : Set ℝ) = 0 := by
      rw [← iUnion_rat_add_vitaliTransversal, measure_iUnion_null_iff]
      intro q
      rw [Set.image_add_right, measure_preimage_add_right, hV0]
    have h1 : volume (Set.Icc (0 : ℝ) 1) ≤ volume (Set.univ : Set ℝ) :=
      measure_mono (subset_univ _)
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, huniv0] at h1
    exact one_ne_zero (nonpos_iff_eq_zero.mp h1)
  let qSeq : ℕ → ℚ := fun k ↦ 1 / ((k : ℚ) + 1)
  have hq_inj : Function.Injective qSeq := fun k₁ k₂ hk ↦ by
    have hp₁ : ((k₁ : ℚ) + 1) ≠ 0 := by positivity
    have hp₂ : ((k₂ : ℚ) + 1) ≠ 0 := by positivity
    have heq : (k₁ : ℚ) + 1 = (k₂ : ℚ) + 1 := by simpa [qSeq, div_eq_div_iff hp₁ hp₂] using hk
    exact Nat.cast_injective (add_right_cancel heq)
  let S : ℕ → Set ℝ := fun k ↦ (· + (qSeq k : ℝ)) '' vitaliTransversal
  have hS_disj : Pairwise (Function.onFun (AEDisjoint volume) S) := fun k₁ k₂ hne ↦ by
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyEq⟩
    have hxy : x - y = ((qSeq k₂ - qSeq k₁ : ℚ) : ℝ) := by push_cast; linarith
    cases eq_of_mem_vitaliTransversal_sub_rat hx hy hxy
    exact hne (hq_inj (Rat.cast_injective (add_left_cancel hyEq.symm)))
  have hS_meas : ∀ k : ℕ, NullMeasurableSet (S k) volume := fun k ↦ by
    dsimp [S]
    rw [Set.image_add_right]
    exact hVm.preimage (quasiMeasurePreserving_add_right volume (-(qSeq k : ℝ)))
  have hS_sub : (⋃ k : ℕ, S k) ⊆ Set.Icc (0 : ℝ) 2 := by
    rintro _ ⟨_, ⟨k, rfl⟩, x, hxV, rfl⟩
    obtain ⟨hx0, hx1⟩ := vitaliTransversal_subset_Icc hxV
    have hk0 : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
    have hq0 : (0 : ℝ) ≤ (qSeq k : ℝ) :=
      (Rat.cast_nonneg (K := ℝ)).mpr (div_nonneg zero_le_one hk0)
    have hq1 : (qSeq k : ℝ) ≤ 1 := by
      simpa [qSeq] using (Rat.cast_le (K := ℝ)).mpr
        (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)) hk0)
    exact ⟨by linarith, by linarith⟩
  have htop : volume (⋃ k : ℕ, S k) = ∞ := by
    rw [measure_iUnion₀ hS_disj hS_meas]
    simp_rw [S, Set.image_add_right, measure_preimage_add_right]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hVpos.ne'
  have hfin : volume (⋃ k : ℕ, S k) < ∞ :=
    (measure_mono hS_sub).trans_lt (Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top)
  exact hfin.ne htop

/-- Preimage of `vitaliTransversal` in `vitaliSpace` is not null-measurable with respect to
`vitaliMeasure`. -/
theorem not_nullMeasurableSet_preimage_vitaliTransversal :
    ¬ NullMeasurableSet ((Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal) vitaliMeasure := by
  intro hpre
  let W : Set vitaliSpace := (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal
  have himgW : (Subtype.val : vitaliSpace → ℝ) '' W = vitaliTransversal := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    exact inter_eq_self_of_subset_left vitaliTransversal_subset_Icc
  rcases hpre with ⟨t, htm, hWt⟩
  obtain ⟨h1, h2⟩ := ae_eq_set.mp hWt
  have htm_real : MeasurableSet ((Subtype.val : vitaliSpace → ℝ) '' t) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr htm
  have hae_real : vitaliTransversal =ᵐ[volume] (Subtype.val : vitaliSpace → ℝ) '' t := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [← himgW, ← Set.image_sdiff Subtype.val_injective, ← vitaliMeasure_apply]
      exact h1
    · rw [← himgW, ← Set.image_sdiff Subtype.val_injective, ← vitaliMeasure_apply]
      exact h2
  exact not_nullMeasurableSet_vitaliTransversal (htm_real.nullMeasurableSet.congr hae_real.symm)

/-- Open-ball signed filter on `vitaliSpace` at radius $r = 2$: equals $\mu|_{B^o(x, 2)}$ when
$x \in V$ and $0$ when $x \notin V$. -/
noncomputable def vitaliOpenFilter (x : vitaliSpace) :
    SignedMeasure ↥(Metric.ball x 2) :=
  let _ := Classical.propDecidable (x.1 ∈ vitaliTransversal)
  if x.1 ∈ vitaliTransversal then
    (vitaliMeasure.comap (Subtype.val : ↥(Metric.ball x 2) → vitaliSpace)).toSignedMeasure
  else 0

/-- Function-level unfolding of `vitaliOpenFilter`. -/
theorem vitaliOpenFilter_def :
    vitaliOpenFilter = fun x : vitaliSpace ↦
      let _ := Classical.propDecidable (x.1 ∈ vitaliTransversal)
      if x.1 ∈ vitaliTransversal then
        (vitaliMeasure.comap (Subtype.val : ↥(Metric.ball x 2) → vitaliSpace)).toSignedMeasure
      else 0 := rfl

/-- Evaluation of `vitaliOpenFilter` at $x \in V$. -/
@[simp, grind =]
theorem vitaliOpenFilter_of_mem {x : vitaliSpace} (hx : x.1 ∈ vitaliTransversal) :
    vitaliOpenFilter x =
      (vitaliMeasure.comap (Subtype.val : ↥(Metric.ball x 2) → vitaliSpace)).toSignedMeasure := by
  dsimp [vitaliOpenFilter]
  exact ite_eq_left hx

/-- Evaluation of `vitaliOpenFilter` at $x \notin V$. -/
@[simp, grind =]
theorem vitaliOpenFilter_of_notMem {x : vitaliSpace} (hx : x.1 ∉ vitaliTransversal) :
    vitaliOpenFilter x = 0 := by
  dsimp [vitaliOpenFilter]
  exact ite_eq_right hx

/-- Closed-ball signed filter on `vitaliSpace` at radius $r = 2$: equals $\mu|_{B^{cl}(x, 2)}$ when
$x \in V$ and $0$ when $x \notin V$. -/
noncomputable def vitaliClosedFilter (x : vitaliSpace) :
    SignedMeasure ↥(Metric.closedBall x 2) :=
  let _ := Classical.propDecidable (x.1 ∈ vitaliTransversal)
  if x.1 ∈ vitaliTransversal then
    (vitaliMeasure.comap (Subtype.val : ↥(Metric.closedBall x 2) → vitaliSpace)).toSignedMeasure
  else 0

/-- Function-level unfolding of `vitaliClosedFilter`. -/
theorem vitaliClosedFilter_def :
    vitaliClosedFilter = fun x : vitaliSpace ↦
      let _ := Classical.propDecidable (x.1 ∈ vitaliTransversal)
      if x.1 ∈ vitaliTransversal then
        (vitaliMeasure.comap (Subtype.val : ↥(Metric.closedBall x 2) → vitaliSpace)).toSignedMeasure
      else 0 := rfl

/-- Evaluation of `vitaliClosedFilter` at $x \in V$. -/
@[simp, grind =]
theorem vitaliClosedFilter_of_mem {x : vitaliSpace} (hx : x.1 ∈ vitaliTransversal) :
    vitaliClosedFilter x =
      (vitaliMeasure.comap
        (Subtype.val : ↥(Metric.closedBall x 2) → vitaliSpace)).toSignedMeasure := by
  dsimp [vitaliClosedFilter]
  exact ite_eq_left hx

/-- Evaluation of `vitaliClosedFilter` at $x \notin V$. -/
@[simp, grind =]
theorem vitaliClosedFilter_of_notMem {x : vitaliSpace} (hx : x.1 ∉ vitaliTransversal) :
    vitaliClosedFilter x = 0 := by
  dsimp [vitaliClosedFilter]
  exact ite_eq_right hx

/-- Every measure in `vitaliOpenFilter` is $\tau$-additive. -/
theorem isTauAdditiveSigned_vitaliOpenFilter (x : vitaliSpace) :
    IsTauAdditiveSigned (vitaliOpenFilter x) :=
  IsTauAdditive.of_separableSpace (vitaliOpenFilter x).totalVariation

/-- Every measure in `vitaliClosedFilter` is $\tau$-additive. -/
theorem isTauAdditiveSigned_vitaliClosedFilter (x : vitaliSpace) :
    IsTauAdditiveSigned (vitaliClosedFilter x) :=
  IsTauAdditive.of_separableSpace (vitaliClosedFilter x).totalVariation

/-- `vitaliOpenFilter` is adapted to `vitaliMeasure` at radius $r = 2$ with constant $M = 1$. -/
theorem isOpenAdaptedFilter_vitaliOpenFilter :
    IsOpenAdaptedFilter vitaliMeasure 2 vitaliOpenFilter 1 := by
  refine ⟨zero_le_one, fun x y s _ _ ↦ ?_⟩
  by_cases hx : x.1 ∈ vitaliTransversal
  · rw [vitaliOpenFilter_of_mem hx, totalVariation_toSignedMeasure,
      (MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).comap_apply,
      image_preimage_eq_inter_range, Subtype.range_coe, ENNReal.ofReal_one, one_mul]
  · rw [vitaliOpenFilter_of_notMem hx, SignedMeasure.totalVariation_zero]
    simp

/-- `vitaliClosedFilter` is adapted to `vitaliMeasure` at radius $r = 2$ with constant $M = 1$. -/
theorem isClosedAdaptedFilter_vitaliClosedFilter :
    IsClosedAdaptedFilter vitaliMeasure 2 vitaliClosedFilter 1 := by
  refine ⟨zero_le_one, fun x y s _ _ ↦ ?_⟩
  by_cases hx : x.1 ∈ vitaliTransversal
  · rw [vitaliClosedFilter_of_mem hx, totalVariation_toSignedMeasure,
      (MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
      image_preimage_eq_inter_range, Subtype.range_coe, ENNReal.ofReal_one, one_mul]
  · rw [vitaliClosedFilter_of_notMem hx, SignedMeasure.totalVariation_zero]
    simp

/-- The constant function $1 : [0, 1] \to \mathbb{R}$ belongs to $L^p(\mathrm{vitaliMeasure})$ for
every $p \in [0, \infty]$. -/
theorem memLp_one_vitaliMeasure (p : ℝ≥0∞) :
    MemLp (1 : vitaliSpace → ℝ) p vitaliMeasure :=
  memLp_const (1 : ℝ)

/-- The constant function $1 : [0, 1] \to \mathbb{R}$ is boundedly locally integrable with respect
to `vitaliMeasure`. -/
theorem isBoundedLocallyIntegrable_one_vitaliMeasure :
    IsBoundedLocallyIntegrable (1 : vitaliSpace → ℝ) vitaliMeasure :=
  MemLp.isBoundedLocallyIntegrable isMetricMeasure_vitaliMeasure.isBoundedFiniteMeasure le_rfl
    (memLp_one_vitaliMeasure 1)

/-- Convolving $g \equiv 1$ against `vitaliOpenFilter` yields the indicator of $V$ on $[0, 1]$. -/
theorem openFilterConv_one_vitaliOpenFilter :
    openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter =
      Set.indicator ((Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal) 1 := by
  ext x
  by_cases hx : x.1 ∈ vitaliTransversal
  · have hmem : x ∈ (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal := hx
    rw [openFilterConv_apply, vitaliOpenFilter_of_mem hx, indicator_of_mem hmem, Pi.one_apply,
      VectorMeasure.integral_mul_toSignedMeasure]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real]
    rw [(MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).comap_apply, image_univ,
      Subtype.range_coe, ball_vitaliSpace_two, vitaliMeasure_univ, ENNReal.toReal_one]
  · have hnot : x ∉ (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal := hx
    rw [openFilterConv_apply, vitaliOpenFilter_of_notMem hx, indicator_of_notMem hnot,
      integral_mul_zero_signedMeasure]

/-- Convolving $g \equiv 1$ against `vitaliClosedFilter` yields the indicator of $V$ on
$[0, 1]$. -/
theorem closedFilterConv_one_vitaliClosedFilter :
    closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter =
      Set.indicator ((Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal) 1 := by
  ext x
  by_cases hx : x.1 ∈ vitaliTransversal
  · have hmem : x ∈ (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal := hx
    rw [closedFilterConv_apply, vitaliClosedFilter_of_mem hx, indicator_of_mem hmem, Pi.one_apply,
      VectorMeasure.integral_mul_toSignedMeasure]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real]
    rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
      image_univ, Subtype.range_coe, closedBall_vitaliSpace_two, vitaliMeasure_univ,
      ENNReal.toReal_one]
  · have hnot : x ∉ (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal := hx
    rw [closedFilterConv_apply, vitaliClosedFilter_of_notMem hx, indicator_of_notMem hnot,
      integral_mul_zero_signedMeasure]

private lemma not_aestronglyMeasurable_indicator_vitali :
    ¬ AEStronglyMeasurable
      (Set.indicator ((Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal)
        (1 : vitaliSpace → ℝ)) vitaliMeasure := by
  intro hm
  let W : Set vitaliSpace := (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal
  have hpre_eq : (Set.indicator W (1 : vitaliSpace → ℝ)) ⁻¹' Set.Ioi (0 : ℝ) = W := by
    ext x
    by_cases hx : x ∈ W <;> simp [hx]
  have hnull : NullMeasurableSet W vitaliMeasure := by
    rw [← hpre_eq]
    exact hm.aemeasurable.nullMeasurable measurableSet_Ioi
  exact not_nullMeasurableSet_preimage_vitaliTransversal hnull

/-- The open-ball filter convolution $1 * \mu_{\cdot, 2}$ for `vitaliOpenFilter` is not
`vitaliMeasure`-a.e. strongly measurable. -/
theorem not_aestronglyMeasurable_openFilterConv_vitali :
    ¬ AEStronglyMeasurable
      (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) vitaliMeasure := by
  rw [openFilterConv_one_vitaliOpenFilter]
  exact not_aestronglyMeasurable_indicator_vitali

/-- The closed-ball filter convolution $1 * \mu_{\cdot, 2}$ for `vitaliClosedFilter` is not
`vitaliMeasure`-a.e. strongly measurable. -/
theorem not_aestronglyMeasurable_closedFilterConv_vitali :
    ¬ AEStronglyMeasurable
      (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) vitaliMeasure := by
  rw [closedFilterConv_one_vitaliClosedFilter]
  exact not_aestronglyMeasurable_indicator_vitali

/-- For every $p \in [0, \infty]$, $1 * \mu_{\cdot, 2}$ for `vitaliOpenFilter` does not belong to
$L^p(\mathrm{vitaliMeasure})$. -/
theorem not_memLp_openFilterConv_vitali (p : ℝ≥0∞) :
    ¬ MemLp (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) p vitaliMeasure :=
  fun hm ↦ not_aestronglyMeasurable_openFilterConv_vitali hm.aestronglyMeasurable

/-- For every $p \in [0, \infty]$, $1 * \mu_{\cdot, 2}$ for `vitaliClosedFilter` does not belong to
$L^p(\mathrm{vitaliMeasure})$. -/
theorem not_memLp_closedFilterConv_vitali (p : ℝ≥0∞) :
    ¬ MemLp (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) p vitaliMeasure :=
  fun hm ↦ not_aestronglyMeasurable_closedFilterConv_vitali hm.aestronglyMeasurable

/-- For every $p \in [0, \infty]$, `eLpNorm` of $1 * \mu_{\cdot, 2}$ for `vitaliOpenFilter` equals
$\infty$. -/
@[simp, grind =]
theorem eLpNorm_openFilterConv_vitali (p : ℝ≥0∞) :
    eLpNorm (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) p vitaliMeasure = ∞ :=
  eLpNorm_of_not_aestronglyMeasurable not_aestronglyMeasurable_openFilterConv_vitali

/-- For every $p \in [0, \infty]$, `eLpNorm` of $1 * \mu_{\cdot, 2}$ for `vitaliClosedFilter` equals
$\infty$. -/
@[simp, grind =]
theorem eLpNorm_closedFilterConv_vitali (p : ℝ≥0∞) :
    eLpNorm (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) p vitaliMeasure = ∞ :=
  eLpNorm_of_not_aestronglyMeasurable not_aestronglyMeasurable_closedFilterConv_vitali

/-- Combined open-ball Vitali witness on $[0, 1]$: `vitaliMeasure` is a metric measure, $[0, 1]$
has equal-radius Besicovitch constant $2$, $r = 2 > 0$, `vitaliOpenFilter` consists of
$\tau$-additive signed measures adapted to `vitaliMeasure` with constant $M = 1$, and $g \equiv 1$
is boundedly locally integrable and in $L^p$ for all $1 \le p \le \infty$, yet $g * \mu_{\cdot, 2}$
is not a.e. strongly measurable and has infinite `eLpNorm` while the formal upper bound is
finite. -/
theorem vitaliOpenFilter_counterexample :
    IsMetricMeasure vitaliMeasure ∧
      HasEqualRadiusBesicovitch vitaliSpace 2 ∧
      (0 : ℝ) < 2 ∧
      (∀ x : vitaliSpace, IsTauAdditiveSigned (vitaliOpenFilter x)) ∧
      IsOpenAdaptedFilter vitaliMeasure 2 vitaliOpenFilter 1 ∧
      IsBoundedLocallyIntegrable (1 : vitaliSpace → ℝ) vitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemLp (1 : vitaliSpace → ℝ) p vitaliMeasure) ∧
      ¬ AEStronglyMeasurable
          (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) vitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ →
        ¬ (eLpNorm (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) p vitaliMeasure ≤
            ENNReal.ofReal 1 * (⨆ x : vitaliSpace, vitaliMeasure (Metric.ball x 2)) *
              (ENNReal.ofReal 2) ^ (1 / p.toReal) *
              eLpNorm (1 : vitaliSpace → ℝ) p vitaliMeasure)) ∧
      ¬ (eLpNorm (openFilterConv (1 : vitaliSpace → ℝ) vitaliOpenFilter) ∞ vitaliMeasure ≤
          ENNReal.ofReal 1 * (⨆ x : vitaliSpace, vitaliMeasure (Metric.ball x 2)) *
            eLpNorm (1 : vitaliSpace → ℝ) ∞ vitaliMeasure) := by
  refine ⟨isMetricMeasure_vitaliMeasure, hasEqualRadiusBesicovitch_vitaliSpace, two_pos,
    isTauAdditiveSigned_vitaliOpenFilter, isOpenAdaptedFilter_vitaliOpenFilter,
    isBoundedLocallyIntegrable_one_vitaliMeasure, fun p _ ↦ memLp_one_vitaliMeasure p,
    not_aestronglyMeasurable_openFilterConv_vitali, fun p hp1 hptop hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [eLpNorm_openFilterConv_vitali, top_le_iff] at hle
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have h1 : eLpNorm (1 : vitaliSpace → ℝ) p vitaliMeasure = 1 := by
      rw [Pi.one_def, eLpNorm_const' (1 : ℝ) hp0 hptop.ne]
      simp
    have hsup : (⨆ x : vitaliSpace, vitaliMeasure (Metric.ball x 2)) = 1 := by
      have _ : Nonempty vitaliSpace := ⟨⟨0, by simp⟩⟩
      simp [ball_vitaliSpace_two]
    rw [ENNReal.ofReal_one, hsup, h1, mul_one, mul_one, one_mul] at hle
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne hle
  · rw [eLpNorm_openFilterConv_vitali, top_le_iff] at hle
    have hne0 : vitaliMeasure ≠ 0 := IsProbabilityMeasure.ne_zero vitaliMeasure
    have h1 : eLpNorm (1 : vitaliSpace → ℝ) ∞ vitaliMeasure = 1 := by
      rw [Pi.one_def, eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hne0]
      simp
    have hsup : (⨆ x : vitaliSpace, vitaliMeasure (Metric.ball x 2)) = 1 := by
      have _ : Nonempty vitaliSpace := ⟨⟨0, by simp⟩⟩
      simp [ball_vitaliSpace_two]
    rw [ENNReal.ofReal_one, hsup, h1, mul_one, mul_one] at hle
    exact ENNReal.one_ne_top hle

/-- Closed-ball counterpart of `vitaliOpenFilter_counterexample`. -/
theorem vitaliClosedFilter_counterexample :
    IsMetricMeasure vitaliMeasure ∧
      HasEqualRadiusBesicovitch vitaliSpace 2 ∧
      (0 : ℝ) < 2 ∧
      (∀ x : vitaliSpace, IsTauAdditiveSigned (vitaliClosedFilter x)) ∧
      IsClosedAdaptedFilter vitaliMeasure 2 vitaliClosedFilter 1 ∧
      IsBoundedLocallyIntegrable (1 : vitaliSpace → ℝ) vitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemLp (1 : vitaliSpace → ℝ) p vitaliMeasure) ∧
      ¬ AEStronglyMeasurable
          (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) vitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ →
        ¬ (eLpNorm (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) p vitaliMeasure ≤
            ENNReal.ofReal 1 * (⨆ x : vitaliSpace, vitaliMeasure (Metric.closedBall x 2)) *
              (ENNReal.ofReal 2) ^ (1 / p.toReal) *
              eLpNorm (1 : vitaliSpace → ℝ) p vitaliMeasure)) ∧
      ¬ (eLpNorm (closedFilterConv (1 : vitaliSpace → ℝ) vitaliClosedFilter) ∞ vitaliMeasure ≤
          ENNReal.ofReal 1 * (⨆ x : vitaliSpace, vitaliMeasure (Metric.closedBall x 2)) *
            eLpNorm (1 : vitaliSpace → ℝ) ∞ vitaliMeasure) := by
  refine ⟨isMetricMeasure_vitaliMeasure, hasEqualRadiusBesicovitch_vitaliSpace, two_pos,
    isTauAdditiveSigned_vitaliClosedFilter, isClosedAdaptedFilter_vitaliClosedFilter,
    isBoundedLocallyIntegrable_one_vitaliMeasure, fun p _ ↦ memLp_one_vitaliMeasure p,
    not_aestronglyMeasurable_closedFilterConv_vitali, fun p hp1 hptop hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [eLpNorm_closedFilterConv_vitali, top_le_iff] at hle
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have h1 : eLpNorm (1 : vitaliSpace → ℝ) p vitaliMeasure = 1 := by
      rw [Pi.one_def, eLpNorm_const' (1 : ℝ) hp0 hptop.ne]
      simp
    have hsup : (⨆ x : vitaliSpace, vitaliMeasure (Metric.closedBall x 2)) = 1 := by
      have _ : Nonempty vitaliSpace := ⟨⟨0, by simp⟩⟩
      simp [closedBall_vitaliSpace_two]
    rw [ENNReal.ofReal_one, hsup, h1, mul_one, mul_one, one_mul] at hle
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne hle
  · rw [eLpNorm_closedFilterConv_vitali, top_le_iff] at hle
    have hne0 : vitaliMeasure ≠ 0 := IsProbabilityMeasure.ne_zero vitaliMeasure
    have h1 : eLpNorm (1 : vitaliSpace → ℝ) ∞ vitaliMeasure = 1 := by
      rw [Pi.one_def, eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hne0]
      simp
    have hsup : (⨆ x : vitaliSpace, vitaliMeasure (Metric.closedBall x 2)) = 1 := by
      have _ : Nonempty vitaliSpace := ⟨⟨0, by simp⟩⟩
      simp [closedBall_vitaliSpace_two]
    rw [ENNReal.ofReal_one, hsup, h1, mul_one, mul_one] at hle
    exact ENNReal.one_ne_top hle

end Papers.arxiv_2403_10437
