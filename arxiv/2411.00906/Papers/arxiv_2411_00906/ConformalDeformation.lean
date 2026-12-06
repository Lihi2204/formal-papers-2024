module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose,
   "Uniformization of intrinsic Gromov hyperbolic spaces", arXiv:2411.00906,
   https://arxiv.org/abs/2411.00906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2411_00906.ShortArcsAndRoads

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Metric Boundaries, Uniform Metric Spaces, and Conformal Deformations

Conformal-deformation and metric-boundary foundations of Allu and Jose, *Uniformization of
intrinsic Gromov hyperbolic spaces* (`arXiv:2411.00906v1`), formalized in Lean with standard
axioms: rectifiable connectivity, the metric boundary $\delta X = \overline{X} \setminus X$ inside
`UniformSpace.Completion X`, distance to the boundary $\delta_X(x)$, and $A$-uniform metric spaces;
the exponential conformal density $\rho_\epsilon(x) = \exp(-\epsilon\,\mathrm{dist}(x, p))$, its
Harnack inequality, and the conformally deformed metric space $X_\epsilon = (X, d_\epsilon)$
(`ConformalDeformation p ε`); boundedness, local bi-Lipschitz homeomorphism equivalence, and the
identity between deformed curve variation and $\int_\gamma \rho_\epsilon\,ds$; and non-completeness
along roads to $\delta_\infty X$ together with escape to infinity and
$\rho_\epsilon(x) / (e \epsilon) \le \delta_{X_\epsilon}(x)$ for complete spaces $X$.

## Main declarations

- `IsRectifiablyConnected`, `isRectifiablyConnected_of_isLengthSpace`, `metricBoundarySet`,
  `MetricBoundary`, `nonempty_metricBoundary_iff_not_completeSpace`, `distToMetricBoundary`,
  `IsUniformMetricSpace`, `IsUniformMetricSpace.mono`, `isUniformMetricSpace_one_Ioi`.
- `conformalDensity`, `conformalDensity_harnack`, `curveLIntegral_conformalDensity_lt_top`,
  `lower_bound_curveLIntegral_conformalDensity`, `conformalIntegralSet`, `conformalDist`,
  `ConformalDeformation`, `instMetricSpaceConformalDeformation`.
- `conformalDist_basepoint_le`, `diam_conformalDeformation_le`, `boundedSpace_conformalDeformation`,
  `conformalDist_le_on_ball`, `conformalDist_ge_on_ball`, `conformalHomeomorph`,
  `isArc_conformalDeformation_iff`, `eVariationOn_conformalDeformation_eq_curveLIntegral`,
  `arcLength_conformalDeformation_eq_toReal_curveLIntegral`,
  `isRectifiablyConnected_conformalDeformation`, `isLengthSpace_conformalDeformation`.
- `DeformedMetricBoundary`, `cauchySeq_conformalDeformation_of_isRoad`,
  `not_completeSpace_conformalDeformation`, `nonempty_deformedMetricBoundary`,
  `tendsto_dist_atTop_of_cauchySeq_not_tendsto`, `conformalDist_ge_of_dist_gt_inv`,
  `conformalDensity_div_exp_mul_le_distToMetricBoundary`,
  `exists_distToMetricBoundary_lt_conformalDensity_div_on_Ioi`.

## Source correspondence

Citing `main.tex` (`arXiv:2411.00906v1`):
- §2.1–§2.2 (lines 167–178): `IsRectifiablyConnected`, `metricBoundarySet`, `MetricBoundary`,
  `isEmpty_metricBoundary_iff_completeSpace`, `nonempty_metricBoundary_iff_not_completeSpace`,
  `distToMetricBoundary`, `le_distToMetricBoundary_of_forall`.
- §2.3, eqs. (2.2)–(2.4) (lines 193–208):
  `conformalDensity`, `conformalDensity_harnack`, `conformalIntegralSet`, `conformalDist`,
  `ConformalDeformation`, `instMetricSpaceConformalDeformation`,
  `eVariationOn_conformalDeformation_eq_curveLIntegral`.
- §2.4, Definition 2.1 (lines 212–218): `IsUniformMetricSpace`,
  `IsUniformMetricSpace.mono`, `isUniformMetricSpace_one_Ioi`.
- §3, Proof of Theorem 1.2 (lines 401–441) & eq. (3.1):
  `conformalDist_basepoint_le`, `diam_conformalDeformation_le`, `boundedSpace_conformalDeformation`,
  `conformalDist_le_on_ball`, `conformalDist_ge_on_ball`, `conformalHomeomorph`,
  `DeformedMetricBoundary`, `cauchySeq_conformalDeformation_of_isRoad`,
  `not_completeSpace_conformalDeformation`, `tendsto_dist_atTop_of_cauchySeq_not_tendsto`,
  `conformalDist_ge_of_dist_gt_inv`, `conformalDensity_div_exp_mul_le_distToMetricBoundary`.

## Formalization Notes

1. In `arXiv:2411.00906v1` §3, eq. (3.1) (lines 431–441), deducing
   $d_\epsilon(x, \partial_\epsilon X) \ge \rho_\epsilon(x) / (e \epsilon)$ from the large-distance
   estimate $d_\epsilon(x, y) \ge \rho_\epsilon(x) / (e \epsilon)$ ($|x - y| > 1 / \epsilon$)
   requires completeness of $X$ so that $d_\epsilon$-Cauchy sequences without limit in $X_\epsilon$
   escape to infinity in $(X, d)$. On the incomplete, unbounded, intrinsic $0$-hyperbolic half-line
   $X = (0, \infty)$ (with nonempty Gromov boundary $\{+\infty\}$),
   `exists_distToMetricBoundary_lt_conformalDensity_div_on_Ioi` exhibits $p = 1$, $\epsilon = 1$,
   and $x = 1 / 20$ with $\delta_{X_\epsilon}(x) < \rho_\epsilon(x) / (e \epsilon)$. Adding
   `[CompleteSpace X]` restores `tendsto_dist_atTop_of_cauchySeq_not_tendsto` and
   `conformalDensity_div_exp_mul_le_distToMetricBoundary`.
2. In `arXiv:2411.00906v1` §3 (line 422), non-completeness of $X_\epsilon$ selects
   $\zeta \in \delta_\infty X$; we make `Nonempty (Metric.GromovBoundary p)` explicit in
   `not_completeSpace_conformalDeformation` and `nonempty_deformedMetricBoundary` (noting §2.5,
   line 231, and the display typo on line 419 omitting $|x - y|$).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_00906

/-! ### 1. Rectifiable Connectivity, Metric Boundary, and $A$-Uniform Metric Spaces -/

section MetricBoundaryAndUniformSpaces

/-- A metric space $X$ is rectifiably connected if every pair of points is joined by a rectifiable
curve on $[0, 1]$. -/
@[expose] def IsRectifiablyConnected (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ
/-- Definitional equation for `IsRectifiablyConnected`. -/
theorem isRectifiablyConnected_def (X : Type*) [MetricSpace X] : IsRectifiablyConnected X =
    (∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ) := rfl
/-- Logical characterization of `IsRectifiablyConnected`. -/
@[simp, grind =] theorem isRectifiablyConnected_iff {X : Type*} [MetricSpace X] :
    IsRectifiablyConnected X ↔
      ∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ := Iff.rfl
/-- In a rectifiably connected metric space, every pair of points is joined by a rectifiable arc. -/
theorem IsRectifiablyConnected.exists_isArc {X : Type*} [MetricSpace X]
    (h : IsRectifiablyConnected X) (x y : X) :
    ∃ α : ℝ → X, IsArc α x y ∧ Metric.IsRectifiableCurve α := by
  obtain ⟨_, hγ, hrect⟩ := h x y
  obtain ⟨α, hα, -, hα_rect, -⟩ := exists_isArc_arcLength_le hγ hrect.2
  exact ⟨α, hα, hα_rect⟩
/-- Every intrinsic metric space (`TauCeti.IsLengthSpace`) is rectifiably connected. -/
theorem isRectifiablyConnected_of_isLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] : IsRectifiablyConnected X := fun x y ↦
  let ⟨α, hα⟩ := exists_isShortArc one_pos x y; ⟨α, hα.toIsCurveJoining, hα.isRectifiableCurve⟩

/-- Metric boundary set $\delta X := \overline{X} \setminus X$ in `UniformSpace.Completion X`. -/
@[expose] def metricBoundarySet (X : Type*) [MetricSpace X] : Set (UniformSpace.Completion X) :=
  (range ((↑) : X → UniformSpace.Completion X))ᶜ
/-- Definitional equation for `metricBoundarySet`. -/
theorem metricBoundarySet_def (X : Type*) [MetricSpace X] :
    metricBoundarySet X = (range ((↑) : X → UniformSpace.Completion X))ᶜ := rfl
/-- Membership characterization for `metricBoundarySet`. -/
@[simp, grind =] theorem mem_metricBoundarySet_iff {X : Type*} [MetricSpace X]
    {z : UniformSpace.Completion X} :
    z ∈ metricBoundarySet X ↔ z ∉ range ((↑) : X → UniformSpace.Completion X) := Iff.rfl
/-- Canonical metric boundary $\delta X := \overline{X} \setminus X$ of a metric space $X$. -/
abbrev MetricBoundary (X : Type*) [MetricSpace X] : Type _ := ↑(metricBoundarySet X)

section MetricBoundaryAPI
variable {X : Type*} [MetricSpace X]
/-- Distance on `MetricBoundary X` agrees with distance in `UniformSpace.Completion X`. -/
theorem dist_metricBoundary (z w : MetricBoundary X) :
    dist z w = dist (z : UniformSpace.Completion X) (w : UniformSpace.Completion X) := rfl
private lemma range_coe_completion_eq_univ_iff :
    range ((↑) : X → UniformSpace.Completion X) = univ ↔ CompleteSpace X := by
  rw [completeSpace_iff_isComplete_range (UniformSpace.Completion.isUniformInducing_coe X)]
  exact ⟨fun h ↦ h ▸ isComplete_univ, fun h ↦
    h.isClosed.closure_eq.symm.trans (UniformSpace.Completion.denseRange_coe (α := X)).closure_eq⟩
/-- The metric boundary set `metricBoundarySet X` is empty if and only if $X$ is complete. -/
theorem metricBoundarySet_eq_empty_iff_completeSpace :
    metricBoundarySet X = ∅ ↔ CompleteSpace X := by
  rw [metricBoundarySet_def, compl_empty_iff, range_coe_completion_eq_univ_iff]
/-- The metric boundary set `metricBoundarySet X` is nonempty if and only if $X$ is incomplete. -/
theorem metricBoundarySet_nonempty_iff_not_completeSpace :
    (metricBoundarySet X).Nonempty ↔ ¬ CompleteSpace X := by
  rw [nonempty_iff_ne_empty, Ne, metricBoundarySet_eq_empty_iff_completeSpace]
/-- The metric boundary `MetricBoundary X` is empty if and only if $X$ is complete. -/
theorem isEmpty_metricBoundary_iff_completeSpace :
    IsEmpty (MetricBoundary X) ↔ CompleteSpace X := by
  rw [isEmpty_coe_sort, metricBoundarySet_eq_empty_iff_completeSpace]
/-- The metric boundary `MetricBoundary X` is nonempty if and only if $X$ is incomplete. -/
theorem nonempty_metricBoundary_iff_not_completeSpace :
    Nonempty (MetricBoundary X) ↔ ¬ CompleteSpace X := by
  rw [← not_isEmpty_iff, isEmpty_metricBoundary_iff_completeSpace]

/-- Every point $z \in \delta X$ is the limit in `UniformSpace.Completion X` of a Cauchy sequence in
$X$ without a limit in $X$. -/
theorem exists_cauchySeq_tendsto_of_metricBoundary (z : MetricBoundary X) :
    ∃ u : ℕ → X, CauchySeq u ∧ (∀ x : X, ¬ Tendsto u atTop (𝓝 x)) ∧
      Tendsto (fun n ↦ (u n : UniformSpace.Completion X)) atTop (𝓝 z.1) := by
  have hz_cl : z.1 ∈ closure (range ((↑) : X → UniformSpace.Completion X)) :=
    (UniformSpace.Completion.denseRange_coe (α := X)).closure_eq.symm ▸ mem_univ z.1
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl; choose u hu using hy_mem
  have hu_lim : Tendsto (fun n ↦ (u n : UniformSpace.Completion X)) atTop (𝓝 z.1) := by
    simpa only [hu] using hy_lim
  have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun r hr ↦ by
    simpa only [UniformSpace.Completion.dist_eq] using
      Metric.cauchySeq_iff.mp hu_lim.cauchySeq r hr
  exact ⟨u, hu_cauchy, fun x hx ↦ z.2 ⟨x, tendsto_nhds_unique
    (((UniformSpace.Completion.continuous_coe X).tendsto x).comp hx) hu_lim⟩, hu_lim⟩

/-- Every Cauchy sequence in $X$ without a limit in $X$ converges in `UniformSpace.Completion X` to
a point of `MetricBoundary X`. -/
theorem exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto {u : ℕ → X} (hu : CauchySeq u)
    (hnot : ∀ x : X, ¬ Tendsto u atTop (𝓝 x)) :
    ∃ z : MetricBoundary X,
      Tendsto (fun n ↦ (u n : UniformSpace.Completion X)) atTop (𝓝 z.1) := by
  have huc : CauchySeq (fun n ↦ (u n : UniformSpace.Completion X)) :=
    Metric.cauchySeq_iff.mpr fun r hr ↦ by
      simpa only [UniformSpace.Completion.dist_eq] using Metric.cauchySeq_iff.mp hu r hr
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete huc
  refine ⟨⟨z₀, fun ⟨x, hx⟩ ↦ hnot x (Metric.tendsto_nhds.mpr fun r hr ↦ ?_)⟩, hz₀⟩
  rw [← hx] at hz₀
  simpa only [UniformSpace.Completion.dist_eq] using Metric.tendsto_nhds.mp hz₀ r hr

/-- Distance $\delta_X(x) := \mathrm{dist}(x, \delta X)$ to the metric boundary. -/
@[expose] noncomputable def distToMetricBoundary (x : X) : ℝ :=
  Metric.infDist (x : UniformSpace.Completion X) (metricBoundarySet X)
/-- Definitional equation for `distToMetricBoundary`. -/
theorem distToMetricBoundary_def (x : X) : distToMetricBoundary x =
    Metric.infDist (x : UniformSpace.Completion X) (metricBoundarySet X) := rfl
/-- Nonnegativity $0 \le \delta_X(x)$ of distance to the metric boundary. -/
theorem distToMetricBoundary_nonneg (x : X) : 0 ≤ distToMetricBoundary x := Metric.infDist_nonneg
/-- Upper bound $\delta_X(x) \le \mathrm{dist}(x, z)$ for every $z \in \delta X$. -/
theorem distToMetricBoundary_le_dist (x : X) (z : MetricBoundary X) :
    distToMetricBoundary x ≤ dist (x : UniformSpace.Completion X) z.1 :=
  Metric.infDist_le_dist_of_mem z.2
/-- Greatest-lower-bound criterion for `distToMetricBoundary` in an incomplete metric space. -/
theorem le_distToMetricBoundary_of_forall (hinc : ¬ CompleteSpace X) {x : X} {r : ℝ}
    (h : ∀ z : MetricBoundary X, r ≤ dist (x : UniformSpace.Completion X) z.1) :
    r ≤ distToMetricBoundary x := by
  rw [distToMetricBoundary_def,
    Metric.le_infDist (metricBoundarySet_nonempty_iff_not_completeSpace.mpr hinc)]
  exact fun z hz ↦ h ⟨z, hz⟩
/-- Distance to the metric boundary is $1$-Lipschitz on $X$. -/
theorem lipschitzWith_distToMetricBoundary : LipschitzWith 1 (distToMetricBoundary (X := X)) :=
  LipschitzWith.of_le_add fun x y ↦ by
    simpa only [distToMetricBoundary_def, UniformSpace.Completion.dist_eq] using
      Metric.infDist_le_infDist_add_dist (x := (x : UniformSpace.Completion X))
        (y := (y : UniformSpace.Completion X)) (s := metricBoundarySet X)
end MetricBoundaryAPI

/-- **Uniform Metric Space**: a metric space $X$ is $A$-uniform if $A \ge 1$, $X$ is rectifiably
connected and incomplete, and every pair $x, y \in X$ is joined by a rectifiable arc $\gamma$
satisfying $l(\gamma) \le A\,\mathrm{dist}(x, y)$ and
$\min(l(\gamma_{[0, t]}), l(\gamma_{[t, 1]})) \le A\,\delta_X(\gamma(t))$ on $[0, 1]$. -/
@[expose] def IsUniformMetricSpace (A : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  1 ≤ A ∧ IsRectifiablyConnected X ∧ ¬ CompleteSpace X ∧
    ∀ x y : X, ∃ γ : ℝ → X, IsArc γ x y ∧ Metric.IsRectifiableCurve γ ∧
      arcLength γ ≤ A * dist x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        min (arcLength (Metric.affineSubcurve γ 0 t))
          (arcLength (Metric.affineSubcurve γ t 1)) ≤ A * distToMetricBoundary (γ t)
/-- Definitional equation for `IsUniformMetricSpace`. -/
theorem isUniformMetricSpace_def (A : ℝ) (X : Type*) [MetricSpace X] : IsUniformMetricSpace A X =
    (1 ≤ A ∧ IsRectifiablyConnected X ∧ ¬ CompleteSpace X ∧
      ∀ x y : X, ∃ γ : ℝ → X, IsArc γ x y ∧ Metric.IsRectifiableCurve γ ∧
        arcLength γ ≤ A * dist x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          min (arcLength (Metric.affineSubcurve γ 0 t))
            (arcLength (Metric.affineSubcurve γ t 1)) ≤ A * distToMetricBoundary (γ t)) := rfl
/-- Logical characterization of `IsUniformMetricSpace`. -/
@[simp, grind =] theorem isUniformMetricSpace_iff {A : ℝ} {X : Type*} [MetricSpace X] :
    IsUniformMetricSpace A X ↔
      1 ≤ A ∧ IsRectifiablyConnected X ∧ ¬ CompleteSpace X ∧
        ∀ x y : X, ∃ γ : ℝ → X, IsArc γ x y ∧ Metric.IsRectifiableCurve γ ∧
          arcLength γ ≤ A * dist x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            min (arcLength (Metric.affineSubcurve γ 0 t))
              (arcLength (Metric.affineSubcurve γ t 1)) ≤ A * distToMetricBoundary (γ t) := Iff.rfl
/-- Lower bound $1 \le A$ for an $A$-uniform metric space. -/
theorem IsUniformMetricSpace.one_le {A : ℝ} {X : Type*} [MetricSpace X]
    (h : IsUniformMetricSpace A X) : 1 ≤ A := h.1
/-- Rectifiable connectivity of an $A$-uniform metric space. -/
theorem IsUniformMetricSpace.isRectifiablyConnected {A : ℝ} {X : Type*} [MetricSpace X]
    (h : IsUniformMetricSpace A X) : IsRectifiablyConnected X := h.2.1
/-- Non-completeness of an $A$-uniform metric space. -/
theorem IsUniformMetricSpace.not_completeSpace {A : ℝ} {X : Type*} [MetricSpace X]
    (h : IsUniformMetricSpace A X) : ¬ CompleteSpace X := h.2.2.1
/-- Monotonicity of `IsUniformMetricSpace` in the uniformity constant $A \le A'$. -/
theorem IsUniformMetricSpace.mono {A A' : ℝ} {X : Type*} [MetricSpace X] (hAA' : A ≤ A')
    (h : IsUniformMetricSpace A X) : IsUniformMetricSpace A' X := by
  refine ⟨h.1.trans hAA', h.2.1, h.2.2.1, fun x y ↦ ?_⟩
  obtain ⟨γ, hα, hrect, hlen, hcone⟩ := h.2.2.2 x y
  exact ⟨γ, hα, hrect, hlen.trans (mul_le_mul_of_nonneg_right hAA' dist_nonneg), fun t ht ↦
    (hcone t ht).trans (mul_le_mul_of_nonneg_right hAA' (distToMetricBoundary_nonneg (γ t)))⟩
end MetricBoundaryAndUniformSpaces

/-! ### 2. Conformal Density, Harnack Inequality, and the Deformed Metric Space $X_\epsilon$ -/

section ConformalDensityAndMetric
section PseudoMetricDensity
variable {X : Type*} [PseudoMetricSpace X]
/-- Exponential conformal density $\rho_\epsilon(x) := \exp(-\epsilon\,\mathrm{dist}(x, p))$. -/
@[expose] noncomputable def conformalDensity (p : X) (ε : ℝ) (x : X) : ℝ := Real.exp (-ε * dist x p)
/-- Definitional equation for `conformalDensity`. -/
theorem conformalDensity_def (p : X) (ε : ℝ) (x : X) :
    conformalDensity p ε x = Real.exp (-ε * dist x p) := rfl
/-- Strict positivity $0 < \rho_\epsilon(x)$ of the conformal density. -/
theorem conformalDensity_pos (p : X) (ε : ℝ) (x : X) : 0 < conformalDensity p ε x := Real.exp_pos _
/-- Nonnegativity $0 \le \rho_\epsilon(x)$ of the conformal density. -/
theorem conformalDensity_nonneg (p : X) (ε : ℝ) (x : X) : 0 ≤ conformalDensity p ε x :=
  (conformalDensity_pos p ε x).le
/-- At the basepoint $p$, the conformal density evaluates to $1$. -/
@[simp, grind =] theorem conformalDensity_basepoint (p : X) (ε : ℝ) :
    conformalDensity p ε p = 1 := by simp [conformalDensity_def]
/-- For $\epsilon = 0$, the conformal density is identically $1$. -/
@[simp, grind =] theorem conformalDensity_zero_param (p x : X) : conformalDensity p 0 x = 1 := by
  simp [conformalDensity_def]
/-- For $\epsilon \ge 0$, the conformal density satisfies $\rho_\epsilon(x) \le 1$. -/
theorem conformalDensity_le_one (p : X) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    conformalDensity p ε x ≤ 1 := by
  rw [conformalDensity_def, Real.exp_le_one_iff]; nlinarith [dist_nonneg (x := x) (y := p)]
/-- Continuity of $x \mapsto \rho_\epsilon(x)$ on $X$. -/
theorem continuous_conformalDensity (p : X) (ε : ℝ) : Continuous (conformalDensity p ε) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.dist continuous_const))

private lemma conformalDensity_harnack_abs (p : X) (ε : ℝ) (x y : X) :
    Real.exp (-|ε| * dist x y) ≤ conformalDensity p ε x / conformalDensity p ε y ∧
      conformalDensity p ε x / conformalDensity p ε y ≤ Real.exp (|ε| * dist x y) := by
  rw [conformalDensity_def, conformalDensity_def, ← Real.exp_sub]
  have hdiff : |(-ε * dist x p) - (-ε * dist y p)| ≤ |ε| * dist x y := by
    rw [show (-ε * dist x p) - (-ε * dist y p) = (-ε) * (dist x p - dist y p) by ring, abs_mul,
      abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [dist_triangle y x p, dist_comm x y],
      by linarith [dist_triangle x y p]⟩) (abs_nonneg ε)
  rcases abs_le.mp hdiff with ⟨hlo, hhi⟩
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhi⟩
private lemma conformalDensity_le_mul_exp_abs (p : X) (ε : ℝ) (x y : X) :
    conformalDensity p ε x ≤ conformalDensity p ε y * Real.exp (|ε| * dist x y) := by
  have h := (conformalDensity_harnack_abs p ε x y).2
  rwa [div_le_iff₀ (conformalDensity_pos p ε y), mul_comm] at h
private lemma mul_exp_neg_abs_le_conformalDensity (p : X) (ε : ℝ) (x y : X) :
    conformalDensity p ε y * Real.exp (-|ε| * dist x y) ≤ conformalDensity p ε x := by
  have h := (conformalDensity_harnack_abs p ε x y).1
  rwa [le_div_iff₀ (conformalDensity_pos p ε y), mul_comm] at h
/-- **Harnack Inequality for $\rho_\epsilon$**: for $\epsilon \ge 0$ and all $x, y \in X$,
$\exp(-\epsilon\,\mathrm{dist}(x, y)) \le \rho_\epsilon(x) / \rho_\epsilon(y) \le
\exp(\epsilon\,\mathrm{dist}(x, y))$. -/
theorem conformalDensity_harnack (p : X) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    Real.exp (-ε * dist x y) ≤ conformalDensity p ε x / conformalDensity p ε y ∧
      conformalDensity p ε x / conformalDensity p ε y ≤ Real.exp (ε * dist x y) := by
  simpa only [abs_of_nonneg hε] using conformalDensity_harnack_abs p ε x y
/-- Upper multiplicative Harnack bound for $\epsilon \ge 0$. -/
theorem conformalDensity_le_mul_exp (p : X) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    conformalDensity p ε x ≤ conformalDensity p ε y * Real.exp (ε * dist x y) := by
  simpa only [abs_of_nonneg hε] using conformalDensity_le_mul_exp_abs p ε x y
/-- Lower multiplicative Harnack bound for $\epsilon \ge 0$. -/
theorem mul_exp_neg_le_conformalDensity (p : X) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    conformalDensity p ε y * Real.exp (-ε * dist x y) ≤ conformalDensity p ε x := by
  simpa only [abs_of_nonneg hε] using mul_exp_neg_abs_le_conformalDensity p ε x y
end PseudoMetricDensity

private lemma setLIntegral_exp_neg_mul_Icc {ε a b : ℝ} (hε : 0 < ε) (hab : a ≤ b) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (Real.exp (-ε * s)) =
      ENNReal.ofReal ((Real.exp (-ε * a) - Real.exp (-ε * b)) / ε) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-ε * s); let F : ℝ → ℝ := fun s ↦ -Real.exp (-ε * s) / ε
  have hf_cont : Continuous f := by fun_prop
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F (f s) s := fun s _ ↦ by
    have hd : HasDerivAt F (-(Real.exp (-ε * s) * (-ε * 1)) / ε) s :=
      (((hasDerivAt_id s).const_mul (-ε)).exp.neg).div_const ε
    exact hd.congr_deriv (by dsimp only [f]; field_simp [hε.ne'])
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Ioc
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable a b)]
  congr 1; dsimp only [F]; ring

section MetricConformalDist
variable {X : Type*} [MetricSpace X]
/-- Along any rectifiable curve $\gamma$, $\int_\gamma \rho_\epsilon\,ds < \top$. -/
theorem curveLIntegral_conformalDensity_lt_top (p : X) (ε : ℝ) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) :
    MeasureTheory.curveLIntegral (conformalDensity p ε) γ < ⊤ := by
  let L := arcLength γ; let M := conformalDensity p ε (γ 0) * Real.exp (|ε| * L)
  rw [curveLIntegral_eq_lintegral_arcLengthParam hγ]
  refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal M) measurableSet_Icc fun s hs ↦
    ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
  · have hd : dist (arcLengthParam γ s) (γ 0) ≤ L := by
      rw [← arcLengthParam_zero_eq hγ]
      have h1 := dist_arcLengthParam_le hγ hs ⟨le_rfl, arcLength_nonneg γ⟩
      rw [sub_zero, abs_of_nonneg hs.1] at h1; exact h1.trans hs.2
    exact (conformalDensity_le_mul_exp_abs p ε (arcLengthParam γ s) (γ 0)).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (abs_nonneg ε)))
        (conformalDensity_nonneg p ε (γ 0)))
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
/-- Finiteness (`≠ ⊤`) of $\int_\gamma \rho_\epsilon\,ds$ along any rectifiable curve. -/
theorem curveLIntegral_conformalDensity_ne_top (p : X) (ε : ℝ) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) :
    MeasureTheory.curveLIntegral (conformalDensity p ε) γ ≠ ⊤ :=
  (curveLIntegral_conformalDensity_lt_top p ε hγ).ne

private lemma lower_bound_curveLIntegral_conformalDensity_abs (p : X) (ε : ℝ) {γ : ℝ → X}
    {x y : X} (hjoin : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ)
    {r : ℝ} (hr : r ≤ dist x y) :
    ENNReal.ofReal (conformalDensity p ε x * Real.exp (-|ε| * r) * r) ≤
      MeasureTheory.curveLIntegral (conformalDensity p ε) γ := by
  have hsub : Icc 0 r ⊆ Icc 0 (arcLength γ) :=
    Icc_subset_Icc_right (hr.trans (dist_le_arcLength hjoin hrect))
  rw [curveLIntegral_eq_lintegral_arcLengthParam hrect]
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine (le_of_eq ?_).trans (setLIntegral_mono'
    (f := fun _ ↦ ENNReal.ofReal (conformalDensity p ε x * Real.exp (-|ε| * r)))
    measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_)
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg (conformalDensity_nonneg p ε x) (Real.exp_nonneg _))]
  · have hd : dist (arcLengthParam γ s) x ≤ r := by
      rw [← arcLengthParam_zero hjoin hrect]
      have h1 := dist_arcLengthParam_le hrect (hsub hs) ⟨le_rfl, arcLength_nonneg γ⟩
      rw [sub_zero, abs_of_nonneg hs.1] at h1; exact h1.trans hs.2
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ε]))
      (conformalDensity_nonneg p ε x)).trans
      (mul_exp_neg_abs_le_conformalDensity p ε (arcLengthParam γ s) x)

/-- Initial-segment lower bound $\rho_\epsilon(x) e^{-\epsilon r} r \le \int_\gamma \rho_\epsilon$
for $\epsilon \ge 0$ and $r \le \mathrm{dist}(x, y)$. -/
theorem lower_bound_curveLIntegral_conformalDensity (p : X) {ε : ℝ} (hε : 0 ≤ ε) {γ : ℝ → X}
    {x y : X} (hjoin : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ)
    {r : ℝ} (hr : r ≤ dist x y) :
    ENNReal.ofReal (conformalDensity p ε x * Real.exp (-ε * r) * r) ≤
      MeasureTheory.curveLIntegral (conformalDensity p ε) γ := by
  simpa only [abs_of_nonneg hε] using
    lower_bound_curveLIntegral_conformalDensity_abs p ε hjoin hrect hr
/-- Real-valued lower bound with $r = \min(\mathrm{dist}(x, y), 1 / \epsilon)$ for $\epsilon > 0$.
-/
theorem lower_bound_toReal_curveLIntegral_min (p : X) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → X} {x y : X}
    (hjoin : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ) :
    conformalDensity p ε x * Real.exp (-1) * min (dist x y) (1 / ε) ≤
      (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal := by
  let r := min (dist x y) (1 / ε); have hr0 : 0 ≤ r := le_min dist_nonneg (by positivity)
  have hto := ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hrect)
    (lower_bound_curveLIntegral_conformalDensity p hε.le hjoin hrect
      (min_le_left (dist x y) (1 / ε)))
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (conformalDensity_nonneg p ε x) (Real.exp_nonneg _)) hr0)] at hto
  have hr_eps : ε * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le).trans_eq (mul_one_div_cancel hε.ne')
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (conformalDensity_nonneg p ε x)) hr0).trans hto
/-- Sharp integrated lower bound $(1 - e^{-1}) \rho_\epsilon(x) / \epsilon \le \int_\gamma
\rho_\epsilon\,ds$ when $1 / \epsilon \le \mathrm{dist}(x, y)$ ($\epsilon > 0$). -/
theorem one_sub_exp_neg_one_le_toReal_curveLIntegral (p : X) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → X}
    {x y : X} (hjoin : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ)
    (hd : 1 / ε ≤ dist x y) :
    (1 - Real.exp (-1)) * conformalDensity p ε x / ε ≤
      (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal := by
  have hsub : Icc 0 (1 / ε) ⊆ Icc 0 (arcLength γ) :=
    Icc_subset_Icc_right (hd.trans (dist_le_arcLength hjoin hrect))
  have hint : ENNReal.ofReal ((1 - Real.exp (-1)) * conformalDensity p ε x / ε) ≤
      MeasureTheory.curveLIntegral (conformalDensity p ε) γ := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hrect]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine le_trans ?_ (setLIntegral_mono' (f := fun s ↦ ENNReal.ofReal (conformalDensity p ε x) *
      ENNReal.ofReal (Real.exp (-ε * s))) measurableSet_Icc fun s hs ↦ ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_exp_neg_mul_Icc hε (by positivity),
        ← ENNReal.ofReal_mul (conformalDensity_nonneg p ε x)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hmul : -ε * (1 / ε) = -1 := by field_simp [hε.ne']
      rw [mul_zero, Real.exp_zero, hmul]; ring
    · rw [← ENNReal.ofReal_mul (conformalDensity_nonneg p ε x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hds : dist (arcLengthParam γ s) x ≤ s := by
        rw [← arcLengthParam_zero hjoin hrect]
        have h1 := dist_arcLengthParam_le hrect (hsub hs) ⟨le_rfl, arcLength_nonneg γ⟩
        rwa [sub_zero, abs_of_nonneg hs.1] at h1
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (conformalDensity_nonneg p ε x)).trans
        (mul_exp_neg_le_conformalDensity p hε.le (arcLengthParam γ s) x)
  have h1e : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hto := ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hrect) hint
  rwa [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg h1e (conformalDensity_nonneg p ε x)) hε.le)]
    at hto
/-- Set of real line integrals $\int_\gamma \rho_\epsilon\,ds$ over rectifiable joining curves. -/
@[expose] def conformalIntegralSet (p : X) (ε : ℝ) (x y : X) : Set ℝ :=
  {r : ℝ | ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ ∧
    r = (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal}
/-- Definitional equation for `conformalIntegralSet`. -/
theorem conformalIntegralSet_def (p : X) (ε : ℝ) (x y : X) : conformalIntegralSet p ε x y =
    {r : ℝ | ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ ∧
      r = (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal} := rfl
/-- Membership characterization for `conformalIntegralSet`. -/
@[simp, grind =] theorem mem_conformalIntegralSet_iff {p : X} {ε : ℝ} {x y : X} {r : ℝ} :
    r ∈ conformalIntegralSet p ε x y ↔
      ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x y ∧ Metric.IsRectifiableCurve γ ∧
        r = (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal := Iff.rfl
/-- `conformalIntegralSet p ε x y` is bounded below by $0$. -/
theorem bddBelow_conformalIntegralSet (p : X) (ε : ℝ) (x y : X) :
    BddBelow (conformalIntegralSet p ε x y) :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩
/-- In a rectifiably connected metric space, `conformalIntegralSet p ε x y` is nonempty. -/
theorem IsRectifiablyConnected.nonempty_conformalIntegralSet (hconn : IsRectifiablyConnected X)
    (p : X) (ε : ℝ) (x y : X) : (conformalIntegralSet p ε x y).Nonempty :=
  let ⟨γ, hjoin, hrect⟩ := hconn x y; ⟨_, γ, hjoin, hrect, rfl⟩
/-- Conformally deformed distance $d_\epsilon(x, y) := \inf_\gamma \int_\gamma \rho_\epsilon\,ds$.
-/
@[expose] noncomputable def conformalDist (p : X) (ε : ℝ) (x y : X) : ℝ :=
  sInf (conformalIntegralSet p ε x y)
/-- Definitional equation for `conformalDist`. -/
theorem conformalDist_def (p : X) (ε : ℝ) (x y : X) :
    conformalDist p ε x y = sInf (conformalIntegralSet p ε x y) := rfl
/-- Nonnegativity $0 \le d_\epsilon(x, y)$. -/
theorem conformalDist_nonneg (p : X) (ε : ℝ) (x y : X) : 0 ≤ conformalDist p ε x y :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
/-- Upper bound $d_\epsilon(x, y) \le \int_\gamma \rho_\epsilon\,ds$ for any rectifiable joining
curve $\gamma$. -/
theorem conformalDist_le_toReal_curveLIntegral (p : X) (ε : ℝ) {γ : ℝ → X} {x y : X}
    (hjoin : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ) :
    conformalDist p ε x y ≤ (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal :=
  csInf_le (bddBelow_conformalIntegralSet p ε x y) ⟨γ, hjoin, hrect, rfl⟩
/-- Vanishing self-distance $d_\epsilon(x, x) = 0$. -/
@[simp, grind =] theorem conformalDist_self (p : X) (ε : ℝ) (x : X) :
    conformalDist p ε x x = 0 := by
  refine le_antisymm ?_ (conformalDist_nonneg p ε x x)
  have hshort := IsShortArc.const (zero_le_one : (0 : ℝ) ≤ 1) x
  have hle := conformalDist_le_toReal_curveLIntegral p ε hshort.toIsCurveJoining
    hshort.isRectifiableCurve
  rwa [curveLIntegral_eq_lintegral_arcLengthParam hshort.isRectifiableCurve, arcLength_const,
    Icc_self, setLIntegral_measure_zero _ _ Real.volume_singleton, ENNReal.toReal_zero] at hle
/-- Symmetry $d_\epsilon(x, y) = d_\epsilon(y, x)$ of `conformalDist`. -/
theorem conformalDist_comm (p : X) (ε : ℝ) (x y : X) :
    conformalDist p ε x y = conformalDist p ε y x := by
  suffices hsub : ∀ a b : X, conformalIntegralSet p ε a b ⊆ conformalIntegralSet p ε b a by
    rw [conformalDist_def, conformalDist_def, Subset.antisymm (hsub x y) (hsub y x)]
  rintro a b _ ⟨γ, hjoin, hrect, rfl⟩
  let γ' := Metric.affineSubcurve γ 1 0
  have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) 1 0) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  refine ⟨γ', ⟨hjoin.continuousOn.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
    by simp [γ', hjoin.target], by simp [γ', hjoin.source]⟩,
    hrect.affineSubcurve ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩, ?_⟩
  congr 1; let ρ : X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (conformalDensity p ε z)
  have hanti := hrect.curveELIntegral_affineSubcurve_eq ρ ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩
  rw [min_eq_right zero_le_one, max_eq_left zero_le_one, variationOnFromTo.self,
    variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self, ← hrect.curveELIntegral_eq ρ] at hanti
  exact hanti.symm

private lemma exists_concat_rectifiable_curve {x y z : X} {γ₁ γ₂ : ℝ → X}
    (hj₁ : TauCeti.IsCurveJoining γ₁ x y) (hr₁ : Metric.IsRectifiableCurve γ₁)
    (hj₂ : TauCeti.IsCurveJoining γ₂ y z) (hr₂ : Metric.IsRectifiableCurve γ₂) :
    ∃ γ : ℝ → X, TauCeti.IsCurveJoining γ x z ∧ Metric.IsRectifiableCurve γ ∧
      ∀ ρ : X → ℝ≥0∞, MeasureTheory.curveELIntegral ρ γ =
        MeasureTheory.curveELIntegral ρ γ₁ + MeasureTheory.curveELIntegral ρ γ₂ := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have heq₁ : EqOn (fun t ↦ γ₁ (2 * t)) γ (Icc 0 (1 / 2)) := fun _ ht ↦ (ite_eq_left ht.2).symm
  have heq₂ : EqOn (fun t ↦ γ₂ (2 * t - 1)) γ (Icc (1 / 2) 1) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with hle
    · obtain rfl : t = 1 / 2 := le_antisymm hle ht.1; norm_num [hj₁.target, hj₂.source]
    · rfl
  have hc₁ : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (hj₁.continuousOn.comp (Continuous.continuousOn (f := fun t : ℝ ↦ 2 * t) (by fun_prop))
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr heq₁.symm
  have hc₂ : ContinuousOn γ (Icc (1 / 2) 1) :=
    (hj₂.continuousOn.comp (Continuous.continuousOn (f := fun t : ℝ ↦ 2 * t - 1) (by fun_prop))
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr heq₂.symm
  have hcont : ContinuousOn γ (Icc 0 1) :=
    Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸
      hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  have hsub₁ : EqOn (Metric.affineSubcurve γ 0 (1 / 2)) γ₁ (Icc 0 1) := fun t ht ↦ by
    have hlt := (convex_Icc (0 : ℝ) (1 / 2)).lineMap_mem ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ ht
    rw [Metric.affineSubcurve_apply, ← heq₁ hlt]
    simp only [AffineMap.lineMap_apply_ring']; ring_nf
  have hsub₂ : EqOn (Metric.affineSubcurve γ (1 / 2) 1) γ₂ (Icc 0 1) := fun t ht ↦ by
    have hlt := (convex_Icc (1 / 2 : ℝ) 1).lineMap_mem ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ ht
    rw [Metric.affineSubcurve_apply, ← heq₂ hlt]
    simp only [AffineMap.lineMap_apply_ring']; ring_nf
  have hbv : BoundedVariationOn γ (Icc 0 1) := by
    have hsplit := eVariationOn.Icc_add_Icc γ (s := univ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ _)
    simp only [univ_inter] at hsplit
    rw [BoundedVariationOn, ← hsplit, ← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Metric.eVariationOn_affineSubcurve_eq, eVariationOn.eq_of_eqOn hsub₁,
      ← uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), ← Metric.eVariationOn_affineSubcurve_eq,
      eVariationOn.eq_of_eqOn hsub₂]
    exact ENNReal.add_ne_top.mpr ⟨hr₁.2, hr₂.2⟩
  have hrect : Metric.IsRectifiableCurve γ := ⟨hcont, hbv⟩
  refine ⟨γ, ⟨hcont, (heq₁ ⟨le_rfl, by norm_num⟩).symm.trans (by simpa using hj₁.source),
    (heq₂ ⟨by norm_num, le_rfl⟩).symm.trans (by norm_num [hj₂.target])⟩, hrect, fun ρ ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha₁ := hrect.curveELIntegral_affineSubcurve_eq ρ (a := 0) (b := 1 / 2)
    ⟨le_rfl, zero_le_one⟩ hhalf
  have ha₂ := hrect.curveELIntegral_affineSubcurve_eq ρ (a := 1 / 2) (b := 1)
    hhalf ⟨zero_le_one, le_rfl⟩
  rw [MeasureTheory.curveELIntegral_congr ρ hsub₁,
    min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
    variationOnFromTo.self] at ha₁
  rw [MeasureTheory.curveELIntegral_congr ρ hsub₂,
    min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
    variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at ha₂
  let m := variationOnFromTo γ (Icc 0 1) 0 (1 / 2); let L := (eVariationOn γ (Icc 0 1)).toReal
  have hm0 : 0 ≤ m := by
    have h0 := hrect.monotoneOn_variationOnFromTo ⟨le_rfl, zero_le_one⟩ hhalf
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [variationOnFromTo.self] at h0
  have hmL : m ≤ L := by
    have h1 := hrect.monotoneOn_variationOnFromTo hhalf ⟨zero_le_one, le_rfl⟩
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at h1
  rw [ha₁, ha₂, hrect.curveELIntegral_eq, ← setLIntegral_congr Ioc_ae_eq_Icc (s := Ioc m L),
    ← Icc_union_Ioc_eq_Icc hm0 hmL, lintegral_union measurableSet_Ioc
      (disjoint_left.mpr fun _ (hs₁ : _ ∈ Icc 0 m) (hs₂ : _ ∈ Ioc m L) ↦ hs₂.1.not_ge hs₁.2)]
/-- Triangle inequality $d_\epsilon(x, z) \le d_\epsilon(x, y) + d_\epsilon(y, z)$ in any
rectifiably connected metric space (for every $\epsilon \in \mathbb{R}$). -/
theorem conformalDist_triangle (hconn : IsRectifiablyConnected X) (p : X) (ε : ℝ) (x y z : X) :
    conformalDist p ε x z ≤ conformalDist p ε x y + conformalDist p ε y z := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨_, ⟨γ₁, hj₁, hr₁, rfl⟩, hlt₁⟩ := (csInf_lt_iff (bddBelow_conformalIntegralSet p ε x y)
    (hconn.nonempty_conformalIntegralSet p ε x y)).mp
    (lt_add_of_pos_right (conformalDist p ε x y) (half_pos hη))
  obtain ⟨_, ⟨γ₂, hj₂, hr₂, rfl⟩, hlt₂⟩ := (csInf_lt_iff (bddBelow_conformalIntegralSet p ε y z)
    (hconn.nonempty_conformalIntegralSet p ε y z)).mp
    (lt_add_of_pos_right (conformalDist p ε y z) (half_pos hη))
  obtain ⟨γ, hj, hr, hadd⟩ := exists_concat_rectifiable_curve hj₁ hr₁ hj₂ hr₂
  have hle := conformalDist_le_toReal_curveLIntegral p ε hj hr
  have hsum : (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal =
      (MeasureTheory.curveLIntegral (conformalDensity p ε) γ₁).toReal +
        (MeasureTheory.curveLIntegral (conformalDensity p ε) γ₂).toReal := by
    rw [MeasureTheory.curveLIntegral_apply, hadd, ← MeasureTheory.curveLIntegral_apply,
      ← MeasureTheory.curveLIntegral_apply,
      ENNReal.toReal_add (curveLIntegral_conformalDensity_ne_top p ε hr₁)
        (curveLIntegral_conformalDensity_ne_top p ε hr₂)]
  linarith
private lemma conformalDist_ge_abs_min (hconn : IsRectifiablyConnected X) (p : X) (ε : ℝ)
    (x y : X) : conformalDensity p ε x * Real.exp (-|ε|) * min (dist x y) 1 ≤
      conformalDist p ε x y := by
  refine le_csInf (hconn.nonempty_conformalIntegralSet p ε x y) fun _ ⟨_, hj, hr, hval⟩ ↦ hval ▸ ?_
  let r := min (dist x y) 1; have hr0 : 0 ≤ r := le_min dist_nonneg zero_le_one
  have hto := ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hr)
    (lower_bound_curveLIntegral_conformalDensity_abs p ε hj hr (min_le_left (dist x y) 1))
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (conformalDensity_nonneg p ε x) (Real.exp_nonneg _)) hr0)] at hto
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ε, min_le_right (dist x y) 1]))
    (conformalDensity_nonneg p ε x)) hr0).trans hto
/-- Positivity separation: $d_\epsilon(x, y) = 0 \implies x = y$ under rectifiable connectivity. -/
theorem eq_of_conformalDist_eq_zero (hconn : IsRectifiablyConnected X) (p : X) (ε : ℝ) {x y : X}
    (h0 : conformalDist p ε x y = 0) : x = y := by
  have hle := conformalDist_ge_abs_min hconn p ε x y; rw [h0] at hle
  rcases min_le_iff.mp (nonpos_of_mul_nonpos_right hle
    (mul_pos (conformalDensity_pos p ε x) (Real.exp_pos _))) with hd | h1
  · exact dist_le_zero.mp hd
  · norm_num at h1
/-- Lower bound $\rho_\epsilon(x) e^{-\epsilon r} r \le d_\epsilon(x, y)$ for $\epsilon \ge 0$ and
$0 \le r \le \mathrm{dist}(x, y)$. -/
theorem conformalDist_ge_of_le_dist (hconn : IsRectifiablyConnected X) (p : X) {ε : ℝ} (hε : 0 ≤ ε)
    {x y : X} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ dist x y) :
    conformalDensity p ε x * Real.exp (-ε * r) * r ≤ conformalDist p ε x y := by
  refine le_csInf (hconn.nonempty_conformalIntegralSet p ε x y) fun _ ⟨_, hj, hrect, hv⟩ ↦ hv ▸ ?_
  have hto := ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hrect)
    (lower_bound_curveLIntegral_conformalDensity p hε hj hrect hr)
  rwa [ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (conformalDensity_nonneg p ε x) (Real.exp_nonneg _)) hr0)] at hto
/-- Universal lower bound $(\rho_\epsilon(x) / e) \min(\mathrm{dist}(x, y), 1 / \epsilon) \le
d_\epsilon(x, y)$ for $\epsilon > 0$. -/
theorem conformalDist_ge_min (hconn : IsRectifiablyConnected X) (p : X) {ε : ℝ} (hε : 0 < ε)
    (x y : X) :
    conformalDensity p ε x * Real.exp (-1) * min (dist x y) (1 / ε) ≤ conformalDist p ε x y :=
  le_csInf (hconn.nonempty_conformalIntegralSet p ε x y) fun _ ⟨_, hj, hrect, hr⟩ ↦
    hr ▸ lower_bound_toReal_curveLIntegral_min p hε hj hrect
/-- Sharp large-distance lower bound $(1 - e^{-1}) \rho_\epsilon(x) / \epsilon \le
d_\epsilon(x, y)$ for $\epsilon > 0$ and $1 / \epsilon \le \mathrm{dist}(x, y)$. -/
theorem conformalDist_ge_one_sub_exp_of_dist_ge_inv (hconn : IsRectifiablyConnected X) (p : X)
    {ε : ℝ} (hε : 0 < ε) {x y : X} (hd : 1 / ε ≤ dist x y) :
    (1 - Real.exp (-1)) * conformalDensity p ε x / ε ≤ conformalDist p ε x y :=
  le_csInf (hconn.nonempty_conformalIntegralSet p ε x y) fun _ ⟨_, hj, hrect, hr⟩ ↦
    hr ▸ one_sub_exp_neg_one_le_toReal_curveLIntegral p hε hj hrect hd
/-- Large-distance lower bound $\rho_\epsilon(x) / (e \epsilon) \le d_\epsilon(x, y)$ for
$\epsilon > 0$ and $1 / \epsilon \le \mathrm{dist}(x, y)$. -/
theorem conformalDist_ge_of_dist_ge_inv (hconn : IsRectifiablyConnected X) (p : X) {ε : ℝ}
    (hε : 0 < ε) {x y : X} (hd : 1 / ε ≤ dist x y) :
    conformalDensity p ε x / (Real.exp 1 * ε) ≤ conformalDist p ε x y := by
  have he1 : Real.exp (-1) ≤ 1 - Real.exp (-1) := by
    have hmul : 2 * Real.exp (-1) ≤ Real.exp 1 * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have hdiv : conformalDensity p ε x / (Real.exp 1 * ε) =
      Real.exp (-1) * conformalDensity p ε x / ε := by
    rw [Real.exp_neg]; field_simp [hε.ne', (Real.exp_pos 1).ne']
  rw [hdiv]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he1 (conformalDensity_nonneg p ε x)) hε.le).trans
    (conformalDist_ge_one_sub_exp_of_dist_ge_inv hconn p hε hd)
/-- Strict-inequality specialization $\rho_\epsilon(x) / (e \epsilon) \le d_\epsilon(x, y)$ when
$1 / \epsilon < \mathrm{dist}(x, y)$ ($\epsilon > 0$). -/
theorem conformalDist_ge_of_dist_gt_inv (hconn : IsRectifiablyConnected X) (p : X) {ε : ℝ}
    (hε : 0 < ε) {x y : X} (hd : 1 / ε < dist x y) :
    conformalDensity p ε x / (Real.exp 1 * ε) ≤ conformalDist p ε x y :=
  conformalDist_ge_of_dist_ge_inv hconn p hε hd.le
end MetricConformalDist

/-- Conformally deformed space $X_\epsilon = (X, d_\epsilon)$ centered at basepoint $p \in X$. -/
@[ext] structure ConformalDeformation {X : Type*} (p : X) (ε : ℝ) where
  /-- Construct a point in the conformally deformed space from a point of $X$. -/
  ofPoint ::
  /-- Underlying point in the undeformed space $X$. -/
  toPoint : X
/-- Extracting `toPoint` after `ofPoint` is the identity on $X$. -/
@[simp] theorem ConformalDeformation.toPoint_ofPoint {X : Type*} {p : X} {ε : ℝ} (x : X) :
    (ConformalDeformation.ofPoint x : ConformalDeformation p ε).toPoint = x := rfl
/-- Applying `ofPoint` to `toPoint` is the identity on `ConformalDeformation p ε`. -/
@[simp] theorem ConformalDeformation.ofPoint_toPoint {X : Type*} {p : X} {ε : ℝ}
    (z : ConformalDeformation p ε) :
    (ConformalDeformation.ofPoint z.toPoint : ConformalDeformation p ε) = z := rfl
/-- Canonical bijection between `ConformalDeformation p ε` and $X$. -/
def ConformalDeformation.equivPoint {X : Type*} (p : X) (ε : ℝ) : ConformalDeformation p ε ≃ X :=
  ⟨ConformalDeformation.toPoint, ConformalDeformation.ofPoint, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `ConformalDeformation p ε` is canonically inhabited by `ofPoint p`. -/
instance ConformalDeformation.instInhabited {X : Type*} (p : X) (ε : ℝ) :
    Inhabited (ConformalDeformation p ε) := ⟨.ofPoint p⟩
/-- `MetricSpace` structure on `ConformalDeformation p ε` under `IsRectifiablyConnected X`. -/
@[expose, instance_reducible]
noncomputable def metricSpaceConformalDeformationOfRectifiablyConnected {X : Type*}
    [MetricSpace X] (hconn : IsRectifiablyConnected X) (p : X) (ε : ℝ) :
    MetricSpace (ConformalDeformation p ε) where
  dist z w := conformalDist p ε z.toPoint w.toPoint
  dist_self z := by exact conformalDist_self p ε z.toPoint
  dist_comm z w := by exact conformalDist_comm p ε z.toPoint w.toPoint
  dist_triangle u v w := by exact conformalDist_triangle hconn p ε u.toPoint v.toPoint w.toPoint
  edist z w := ENNReal.ofReal (conformalDist p ε z.toPoint w.toPoint)
  edist_dist _ _ := by rfl
  eq_of_dist_eq_zero h0 := by
    exact ConformalDeformation.ext (eq_of_conformalDist_eq_zero hconn p ε h0)
/-- Canonical `MetricSpace` instance on `ConformalDeformation p ε` for `[TauCeti.IsLengthSpace X]`.
-/
noncomputable instance instMetricSpaceConformalDeformation {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] (p : X) (ε : ℝ) : MetricSpace (ConformalDeformation p ε) :=
  metricSpaceConformalDeformationOfRectifiablyConnected isRectifiablyConnected_of_isLengthSpace p ε
/-- Distance in `ConformalDeformation p ε` equals `conformalDist p ε z.toPoint w.toPoint`. -/
@[simp, grind =] theorem dist_conformalDeformation {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] (p : X) (ε : ℝ) (z w : ConformalDeformation p ε) :
    dist z w = conformalDist p ε z.toPoint w.toPoint := rfl
/-- Extended distance in `ConformalDeformation p ε` equals
`ENNReal.ofReal (conformalDist p ε z.toPoint w.toPoint)`. -/
@[simp, grind =] theorem edist_conformalDeformation {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] (p : X) (ε : ℝ) (z w : ConformalDeformation p ε) :
    edist z w = ENNReal.ofReal (conformalDist p ε z.toPoint w.toPoint) := rfl
end ConformalDensityAndMetric

/-! ### 3. Boundedness, Local Bi-Lipschitz Homeomorphism, and Deformed Arclength -/

section BoundednessHomeomorphismAndArclength
variable {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]

/-- For $\epsilon > 0$ and any $x \in X$, $d_\epsilon(x, p) \le e^\epsilon / \epsilon$. -/
theorem conformalDist_basepoint_le (p : X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    dist (ConformalDeformation.ofPoint x : ConformalDeformation p ε) (.ofPoint p) ≤
      Real.exp ε / ε := by
  rw [dist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
    ConformalDeformation.toPoint_ofPoint, conformalDist_comm]
  obtain ⟨α, hα⟩ := exists_isShortArc one_pos p x
  refine (conformalDist_le_toReal_curveLIntegral p ε hα.toIsCurveJoining
    hα.isRectifiableCurve).trans ?_
  let L := arcLength α
  have hle : MeasureTheory.curveLIntegral (conformalDensity p ε) α ≤
      ENNReal.ofReal (Real.exp ε / ε) := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hα.isRectifiableCurve]
    refine (setLIntegral_mono' (g := fun s ↦ ENNReal.ofReal (Real.exp ε) *
      ENNReal.ofReal (Real.exp (-ε * s))) measurableSet_Icc fun s hs ↦ ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [conformalDensity_def, dist_comm, Real.exp_le_exp]
      nlinarith [hα.sub_le_dist_source_arcLengthParam hs]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_exp_neg_mul_Icc hε (arcLength_nonneg α),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [mul_zero, Real.exp_zero]
      have hnum : (1 - Real.exp (-ε * L)) / ε ≤ 1 / ε :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-ε * L)]) hε.le
      exact (mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _)).trans_eq (mul_one_div _ _)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto
/-- Pairwise distance bound $d_\epsilon(x, y) \le 2 e^\epsilon / \epsilon$ for $\epsilon > 0$. -/
theorem conformalDist_le_two_mul_exp_div (p : X) {ε : ℝ} (hε : 0 < ε) (x y : X) :
    dist (ConformalDeformation.ofPoint x : ConformalDeformation p ε) (.ofPoint y) ≤
      2 * Real.exp ε / ε := by
  have htri := dist_triangle (ConformalDeformation.ofPoint x : ConformalDeformation p ε)
    (.ofPoint p) (.ofPoint y)
  rw [dist_comm (ConformalDeformation.ofPoint p : ConformalDeformation p ε) (.ofPoint y)] at htri
  exact (htri.trans (add_le_add (conformalDist_basepoint_le p hε x)
    (conformalDist_basepoint_le p hε y))).trans_eq (by ring)
/-- Diameter bound $\mathrm{diam}(X_\epsilon) \le 2 e^\epsilon / \epsilon$ for $\epsilon > 0$. -/
theorem diam_conformalDeformation_le (p : X) {ε : ℝ} (hε : 0 < ε) :
    Metric.diam (univ : Set (ConformalDeformation p ε)) ≤ 2 * Real.exp ε / ε :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun z _ w _ ↦
    conformalDist_le_two_mul_exp_div p hε z.toPoint w.toPoint
/-- For $\epsilon > 0$, `ConformalDeformation p ε` is a bounded metric space. -/
theorem boundedSpace_conformalDeformation (p : X) {ε : ℝ} (hε : 0 < ε) :
    BoundedSpace (ConformalDeformation p ε) :=
  Metric.boundedSpace_iff.mpr
    ⟨2 * Real.exp ε / ε, fun z w ↦ conformalDist_le_two_mul_exp_div p hε z.toPoint w.toPoint⟩

private lemma conformalDist_le_on_ball_abs (p : X) (ε : ℝ) {w x y : X} (hx : x ∈ Metric.ball w 1)
    (hy : y ∈ Metric.ball w 1) :
    conformalDist p ε x y ≤ 2 * Real.exp (5 * |ε|) * conformalDensity p ε w * dist x y := by
  have hxy : dist x y < 2 := by
    linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy, dist_triangle x w y, dist_comm w y]
  obtain ⟨α, hα, hlen⟩ := exists_isShortArc_le_two_mul_dist one_pos x y
  refine (conformalDist_le_toReal_curveLIntegral p ε hα.toIsCurveJoining
    hα.isRectifiableCurve).trans ?_
  let C := Real.exp (5 * |ε|) * conformalDensity p ε w
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) (conformalDensity_nonneg p ε w)
  have hle : MeasureTheory.curveLIntegral (conformalDensity p ε) α ≤
      ENNReal.ofReal (C * arcLength α) := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hα.isRectifiableCurve]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal C) measurableSet_Icc fun s hs ↦
      ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have hdw : dist (arcLengthParam α s) w ≤ 5 := by
        linarith [hα.dist_source_arcLengthParam_le hs, Metric.mem_ball.mp hx,
          dist_triangle (arcLengthParam α s) x w, dist_comm x (arcLengthParam α s), hs.2]
      exact (conformalDensity_le_mul_exp_abs p ε (arcLengthParam α s) w).trans <| by
        dsimp only [C]; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ε])) (conformalDensity_nonneg p ε w)
    · rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hC0]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hC0 (arcLength_nonneg α))] at hto
  exact hto.trans ((mul_le_mul_of_nonneg_left hlen hC0).trans_eq (by dsimp only [C]; ring))
/-- **Local Upper Lipschitz Bound**: for $\epsilon > 0$ and $x, y \in B(w, 1)$,
$d_\epsilon(x, y) \le 2 e^{5\epsilon} \rho_\epsilon(w)\,\mathrm{dist}(x, y)$. -/
theorem conformalDist_le_on_ball (p : X) {ε : ℝ} (hε : 0 < ε) {w x y : X}
    (hx : x ∈ Metric.ball w 1) (hy : y ∈ Metric.ball w 1) :
    conformalDist p ε x y ≤ 2 * Real.exp (5 * ε) * conformalDensity p ε w * dist x y := by
  simpa only [abs_of_pos hε] using conformalDist_le_on_ball_abs p ε hx hy
/-- **Local Lower Lipschitz Bound**: for $\epsilon > 0$ and $x, y \in B(w, 1)$,
$e^{-5\epsilon} \rho_\epsilon(w)\,\mathrm{dist}(x, y) \le d_\epsilon(x, y)$. -/
theorem conformalDist_ge_on_ball (p : X) {ε : ℝ} (hε : 0 < ε) {w x y : X}
    (hx : x ∈ Metric.ball w 1) (hy : y ∈ Metric.ball w 1) :
    Real.exp (-5 * ε) * conformalDensity p ε w * dist x y ≤ conformalDist p ε x y := by
  have hxy : dist x y < 2 := by
    linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy, dist_triangle x w y, dist_comm w y]
  have hwx : conformalDensity p ε w * Real.exp (-ε) ≤ conformalDensity p ε x :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Metric.mem_ball.mp hx]))
      (conformalDensity_nonneg p ε w)).trans (mul_exp_neg_le_conformalDensity p hε.le x w)
  have hprod : Real.exp (-5 * ε) * conformalDensity p ε w ≤
      conformalDensity p ε x * Real.exp (-ε * dist x y) :=
    calc Real.exp (-5 * ε) * conformalDensity p ε w
        = (conformalDensity p ε w * Real.exp (-ε)) * Real.exp (-4 * ε) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ conformalDensity p ε x * Real.exp (-ε * dist x y) :=
          mul_le_mul hwx (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_nonneg _) (conformalDensity_nonneg p ε x)
  exact (mul_le_mul_of_nonneg_right hprod dist_nonneg).trans
    (conformalDist_ge_of_le_dist isRectifiablyConnected_of_isLengthSpace p hε.le dist_nonneg le_rfl)
/-- Continuity of `ConformalDeformation.ofPoint` for every $\epsilon \in \mathbb{R}$. -/
theorem continuous_ofPoint (p : X) (ε : ℝ) :
    Continuous (ConformalDeformation.ofPoint : X → ConformalDeformation p ε) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro η hη
  let C := 2 * Real.exp (5 * |ε|) * conformalDensity p ε x
  have hC : 0 < C := mul_pos (mul_pos two_pos (Real.exp_pos _)) (conformalDensity_pos p ε x)
  refine ⟨min 1 (η / C), lt_min one_pos (div_pos hη hC), fun y hy ↦ ?_⟩
  exact (conformalDist_le_on_ball_abs p ε (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
    (Metric.mem_ball_self one_pos)).trans_lt
    ((mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hC).trans_eq
      (mul_div_cancel₀ η hC.ne'))
/-- Continuity of `ConformalDeformation.toPoint` for every $\epsilon \in \mathbb{R}$. -/
theorem continuous_toPoint (p : X) (ε : ℝ) :
    Continuous (ConformalDeformation.toPoint : ConformalDeformation p ε → X) := by
  rw [continuous_iff_continuousAt]; intro z; rw [Metric.continuousAt_iff]; intro η hη
  let c := conformalDensity p ε z.toPoint * Real.exp (-|ε|)
  have hc : 0 < c := mul_pos (conformalDensity_pos p ε z.toPoint) (Real.exp_pos _)
  refine ⟨c * min η 1, mul_pos hc (lt_min hη one_pos), fun w hw ↦ ?_⟩
  rw [dist_conformalDeformation, conformalDist_comm] at hw
  rcases min_lt_iff.mp (lt_of_mul_lt_mul_left
    ((conformalDist_ge_abs_min isRectifiablyConnected_of_isLengthSpace p ε z.toPoint
      w.toPoint).trans_lt hw) hc.le) with hd | h1
  · rw [dist_comm]; exact hd.trans_le (min_le_left _ _)
  · exact absurd (min_le_right η 1) h1.not_ge
/-- **Conformal Homeomorphism**: for $\epsilon > 0$, the identity map is a homeomorphism
$X \simeq_{\mathrm{top}} X_\epsilon$ (locally bi-Lipschitz on unit balls). -/
@[expose] def conformalHomeomorph (p : X) {ε : ℝ} (hε : 0 < ε) : X ≃ₜ ConformalDeformation p ε where
  toFun := ConformalDeformation.ofPoint
  invFun := ConformalDeformation.toPoint
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro η hη
    let C := 2 * Real.exp (5 * ε) * conformalDensity p ε x
    have hC : 0 < C := mul_pos (mul_pos two_pos (Real.exp_pos _)) (conformalDensity_pos p ε x)
    refine ⟨min 1 (η / C), lt_min one_pos (div_pos hη hC), fun y hy ↦ ?_⟩
    exact (conformalDist_le_on_ball p hε (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
      (Metric.mem_ball_self one_pos)).trans_lt
      ((mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hC).trans_eq
        (mul_div_cancel₀ η hC.ne'))
  continuous_invFun := continuous_toPoint p ε
/-- Forward application of `conformalHomeomorph` is `ConformalDeformation.ofPoint`. -/
@[simp, grind =] theorem conformalHomeomorph_apply (p : X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    conformalHomeomorph p hε x = .ofPoint x := rfl
/-- Inverse application of `conformalHomeomorph` is `ConformalDeformation.toPoint`. -/
@[simp, grind =] theorem conformalHomeomorph_symm_apply (p : X) {ε : ℝ} (hε : 0 < ε)
    (z : ConformalDeformation p ε) : (conformalHomeomorph p hε).symm z = z.toPoint := rfl
/-- Curve-joining in `ConformalDeformation p ε` is equivalent to curve-joining in $X$. -/
@[simp] theorem isCurveJoining_conformalDeformation_iff (p : X) (ε : ℝ) {α : ℝ → X} {x y : X} :
    TauCeti.IsCurveJoining (fun t ↦ (ConformalDeformation.ofPoint (α t) : ConformalDeformation p ε))
      (.ofPoint x) (.ofPoint y) ↔ TauCeti.IsCurveJoining α x y :=
  ⟨fun ⟨hc, hs, ht⟩ ↦ ⟨(continuous_toPoint p ε).comp_continuousOn hc,
      ConformalDeformation.ofPoint.inj hs, ConformalDeformation.ofPoint.inj ht⟩,
    fun ⟨hc, hs, ht⟩ ↦ ⟨(continuous_ofPoint p ε).comp_continuousOn hc,
      congrArg _ hs, congrArg _ ht⟩⟩
/-- A curve in `ConformalDeformation p ε` is an arc if and only if the curve in $X$ is an arc. -/
theorem isArc_conformalDeformation_iff (p : X) (ε : ℝ) {α : ℝ → X} {x y : X} :
    IsArc (fun t ↦ (ConformalDeformation.ofPoint (α t) : ConformalDeformation p ε))
      (.ofPoint x) (.ofPoint y) ↔ IsArc α x y := by
  rw [isArc_iff, isArc_iff, isCurveJoining_conformalDeformation_iff]
  refine and_congr_right' (or_congr ?_ ?_)
  · exact ⟨fun ⟨hne, hinj⟩ ↦ ⟨fun h ↦ hne (congrArg _ h),
        fun s hs t ht hst ↦ hinj hs ht (congrArg ConformalDeformation.ofPoint hst)⟩,
      fun ⟨hne, hinj⟩ ↦ ⟨fun h ↦ hne (ConformalDeformation.ofPoint.inj h),
        fun s hs t ht hst ↦ hinj hs ht (ConformalDeformation.ofPoint.inj hst)⟩⟩
  · exact ⟨fun ⟨heq, hconst⟩ ↦ ⟨ConformalDeformation.ofPoint.inj heq,
        fun t ht ↦ ConformalDeformation.ofPoint.inj (hconst t ht)⟩,
      fun ⟨heq, hconst⟩ ↦ ⟨congrArg _ heq, fun t ht ↦ congrArg _ (hconst t ht)⟩⟩

private lemma sum_setLIntegral_Ioc {u : ℕ → ℝ} (hu : Monotone u) (g : ℝ → ℝ≥0∞) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫⁻ s in Ioc (u i) (u (i + 1)), g s = ∫⁻ s in Ioc (u 0) (u n), g s
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_setLIntegral_Ioc hu g n, ← lintegral_union measurableSet_Ioc
      (disjoint_left.mpr fun _ (hs₁ : _ ∈ Ioc (u 0) (u n)) (hs₂ : _ ∈ Ioc (u n) (u (n + 1))) ↦
        hs₂.1.not_ge hs₁.2), Ioc_union_Ioc_eq_Ioc (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]
private lemma eVariationOn_arcLengthParam_le_lintegral (p : X) (ε : ℝ) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) :
    eVariationOn (fun s ↦ (ConformalDeformation.ofPoint (arcLengthParam γ s) :
      ConformalDeformation p ε)) (Icc 0 (arcLength γ)) ≤
      ∫⁻ s in Icc 0 (arcLength γ), ENNReal.ofReal (conformalDensity p ε (arcLengthParam γ s)) := by
  refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
  refine (Finset.sum_le_sum (g := fun i ↦ ∫⁻ s in Ioc (u i) (u (i + 1)),
    ENNReal.ofReal (conformalDensity p ε (arcLengthParam γ s))) fun i _ ↦ ?_).trans ?_
  · rw [edist_comm, edist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
      ConformalDeformation.toPoint_ofPoint]
    obtain ⟨ui, hui, vi, hvi, _, _, _, hγui, hγvi, -, hint⟩ :=
      exists_affineSubcurve_of_arcLengthParam hγ (hu_mem i).1 (hu_mono (Nat.le_succ i))
        (hu_mem (i + 1)).2
    have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) ui vi) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).mapsTo_lineMap hui hvi
    have hjoin : TauCeti.IsCurveJoining (Metric.affineSubcurve γ ui vi)
        (arcLengthParam γ (u i)) (arcLengthParam γ (u (i + 1))) :=
      ⟨hγ.1.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
        by simp [hγui], by simp [hγvi]⟩
    have hrect_sub := hγ.affineSubcurve hui hvi
    have hof := (ENNReal.ofReal_le_ofReal (conformalDist_le_toReal_curveLIntegral p ε hjoin
      hrect_sub)).trans_eq (ENNReal.ofReal_toReal
      (curveLIntegral_conformalDensity_ne_top p ε hrect_sub))
    rwa [MeasureTheory.curveLIntegral_apply, hint, setLIntegral_congr Ioc_ae_eq_Icc.symm] at hof
  · rw [sum_setLIntegral_Ioc hu_mono]
    exact lintegral_mono_set fun s hs ↦ ⟨(hu_mem 0).1.trans hs.1.le, hs.2.trans (hu_mem n).2⟩
private lemma subinterval_lintegral_le_eVariationOn (p : X) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbL : b ≤ arcLength γ) :
    ENNReal.ofReal (Real.exp (-3 * ε * (b - a))) *
      (∫⁻ s in Icc a b, ENNReal.ofReal (conformalDensity p ε (arcLengthParam γ s))) ≤
      eVariationOn (fun s ↦ (ConformalDeformation.ofPoint (arcLengthParam γ s) :
        ConformalDeformation p ε)) (Icc a b) := by
  let γ' := arcLengthParam γ; let L := arcLength γ; let d := b - a
  have haI : a ∈ Icc 0 L := ⟨ha0, hab.trans hbL⟩; have hbI : b ∈ Icc 0 L := ⟨ha0.trans hab, hbL⟩
  have hint_le : ∫⁻ s in Icc a b, ENNReal.ofReal (conformalDensity p ε (γ' s)) ≤
      ENNReal.ofReal (conformalDensity p ε (γ' a) * Real.exp (ε * d) * d) := by
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (conformalDensity p ε (γ' a) *
      Real.exp (ε * d))) measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have h1 := dist_arcLengthParam_le hγ ⟨ha0.trans hs.1, hs.2.trans hbL⟩ haI
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
      exact (conformalDensity_le_mul_exp p hε.le (γ' s) (γ' a)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (h1.trans (sub_le_sub_right hs.2 a)) hε.le)) (conformalDensity_nonneg p ε (γ' a)))
    · rw [setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (mul_nonneg (conformalDensity_nonneg _ _ _) (Real.exp_nonneg _))]
  let c := conformalDensity p ε (γ' a) * Real.exp (-2 * ε * d)
  have hc0 : 0 ≤ c := mul_nonneg (conformalDensity_nonneg _ _ _) (Real.exp_nonneg _)
  have hlhs : ENNReal.ofReal (Real.exp (-3 * ε * d)) *
      (∫⁻ s in Icc a b, ENNReal.ofReal (conformalDensity p ε (γ' s))) ≤
      ENNReal.ofReal c * eVariationOn γ' (Icc a b) := by
    have hunit := hasUnitSpeedOn_arcLengthParam hγ haI hbI
    rw [inter_eq_self_of_subset_right (Icc_subset_Icc ha0 hbL), NNReal.coe_one, one_mul] at hunit
    refine (mul_le_mul_of_nonneg_left hint_le bot_le).trans ?_
    rw [hunit, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); dsimp only [c]
    calc Real.exp (-3 * ε * d) * (conformalDensity p ε (γ' a) * Real.exp (ε * d) * d)
        = conformalDensity p ε (γ' a) * (Real.exp (-3 * ε * d) * Real.exp (ε * d)) * d := by ring
      _ = conformalDensity p ε (γ' a) * Real.exp (-2 * ε * d) * d := by rw [← Real.exp_add]; ring_nf
  refine hlhs.trans ?_; rw [eVariationOn, ENNReal.mul_iSup]; refine iSup_le ?_
  rintro ⟨n, u, hu_mono, hu_mem⟩; rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (eVariationOn.sum_le (f := fun s ↦ (ConformalDeformation.ofPoint (γ' s) :
      ConformalDeformation p ε)) hu_mono hu_mem)
  rw [edist_dist, edist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
    ConformalDeformation.toPoint_ofPoint, dist_comm, conformalDist_comm, ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hui : u i ∈ Icc 0 L := ⟨ha0.trans (hu_mem i).1, (hu_mem i).2.trans hbL⟩
  have hui1 : u (i + 1) ∈ Icc 0 L := ⟨ha0.trans (hu_mem (i + 1)).1, (hu_mem (i + 1)).2.trans hbL⟩
  have hstep : dist (γ' (u i)) (γ' (u (i + 1))) ≤ d := by
    have h1 := dist_arcLengthParam_le hγ hui hui1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))] at h1
    linarith [(hu_mem i).1, (hu_mem (i + 1)).2]
  have hda : dist (γ' a) (γ' (u i)) ≤ d := by
    have h1 := dist_arcLengthParam_le hγ haI hui
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_mem i).1)] at h1; linarith [(hu_mem i).2]
  have hc_ui : conformalDensity p ε (γ' a) * Real.exp (-ε * d) ≤ conformalDensity p ε (γ' (u i)) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [dist_comm (γ' a) (γ' (u i))]))
      (conformalDensity_nonneg p ε (γ' a))).trans
      (mul_exp_neg_le_conformalDensity p hε.le (γ' (u i)) (γ' a))
  have hc_eq : c = (conformalDensity p ε (γ' a) * Real.exp (-ε * d)) * Real.exp (-ε * d) :=
    calc c = conformalDensity p ε (γ' a) * (Real.exp (-ε * d) * Real.exp (-ε * d)) := by
            dsimp only [c]; rw [← Real.exp_add]; congr 2; ring
      _ = (conformalDensity p ε (γ' a) * Real.exp (-ε * d)) * Real.exp (-ε * d) :=
            (mul_assoc _ _ _).symm
  exact (mul_le_mul_of_nonneg_right (hc_eq.trans_le (mul_le_mul hc_ui
    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (conformalDensity_nonneg _ _ _)))
    dist_nonneg).trans
    (conformalDist_ge_of_le_dist isRectifiablyConnected_of_isLengthSpace p hε.le dist_nonneg le_rfl)
/-- **Deformed Arclength Identity**: for $\epsilon > 0$ and any rectifiable curve $\gamma$ in $X$,
the total variation of $\gamma$ in `ConformalDeformation p ε` on $[0, 1]$ equals
$\int_\gamma \rho_\epsilon\,ds$. -/
theorem eVariationOn_conformalDeformation_eq_curveLIntegral (p : X) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ) :
    eVariationOn (fun t ↦ (ConformalDeformation.ofPoint (γ t) : ConformalDeformation p ε))
      (Icc 0 1) = MeasureTheory.curveLIntegral (conformalDensity p ε) γ := by
  let γ' := arcLengthParam γ; let L := arcLength γ
  let γ_def : ℝ → ConformalDeformation p ε := fun s ↦ .ofPoint (γ' s)
  have hfac : eVariationOn (fun t ↦ (ConformalDeformation.ofPoint (γ t) :
        ConformalDeformation p ε)) (Icc 0 1) = eVariationOn γ_def (Icc 0 L) := by
    have heq : EqOn (γ_def ∘ variationOnFromTo γ (Icc 0 1) 0)
        (fun t ↦ (ConformalDeformation.ofPoint (γ t) : ConformalDeformation p ε)) (Icc 0 1) :=
      fun t ht ↦ congrArg ConformalDeformation.ofPoint (arcLengthParam_variationOnFromTo hγ ht)
    rw [← eVariationOn.eq_of_eqOn heq,
      eVariationOn.comp_eq_of_monotoneOn γ_def _ hγ.monotoneOn_variationOnFromTo,
      hγ.image_variationOnFromTo_Icc, ← arcLength_def]
  rw [hfac, curveLIntegral_eq_lintegral_arcLengthParam hγ]
  have hle := eVariationOn_arcLengthParam_le_lintegral p ε hγ; refine le_antisymm hle ?_
  rcases eq_or_lt_of_le (arcLength_nonneg γ) with hL0 | hL_pos
  · rw [← hL0, Icc_self, setLIntegral_measure_zero _ _ Real.volume_singleton]; exact bot_le
  · let A := ∫⁻ s in Icc 0 L, ENNReal.ofReal (conformalDensity p ε (γ' s))
    let B := eVariationOn γ_def (Icc 0 L)
    have hA_top : A ≠ ⊤ := by
      have htop := curveLIntegral_conformalDensity_ne_top p ε hγ
      rwa [curveLIntegral_eq_lintegral_arcLengthParam hγ] at htop
    have hB_top : B ≠ ⊤ := ne_top_of_le_ne_top hA_top hle
    rw [← ENNReal.toReal_le_toReal hA_top hB_top]; refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (3 * ε * L * A.toReal / η)
    let N : ℕ := m + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos m
    let d := L / (N : ℝ); let u : ℕ → ℝ := fun k ↦ (k : ℝ) * d
    have hu_mono : Monotone u := fun i j hij ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hL_pos.le hN_pos.le)
    have hu0 : u 0 = 0 := by simp [u]
    have huN : u N = L := by dsimp only [u, d]; exact mul_div_cancel₀ L hN_pos.ne'
    have hpart : ENNReal.ofReal (Real.exp (-3 * ε * d)) * A ≤ B := by
      have hA_eq : A = ∑ i ∈ Finset.range N,
          ∫⁻ s in Icc (u i) (u (i + 1)), ENNReal.ofReal (conformalDensity p ε (γ' s)) := by
        rw [Finset.sum_congr rfl (fun _ _ ↦ setLIntegral_congr Ioc_ae_eq_Icc.symm),
          sum_setLIntegral_Ioc hu_mono, hu0, huN, setLIntegral_congr Ioc_ae_eq_Icc]
      have hB_eq : B = ∑ i ∈ Finset.range N, eVariationOn γ_def (Icc (u i) (u (i + 1))) := by
        have hs := eVariationOn.sum' γ_def hu_mono (n := N); rw [hu0, huN] at hs; exact hs.symm
      rw [hA_eq, hB_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← (show u (i + 1) - u i = d by dsimp only [u]; push_cast; ring)]
      exact subinterval_lintegral_le_eVariationOn p hε hγ
        (mul_nonneg (Nat.cast_nonneg i) (div_nonneg hL_pos.le hN_pos.le))
        (hu_mono (Nat.le_succ i)) ((hu_mono (Finset.mem_range.mp hi)).trans_eq huN)
    have hto := ENNReal.toReal_mono hB_top hpart
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hto
    have hmul_lo : (1 - 3 * ε * d) * A.toReal ≤ B.toReal :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-3 * ε * d)])
        ENNReal.toReal_nonneg).trans hto
    have hltN : 3 * ε * L * A.toReal / η ≤ (N : ℝ) :=
      hm.trans (by dsimp only [N]; push_cast; linarith)
    have herr : 3 * ε * d * A.toReal ≤ η := by
      simpa only [d, show 3 * ε * (L / (N : ℝ)) * A.toReal =
        3 * ε * L * A.toReal / (N : ℝ) by ring] using
        (div_le_iff₀ hN_pos).mpr (((div_le_iff₀ hη).mp hltN).trans_eq (mul_comm _ _))
    linarith
/-- For $\epsilon > 0$, every rectifiable curve in $X$ remains rectifiable in
`ConformalDeformation p ε`. -/
theorem isRectifiableCurve_conformalDeformation (p : X) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) :
    Metric.IsRectifiableCurve
      (fun t ↦ (ConformalDeformation.ofPoint (γ t) : ConformalDeformation p ε)) :=
  ⟨(continuous_ofPoint p ε).comp_continuousOn hγ.1, by
    rw [BoundedVariationOn, eVariationOn_conformalDeformation_eq_curveLIntegral p hε hγ]
    exact curveLIntegral_conformalDensity_ne_top p ε hγ⟩
/-- Real-valued deformed arclength formula $l_\epsilon(\gamma) = \int_\gamma \rho_\epsilon\,ds$. -/
theorem arcLength_conformalDeformation_eq_toReal_curveLIntegral (p : X) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ) :
    arcLength (fun t ↦ (ConformalDeformation.ofPoint (γ t) : ConformalDeformation p ε)) =
      (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal := by
  rw [arcLength_def, eVariationOn_conformalDeformation_eq_curveLIntegral p hε hγ]
/-- Deformed arclength of an affine subcurve $\gamma_{[a, b]}$ ($a, b \in [0, 1]$). -/
theorem arcLength_affineSubcurve_conformalDeformation (p : X) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    arcLength (Metric.affineSubcurve
        (fun t ↦ (ConformalDeformation.ofPoint (γ t) : ConformalDeformation p ε)) a b) =
      (MeasureTheory.curveLIntegral (conformalDensity p ε)
        (Metric.affineSubcurve γ a b)).toReal :=
  arcLength_conformalDeformation_eq_toReal_curveLIntegral p hε (hγ.affineSubcurve ha hb)
/-- For $\epsilon > 0$, `ConformalDeformation p ε` is rectifiably connected. -/
theorem isRectifiablyConnected_conformalDeformation (p : X) {ε : ℝ} (hε : 0 < ε) :
    IsRectifiablyConnected (ConformalDeformation p ε) := fun z w ↦
  let ⟨γ, hj, hr⟩ := isRectifiablyConnected_of_isLengthSpace z.toPoint w.toPoint
  ⟨fun t ↦ .ofPoint (γ t), (isCurveJoining_conformalDeformation_iff p ε).mpr hj,
    isRectifiableCurve_conformalDeformation p hε hr⟩
/-- For $\epsilon > 0$, `ConformalDeformation p ε` is an intrinsic length space. -/
theorem isLengthSpace_conformalDeformation (p : X) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsLengthSpace (ConformalDeformation p ε) := by
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun z w c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · obtain ⟨γ, hj, hr⟩ := isRectifiablyConnected_of_isLengthSpace z.toPoint w.toPoint
    refine ⟨fun t ↦ .ofPoint (γ t), (isCurveJoining_conformalDeformation_iff p ε).mpr hj, ?_⟩
    rw [eVariationOn_conformalDeformation_eq_curveLIntegral p hε hr]
    exact curveLIntegral_conformalDensity_lt_top p ε hr
  · rw [edist_conformalDeformation, ← ENNReal.ofReal_toReal hc_top] at hc
    obtain ⟨val, ⟨γ, hj, hrect, rfl⟩, hval_lt⟩ :=
      (csInf_lt_iff (bddBelow_conformalIntegralSet p ε z.toPoint w.toPoint)
        (isRectifiablyConnected_of_isLengthSpace.nonempty_conformalIntegralSet p ε z.toPoint
          w.toPoint)).mp
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (conformalDist_nonneg p ε z.toPoint w.toPoint)).mp hc)
    refine ⟨fun t ↦ .ofPoint (γ t), (isCurveJoining_conformalDeformation_iff p ε).mpr hj, ?_⟩
    rw [eVariationOn_conformalDeformation_eq_curveLIntegral p hε hrect,
      ← ENNReal.ofReal_toReal hc_top,
      ← ENNReal.ofReal_toReal (curveLIntegral_conformalDensity_ne_top p ε hrect)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hval_lt)).mpr hval_lt
end BoundednessHomeomorphismAndArclength

/-! ### 4. Deformed Metric Boundary, Road Non-Completeness, and Boundary Distance Bound -/

section DeformedBoundaryAndRoads
/-- Metric boundary $\delta_\epsilon X := \delta(X_\epsilon)$ of `ConformalDeformation p ε`. -/
abbrev DeformedMetricBoundary {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    (p : X) (ε : ℝ) : Type _ := MetricBoundary (ConformalDeformation p ε)

section LengthSpaceRoads
variable {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
/-- Along any $(\mu, h)$-road $\alpha_i : p \curvearrowright u_i$ in an intrinsic space $X$, for
$\epsilon > 0$ and $n \le m$,
$d_\epsilon(u_n, u_m) \le \exp(\epsilon K(\mu, h)) \exp(-\epsilon l(\alpha_n)) / \epsilon$. -/
theorem conformalDist_isRoad_le {μ h : ℝ} {p : X} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoad μ h p α u) {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (hnm : n ≤ m) :
    conformalDist p ε (u n) (u m) ≤
      Real.exp (ε * roadQuasiGeodesicConst μ h) * Real.exp (-ε * arcLength (α n)) / ε := by
  obtain ⟨T, γ, hLnT, hcont, _, hunit, hqg, hγ0, hγT, hγLn⟩ :=
    exists_rough_quasiGeodesic_of_isRoad H hnm
  let Ln := arcLength (α n); let K := roadQuasiGeodesicConst μ h
  have hLn0 : 0 ≤ Ln := arcLength_nonneg (α n); have h0T : 0 ≤ T := hLn0.trans hLnT
  let β := Metric.affineSubcurve γ Ln T
  have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) Ln T) (Icc (0 : ℝ) 1) (Icc 0 T) :=
    (convex_Icc 0 T).mapsTo_lineMap ⟨hLn0, hLnT⟩ ⟨h0T, le_rfl⟩
  have hjoin : TauCeti.IsCurveJoining β (u n) (u m) :=
    ⟨hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
      by simp [β, Ln, hγLn], by simp [β, hγT]⟩
  have hunit_LnT : HasUnitSpeedOn γ (Icc Ln T) := fun x hx y hy ↦ by
    rw [inter_eq_self_of_subset_right (Icc_subset_Icc hx.1 hy.2),
      ← inter_eq_self_of_subset_right (s := Icc 0 T) (Icc_subset_Icc (hLn0.trans hx.1) hy.2)]
    exact hunit ⟨hLn0.trans hx.1, hx.2⟩ ⟨hLn0.trans hy.1, hy.2⟩
  have hrect : Metric.IsRectifiableCurve β := ⟨hjoin.continuousOn, by
    rw [BoundedVariationOn, Metric.eVariationOn_affineSubcurve_eq, uIcc_of_le hLnT]
    have hv := hunit_LnT ⟨le_rfl, hLnT⟩ ⟨hLnT, le_rfl⟩
    rw [inter_self] at hv; rw [hv]; exact ENNReal.ofReal_ne_top⟩
  refine (conformalDist_le_toReal_curveLIntegral p ε hjoin hrect).trans ?_
  have hle : MeasureTheory.curveLIntegral (conformalDensity p ε) β ≤
      ENNReal.ofReal (Real.exp (ε * K) * Real.exp (-ε * Ln) / ε) := by
    rw [MeasureTheory.curveLIntegral_apply,
      curveELIntegral_affineSubcurve_of_hasUnitSpeedOn hunit_LnT hLnT]
    refine (setLIntegral_mono' (g := fun t ↦ ENNReal.ofReal (Real.exp (ε * K)) *
      ENNReal.ofReal (Real.exp (-ε * t))) measurableSet_Icc fun t ht ↦ ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [conformalDensity_def, dist_comm, Real.exp_le_exp]
      have hd := hqg.le_dist ⟨le_rfl, h0T⟩ ⟨hLn0.trans ht.1, ht.2⟩
      rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg (hLn0.trans ht.1), hγ0] at hd
      nlinarith
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_exp_neg_mul_Icc hε hLnT, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnum : (Real.exp (-ε * Ln) - Real.exp (-ε * T)) / ε ≤ Real.exp (-ε * Ln) / ε :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-ε * T)]) hε.le
      exact (mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _)).trans_eq
        (mul_div_assoc _ _ _).symm
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto
/-- Any sequence $(u_n)$ in $X$ with $\mathrm{dist}(p, u_n) \to +\infty$ has no limit in
`ConformalDeformation p ε`. -/
theorem not_tendsto_conformalDeformation_of_tendsto_dist_atTop (p : X) (ε : ℝ) {u : ℕ → X}
    (hu : Tendsto (fun n ↦ dist p (u n)) atTop atTop) (w : ConformalDeformation p ε) :
    ¬ Tendsto (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε))
      atTop (𝓝 w) := fun hlim ↦
  not_tendsto_nhds_of_tendsto_atTop hu _
    (((continuous_const.dist continuous_id).tendsto w.toPoint).comp
      (((continuous_toPoint p ε).tendsto w).comp hlim))
/-- **Road Cauchy & Non-Convergence Theorem**: along any $(\mu, h)$-road in $X$ ($\epsilon > 0$),
$(u_n)$ is Cauchy in `ConformalDeformation p ε` and has no limit in `ConformalDeformation p ε`. -/
theorem cauchySeq_conformalDeformation_of_isRoad {μ h : ℝ} {p : X} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoad μ h p α u) {ε : ℝ} (hε : 0 < ε) :
    CauchySeq (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε)) ∧
      ∀ w : ConformalDeformation p ε,
        ¬ Tendsto (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε))
          atTop (𝓝 w) := by
  refine ⟨Metric.cauchySeq_iff.mpr fun η hη ↦ ?_, ?_⟩
  · let C := Real.exp (ε * roadQuasiGeodesicConst μ h) / ε; have hC : 0 < C := by positivity
    have hbot : Tendsto (fun n ↦ -ε * arcLength (α n)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (H.tendsto_arcLength_atTop.const_mul_atTop' hε)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; ring
    have htend : Tendsto (fun n ↦ C * Real.exp (-ε * arcLength (α n))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp hbot).const_mul C
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    wlog hmk : m ≤ k generalizing m k
    · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hmk)
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC (Real.exp_pos _))] at hlt
    rw [dist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
      ConformalDeformation.toPoint_ofPoint]
    exact (conformalDist_isRoad_le H hε hmk).trans_lt
      (by simpa only [C, div_mul_eq_mul_div] using hlt)
  · exact not_tendsto_conformalDeformation_of_tendsto_dist_atTop p ε
      (tendsto_atTop_mono (fun n ↦ by linarith [(H.shortArc n).arcLength_le])
        (tendsto_atTop_add_const_right atTop (-h) H.tendsto_arcLength_atTop))
/-- **Non-Completeness of $X_\epsilon$**: for any intrinsic Gromov hyperbolic space $X$, basepoint
$p \in X$ with $\delta_\infty X \ne \emptyset$, and $\epsilon > 0$, `ConformalDeformation p ε` is
incomplete. -/
theorem not_completeSpace_conformalDeformation [Metric.IsGromovHyperbolic X] (p : X)
    (hne : Nonempty (Metric.GromovBoundary p)) {ε : ℝ} (hε : 0 < ε) :
    ¬ CompleteSpace (ConformalDeformation p ε) := fun hcomp ↦ by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨ζ⟩ := hne; obtain ⟨α, u, hroad⟩ := exists_isRoadToBoundary hδ p p ζ one_pos
  obtain ⟨hcauchy, hnot⟩ := cauchySeq_conformalDeformation_of_isRoad hroad.isRoad hε
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy; exact hnot w hw
/-- Under `Nonempty (Metric.GromovBoundary p)` and $\epsilon > 0$, `DeformedMetricBoundary p ε` is
nonempty. -/
theorem nonempty_deformedMetricBoundary [Metric.IsGromovHyperbolic X] (p : X)
    (hne : Nonempty (Metric.GromovBoundary p)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (DeformedMetricBoundary p ε) :=
  nonempty_metricBoundary_iff_not_completeSpace.mpr
    (not_completeSpace_conformalDeformation p hne hε)
/-- **Escape to Infinity in Complete Spaces**: if $X$ is complete, $\epsilon > 0$, and $(u_n)$ is
$d_\epsilon$-Cauchy without limit in `ConformalDeformation p ε`, then $\mathrm{dist}(p, u_n) \to
+\infty$. -/
theorem tendsto_dist_atTop_of_cauchySeq_not_tendsto [CompleteSpace X] (p : X) {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → X}
    (hcauchy : CauchySeq (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε)))
    (hnot : ∀ w : ConformalDeformation p ε,
      ¬ Tendsto (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε))
        atTop (𝓝 w)) :
    Tendsto (fun n ↦ dist p (u n)) atTop atTop := by
  classical
  by_contra hnt; rw [tendsto_atTop] at hnt; push Not at hnt; obtain ⟨R, hR⟩ := hnt
  choose idx hidx_ge hidx_lt using Filter.frequently_atTop.mp hR
  let φ : ℕ → ℕ := Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hidx_ge (φ k + 1))
  have hφ_lt : ∀ k : ℕ, dist p (u (φ k)) < R := fun k ↦ by
    cases k with | zero => exact hidx_lt 0 | succ k => exact hidx_lt (φ k + 1)
  let M := max R 0
  have hρ_lo : ∀ k : ℕ, Real.exp (-ε * M) ≤ conformalDensity p ε (u (φ k)) := fun k ↦ by
    rw [conformalDensity_def, dist_comm, Real.exp_le_exp]
    nlinarith [(hφ_lt k).le.trans (le_max_left R 0)]
  have huφ_cauchy : CauchySeq (u ∘ φ) := Metric.cauchySeq_iff.mpr fun η hη ↦ by
    let c := Real.exp (-ε * M) * Real.exp (-1); have hc : 0 < c := by positivity
    let r₀ := min η (1 / ε); have hr₀ : 0 < r₀ := lt_min hη (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (c * r₀) (mul_pos hc hr₀)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hdm := hN (φ k) (hk.trans (hφ_strict.id_le k)) (φ m) (hm.trans (hφ_strict.id_le m))
    rw [dist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
      ConformalDeformation.toPoint_ofPoint] at hdm
    have hc_le : c * min (dist (u (φ k)) (u (φ m))) (1 / ε) ≤
        conformalDist p ε (u (φ k)) (u (φ m)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hρ_lo k) (Real.exp_nonneg _))
        (le_min dist_nonneg (by positivity))).trans
        (conformalDist_ge_min isRectifiablyConnected_of_isLengthSpace p hε (u (φ k)) (u (φ m)))
    rcases min_lt_iff.mp (lt_of_mul_lt_mul_left (hc_le.trans_lt hdm) hc.le) with hd | hinv
    · exact hd.trans_le (min_le_left _ _)
    · exact absurd (min_le_right η (1 / ε)) hinv.not_ge
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete huφ_cauchy
  exact hnot (.ofPoint x₀) (tendsto_nhds_of_cauchySeq_of_subseq hcauchy hφ_strict.tendsto_atTop
    (((conformalHomeomorph p hε).continuous.tendsto x₀).comp hx₀))

/-- **Deformed Boundary Distance Lower Bound**: in a complete intrinsic space $X$ ($\epsilon > 0$)
with $X_\epsilon$ incomplete, $\rho_\epsilon(x) / (e \epsilon) \le \delta_{X_\epsilon}(x)$. -/
theorem conformalDensity_div_exp_mul_le_distToMetricBoundary [CompleteSpace X] (p : X) {ε : ℝ}
    (hε : 0 < ε) (hinc : ¬ CompleteSpace (ConformalDeformation p ε)) (x : X) :
    conformalDensity p ε x / (Real.exp 1 * ε) ≤
      distToMetricBoundary (ConformalDeformation.ofPoint x : ConformalDeformation p ε) := by
  let x_c : UniformSpace.Completion (ConformalDeformation p ε) :=
    (ConformalDeformation.ofPoint x : ConformalDeformation p ε)
  refine le_distToMetricBoundary_of_forall hinc fun z ↦ ?_
  obtain ⟨v, hv_cauchy, hv_not, hv_lim⟩ := exists_cauchySeq_tendsto_of_metricBoundary z
  let u : ℕ → X := fun n ↦ (v n).toPoint
  have hv_eq : v = fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε) :=
    funext fun _ ↦ rfl
  rw [hv_eq] at hv_cauchy hv_not
  have hdist_x : Tendsto (fun n ↦ dist x (u n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [dist_triangle p x (u n)])
      (tendsto_atTop_add_const_right atTop (-dist p x)
        (tendsto_dist_atTop_of_cauchySeq_not_tendsto p hε hv_cauchy hv_not))
  have hev : ∀ᶠ n in atTop,
      conformalDensity p ε x / (Real.exp 1 * ε) ≤ dist x_c (v n : _) := by
    refine ((tendsto_atTop.mp hdist_x) (1 / ε + 1)).mono fun n hn ↦ ?_
    rw [show dist x_c (v n : _) = dist (ConformalDeformation.ofPoint x : ConformalDeformation p ε)
      (v n) from UniformSpace.Completion.dist_eq _ _, hv_eq, dist_conformalDeformation]
    exact conformalDist_ge_of_dist_gt_inv isRectifiablyConnected_of_isLengthSpace p hε (by linarith)
  exact ge_of_tendsto
    (((UniformSpace.Completion.continuous_dist continuous_const continuous_id).tendsto z.1).comp
      hv_lim) hev
/-- Gromov-hyperbolic specialization of `conformalDensity_div_exp_mul_le_distToMetricBoundary`. -/
theorem conformalDensity_div_exp_mul_le_distToMetricBoundary_of_nonempty_gromovBoundary
    [CompleteSpace X] [Metric.IsGromovHyperbolic X] (p : X)
    (hne : Nonempty (Metric.GromovBoundary p)) {ε : ℝ} (hε : 0 < ε) (x : X) :
    conformalDensity p ε x / (Real.exp 1 * ε) ≤
      distToMetricBoundary (ConformalDeformation.ofPoint x : ConformalDeformation p ε) :=
  conformalDensity_div_exp_mul_le_distToMetricBoundary p hε
    (not_completeSpace_conformalDeformation p hne hε) x
end LengthSpaceRoads
end DeformedBoundaryAndRoads

/-! ### 5. Canonical Benchmark Examples and Completeness-Hypothesis Sharpness Witness -/

section BenchmarkWitnesses
/-- The Gromov boundary of $\mathbb{R}$ at $0$ is nonempty. -/
theorem nonempty_gromovBoundary_zero_real : Nonempty (Metric.GromovBoundary (0 : ℝ)) := by
  refine ⟨Metric.GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) fun M ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge M; refine ⟨N, fun m hm k hk ↦ ?_⟩
  have hgp : min (m : ℝ) (k : ℝ) ≤ Metric.gromovProduct (0 : ℝ) (m : ℝ) (k : ℝ) := by
    have heq := Metric.gromovProduct_eq (0 : ℝ) (m : ℝ) (k : ℝ)
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg k)] at heq
    rcases le_total (m : ℝ) (k : ℝ) with hmk | hkm
    · rw [min_eq_left hmk]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmk)] at heq; linarith
    · rw [min_eq_right hkm]; rw [abs_of_nonneg (sub_nonneg.mpr hkm)] at heq; linarith
  exact (le_min (hN.trans (Nat.cast_le.mpr hm)) (hN.trans (Nat.cast_le.mpr hk))).trans hgp
/-- Concrete benchmark on $\mathbb{R}$: `ConformalDeformation (0 : ℝ) 1` is bounded and incomplete,
and satisfies $\rho_1(x) / e \le \delta_{\mathbb{R}_1}(x)$ for all $x \in \mathbb{R}$. -/
theorem conformalDeformation_real_benchmark :
    BoundedSpace (ConformalDeformation (0 : ℝ) 1) ∧
      ¬ CompleteSpace (ConformalDeformation (0 : ℝ) 1) ∧
      ∀ x : ℝ, conformalDensity (0 : ℝ) 1 x / Real.exp 1 ≤
        distToMetricBoundary (ConformalDeformation.ofPoint x : ConformalDeformation (0 : ℝ) 1) :=
  ⟨boundedSpace_conformalDeformation (0 : ℝ) one_pos,
    not_completeSpace_conformalDeformation (0 : ℝ) nonempty_gromovBoundary_zero_real one_pos,
    fun x ↦ by
      simpa only [mul_one] using
        conformalDensity_div_exp_mul_le_distToMetricBoundary_of_nonempty_gromovBoundary
          (0 : ℝ) nonempty_gromovBoundary_zero_real one_pos x⟩
private noncomputable def ioiSegment (x y : Ioi (0 : ℝ)) (t : ℝ) : Ioi (0 : ℝ) :=
  if ht : t ∈ Icc (0 : ℝ) 1 then ⟨(1 - t) * x.1 + t * y.1, mem_Ioi.mpr <| by
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]; exact x.2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) x.2.le) (mul_pos hpos y.2)⟩
  else x
private lemma isGeodesicSegment_ioiSegment (x y : Ioi (0 : ℝ)) :
    TauCeti.IsGeodesicSegment (ioiSegment x y) x y where
  source := by dsimp only [ioiSegment]; rw [dite_eq_left ⟨le_rfl, zero_le_one⟩]; ext; simp
  target := by dsimp only [ioiSegment]; rw [dite_eq_left ⟨zero_le_one, le_rfl⟩]; ext; simp
  dist_eq s hs t ht := by
    dsimp only [ioiSegment]; rw [dite_eq_left hs, dite_eq_left ht, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq]; dsimp only
    rw [show ((1 - s) * x.1 + s * y.1) - ((1 - t) * x.1 + t * y.1) = (s - t) * (y.1 - x.1)
      by ring, abs_mul, abs_sub_comm x.1 y.1]
namespace IoiZero
/-- The open half-line $(0, \infty)$ is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
scoped instance instIsGeodesicSpaceIoiZero : TauCeti.IsGeodesicSpace (Ioi (0 : ℝ)) :=
  ⟨fun x y ↦ ⟨ioiSegment x y, isGeodesicSegment_ioiSegment x y⟩⟩
end IoiZero
open scoped IoiZero
private lemma not_completeSpace_Ioi_zero : ¬ CompleteSpace (Ioi (0 : ℝ)) := fun hcomp ↦ by
  let u : ℕ → Ioi (0 : ℝ) := fun n ↦ ⟨1 / ((n : ℝ) + 1), mem_Ioi.mpr (by positivity)⟩
  have hu_lim_R : Tendsto (fun n ↦ (u n).1) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun r hr ↦ by
    simpa only [Subtype.dist_eq] using Metric.cauchySeq_iff.mp hu_lim_R.cauchySeq r hr :
    CauchySeq u)
  exact w.2.ne' (tendsto_nhds_unique ((continuous_subtype_val.tendsto w).comp hw) hu_lim_R)
/-- On $X = (0, \infty)$, the distance to the metric boundary is $\delta_{(0, \infty)}(x) = x$. -/
theorem distToMetricBoundary_Ioi_eq (x : Ioi (0 : ℝ)) : distToMetricBoundary x = x.1 := by
  have hfor : ∀ z : MetricBoundary (Ioi (0 : ℝ)),
      dist (x : UniformSpace.Completion (Ioi (0 : ℝ))) z.1 = x.1 := fun z ↦ by
    obtain ⟨u, hu_c, hu_not, hu_lim⟩ := exists_cauchySeq_tendsto_of_metricBoundary z
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun r hr ↦ by
      simpa only [Subtype.dist_eq] using Metric.cauchySeq_iff.mp hu_c r hr :
      CauchySeq (fun n ↦ (u n).1))
    have hL0 : L = 0 := (eq_or_lt_of_le (ge_of_tendsto' hL fun n ↦ (u n).2.le)).elim Eq.symm
      fun hpos ↦ absurd (tendsto_subtype_rng.mpr hL) (hu_not ⟨L, hpos⟩)
    rw [hL0] at hL
    have h3 : Tendsto (fun n ↦ |x.1 - (u n).1|) atTop (𝓝 |x.1 - 0|) :=
      ((continuous_const.sub continuous_id).abs.tendsto 0).comp hL
    rw [sub_zero, abs_of_pos x.2] at h3
    exact tendsto_nhds_unique
      (((UniformSpace.Completion.continuous_dist continuous_const continuous_id).tendsto z.1).comp
        hu_lim) (h3.congr fun n ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [UniformSpace.Completion.dist_eq, Subtype.dist_eq, Real.dist_eq])
  obtain ⟨z₀⟩ := nonempty_metricBoundary_iff_not_completeSpace.mpr not_completeSpace_Ioi_zero
  exact le_antisymm ((distToMetricBoundary_le_dist x z₀).trans_eq (hfor z₀))
    (le_distToMetricBoundary_of_forall not_completeSpace_Ioi_zero fun z ↦ (hfor z).symm.le)
/-- The open half-line $(0, \infty)$ is a $1$-uniform metric space. -/
theorem isUniformMetricSpace_one_Ioi : IsUniformMetricSpace 1 (Ioi (0 : ℝ)) := by
  refine ⟨le_rfl, isRectifiablyConnected_of_isLengthSpace, not_completeSpace_Ioi_zero, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · refine ⟨fun _ ↦ x, IsArc.const x, (IsShortArc.const zero_le_one x).isRectifiableCurve,
      by simp, fun t _ ↦ ?_⟩
    rw [show Metric.affineSubcurve (fun _ : ℝ ↦ x) 0 t = fun _ ↦ x from rfl, arcLength_const,
      one_mul]
    exact (min_le_left _ _).trans (distToMetricBoundary_nonneg x)
  · let γ := ioiSegment x y; have hγ := isGeodesicSegment_ioiSegment x y
    have hrect : Metric.IsRectifiableCurve γ :=
      ⟨hγ.continuousOn, by rw [BoundedVariationOn, hγ.eVariationOn_eq]; exact edist_ne_top x y⟩
    have hinj : InjOn γ (Icc 0 1) := fun s hs t ht hst ↦ by
      have hd := hγ.dist_eq s hs t ht; dsimp only [γ] at hst; rw [hst, dist_self] at hd
      exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right
        (dist_pos.mpr hne).ne'))
    have hlen : arcLength γ = dist x y := by rw [arcLength_def, hγ.eVariationOn_eq, ← dist_edist]
    refine ⟨γ, ⟨hγ.isCurveJoining, Or.inl ⟨hne, hinj⟩⟩, hrect, by rw [hlen, one_mul], fun t ht ↦ ?_⟩
    rw [arcLength_def, Metric.eVariationOn_affineSubcurve_eq, uIcc_of_le ht.1,
      hγ.eVariationOn_eq_edist ⟨le_rfl, zero_le_one⟩ ht ht.1, ← dist_edist, hγ.source,
      hγ.dist_source_apply ht, arcLength_def, Metric.eVariationOn_affineSubcurve_eq,
      uIcc_of_le ht.2, hγ.eVariationOn_eq_edist ht ⟨zero_le_one, le_rfl⟩ ht.2, ← dist_edist,
      hγ.target, hγ.dist_apply_target ht, one_mul, distToMetricBoundary_Ioi_eq]
    have hval : (γ t).1 = (1 - t) * x.1 + t * y.1 := by
      dsimp only [γ, ioiSegment]; rw [dite_eq_left ht]
    rw [hval, Subtype.dist_eq, Real.dist_eq]
    rcases le_total x.1 y.1 with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (min_le_left _ _).trans
        (by linarith [mul_nonneg ht.1 x.2.le, mul_nonneg (sub_nonneg.mpr ht.2) x.2.le])
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (min_le_right _ _).trans
        (by linarith [mul_nonneg ht.1 y.2.le, mul_nonneg (sub_nonneg.mpr ht.2) y.2.le])
/-- **Completeness-Hypothesis Sharpness Witness on $(0, \infty)$**: $X = (0, \infty)$ is an
unbounded, intrinsic, $0$-hyperbolic space with nonempty Gromov boundary, yet without
`[CompleteSpace X]` there exist $p \in X$, $\epsilon > 0$, and $x \in X$ with
$\delta_{X_\epsilon}(x) < \rho_\epsilon(x) / (e \epsilon)$. -/
theorem exists_distToMetricBoundary_lt_conformalDensity_div_on_Ioi :
    Metric.IsGromovHyperbolicWith 0 (Ioi (0 : ℝ)) ∧
      ¬ BoundedSpace (Ioi (0 : ℝ)) ∧
      Nonempty (Metric.GromovBoundary (⟨1, one_pos⟩ : Ioi (0 : ℝ))) ∧
      ∃ (p : Ioi (0 : ℝ)) (ε : ℝ) (x : Ioi (0 : ℝ)), 0 < ε ∧
        distToMetricBoundary (ConformalDeformation.ofPoint x : ConformalDeformation p ε) <
          conformalDensity p ε x / (Real.exp 1 * ε) := by
  let p : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  have hunbdd : ¬ BoundedSpace (Ioi (0 : ℝ)) := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp hbdd; obtain ⟨n, hn⟩ := exists_nat_ge (max C 0 + 2)
    have hd := hC p ⟨(n : ℝ) + 1, mem_Ioi.mpr (by positivity)⟩
    rw [Subtype.dist_eq, Real.dist_eq, show (1 : ℝ) - ((n : ℝ) + 1) = -(n : ℝ) by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)] at hd; linarith [le_max_left C 0]
  have hgb : Nonempty (Metric.GromovBoundary p) := by
    refine ⟨Metric.GromovBoundary.mk (fun n : ℕ ↦ (⟨(n : ℝ) + 1, mem_Ioi.mpr (by positivity)⟩ :
      Ioi (0 : ℝ))) fun M ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge M; refine ⟨N, fun m hm k hk ↦ ?_⟩
    have heq := Metric.gromovProduct_eq p ⟨(m : ℝ) + 1, mem_Ioi.mpr (by positivity)⟩
      ⟨(k : ℝ) + 1, mem_Ioi.mpr (by positivity)⟩
    simp only [p, Subtype.dist_eq, Real.dist_eq] at heq
    rw [show (1 : ℝ) - ((m : ℝ) + 1) = -(m : ℝ) by ring,
      show (1 : ℝ) - ((k : ℝ) + 1) = -(k : ℝ) by ring,
      show ((m : ℝ) + 1) - ((k : ℝ) + 1) = (m : ℝ) - (k : ℝ) by ring, abs_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg k)] at heq
    rcases le_total (m : ℝ) (k : ℝ) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at heq
      linarith [hN.trans (Nat.cast_le.mpr hm)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at heq; linarith [hN.trans (Nat.cast_le.mpr hk)]
  let x : Ioi (0 : ℝ) := ⟨1 / 20, mem_Ioi.mpr (by positivity)⟩
  refine ⟨Metric.isGromovHyperbolicWith_zero_real.subtype (fun r : ℝ ↦ 0 < r), hunbdd, hgb,
    p, 1, x, one_pos, ?_⟩
  have hcd_le : ∀ a b : Ioi (0 : ℝ), conformalDist p 1 a b ≤ dist a b := fun a b ↦ by
    have hγ := isGeodesicSegment_ioiSegment a b
    have hr : Metric.IsRectifiableCurve (ioiSegment a b) :=
      ⟨hγ.continuousOn, by rw [BoundedVariationOn, hγ.eVariationOn_eq]; exact edist_ne_top a b⟩
    refine (conformalDist_le_toReal_curveLIntegral p 1 hγ.isCurveJoining hr).trans ?_
    have h1 : MeasureTheory.curveLIntegral (conformalDensity p 1) (ioiSegment a b) ≤
        ENNReal.ofReal (arcLength (ioiSegment a b)) := by
      rw [curveLIntegral_eq_lintegral_arcLengthParam hr]
      refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal 1) measurableSet_Icc fun _ _ ↦
        ENNReal.ofReal_le_ofReal (conformalDensity_le_one p zero_le_one _)).trans ?_
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      ((ENNReal.toReal_ofReal (arcLength_nonneg _)).trans
        (by rw [arcLength_def, hγ.eVariationOn_eq, ← dist_edist]))
  let u : ℕ → Ioi (0 : ℝ) := fun n ↦ ⟨1 / ((n : ℝ) + 20), mem_Ioi.mpr (by positivity)⟩
  let v : ℕ → ConformalDeformation p 1 := fun n ↦ .ofPoint (u n)
  have hu_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 19)).congr fun n ↦ by
      dsimp only [Function.comp_apply, u]; push_cast; ring
  have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun η hη ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq η hη
    ⟨N, fun m hm k hk ↦ (hcd_le (u m) (u k)).trans_lt (hN m hm k hk)⟩
  have hv_not : ∀ w : ConformalDeformation p 1, ¬ Tendsto v atTop (𝓝 w) := fun w hw ↦
    w.toPoint.2.ne' (tendsto_nhds_unique ((continuous_subtype_val.tendsto w.toPoint).comp
      (((continuous_toPoint p 1).tendsto w).comp hw)) hu_lim)
  obtain ⟨z, hz_lim⟩ := exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hv_cauchy hv_not
  have hdist_z : distToMetricBoundary (ConformalDeformation.ofPoint x : ConformalDeformation p 1) ≤
      1 / 20 := by
    refine (distToMetricBoundary_le_dist _ z).trans (le_of_tendsto
      (((UniformSpace.Completion.continuous_dist continuous_const continuous_id).tendsto z.1).comp
        hz_lim) (Filter.Eventually.of_forall fun n ↦ ?_))
    dsimp only [Function.comp_apply, id_eq]
    rw [UniformSpace.Completion.dist_eq, dist_conformalDeformation]
    refine (hcd_le x (u n)).trans ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])))]
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 20) by positivity]
  have h16 : 1 / 16 ≤ conformalDensity p 1 x / (Real.exp 1 * 1) := by
    have hexp_eq : conformalDensity p 1 x / (Real.exp 1 * 1) = Real.exp (-39 / 20) := by
      rw [conformalDensity_def, mul_one, ← Real.exp_sub]; congr 1
      simp only [x, p, Subtype.dist_eq, Real.dist_eq]; norm_num
    rw [hexp_eq]
    have hpow : (1 / 2 : ℝ) ^ 4 ≤ (Real.exp (-1 / 2)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (-1 / 2)]) 4
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    exact hpow.trans (Real.exp_le_exp.mpr (by norm_num))
  linarith
end BenchmarkWitnesses

end Papers.arxiv_2411_00906
