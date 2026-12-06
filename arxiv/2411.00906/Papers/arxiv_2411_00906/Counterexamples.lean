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

import Papers.arxiv_2411_00906.ShortArcsAndRoads
public import Papers.arxiv_2411_00906.BoundaryMetametric
public import Papers.arxiv_2411_00906.ConformalDeformation
public import Papers.arxiv_2411_00906.GehringHayman

/-!
# Hypothesis-Sharpness Counterexamples for Uniformization and Boundary Identification

This module constructs three explicit geometric metric spaces under standard Lean axioms that
satisfy every standing assumption of Allu and Jose, *Uniformization of intrinsic Gromov hyperbolic
spaces* (`arXiv:2411.00906v1`) — each is an unbounded (`¬ BoundedSpace`), geodesic
(`TauCeti.IsGeodesicSpace`, hence intrinsic `TauCeti.IsLengthSpace`), $0$-hyperbolic
(`Metric.IsGromovHyperbolicWith 0`, hence `Metric.IsGromovHyperbolic`) metric space — and establish
that the hypotheses `[CompleteSpace X]` and `Nonempty (Metric.GromovBoundary p)` made explicit in
our formalization are mathematically necessary:

1. **Open half-line `OpenHalfLine := Set.Ioi (0 : ℝ)`** (`¬ CompleteSpace`, nonempty singleton
   Gromov boundary $\delta_\infty (0, \infty) = \{+\infty\}$): for every basepoint $p, o \in (0,
   \infty)$ and every $\epsilon > 0$, `GromovBoundaryTheta o ε` is a subsingleton while
   `DeformedMetricBoundary p ε` contains at least two distinct points (arising from $0^+$ and
   $+\infty$). Consequently, no surjection, bijection, or quasi-isometric identification exists
   between $(\delta_\infty X, \theta_{\epsilon, o})$ and $(\delta_\epsilon X, d_\epsilon)$.
2. **Punctured metric comb `PuncturedComb`** inside the quarter-plane jungle-river $\mathbb{R}$-tree
   `HalfJungleRiver` (`¬ CompleteSpace`, nonempty Gromov boundary): half-open vertical teeth at
   $s = n + 1$ of height $< 2 / (n + 1)$ place deformed metric boundary points within
   $O(\rho_\epsilon(z_n) / (n + 1))$ of the spine junctions $z_n$, whereas every curve from
   $(0, 0)$ to $(2(n + 1), 0)$ passes through $z_n$ with both deformed subcurve lengths
   $\ge \rho_\epsilon(z_n) / (e \epsilon)$. Thus $X_\epsilon$ is not $A$-uniform for any
   $\epsilon > 0$ and any $A \ge 1$.
3. **Unbounded star of finite rays `FiniteRayStar`** (`CompleteSpace`, empty Gromov boundary
   $\delta_\infty X = \emptyset$): gluing rays of length $n + 1$ ($n \in \mathbb{N}$) at a common
   root yields a complete, unbounded, geodesic $0$-hyperbolic tree with empty Gromov boundary. For
   every basepoint $p$ and $\epsilon > 0$, `ConformalDeformation p ε` is complete, so $X_\epsilon$
   has empty metric boundary and is not $A$-uniform for any $A \ge 1$.

## Main declarations

- `Papers.arxiv_2411_00906.OpenHalfLine`, `Papers.arxiv_2411_00906.openHalfLineBase`,
  `Papers.arxiv_2411_00906.not_boundedSpace_Ioi_zero`,
  `Papers.arxiv_2411_00906.isGromovHyperbolicWith_zero_Ioi`,
  `Papers.arxiv_2411_00906.nonempty_gromovBoundary_Ioi`,
  `Papers.arxiv_2411_00906.subsingleton_gromovBoundary_Ioi`,
  `Papers.arxiv_2411_00906.nontrivial_deformedMetricBoundary_Ioi`,
  `Papers.arxiv_2411_00906.no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi`,
  `Papers.arxiv_2411_00906.isEmpty_equiv_gromovBoundaryTheta_deformedMetricBoundary_Ioi`,
  `Papers.arxiv_2411_00906.no_quasiIsometry_identification_Ioi`.
- `Papers.arxiv_2411_00906.HalfJungleRiver`,
  `Papers.arxiv_2411_00906.isGromovHyperbolicWith_zero_halfJungleRiver`,
  `Papers.arxiv_2411_00906.PuncturedComb`, `Papers.arxiv_2411_00906.puncturedCombBase`,
  `Papers.arxiv_2411_00906.instIsGeodesicSpacePuncturedComb`,
  `Papers.arxiv_2411_00906.not_boundedSpace_puncturedComb`,
  `Papers.arxiv_2411_00906.isGromovHyperbolicWith_zero_puncturedComb`,
  `Papers.arxiv_2411_00906.nonempty_gromovBoundary_puncturedComb`,
  `Papers.arxiv_2411_00906.not_isUniformMetricSpace_conformalDeformation_puncturedComb`.
- `Papers.arxiv_2411_00906.FiniteRayStar`,
  `Papers.arxiv_2411_00906.instCompleteSpaceFiniteRayStar`,
  `Papers.arxiv_2411_00906.instIsGeodesicSpaceFiniteRayStar`,
  `Papers.arxiv_2411_00906.not_boundedSpace_finiteRayStar`,
  `Papers.arxiv_2411_00906.isGromovHyperbolicWith_zero_finiteRayStar`,
  `Papers.arxiv_2411_00906.isEmpty_gromovBoundary_finiteRayStar`,
  `Papers.arxiv_2411_00906.completeSpace_conformalDeformation_finiteRayStar`,
  `Papers.arxiv_2411_00906.isEmpty_deformedMetricBoundary_finiteRayStar`,
  `Papers.arxiv_2411_00906.not_isUniformMetricSpace_conformalDeformation_finiteRayStar`.
- `Papers.arxiv_2411_00906.counterexample_boundary_identification_without_completeness`,
  `Papers.arxiv_2411_00906.counterexample_uniformization_without_completeness`,
  `Papers.arxiv_2411_00906.counterexample_uniformization_empty_gromovBoundary`.

## Source correspondence

Citing `main.tex` (`arXiv:2411.00906v1`):
- §1, Theorem 1.2 (lines 151–153), §2.5 standing unboundedness assumption (line 231),
  and §3 proof steps at line 422 and eq. (3.1) (lines 438–440):
  `PuncturedComb`, `not_isUniformMetricSpace_conformalDeformation_puncturedComb`,
  `counterexample_uniformization_without_completeness`, `FiniteRayStar`,
  `completeSpace_conformalDeformation_finiteRayStar`,
  `not_isUniformMetricSpace_conformalDeformation_finiteRayStar`,
  `counterexample_uniformization_empty_gromovBoundary`.
- §1, Theorem 1.3 (lines 155–157) and §3 surjectivity step (line 571):
  `OpenHalfLine`, `subsingleton_gromovBoundary_Ioi`, `nontrivial_deformedMetricBoundary_Ioi`,
  `no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi`,
  `no_quasiIsometry_identification_Ioi`,
  `counterexample_boundary_identification_without_completeness`.

## Formalization Notes

1. **Completeness hypothesis in Theorem 1.3 (`main.tex` lines 155–157 & line 571)**: Surjectivity
   of the boundary map $\delta_\infty X \to \delta_\epsilon X$ requires `[CompleteSpace X]` so that
   $d_\epsilon$-Cauchy sequences without limit in $X$ escape to infinity rather than approaching
   $\delta X = \overline{X} \setminus X$. On $X = (0, \infty)$, $\delta_\infty X$ is a singleton
   whereas $\delta_\epsilon X$ has at least two points (`nontrivial_deformedMetricBoundary_Ioi`),
   precluding any surjection $\delta_\infty X \to \delta_\epsilon X$.
2. **Completeness hypothesis in Theorem 1.2 (`main.tex` lines 151–153 & eq. (3.1) at lines
   438–440)**: On the incomplete geodesic $0$-hyperbolic space `PuncturedComb` (with nonempty
   Gromov boundary), the conformal deformation $X_\epsilon$ is not $A$-uniform for any $\epsilon >
   0$ and any $A \ge 1$ (`not_isUniformMetricSpace_conformalDeformation_puncturedComb`).
3. **Nonempty Gromov boundary hypothesis in Theorem 1.2 (`main.tex` lines 151–153 & line 422)**:
   Unboundedness, completeness, geodesicity, and $0$-hyperbolicity without properness do not imply
   $\delta_\infty X \ne \emptyset$. On `FiniteRayStar`, $\delta_\infty X = \emptyset$ and
   $X_\epsilon$ is complete (`completeSpace_conformalDeformation_finiteRayStar`), so $X_\epsilon$
   cannot satisfy the incompleteness requirement of Definition 2.1 (`IsUniformMetricSpace`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_00906

/-! ### 0. Geodesic Conformal-Distance and Piecewise Unit-Speed Helpers -/

section GeodesicHelpers

private lemma conformalDist_le_dist_of_isGeodesicSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (p : X) {ε : ℝ} (hε : 0 ≤ ε) (a b : X) :
    conformalDist p ε a b ≤ dist a b := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  have hrect : Metric.IsRectifiableCurve γ :=
    ⟨hγ.continuousOn, by rw [BoundedVariationOn, hγ.eVariationOn_eq]; exact edist_ne_top a b⟩
  refine (conformalDist_le_toReal_curveLIntegral p ε hγ.isCurveJoining hrect).trans ?_
  have hle : MeasureTheory.curveLIntegral (conformalDensity p ε) γ ≤
      ENNReal.ofReal (arcLength γ) := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hrect]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal 1) measurableSet_Icc fun _ _ ↦
      ENNReal.ofReal_le_ofReal (conformalDensity_le_one p hε _)).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    ((ENNReal.toReal_ofReal (arcLength_nonneg γ)).trans
      (by rw [arcLength_def, hγ.eVariationOn_eq, ← dist_edist]))

private lemma conformalDist_le_conformalDensity_mul_exp_mul_dist {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (p : X) {ε : ℝ} (hε : 0 ≤ ε) (a b : X) :
    conformalDist p ε a b ≤ conformalDensity p ε a * Real.exp (ε * dist a b) * dist a b := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  have hrect : Metric.IsRectifiableCurve γ :=
    ⟨hγ.continuousOn, by rw [BoundedVariationOn, hγ.eVariationOn_eq]; exact edist_ne_top a b⟩
  have hlen : arcLength γ = dist a b := by rw [arcLength_def, hγ.eVariationOn_eq, ← dist_edist]
  let M := conformalDensity p ε a * Real.exp (ε * dist a b)
  have hM0 : 0 ≤ M := mul_nonneg (conformalDensity_nonneg p ε a) (Real.exp_nonneg _)
  refine (conformalDist_le_toReal_curveLIntegral p ε hγ.isCurveJoining hrect).trans ?_
  have hle : MeasureTheory.curveLIntegral (conformalDensity p ε) γ ≤
      ENNReal.ofReal (M * arcLength γ) := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hrect]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal M) measurableSet_Icc fun s hs ↦
      ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have ha0 := arcLengthParam_zero hγ.isCurveJoining hrect
      have h1 := dist_arcLengthParam_le hrect hs ⟨le_rfl, arcLength_nonneg γ⟩
      rw [ha0, sub_zero, abs_of_nonneg hs.1] at h1
      have hd : dist (arcLengthParam γ s) a ≤ dist a b := h1.trans (hs.2.trans_eq hlen)
      exact (conformalDensity_le_mul_exp p hε (arcLengthParam γ s) a).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hε))
          (conformalDensity_nonneg p ε a))
    · rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hM0]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    ((ENNReal.toReal_ofReal (mul_nonneg hM0 (arcLength_nonneg γ))).trans (by rw [hlen]))

private lemma dist_le_sub_of_two_pieces {X : Type*} [PseudoMetricSpace X] {c : ℝ → X}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : ∀ u ∈ Icc a m, ∀ v ∈ Icc a m, u ≤ v → dist (c u) (c v) ≤ v - u)
    (h2 : ∀ u ∈ Icc m b, ∀ v ∈ Icc m b, u ≤ v → dist (c u) (c v) ≤ v - u)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    dist (c u) (c v) ≤ v - u := by
  rcases le_total v m with hvm | hmv
  · exact h1 u ⟨hu.1, huv.trans hvm⟩ v ⟨hv.1, hvm⟩ huv
  · rcases le_total m u with hmu | hum
    · exact h2 u ⟨hmu, hu.2⟩ v ⟨hmu.trans huv, hv.2⟩ huv
    · linarith [h1 u ⟨hu.1, hum⟩ m ⟨ham, le_rfl⟩ hum,
        h2 m ⟨le_rfl, hmb⟩ v ⟨hmv, hv.2⟩ hmv, dist_triangle (c u) (c m) (c v)]

private lemma dist_le_sub_of_three_pieces {X : Type*} [PseudoMetricSpace X] {c : ℝ → X}
    {a m₁ m₂ b : ℝ} (ham₁ : a ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂b : m₂ ≤ b)
    (h1 : ∀ u ∈ Icc a m₁, ∀ v ∈ Icc a m₁, u ≤ v → dist (c u) (c v) ≤ v - u)
    (h2 : ∀ u ∈ Icc m₁ m₂, ∀ v ∈ Icc m₁ m₂, u ≤ v → dist (c u) (c v) ≤ v - u)
    (h3 : ∀ u ∈ Icc m₂ b, ∀ v ∈ Icc m₂ b, u ≤ v → dist (c u) (c v) ≤ v - u)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    dist (c u) (c v) ≤ v - u :=
  dist_le_sub_of_two_pieces (ham₁.trans hm₁₂) hm₂b
    (fun _ hx _ hy hxy ↦ dist_le_sub_of_two_pieces ham₁ hm₁₂ h1 h2 hx hy hxy)
    h3 hu hv huv

end GeodesicHelpers

/-! ### 1. Counterexample 1: Open Half-Line $(0, \infty)$ Refuting Boundary Identification -/

section OpenHalfLineCounterexample

open scoped IoiZero

/-- The open positive half-line $(0, \infty) \subset \mathbb{R}$, an incomplete, unbounded,
geodesic, $0$-hyperbolic metric space with singleton Gromov boundary $\{+\infty\}$. -/
abbrev OpenHalfLine : Type := Ioi (0 : ℝ)

/-- Canonical basepoint $1 \in (0, \infty)$. -/
@[expose] def openHalfLineBase : Ioi (0 : ℝ) := ⟨1, one_pos⟩
/-- Definitional equation for `openHalfLineBase`. -/
theorem openHalfLineBase_def : openHalfLineBase = (⟨1, one_pos⟩ : Ioi (0 : ℝ)) := rfl
/-- Underlying real value of `openHalfLineBase`. -/
@[simp, grind =] theorem coe_openHalfLineBase : (openHalfLineBase : ℝ) = 1 := rfl
/-- The open half-line $(0, \infty)$ is unbounded (`¬ BoundedSpace`). -/
theorem not_boundedSpace_Ioi_zero : ¬ BoundedSpace (Ioi (0 : ℝ)) :=
  exists_distToMetricBoundary_lt_conformalDensity_div_on_Ioi.2.1
/-- The open half-line $(0, \infty)$ is $0$-hyperbolic in the sense of Gromov. -/
theorem isGromovHyperbolicWith_zero_Ioi : Metric.IsGromovHyperbolicWith 0 (Ioi (0 : ℝ)) :=
  Metric.isGromovHyperbolicWith_zero_real.subtype fun r : ℝ ↦ 0 < r
/-- The Gromov boundary of $(0, \infty)$ at `openHalfLineBase` is nonempty. -/
theorem nonempty_gromovBoundary_Ioi : Nonempty (Metric.GromovBoundary openHalfLineBase) :=
  exists_distToMetricBoundary_lt_conformalDensity_div_on_Ioi.2.2.1
/-- The Gromov boundary of $(0, \infty)$ is nonempty at every basepoint $o \in (0, \infty)$. -/
theorem nonempty_gromovBoundary_Ioi_of_basepoint (o : Ioi (0 : ℝ)) :
    Nonempty (Metric.GromovBoundary o) :=
  let ⟨ξ⟩ := nonempty_gromovBoundary_Ioi
  ⟨Metric.gromovBoundaryChangeBasepoint openHalfLineBase o ξ⟩

private lemma tendsto_coe_atTop_of_isGromovSeq_Ioi {o : Ioi (0 : ℝ)} {u : ℕ → Ioi (0 : ℝ)}
    (hu : Metric.IsGromovSeq o u) : Tendsto (fun n ↦ (u n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-o.1) hu.tendsto_dist_atTop)
  have ho : 0 < o.1 := o.2; have hun : 0 < (u n).1 := (u n).2
  have hd : dist o (u n) ≤ o.1 + (u n).1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- At every basepoint $o \in (0, \infty)$, the sequential Gromov boundary
`Metric.GromovBoundary o` is a subsingleton (every Gromov sequence diverges to $+\infty$). -/
theorem subsingleton_gromovBoundary_Ioi (o : Ioi (0 : ℝ)) :
    Subsingleton (Metric.GromovBoundary o) := by
  refine ⟨fun ξ η ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨v, hv, rfl⟩ := η.exists_rep
  rw [Metric.GromovBoundary.mk_eq_mk_iff]; intro M
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp (tendsto_coe_atTop_of_isGromovSeq_Ioi hu))
    (max M 0 + o.1)
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp (tendsto_coe_atTop_of_isGromovSeq_Ioi hv))
    (max M 0 + o.1)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hum : max M 0 + o.1 ≤ (u m).1 := hN₁ m ((le_max_left _ _).trans hm)
  have hvn : max M 0 + o.1 ≤ (v n).1 := hN₂ n ((le_max_right _ _).trans hn)
  have hgp := Metric.gromovProduct_eq o (u m) (v n)
  simp only [Subtype.dist_eq, Real.dist_eq] at hgp
  rw [abs_sub_comm o.1 (u m).1, abs_of_nonneg (by linarith [le_max_right M 0]),
    abs_sub_comm o.1 (v n).1, abs_of_nonneg (by linarith [le_max_right M 0])] at hgp
  rcases le_total (u m).1 (v n).1 with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith [le_max_left M 0]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith [le_max_left M 0]

/-- At every basepoint $o \in (0, \infty)$ and parameter $\epsilon \in \mathbb{R}$,
`GromovBoundaryTheta o ε` is a subsingleton. -/
theorem subsingleton_gromovBoundaryTheta_Ioi (o : Ioi (0 : ℝ)) (ε : ℝ) :
    Subsingleton (GromovBoundaryTheta o ε) := by
  have := subsingleton_gromovBoundary_Ioi o
  exact (GromovBoundaryTheta.equivBoundary o ε).subsingleton

/-- For every $\epsilon > 0$ and basepoint $p \in (0, \infty)$, the deformed metric boundary
`DeformedMetricBoundary p ε` has at least two distinct points (arising from sequences approaching
$0^+$ and escaping to $+\infty$). -/
theorem nontrivial_deformedMetricBoundary_Ioi {ε : ℝ} (hε : 0 < ε) (p : Ioi (0 : ℝ)) :
    Nontrivial (DeformedMetricBoundary p ε) := by
  let u_zero : ℕ → Ioi (0 : ℝ) := fun n ↦ ⟨1 / ((n : ℝ) + 2), mem_Ioi.mpr (by positivity)⟩
  let v_zero : ℕ → ConformalDeformation p ε := fun n ↦ .ofPoint (u_zero n)
  have hu_zero_lim : Tendsto (fun n ↦ (u_zero n).1) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply, u_zero]; push_cast; ring
  have hv_zero_cauchy : CauchySeq v_zero := Metric.cauchySeq_iff.mpr fun η hη ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_zero_lim.cauchySeq η hη
    ⟨N, fun m hm k hk ↦
      (conformalDist_le_dist_of_isGeodesicSpace p hε.le (u_zero m) (u_zero k)).trans_lt
        (hN m hm k hk)⟩
  have hv_zero_not : ∀ w : ConformalDeformation p ε, ¬ Tendsto v_zero atTop (𝓝 w) := fun w hw ↦
    w.toPoint.2.ne' (tendsto_nhds_unique ((continuous_subtype_val.tendsto w.toPoint).comp
      (((continuous_toPoint p ε).tendsto w).comp hw)) hu_zero_lim)
  obtain ⟨z_zero, hz_zero⟩ :=
    exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hv_zero_cauchy hv_zero_not
  obtain ⟨ζ⟩ := nonempty_gromovBoundary_Ioi_of_basepoint p
  obtain ⟨α, u_inf, hroad⟩ := exists_isRoadToBoundary isGromovHyperbolicWith_zero_Ioi p p ζ one_pos
  obtain ⟨hv_inf_cauchy, hv_inf_not⟩ := cauchySeq_conformalDeformation_of_isRoad hroad.isRoad hε
  obtain ⟨z_inf, hz_inf⟩ :=
    exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hv_inf_cauchy hv_inf_not
  refine ⟨z_zero, z_inf, fun heq ↦ ?_⟩
  have hdist_zero : dist z_zero z_inf = 0 := by rw [heq, dist_self]
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp
    (tendsto_coe_atTop_of_isGromovSeq_Ioi (hroad.isRoad.isGromovSeq p))) 2
  let c : ℝ := Real.exp (-ε * (p.1 + 1)) * Real.exp (-1) * min 1 (1 / ε)
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (lt_min one_pos (by positivity))
  have hev : ∀ᶠ n in atTop,
      c ≤ dist (v_zero n : UniformSpace.Completion (ConformalDeformation p ε))
        (.ofPoint (u_inf n) : ConformalDeformation p ε) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [UniformSpace.Completion.dist_eq, dist_conformalDeformation,
      ConformalDeformation.toPoint_ofPoint]
    have hu0_pos : 0 < (u_zero n).1 := (u_zero n).2; have hp_pos : 0 < p.1 := p.2
    have hu0_le : (u_zero n).1 ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hd_ge_one : 1 ≤ dist (u_zero n) (u_inf n) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith [hN n hn, hu0_le])]
      linarith [hN n hn, hu0_le]
    have hd_p : dist (u_zero n) p ≤ p.1 + 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hρ_ge : Real.exp (-ε * (p.1 + 1)) ≤ conformalDensity p ε (u_zero n) := by
      rw [conformalDensity_def, Real.exp_le_exp]; nlinarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hρ_ge (Real.exp_nonneg _))
      (min_le_min_right (1 / ε) hd_ge_one) (le_min zero_le_one (by positivity))
      (mul_nonneg (conformalDensity_nonneg p ε (u_zero n)) (Real.exp_nonneg _))).trans
      (conformalDist_ge_min isRectifiablyConnected_of_isLengthSpace p hε (u_zero n) (u_inf n))
  have hc_le : c ≤ dist z_zero z_inf := by
    rw [dist_metricBoundary]
    exact ge_of_tendsto
      ((UniformSpace.Completion.continuous_dist continuous_fst continuous_snd).tendsto
        (z_zero.1, z_inf.1) |>.comp (hz_zero.prodMk_nhds hz_inf)) hev
  linarith

/-- Without `[CompleteSpace X]`, no surjection exists from `GromovBoundaryTheta o ε` onto
`DeformedMetricBoundary p ε` on $X = (0, \infty)$ for any $p, o \in (0, \infty)$ and any
$\epsilon > 0$. -/
theorem no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi
    (p o : Ioi (0 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ f : GromovBoundaryTheta o ε → DeformedMetricBoundary p ε, Function.Surjective f := by
  have := subsingleton_gromovBoundaryTheta_Ioi o ε
  have := nontrivial_deformedMetricBoundary_Ioi hε p
  rintro ⟨f, hf⟩; exact not_subsingleton (DeformedMetricBoundary p ε) hf.subsingleton

/-- Without `[CompleteSpace X]`, the type of bijections between `GromovBoundaryTheta o ε` and
`DeformedMetricBoundary p ε` on $X = (0, \infty)$ is empty for every $\epsilon > 0$. -/
theorem isEmpty_equiv_gromovBoundaryTheta_deformedMetricBoundary_Ioi
    (p o : Ioi (0 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IsEmpty (GromovBoundaryTheta o ε ≃ DeformedMetricBoundary p ε) :=
  ⟨fun e ↦ no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi p o hε ⟨e, e.surjective⟩⟩

/-- Sharpness of `[CompleteSpace X]` for boundary quasi-isometric identification: on the incomplete
geodesic $0$-hyperbolic space $X = (0, \infty)$, the admissible Gehring–Hayman interval
$(0, \varepsilon_0(0, h)]$ is nonempty, and for every $\epsilon \in (0, \varepsilon_0(0, h)]$ there
is neither a surjection `GromovBoundaryTheta o ε → DeformedMetricBoundary p ε` nor any
quasi-isometry `DeformedMetricBoundary p ε → GromovBoundaryTheta o ε`. -/
theorem no_quasiIsometry_identification_Ioi (p o : Ioi (0 : ℝ)) (h : ℝ) :
    (Ioc 0 (gehringHaymanEps0 0 h)).Nonempty ∧
      ∀ ε (hε : ε ∈ Ioc 0 (gehringHaymanEps0 0 h)),
        let _ : MetricSpace (GromovBoundaryTheta o ε) :=
          metricSpaceGromovBoundaryTheta isGromovHyperbolicWith_zero_Ioi o hε.1 (by norm_num)
        (¬ ∃ f : GromovBoundaryTheta o ε → DeformedMetricBoundary p ε, Function.Surjective f) ∧
          ¬ ∃ (A : ℝ) (g : DeformedMetricBoundary p ε → GromovBoundaryTheta o ε),
            IsBiLipschitzQuasiIsometry A g := by
  refine ⟨⟨gehringHaymanEps0 0 h, gehringHaymanEps0_pos 0 h, le_rfl⟩, fun ε hε ↦ ?_⟩
  let _ : MetricSpace (GromovBoundaryTheta o ε) :=
    metricSpaceGromovBoundaryTheta isGromovHyperbolicWith_zero_Ioi o hε.1 (by norm_num)
  refine ⟨no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi p o hε.1, ?_⟩
  rintro ⟨A, g, hg⟩
  have := subsingleton_gromovBoundaryTheta_Ioi o ε
  obtain ⟨z₁, z₂, hne⟩ := nontrivial_deformedMetricBoundary_Ioi hε.1 p
  exact hne (hg.injective (Subsingleton.elim (g z₁) (g z₂)))

end OpenHalfLineCounterexample

/-! ### 2. Counterexample 2: `HalfJungleRiver` and `PuncturedComb` Refuting Uniformity -/

section PuncturedCombCounterexample

/-- Ambient quarter-plane jungle-river $\mathbb{R}$-tree $\{(s, t) \in \mathbb{R}^2 : s \ge 0,
t \ge 0\}$, where distinct vertical fibers communicate through the horizontal spine $\{t = 0\}$. -/
@[ext]
structure HalfJungleRiver where
  /-- Horizontal spine coordinate $s \ge 0$. -/
  s : ℝ
  /-- Vertical tooth coordinate $t \ge 0$. -/
  t : ℝ
  /-- Nonnegativity of the horizontal coordinate. -/
  hs : 0 ≤ s
  /-- Nonnegativity of the vertical coordinate. -/
  ht : 0 ≤ t

/-- `HalfJungleRiver` is canonically inhabited by the origin $(0, 0)$. -/
instance HalfJungleRiver.instInhabited : Inhabited HalfJungleRiver := ⟨⟨0, 0, le_rfl, le_rfl⟩⟩

/-- Jungle-river tree metric on `HalfJungleRiver`: vertical distance $|t_1 - t_2|$ along a common
fiber $s_1 = s_2$, and $t_1 + |s_1 - s_2| + t_2$ across distinct fibers $s_1 \ne s_2$. -/
noncomputable instance instMetricSpaceHalfJungleRiver : MetricSpace HalfJungleRiver where
  dist x y := if x.s = y.s then |x.t - y.t| else x.t + |x.s - y.s| + y.t
  dist_self x := by simp
  dist_comm x y := by
    by_cases hxy : x.s = y.s
    · rw [ite_eq_left hxy, ite_eq_left hxy.symm, abs_sub_comm]
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), abs_sub_comm]; ring
  dist_triangle x y z := by
    by_cases hxz : x.s = z.s
    · rw [ite_eq_left hxz]
      by_cases hxy : x.s = y.s
      · rw [ite_eq_left hxy, ite_eq_left (hxy.symm.trans hxz)]; exact abs_sub_le x.t y.t z.t
      · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (hxz.trans h.symm))]
        have hxt_zt : |x.t - z.t| ≤ x.t + z.t :=
          abs_le.mpr ⟨by linarith [x.ht, z.ht], by linarith [x.ht, z.ht]⟩
        linarith [y.ht, abs_nonneg (x.s - y.s), abs_nonneg (y.s - z.s)]
    · rw [ite_eq_right hxz]
      by_cases hxy : x.s = y.s
      · rw [ite_eq_left hxy, ite_eq_right (fun h ↦ hxz (hxy.trans h)), hxy]
        linarith [le_abs_self (x.t - y.t)]
      · rw [ite_eq_right hxy]
        by_cases hyz : y.s = z.s
        · rw [ite_eq_left hyz, ← hyz, abs_sub_comm y.t z.t]; linarith [le_abs_self (z.t - y.t)]
        · rw [ite_eq_right hyz]; linarith [abs_sub_le x.s y.s z.s, y.ht]
  eq_of_dist_eq_zero {x y} h0 := by
    by_cases hxy : x.s = y.s
    · rw [ite_eq_left hxy] at h0; exact HalfJungleRiver.ext hxy (sub_eq_zero.mp (abs_eq_zero.mp h0))
    · rw [ite_eq_right hxy] at h0; exfalso; linarith [x.ht, y.ht, abs_sub_pos.mpr hxy]

/-- Explicit formula for distance in `HalfJungleRiver`. -/
theorem dist_halfJungleRiver (x y : HalfJungleRiver) :
    dist x y = if x.s = y.s then |x.t - y.t| else x.t + |x.s - y.s| + y.t := rfl

private lemma HalfJungleRiver.abs_s_sub_le_dist (x y : HalfJungleRiver) :
    |x.s - y.s| ≤ dist x y := by
  rw [dist_halfJungleRiver]; split_ifs with hxy
  · rw [hxy, sub_self, abs_zero]; exact abs_nonneg _
  · linarith [x.ht, y.ht]

private lemma HalfJungleRiver.abs_t_sub_le_dist (x y : HalfJungleRiver) :
    |x.t - y.t| ≤ dist x y := by
  rw [dist_halfJungleRiver]; split_ifs with hxy
  · exact le_rfl
  · have hle : |x.t - y.t| ≤ x.t + y.t :=
      abs_le.mpr ⟨by linarith [x.ht, y.ht], by linarith [x.ht, y.ht]⟩
    linarith [abs_nonneg (x.s - y.s)]

private lemma HalfJungleRiver.s_eq_of_dist_lt_t {x y : HalfJungleRiver} (h : dist x y < x.t) :
    y.s = x.s := by
  by_contra hne; rw [dist_halfJungleRiver, ite_eq_right (Ne.symm hne)] at h
  linarith [y.ht, abs_nonneg (x.s - y.s)]

private lemma HalfJungleRiver.gromovProduct_origin (x y : HalfJungleRiver) :
    Metric.gromovProduct (⟨0, 0, le_rfl, le_rfl⟩ : HalfJungleRiver) x y =
      if x.s = y.s then x.s + min x.t y.t else min x.s y.s := by
  let o₀ : HalfJungleRiver := ⟨0, 0, le_rfl, le_rfl⟩
  have hd0 : ∀ q : HalfJungleRiver, dist o₀ q = q.s + q.t := fun q ↦ by
    rw [dist_halfJungleRiver]; split_ifs with h0
    · rw [← h0, zero_add, zero_sub, abs_neg, abs_of_nonneg q.ht]
    · rw [zero_sub, abs_neg, abs_of_nonneg q.hs]; ring
  have hgp := Metric.gromovProduct_eq o₀ x y
  rw [hd0 x, hd0 y, dist_halfJungleRiver] at hgp
  split_ifs at hgp ⊢ with hxy
  · rw [hxy] at hgp ⊢
    rcases le_total x.t y.t with hle | hle
    · rw [min_eq_left hle]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith
    · rw [min_eq_right hle]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith
  · rcases le_total x.s y.s with hle | hle
    · rw [min_eq_left hle]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith
    · rw [min_eq_right hle]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith

/-- The quarter-plane jungle-river $\mathbb{R}$-tree `HalfJungleRiver` is $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_halfJungleRiver :
    Metric.IsGromovHyperbolicWith 0 HalfJungleRiver := by
  have htwo := Metric.IsGromovHyperbolicWith.of_basepoint (δ := 0) le_rfl
    (⟨0, 0, le_rfl, le_rfl⟩ : HalfJungleRiver) fun x y z ↦ by
      rw [sub_zero, HalfJungleRiver.gromovProduct_origin, HalfJungleRiver.gromovProduct_origin,
        HalfJungleRiver.gromovProduct_origin]
      by_cases hxz : x.s = z.s
      · rw [ite_eq_left hxz]
        by_cases hxy : x.s = y.s
        · rw [ite_eq_left hxy, ite_eq_left (hxy.symm.trans hxz), hxy]
          rcases le_total x.t z.t with hxt | hzt
          · rw [min_eq_left hxt]; exact (min_le_left _ _).trans (by linarith [min_le_left x.t y.t])
          · rw [min_eq_right hzt]
            exact (min_le_right _ _).trans (by linarith [min_le_right y.t z.t])
        · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (hxz.trans h.symm))]
          have h1 : min (min x.s y.s) (min y.s z.s) ≤ x.s :=
            (min_le_left _ _).trans (min_le_left _ _)
          linarith [le_min x.ht z.ht]
      · rw [ite_eq_right hxz]
        by_cases hxy : x.s = y.s
        · rw [ite_eq_right (fun h ↦ hxz (hxy.trans h)), ← hxy]; exact min_le_right _ _
        · rw [ite_eq_right hxy]
          by_cases hyz : y.s = z.s
          · rw [hyz]; exact min_le_left _ _
          · rw [ite_eq_right hyz]
            exact le_min ((min_le_left _ _).trans (min_le_left _ _))
              ((min_le_right _ _).trans (min_le_right _ _))
  simpa only [mul_zero] using htwo

/-- Qualitative `Metric.IsGromovHyperbolic` instance for `HalfJungleRiver`. -/
instance instIsGromovHyperbolicHalfJungleRiver : Metric.IsGromovHyperbolic HalfJungleRiver :=
  isGromovHyperbolicWith_zero_halfJungleRiver.isGromovHyperbolic

/-- The punctured metric comb inside `HalfJungleRiver`, consisting of the horizontal spine
$\{t = 0\}$ together with half-open vertical teeth at $s = n + 1$ of height $< 2 / (n + 1)$ for all
$n \in \mathbb{N}$. -/
abbrev PuncturedComb : Type :=
  { q : HalfJungleRiver // q.t = 0 ∨ ∃ n : ℕ, q.s = (n : ℝ) + 1 ∧ q.t < 2 / ((n : ℝ) + 1) }

/-- Canonical basepoint $(0, 0)$ of `PuncturedComb`. -/
@[expose] def puncturedCombBase : PuncturedComb := ⟨⟨0, 0, le_rfl, le_rfl⟩, Or.inl rfl⟩

/-- Definitional equation for `puncturedCombBase`. -/
theorem puncturedCombBase_def : puncturedCombBase = ⟨⟨0, 0, le_rfl, le_rfl⟩, Or.inl rfl⟩ := rfl

@[simp] private lemma puncturedCombBase_coe :
    (puncturedCombBase : HalfJungleRiver) = ⟨0, 0, le_rfl, le_rfl⟩ := rfl

private def puncturedCombSpinePt (s : ℝ) (hs : 0 ≤ s) : PuncturedComb :=
  ⟨⟨s, 0, hs, le_rfl⟩, Or.inl rfl⟩

@[simp] private lemma puncturedCombSpinePt_coe (s : ℝ) (hs : 0 ≤ s) :
    (puncturedCombSpinePt s hs : HalfJungleRiver) = ⟨s, 0, hs, le_rfl⟩ := rfl

private lemma continuous_puncturedComb_s : Continuous (fun z : PuncturedComb ↦ z.1.s) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] using
      a.1.abs_s_sub_le_dist b.1).continuous
private lemma continuous_puncturedComb_t : Continuous (fun z : PuncturedComb ↦ z.1.t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] using
      a.1.abs_t_sub_le_dist b.1).continuous
private lemma mem_puncturedComb_of_le {q : PuncturedComb} {t : ℝ} (ht0 : 0 ≤ t)
    (htq : t ≤ q.1.t) :
    t = 0 ∨ ∃ n : ℕ, q.1.s = (n : ℝ) + 1 ∧ t < 2 / ((n : ℝ) + 1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact Or.inl rfl
  · rcases q.2 with hq0 | ⟨n, hqs, hqt⟩
    · exfalso; linarith
    · exact Or.inr ⟨n, hqs, htq.trans_lt hqt⟩
private lemma mem_puncturedComb_convex {x y : PuncturedComb} (hs : x.1.s = y.1.s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let t := (1 - u) * x.1.t + u * y.1.t
    t = 0 ∨ ∃ n : ℕ, x.1.s = (n : ℝ) + 1 ∧ t < 2 / ((n : ℝ) + 1) := by
  intro t
  have ht_max : t ≤ max x.1.t y.1.t := by
    linarith [mul_le_mul_of_nonneg_left (le_max_left x.1.t y.1.t) (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left (le_max_right x.1.t y.1.t) hu.1]
  have ht0 : 0 ≤ t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) x.1.ht) (mul_nonneg hu.1 y.1.ht)
  rcases le_total x.1.t y.1.t with hxy | hyx
  · rw [max_eq_right hxy] at ht_max
    exact (mem_puncturedComb_of_le (q := y) ht0 ht_max).imp id fun ⟨n, hys, hlt⟩ ↦
      ⟨n, hs.trans hys, hlt⟩
  · rw [max_eq_left hyx] at ht_max; exact mem_puncturedComb_of_le (q := x) ht0 ht_max
private noncomputable def puncturedCombTreeCurve (x y : PuncturedComb) (r : ℝ) : PuncturedComb :=
  let r₁ := x.1.t; let r₂ := x.1.t + |x.1.s - y.1.s|; let D := r₂ + y.1.t
  if _ : r ≤ 0 then x
  else if _ : r < r₁ then
    ⟨⟨x.1.s, x.1.t - r, x.1.hs, by linarith⟩,
      mem_puncturedComb_of_le (q := x) (by linarith) (by linarith)⟩
  else if hr2 : r ≤ r₂ then
    puncturedCombSpinePt (if x.1.s ≤ y.1.s then x.1.s + (r - r₁) else x.1.s - (r - r₁)) (by
      split_ifs with hs_le
      · linarith [x.1.hs]
      · have habs : |x.1.s - y.1.s| = x.1.s - y.1.s := abs_of_nonneg (by linarith)
        dsimp only [r₂, r₁] at hr2 ⊢; linarith [y.1.hs])
  else if hrD : r < D then
    ⟨⟨y.1.s, r - r₂, y.1.hs, by linarith⟩,
      mem_puncturedComb_of_le (q := y) (by linarith) (by dsimp only [D, r₂] at hrD ⊢; linarith)⟩
  else y
private lemma puncturedCombTreeCurve_piece1 {x y : PuncturedComb} {r : ℝ} (hr : r ∈ Icc 0 x.1.t) :
    (puncturedCombTreeCurve x y r).1.s = x.1.s ∧
      (puncturedCombTreeCurve x y r).1.t = x.1.t - r := by
  dsimp only [puncturedCombTreeCurve]
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [dite_eq_left le_rfl]; simp
  · rw [dite_eq_right (not_le.mpr hr_pos)]
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · rw [dite_eq_right (lt_irrefl _), dite_eq_left (by linarith [abs_nonneg (x.1.s - y.1.s)])]
      simp
    · rw [dite_eq_left hr_lt]; exact ⟨rfl, rfl⟩
private lemma puncturedCombTreeCurve_piece2 {x y : PuncturedComb} {r : ℝ}
    (hr : r ∈ Icc x.1.t (x.1.t + |x.1.s - y.1.s|)) :
    (puncturedCombTreeCurve x y r).1.s =
        (if x.1.s ≤ y.1.s then x.1.s + (r - x.1.t) else x.1.s - (r - x.1.t)) ∧
      (puncturedCombTreeCurve x y r).1.t = 0 := by
  dsimp only [puncturedCombTreeCurve]
  by_cases hr0 : r ≤ 0
  · have hxt0 : x.1.t = 0 := le_antisymm (hr.1.trans hr0) x.1.ht
    have hr_eq : r = 0 := le_antisymm hr0 (hxt0 ▸ hr.1)
    rw [dite_eq_left hr0, hr_eq, hxt0]; simp
  · rw [dite_eq_right hr0, dite_eq_right (not_lt.mpr hr.1), dite_eq_left hr.2]; simp
private lemma puncturedCombTreeCurve_piece3 {x y : PuncturedComb} (hne : x.1.s ≠ y.1.s) {r : ℝ}
    (hr : r ∈ Icc (x.1.t + |x.1.s - y.1.s|) (x.1.t + |x.1.s - y.1.s| + y.1.t)) :
    (puncturedCombTreeCurve x y r).1.s = y.1.s ∧
      (puncturedCombTreeCurve x y r).1.t = r - (x.1.t + |x.1.s - y.1.s|) := by
  have hr2_pos : 0 < x.1.t + |x.1.s - y.1.s| :=
    add_pos_of_nonneg_of_pos x.1.ht (abs_sub_pos.mpr hne)
  have hr_pos : 0 < r := hr2_pos.trans_le hr.1
  have hr_ge_t : x.1.t < r := (lt_add_of_pos_right x.1.t (abs_sub_pos.mpr hne)).trans_le hr.1
  dsimp only [puncturedCombTreeCurve]
  rw [dite_eq_right (not_le.mpr hr_pos), dite_eq_right (not_lt.mpr hr_ge_t.le)]
  rcases eq_or_lt_of_le hr.1 with h_eq | hr_gt
  · rw [dite_eq_left h_eq.symm.le]
    simp only [puncturedCombSpinePt_coe, ← h_eq, sub_self, and_true]
    split_ifs with hs_le
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  · rw [dite_eq_right (not_le.mpr hr_gt)]
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · rw [dite_eq_right (lt_irrefl _)]; exact ⟨rfl, by ring⟩
    · rw [dite_eq_left hr_lt]; exact ⟨rfl, rfl⟩

/-- `PuncturedComb` is a geodesic metric space (`TauCeti.IsGeodesicSpace`), and therefore an
intrinsic length space (`TauCeti.IsLengthSpace`). -/
noncomputable instance instIsGeodesicSpacePuncturedComb :
    TauCeti.IsGeodesicSpace PuncturedComb where
  exists_isGeodesicSegment x y := by
    by_cases hxy : x.1.s = y.1.s
    · let γ : ℝ → PuncturedComb := fun u ↦
        if hu : u ∈ Icc (0 : ℝ) 1 then
          ⟨⟨x.1.s, (1 - u) * x.1.t + u * y.1.t, x.1.hs,
            add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) x.1.ht) (mul_nonneg hu.1 y.1.ht)⟩,
            mem_puncturedComb_convex hxy hu⟩
        else x
      refine ⟨γ, ?_, ?_, fun u hu v hv ↦ ?_⟩
      · dsimp only [γ]; rw [dite_eq_left ⟨le_rfl, zero_le_one⟩]; ext <;> simp
      · dsimp only [γ]; rw [dite_eq_left ⟨zero_le_one, le_rfl⟩]; ext <;> simp [hxy]
      · dsimp only [γ]
        rw [dite_eq_left hu, dite_eq_left hv, Subtype.dist_eq, Subtype.dist_eq,
          dist_halfJungleRiver, dist_halfJungleRiver, ite_eq_left rfl, ite_eq_left hxy]
        dsimp only
        rw [show ((1 - u) * x.1.t + u * y.1.t) - ((1 - v) * x.1.t + v * y.1.t) =
          (u - v) * (y.1.t - x.1.t) by ring, abs_mul, abs_sub_comm x.1.t y.1.t]
    · let D := dist x y
      have hD_eq : D = x.1.t + |x.1.s - y.1.s| + y.1.t := by
        dsimp only [D]; rw [Subtype.dist_eq, dist_halfJungleRiver, ite_eq_right hxy]
      let γ : ℝ → PuncturedComb := fun s ↦ puncturedCombTreeCurve x y (s * D)
      refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_⟩
      · dsimp only [γ, puncturedCombTreeCurve]; rw [zero_mul, dite_eq_left le_rfl]
      · dsimp only [γ]; rw [one_mul]
        obtain ⟨hs_eq, ht_eq⟩ := puncturedCombTreeCurve_piece3 hxy ⟨by linarith [y.1.ht], hD_eq.le⟩
        exact Subtype.ext (HalfJungleRiver.ext hs_eq (by linarith))
      · have hD0 : 0 ≤ D := dist_nonneg
        have hsI : s * D ∈ Icc 0 (x.1.t + |x.1.s - y.1.s| + y.1.t) :=
          ⟨mul_nonneg hs.1 hD0, hD_eq ▸ mul_le_of_le_one_left hD0 hs.2⟩
        have htI : t * D ∈ Icc 0 (x.1.t + |x.1.s - y.1.s| + y.1.t) :=
          ⟨mul_nonneg ht.1 hD0, hD_eq ▸ mul_le_of_le_one_left hD0 ht.2⟩
        refine (dist_le_sub_of_three_pieces (c := puncturedCombTreeCurve x y) x.1.ht
          (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right y.1.ht)
          (fun u hu v hv huv ↦ ?_) (fun u hu v hv huv ↦ ?_) (fun u hu v hv huv ↦ ?_)
          hsI htI (mul_le_mul_of_nonneg_right hst hD0)).trans_eq (by ring)
        · obtain ⟨hus, hut⟩ := puncturedCombTreeCurve_piece1 (x := x) (y := y) hu
          obtain ⟨hvs, hvt⟩ := puncturedCombTreeCurve_piece1 (x := x) (y := y) hv
          rw [Subtype.dist_eq, dist_halfJungleRiver, ite_eq_left (hus.trans hvs.symm), hut, hvt,
            show (x.1.t - u) - (x.1.t - v) = v - u by ring, abs_of_nonneg (sub_nonneg.mpr huv)]
        · obtain ⟨hus, hut⟩ := puncturedCombTreeCurve_piece2 (x := x) (y := y) hu
          obtain ⟨hvs, hvt⟩ := puncturedCombTreeCurve_piece2 (x := x) (y := y) hv
          rw [Subtype.dist_eq, dist_halfJungleRiver]
          split_ifs with heq
          · rw [hut, hvt, sub_self, abs_zero]; linarith
          · rw [hut, hvt, zero_add, add_zero, hus, hvs]
            split_ifs
            · rw [show (x.1.s + (u - x.1.t)) - (x.1.s + (v - x.1.t)) = -(v - u) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr huv)]
            · rw [show (x.1.s - (u - x.1.t)) - (x.1.s - (v - x.1.t)) = v - u by ring,
                abs_of_nonneg (sub_nonneg.mpr huv)]
        · obtain ⟨hus, hut⟩ := puncturedCombTreeCurve_piece3 hxy hu
          obtain ⟨hvs, hvt⟩ := puncturedCombTreeCurve_piece3 hxy hv
          rw [Subtype.dist_eq, dist_halfJungleRiver, ite_eq_left (hus.trans hvs.symm), hut, hvt,
            show (u - (x.1.t + |x.1.s - y.1.s|)) - (v - (x.1.t + |x.1.s - y.1.s|)) = -(v - u)
              by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr huv)]

/-- `PuncturedComb` is an unbounded metric space (`¬ BoundedSpace`). -/
theorem not_boundedSpace_puncturedComb : ¬ BoundedSpace PuncturedComb := fun hbdd ↦ by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp hbdd
  let s : ℝ := max C 0 + 1; have hs_pos : 0 < s := by linarith [le_max_right C 0]
  have hd := hC puncturedCombBase (puncturedCombSpinePt s hs_pos.le)
  simp only [Subtype.dist_eq, dist_halfJungleRiver, puncturedCombBase_coe,
    puncturedCombSpinePt_coe] at hd
  rw [ite_eq_right hs_pos.ne, zero_sub, abs_neg, abs_of_nonneg hs_pos.le] at hd
  linarith [le_max_left C 0]

/-- `PuncturedComb` is an incomplete metric space (`¬ CompleteSpace`), witnessed by the missing tip
$(1, 2)$ of the $n = 0$ tooth. -/
theorem not_completeSpace_puncturedComb : ¬ CompleteSpace PuncturedComb := fun hcomp ↦ by
  let u : ℕ → PuncturedComb := fun k ↦
    ⟨⟨1, 2 * (1 - 1 / ((k : ℝ) + 2)), zero_le_one, by
      have hk : 1 / ((k : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      nlinarith⟩, Or.inr ⟨0, by norm_num, by
      have hk : 0 < 1 / ((k : ℝ) + 2) := by positivity
      norm_num; linarith⟩⟩
  have ht_lim : Tendsto (fun k : ℕ ↦ (u k).1.t) atTop (𝓝 (2 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (2 : ℝ)
    simpa [u] using h1
  have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun r hr ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_lim.cauchySeq r hr
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hjk := hN j hj k hk
    simpa only [Subtype.dist_eq, dist_halfJungleRiver, u, ite_true, Real.dist_eq] using hjk
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hqs : q.1.s = 1 :=
    tendsto_nhds_unique ((continuous_puncturedComb_s.tendsto q).comp hq) tendsto_const_nhds
  have hqt : q.1.t = 2 :=
    tendsto_nhds_unique ((continuous_puncturedComb_t.tendsto q).comp hq) ht_lim
  rcases q.2 with h0 | ⟨n, hns, hnt⟩
  · linarith
  · have hn0 : (n : ℝ) = 0 := by linarith
    rw [hn0, zero_add, div_one] at hnt; linarith

/-- `PuncturedComb` is $0$-hyperbolic in the sense of Gromov. -/
theorem isGromovHyperbolicWith_zero_puncturedComb :
    Metric.IsGromovHyperbolicWith 0 PuncturedComb :=
  isGromovHyperbolicWith_zero_halfJungleRiver.subtype _

/-- The sequential Gromov boundary of `PuncturedComb` at `puncturedCombBase` is nonempty. -/
theorem nonempty_gromovBoundary_puncturedComb :
    Nonempty (Metric.GromovBoundary puncturedCombBase) := by
  let u : ℕ → PuncturedComb := fun k ↦ puncturedCombSpinePt (k : ℝ) (Nat.cast_nonneg k)
  refine ⟨Metric.GromovBoundary.mk u fun M ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  have hsub : Metric.gromovProduct puncturedCombBase (u m) (u k) =
      Metric.gromovProduct puncturedCombBase.1 (u m).1 (u k).1 := by
    simp only [Metric.gromovProduct_eq, Subtype.dist_eq]
  rw [hsub, puncturedCombBase_coe, HalfJungleRiver.gromovProduct_origin]
  by_cases hmk : (u m).1.s = (u k).1.s
  · rw [ite_eq_left hmk]
    simp only [u, puncturedCombSpinePt_coe, min_self, add_zero]
    exact hN.trans (Nat.cast_le.mpr hm)
  · rw [ite_eq_right hmk]
    simp only [u, puncturedCombSpinePt_coe]
    exact le_min (hN.trans (Nat.cast_le.mpr hm)) (hN.trans (Nat.cast_le.mpr hk))

private lemma exists_spine_junction_hit {γ : ℝ → PuncturedComb} {L : ℝ} (hL : 0 < L)
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = puncturedCombBase)
    (h1 : γ 1 = puncturedCombSpinePt (2 * L) (by positivity)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, γ τ = puncturedCombSpinePt L hL.le := by
  let f : ℝ → ℝ := fun u ↦ (γ u).1.s
  have hf_cont : ContinuousOn f (Icc 0 1) := continuous_puncturedComb_s.comp_continuousOn hcont
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hf1 : f 1 = 2 * L := by simp [f, h1]
  let S : Set ℝ := { u ∈ Icc (0 : ℝ) 1 | f u ≤ L }
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by rw [hf0]; exact hL.le⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hu ↦ hu.1.2⟩
  let τ : ℝ := sSup S
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hS_bdd h0S, csSup_le hS_ne fun _ hu ↦ hu.1.2⟩
  have hfτ_le : f τ ≤ L := by
    by_contra hgt
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousOn_iff.mp hf_cont τ hτI (f τ - L)
      (sub_pos.mpr (lt_of_not_ge hgt))
    have hle_sub : ∀ u ∈ S, u ≤ τ - δ' := fun u hu ↦ by
      by_contra hu_gt
      have hfu := hδ' u hu.1 (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hu))]; linarith)
      rw [Real.dist_eq] at hfu; linarith [(abs_lt.mp hfu).1, hu.2]
    linarith [csSup_le hS_ne hle_sub]
  have hτ_lt_one : τ < 1 := lt_of_le_of_ne hτI.2 fun h_eq ↦ by rw [h_eq, hf1] at hfτ_le; linarith
  have hfτ_ge : L ≤ f τ := by
    by_contra hlt
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousOn_iff.mp hf_cont τ hτI (L - f τ)
      (sub_pos.mpr (lt_of_not_ge hlt))
    let u₁ : ℝ := min 1 (τ + δ' / 2)
    have hτ_lt_u₁ : τ < u₁ := lt_min hτ_lt_one (by linarith)
    have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hτI.1.trans hτ_lt_u₁.le, min_le_left _ _⟩
    have hfu₁ := hδ' u₁ hu₁I (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_lt_u₁.le)]
      linarith [min_le_right 1 (τ + δ' / 2)])
    rw [Real.dist_eq] at hfu₁
    exact hτ_lt_u₁.not_ge (le_csSup hS_bdd ⟨hu₁I, by linarith [(abs_lt.mp hfu₁).2]⟩)
  have hfτ_eq : (γ τ).1.s = L := le_antisymm hfτ_le hfτ_ge
  have htτ_eq : (γ τ).1.t = 0 := by
    by_contra hne0
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousOn_iff.mp hcont τ hτI (γ τ).1.t
      (lt_of_le_of_ne (γ τ).1.ht (Ne.symm hne0))
    let u₁ : ℝ := min 1 (τ + δ' / 2)
    have hτ_lt_u₁ : τ < u₁ := lt_min hτ_lt_one (by linarith)
    have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hτI.1.trans hτ_lt_u₁.le, min_le_left _ _⟩
    have hγu₁ : dist (γ τ) (γ u₁) < (γ τ).1.t := by
      rw [dist_comm]; exact hδ' u₁ hu₁I (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_lt_u₁.le)]
        linarith [min_le_right 1 (τ + δ' / 2)])
    have hs_eq := HalfJungleRiver.s_eq_of_dist_lt_t (Subtype.dist_eq (γ τ) (γ u₁) ▸ hγu₁)
    exact hτ_lt_u₁.not_ge (le_csSup hS_bdd ⟨hu₁I, by dsimp only [f]; rw [hs_eq, hfτ_eq]⟩)
  exact ⟨τ, hτI, Subtype.ext (HalfJungleRiver.ext hfτ_eq htτ_eq)⟩

private lemma distToMetricBoundary_tooth_junction_le (p : PuncturedComb) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) :
    let zn := puncturedCombSpinePt ((n : ℝ) + 1) (by positivity)
    distToMetricBoundary (ConformalDeformation.ofPoint zn : ConformalDeformation p ε) ≤
      conformalDensity p ε zn * Real.exp (2 * ε) * (2 / ((n : ℝ) + 1)) := by
  intro zn
  let H : ℝ := 2 / ((n : ℝ) + 1); have hH_pos : 0 < H := by positivity
  have hH_le_two : H ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let v : ℕ → PuncturedComb := fun k ↦
    ⟨⟨(n : ℝ) + 1, H * (1 - 1 / ((k : ℝ) + 2)), by positivity, by
      have hk : 1 / ((k : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact mul_nonneg hH_pos.le (sub_nonneg.mpr hk)⟩,
      Or.inr ⟨n, rfl, mul_lt_of_lt_one_right hH_pos (by
        have hk : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith)⟩⟩
  let w : ℕ → ConformalDeformation p ε := fun k ↦ .ofPoint (v k)
  have ht_lim : Tendsto (fun k : ℕ ↦ (v k).1.t) atTop (𝓝 H) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul H
    simpa [v] using h1
  have hw_cauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun η hη ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_lim.cauchySeq η hη
    refine ⟨N, fun j hj k hk ↦
      (conformalDist_le_dist_of_isGeodesicSpace p hε.le (v j) (v k)).trans_lt ?_⟩
    have hjk := hN j hj k hk
    simpa only [Subtype.dist_eq, dist_halfJungleRiver, v, ite_true, Real.dist_eq] using hjk
  have hw_not : ∀ q₀ : ConformalDeformation p ε, ¬ Tendsto w atTop (𝓝 q₀) := fun q₀ hq₀ ↦ by
    let q := q₀.toPoint
    have hq : Tendsto v atTop (𝓝 q) := ((continuous_toPoint p ε).tendsto q₀).comp hq₀
    have hqs : q.1.s = (n : ℝ) + 1 :=
      tendsto_nhds_unique ((continuous_puncturedComb_s.tendsto q).comp hq) tendsto_const_nhds
    have hqt : q.1.t = H :=
      tendsto_nhds_unique ((continuous_puncturedComb_t.tendsto q).comp hq) ht_lim
    rcases q.2 with h0 | ⟨m, hms, hmt⟩
    · linarith
    · rw [hms.symm.trans hqs] at hmt; exact hmt.ne hqt
  obtain ⟨z, hz⟩ := exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hw_cauchy hw_not
  refine (distToMetricBoundary_le_dist _ z).trans (le_of_tendsto
    (((UniformSpace.Completion.continuous_dist continuous_const continuous_id).tendsto z.1).comp
      hz) (Filter.Eventually.of_forall fun k ↦ ?_))
  dsimp only [Function.comp_apply, id_eq]
  rw [UniformSpace.Completion.dist_eq, dist_conformalDeformation,
    ConformalDeformation.toPoint_ofPoint, ConformalDeformation.toPoint_ofPoint]
  have hd_vk : dist zn (v k) ≤ H := by
    simp only [Subtype.dist_eq, dist_halfJungleRiver, zn, puncturedCombSpinePt_coe, v, ite_true]
    rw [zero_sub, abs_neg, abs_of_nonneg (v k).1.ht]
    have hk : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact mul_le_of_le_one_right hH_pos.le (by linarith)
  refine (conformalDist_le_conformalDensity_mul_exp_mul_dist p hε.le zn (v k)).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (conformalDensity_nonneg p ε zn)) hd_vk dist_nonneg
    (mul_nonneg (conformalDensity_nonneg p ε zn) (Real.exp_nonneg _))
  nlinarith [hd_vk.trans hH_le_two]

/-- For every basepoint $p \in \mathrm{PuncturedComb}$, every $\epsilon > 0$, and every
$A \in \mathbb{R}$, the conformal deformation `ConformalDeformation p ε` is **not** an $A$-uniform
metric space. -/
theorem not_isUniformMetricSpace_conformalDeformation_puncturedComb_of_basepoint
    (p : PuncturedComb) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ¬ IsUniformMetricSpace A (ConformalDeformation p ε) := fun hunif ↦ by
  obtain ⟨hA, -, -, hcurves⟩ := isUniformMetricSpace_iff.mp hunif
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) (2 * A * Real.exp (2 * ε) * (Real.exp 1 * ε)))
  have hn_inv : 1 / ε < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn.trans (by linarith))
  have hn_A : 2 * A * Real.exp (2 * ε) * (Real.exp 1 * ε) < (n : ℝ) + 1 :=
    (le_max_right _ _).trans_lt (hn.trans (by linarith))
  let L : ℝ := (n : ℝ) + 1; have hL_pos : 0 < L := by positivity
  let x : PuncturedComb := puncturedCombBase
  let zn : PuncturedComb := puncturedCombSpinePt L hL_pos.le
  let yn : PuncturedComb := puncturedCombSpinePt (2 * L) (by positivity)
  obtain ⟨γ_def, harc, hrect, -, hcone⟩ := hcurves (.ofPoint x) (.ofPoint yn)
  let γ : ℝ → PuncturedComb := fun u ↦ (γ_def u).toPoint
  obtain ⟨τ, hτ, hγτ⟩ := exists_spine_junction_hit (γ := γ) hL_pos
    ((continuous_toPoint p ε).comp_continuousOn harc.continuousOn)
    (congrArg ConformalDeformation.toPoint harc.source)
    (congrArg ConformalDeformation.toPoint harc.target)
  have hγ_def_τ : γ_def τ = .ofPoint zn := by
    rw [← ConformalDeformation.ofPoint_toPoint (γ_def τ)]; exact congrArg _ hγτ
  have hd_x : 1 / ε < dist zn x := by
    simp only [Subtype.dist_eq, dist_halfJungleRiver, zn, x, puncturedCombBase_coe,
      puncturedCombSpinePt_coe]
    rwa [ite_eq_right hL_pos.ne', sub_zero, zero_add, add_zero, abs_of_pos hL_pos]
  have hd_y : 1 / ε < dist zn yn := by
    have hne : L ≠ 2 * L := by linarith
    simp only [Subtype.dist_eq, dist_halfJungleRiver, zn, yn, puncturedCombSpinePt_coe]
    rwa [ite_eq_right hne, zero_add, add_zero, show L - 2 * L = -L by ring, abs_neg,
      abs_of_pos hL_pos]
  have hsub1 : conformalDensity p ε zn / (Real.exp 1 * ε) ≤
      arcLength (Metric.affineSubcurve γ_def 0 τ) := by
    have hj := (harc.affineSubcurve le_rfl hτ.1 hτ.2).toIsCurveJoining
    rw [harc.source, hγ_def_τ] at hj
    have hlen := dist_le_arcLength hj (hrect.affineSubcurve ⟨le_rfl, zero_le_one⟩ hτ)
    rw [dist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
      ConformalDeformation.toPoint_ofPoint, conformalDist_comm] at hlen
    exact (conformalDist_ge_of_dist_gt_inv isRectifiablyConnected_of_isLengthSpace p hε hd_x).trans
      hlen
  have hsub2 : conformalDensity p ε zn / (Real.exp 1 * ε) ≤
      arcLength (Metric.affineSubcurve γ_def τ 1) := by
    have hj := (harc.affineSubcurve hτ.1 hτ.2 le_rfl).toIsCurveJoining
    rw [hγ_def_τ, harc.target] at hj
    have hlen := dist_le_arcLength hj (hrect.affineSubcurve hτ ⟨zero_le_one, le_rfl⟩)
    rw [dist_conformalDeformation, ConformalDeformation.toPoint_ofPoint,
      ConformalDeformation.toPoint_ofPoint] at hlen
    exact (conformalDist_ge_of_dist_gt_inv isRectifiablyConnected_of_isLengthSpace p hε hd_y).trans
      hlen
  have hcone_τ := (le_min hsub1 hsub2).trans (hcone τ hτ)
  rw [hγ_def_τ] at hcone_τ
  have hbd : A * distToMetricBoundary (ConformalDeformation.ofPoint zn : ConformalDeformation p ε) ≤
      A * (conformalDensity p ε zn * Real.exp (2 * ε) * (2 / L)) :=
    mul_le_mul_of_nonneg_left (distToMetricBoundary_tooth_junction_le p hε n) (zero_le_one.trans hA)
  have hcomb := (div_le_iff₀ (mul_pos (Real.exp_pos 1) hε)).mp (hcone_τ.trans hbd)
  have hρ_pos : 0 < conformalDensity p ε zn := conformalDensity_pos p ε zn
  have hrew : A * (conformalDensity p ε zn * Real.exp (2 * ε) * (2 / L)) * (Real.exp 1 * ε) =
      conformalDensity p ε zn * (2 * A * Real.exp (2 * ε) * (Real.exp 1 * ε) / L) := by ring
  rw [hrew] at hcomb
  have hdiv : 1 ≤ 2 * A * Real.exp (2 * ε) * (Real.exp 1 * ε) / L :=
    le_of_mul_le_mul_left (by linarith) hρ_pos
  exact hn_A.not_ge ((le_div_iff₀ hL_pos).mp hdiv |>.trans_eq' (one_mul L))

/-- Sharpness of `[CompleteSpace X]` for uniformization: on the incomplete, unbounded, geodesic,
$0$-hyperbolic space `PuncturedComb` (with nonempty Gromov boundary), `ConformalDeformation
puncturedCombBase ε` is **not** $A$-uniform for any $\epsilon > 0$ and any $A \in \mathbb{R}$. -/
theorem not_isUniformMetricSpace_conformalDeformation_puncturedComb {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ¬ IsUniformMetricSpace A (ConformalDeformation puncturedCombBase ε) :=
  not_isUniformMetricSpace_conformalDeformation_puncturedComb_of_basepoint puncturedCombBase hε A

end PuncturedCombCounterexample

/-! ### 3. Counterexample 3: `FiniteRayStar` Refuting Uniformity when $\delta_\infty X = \emptyset$
-/

section FiniteRayStarCounterexample

/-- Star of finite rays of unbounded lengths: a central `root` vertex glued to rays indexed by
$n \in \mathbb{N}$ of length $n + 1$, parameterized by $t \in (0, n + 1]$. -/
inductive FiniteRayStar : Type
  /-- Central root vertex at height $0$. -/
  | root : FiniteRayStar
  /-- Point on ray $n \in \mathbb{N}$ at height $t \in (0, n + 1]$. -/
  | rayPt (n : ℕ) (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ (n : ℝ) + 1) : FiniteRayStar

namespace FiniteRayStar
/-- `FiniteRayStar` is canonically inhabited by `root`. -/
instance instInhabited : Inhabited FiniteRayStar := ⟨root⟩
/-- Radial height from `root` on `FiniteRayStar` ($0$ at `root` and $t$ at `rayPt n t _ _`). -/
@[expose] def height : FiniteRayStar → ℝ
  | root => 0
  | rayPt _ t _ _ => t
/-- Height of `FiniteRayStar.root`. -/
@[simp, grind =] theorem height_root : root.height = 0 := rfl
/-- Height of `FiniteRayStar.rayPt n t ht_pos ht_le`. -/
@[simp, grind =]
theorem height_rayPt (n : ℕ) (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ (n : ℝ) + 1) :
    (rayPt n t ht_pos ht_le).height = t := rfl
/-- Every point of `FiniteRayStar` has nonnegative radial height. -/
theorem height_nonneg (x : FiniteRayStar) : 0 ≤ x.height := by
  cases x with | root => exact le_rfl | rayPt _ _ ht_pos _ => exact ht_pos.le
/-- Vanishing height characterizes `FiniteRayStar.root`. -/
@[simp, grind =] theorem height_eq_zero_iff {x : FiniteRayStar} : x.height = 0 ↔ x = root := by
  cases x with | root => simp | rayPt _ _ ht_pos _ => simp [ht_pos.ne']
/-- Relation asserting that two points of `FiniteRayStar` lie on the same open ray $n$. -/
@[expose] def SameRay : FiniteRayStar → FiniteRayStar → Prop
  | rayPt m _ _ _, rayPt n _ _ _ => m = n
  | _, _ => False
/-- Decidability of `FiniteRayStar.SameRay`. -/
instance instDecidableRelSameRay : DecidableRel SameRay
  | rayPt m _ _ _, rayPt n _ _ _ => inferInstanceAs (Decidable (m = n))
  | root, _ => isFalse not_false
  | rayPt _ _ _ _, root => isFalse not_false
/-- `root` never satisfies `SameRay` on the left. -/
@[simp] theorem not_sameRay_root_left (y : FiniteRayStar) : ¬ SameRay root y := not_false
/-- `root` never satisfies `SameRay` on the right. -/
@[simp] theorem not_sameRay_root_right (x : FiniteRayStar) : ¬ SameRay x root := by
  cases x <;> exact not_false
/-- `SameRay` between ray points reduces to equality of ray indices. -/
@[simp, grind =]
theorem sameRay_rayPt_iff {m n : ℕ} {s t : ℝ} {hs0 : 0 < s} {hs1 : s ≤ (m : ℝ) + 1}
    {ht0 : 0 < t} {ht1 : t ≤ (n : ℝ) + 1} :
    SameRay (rayPt m s hs0 hs1) (rayPt n t ht0 ht1) ↔ m = n := Iff.rfl
/-- Symmetry of `FiniteRayStar.SameRay`. -/
theorem SameRay.symm {x y : FiniteRayStar} (h : SameRay x y) : SameRay y x := by
  cases x <;> cases y <;> simp_all
/-- Transitivity of `FiniteRayStar.SameRay`. -/
theorem SameRay.trans {x y z : FiniteRayStar} (hxy : SameRay x y) (hyz : SameRay y z) :
    SameRay x z := by
  cases x <;> cases y <;> cases z <;> simp_all
end FiniteRayStar

/-- Tree metric on `FiniteRayStar`: $|h(x) - h(y)|$ on a common ray and $h(x) + h(y)$ otherwise. -/
noncomputable instance instMetricSpaceFiniteRayStar : MetricSpace FiniteRayStar where
  dist x y := if x.SameRay y then |x.height - y.height| else x.height + y.height
  dist_self x := by cases x <;> simp [FiniteRayStar.SameRay]
  dist_comm x y := by
    by_cases hxy : x.SameRay y
    · rw [ite_eq_left hxy, ite_eq_left hxy.symm, abs_sub_comm]
    · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy h.symm), add_comm]
  dist_triangle x y z := by
    by_cases hxz : x.SameRay z
    · rw [ite_eq_left hxz]
      by_cases hxy : x.SameRay y
      · rw [ite_eq_left hxy, ite_eq_left (hxy.symm.trans hxz)]
        exact abs_sub_le x.height y.height z.height
      · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (hxz.trans h.symm))]
        have hle : |x.height - z.height| ≤ x.height + z.height :=
          abs_le.mpr ⟨by linarith [x.height_nonneg, z.height_nonneg],
            by linarith [x.height_nonneg, z.height_nonneg]⟩
        linarith [y.height_nonneg]
    · rw [ite_eq_right hxz]
      by_cases hxy : x.SameRay y
      · rw [ite_eq_left hxy, ite_eq_right (fun h ↦ hxz (hxy.trans h))]
        linarith [le_abs_self (x.height - y.height)]
      · rw [ite_eq_right hxy]
        by_cases hyz : y.SameRay z
        · rw [ite_eq_left hyz, abs_sub_comm]; linarith [le_abs_self (z.height - y.height)]
        · rw [ite_eq_right hyz]; linarith [y.height_nonneg]
  eq_of_dist_eq_zero {x y} h0 := by
    by_cases hxy : x.SameRay y
    · rw [ite_eq_left hxy] at h0
      cases x with
      | root => cases hxy
      | rayPt m s hs0 hs1 =>
        cases y with
        | root => cases hxy
        | rayPt n t ht0 ht1 =>
          obtain rfl : m = n := hxy; obtain rfl : s = t := sub_eq_zero.mp (abs_eq_zero.mp h0); rfl
    · rw [ite_eq_right hxy] at h0
      have hx0 : x.height = 0 := by linarith [x.height_nonneg, y.height_nonneg]
      have hy0 : y.height = 0 := by linarith [x.height_nonneg, y.height_nonneg]
      rw [FiniteRayStar.height_eq_zero_iff.mp hx0, FiniteRayStar.height_eq_zero_iff.mp hy0]

/-- Explicit formula for distance on `FiniteRayStar`. -/
theorem dist_finiteRayStar (x y : FiniteRayStar) :
    dist x y = if x.SameRay y then |x.height - y.height| else x.height + y.height := rfl

private lemma dist_root_finiteRayStar (x : FiniteRayStar) :
    dist FiniteRayStar.root x = x.height := by
  rw [dist_finiteRayStar, ite_eq_right (FiniteRayStar.not_sameRay_root_left x),
    FiniteRayStar.height_root, zero_add]

private lemma abs_height_sub_le_dist_finiteRayStar (x y : FiniteRayStar) :
    |x.height - y.height| ≤ dist x y := by
  rw [dist_finiteRayStar]; split_ifs with hxy
  · exact le_rfl
  · exact abs_le.mpr ⟨by linarith [x.height_nonneg, y.height_nonneg],
      by linarith [x.height_nonneg, y.height_nonneg]⟩

private lemma sameRay_of_dist_lt_height {x y : FiniteRayStar} (h : dist x y < x.height) :
    x.SameRay y := by
  by_contra hns; rw [dist_finiteRayStar, ite_eq_right hns] at h; linarith [y.height_nonneg]

/-- `FiniteRayStar` is a complete metric space (`CompleteSpace`). -/
instance instCompleteSpaceFiniteRayStar : CompleteSpace FiniteRayStar :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hh_cauchy : CauchySeq (fun k ↦ (u k).height) := Metric.cauchySeq_iff.mpr fun r hr ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu r hr
      exact ⟨N, fun j hj k hk ↦
        (abs_height_sub_le_dist_finiteRayStar (u j) (u k)).trans_lt (hN j hj k hk)⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hh_cauchy
    have hL0 : 0 ≤ L := ge_of_tendsto' hL fun k ↦ (u k).height_nonneg
    rcases eq_or_lt_of_le hL0 with rfl | hL_pos
    · refine ⟨.root, Metric.tendsto_nhds.mpr fun r hr ↦ (Metric.tendsto_nhds.mp hL r hr).mono
        fun k hk ↦ ?_⟩
      rw [dist_comm, dist_root_finiteRayStar]
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (u k).height_nonneg] using hk
    · obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (L / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (L / 3) (by positivity)
      let N := max N₁ N₂
      have huN_gt : 2 * L / 3 < (u N).height := by
        have h := hN₁ N (le_max_left _ _); rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
      cases hEq : u N with
      | root => rw [hEq, FiniteRayStar.height_root] at huN_gt; linarith
      | rayPt n s hs0 hs1 =>
        rw [hEq, FiniteRayStar.height_rayPt] at huN_gt
        have hsame : ∀ k ≥ N, (u N).SameRay (u k) := fun k hk ↦ by
          refine sameRay_of_dist_lt_height ?_
          have hd := hN₂ N (le_max_right _ _) k ((le_max_right _ _).trans hk)
          rw [hEq] at hd ⊢; rw [FiniteRayStar.height_rayPt]; linarith
        have hle_ray : ∀ k ≥ N, (u k).height ≤ (n : ℝ) + 1 := fun k hk ↦ by
          have hs := hsame k hk; rw [hEq] at hs
          cases huk : u k with
          | root => rw [huk] at hs; cases hs
          | rayPt m t ht0 ht1 =>
            rw [huk, FiniteRayStar.sameRay_rayPt_iff] at hs; subst hs; exact ht1
        have hL_le : L ≤ (n : ℝ) + 1 :=
          le_of_tendsto hL (Filter.eventually_atTop.mpr ⟨N, hle_ray⟩)
        let q : FiniteRayStar := .rayPt n L hL_pos hL_le
        refine ⟨q, Metric.tendsto_atTop.mpr fun r hr ↦ ?_⟩
        obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hL r hr
        refine ⟨max N N₃, fun k hk ↦ ?_⟩
        have hs_uk : (u k).SameRay q := by
          have hs := hsame k ((le_max_left _ _).trans hk); rw [hEq] at hs
          exact hs.symm.trans (FiniteRayStar.sameRay_rayPt_iff.mpr rfl)
        rw [dist_finiteRayStar, ite_eq_left hs_uk]
        exact hN₃ k ((le_max_right _ _).trans hk)

private noncomputable def rayPtOrRoot (q : FiniteRayStar) (r : ℝ) (hrq : r ≤ q.height) :
    FiniteRayStar :=
  if hr_pos : 0 < r then
    match q, hrq with
    | .root, hrq => absurd (hr_pos.trans_le hrq) (lt_irrefl 0)
    | .rayPt n _ _ hs1, hrq => .rayPt n r hr_pos (hrq.trans hs1)
  else .root

private lemma rayPtOrRoot_zero (q : FiniteRayStar) :
    rayPtOrRoot q 0 q.height_nonneg = .root := by
  dsimp only [rayPtOrRoot]; rw [dite_eq_right (lt_irrefl 0)]

private lemma rayPtOrRoot_self (q : FiniteRayStar) :
    rayPtOrRoot q q.height le_rfl = q := by
  cases q with
  | root => exact rayPtOrRoot_zero .root
  | rayPt n s hs0 hs1 => dsimp only [rayPtOrRoot, FiniteRayStar.height]; rw [dite_eq_left hs0]

private lemma dist_rayPtOrRoot (q : FiniteRayStar) {u v : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ q.height)
    (hv0 : 0 ≤ v) (hvq : v ≤ q.height) :
    dist (rayPtOrRoot q u huq) (rayPtOrRoot q v hvq) = |u - v| := by
  cases q with
  | root =>
    obtain rfl : u = 0 := le_antisymm huq hu0
    obtain rfl : v = 0 := le_antisymm hvq hv0
    simp [rayPtOrRoot_zero]
  | rayPt n s hs0 hs1 =>
    dsimp only [rayPtOrRoot]; split_ifs with hu_pos hv_pos hv_pos
    · rw [dist_finiteRayStar, ite_eq_left (FiniteRayStar.sameRay_rayPt_iff.mpr rfl)]; rfl
    · obtain rfl : v = 0 := le_antisymm (le_of_not_gt hv_pos) hv0
      rw [dist_comm, dist_root_finiteRayStar, FiniteRayStar.height_rayPt, sub_zero,
        abs_of_pos hu_pos]
    · obtain rfl : u = 0 := le_antisymm (le_of_not_gt hu_pos) hu0
      rw [dist_root_finiteRayStar, FiniteRayStar.height_rayPt, zero_sub, abs_neg, abs_of_pos hv_pos]
    · obtain rfl : u = 0 := le_antisymm (le_of_not_gt hu_pos) hu0
      obtain rfl : v = 0 := le_antisymm (le_of_not_gt hv_pos) hv0
      simp

/-- `FiniteRayStar` is a geodesic metric space (`TauCeti.IsGeodesicSpace`), and therefore an
intrinsic length space (`TauCeti.IsLengthSpace`). -/
noncomputable instance instIsGeodesicSpaceFiniteRayStar :
    TauCeti.IsGeodesicSpace FiniteRayStar where
  exists_isGeodesicSegment x y := by
    by_cases hxy : x.SameRay y
    · cases x with
      | root => cases hxy
      | rayPt m s hs0 hs1 =>
        cases y with
        | root => cases hxy
        | rayPt n t ht0 ht1 =>
          obtain rfl : m = n := hxy
          let γ : ℝ → FiniteRayStar := fun u ↦
            if hu : u ∈ Icc (0 : ℝ) 1 then
              .rayPt m ((1 - u) * s + u * t)
                (by
                  rcases eq_or_lt_of_le hu.1 with rfl | hpos
                  · simp [hs0]
                  · exact add_pos_of_nonneg_of_pos
                      (mul_nonneg (sub_nonneg.mpr hu.2) hs0.le) (mul_pos hpos ht0))
                (by
                  linarith [mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hu.2),
                    mul_le_mul_of_nonneg_left ht1 hu.1])
            else .rayPt m s hs0 hs1
          refine ⟨γ, ?_, ?_, fun u hu v hv ↦ ?_⟩
          · dsimp only [γ]; rw [dite_eq_left ⟨le_rfl, zero_le_one⟩]; simp
          · dsimp only [γ]; rw [dite_eq_left ⟨zero_le_one, le_rfl⟩]; simp
          · dsimp only [γ]
            rw [dite_eq_left hu, dite_eq_left hv, dist_finiteRayStar, dist_finiteRayStar,
              ite_eq_left (FiniteRayStar.sameRay_rayPt_iff.mpr rfl),
              ite_eq_left (FiniteRayStar.sameRay_rayPt_iff.mpr rfl)]
            simp only [FiniteRayStar.height_rayPt]
            rw [show ((1 - u) * s + u * t) - ((1 - v) * s + v * t) = (u - v) * (t - s) by ring,
              abs_mul, abs_sub_comm s t]
    · let D := dist x y
      have hD_eq : D = x.height + y.height := by
        dsimp only [D]; rw [dist_finiteRayStar, ite_eq_right hxy]
      let c : ℝ → FiniteRayStar := fun r ↦
        if hr0 : r ≤ 0 then x
        else if _ : r ≤ x.height then rayPtOrRoot x (x.height - r) (by linarith)
        else if hrD : r ≤ x.height + y.height then rayPtOrRoot y (r - x.height) (by linarith)
        else y
      have hc1 : ∀ r (hr : r ∈ Icc 0 x.height),
          c r = rayPtOrRoot x (x.height - r) (by linarith [hr.1]) := fun r hr ↦ by
        dsimp only [c]
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · rw [dite_eq_left le_rfl]; simp [rayPtOrRoot_self]
        · rw [dite_eq_right (not_le.mpr hr_pos), dite_eq_left hr.2]
      have hc2 : ∀ r (hr : r ∈ Icc x.height (x.height + y.height)),
          c r = rayPtOrRoot y (r - x.height) (by linarith [hr.2]) := fun r hr ↦ by
        dsimp only [c]
        rcases eq_or_lt_of_le hr.1 with h_eq | hr_gt
        · have hrhs : rayPtOrRoot y (r - x.height) (by linarith [hr.2]) = .root := by
            dsimp only [rayPtOrRoot]; rw [dite_eq_right (by linarith)]
          rw [hrhs]
          by_cases hr0 : r ≤ 0
          · have hx_root := FiniteRayStar.height_eq_zero_iff.mp
              (le_antisymm (h_eq.le.trans hr0) x.height_nonneg)
            rw [dite_eq_left hr0, hx_root]
          · rw [dite_eq_right hr0, dite_eq_left h_eq.symm.le]
            dsimp only [rayPtOrRoot]; rw [dite_eq_right (by linarith)]
        · rw [dite_eq_right (not_le.mpr (x.height_nonneg.trans_lt hr_gt)),
            dite_eq_right (not_le.mpr hr_gt), dite_eq_left hr.2]
      let γ : ℝ → FiniteRayStar := fun s ↦ c (s * D)
      refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_⟩
      · dsimp only [γ, c]; rw [zero_mul, dite_eq_left le_rfl]
      · dsimp only [γ]
        rw [one_mul, hD_eq, hc2 (x.height + y.height) ⟨le_add_of_nonneg_right y.height_nonneg,
          le_rfl⟩]
        simp [rayPtOrRoot_self]
      · have hD0 : 0 ≤ D := dist_nonneg
        have hsI : s * D ∈ Icc 0 (x.height + y.height) :=
          ⟨mul_nonneg hs.1 hD0, hD_eq ▸ mul_le_of_le_one_left hD0 hs.2⟩
        have htI : t * D ∈ Icc 0 (x.height + y.height) :=
          ⟨mul_nonneg ht.1 hD0, hD_eq ▸ mul_le_of_le_one_left hD0 ht.2⟩
        refine (dist_le_sub_of_two_pieces (c := c) x.height_nonneg
          (le_add_of_nonneg_right y.height_nonneg)
          (fun u hu v hv huv ↦ ?_) (fun u hu v hv huv ↦ ?_)
          hsI htI (mul_le_mul_of_nonneg_right hst hD0)).trans_eq (by ring)
        · rw [hc1 u hu, hc1 v hv, dist_rayPtOrRoot _ (sub_nonneg.mpr hu.2) _ (sub_nonneg.mpr hv.2),
            show (x.height - u) - (x.height - v) = v - u by ring,
            abs_of_nonneg (sub_nonneg.mpr huv)]
        · rw [hc2 u hu, hc2 v hv, dist_rayPtOrRoot _ (sub_nonneg.mpr hu.1) _ (sub_nonneg.mpr hv.1),
            show (u - x.height) - (v - x.height) = -(v - u) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr huv)]

/-- `FiniteRayStar` is an unbounded metric space (`¬ BoundedSpace`). -/
theorem not_boundedSpace_finiteRayStar : ¬ BoundedSpace FiniteRayStar := fun hbdd ↦ by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hd := hC .root (.rayPt n ((n : ℝ) + 1) (by positivity) le_rfl)
  rw [dist_root_finiteRayStar, FiniteRayStar.height_rayPt] at hd; linarith

private lemma gromovProduct_root_finiteRayStar (x y : FiniteRayStar) :
    Metric.gromovProduct FiniteRayStar.root x y =
      if x.SameRay y then min x.height y.height else 0 := by
  have hgp := Metric.gromovProduct_eq FiniteRayStar.root x y
  rw [dist_root_finiteRayStar, dist_root_finiteRayStar, dist_finiteRayStar] at hgp
  split_ifs at hgp ⊢ with hxy
  · rcases le_total x.height y.height with hle | hle
    · rw [min_eq_left hle]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith
    · rw [min_eq_right hle]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgp; linarith
  · linarith

/-- `FiniteRayStar` is $0$-hyperbolic in the sense of Gromov. -/
theorem isGromovHyperbolicWith_zero_finiteRayStar :
    Metric.IsGromovHyperbolicWith 0 FiniteRayStar := by
  have htwo := Metric.IsGromovHyperbolicWith.of_basepoint (δ := 0) le_rfl FiniteRayStar.root
    fun x y z ↦ by
      rw [sub_zero, gromovProduct_root_finiteRayStar, gromovProduct_root_finiteRayStar,
        gromovProduct_root_finiteRayStar]
      by_cases hxy : x.SameRay y
      · by_cases hyz : y.SameRay z
        · rw [ite_eq_left hxy, ite_eq_left hyz, ite_eq_left (hxy.trans hyz)]
          exact le_min ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_right _ _))
        · rw [ite_eq_right hyz]; refine (min_le_right _ _).trans ?_
          split_ifs <;> [exact le_min x.height_nonneg z.height_nonneg; exact le_rfl]
      · rw [ite_eq_right hxy]; refine (min_le_left _ _).trans ?_
        split_ifs <;> [exact le_min x.height_nonneg z.height_nonneg; exact le_rfl]
  simpa only [mul_zero] using htwo

/-- Qualitative `Metric.IsGromovHyperbolic` instance for `FiniteRayStar`. -/
instance instIsGromovHyperbolicFiniteRayStar : Metric.IsGromovHyperbolic FiniteRayStar :=
  isGromovHyperbolicWith_zero_finiteRayStar.isGromovHyperbolic

/-- At every basepoint $p \in \mathrm{FiniteRayStar}$, the sequential Gromov boundary
`Metric.GromovBoundary p` is empty (`IsEmpty`). -/
theorem isEmpty_gromovBoundary_finiteRayStar (p : FiniteRayStar) :
    IsEmpty (Metric.GromovBoundary p) := by
  refine ⟨fun ξ ↦ ?_⟩
  obtain ⟨u, hu, -⟩ := (Metric.gromovBoundaryChangeBasepoint p .root ξ).exists_rep
  obtain ⟨N, hN⟩ := hu 1
  have huN_ge : 1 ≤ (u N).height := by
    have h1 := hN N le_rfl N le_rfl
    rwa [Metric.gromovProduct_self, dist_root_finiteRayStar] at h1
  cases hEq : u N with
  | root => rw [hEq, FiniteRayStar.height_root] at huN_ge; linarith
  | rayPt n₀ s hs0 hs1 =>
    have hle_all : ∀ k ≥ N, dist FiniteRayStar.root (u k) ≤ (n₀ : ℝ) + 1 := fun k hk ↦ by
      have hgp := hN N le_rfl k hk; rw [gromovProduct_root_finiteRayStar] at hgp
      have hsame : (u N).SameRay (u k) := by
        by_contra hns; rw [ite_eq_right hns] at hgp; norm_num at hgp
      rw [hEq] at hsame
      cases huk : u k with
      | root => rw [huk] at hsame; cases hsame
      | rayPt m t ht0 ht1 =>
        rw [huk, FiniteRayStar.sameRay_rayPt_iff] at hsame; subst hsame
        rw [dist_root_finiteRayStar, FiniteRayStar.height_rayPt]; exact ht1
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hu.tendsto_dist_atTop) ((n₀ : ℝ) + 2)
    linarith [hM (max N M) (le_max_right _ _), hle_all (max N M) (le_max_left _ _)]

private lemma conformalDist_root_le_of_not_sameRay (p : FiniteRayStar) {ε : ℝ} {x y : FiniteRayStar}
    (hx : x ≠ .root) (hns : ¬ x.SameRay y) :
    conformalDist p ε .root x ≤ conformalDist p ε x y := by
  refine le_csInf
    (isRectifiablyConnected_of_isLengthSpace.nonempty_conformalIntegralSet p ε x y)
    fun _ ⟨γ, hjoin, hrect, hr⟩ ↦ hr ▸ ?_
  let g : FiniteRayStar → ℝ := fun q ↦ if x.SameRay q then q.height else -q.height
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, g, dist_finiteRayStar]
    by_cases h1 : x.SameRay q₁
    · by_cases h2 : x.SameRay q₂
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h1.symm.trans h2)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 (h1.trans h)),
          sub_neg_eq_add, abs_of_nonneg (add_nonneg q₁.height_nonneg q₂.height_nonneg)]
    · by_cases h2 : x.SameRay q₂
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h ↦ h1 (h2.trans h.symm)),
          show -q₁.height - q₂.height = -(q₁.height + q₂.height) by ring, abs_neg,
          abs_of_nonneg (add_nonneg q₁.height_nonneg q₂.height_nonneg)]
      · rw [ite_eq_right h1, ite_eq_right h2, neg_sub_neg, abs_sub_comm]
        split_ifs with h12
        · exact le_rfl
        · exact abs_le.mpr ⟨by linarith [q₁.height_nonneg, q₂.height_nonneg],
            by linarith [q₁.height_nonneg, q₂.height_nonneg]⟩
  have hg_cont : ContinuousOn (g ∘ γ) (Icc 0 1) := hg_lip.continuous.comp_continuousOn hjoin.1
  have hgx_pos : 0 < g (γ 0) := by
    rw [hjoin.source]
    cases x with
    | root => exact absurd rfl hx
    | rayPt n s hs0 hs1 =>
      dsimp only [g]; rw [ite_eq_left (FiniteRayStar.sameRay_rayPt_iff.mpr rfl)]; exact hs0
  have hgy_nonpos : g (γ 1) ≤ 0 := by
    rw [hjoin.target]; dsimp only [g]; rw [ite_eq_right hns]; linarith [y.height_nonneg]
  obtain ⟨τ, hτ, hgτ⟩ : (0 : ℝ) ∈ (g ∘ γ) '' Icc 0 1 :=
    intermediate_value_Icc' zero_le_one hg_cont ⟨hgy_nonpos, hgx_pos.le⟩
  have hγτ : γ τ = .root := by
    dsimp only [Function.comp_apply, g] at hgτ; split_ifs at hgτ with hs
    · cases hq : γ τ with
      | root => rfl
      | rayPt m r hr0 hr1 => rw [hq, FiniteRayStar.height_rayPt] at hgτ; linarith
    · exact FiniteRayStar.height_eq_zero_iff.mp (neg_eq_zero.mp hgτ)
  let β := Metric.affineSubcurve γ 0 τ
  have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) 0 τ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨le_rfl, zero_le_one⟩ hτ
  have hβ_join : TauCeti.IsCurveJoining β x .root :=
    ⟨hjoin.1.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
      by simp [β, hjoin.source], by simp [β, hγτ]⟩
  have hβ_rect : Metric.IsRectifiableCurve β := hrect.affineSubcurve ⟨le_rfl, zero_le_one⟩ hτ
  rw [conformalDist_comm p ε .root x]
  refine (conformalDist_le_toReal_curveLIntegral p ε hβ_join hβ_rect).trans
    (ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hrect) ?_)
  rw [MeasureTheory.curveLIntegral_apply, MeasureTheory.curveLIntegral_apply,
    hrect.curveELIntegral_affineSubcurve_eq _ ⟨le_rfl, zero_le_one⟩ hτ,
    hrect.curveELIntegral_eq, min_eq_left hτ.1, max_eq_right hτ.1, variationOnFromTo.self]
  have hmem : variationOnFromTo γ (Icc 0 1) 0 τ ∈ Icc 0 (arcLength γ) := by
    rw [arcLength_def, ← hrect.image_variationOnFromTo_Icc]; exact ⟨τ, hτ, rfl⟩
  exact lintegral_mono_set (Icc_subset_Icc_right hmem.2)

/-- For every basepoint $p \in \mathrm{FiniteRayStar}$ and every $\epsilon > 0$, the conformal
deformation `ConformalDeformation p ε` is a **complete** metric space. -/
theorem completeSpace_conformalDeformation_finiteRayStar (p : FiniteRayStar) {ε : ℝ}
    (hε : 0 < ε) : CompleteSpace (ConformalDeformation p ε) :=
  Metric.complete_of_cauchySeq_tendsto fun w hw ↦ by
    let u : ℕ → FiniteRayStar := fun k ↦ (w k).toPoint
    let δ₀ : ℝ := conformalDensity p ε .root * Real.exp (-1) * min 1 (1 / ε)
    have hδ₀_pos : 0 < δ₀ :=
      mul_pos (mul_pos (conformalDensity_pos p ε .root) (Real.exp_pos _))
        (lt_min one_pos (by positivity))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw δ₀ hδ₀_pos
    have htail_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≥ N, (u k).height ≤ B := by
      by_cases hex : ∃ j ≥ N, 1 < (u j).height
      · obtain ⟨j₀, hj₀, hgt1⟩ := hex
        cases hEq : u j₀ with
        | root => rw [hEq, FiniteRayStar.height_root] at hgt1; linarith
        | rayPt n₀ s₀ hs₀0 hs₀1 =>
          refine ⟨(n₀ : ℝ) + 1, by positivity, fun k hk ↦ ?_⟩
          by_cases hs : (u j₀).SameRay (u k)
          · rw [hEq] at hs
            cases huk : u k with
            | root => rw [huk] at hs; cases hs
            | rayPt m t ht0 ht1 =>
              rw [huk, FiniteRayStar.sameRay_rayPt_iff] at hs; subst hs; exact ht1
          · exfalso
            have hd_lt : conformalDist p ε (u j₀) (u k) < δ₀ := by
              simpa only [dist_conformalDeformation, u] using hN j₀ hj₀ k hk
            have hj₀_ne : u j₀ ≠ .root := by rw [hEq]; rintro ⟨⟩
            have hd_root : 1 ≤ dist FiniteRayStar.root (u j₀) := by
              rw [dist_root_finiteRayStar]; exact hgt1.le
            have hge_min := (mul_le_mul_of_nonneg_left (min_le_min_right (1 / ε) hd_root)
              (mul_nonneg (conformalDensity_nonneg p ε .root) (Real.exp_nonneg _))).trans
              (conformalDist_ge_min isRectifiablyConnected_of_isLengthSpace p hε .root (u j₀))
            exact hd_lt.not_ge (hge_min.trans (conformalDist_root_le_of_not_sameRay p hj₀_ne hs))
      · push Not at hex; exact ⟨1, zero_le_one, hex⟩
    obtain ⟨B, hB0, hB⟩ := htail_bdd
    let R : ℝ := B + ∑ i ∈ Finset.range N, (u i).height
    have hu_height_le : ∀ k : ℕ, (u k).height ≤ R := fun k ↦ by
      by_cases hk : N ≤ k
      · linarith [hB k hk, Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ (u i).height_nonneg]
      · linarith [hB0, Finset.single_le_sum (fun i _ ↦ (u i).height_nonneg)
          (Finset.mem_range.mpr (lt_of_not_ge hk))]
    let M : ℝ := R + p.height
    have hρ_lo : ∀ k : ℕ, Real.exp (-ε * M) ≤ conformalDensity p ε (u k) := fun k ↦ by
      rw [conformalDensity_def, Real.exp_le_exp]
      have hdp : dist (u k) p ≤ M := by
        rw [dist_finiteRayStar]; split_ifs
        · exact abs_le.mpr ⟨by linarith [(u k).height_nonneg, p.height_nonneg, hu_height_le k],
            by linarith [(u k).height_nonneg, p.height_nonneg, hu_height_le k]⟩
        · linarith [hu_height_le k]
      nlinarith
    have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun η hη ↦ by
      let c := Real.exp (-ε * M) * Real.exp (-1); have hc_pos : 0 < c := by positivity
      let r₀ := min η (1 / ε); have hr₀_pos : 0 < r₀ := lt_min hη (by positivity)
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hw (c * r₀) (mul_pos hc_pos hr₀_pos)
      refine ⟨K, fun j hj k hk ↦ ?_⟩
      have hdm : conformalDist p ε (u j) (u k) < c * r₀ := by
        simpa only [dist_conformalDeformation, u] using hK j hj k hk
      have hc_le : c * min (dist (u j) (u k)) (1 / ε) ≤ conformalDist p ε (u j) (u k) :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hρ_lo j) (Real.exp_nonneg _))
          (le_min dist_nonneg (by positivity))).trans
          (conformalDist_ge_min isRectifiablyConnected_of_isLengthSpace p hε (u j) (u k))
      rcases min_lt_iff.mp (lt_of_mul_lt_mul_left (hc_le.trans_lt hdm) hc_pos.le) with hd | hinv
      · exact hd.trans_le (min_le_left _ _)
      · exact absurd (min_le_right η (1 / ε)) hinv.not_ge
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    exact ⟨.ofPoint q, ((continuous_ofPoint p ε).tendsto q).comp hq⟩

/-- On `FiniteRayStar`, the deformed metric boundary `DeformedMetricBoundary p ε` is empty for
every basepoint $p$ and every $\epsilon > 0$. -/
theorem isEmpty_deformedMetricBoundary_finiteRayStar (p : FiniteRayStar) {ε : ℝ} (hε : 0 < ε) :
    IsEmpty (DeformedMetricBoundary p ε) :=
  isEmpty_metricBoundary_iff_completeSpace.mpr
    (completeSpace_conformalDeformation_finiteRayStar p hε)

/-- Sharpness of `Nonempty (Metric.GromovBoundary p)` for uniformization: on the complete,
unbounded, geodesic, $0$-hyperbolic space `FiniteRayStar` (where $\delta_\infty X = \emptyset$),
`ConformalDeformation p ε` is complete and hence **not** $A$-uniform for any $\epsilon > 0$ and any
$A \in \mathbb{R}$. -/
theorem not_isUniformMetricSpace_conformalDeformation_finiteRayStar (p : FiniteRayStar) {ε : ℝ}
    (hε : 0 < ε) (A : ℝ) :
    ¬ IsUniformMetricSpace A (ConformalDeformation p ε) :=
  fun h ↦ h.not_completeSpace (completeSpace_conformalDeformation_finiteRayStar p hε)

end FiniteRayStarCounterexample

/-! ### 4. Combined End-to-End Hypothesis-Sharpness Witnesses -/

section CombinedSharpnessSummary

open scoped IoiZero

/-- Complete witness on `OpenHalfLine = Set.Ioi (0 : ℝ)` verifying geodesicity, length-space
structure, $0$-hyperbolicity, unboundedness, nonemptiness of the Gromov boundary, and absence of any
surjection from `GromovBoundaryTheta o ε` onto `DeformedMetricBoundary p ε` for $\epsilon > 0$. -/
theorem counterexample_boundary_identification_without_completeness :
    TauCeti.IsGeodesicSpace OpenHalfLine ∧
      TauCeti.IsLengthSpace OpenHalfLine ∧
      Metric.IsGromovHyperbolicWith 0 OpenHalfLine ∧
      ¬ BoundedSpace OpenHalfLine ∧
      Nonempty (Metric.GromovBoundary openHalfLineBase) ∧
      ∀ (p o : OpenHalfLine) {ε : ℝ}, 0 < ε →
        Subsingleton (GromovBoundaryTheta o ε) ∧
          Nontrivial (DeformedMetricBoundary p ε) ∧
          ¬ ∃ f : GromovBoundaryTheta o ε → DeformedMetricBoundary p ε, Function.Surjective f :=
  ⟨inferInstance, inferInstance, isGromovHyperbolicWith_zero_Ioi, not_boundedSpace_Ioi_zero,
    nonempty_gromovBoundary_Ioi, fun p o _ hε ↦ ⟨subsingleton_gromovBoundaryTheta_Ioi o _,
      nontrivial_deformedMetricBoundary_Ioi hε p,
      no_surjection_gromovBoundary_to_deformedMetricBoundary_Ioi p o hε⟩⟩

/-- Complete witness on `PuncturedComb` verifying geodesicity, length-space structure,
$0$-hyperbolicity, unboundedness, incompleteness, nonemptiness of the Gromov boundary, and
non-uniformity of `ConformalDeformation p ε` for all $p$, $\epsilon > 0$, and $A \in \mathbb{R}$. -/
theorem counterexample_uniformization_without_completeness :
    TauCeti.IsGeodesicSpace PuncturedComb ∧
      TauCeti.IsLengthSpace PuncturedComb ∧
      Metric.IsGromovHyperbolicWith 0 PuncturedComb ∧
      ¬ BoundedSpace PuncturedComb ∧
      ¬ CompleteSpace PuncturedComb ∧
      Nonempty (Metric.GromovBoundary puncturedCombBase) ∧
      ∀ (p : PuncturedComb) {ε : ℝ}, 0 < ε → ∀ A : ℝ,
        ¬ IsUniformMetricSpace A (ConformalDeformation p ε) :=
  ⟨inferInstance, inferInstance, isGromovHyperbolicWith_zero_puncturedComb,
    not_boundedSpace_puncturedComb, not_completeSpace_puncturedComb,
    nonempty_gromovBoundary_puncturedComb,
    fun p _ hε A ↦ not_isUniformMetricSpace_conformalDeformation_puncturedComb_of_basepoint p hε A⟩

/-- Complete witness on `FiniteRayStar` verifying completeness, geodesicity, length-space structure,
$0$-hyperbolicity, unboundedness, emptiness of the Gromov boundary, completeness of
`ConformalDeformation p ε`, and non-uniformity of `ConformalDeformation p ε` for $\epsilon > 0$. -/
theorem counterexample_uniformization_empty_gromovBoundary :
    CompleteSpace FiniteRayStar ∧
      TauCeti.IsGeodesicSpace FiniteRayStar ∧
      TauCeti.IsLengthSpace FiniteRayStar ∧
      Metric.IsGromovHyperbolicWith 0 FiniteRayStar ∧
      ¬ BoundedSpace FiniteRayStar ∧
      (∀ p : FiniteRayStar, IsEmpty (Metric.GromovBoundary p)) ∧
      ∀ (p : FiniteRayStar) {ε : ℝ}, 0 < ε →
        CompleteSpace (ConformalDeformation p ε) ∧
          IsEmpty (DeformedMetricBoundary p ε) ∧
          ∀ A : ℝ, ¬ IsUniformMetricSpace A (ConformalDeformation p ε) :=
  ⟨inferInstance, inferInstance, inferInstance, isGromovHyperbolicWith_zero_finiteRayStar,
    not_boundedSpace_finiteRayStar, isEmpty_gromovBoundary_finiteRayStar,
    fun p _ hε ↦ ⟨completeSpace_conformalDeformation_finiteRayStar p hε,
      isEmpty_deformedMetricBoundary_finiteRayStar p hε,
      not_isUniformMetricSpace_conformalDeformation_finiteRayStar p hε⟩⟩

end CombinedSharpnessSummary

end Papers.arxiv_2411_00906
