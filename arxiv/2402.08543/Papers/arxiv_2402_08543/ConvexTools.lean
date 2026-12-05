module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v1), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08543.GaussianSmoothing

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Proximal Fixed-Point Optimality and Metric Projection Calculus (`arXiv:2402.08543v1`)

Formalization of the proximal and metric-projection fixed-point characterizations and the metric
projection integral-matrix representation from Section 3.1 and Appendix D.2 of Haolin Zou, Arnab
Auddy, Kamiar Rahnama Rad, and Arian Maleki, *Theoretical Analysis of Leave-one-out Cross
Validation for Non-differentiable Penalties under High-dimensional Settings*
(`arXiv:2402.08543v1`), built on `Mathlib`, `TauCeti`, `VariationalAnalysis`, and `Optimization`
(and re-exporting `Papers.«arxiv-2402.08543».GaussianSmoothing`):

1. **Proximal and metric-projection fixed-point optimality (`lem:fix_eq_prox`, `eq:fix_eq_proj`)**:
   - Fixed-point equivalence `isMinOn_add_iff_eq_proximalOp` for objectives $L + R$ where $R$ is
     proper, epigraphically convex, and lower semicontinuous and $L$ is convex on the effective
     domain `{z | R z ≠ ⊤}` and differentiable at $x$, together with the closed-domain
     counterexample `exists_counterexample_prox_resolvent_empty_without_lsc` showing necessity of
     `LowerSemicontinuous R`.
   - Indicator-projection identity `proximalOp_charIndicator_eq_metricProj` linking
     `VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator Θ) 1` to
     `Optimization.metricProj Θ`.
   - Constrained fixed-point characterizations `isMinOn_iff_eq_metricProj` and
     `mem_and_isMinOn_iff_eq_metricProj` under convexity of $L$ on $\Theta$.
2. **Metric projection integral-matrix representation (`lem:proj_property`, `eq:f_prime_J`)**:
   - Existence of a matrix-valued curve `J : ℝ → Matrix (Fin p) (Fin p) ℝ` with `0 ⪯ J t ⪯ I`,
     eigenvalues in `[0, 1]`, interval integrability on `[0, 1]`, and exact displacement identity
     `metricProj Θ y - metricProj Θ x = (∫ t in 0..1, J t) (y - x)`
     (`exists_matrix_integral_eq_metricProj_sub`).
   - Segment-derivative Jacobian formulas `hasDerivAt_metricProj_segment` and
     `deriv_metricProj_segment` when `Optimization.metricProj Θ` is Fréchet differentiable at
     `(1 - t₀) • x + t₀ • y`.

## Main declarations

- `Papers.«arxiv-2402.08543».isMinOn_add_iff_eq_proximalOp`,
  `Papers.«arxiv-2402.08543».exists_counterexample_prox_resolvent_empty_without_lsc`,
  `Papers.«arxiv-2402.08543».proximalOp_charIndicator_eq_metricProj`,
  `Papers.«arxiv-2402.08543».isMinOn_iff_eq_metricProj`,
  `Papers.«arxiv-2402.08543».mem_and_isMinOn_iff_eq_metricProj`.
- `Papers.«arxiv-2402.08543».exists_matrix_integral_eq_metricProj_sub`,
  `Papers.«arxiv-2402.08543».hasDerivAt_metricProj_segment`,
  `Papers.«arxiv-2402.08543».deriv_metricProj_segment`.

## Source correspondence

Anchored to `Consistency_LO.tex` (`arXiv:2402.08543v1`):
- `\label{lem:fix_eq_prox}`, `\label{eq:fix_eq_prox}`, `\label{eq:min_L_R}`, and
  `\label{eq:fix_eq_proj}` (lines 457–495).
- `\label{lem:proj_property}` (lines 508–517), `\label{subsec:proof_proj_property}`
  (lines 1292–1327), and the Jacobian remark on `\label{eq:f_prime_J}` (lines 1329–1334).

## Formalization notes

- **Missing lower semicontinuity in `\label{lem:fix_eq_prox}`**: the proximal fixed-point lemma
  assumes $R$ is proper and convex with closed effective domain (citing Combettes and Wajs 2005,
  Proposition 3.1) without requiring `LowerSemicontinuous R`; even with closed effective domain
  `{x | R x ≠ ⊤} = [0, 1]`, `TauCeti.moreauYosidaResolvent` can be empty and the fixed-point
  equivalence fails (`exists_counterexample_prox_resolvent_empty_without_lsc`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2402_08543

/-! ### 1. Proximal and Metric Projection Fixed-Point Equivalence (`lem:fix_eq_prox`) -/

section ProximalFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_line_of_hasGradientAt {L : H → ℝ} {g x : H}
    (hL_grad : HasGradientAt L g x) (z : H) :
    HasDerivAt (fun t : ℝ ↦ L (x + t • (z - x))) ⟪g, z - x⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
  have hd : HasFDerivAt L (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • (z - x)) := by
    simpa only [zero_smul, add_zero] using hL_grad.hasFDerivAt
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H)]
  exact hd.comp_hasDerivAt (0 : ℝ) hline

private lemma tendsto_slope_line_of_hasGradientAt {L : H → ℝ} {g x : H}
    (hL_grad : HasGradientAt L g x) (z : H) :
    Tendsto (fun t : ℝ ↦ (L (x + t • (z - x)) - L x) / t) (𝓝[>] 0) (𝓝 ⟪g, z - x⟫_ℝ) := by
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_line_of_hasGradientAt hL_grad z).tendsto_slope_zero_right

private lemma inner_le_sub_of_convexOn_of_hasGradientAt {S : Set H} {L : H → ℝ}
    (hL_conv : ConvexOn ℝ S L) {x z g : H} (hx : x ∈ S) (hz : z ∈ S)
    (hL_grad : HasGradientAt L g x) :
    ⟪g, z - x⟫_ℝ ≤ L z - L x := by
  have hconv_line :
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ L (AffineMap.lineMap x z t)) :=
    (hL_conv.comp_affineMap (AffineMap.lineMap x z)).subset
      (fun _ ht ↦ hL_conv.1.lineMap_mem hx hz ht) (convex_Icc 0 1)
  have hline_eq :
      (fun t : ℝ ↦ L (AffineMap.lineMap x z t)) = fun t : ℝ ↦ L (x + t • (z - x)) :=
    funext fun t ↦ by rw [AffineMap.lineMap_apply_module]; congr 1; module
  have hderiv_line :
      HasDerivAt (fun t : ℝ ↦ L (AffineMap.lineMap x z t)) ⟪g, z - x⟫_ℝ 0 := by
    rw [hline_eq]
    exact hasDerivAt_line_of_hasGradientAt hL_grad z
  have hslope := hconv_line.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv_line
  rwa [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at hslope

/-- **Proximal fixed-point optimality equivalence** (`lem:fix_eq_prox`): for a proper,
epigraphically convex, lower-semicontinuous potential $R : H \to \overline{\mathbb{R}}$ and a
real-valued function $L : H \to \mathbb{R}$ that is convex on the effective domain
$\{z : H \mid R(z) \ne \top\}$ and differentiable at $x$ with gradient $g$,
$x = \mathrm{prox}_R(x - g)$ if and only if $x$ globally minimizes $L + R$. -/
theorem isMinOn_add_iff_eq_proximalOp {R : H → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential R)
    (hR_conv : Convex ℝ {q : H × ℝ | R q.1 ≤ q.2}) (hR_lsc : LowerSemicontinuous R)
    {L : H → ℝ} (hL_conv : ConvexOn ℝ {z : H | R z ≠ ⊤} L) {g x : H}
    (hL_grad : HasGradientAt L g x) :
    x = VariationalAnalysis.proximalOp R 1 (x - g) ↔
      IsMinOn (fun z ↦ (L z : EReal) + R z) Set.univ x := by
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hR_prop hR_conv hR_lsc zero_lt_one,
    NNReal.coe_one, inv_one, one_smul, sub_sub_cancel_left,
    TauCeti.mem_subdifferential_iff, isMinOn_univ_iff]
  constructor
  · rintro ⟨hx_bot, hx_top, hsub⟩ z
    rcases eq_or_ne (R z) ⊤ with hz_top | hz_top
    · rw [hz_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hgrad_le : ⟪g, z - x⟫_ℝ ≤ L z - L x :=
      inner_le_sub_of_convexOn_of_hasGradientAt hL_conv hx_top hz_top hL_grad
    have hR_le := hsub z
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_toReal hz_top (hR_prop.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hR_le
    rw [inner_neg_right, real_inner_comm] at hR_le
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top (hR_prop.ne_bot z),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · intro hmin
    have hx_bot : R x ≠ ⊥ := hR_prop.ne_bot x
    have hx_top : R x ≠ ⊤ := by
      obtain ⟨z₀, hz₀⟩ := hR_prop.exists_ne_top
      have hm₀ := hmin z₀
      intro hxt
      rw [hxt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hm₀
      exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hm₀
    refine ⟨hx_bot, hx_top, fun z ↦ ?_⟩
    rcases eq_or_ne (R z) ⊤ with hz_top | hz_top
    · rw [hz_top]; exact le_top
    have hx_eq : ((R x).toReal : EReal) = R x := EReal.coe_toReal hx_top hx_bot
    have hz_eq : ((R z).toReal : EReal) = R z := EReal.coe_toReal hz_top (hR_prop.ne_bot z)
    have hdiff_le : (R x).toReal - (R z).toReal ≤ ⟪g, z - x⟫_ℝ := by
      refine ge_of_tendsto (tendsto_slope_line_of_hasGradientAt hL_grad z) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      set w : H := (1 - t) • x + t • z
      have hw_eq : x + t • (z - x) = w := by dsimp only [w]; module
      have hcomb := TauCeti.le_coe_of_convex_epigraph hR_conv hx_top hz_top
        (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      have hw_top : R w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
      have hw_real : (R w).toReal ≤ (1 - t) * (R x).toReal + t * (R z).toReal := by
        rw [← EReal.coe_toReal hw_top (hR_prop.ne_bot w), EReal.coe_le_coe_iff] at hcomb
        exact hcomb
      have hm_w := hmin w
      rw [← hx_eq, ← EReal.coe_toReal hw_top (hR_prop.ne_bot w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm_w
      rw [hw_eq, le_div_iff₀ ht0]
      nlinarith
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, ← hx_eq, ← hz_eq, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

/-- Equivalence between the unit-step proximal operator of the characteristic indicator
$\delta_\Theta$ and the Hilbert metric projection $\Pi_\Theta$. -/
theorem proximalOp_charIndicator_eq_metricProj {Θ : Set H} (hΘ_ne : Θ.Nonempty)
    (hΘ_cl : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (u : H) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator Θ) 1 u =
      Optimization.metricProj Θ u := by
  have hprop : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator Θ) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot Θ,
      let ⟨z₀, hz₀⟩ := hΘ_ne; ⟨z₀, by simp [hz₀]⟩⟩
  have hconv : Convex ℝ {q : H × ℝ | VariationalAnalysis.charIndicator Θ q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hΘ_conv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator Θ) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hΘ_cl
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc zero_lt_one,
    NNReal.coe_one, inv_one, one_smul,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff (innerₗ H)]
  refine ⟨Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv u, fun y hy ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_comm]
  exact Optimization.inner_sub_metricProj_le_zero hΘ_ne hΘ_cl hΘ_conv u hy

/-- **Constrained projected-gradient fixed-point characterization** (`eq:fix_eq_proj`):
for nonempty closed convex $\Theta$, $L$ convex on $\Theta$, $x \in \Theta$, and
`HasGradientAt L g x`, $x$ minimizes $L$ on $\Theta$ if and only if $x = \Pi_\Theta(x - g)$. -/
theorem isMinOn_iff_eq_metricProj {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_cl : IsClosed Θ)
    (hΘ_conv : Convex ℝ Θ) {L : H → ℝ} (hL_conv : ConvexOn ℝ Θ L) {x : H} (hx : x ∈ Θ)
    {g : H} (hL_grad : HasGradientAt L g x) :
    IsMinOn L Θ x ↔ x = Optimization.metricProj Θ (x - g) := by
  rw [Optimization.eq_metricProj_iff hΘ_ne hΘ_cl hΘ_conv]
  have hvi_iff : (x ∈ Θ ∧ ∀ y ∈ Θ, ⟪(x - g) - x, y - x⟫_ℝ ≤ 0) ↔ ∀ y ∈ Θ, 0 ≤ ⟪g, y - x⟫_ℝ := by
    refine ⟨fun ⟨_, h⟩ y hy ↦ ?_, fun h ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
    · have hy' := h y hy
      rwa [sub_sub_cancel_left, inner_neg_left, neg_nonpos] at hy'
    · rw [sub_sub_cancel_left, inner_neg_left, neg_nonpos]
      exact h y hy
  rw [hvi_iff, isMinOn_iff]
  constructor
  · intro hmin y hy
    refine ge_of_tendsto (tendsto_slope_line_of_hasGradientAt hL_grad y) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : x + t • (y - x) ∈ Θ := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hΘ_conv hx hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    exact div_nonneg (sub_nonneg.2 (hmin _ hmem)) ht0.le
  · intro hvi y hy
    linarith [inner_le_sub_of_convexOn_of_hasGradientAt hL_conv hx hy hL_grad, hvi y hy]

/-- Constrained fixed-point optimality characterization without an a priori membership assumption
$x \in \Theta$: for nonempty closed convex $\Theta$, $L$ convex on $\Theta$ and differentiable at
$x$, `x ∈ Θ ∧ IsMinOn L Θ x ↔ x = Optimization.metricProj Θ (x - gradient L x)`. -/
theorem mem_and_isMinOn_iff_eq_metricProj {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_cl : IsClosed Θ)
    (hΘ_conv : Convex ℝ Θ) {L : H → ℝ} (hL_conv : ConvexOn ℝ Θ L) {x : H}
    (hL_diff : DifferentiableAt ℝ L x) :
    x ∈ Θ ∧ IsMinOn L Θ x ↔ x = Optimization.metricProj Θ (x - gradient L x) := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact (isMinOn_iff_eq_metricProj hΘ_ne hΘ_cl hΘ_conv hL_conv hx hL_diff.hasGradientAt).mp hmin
  · intro hxeq
    have hx : x ∈ Θ := hxeq ▸ Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv _
    exact ⟨hx,
      (isMinOn_iff_eq_metricProj hΘ_ne hΘ_cl hΘ_conv hL_conv hx hL_diff.hasGradientAt).mpr hxeq⟩

/-- Counterexample showing that the `LowerSemicontinuous R` hypothesis in Combettes–Wajs (2005,
Proposition 3.1) and `isMinOn_add_iff_eq_proximalOp` (`lem:fix_eq_prox`) is essential even when the
effective domain $\{x \mid R(x) \ne \top\}$ is closed: for $R(0) = 1$, $R(x) = 0$ on $(0, 1]$, and
$R(x) = \top$ outside $[0, 1]$ with $L \equiv 0$, $R$ is proper and epigraphically convex with
closed effective domain $[0, 1]$, yet $R$ is not lower semicontinuous, its Moreau–Yosida resolvent
at $0$ is empty, and $0 = \mathrm{prox}_R(0 - 0)$ does not minimize $L + R$. -/
theorem exists_counterexample_prox_resolvent_empty_without_lsc :
    ∃ (R : ℝ → EReal) (L : ℝ → ℝ),
      VariationalAnalysis.IsProperPotential R ∧
      Convex ℝ {q : ℝ × ℝ | R q.1 ≤ q.2} ∧
      IsClosed {x : ℝ | R x ≠ ⊤} ∧
      ¬ LowerSemicontinuous R ∧
      ConvexOn ℝ {x : ℝ | R x ≠ ⊤} L ∧
      HasGradientAt L 0 0 ∧
      TauCeti.moreauYosidaResolvent R 1 (0 - 0) = ∅ ∧
      ((0 : ℝ) = VariationalAnalysis.proximalOp R 1 (0 - 0) ∧
        ¬ IsMinOn (fun z ↦ (L z : EReal) + R z) Set.univ 0) := by
  let R : ℝ → EReal := fun x ↦ if x = 0 then 1 else if x ∈ Set.Ioc (0 : ℝ) 1 then 0 else ⊤
  let L : ℝ → ℝ := fun _ ↦ 0
  have hR_zero : R 0 = ((1 : ℝ) : EReal) := by
    dsimp only [R]; rw [ite_eq_left rfl, EReal.coe_one]
  have hR_ioc : ∀ {x : ℝ}, x ∈ Set.Ioc (0 : ℝ) 1 → R x = ((0 : ℝ) : EReal) := by
    intro x hx
    dsimp only [R]; rw [ite_eq_right hx.1.ne', ite_eq_left hx, EReal.coe_zero]
  have hR_out : ∀ {x : ℝ}, x ∉ Set.Icc (0 : ℝ) 1 → R x = ⊤ := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨le_rfl, zero_le_one⟩
    have hx1 : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hx ⟨h.1.le, h.2⟩
    dsimp only [R]; rw [ite_eq_right hx0, ite_eq_right hx1]
  have hdom : {x : ℝ | R x ≠ ⊤} = Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      exact hx (hR_out hnot)
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · rw [Set.mem_ofPred_eq, hR_zero]; exact EReal.coe_ne_top 1
      · rw [Set.mem_ofPred_eq, hR_ioc ⟨hpos, h1⟩]; exact EReal.coe_ne_top 0
  have hprop : VariationalAnalysis.IsProperPotential R := by
    refine ⟨fun z ↦ ?_, 1, ?_⟩
    · by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
      · rcases eq_or_lt_of_le hz.1 with rfl | hpos
        · rw [hR_zero]; exact EReal.coe_ne_bot 1
        · rw [hR_ioc ⟨hpos, hz.2⟩]; exact EReal.coe_ne_bot 0
      · rw [hR_out hz]; exact top_ne_bot
    · rw [hR_ioc ⟨zero_lt_one, le_rfl⟩]; exact EReal.coe_ne_top 0
  have hconv : Convex ℝ {q : ℝ × ℝ | R q.1 ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx₁ hx₂ ⊢
    have hx₁_mem : x₁ ∈ Set.Icc (0 : ℝ) 1 := hdom ▸ ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hx₁
    have hx₂_mem : x₂ ∈ Set.Icc (0 : ℝ) 1 := hdom ▸ ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hx₂
    have hr_bound : ∀ x r : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → R x ≤ r →
        0 ≤ r ∧ (x = 0 → 1 ≤ r) := by
      intro x r hx hr
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · rw [hR_zero, EReal.coe_le_coe_iff] at hr
        exact ⟨zero_le_one.trans hr, fun _ ↦ hr⟩
      · rw [hR_ioc ⟨hpos, hx.2⟩, EReal.coe_le_coe_iff] at hr
        exact ⟨hr, fun h ↦ False.elim (hpos.ne' h)⟩
    obtain ⟨hr₁0, hr₁1⟩ := hr_bound x₁ r₁ hx₁_mem hx₁
    obtain ⟨hr₂0, hr₂1⟩ := hr_bound x₂ r₂ hx₂_mem hx₂
    have hz_mem : a * x₁ + b * x₂ ∈ Set.Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 hx₁_mem hx₂_mem ha hb hab
    rcases eq_or_lt_of_le hz_mem.1 with hz0 | hz_pos
    · have ha1 : a ≤ a * r₁ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · have hx₁0 : x₁ = 0 := by nlinarith [hx₁_mem.1, hx₂_mem.1]
          nlinarith [hr₁1 hx₁0]
      have hb1 : b ≤ b * r₂ := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp
        · have hx₂0 : x₂ = 0 := by nlinarith [hx₁_mem.1, hx₂_mem.1]
          nlinarith [hr₂1 hx₂0]
      rw [← hz0, hR_zero, EReal.coe_le_coe_iff]
      linarith
    · rw [hR_ioc ⟨hz_pos, hz_mem.2⟩, EReal.coe_le_coe_iff]
      nlinarith
  have hcl : IsClosed {x : ℝ | R x ≠ ⊤} := hdom ▸ isClosed_Icc
  have hnot_lsc : ¬ LowerSemicontinuous R := by
    intro hlsc
    have hlt : ((1 / 2 : ℝ) : EReal) < R 0 := by
      rw [hR_zero, EReal.coe_lt_coe_iff]; norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc 0 _ hlt)
    set x₀ : ℝ := min (ε / 2) 1
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hε) zero_lt_one
    have hx₀_le : x₀ ≤ 1 := min_le_right _ _
    have hx₀_dist : dist x₀ 0 < ε := by
      rw [dist_zero_right, Real.norm_of_nonneg hx₀_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hRx₀ : ((1 / 2 : ℝ) : EReal) < R x₀ := hball hx₀_dist
    rw [hR_ioc ⟨hx₀_pos, hx₀_le⟩, EReal.coe_lt_coe_iff] at hRx₀
    linarith
  have hL_conv : ConvexOn ℝ {x : ℝ | R x ≠ ⊤} L :=
    convexOn_const 0 (hdom ▸ convex_Icc 0 1)
  have hL_grad : HasGradientAt L 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) (0 : ℝ)
  have hempty : TauCeti.moreauYosidaResolvent R 1 (0 - 0) = ∅ := by
    rw [sub_self]
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmin := (TauCeti.mem_moreauYosidaResolvent_iff.1 hy).2
    have h1 := hmin 1 (edist_ne_top 0 1)
    have hR1 : R 1 = ((0 : ℝ) : EReal) := hR_ioc ⟨zero_lt_one, le_rfl⟩
    have hed1 : edist (0 : ℝ) 1 ^ 2 / (2 * (1 : ℝ≥0)) = ENNReal.ofReal ((1 : ℝ) ^ 2 / 2) := by
      rw [edist_dist, dist_zero_left, Real.norm_of_nonneg zero_le_one,
        ENNReal.coe_one, mul_one, ← ENNReal.ofReal_pow zero_le_one,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hy_top : R y ≠ ⊤ := by
      intro hRy
      rw [hRy, hR1, EReal.coe_zero, zero_add,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _),
        top_le_iff, EReal.coe_ennreal_eq_top_iff] at h1
      have hfin : edist (0 : ℝ) 1 ^ 2 / (2 * (1 : ℝ≥0)) ≠ ⊤ := by simp [edist_dist]
      exact hfin h1
    have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := hdom ▸ hy_top
    have hy_ne0 : y ≠ 0 := by
      rintro rfl
      have hed0 : edist (0 : ℝ) 0 ^ 2 / (2 * (1 : ℝ≥0)) = 0 := by simp
      rw [hR_zero, hR1, EReal.coe_zero, hed0, hed1, EReal.coe_ennreal_zero, add_zero, zero_add,
        EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff] at h1
      linarith
    have hy_ioc : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy_icc.1 (Ne.symm hy_ne0), hy_icc.2⟩
    have hRy : R y = 0 := by rw [hR_ioc hy_ioc, EReal.coe_zero]
    have hy2_pos : 0 < y / 2 := half_pos hy_ioc.1
    have hy2_ioc : y / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy2_pos, by linarith [hy_ioc.2]⟩
    have hRy2 : R (y / 2) = 0 := by rw [hR_ioc hy2_ioc, EReal.coe_zero]
    have h2 := hmin (y / 2) (edist_ne_top 0 (y / 2))
    rw [hRy, hRy2, zero_add, zero_add, EReal.coe_ennreal_le_coe_ennreal_iff] at h2
    have hed_y : edist (0 : ℝ) y ^ 2 / (2 * (1 : ℝ≥0)) = ENNReal.ofReal (y ^ 2 / 2) := by
      rw [edist_dist, dist_zero_left, Real.norm_of_nonneg hy_ioc.1.le,
        ENNReal.coe_one, mul_one, ← ENNReal.ofReal_pow hy_ioc.1.le,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hed_y2 : edist (0 : ℝ) (y / 2) ^ 2 / (2 * (1 : ℝ≥0)) =
        ENNReal.ofReal ((y / 2) ^ 2 / 2) := by
      rw [edist_dist, dist_zero_left, Real.norm_of_nonneg hy2_pos.le,
        ENNReal.coe_one, mul_one, ← ENNReal.ofReal_pow hy2_pos.le,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hed_y, hed_y2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    nlinarith [hy_ioc.1]
  have hprox0 : (0 : ℝ) = VariationalAnalysis.proximalOp R 1 (0 - 0) := by
    rw [VariationalAnalysis.proximalOp_def, hempty]
    simp [Set.not_nonempty_empty]
  have hnot_min : ¬ IsMinOn (fun z ↦ (L z : EReal) + R z) Set.univ 0 := by
    intro hmin0
    have hle := isMinOn_univ_iff.1 hmin0 1
    dsimp only [L] at hle
    rw [EReal.coe_zero, zero_add, zero_add, hR_zero, hR_ioc ⟨zero_lt_one, le_rfl⟩,
      EReal.coe_le_coe_iff] at hle
    linarith
  exact ⟨R, L, hprop, hconv, hcl, hnot_lsc, hL_conv, hL_grad, hempty, hprox0, hnot_min⟩

end ProximalFixedPoint

/-! ### 2. Metric Projection Integral-Matrix Representation (`lem:proj_property`) -/

section ProjectionMatrixProperty

private lemma eigenvalues_le_one_of_one_sub_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (h1A : (1 - A).PosSemidef) (i : Fin p) :
    hA.eigenvalues i ≤ 1 := by
  let v : EuclideanSpace ℝ (Fin p) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_eig : A *ᵥ v.ofLp = hA.eigenvalues i • v.ofLp := hA.mulVec_eigenvectorBasis i
  have hpos : 0 ≤ star v.ofLp ⬝ᵥ ((1 - A) *ᵥ v.ofLp) := h1A.dotProduct_mulVec_nonneg v.ofLp
  have hcalc : star v.ofLp ⬝ᵥ ((1 - A) *ᵥ v.ofLp) = 1 - hA.eigenvalues i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (star v.ofLp) v.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  linarith

private lemma dotProduct_smul_rankOne_mulVec {p : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin p))
    (z : Fin p → ℝ) :
    star z ⬝ᵥ ((c • Matrix.of (fun i j : Fin p ↦ w i * w j)) *ᵥ z) =
      c * (∑ i : Fin p, z i * w i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    star_trivial]
  calc ∑ i : Fin p, z i * ∑ j : Fin p, c * (w i * w j) * z j
      = ∑ i : Fin p, (c * (z i * w i)) * ∑ j : Fin p, z j * w j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : Fin p, c * (z i * w i)) * ∑ j : Fin p, z j * w j :=
        (Finset.sum_mul Finset.univ (fun i ↦ c * (z i * w i)) (∑ j : Fin p, z j * w j)).symm
    _ = c * (∑ i : Fin p, z i * w i) ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc, ← sq]

private lemma posSemidef_rankOne_scaled {p : ℕ} {w : EuclideanSpace ℝ (Fin p)} {c : ℝ}
    (hc : 0 ≤ c) :
    (c • Matrix.of (fun i j : Fin p ↦ w i * w j)).PosSemidef := by
  let M : Matrix (Fin p) (Fin p) ℝ := c • Matrix.of (fun i j : Fin p ↦ w i * w j)
  have hsymm : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_comm (w j) (w i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun z ↦ ?_
  rw [dotProduct_smul_rankOne_mulVec]
  exact mul_nonneg hc (sq_nonneg _)

/-- **Metric projection integral-matrix representation** (`lem:proj_property`): for any nonempty
closed convex set $\Theta \subseteq \mathbb{R}^p$ and any $x, y \in \mathbb{R}^p$, there exists a
matrix-valued function $J : \mathbb{R} \to \mathbb{R}^{p \times p}$ with
$0 \preceq J(t) \preceq I_p$ (so all eigenvalues of $J(t)$ lie in $[0, 1]$) on $[0, 1]$,
interval integrable on $[0, 1]$, such that
$\Pi_\Theta(y) - \Pi_\Theta(x) = \left(\int_0^1 J(t)\,dt\right)(y - x)$. -/
theorem exists_matrix_integral_eq_metricProj_sub {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_ne : Θ.Nonempty) (hΘ_cl : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    ∃ (J : ℝ → Matrix (Fin p) (Fin p) ℝ)
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (J t).PosSemidef),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - J t).PosSemidef) ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin p),
        0 ≤ (hJ t ht).isHermitian.eigenvalues i ∧
        (hJ t ht).isHermitian.eigenvalues i ≤ 1) ∧
      IntervalIntegrable J volume 0 1 ∧
      Optimization.metricProj Θ y - Optimization.metricProj Θ x =
        (∫ t in (0 : ℝ)..1, J t).toEuclideanLin (y - x) := by
  let p₁ := Optimization.metricProj Θ y
  let p₂ := Optimization.metricProj Θ x
  set w : EuclideanSpace ℝ (Fin p) := p₁ - p₂
  set u : EuclideanSpace ℝ (Fin p) := y - x
  have hp₁ : p₁ ∈ Θ := Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv y
  have hp₂ : p₂ ∈ Θ := Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv x
  have hvi₁ : ⟪y - p₁, p₂ - p₁⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hΘ_ne hΘ_cl hΘ_conv y hp₂
  have hvi₂ : ⟪x - p₂, p₁ - p₂⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hΘ_ne hΘ_cl hΘ_conv x hp₁
  have hfirm : ‖w‖ ^ 2 ≤ ⟪u, w⟫_ℝ := by
    have h1 : ⟪-(y - p₁), w⟫_ℝ ≤ 0 := by
      simpa only [inner_neg_left, neg_nonpos, show p₂ - p₁ = -w by dsimp [w]; abel,
        inner_neg_right, neg_neg] using hvi₁
    have h2 : ⟪x - p₂, w⟫_ℝ ≤ 0 := hvi₂
    have hsum : ⟪w - u, w⟫_ℝ ≤ 0 := by
      have hsplit : w - u = -(y - p₁) + (x - p₂) := by dsimp [w, u]; abel
      rw [hsplit, inner_add_left]
      linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
    linarith [real_inner_comm u w]
  have hcomp : CompleteSpace (Matrix (Fin p) (Fin p) ℝ) := FiniteDimensional.completeSpace ℝ _
  by_cases hw : w = 0
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ Matrix.PosSemidef.zero, fun _ _ ↦ ?_, fun _ ht i ↦ ?_,
      intervalIntegrable_const, ?_⟩
    · simpa only [sub_zero] using Matrix.PosSemidef.one
    · refine ⟨Matrix.PosSemidef.eigenvalues_nonneg Matrix.PosSemidef.zero i,
        eigenvalues_le_one_of_one_sub_posSemidef Matrix.PosSemidef.zero.isHermitian ?_ i⟩
      simpa only [sub_zero] using Matrix.PosSemidef.one
    · simp only [intervalIntegral.integral_const, sub_zero, smul_zero, map_zero]
      exact hw
  · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
    have huw_pos : 0 < ⟪u, w⟫_ℝ := hw_pos.trans_le hfirm
    let M : Matrix (Fin p) (Fin p) ℝ := (⟪u, w⟫_ℝ)⁻¹ • Matrix.of (fun i j ↦ w i * w j)
    have hM_psd : M.PosSemidef := posSemidef_rankOne_scaled (inv_nonneg.2 huw_pos.le)
    have h1M_psd : (1 - M).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_one.sub hM_psd.isHermitian) fun z ↦ ?_
      let zv : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 z
      have hdot1 : star z ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ z) = ‖zv‖ ^ 2 := by
        rw [Matrix.one_mulVec, dotProduct_comm (star z) z,
          ← show zv.ofLp = z from rfl, ← EuclideanSpace.inner_eq_star_dotProduct,
          real_inner_self_eq_norm_sq]
      have hdotM : star z ⬝ᵥ (M *ᵥ z) = (⟪u, w⟫_ℝ)⁻¹ * ⟪zv, w⟫_ℝ ^ 2 := by
        rw [dotProduct_smul_rankOne_mulVec]
        have hinner : ⟪zv, w⟫_ℝ = ∑ i : Fin p, z i * w i := by
          simp [zv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hinner]
      rw [Matrix.sub_mulVec, dotProduct_sub, hdot1, hdotM]
      have hcs : ⟪zv, w⟫_ℝ ^ 2 ≤ ‖zv‖ ^ 2 * ‖w‖ ^ 2 := by
        have hsq := mul_self_le_mul_self (abs_nonneg ⟪zv, w⟫_ℝ) (abs_real_inner_le_norm zv w)
        nlinarith [sq_abs ⟪zv, w⟫_ℝ]
      have hratio : (⟪u, w⟫_ℝ)⁻¹ * ‖w‖ ^ 2 ≤ 1 := by
        rw [inv_mul_le_one₀ huw_pos]
        exact hfirm
      have hbound : (⟪u, w⟫_ℝ)⁻¹ * ⟪zv, w⟫_ℝ ^ 2 ≤ ‖zv‖ ^ 2 := by
        calc (⟪u, w⟫_ℝ)⁻¹ * ⟪zv, w⟫_ℝ ^ 2
            ≤ (⟪u, w⟫_ℝ)⁻¹ * (‖zv‖ ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 huw_pos.le)
          _ = ‖zv‖ ^ 2 * ((⟪u, w⟫_ℝ)⁻¹ * ‖w‖ ^ 2) := by ring
          _ ≤ ‖zv‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hratio (sq_nonneg ‖zv‖)
          _ = ‖zv‖ ^ 2 := mul_one _
      linarith
    refine ⟨fun _ ↦ M, fun _ _ ↦ hM_psd, fun _ _ ↦ h1M_psd, fun _ ht i ↦
      ⟨hM_psd.eigenvalues_nonneg i,
        eigenvalues_le_one_of_one_sub_posSemidef hM_psd.isHermitian h1M_psd i⟩,
      intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    ext i
    simp only [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hinner : ∑ j : Fin p, w j * u j = ⟪u, w⟫_ℝ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc w i
        = (⟪u, w⟫_ℝ)⁻¹ * w i * ⟪u, w⟫_ℝ := by field_simp [huw_pos.ne']
      _ = (⟪u, w⟫_ℝ)⁻¹ * w i * ∑ j : Fin p, w j * u j := by rw [hinner]
      _ = ∑ j : Fin p, (⟪u, w⟫_ℝ)⁻¹ * (w i * w j) * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- **Jacobian chain rule along a segment for metric projection** (`eq:f_prime_J` remark): when
`Optimization.metricProj Θ` has Fréchet derivative $D$ at $(1 - t_0) x + t_0 y$, the curve
$t \mapsto \Pi_\Theta((1 - t) x + t y)$ has derivative $D(y - x)$ at $t_0$. -/
theorem hasDerivAt_metricProj_segment {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {x y : EuclideanSpace ℝ (Fin p)} {t₀ : ℝ}
    {D : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hD : HasFDerivAt (Optimization.metricProj Θ) D ((1 - t₀) • x + t₀ • y)) :
    HasDerivAt (fun t : ℝ ↦ Optimization.metricProj Θ ((1 - t) • x + t • y)) (D (y - x)) t₀ := by
  have hseg_eq :
      (fun t : ℝ ↦ (1 - t) • x + t • y) = fun t : ℝ ↦ x + t • (y - x) :=
    funext fun t ↦ by module
  have hseg : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • y) (y - x) t₀ := by
    rw [hseg_eq]
    simpa using ((hasDerivAt_id t₀).smul_const (y - x)).const_add x
  exact hD.comp_hasDerivAt t₀ hseg

/-- Explicit `deriv` formula along a segment when `Optimization.metricProj Θ` is differentiable at
$(1 - t_0) x + t_0 y$:
`(d/dt)|_{t = t₀} Π_Θ((1 - t) x + t y) = fderiv ℝ (Π_Θ) ((1 - t₀) x + t₀ y) (y - x)`. -/
theorem deriv_metricProj_segment {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {x y : EuclideanSpace ℝ (Fin p)} {t₀ : ℝ}
    (hdiff : DifferentiableAt ℝ (Optimization.metricProj Θ) ((1 - t₀) • x + t₀ • y)) :
    deriv (fun t : ℝ ↦ Optimization.metricProj Θ ((1 - t) • x + t • y)) t₀ =
      fderiv ℝ (Optimization.metricProj Θ) ((1 - t₀) • x + t₀ • y) (y - x) :=
  (hasDerivAt_metricProj_segment hdiff.hasFDerivAt).deriv

end ProjectionMatrixProperty

end Papers.arxiv_2402_08543

end
