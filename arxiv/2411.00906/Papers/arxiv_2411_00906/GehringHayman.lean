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

public import Papers.arxiv_2411_00906.ShortArcsAndRoads
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Gehring–Hayman Theorem for Short Arcs in Gromov Hyperbolic Spaces

Complete proof under standard Lean axioms of the Gehring–Hayman theorem for $h$-short arcs in
Gromov $\delta$-hyperbolic metric spaces from Allu and Jose, *Uniformization of intrinsic Gromov
hyperbolic spaces* (`arXiv:2411.00906v1`).

Given a continuous positive density $\rho : X \to (0, \infty)$ satisfying the two-sided log-Harnack
oscillation bound
$$\exp(-\varepsilon\,\mathrm{dist}(x, y)) \le \frac{\rho(x)}{\rho(y)} \le
  \exp(\varepsilon\,\mathrm{dist}(x, y))$$
for $0 < \varepsilon \le \varepsilon_0(\delta, h)$, any $h$-short arc $\alpha$ from $x$ to $y$ with
$l(\alpha) \le 2\,\mathrm{dist}(x, y)$ minimizes $\rho$-weighted curve length up to a multiplicative
constant $K(\delta, h)$ depending only on $\delta$ and $h$ among all curves $\gamma$ joining $x$ to
$y$. The proof combines a small-scale comparison ($l(\gamma) < 1$) with a large-scale ($l(\gamma)
\ge 1$) Frink chain-metrization estimate on the Gromov-product premetric
$\sigma_w(u, v) = \exp(-a (u \mid v)_w)$ and a Tonelli integral swap against the $(1, h)$-rough
geodesic exponential decay along $\alpha$.

## Main declarations

- `Papers.arxiv_2411_00906.IsLogHarnackDensity`,
  `Papers.arxiv_2411_00906.isLogHarnackDensity_exp_neg_mul_dist`,
  `Papers.arxiv_2411_00906.weightedCurveLength`,
  `Papers.arxiv_2411_00906.weightedCurveLength_lt_top`:
  log-Harnack continuous positive densities, conformal exponential benchmark densities, and
  non-rectifiability-guarded weighted curve length in $\mathbb{R}_{\ge 0}^\infty$.
- `Papers.arxiv_2411_00906.gehringHaymanDecay`,
  `Papers.arxiv_2411_00906.gehringHaymanEps0`,
  `Papers.arxiv_2411_00906.gehringHaymanEps0_lt_one`,
  `Papers.arxiv_2411_00906.gehringHaymanEps0_mul_lt_one_fifth`,
  `Papers.arxiv_2411_00906.gehringHaymanConst`,
  `Papers.arxiv_2411_00906.one_le_gehringHaymanConst`:
  explicit decay exponent, admissible log-Harnack threshold $\varepsilon_0(\delta, h) > 0$
  satisfying $\varepsilon_0(\delta, h) < 1$ and $\varepsilon_0(\delta, h)\,\delta < 1 / 5$, and
  multiplicative Gehring–Hayman constant $K(\delta, h) \ge 1$.
- `Papers.arxiv_2411_00906.gromovExpPremetric`,
  `Papers.arxiv_2411_00906.gromovExpPremetric_quasi_ultrametric`,
  `Papers.arxiv_2411_00906.quarter_mul_gromovExpPremetric_le_chainLength`:
  basepoint-indexed exponential Gromov-product premetric and Frink $2$-quasi-ultrametric chain
  lower bound.
- `Papers.arxiv_2411_00906.gehring_hayman_curveLIntegral`,
  `Papers.arxiv_2411_00906.gehring_hayman_curveLIntegral_toReal`,
  `Papers.arxiv_2411_00906.gehring_hayman_weightedCurveLength`,
  `Papers.arxiv_2411_00906.gehring_hayman_short_arcs`,
  `Papers.arxiv_2411_00906.exists_shortArc_weightedCurveLength_le`:
  quantitative and existential Gehring–Hayman inequalities for `MeasureTheory.curveLIntegral` and
  `weightedCurveLength`.

## Source correspondence

Citing `main.tex` (`arXiv:2411.00906v1`):
- §2.3, eqs. (2.2)–(2.4) (`\label{density}`, lines 193–208) and §2.5, eq. (2.8)
  (`\label{allu_jose_02_0003}`, lines 286–290): `IsLogHarnackDensity`, `isLogHarnackDensity_def`,
  `isLogHarnackDensity_iff`, `IsLogHarnackDensity.mono`, `isLogHarnackDensity_exp_neg_mul_dist`,
  `isLogHarnackDensity_exp_neg_mul_dist_left`, `weightedCurveLength`,
  `weightedCurveLength_of_isRectifiableCurve`, `weightedCurveLength_of_not_isRectifiableCurve`,
  `curveLIntegral_lt_top`, `weightedCurveLength_lt_top`.
- §1, Theorem 1.3 (`\label{thm2}`, lines 155–157) and §2.5, Theorem 2.6
  (`\label{allu_jose_02_0002}`, eq. (2.9) `\label{allu_jose_02_0004}`, lines 280–297):
  `gehringHaymanDecay`, `gehringHaymanEps0`,
  `gehringHaymanEps0_pos`, `gehringHaymanEps0_lt_one`, `gehringHaymanEps0_mul_lt_one_fifth`,
  `gehringHaymanEps0_lt_inv_five_mul`, `gehringHaymanConst`, `one_le_gehringHaymanConst`,
  `gehringHaymanConst_pos`, `gromovExpPremetric`, `quarter_mul_gromovExpPremetric_le_chainLength`,
  `gehring_hayman_curveLIntegral`, `gehring_hayman_curveLIntegral_toReal`,
  `gehring_hayman_weightedCurveLength`, `gehring_hayman_short_arcs`,
  `exists_shortArc_weightedCurveLength_le`, `gehring_hayman_real_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_00906

/-! ### 1. Log-Harnack Densities and Guarded Weighted Curve Length -/

section LogHarnackAndWeightedLength

/-- Continuous strictly positive density $\rho : X \to \mathbb{R}$ satisfying the two-sided
log-Harnack oscillation inequality
$\exp(-\varepsilon\,\mathrm{dist}(x, y)) \le \rho(x) / \rho(y) \le
\exp(\varepsilon\,\mathrm{dist}(x, y))$ for all $x, y \in X$. -/
def IsLogHarnackDensity {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (ρ : X → ℝ) : Prop :=
  Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
    ∀ x y : X, Real.exp (-ε * dist x y) ≤ ρ x / ρ y ∧ ρ x / ρ y ≤ Real.exp (ε * dist x y)

/-- Definitional equation for `IsLogHarnackDensity`. -/
theorem isLogHarnackDensity_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (ρ : X → ℝ) :
    IsLogHarnackDensity ε ρ =
      (Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
        ∀ x y : X,
          Real.exp (-ε * dist x y) ≤ ρ x / ρ y ∧ ρ x / ρ y ≤ Real.exp (ε * dist x y)) := rfl

/-- Logical characterization of `IsLogHarnackDensity`. -/
@[simp, grind =] theorem isLogHarnackDensity_iff {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ} {ρ : X → ℝ} :
    IsLogHarnackDensity ε ρ ↔
      Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
        ∀ x y : X,
          Real.exp (-ε * dist x y) ≤ ρ x / ρ y ∧ ρ x / ρ y ≤ Real.exp (ε * dist x y) := Iff.rfl

section LogHarnackAPI
variable {X : Type*} [PseudoMetricSpace X] {ε ε₁ ε₂ : ℝ} {ρ : X → ℝ}

/-- Continuity of a log-Harnack density. -/
theorem IsLogHarnackDensity.continuous (hρ : IsLogHarnackDensity ε ρ) : Continuous ρ := hρ.1

/-- Pointwise strict positivity $0 < \rho(x)$ of a log-Harnack density. -/
theorem IsLogHarnackDensity.pos (hρ : IsLogHarnackDensity ε ρ) (x : X) : 0 < ρ x := hρ.2.1 x

/-- Pointwise nonnegativity $0 \le \rho(x)$ of a log-Harnack density. -/
theorem IsLogHarnackDensity.nonneg (hρ : IsLogHarnackDensity ε ρ) (x : X) : 0 ≤ ρ x :=
  (hρ.pos x).le

/-- Pointwise nonvanishing $\rho(x) \ne 0$ of a log-Harnack density. -/
theorem IsLogHarnackDensity.ne_zero (hρ : IsLogHarnackDensity ε ρ) (x : X) : ρ x ≠ 0 :=
  (hρ.pos x).ne'

/-- Lower ratio bound $\exp(-\varepsilon\,\mathrm{dist}(x, y)) \le \rho(x) / \rho(y)$. -/
theorem IsLogHarnackDensity.exp_neg_le_div (hρ : IsLogHarnackDensity ε ρ) (x y : X) :
    Real.exp (-ε * dist x y) ≤ ρ x / ρ y := (hρ.2.2 x y).1

/-- Upper ratio bound $\rho(x) / \rho(y) \le \exp(\varepsilon\,\mathrm{dist}(x, y))$. -/
theorem IsLogHarnackDensity.div_le_exp (hρ : IsLogHarnackDensity ε ρ) (x y : X) :
    ρ x / ρ y ≤ Real.exp (ε * dist x y) := (hρ.2.2 x y).2

/-- Upper multiplicative oscillation bound $\rho(x) \le \rho(y)\,\exp(\varepsilon\,\mathrm{dist}(x,
y))$. -/
theorem IsLogHarnackDensity.apply_le_mul_exp (hρ : IsLogHarnackDensity ε ρ) (x y : X) :
    ρ x ≤ ρ y * Real.exp (ε * dist x y) := by
  have hdiv := (div_le_iff₀ (hρ.pos y)).mp (hρ.div_le_exp x y)
  linarith [mul_comm (Real.exp (ε * dist x y)) (ρ y)]

/-- Lower multiplicative oscillation bound $\rho(y)\,\exp(-\varepsilon\,\mathrm{dist}(x, y)) \le
\rho(x)$. -/
theorem IsLogHarnackDensity.mul_exp_neg_le_apply (hρ : IsLogHarnackDensity ε ρ) (x y : X) :
    ρ y * Real.exp (-ε * dist x y) ≤ ρ x := by
  have hdiv := (le_div_iff₀ (hρ.pos y)).mp (hρ.exp_neg_le_div x y)
  linarith [mul_comm (Real.exp (-ε * dist x y)) (ρ y)]

/-- Symmetric constructor for `IsLogHarnackDensity` from the upper ratio bound alone. -/
theorem IsLogHarnackDensity.of_div_le (hcont : Continuous ρ) (hpos : ∀ x : X, 0 < ρ x)
    (hhi : ∀ x y : X, ρ x / ρ y ≤ Real.exp (ε * dist x y)) :
    IsLogHarnackDensity ε ρ := by
  refine ⟨hcont, hpos, fun x y ↦ ⟨?_, hhi x y⟩⟩
  have hsym := (div_le_iff₀ (hpos x)).mp (hhi y x)
  rw [dist_comm y x] at hsym
  rw [le_div_iff₀ (hpos y)]
  calc
    Real.exp (-ε * dist x y) * ρ y
        = Real.exp (-ε * dist x y) * (ρ y) := rfl
    _ ≤ Real.exp (-ε * dist x y) * (Real.exp (ε * dist x y) * ρ x) :=
        mul_le_mul_of_nonneg_left hsym (Real.exp_nonneg _)
    _ = (Real.exp (-ε * dist x y + ε * dist x y)) * ρ x := by
        rw [Real.exp_add, mul_assoc]
    _ = ρ x := by simp

/-- Monotonicity of `IsLogHarnackDensity` in the oscillation exponent $\varepsilon_1 \le
\varepsilon_2$. -/
theorem IsLogHarnackDensity.mono (hρ : IsLogHarnackDensity ε₁ ρ) (hε : ε₁ ≤ ε₂) :
    IsLogHarnackDensity ε₂ ρ := by
  refine ⟨hρ.continuous, hρ.pos, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine (Real.exp_le_exp.mpr ?_).trans (hρ.exp_neg_le_div x y)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hε) dist_nonneg
  · exact (hρ.div_le_exp x y).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε dist_nonneg))

/-- Every positive constant function satisfies `IsLogHarnackDensity ε` for $\varepsilon \ge 0$. -/
theorem isLogHarnackDensity_const {c : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    IsLogHarnackDensity ε (fun _ : X ↦ c) :=
  IsLogHarnackDensity.of_div_le continuous_const (fun _ ↦ hc) fun x y ↦ by
    rw [div_self hc.ne']
    exact Real.one_le_exp (mul_nonneg hε dist_nonneg)

/-- Benchmark conformal factor $\rho_\varepsilon(x) = \exp(-\varepsilon\,\mathrm{dist}(x, p))$
satisfying `IsLogHarnackDensity ε` for every $\varepsilon \ge 0$ and basepoint $p \in X$. -/
theorem isLogHarnackDensity_exp_neg_mul_dist (p : X) (hε : 0 ≤ ε) :
    IsLogHarnackDensity ε (fun x : X ↦ Real.exp (-ε * dist x p)) := by
  refine IsLogHarnackDensity.of_div_le (by fun_prop) (fun _ ↦ Real.exp_pos _) fun x y ↦ ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have htri : dist y p - dist x p ≤ dist x y := by
    linarith [dist_triangle y x p, dist_comm y x]
  have hmul : ε * (dist y p - dist x p) ≤ ε * dist x y :=
    mul_le_mul_of_nonneg_left htri hε
  linarith

/-- Left-basepoint variant $\rho_\varepsilon(x) = \exp(-\varepsilon\,\mathrm{dist}(p, x))$ of
`isLogHarnackDensity_exp_neg_mul_dist`. -/
theorem isLogHarnackDensity_exp_neg_mul_dist_left (p : X) (hε : 0 ≤ ε) :
    IsLogHarnackDensity ε (fun x : X ↦ Real.exp (-ε * dist p x)) := by
  simpa only [dist_comm p] using isLogHarnackDensity_exp_neg_mul_dist p hε

end LogHarnackAPI

/-- Weighted arclength $l_\rho(\gamma) \in [0, \infty]$ of a curve $\gamma : \mathbb{R} \to X$ with
respect to a density $\rho : X \to \mathbb{R}$, equal to `MeasureTheory.curveLIntegral ρ γ` when
$\gamma$ is rectifiable on $[0, 1]$ and $\top$ otherwise. -/
noncomputable def weightedCurveLength {X : Type*} [MetricSpace X] (ρ : X → ℝ) (γ : ℝ → X) :
    ℝ≥0∞ :=
  @ite _ (Metric.IsRectifiableCurve γ) (Classical.propDecidable _)
    (MeasureTheory.curveLIntegral ρ γ) ⊤

/-- Definitional equation for `weightedCurveLength`. -/
theorem weightedCurveLength_def {X : Type*} [MetricSpace X] (ρ : X → ℝ) (γ : ℝ → X) :
    weightedCurveLength ρ γ =
      @ite _ (Metric.IsRectifiableCurve γ) (Classical.propDecidable _)
        (MeasureTheory.curveLIntegral ρ γ) ⊤ := rfl

section WeightedCurveLengthAPI
variable {X : Type*} [MetricSpace X] {ρ ρ₁ ρ₂ : X → ℝ} {γ γ₁ γ₂ : ℝ → X}

/-- Along a rectifiable curve, `weightedCurveLength` agrees with `MeasureTheory.curveLIntegral`. -/
theorem weightedCurveLength_of_isRectifiableCurve (hγ : Metric.IsRectifiableCurve γ)
    (ρ : X → ℝ) : weightedCurveLength ρ γ = MeasureTheory.curveLIntegral ρ γ :=
  ite_eq_left (h := Classical.propDecidable _) hγ

/-- Along a non-rectifiable curve on $[0, 1]$, `weightedCurveLength` evaluates to $\top$. -/
@[grind =] theorem weightedCurveLength_of_not_isRectifiableCurve
    (hγ : ¬ Metric.IsRectifiableCurve γ) (ρ : X → ℝ) : weightedCurveLength ρ γ = ⊤ :=
  ite_eq_right (h := Classical.propDecidable _) hγ

/-- For any continuous density $\rho$ and rectifiable curve $\gamma$, `curveLIntegral ρ γ` is
finite. -/
theorem curveLIntegral_lt_top (hρ : Continuous ρ) (hγ : Metric.IsRectifiableCurve γ) :
    MeasureTheory.curveLIntegral ρ γ < ⊤ := by
  rw [curveLIntegral_eq_lintegral_arcLengthParam hγ ρ]
  have hne : (Icc (0 : ℝ) (arcLength γ)).Nonempty := ⟨0, le_rfl, arcLength_nonneg γ⟩
  have hcont : ContinuousOn (fun s ↦ ρ (arcLengthParam γ s)) (Icc 0 (arcLength γ)) :=
    hρ.comp_continuousOn (continuousOn_arcLengthParam hγ)
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hle : ∫⁻ s in Icc 0 (arcLength γ), ENNReal.ofReal (ρ (arcLengthParam γ s)) ≤
      ∫⁻ _ in Icc (0 : ℝ) (arcLength γ), ENNReal.ofReal (ρ (arcLengthParam γ s₀)) :=
    setLIntegral_mono' measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal (hs₀ hs)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For any continuous density $\rho$ and rectifiable curve $\gamma$, `weightedCurveLength ρ γ` is
finite. -/
theorem weightedCurveLength_lt_top (hρ : Continuous ρ) (hγ : Metric.IsRectifiableCurve γ) :
    weightedCurveLength ρ γ < ⊤ := by
  rw [weightedCurveLength_of_isRectifiableCurve hγ]
  exact curveLIntegral_lt_top hρ hγ

/-- For a continuous density $\rho$, `weightedCurveLength ρ γ` is infinite if and only if $\gamma$
is not rectifiable on $[0, 1]$. -/
theorem weightedCurveLength_eq_top_iff (hρ : Continuous ρ) :
    weightedCurveLength ρ γ = ⊤ ↔ ¬ Metric.IsRectifiableCurve γ :=
  ⟨fun htop hrect ↦ (weightedCurveLength_lt_top hρ hrect).ne htop,
    fun hnot ↦ weightedCurveLength_of_not_isRectifiableCurve hnot ρ⟩

/-- `weightedCurveLength` depends only on the values of $\gamma$ on $[0, 1]$. -/
theorem weightedCurveLength_congr (ρ : X → ℝ) (heq : EqOn γ₁ γ₂ (Icc 0 1)) :
    weightedCurveLength ρ γ₁ = weightedCurveLength ρ γ₂ := by
  by_cases hγ₁ : Metric.IsRectifiableCurve γ₁
  · have hγ₂ : Metric.IsRectifiableCurve γ₂ := (Metric.isRectifiableCurve_congr heq).mp hγ₁
    rw [weightedCurveLength_of_isRectifiableCurve hγ₁,
      weightedCurveLength_of_isRectifiableCurve hγ₂,
      MeasureTheory.curveLIntegral_apply, MeasureTheory.curveLIntegral_apply,
      MeasureTheory.curveELIntegral_congr _ heq]
  · have hγ₂ : ¬ Metric.IsRectifiableCurve γ₂ :=
      fun h ↦ hγ₁ ((Metric.isRectifiableCurve_congr heq).mpr h)
    rw [weightedCurveLength_of_not_isRectifiableCurve hγ₁,
      weightedCurveLength_of_not_isRectifiableCurve hγ₂]

/-- Pointwise monotonicity of `weightedCurveLength` in the density $\rho_1 \le \rho_2$. -/
theorem weightedCurveLength_mono (h : ρ₁ ≤ ρ₂) (γ : ℝ → X) :
    weightedCurveLength ρ₁ γ ≤ weightedCurveLength ρ₂ γ := by
  by_cases hγ : Metric.IsRectifiableCurve γ
  · rw [weightedCurveLength_of_isRectifiableCurve hγ, weightedCurveLength_of_isRectifiableCurve hγ,
      MeasureTheory.curveLIntegral_apply, MeasureTheory.curveLIntegral_apply]
    exact MeasureTheory.curveELIntegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal (h x)) γ
  · simp [weightedCurveLength_of_not_isRectifiableCurve hγ]

end WeightedCurveLengthAPI

end LogHarnackAndWeightedLength

/-! ### 2. Explicit Gehring–Hayman Decay, Threshold $\varepsilon_0$, and Constant $K$ -/

section Constants

/-- Exponential Gromov-product decay rate $a(\delta) := \log 2 / (\max(\delta, 0) + 1)$. -/
noncomputable def gehringHaymanDecay (δ : ℝ) : ℝ :=
  Real.log 2 / (max δ 0 + 1)

/-- Definitional equation for `gehringHaymanDecay`. -/
theorem gehringHaymanDecay_def (δ : ℝ) :
    gehringHaymanDecay δ = Real.log 2 / (max δ 0 + 1) := rfl

/-- Simplified formula `gehringHaymanDecay δ = Real.log 2 / (δ + 1)` when $\delta \ge 0$. -/
theorem gehringHaymanDecay_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    gehringHaymanDecay δ = Real.log 2 / (δ + 1) := by
  rw [gehringHaymanDecay_def, max_eq_left hδ]

/-- Strict positivity $0 < \mathrm{gehringHaymanDecay}\,\delta$ for every $\delta \in \mathbb{R}$.
-/
theorem gehringHaymanDecay_pos (δ : ℝ) : 0 < gehringHaymanDecay δ := by
  rw [gehringHaymanDecay_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < max δ 0 + 1 := by linarith [le_max_right δ 0]
  exact div_pos hlog hden

/-- Upper bound `gehringHaymanDecay δ ≤ 1` for every $\delta \in \mathbb{R}$. -/
theorem gehringHaymanDecay_le_one (δ : ℝ) : gehringHaymanDecay δ ≤ 1 := by
  rw [gehringHaymanDecay_def, div_le_one (by linarith [le_max_right δ 0])]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  linarith [le_max_right δ 0]

/-- Product bound `gehringHaymanDecay δ * δ ≤ Real.log 2` for $\delta \ge 0$. -/
theorem gehringHaymanDecay_mul_le_log_two {δ : ℝ} (hδ : 0 ≤ δ) :
    gehringHaymanDecay δ * δ ≤ Real.log 2 := by
  rw [gehringHaymanDecay_of_nonneg hδ, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith : (0 : ℝ) < δ + 1)]
  nlinarith [Real.log_pos one_lt_two]

/-- Exponential defect bound $\exp(\mathrm{gehringHaymanDecay}(\delta)\,\delta) \le 2$ for
$\delta \ge 0$. -/
theorem exp_gehringHaymanDecay_mul_le_two {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (gehringHaymanDecay δ * δ) ≤ 2 := by
  calc
    Real.exp (gehringHaymanDecay δ * δ) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (gehringHaymanDecay_mul_le_log_two hδ)
    _ = 2 := Real.exp_log zero_lt_two

/-- Explicit Gehring–Hayman oscillation threshold
$\varepsilon_0(\delta, h) := \min(a(\delta) / 2, \min(1 / (6(\max(\delta, 0) + 1)),
1 / (\max(h, 0) + 2)))$. -/
noncomputable def gehringHaymanEps0 (δ h : ℝ) : ℝ :=
  min (gehringHaymanDecay δ / 2) (min (1 / (6 * (max δ 0 + 1))) (1 / (max h 0 + 2)))

/-- Definitional equation for `gehringHaymanEps0`. -/
theorem gehringHaymanEps0_def (δ h : ℝ) :
    gehringHaymanEps0 δ h =
      min (gehringHaymanDecay δ / 2) (min (1 / (6 * (max δ 0 + 1))) (1 / (max h 0 + 2))) := rfl

/-- Strict positivity $0 < \varepsilon_0(\delta, h)$ for all $\delta, h \in \mathbb{R}$. -/
theorem gehringHaymanEps0_pos (δ h : ℝ) : 0 < gehringHaymanEps0 δ h := by
  rw [gehringHaymanEps0_def]
  refine lt_min (half_pos (gehringHaymanDecay_pos δ)) (lt_min ?_ ?_)
  · exact one_div_pos.mpr (by linarith [le_max_right δ 0])
  · exact one_div_pos.mpr (by linarith [le_max_right h 0])

/-- Upper bound $\varepsilon_0(\delta, h) \le \mathrm{gehringHaymanDecay}(\delta) / 2$. -/
theorem gehringHaymanEps0_le_half_decay (δ h : ℝ) :
    gehringHaymanEps0 δ h ≤ gehringHaymanDecay δ / 2 :=
  min_le_left _ _

/-- Upper bound $\varepsilon_0(\delta, h) < 1$ for all $\delta, h \in \mathbb{R}$. -/
theorem gehringHaymanEps0_lt_one (δ h : ℝ) : gehringHaymanEps0 δ h < 1 := by
  have hle : gehringHaymanEps0 δ h ≤ 1 / (max h 0 + 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlt : 1 / (max h 0 + 2) < 1 := by
    rw [div_lt_one (by linarith [le_max_right h 0])]
    linarith [le_max_right h 0]
  exact hle.trans_lt hlt

/-- Metametric admissibility bound $\varepsilon_0(\delta, h)\,\delta < 1 / 5$ for $\delta \ge 0$. -/
theorem gehringHaymanEps0_mul_lt_one_fifth {δ : ℝ} (hδ : 0 ≤ δ) (h : ℝ) :
    gehringHaymanEps0 δ h * δ < 1 / 5 := by
  have hle : gehringHaymanEps0 δ h ≤ 1 / (6 * (δ + 1)) := by
    rw [gehringHaymanEps0_def, max_eq_left hδ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmul : gehringHaymanEps0 δ h * δ ≤ δ / (6 * (δ + 1)) := by
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hle hδ
  have hlt : δ / (6 * (δ + 1)) < 1 / 5 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 6 * (δ + 1))]
    linarith
  exact hmul.trans_lt hlt

/-- Inverse-multiple threshold bound $\varepsilon_0(\delta, h) < 1 / (5\delta)$ for $\delta > 0$. -/
theorem gehringHaymanEps0_lt_inv_five_mul {δ : ℝ} (hδ : 0 < δ) (h : ℝ) :
    gehringHaymanEps0 δ h < 1 / (5 * δ) := by
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * δ)]
  linarith [gehringHaymanEps0_mul_lt_one_fifth hδ.le h]

/-- Antitonicity of `gehringHaymanEps0 δ` in the short-arc slack parameter $h$. -/
theorem gehringHaymanEps0_anti_right (δ : ℝ) : Antitone (gehringHaymanEps0 δ) := by
  intro h₁ h₂ hh
  rw [gehringHaymanEps0_def, gehringHaymanEps0_def]
  refine min_le_min_left _ (min_le_min_left _ ?_)
  exact one_div_le_one_div_of_le (by linarith [le_max_right h₁ 0])
    (by linarith [max_le_max_right 0 hh])

/-- Explicit multiplicative Gehring–Hayman constant
$K(\delta, h) := \max(2 \exp(3\varepsilon_0(\delta, h)),
(64 / a(\delta)) \exp(2 a(\delta) + 3 a(\delta) \max(h, 0) / 4))$. -/
noncomputable def gehringHaymanConst (δ h : ℝ) : ℝ :=
  max (2 * Real.exp (3 * gehringHaymanEps0 δ h))
    ((64 / gehringHaymanDecay δ) *
      Real.exp (2 * gehringHaymanDecay δ + 3 * gehringHaymanDecay δ * max h 0 / 4))

/-- Definitional equation for `gehringHaymanConst`. -/
theorem gehringHaymanConst_def (δ h : ℝ) :
    gehringHaymanConst δ h =
      max (2 * Real.exp (3 * gehringHaymanEps0 δ h))
        ((64 / gehringHaymanDecay δ) *
          Real.exp (2 * gehringHaymanDecay δ + 3 * gehringHaymanDecay δ * max h 0 / 4)) := rfl

/-- Lower bound $1 \le K(\delta, h)$ for all $\delta, h \in \mathbb{R}$. -/
theorem one_le_gehringHaymanConst (δ h : ℝ) : 1 ≤ gehringHaymanConst δ h := by
  have hexp : 1 ≤ Real.exp (3 * gehringHaymanEps0 δ h) :=
    Real.one_le_exp (by linarith [gehringHaymanEps0_pos δ h])
  have htwo : 1 ≤ 2 * Real.exp (3 * gehringHaymanEps0 δ h) := by linarith
  exact htwo.trans (le_max_left _ _)

/-- Strict positivity $0 < K(\delta, h)$ for all $\delta, h \in \mathbb{R}$. -/
theorem gehringHaymanConst_pos (δ h : ℝ) : 0 < gehringHaymanConst δ h :=
  zero_lt_one.trans_le (one_le_gehringHaymanConst δ h)

end Constants

/-! ### 3. Exponential Gromov-Product Premetric and Frink Chain Lower Bound -/

section GromovExpPremetric

/-- Basepoint-indexed exponential Gromov-product premetric $\sigma_{a, w}(u, v) := 0$ when $u = v$
and $\exp(-a (u \mid v)_w)$ when $u \ne v$. -/
noncomputable def gromovExpPremetric {X : Type*} [PseudoMetricSpace X] (a : ℝ) (w u v : X) : ℝ :=
  @ite _ (u = v) (Classical.propDecidable _) 0 (Real.exp (-a * Metric.gromovProduct w u v))

/-- Definitional equation for `gromovExpPremetric`. -/
theorem gromovExpPremetric_def {X : Type*} [PseudoMetricSpace X] (a : ℝ) (w u v : X) :
    gromovExpPremetric a w u v =
      @ite _ (u = v) (Classical.propDecidable _) 0 (Real.exp (-a * Metric.gromovProduct w u v)) :=
  rfl

/-- Diagonal vanishing `gromovExpPremetric a w u u = 0`. -/
@[simp, grind =] theorem gromovExpPremetric_self {X : Type*} [PseudoMetricSpace X]
    (a : ℝ) (w u : X) : gromovExpPremetric a w u u = 0 :=
  ite_eq_left (h := Classical.propDecidable _) rfl

/-- Off-diagonal evaluation `gromovExpPremetric a w u v = Real.exp (-a * gromovProduct w u v)` when
$u \ne v$. -/
theorem gromovExpPremetric_of_ne {X : Type*} [PseudoMetricSpace X] {a : ℝ} {w u v : X}
    (hne : u ≠ v) :
    gromovExpPremetric a w u v = Real.exp (-a * Metric.gromovProduct w u v) :=
  ite_eq_right (h := Classical.propDecidable _) hne

/-- Nonnegativity of `gromovExpPremetric`. -/
theorem gromovExpPremetric_nonneg {X : Type*} [PseudoMetricSpace X] (a : ℝ) (w u v : X) :
    0 ≤ gromovExpPremetric a w u v := by
  by_cases huv : u = v
  · rw [huv, gromovExpPremetric_self]
  · rw [gromovExpPremetric_of_ne huv]; exact Real.exp_nonneg _

/-- Symmetry `gromovExpPremetric a w u v = gromovExpPremetric a w v u`. -/
theorem gromovExpPremetric_comm {X : Type*} [PseudoMetricSpace X] (a : ℝ) (w u v : X) :
    gromovExpPremetric a w u v = gromovExpPremetric a w v u := by
  by_cases huv : u = v
  · rw [huv]
  · rw [gromovExpPremetric_of_ne huv, gromovExpPremetric_of_ne (Ne.symm huv),
      Metric.gromovProduct_comm w u v]

/-- In a $\delta$-hyperbolic pseudometric space, whenever $a \ge 0$ and $\exp(a\delta) \le 2$,
`gromovExpPremetric a w` satisfies the $2$-quasi-ultrametric inequality
$\sigma(u, z) \le 2 \max(\sigma(u, v), \sigma(v, z))$. -/
theorem gromovExpPremetric_quasi_ultrametric {X : Type*} [PseudoMetricSpace X] {δ a : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (ha : 0 ≤ a) (haδ : Real.exp (a * δ) ≤ 2)
    (w u v z : X) :
    gromovExpPremetric a w u z ≤
      2 * max (gromovExpPremetric a w u v) (gromovExpPremetric a w v z) := by
  have hnn : 0 ≤ max (gromovExpPremetric a w u v) (gromovExpPremetric a w v z) :=
    (gromovExpPremetric_nonneg a w u v).trans (le_max_left _ _)
  by_cases huz : u = z
  · subst huz; rw [gromovExpPremetric_self]; exact mul_nonneg zero_le_two hnn
  · by_cases huv : u = v
    · subst huv
      linarith [le_max_right (gromovExpPremetric a w u u) (gromovExpPremetric a w u z)]
    · by_cases hvz : v = z
      · subst hvz
        linarith [le_max_left (gromovExpPremetric a w u v) (gromovExpPremetric a w v v)]
      · rw [gromovExpPremetric_of_ne huz, gromovExpPremetric_of_ne huv,
          gromovExpPremetric_of_ne hvz]
        have hgp := hδ.le_gromovProduct w u v z
        rw [sub_le_iff_le_add, min_le_iff] at hgp
        rcases hgp with h1 | h2
        · have hexp : Real.exp (-a * Metric.gromovProduct w u z) ≤
              Real.exp (a * δ) * Real.exp (-a * Metric.gromovProduct w u v) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith
          calc
            Real.exp (-a * Metric.gromovProduct w u z)
                ≤ Real.exp (a * δ) * Real.exp (-a * Metric.gromovProduct w u v) := hexp
            _ ≤ 2 * Real.exp (-a * Metric.gromovProduct w u v) :=
                mul_le_mul_of_nonneg_right haδ (Real.exp_nonneg _)
            _ ≤ 2 * max (Real.exp (-a * Metric.gromovProduct w u v))
                  (Real.exp (-a * Metric.gromovProduct w v z)) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
        · have hexp : Real.exp (-a * Metric.gromovProduct w u z) ≤
              Real.exp (a * δ) * Real.exp (-a * Metric.gromovProduct w v z) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith
          calc
            Real.exp (-a * Metric.gromovProduct w u z)
                ≤ Real.exp (a * δ) * Real.exp (-a * Metric.gromovProduct w v z) := hexp
            _ ≤ 2 * Real.exp (-a * Metric.gromovProduct w v z) :=
                mul_le_mul_of_nonneg_right haδ (Real.exp_nonneg _)
            _ ≤ 2 * max (Real.exp (-a * Metric.gromovProduct w u v))
                  (Real.exp (-a * Metric.gromovProduct w v z)) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two

/-- **Frink chain lower bound for `gromovExpPremetric`**: in a $\delta$-hyperbolic space, every
finite chain $c_0, \dots, c_k$ satisfies
$\frac{1}{4}\sigma_{\mathrm{gehringHaymanDecay}\,\delta, w}(c_0, c_k) \le
\sum_{i = 0}^{k - 1} \sigma_{\mathrm{gehringHaymanDecay}\,\delta, w}(c_i, c_{i + 1})$. -/
theorem quarter_mul_gromovExpPremetric_le_chainLength {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (w : X) (k : ℕ) (c : ℕ → X) :
    (1 / 4 : ℝ) * gromovExpPremetric (gehringHaymanDecay δ) w (c 0) (c k) ≤
      Metric.chainLength (gromovExpPremetric (gehringHaymanDecay δ) w) k c :=
  Metric.quarter_mul_le_chainLength (gromovExpPremetric_nonneg _ w) (gromovExpPremetric_self _ w)
    (gromovExpPremetric_quasi_ultrametric hδ (gehringHaymanDecay_pos δ).le
      (exp_gehringHaymanDecay_mul_le_two hδ.nonneg) w) k c

end GromovExpPremetric

/-! ### 4. Clamped Parameterizations, Exponential Kernel Bounds, and Gehring–Hayman Proof -/

section ProofOfGehringHayman

/-- Globally continuous extension of `arcLengthParam γ` obtained by clamping $\mathbb{R}$ onto
$[0, \mathrm{arcLength}(\gamma)]$. -/
private noncomputable def clampedArcLengthParam {X : Type*} [MetricSpace X]
    (γ : ℝ → X) (s : ℝ) : X :=
  arcLengthParam γ (max 0 (min (arcLength γ) s))

private lemma clampedArcLengthParam_eq_of_mem {X : Type*} [MetricSpace X] {γ : ℝ → X} {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength γ)) :
    clampedArcLengthParam γ s = arcLengthParam γ s := by
  dsimp only [clampedArcLengthParam]
  rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma continuous_clampedArcLengthParam {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hγ : Metric.IsRectifiableCurve γ) :
    Continuous (clampedArcLengthParam γ) :=
  (continuousOn_arcLengthParam hγ).comp_continuous (by fun_prop) fun s ↦
    ⟨le_max_left 0 _, max_le (arcLength_nonneg γ) (min_le_left _ _)⟩

private lemma curveLIntegral_eq_lintegral_clampedArcLengthParam {X : Type*} [MetricSpace X]
    {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ) (ρ : X → ℝ) :
    MeasureTheory.curveLIntegral ρ γ =
      ∫⁻ s in Icc 0 (arcLength γ), ENNReal.ofReal (ρ (clampedArcLengthParam γ s)) := by
  rw [curveLIntegral_eq_lintegral_arcLengthParam hγ ρ]
  exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
    congrArg (fun x ↦ ENNReal.ofReal (ρ x)) (clampedArcLengthParam_eq_of_mem hs).symm

private lemma curveLIntegral_eq_zero_of_arcLength_eq_zero {X : Type*} [MetricSpace X]
    {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ) (h0 : arcLength γ = 0) (ρ : X → ℝ) :
    MeasureTheory.curveLIntegral ρ γ = 0 := by
  rw [curveLIntegral_eq_lintegral_arcLengthParam hγ ρ, h0]
  have hvol : volume (Icc (0 : ℝ) 0) = 0 := by simp
  rw [Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]

/-- Fundamental-theorem-of-calculus bound $\int_u^v e^{-c(s - u)}\,ds \le 1 / c$ on `Icc u v`. -/
private lemma lintegral_exp_neg_mul_sub_left_le {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    ∫⁻ s in Icc u v, ENNReal.ofReal (Real.exp (-c * (s - u))) ≤ ENNReal.ofReal (1 / c) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-c * (s - u))
  let F : ℝ → ℝ := fun s ↦ -(1 / c) * Real.exp (-c * (s - u))
  have hf_cont : Continuous f := by fun_prop
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt F (f s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -c * (t - u)) (-c * 1) s :=
      HasDerivAt.const_mul (-c) (HasDerivAt.sub_const u (hasDerivAt_id s))
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * (t - u))) (Real.exp (-c * (s - u)) * (-c))
        s := by simpa only [mul_one] using HasDerivAt.exp hd1
    convert HasDerivAt.const_mul (-(1 / c)) hd2 using 1
    dsimp only [f]
    field_simp [hc.ne']
  have hftc : ∫ s in u..v, f s = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn hderiv
      (hf_cont.intervalIntegrable u v)
  have hIcc : ∫ s in Icc u v, f s = F v - F u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, hftc]
  have hle : F v - F u ≤ 1 / c := by
    dsimp only [F]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 ≤ (1 / c) * Real.exp (-c * (v - u)) :=
      mul_nonneg (one_div_nonneg.mpr hc.le) (Real.exp_nonneg _)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc
    (ae_of_all _ fun s ↦ Real.exp_nonneg _), hIcc]
  exact ENNReal.ofReal_le_ofReal hle

/-- Fundamental-theorem-of-calculus bound $\int_u^v e^{-c(v - s)}\,ds \le 1 / c$ on `Icc u v`. -/
private lemma lintegral_exp_neg_mul_sub_right_le {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    ∫⁻ s in Icc u v, ENNReal.ofReal (Real.exp (-c * (v - s))) ≤ ENNReal.ofReal (1 / c) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-c * (v - s))
  let F : ℝ → ℝ := fun s ↦ (1 / c) * Real.exp (-c * (v - s))
  have hf_cont : Continuous f := by fun_prop
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt F (f s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -c * (v - t)) (-c * (-1)) s :=
      HasDerivAt.const_mul (-c) (HasDerivAt.const_sub v (hasDerivAt_id s))
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * (v - t))) (Real.exp (-c * (v - s)) * c)
        s := by simpa only [mul_neg, mul_one, neg_neg] using HasDerivAt.exp hd1
    convert HasDerivAt.const_mul (1 / c) hd2 using 1
    dsimp only [f]
    field_simp [hc.ne']
  have hftc : ∫ s in u..v, f s = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn hderiv
      (hf_cont.intervalIntegrable u v)
  have hIcc : ∫ s in Icc u v, f s = F v - F u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, hftc]
  have hle : F v - F u ≤ 1 / c := by
    dsimp only [F]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 ≤ (1 / c) * Real.exp (-c * (v - u)) :=
      mul_nonneg (one_div_nonneg.mpr hc.le) (Real.exp_nonneg _)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc
    (ae_of_all _ fun s ↦ Real.exp_nonneg _), hIcc]
  exact ENNReal.ofReal_le_ofReal hle

/-- Two-sided Laplace kernel integral bound $\int_0^L e^{-c|s - s_0|}\,ds \le 2 / c$ for
$c > 0$ and $s_0 \in [0, L]$. -/
private lemma lintegral_exp_neg_mul_abs_sub_le {c L s₀ : ℝ} (hc : 0 < c) (hs₀ : s₀ ∈ Icc 0 L) :
    ∫⁻ s in Icc 0 L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤ ENNReal.ofReal (2 / c) := by
  have hsub : Icc 0 L ⊆ Icc 0 s₀ ∪ Icc s₀ L := fun s hs ↦ by
    rcases le_total s s₀ with h1 | h2
    · exact Or.inl ⟨hs.1, h1⟩
    · exact Or.inr ⟨h2, hs.2⟩
  have hleft : ∫⁻ s in Icc 0 s₀, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤
      ENNReal.ofReal (1 / c) := by
    have heq : ∫⁻ s in Icc 0 s₀, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) =
        ∫⁻ s in Icc 0 s₀, ENNReal.ofReal (Real.exp (-c * (s₀ - s))) :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [heq]
    exact lintegral_exp_neg_mul_sub_right_le hc hs₀.1
  have hright : ∫⁻ s in Icc s₀ L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤
      ENNReal.ofReal (1 / c) := by
    have heq : ∫⁻ s in Icc s₀ L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) =
        ∫⁻ s in Icc s₀ L, ENNReal.ofReal (Real.exp (-c * (s - s₀))) :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    rw [heq]
    exact lintegral_exp_neg_mul_sub_left_le hc hs₀.2
  calc
    ∫⁻ s in Icc 0 L, ENNReal.ofReal (Real.exp (-c * |s - s₀|))
        ≤ ∫⁻ s in Icc 0 s₀ ∪ Icc s₀ L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) :=
          lintegral_mono_set hsub
    _ ≤ (∫⁻ s in Icc 0 s₀, ENNReal.ofReal (Real.exp (-c * |s - s₀|))) +
          ∫⁻ s in Icc s₀ L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) :=
          lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (1 / c) + ENNReal.ofReal (1 / c) := add_le_add hleft hright
    _ = ENNReal.ofReal (2 / c) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- Along any $h$-short arc $\alpha$, for every $a > 0$ and $z \in X$,
$\int_0^{l(\alpha)} \exp(-(a / 2)\,\mathrm{dist}(\tilde{\alpha}(s), z))\,ds \le
(8 / a)\exp(a h / 4)$. -/
private lemma lintegral_exp_neg_half_dist_shortArc_le {X : Type*} [MetricSpace X]
    {h a : ℝ} {α : ℝ → X} {x y : X} (hα : IsShortArc h α x y) (ha : 0 < a) (z : X) :
    ∫⁻ s in Icc 0 (arcLength α),
        ENNReal.ofReal (Real.exp (-(a / 2) * dist (clampedArcLengthParam α s) z)) ≤
      ENNReal.ofReal ((8 / a) * Real.exp (a * h / 4)) := by
  let Lα := arcLength α
  have hne : (Icc (0 : ℝ) Lα).Nonempty := ⟨0, le_rfl, arcLength_nonneg α⟩
  have hcont : ContinuousOn (fun s ↦ dist (clampedArcLengthParam α s) z) (Icc 0 Lα) :=
    ((continuous_clampedArcLengthParam hα.isRectifiableCurve).dist continuous_const).continuousOn
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hpt : ∀ s ∈ Icc 0 Lα,
      ENNReal.ofReal (Real.exp (-(a / 2) * dist (clampedArcLengthParam α s) z)) ≤
        ENNReal.ofReal (Real.exp (a * h / 4)) *
          ENNReal.ofReal (Real.exp (-(a / 4) * |s - s₀|)) := by
    intro s hs
    have hd_min : dist (clampedArcLengthParam α s₀) z ≤ dist (clampedArcLengthParam α s) z :=
      hmin hs
    have hd_tri : dist (arcLengthParam α s) (arcLengthParam α s₀) ≤
        2 * dist (clampedArcLengthParam α s) z := by
      rw [← clampedArcLengthParam_eq_of_mem hs, ← clampedArcLengthParam_eq_of_mem hs₀]
      linarith [dist_triangle (clampedArcLengthParam α s) z (clampedArcLengthParam α s₀),
        dist_comm z (clampedArcLengthParam α s₀)]
    have hshort := hα.abs_sub_sub_le_dist_arcLengthParam hs hs₀
    have hexp_le : -(a / 2) * dist (clampedArcLengthParam α s) z ≤
        a * h / 4 + -(a / 4) * |s - s₀| := by nlinarith
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)
  have hquarter : 0 < a / 4 := by positivity
  calc
    ∫⁻ s in Icc 0 Lα,
          ENNReal.ofReal (Real.exp (-(a / 2) * dist (clampedArcLengthParam α s) z))
        ≤ ∫⁻ s in Icc 0 Lα,
            ENNReal.ofReal (Real.exp (a * h / 4)) *
              ENNReal.ofReal (Real.exp (-(a / 4) * |s - s₀|)) :=
          setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal (Real.exp (a * h / 4)) *
          ∫⁻ s in Icc 0 Lα, ENNReal.ofReal (Real.exp (-(a / 4) * |s - s₀|)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (a * h / 4)) * ENNReal.ofReal (2 / (a / 4)) :=
          mul_le_mul_right (lintegral_exp_neg_mul_abs_sub_le hquarter hs₀) _
    _ = ENNReal.ofReal ((8 / a) * Real.exp (a * h / 4)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1; field_simp [ha.ne']; ring

/-- **Frink integral lower bound along a curve of arclength $\ge 1$**: for every point
$w = \tilde{\alpha}(s)$ on an $h$-short arc $\alpha$ from $x$ to $y$ ($x \ne y$) and any
rectifiable curve $\gamma$ from $x$ to $y$ with $l(\gamma) \ge 1$,
$\frac{1}{8} e^{-ah/2} \le e^{2a} \int_0^{l(\gamma)} e^{-a\,\mathrm{dist}(w, \tilde{\gamma}(t))}
\,dt$. -/
private lemma frink_lintegral_lower_bound {X : Type*} [MetricSpace X] {δ h : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hγ : TauCeti.IsCurveJoining γ x y)
    (hγ_rect : Metric.IsRectifiableCurve γ) (hxy : x ≠ y) (hLγ : 1 ≤ arcLength γ)
    {s : ℝ} (hs : s ∈ Icc 0 (arcLength α)) :
    let a := gehringHaymanDecay δ
    ENNReal.ofReal ((1 / 8) * Real.exp (-a * h / 2)) ≤
      ENNReal.ofReal (Real.exp (2 * a)) *
        ∫⁻ t in Icc 0 (arcLength γ),
          ENNReal.ofReal
            (Real.exp (-a * dist (clampedArcLengthParam α s) (clampedArcLengthParam γ t))) := by
  intro a
  have ha : 0 < a := gehringHaymanDecay_pos δ
  let Lγ := arcLength γ
  let w := clampedArcLengthParam α s
  have hw_eq : w = arcLengthParam α s := clampedArcLengthParam_eq_of_mem hs
  let N : ℕ := Nat.ceil Lγ
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (zero_lt_one.trans_le hLγ)
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hLγ_le_N : Lγ ≤ (N : ℝ) := Nat.le_ceil Lγ
  have hN_le_two : (N : ℝ) ≤ 2 * Lγ := by
    have hlt : (N : ℝ) < Lγ + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hLγ)
    linarith
  let Δ : ℝ := Lγ / (N : ℝ)
  have hΔ_half : 1 / 2 ≤ Δ := by
    dsimp only [Δ]
    rw [le_div_iff₀ hN_pos_real]
    linarith
  have hΔ_le_one : Δ ≤ 1 := (div_le_one hN_pos_real).mpr hLγ_le_N
  have hΔ_pos : 0 < Δ := by linarith
  have hNΔ : (N : ℝ) * Δ = Lγ := mul_div_cancel₀ Lγ hN_pos_real.ne'
  let c : ℕ → X := fun i ↦ clampedArcLengthParam γ ((i : ℝ) * Δ)
  have hc0 : c 0 = x := by
    dsimp only [c]
    rw [Nat.cast_zero, zero_mul, clampedArcLengthParam_eq_of_mem ⟨le_rfl, zero_le_one.trans hLγ⟩]
    exact arcLengthParam_zero hγ hγ_rect
  have hcN : c N = y := by
    dsimp only [c]
    rw [hNΔ, clampedArcLengthParam_eq_of_mem ⟨zero_le_one.trans hLγ, le_rfl⟩]
    exact arcLengthParam_arcLength hγ hγ_rect
  have hgp_xy : Metric.gromovProduct w x y ≤ h / 2 := by
    rw [hw_eq]
    linarith [Metric.gromovProduct_eq (arcLengthParam α s) x y,
      dist_comm (arcLengthParam α s) x,
      hα.dist_source_arcLengthParam_le hs, hα.dist_arcLengthParam_target_le hs, hα.arcLength_le]
  have hσ_xy : Real.exp (-a * h / 2) ≤ gromovExpPremetric a w (c 0) (c N) := by
    rw [hc0, hcN, gromovExpPremetric_of_ne hxy]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hfrink : (1 / 4 : ℝ) * Real.exp (-a * h / 2) ≤
      ∑ i ∈ Finset.range N, gromovExpPremetric a w (c i) (c (i + 1)) := by
    calc
      (1 / 4 : ℝ) * Real.exp (-a * h / 2)
          ≤ (1 / 4 : ℝ) * gromovExpPremetric a w (c 0) (c N) :=
            mul_le_mul_of_nonneg_left hσ_xy (by positivity)
      _ ≤ Metric.chainLength (gromovExpPremetric a w) N c :=
            quarter_mul_gromovExpPremetric_le_chainLength hδ w N c
      _ = ∑ i ∈ Finset.range N, gromovExpPremetric a w (c i) (c (i + 1)) :=
            Metric.chainLength_def _ N c
  let I : ℕ → Set ℝ := fun i ↦ Ioc ((i : ℝ) * Δ) (((i + 1 : ℕ) : ℝ) * Δ)
  have hstep : ∀ i ∈ Finset.range N,
      ENNReal.ofReal ((1 / 2) * gromovExpPremetric a w (c i) (c (i + 1))) ≤
        ∫⁻ t in I i,
          ENNReal.ofReal (Real.exp (2 * a)) *
            ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) := by
    intro i hi
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hi_lo : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le
    have hi1_hi : ((i + 1 : ℕ) : ℝ) * Δ ≤ Lγ := by
      calc
        ((i + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiN) hΔ_pos.le
        _ = Lγ := hNΔ
    have hi_mem : (i : ℝ) * Δ ∈ Icc 0 Lγ :=
      ⟨hi_lo, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hΔ_pos.le).trans
        hi1_hi⟩
    have hi1_mem : ((i + 1 : ℕ) : ℝ) * Δ ∈ Icc 0 Lγ :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le, hi1_hi⟩
    have hpt_i : ∀ t ∈ I i,
        ENNReal.ofReal (gromovExpPremetric a w (c i) (c (i + 1))) ≤
          ENNReal.ofReal (Real.exp (2 * a)) *
            ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) := by
      intro t ht
      by_cases hci : c i = c (i + 1)
      · rw [hci, gromovExpPremetric_self, ENNReal.ofReal_zero]; exact zero_le
      · rw [gromovExpPremetric_of_ne hci, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ht_mem : t ∈ Icc 0 Lγ := ⟨hi_lo.trans ht.1.le, ht.2.trans hi1_hi⟩
        have hlen_step : (((i + 1 : ℕ) : ℝ) * Δ) - ((i : ℝ) * Δ) = Δ := by push_cast; ring
        have hd_step : dist (c i) (c (i + 1)) ≤ Δ := by
          dsimp only [c]
          rw [clampedArcLengthParam_eq_of_mem hi_mem, clampedArcLengthParam_eq_of_mem hi1_mem]
          have hd := dist_arcLengthParam_le hγ_rect hi_mem hi1_mem
          rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ ((i + 1 : ℕ) : ℝ) * Δ - (i : ℝ) * Δ),
            hlen_step] at hd
          exact hd
        have hd_ti : dist (c i) (clampedArcLengthParam γ t) ≤ Δ := by
          dsimp only [c]
          rw [clampedArcLengthParam_eq_of_mem hi_mem, clampedArcLengthParam_eq_of_mem ht_mem]
          have hd := dist_arcLengthParam_le hγ_rect hi_mem ht_mem
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hd
          linarith [ht.2]
        have hd_ti1 : dist (c (i + 1)) (clampedArcLengthParam γ t) ≤ Δ := by
          dsimp only [c]
          rw [clampedArcLengthParam_eq_of_mem hi1_mem, clampedArcLengthParam_eq_of_mem ht_mem]
          have hd := dist_arcLengthParam_le hγ_rect hi1_mem ht_mem
          rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd
          linarith [ht.1]
        have hgp_lo : dist w (clampedArcLengthParam γ t) - 2 ≤
            Metric.gromovProduct w (c i) (c (i + 1)) := by
          linarith [Metric.gromovProduct_eq w (c i) (c (i + 1)),
            dist_triangle w (c i) (clampedArcLengthParam γ t),
            dist_triangle w (c (i + 1)) (clampedArcLengthParam γ t)]
        nlinarith
    have hvol : ENNReal.ofReal (1 / 2) ≤ volume (I i) := by
      dsimp only [I]
      rw [Real.volume_Ioc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlen_step : (((i + 1 : ℕ) : ℝ) * Δ) - ((i : ℝ) * Δ) = Δ := by push_cast; ring
      linarith
    calc
      ENNReal.ofReal ((1 / 2) * gromovExpPremetric a w (c i) (c (i + 1)))
          = ENNReal.ofReal (gromovExpPremetric a w (c i) (c (i + 1))) *
              ENNReal.ofReal (1 / 2) := by
            rw [mul_comm (1 / 2 : ℝ), ENNReal.ofReal_mul (gromovExpPremetric_nonneg a w _ _)]
      _ ≤ ENNReal.ofReal (gromovExpPremetric a w (c i) (c (i + 1))) * volume (I i) :=
            mul_le_mul_right hvol _
      _ = ∫⁻ _ in I i, ENNReal.ofReal (gromovExpPremetric a w (c i) (c (i + 1))) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in I i,
            ENNReal.ofReal (Real.exp (2 * a)) *
              ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) :=
            setLIntegral_mono' measurableSet_Ioc hpt_i
  have hdisj : PairwiseDisjoint (↑(Finset.range N) : Set ℕ) I := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨hti, htj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle_ij : ((i + 1 : ℕ) : ℝ) * Δ ≤ (j : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hΔ_pos.le
      linarith [hti.2, htj.1]
    · have hle_ji : ((j + 1 : ℕ) : ℝ) * Δ ≤ (i : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hΔ_pos.le
      linarith [htj.2, hti.1]
  have hunion_sub : (⋃ i ∈ Finset.range N, I i) ⊆ Icc 0 Lγ := by
    intro t ht
    rcases mem_iUnion₂.mp ht with ⟨i, hi, hti⟩
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hhi : ((i + 1 : ℕ) : ℝ) * Δ ≤ Lγ := by
      calc
        ((i + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiN) hΔ_pos.le
        _ = Lγ := hNΔ
    exact ⟨(mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le).trans hti.1.le, hti.2.trans hhi⟩
  calc
    ENNReal.ofReal ((1 / 8) * Real.exp (-a * h / 2))
        = ENNReal.ofReal ((1 / 2) * ((1 / 4) * Real.exp (-a * h / 2))) := by ring_nf
    _ ≤ ENNReal.ofReal
          ((1 / 2) * ∑ i ∈ Finset.range N, gromovExpPremetric a w (c i) (c (i + 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfrink (by positivity))
    _ = ∑ i ∈ Finset.range N,
          ENNReal.ofReal ((1 / 2) * gromovExpPremetric a w (c i) (c (i + 1))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (by positivity) (gromovExpPremetric_nonneg a w _ _)]
    _ ≤ ∑ i ∈ Finset.range N,
          ∫⁻ t in I i,
            ENNReal.ofReal (Real.exp (2 * a)) *
              ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) :=
          Finset.sum_le_sum hstep
    _ = ∫⁻ t in ⋃ i ∈ Finset.range N, I i,
          ENNReal.ofReal (Real.exp (2 * a)) *
            ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
    _ ≤ ∫⁻ t in Icc 0 Lγ,
          ENNReal.ofReal (Real.exp (2 * a)) *
            ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) :=
          lintegral_mono_set hunion_sub
    _ = ENNReal.ofReal (Real.exp (2 * a)) *
          ∫⁻ t in Icc 0 Lγ,
            ENNReal.ofReal (Real.exp (-a * dist w (clampedArcLengthParam γ t))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Large-scale Gehring–Hayman bound ($l(\gamma) \ge 1$, $x \ne y$) via Frink and Tonelli. -/
private lemma gehring_hayman_large_scale {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hγ : TauCeti.IsCurveJoining γ x y)
    (hγ_rect : Metric.IsRectifiableCurve γ) (hxy : x ≠ y) (hLγ : 1 ≤ arcLength γ) :
    MeasureTheory.curveLIntegral ρ α ≤
      ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ := by
  let a := gehringHaymanDecay δ
  have ha : 0 < a := gehringHaymanDecay_pos δ
  have hε_le_half : ε ≤ a / 2 := hε.trans (gehringHaymanEps0_le_half_decay δ h)
  let Lα := arcLength α
  let Lγ := arcLength γ
  let αc := clampedArcLengthParam α
  let γc := clampedArcLengthParam γ
  have hαc_cont : Continuous αc := continuous_clampedArcLengthParam hα.isRectifiableCurve
  have hγc_cont : Continuous γc := continuous_clampedArcLengthParam hγ_rect
  have hρ_cont : Continuous ρ := hρ.continuous
  let K2 : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (Real.exp (-(a / 2) * dist (αc s) (γc t))) * ENNReal.ofReal (ρ (γc t))
  have hK2_meas : Measurable (uncurry K2) := by
    have h1_cont : Continuous fun q : ℝ × ℝ ↦
        Real.exp (-(a / 2) * dist (αc q.1) (γc q.2)) := by fun_prop
    have h2_cont : Continuous fun q : ℝ × ℝ ↦ ρ (γc q.2) := by fun_prop
    exact (ENNReal.measurable_ofReal.comp h1_cont.measurable).mul
      (ENNReal.measurable_ofReal.comp h2_cont.measurable)
  have hpt_s : ∀ s ∈ Icc 0 Lα,
      ENNReal.ofReal ((1 / 8) * Real.exp (-a * h / 2)) * ENNReal.ofReal (ρ (αc s)) ≤
        ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ t in Icc 0 Lγ, K2 s t := by
    intro s hs
    have hfrink := frink_lintegral_lower_bound hδ hα hγ hγ_rect hxy hLγ hs
    have hmul := mul_le_mul_left hfrink (ENNReal.ofReal (ρ (αc s)))
    refine hmul.trans ?_
    rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_) _
    dsimp only [K2]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd_osc : ρ (αc s) ≤ ρ (γc t) * Real.exp ((a / 2) * dist (αc s) (γc t)) :=
      (hρ.apply_le_mul_exp (αc s) (γc t)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε_le_half dist_nonneg))
        (hρ.nonneg (γc t)))
    calc
      Real.exp (-a * dist (αc s) (γc t)) * ρ (αc s)
          ≤ Real.exp (-a * dist (αc s) (γc t)) *
              (ρ (γc t) * Real.exp ((a / 2) * dist (αc s) (γc t))) :=
            mul_le_mul_of_nonneg_left hd_osc (Real.exp_nonneg _)
      _ = (Real.exp (-a * dist (αc s) (γc t)) * Real.exp ((a / 2) * dist (αc s) (γc t))) *
            ρ (γc t) := by ring
      _ = Real.exp (-(a / 2) * dist (αc s) (γc t)) * ρ (γc t) := by
            rw [← Real.exp_add]; congr 2; ring
  have hint_swap :
      (∫⁻ s in Icc 0 Lα, ∫⁻ t in Icc 0 Lγ, K2 s t) =
        ∫⁻ t in Icc 0 Lγ, ∫⁻ s in Icc 0 Lα, K2 s t :=
    lintegral_lintegral_swap hK2_meas.aemeasurable
  have hinner : ∀ t ∈ Icc 0 Lγ,
      (∫⁻ s in Icc 0 Lα, K2 s t) ≤
        ENNReal.ofReal ((8 / a) * Real.exp (a * h / 4)) * ENNReal.ofReal (ρ (γc t)) := by
    intro t _
    dsimp only [K2]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left (lintegral_exp_neg_half_dist_shortArc_le hα ha (γc t)) _
  let p : ℝ := (1 / 8) * Real.exp (-a * h / 2)
  have hp_pos : 0 < p := mul_pos (by positivity) (Real.exp_pos _)
  have hmain_mul :
      ENNReal.ofReal p * MeasureTheory.curveLIntegral ρ α ≤
        ENNReal.ofReal (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4))) *
          MeasureTheory.curveLIntegral ρ γ := by
    rw [curveLIntegral_eq_lintegral_clampedArcLengthParam hα.isRectifiableCurve ρ,
      curveLIntegral_eq_lintegral_clampedArcLengthParam hγ_rect ρ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      ∫⁻ s in Icc 0 Lα, ENNReal.ofReal p * ENNReal.ofReal (ρ (αc s))
          ≤ ∫⁻ s in Icc 0 Lα, ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ t in Icc 0 Lγ, K2 s t :=
            setLIntegral_mono' measurableSet_Icc hpt_s
      _ = ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ s in Icc 0 Lα, ∫⁻ t in Icc 0 Lγ, K2 s t :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ t in Icc 0 Lγ, ∫⁻ s in Icc 0 Lα, K2 s t := by
            rw [hint_swap]
      _ ≤ ENNReal.ofReal (Real.exp (2 * a)) *
            ∫⁻ t in Icc 0 Lγ,
              ENNReal.ofReal ((8 / a) * Real.exp (a * h / 4)) * ENNReal.ofReal (ρ (γc t)) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hinner) _
      _ = ENNReal.ofReal (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4))) *
            ∫⁻ t in Icc 0 Lγ, ENNReal.ofReal (ρ (γc t)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hcancel : ENNReal.ofReal p⁻¹ * (ENNReal.ofReal p * MeasureTheory.curveLIntegral ρ α) =
      MeasureTheory.curveLIntegral ρ α := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne', ENNReal.ofReal_one, one_mul]
  have hK_bound :
      p⁻¹ * (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4))) ≤ gehringHaymanConst δ h := by
    have hp_inv : p⁻¹ = 8 * Real.exp (a * h / 2) := by
      dsimp only [p]
      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]
      congr 2; ring
    have hident : p⁻¹ * (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4))) =
        (64 / a) * Real.exp (2 * a + 3 * a * max h 0 / 4) := by
      rw [hp_inv, max_eq_left hα.nonneg_param]
      calc
        8 * Real.exp (a * h / 2) * (Real.exp (2 * a) * (8 / a * Real.exp (a * h / 4)))
            = (64 / a) * (Real.exp (2 * a) * (Real.exp (a * h / 2) * Real.exp (a * h / 4))) := by
              ring
        _ = (64 / a) * Real.exp (2 * a + 3 * a * h / 4) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hident, gehringHaymanConst_def]
    exact le_max_right _ _
  calc
    MeasureTheory.curveLIntegral ρ α
        = ENNReal.ofReal p⁻¹ * (ENNReal.ofReal p * MeasureTheory.curveLIntegral ρ α) :=
          hcancel.symm
    _ ≤ ENNReal.ofReal p⁻¹ *
          (ENNReal.ofReal (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4))) *
            MeasureTheory.curveLIntegral ρ γ) :=
          mul_le_mul_right hmain_mul _
    _ = ENNReal.ofReal (p⁻¹ * (Real.exp (2 * a) * ((8 / a) * Real.exp (a * h / 4)))) *
          MeasureTheory.curveLIntegral ρ γ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le)]
    _ ≤ ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hK_bound) _

/-- Small-scale Gehring–Hayman bound ($l(\gamma) < 1$, $x \ne y$). -/
private lemma gehring_hayman_small_scale {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y)
    (hγ : TauCeti.IsCurveJoining γ x y) (hγ_rect : Metric.IsRectifiableCurve γ)
    (hdist : dist x y ≤ arcLength γ) (hxy : x ≠ y) (hLγ : arcLength γ < 1) :
    MeasureTheory.curveLIntegral ρ α ≤
      ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ := by
  let Lα := arcLength α
  let Lγ := arcLength γ
  have hLγ_pos : 0 < Lγ := (dist_pos.mpr hxy).trans_le hdist
  have hLα_le : Lα ≤ 2 * Lγ := hα2.trans (mul_le_mul_of_nonneg_left hdist zero_le_two)
  have hpt : ∀ s ∈ Icc 0 Lα,
      ENNReal.ofReal Lγ * ENNReal.ofReal (ρ (arcLengthParam α s)) ≤
        ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
          MeasureTheory.curveLIntegral ρ γ := by
    intro s hs
    have ht_bound : ∀ t ∈ Icc 0 Lγ,
        ENNReal.ofReal (ρ (arcLengthParam α s)) ≤
          ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
            ENNReal.ofReal (ρ (arcLengthParam γ t)) := by
      intro t ht
      have hd_γ : dist x (arcLengthParam γ t) ≤ t := by
        rw [← arcLengthParam_zero hγ hγ_rect]
        have hd := dist_arcLengthParam_le hγ_rect ⟨le_rfl, hLγ_pos.le⟩ ht
        rwa [zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
      have hd3 : dist (arcLengthParam α s) (arcLengthParam γ t) ≤ 3 := by
        linarith [dist_triangle_left (arcLengthParam α s) (arcLengthParam γ t) x,
          hα.dist_source_arcLengthParam_le hs, hs.2, ht.2]
      have hexp3 : ε * dist (arcLengthParam α s) (arcLengthParam γ t) ≤
          3 * gehringHaymanEps0 δ h := by
        calc
          ε * dist (arcLengthParam α s) (arcLengthParam γ t) ≤ ε * 3 :=
            mul_le_mul_of_nonneg_left hd3 hε0.le
          _ ≤ gehringHaymanEps0 δ h * 3 := mul_le_mul_of_nonneg_right hε (by positivity)
          _ = 3 * gehringHaymanEps0 δ h := mul_comm _ 3
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ρ (arcLengthParam α s)
            ≤ ρ (arcLengthParam γ t) *
                Real.exp (ε * dist (arcLengthParam α s) (arcLengthParam γ t)) :=
              hρ.apply_le_mul_exp _ _
        _ ≤ ρ (arcLengthParam γ t) * Real.exp (3 * gehringHaymanEps0 δ h) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp3) (hρ.nonneg _)
        _ = Real.exp (3 * gehringHaymanEps0 δ h) * ρ (arcLengthParam γ t) := mul_comm _ _
    rw [curveLIntegral_eq_lintegral_arcLengthParam hγ_rect ρ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      ENNReal.ofReal Lγ * ENNReal.ofReal (ρ (arcLengthParam α s))
          = ENNReal.ofReal (ρ (arcLengthParam α s)) * volume (Icc 0 Lγ) := by
            rw [Real.volume_Icc, sub_zero, mul_comm]
      _ = ∫⁻ _ in Icc 0 Lγ, ENNReal.ofReal (ρ (arcLengthParam α s)) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in Icc 0 Lγ,
            ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
              ENNReal.ofReal (ρ (arcLengthParam γ t)) :=
            setLIntegral_mono' measurableSet_Icc ht_bound
  have hint_s :
      ENNReal.ofReal Lγ * MeasureTheory.curveLIntegral ρ α ≤
        ENNReal.ofReal Lγ *
          (ENNReal.ofReal (2 * Real.exp (3 * gehringHaymanEps0 δ h)) *
            MeasureTheory.curveLIntegral ρ γ) := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hα.isRectifiableCurve ρ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2L : ENNReal.ofReal Lα ≤ ENNReal.ofReal 2 * ENNReal.ofReal Lγ := by
      rw [← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hLα_le
    calc
      ∫⁻ s in Icc 0 Lα, ENNReal.ofReal Lγ * ENNReal.ofReal (ρ (arcLengthParam α s))
          ≤ ∫⁻ _ in Icc 0 Lα,
              ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
                MeasureTheory.curveLIntegral ρ γ :=
            setLIntegral_mono' measurableSet_Icc hpt
      _ = (ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
              MeasureTheory.curveLIntegral ρ γ) * ENNReal.ofReal Lα := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ ≤ (ENNReal.ofReal (Real.exp (3 * gehringHaymanEps0 δ h)) *
              MeasureTheory.curveLIntegral ρ γ) * (ENNReal.ofReal 2 * ENNReal.ofReal Lγ) :=
            mul_le_mul_right h2L _
      _ = ENNReal.ofReal Lγ *
            (ENNReal.ofReal (2 * Real.exp (3 * gehringHaymanEps0 δ h)) *
              MeasureTheory.curveLIntegral ρ γ) := by
            rw [ENNReal.ofReal_mul zero_le_two]; ring
  have hcancel_mul := mul_le_mul_right hint_s (ENNReal.ofReal Lγ⁻¹)
  have hinv : ∀ z : ℝ≥0∞, ENNReal.ofReal Lγ⁻¹ * (ENNReal.ofReal Lγ * z) = z := fun z ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hLγ_pos.le),
      inv_mul_cancel₀ hLγ_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [hinv, hinv] at hcancel_mul
  exact hcancel_mul.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

/-- Core Gehring–Hayman line-integral bound parameterized by an endpoint-arclength lower bound. -/
private lemma gehring_hayman_curveLIntegral_core {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y)
    (hγ : TauCeti.IsCurveJoining γ x y) (hγ_rect : Metric.IsRectifiableCurve γ)
    (hdist : dist x y ≤ arcLength γ) :
    MeasureTheory.curveLIntegral ρ α ≤
      ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ := by
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : arcLength α = 0 :=
      le_antisymm (by simpa [dist_self] using hα2) (arcLength_nonneg α)
    rw [curveLIntegral_eq_zero_of_arcLength_eq_zero hα.isRectifiableCurve h0 ρ]
    exact zero_le
  · rcases lt_or_ge (arcLength γ) 1 with hlt | hge
    · exact gehring_hayman_small_scale hε0 hε hρ hα hα2 hγ hγ_rect hdist hxy hlt
    · exact gehring_hayman_large_scale hδ hε hρ hα hγ hγ_rect hxy hge

/-- **Gehring–Hayman line-integral inequality for $h$-short arcs**: in any $\delta$-hyperbolic
metric space $X$, for $0 < \varepsilon \le \varepsilon_0(\delta, h)$, any $\varepsilon$-log-Harnack
density $\rho$, any $h$-short arc $\alpha$ from $x$ to $y$ with $l(\alpha) \le
2\,\mathrm{dist}(x, y)$, and any rectifiable curve $\gamma$ joining $x$ to $y$,
`curveLIntegral ρ α ≤ ENNReal.ofReal (gehringHaymanConst δ h) * curveLIntegral ρ γ`. -/
theorem gehring_hayman_curveLIntegral {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y)
    (hγ : TauCeti.IsCurveJoining γ x y) (hγ_rect : Metric.IsRectifiableCurve γ) :
    MeasureTheory.curveLIntegral ρ α ≤
      ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ :=
  gehring_hayman_curveLIntegral_core hδ hε0 hε hρ hα hα2 hγ hγ_rect
    (dist_le_arcLength hγ hγ_rect)

/-- Real-valued `.toReal` formulation of `gehring_hayman_curveLIntegral` along rectifiable joining
curves. -/
theorem gehring_hayman_curveLIntegral_toReal {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y)
    (hγ : TauCeti.IsCurveJoining γ x y) (hγ_rect : Metric.IsRectifiableCurve γ) :
    (MeasureTheory.curveLIntegral ρ α).toReal ≤
      gehringHaymanConst δ h * (MeasureTheory.curveLIntegral ρ γ).toReal := by
  have hle := gehring_hayman_curveLIntegral hδ hε0 hε hρ hα hα2 hγ hγ_rect
  have hfin : ENNReal.ofReal (gehringHaymanConst δ h) * MeasureTheory.curveLIntegral ρ γ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (curveLIntegral_lt_top hρ.continuous hγ_rect).ne
  have hto := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (gehringHaymanConst_pos δ h).le] at hto

/-- **Gehring–Hayman weighted-curve-length inequality**: holds unconditionally for every continuous
curve $\gamma$ joining $x$ to $y$ (rectifiable or non-rectifiable). -/
theorem gehring_hayman_weightedCurveLength {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h)
    {ρ : X → ℝ} (hρ : IsLogHarnackDensity ε ρ) {α γ : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y)
    (hγ : TauCeti.IsCurveJoining γ x y) :
    weightedCurveLength ρ α ≤
      ENNReal.ofReal (gehringHaymanConst δ h) * weightedCurveLength ρ γ := by
  by_cases hγ_rect : Metric.IsRectifiableCurve γ
  · rw [weightedCurveLength_of_isRectifiableCurve hα.isRectifiableCurve,
      weightedCurveLength_of_isRectifiableCurve hγ_rect]
    exact gehring_hayman_curveLIntegral hδ hε0 hε hρ hα hα2 hγ hγ_rect
  · rw [weightedCurveLength_of_not_isRectifiableCurve hγ_rect,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (gehringHaymanConst_pos δ h)).ne']
    exact le_top

private lemma dist_le_arcLength_of_isLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsCurveJoining γ x y)
    (hrect : Metric.IsRectifiableCurve γ) :
    dist x y ≤ arcLength γ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (arcLength_nonneg γ), ← edist_dist, ofReal_arcLength hrect,
    TauCeti.IsLengthSpace.edist_eq_iInf x y]
  exact iInf₂_le γ hγ

/-- **Gehring–Hayman Theorem for $h$-Short Arcs** ($h < 1 / 13$): in an intrinsic
$\delta$-hyperbolic metric space $X$, for every $h < 1 / 13$ there exist $\varepsilon_0 > 0$ and
$K > 0$ (explicitly witnessed by `gehringHaymanEps0 δ h` and `gehringHaymanConst δ h`) such that for
every $0 < \varepsilon \le \varepsilon_0$, every $\varepsilon$-log-Harnack density $\rho$, every
$h$-short arc $\alpha$ from $x$ to $y$ with $l(\alpha) \le 2\,\mathrm{dist}(x, y)$, and every curve
$\gamma$ joining $x$ to $y$, $l_\rho(\alpha) \le K\,l_\rho(\gamma)$. -/
theorem gehring_hayman_short_arcs {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    {δ h : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (hh : h < 1 / 13) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      ∀ ⦃ρ : X → ℝ⦄, IsLogHarnackDensity ε ρ →
      ∀ ⦃x y : X⦄ ⦃α γ : ℝ → X⦄,
        IsShortArc h α x y → arcLength α ≤ 2 * dist x y →
        TauCeti.IsCurveJoining γ x y →
        weightedCurveLength ρ α ≤ ENNReal.ofReal K * weightedCurveLength ρ γ := by
  have hε0_pos : 0 < gehringHaymanEps0 δ h :=
    (gehringHaymanEps0_pos δ (1 / 13)).trans_le (gehringHaymanEps0_anti_right δ hh.le)
  refine ⟨gehringHaymanEps0 δ h, hε0_pos, gehringHaymanConst δ h, gehringHaymanConst_pos δ h,
    fun ε hε0 hε ρ hρ x y α γ hα hα2 hγ ↦ ?_⟩
  by_cases hγ_rect : Metric.IsRectifiableCurve γ
  · rw [weightedCurveLength_of_isRectifiableCurve hα.isRectifiableCurve,
      weightedCurveLength_of_isRectifiableCurve hγ_rect]
    exact gehring_hayman_curveLIntegral_core hδ hε0 hε hρ hα hα2 hγ hγ_rect
      (dist_le_arcLength_of_isLengthSpace hγ hγ_rect)
  · rw [weightedCurveLength_of_not_isRectifiableCurve hγ_rect,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (gehringHaymanConst_pos δ h)).ne']
    exact le_top

/-- In an intrinsic $\delta$-hyperbolic metric space, for every $h > 0$, $0 < \varepsilon \le
\varepsilon_0(\delta, h)$, $\varepsilon$-log-Harnack density $\rho$, and $x, y \in X$, there exists
an $h$-short arc $\alpha$ from $x$ to $y$ with $l(\alpha) \le 2\,\mathrm{dist}(x, y)$ that minimizes
`weightedCurveLength ρ` up to `gehringHaymanConst δ h` among all curves joining $x$ to $y$. -/
theorem exists_shortArc_weightedCurveLength_le {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ h ε : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hh : 0 < h) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h) {ρ : X → ℝ}
    (hρ : IsLogHarnackDensity ε ρ) (x y : X) :
    ∃ α : ℝ → X, IsShortArc h α x y ∧ arcLength α ≤ 2 * dist x y ∧
      ∀ ⦃γ : ℝ → X⦄, TauCeti.IsCurveJoining γ x y →
        weightedCurveLength ρ α ≤
          ENNReal.ofReal (gehringHaymanConst δ h) * weightedCurveLength ρ γ := by
  obtain ⟨α, hα, hα2⟩ := exists_isShortArc_le_two_mul_dist hh x y
  exact ⟨α, hα, hα2, fun _ hγ ↦ gehring_hayman_weightedCurveLength hδ hε0 hε hρ hα hα2 hγ⟩

end ProofOfGehringHayman

/-! ### 5. Benchmark Instantiation on the Real Line $\mathbb{R}$ -/

section RealBenchmark

/-- Non-vacuous benchmark on $\mathbb{R}$ (`δ = 0`, `h = 1 / 14 < 1 / 13`) instantiating
`IsLogHarnackDensity`, `gehringHaymanEps0`, `gehringHaymanConst`, and
`exists_shortArc_weightedCurveLength_le` for the conformal density
$\rho_\varepsilon(x) = \exp(-\varepsilon |x|)$. -/
theorem gehring_hayman_real_benchmark :
    let ε := gehringHaymanEps0 0 (1 / 14)
    let ρ : ℝ → ℝ := fun x ↦ Real.exp (-ε * dist x 0)
    0 < ε ∧ ε < 1 ∧ IsLogHarnackDensity ε ρ ∧
      ∃ α : ℝ → ℝ, IsShortArc (1 / 14) α 0 1 ∧ arcLength α ≤ 2 * dist (0 : ℝ) 1 ∧
        weightedCurveLength ρ α < ⊤ ∧
        ∀ ⦃γ : ℝ → ℝ⦄, TauCeti.IsCurveJoining γ 0 1 →
          weightedCurveLength ρ α ≤
            ENNReal.ofReal (gehringHaymanConst 0 (1 / 14)) * weightedCurveLength ρ γ := by
  intro ε ρ
  have h0 : Metric.IsGromovHyperbolicWith 0 ℝ := Metric.isGromovHyperbolicWith_zero_real
  have hε_pos : 0 < ε := gehringHaymanEps0_pos 0 (1 / 14)
  have hε_lt : ε < 1 := gehringHaymanEps0_lt_one 0 (1 / 14)
  have hρ : IsLogHarnackDensity ε ρ := isLogHarnackDensity_exp_neg_mul_dist 0 hε_pos.le
  obtain ⟨α, hα, hα2, hmin⟩ :=
    exists_shortArc_weightedCurveLength_le h0 (by norm_num : (0 : ℝ) < 1 / 14)
      hε_pos le_rfl hρ (0 : ℝ) 1
  exact ⟨hε_pos, hε_lt, hρ, α, hα, hα2, weightedCurveLength_lt_top hρ.continuous
    hα.isRectifiableCurve, hmin⟩

end RealBenchmark

end Papers.arxiv_2411_00906
