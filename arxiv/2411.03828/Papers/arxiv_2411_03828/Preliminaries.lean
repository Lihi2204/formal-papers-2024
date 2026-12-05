module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.LikelihoodRatio
public import PaperLib.Statistics.Survival.OddsRate
public import PaperLib.Statistics.Survival.TransformOrders

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.LogLogistic.Quantile

/-!
# Preliminaries for the Distorted Proportional Odds Model

Preliminary survival-analysis functionals, aging classes, stochastic orders, reference laws,
and calculus/Stieltjes infrastructure for *Stochastic orders and shape properties for a new
distorted proportional odds model* (`arXiv:2411.03828`).

## Main declarations

- `Papers.arxiv_2411_03828.oddsRate`, `Papers.arxiv_2411_03828.oddsRate_eq_hazardRate_div`:
  odds rate for a measure and density function on `ℝ`, reusing `InformationTheory.hazardRate`.
- `Papers.arxiv_2411_03828.openOddsDomain`, `Papers.arxiv_2411_03828.IsLogOddsConvex`,
  `Papers.arxiv_2411_03828.IsLogOddsConcave`: log-odds convexity and concavity aging classes
  (with concrete witnesses on `stdLogisticMeasure`, `stdLogLogisticMeasure`, and an exponential
  tilt in `ReferenceDistributions`).
- `Papers.arxiv_2411_03828.LiteralRevHazardRateLe`,
  `Papers.arxiv_2411_03828.not_literalRevHazardRateLe_expMeasure`: literal reversed-inequality
  reversed hazard-rate comparison (via `ProbabilityTheory.revHazardRate`) and its exponential
  counterexample.
- `Papers.arxiv_2411_03828.stochOrderLe_iff_oddsFun_ge_of_pos`: odds-function characterization of
  first-order stochastic dominance.
- `Papers.arxiv_2411_03828.stdExpMeasure`, `Papers.arxiv_2411_03828.stdLogLogisticMeasure`,
  `Papers.arxiv_2411_03828.stdLogisticMeasure`,
  `Papers.arxiv_2411_03828.isIFR_iff_convexTransformLe_stdExp`,
  `Papers.arxiv_2411_03828.isDFR_iff_stdExp_convexTransformLe`,
  `Papers.arxiv_2411_03828.isIOR_iff_convexTransformLe_stdLogLogistic`,
  `Papers.arxiv_2411_03828.isDOR_iff_stdLogLogistic_convexTransformLe`,
  `Papers.arxiv_2411_03828.exists_isLogOddsConvex_and_not_isLogOddsConcave`: reference
  exponential, log-logistic, and logistic laws, log-odds class witnesses, and convex-transform
  characterizations of `IsIFR`, `IsDFR`, `IsIOR`, `IsDOR`.
- `Papers.arxiv_2411_03828.measureOfCdf`, `Papers.arxiv_2411_03828.measureOfCdf_eq_withDensity`,
  `Papers.arxiv_2411_03828.one_add_mul_le_rpow_of_nonneg`,
  `Papers.arxiv_2411_03828.convexOn_Ici_of_eq_zero_of_convexOn_Ioi`,
  `Papers.arxiv_2411_03828.concaveOn_Ici_zero_of_concaveOn_Ioi`,
  `Papers.arxiv_2411_03828.monotoneOn_of_convexOn_hasDerivWithinAt_zero`,
  `Papers.arxiv_2411_03828.antitoneOn_of_concaveOn_hasDerivWithinAt_zero`,
  `Papers.arxiv_2411_03828.stochOrderLe_of_dispersiveLe_of_cdf_zero`: Stieltjes construction,
  density-identification, convexity, and dispersive-to-stochastic bridge helpers.

## Source correspondence

Formalizes Section 2 (`sec:prelim`, `def:classes`, `def:order1`, `prop:oddsa`, `def:vanZwet`) of
`arXiv:2411.03828` (`ModPropOddsREV1_v5.tex`, lines 203–260).

## Formalization Notes

In `def:order1` item 3 (`ModPropOddsREV1_v5.tex`, line 236), the reversed hazard rate order
$F_1 \le_{rh} F_2$ is written with a reversed inequality $\widetilde{h}_{F_1}(x) \ge
\widetilde{h}_{F_2}(x)$; `Papers.arxiv_2411_03828.not_literalRevHazardRateLe_expMeasure` records
the exponential counterexample showing that standard `ProbabilityTheory.RevHazardRateLe`
corresponds to $\widetilde{h}_{F_1}(x) \le \widetilde{h}_{F_2}(x)$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

namespace InformationTheory
/-- Pointwise hazard rate $h_\mu(x) = f(x) / S_\mu(x)$ of a measure $\mu$ with density $f$. -/
@[expose] noncomputable def hazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x / survivalFun μ x
/-- Definitional expansion of `hazardRate`. -/
theorem hazardRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hazardRate μ f x = f x / survivalFun μ x := rfl
/-- Nonnegativity of `hazardRate` when `0 ≤ f x`. -/
theorem hazardRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {x : ℝ} (hf : 0 ≤ f x) :
    0 ≤ hazardRate μ f x := div_nonneg hf (survivalFun_nonneg μ x)
end InformationTheory

/-! ### Section 2 rates, log-odds classes, and stochastic-order characterizations -/

section SectionTwo

/-- Pointwise odds rate $\lambda_\mu(x) = f(x) / S_\mu(x)^2$ of a measure $\mu$ with density $f$.
-/
@[expose] noncomputable def oddsRate (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x / survivalFun μ x ^ 2

/-- Definitional expansion of `oddsRate`. -/
theorem oddsRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    oddsRate μ f x = f x / survivalFun μ x ^ 2 := rfl

/-- Pointwise evaluation of `oddsRate`. -/
@[simp, grind =]
theorem oddsRate_apply (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    oddsRate μ f x = f x / survivalFun μ x ^ 2 := rfl

/-- Nonnegativity of `oddsRate` when `0 ≤ f x`. -/
theorem oddsRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {x : ℝ} (hf : 0 ≤ f x) :
    0 ≤ oddsRate μ f x :=
  div_nonneg hf (sq_nonneg (survivalFun μ x))

/-- Relation $\lambda_\mu(x) = h_\mu(x) / S_\mu(x)$ between odds rate and
`InformationTheory.hazardRate`. -/
theorem oddsRate_eq_hazardRate_div (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    oddsRate μ f x = InformationTheory.hazardRate μ f x / survivalFun μ x := by
  rw [oddsRate_apply, InformationTheory.hazardRate_def, div_div, sq]

/-- Open strict-odds domain $\{x \in \mathbb{R} \mid 0 < F_\mu(x) \wedge 0 < S_\mu(x)\}$. -/
@[expose] def openOddsDomain (μ : Measure ℝ) : Set ℝ :=
  {x : ℝ | 0 < cdf μ x ∧ 0 < survivalFun μ x}

/-- Definitional expansion of `openOddsDomain`. -/
theorem openOddsDomain_def (μ : Measure ℝ) :
    openOddsDomain μ = {x : ℝ | 0 < cdf μ x ∧ 0 < survivalFun μ x} := rfl

/-- Membership characterization for `openOddsDomain`. -/
@[simp, grind =]
theorem mem_openOddsDomain_iff (μ : Measure ℝ) (x : ℝ) :
    x ∈ openOddsDomain μ ↔ 0 < cdf μ x ∧ 0 < survivalFun μ x := Iff.rfl

/-- Convexity of `openOddsDomain μ` for every measure `μ`. -/
theorem convex_openOddsDomain (μ : Measure ℝ) : Convex ℝ (openOddsDomain μ) :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (monotone_cdf μ hz.1), hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩

/-- Log-odds convexity aging class: $x \mapsto \log \Lambda_\mu(x)$ is convex on
`openOddsDomain μ`. -/
class IsLogOddsConvex (μ : Measure ℝ) : Prop where
  /-- Convexity of `Real.log ∘ oddsFun μ` on `{x | 0 < cdf μ x ∧ 0 < survivalFun μ x}`. -/
  convexOn_log_oddsFun : ConvexOn ℝ (openOddsDomain μ) (fun x ↦ Real.log (oddsFun μ x))

/-- Log-odds concavity aging class: $x \mapsto \log \Lambda_\mu(x)$ is concave on
`openOddsDomain μ`. -/
class IsLogOddsConcave (μ : Measure ℝ) : Prop where
  /-- Concavity of `Real.log ∘ oddsFun μ` on `{x | 0 < cdf μ x ∧ 0 < survivalFun μ x}`. -/
  concaveOn_log_oddsFun : ConcaveOn ℝ (openOddsDomain μ) (fun x ↦ Real.log (oddsFun μ x))

/-- Characterization of `IsLogOddsConvex`. -/
@[simp, grind =]
theorem isLogOddsConvex_iff {μ : Measure ℝ} :
    IsLogOddsConvex μ ↔ ConvexOn ℝ (openOddsDomain μ) (fun x ↦ Real.log (oddsFun μ x)) :=
  ⟨fun h ↦ h.convexOn_log_oddsFun, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsLogOddsConcave`. -/
@[simp, grind =]
theorem isLogOddsConcave_iff {μ : Measure ℝ} :
    IsLogOddsConcave μ ↔ ConcaveOn ℝ (openOddsDomain μ) (fun x ↦ Real.log (oddsFun μ x)) :=
  ⟨fun h ↦ h.concaveOn_log_oddsFun, fun h ↦ ⟨h⟩⟩

/-- Literal reversed-inequality reversed hazard-rate condition
$\widetilde{h}_\nu(x) \le \widetilde{h}_\mu(x)$ written in `def:order1` item 3 of
`arXiv:2411.03828`. -/
@[expose] def LiteralRevHazardRateLe (μ ν : Measure ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ProbabilityTheory.revHazardRate g ν x ≤ ProbabilityTheory.revHazardRate f μ x

/-- Definitional expansion of `LiteralRevHazardRateLe`. -/
theorem literalRevHazardRateLe_def (μ ν : Measure ℝ) (f g : ℝ → ℝ) :
    LiteralRevHazardRateLe μ ν f g ↔
      ∀ x : ℝ, ProbabilityTheory.revHazardRate g ν x ≤ ProbabilityTheory.revHazardRate f μ x :=
  Iff.rfl

/-- Characterization of `LiteralRevHazardRateLe`. -/
@[simp, grind =]
theorem literalRevHazardRateLe_iff (μ ν : Measure ℝ) (f g : ℝ → ℝ) :
    LiteralRevHazardRateLe μ ν f g ↔
      ∀ x : ℝ, ProbabilityTheory.revHazardRate g ν x ≤ ProbabilityTheory.revHazardRate f μ x :=
  Iff.rfl

/-- Counterexample to the literal inequality direction in `def:order1` item 3: for
`expMeasure 2` and `expMeasure 1`, standard `RevHazardRateLe (expMeasure 2) (expMeasure 1)`
holds, whereas `LiteralRevHazardRateLe` fails at `x = 1`. -/
theorem not_literalRevHazardRateLe_expMeasure :
    RevHazardRateLe (expMeasure 2) (expMeasure 1) ∧
      ¬ LiteralRevHazardRateLe (expMeasure 2) (expMeasure 1)
        (exponentialPDFReal 2) (exponentialPDFReal 1) := by
  refine ⟨revHazardRateLe_expMeasure_two_one, fun h ↦ ?_⟩
  have h1 := h 1
  rw [ProbabilityTheory.revHazardRate_def, ProbabilityTheory.revHazardRate_def,
    cdf_expMeasure_eq two_pos, cdf_expMeasure_eq one_pos, ite_eq_left zero_le_one,
    ite_eq_left zero_le_one] at h1
  have hf2 : exponentialPDFReal 2 1 = 2 * Real.exp (-2) := by
    rw [exponentialPDFReal, gammaPDFReal]
    simp
  have hf1 : exponentialPDFReal 1 1 = Real.exp (-1) := by
    rw [exponentialPDFReal, gammaPDFReal]
    simp
  rw [hf2, hf1] at h1
  have he1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he21 : Real.exp (-(2 * (1 : ℝ))) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he11 : Real.exp (-(1 * (1 : ℝ))) = Real.exp (-1) := by norm_num
  have he2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he21, he11, he2] at h1
  have hpos1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr he1_lt
  have hpos2 : 0 < 1 - Real.exp (-1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hpos1 hpos2] at h1
  have hdiff : Real.exp (-1) * (1 - Real.exp (-1)) ^ 2 ≤ 0 := by nlinarith
  have hsq : 0 < Real.exp (-1) * (1 - Real.exp (-1)) ^ 2 :=
    mul_pos he1 (sq_pos_of_pos hpos1)
  linarith

/-- Pointwise survival-to-odds equivalence: when `0 < survivalFun μ₁ x` and
`0 < survivalFun μ₂ x`, `survivalFun μ₁ x ≤ survivalFun μ₂ x ↔ oddsFun μ₂ x ≤ oddsFun μ₁ x`. -/
theorem survivalFun_le_iff_oddsFun_ge {μ₁ μ₂ : Measure ℝ} {x : ℝ}
    (h₁ : 0 < survivalFun μ₁ x) (h₂ : 0 < survivalFun μ₂ x) :
    survivalFun μ₁ x ≤ survivalFun μ₂ x ↔ oddsFun μ₂ x ≤ oddsFun μ₁ x :=
  survivalFun_le_iff_oddsFun_le h₁ h₂

/-- First-order stochastic dominance via reversed odds ordering for positive-survival laws. -/
theorem stochOrderLe_iff_oddsFun_ge_of_pos {μ₁ μ₂ : Measure ℝ}
    (h₁ : ∀ x : ℝ, 0 < survivalFun μ₁ x) (h₂ : ∀ x : ℝ, 0 < survivalFun μ₂ x) :
    StochOrderLe μ₁ μ₂ ↔ ∀ x : ℝ, oddsFun μ₂ x ≤ oddsFun μ₁ x :=
  stochOrderLe_iff_oddsFun_le h₁ h₂

end SectionTwo

/-! ### Calculus, convexity, and Stieltjes measure-construction helpers -/

section CalculusAndStieltjes

/-- Bernoulli inequality for real exponents `r ≥ 1` on `[0, ∞)`: `1 + r * x ≤ (1 + x) ^ r`. -/
theorem one_add_mul_le_rpow_of_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    1 + r * x ≤ (1 + x) ^ r := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t)
  have hcont : ContinuousOn g (Set.Ici 0) :=
    (((continuous_const.add continuous_id : Continuous fun t : ℝ ↦ 1 + t).rpow_const
      fun _ ↦ Or.inr (zero_le_one.trans hr)).sub
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + t) ^ (r - 1)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using hlin.rpow_const (Or.inl h1t.ne')
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 + r * u) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_add 1
    have hdg : HasDerivAt g (r * (1 + t) ^ (r - 1) - r) t := hd1.sub hd2
    rw [hdg.deriv]
    have hrpow : 1 ≤ (1 + t) ^ (r - 1) :=
      Real.one_le_rpow (by linarith) (sub_nonneg.mpr hr)
    nlinarith
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        change 0 < t at ht
        have h1t : 0 < 1 + t := by linarith
        exact (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl h1t.ne') |>.sub
          (((hasDerivAt_id t).const_mul r).const_add 1)).differentiableAt.differentiableWithinAt)
      hderiv
  have h0x := hmono le_rfl hx hx
  simp only [g, add_zero, Real.one_rpow, mul_zero, sub_self] at h0x
  linarith

/-- Convexity extension from `D ∩ Ioi x₀` to `D` for continuous nonnegative functions vanishing on
`D ∩ Iic x₀`. -/
theorem convexOn_Ici_of_eq_zero_of_convexOn_Ioi {f : ℝ → ℝ} {D : Set ℝ} {x₀ : ℝ}
    (hD : Convex ℝ D) (hcont : ContinuousOn f D) (hnn : ∀ x ∈ D, 0 ≤ f x)
    (hzero : ∀ x ∈ D, x ≤ x₀ → f x = 0)
    (hconv : ConvexOn ℝ (D ∩ Set.Ioi x₀) f) :
    ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · rw [add_comm (a • x) (b • y), add_comm (a • f x) (b • f y)]
    exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  rcases lt_or_ge x₀ x with hx_gt | hx_le
  · exact hconv.2 ⟨hx, hx_gt⟩ ⟨hy, hx_gt.trans_le hxy⟩ ha hb hab
  · rcases le_or_gt y x₀ with hy_le | hy_gt
    · have hz_le : a • x + b • y ≤ x₀ := by
        simp only [smul_eq_mul]
        have hab1 : a * x + b * y ≤ a * x₀ + b * x₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
        have hab2 : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
        linarith
      rw [hzero x hx hx_le, hzero y hy hy_le, hzero (a • x + b • y) (hD hx hy ha hb hab) hz_le,
        smul_zero, smul_zero, add_zero]
    · set z : ℝ := a • x + b • y
      have hz_mem : z ∈ D := hD hx hy ha hb hab
      rcases le_or_gt z x₀ with hz_le | hz_gt
      · rw [hzero z hz_mem hz_le]
        exact add_nonneg (smul_nonneg ha (hnn x hx)) (smul_nonneg hb (hnn y hy))
      · have hyx0 : 0 < y - x₀ := sub_pos.mpr hy_gt
        have hzx0 : 0 < z - x₀ := sub_pos.mpr hz_gt
        have hzy_le : z ≤ y := by
          simp only [z, smul_eq_mul]
          have h1 : a * x + b * y ≤ a * y + b * y :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_le.trans hy_gt.le) ha) le_rfl
          have h2 : a * y + b * y = y := by rw [← add_mul, hab, one_mul]
          linarith
        rcases hzy_le.eq_or_lt with hzy_eq | hzy
        · have hxy_lt : x < y := hx_le.trans_lt hy_gt
          have ha0 : a = 0 := by
            simp only [z, smul_eq_mul] at hzy_eq
            have hmul : a * (y - x) = 0 := by
              calc a * (y - x) = (a + b) * y - (a * x + b * y) := by ring
                _ = 1 * y - y := by rw [hab, hzy_eq]
                _ = 0 := by ring
            exact (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hxy_lt).ne'
          have hb1 : b = 1 := by linarith
          simp only [hzy_eq, ha0, hb1, zero_smul, one_smul, zero_add, le_rfl]
        · have hx₀_mem : x₀ ∈ D := hD.ordConnected.out hx hy ⟨hx_le, hy_gt.le⟩
          have hlim : Tendsto (fun t : ℝ ↦ ((y - z) / (y - t)) * f t +
              ((z - t) / (y - t)) * f y) (𝓝[>] x₀)
              (𝓝 (((y - z) / (y - x₀)) * f x₀ + ((z - x₀) / (y - x₀)) * f y)) := by
            have hf_lim : Tendsto f (𝓝[>] x₀) (𝓝 (f x₀)) := by
              have hle : 𝓝[>] x₀ ≤ 𝓝[D] x₀ := by
                calc 𝓝[>] x₀ = 𝓝[Set.Iio y ∩ Set.Ioi x₀] x₀ :=
                      (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hy_gt))).symm
                  _ = 𝓝[Set.Ioi x₀ ∩ Set.Iio y] x₀ := by rw [Set.inter_comm]
                  _ ≤ 𝓝[D] x₀ :=
                      nhdsWithin_mono x₀ fun t ht ↦
                        hD.ordConnected.out hx₀_mem hy ⟨ht.1.le, ht.2.le⟩
              exact (hcont x₀ hx₀_mem).tendsto.mono_left hle
            have hden_lim : Tendsto (fun t : ℝ ↦ y - t) (𝓝[>] x₀) (𝓝 (y - x₀)) :=
              (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
            have h1 : Tendsto (fun t : ℝ ↦ (y - z) / (y - t)) (𝓝[>] x₀)
                (𝓝 ((y - z) / (y - x₀))) :=
              tendsto_const_nhds.div hden_lim hyx0.ne'
            have h2 : Tendsto (fun t : ℝ ↦ (z - t) / (y - t)) (𝓝[>] x₀)
                (𝓝 ((z - x₀) / (y - x₀))) :=
              ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).div
                hden_lim hyx0.ne'
            exact (h1.mul hf_lim).add (h2.mul tendsto_const_nhds)
          have hev : ∀ᶠ t in 𝓝[>] x₀,
              f z ≤ ((y - z) / (y - t)) * f t + ((z - t) / (y - t)) * f y := by
            filter_upwards [Ioo_mem_nhdsGT hz_gt] with t ht
            have ht_mem : t ∈ D ∩ Set.Ioi x₀ :=
              ⟨hD.ordConnected.out hx₀_mem hz_mem ⟨ht.1.le, ht.2.le⟩, ht.1⟩
            have hyt : 0 < y - t := sub_pos.mpr (ht.2.trans hzy)
            have ha' : 0 ≤ (y - z) / (y - t) := div_nonneg (sub_nonneg.mpr hzy.le) hyt.le
            have hb' : 0 ≤ (z - t) / (y - t) := div_nonneg (sub_nonneg.mpr ht.2.le) hyt.le
            have hab' : (y - z) / (y - t) + (z - t) / (y - t) = 1 := by
              field_simp
              ring
            have hcomb : ((y - z) / (y - t)) * t + ((z - t) / (y - t)) * y = z := by
              field_simp
              ring
            have hstep := hconv.2 ht_mem ⟨hy, hy_gt⟩ ha' hb' hab'
            simp only [smul_eq_mul, hcomb] at hstep
            exact hstep
          have hle_lim : f z ≤ ((y - z) / (y - x₀)) * f x₀ + ((z - x₀) / (y - x₀)) * f y :=
            ge_of_tendsto hlim hev
          rw [hzero x₀ hx₀_mem le_rfl, mul_zero, zero_add] at hle_lim
          have hsb : (z - x₀) / (y - x₀) ≤ b := by
            rw [div_le_iff₀ hyx0]
            simp only [z, smul_eq_mul]
            have hab_eq : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
            have hax : a * x ≤ a * x₀ := mul_le_mul_of_nonneg_left hx_le ha
            linarith
          have hfb : ((z - x₀) / (y - x₀)) * f y ≤ b * f y :=
            mul_le_mul_of_nonneg_right hsb (hnn y hy)
          have hfa : 0 ≤ a * f x := mul_nonneg ha (hnn x hx)
          simp only [smul_eq_mul]
          linarith

/-- Concavity extension from `D ∩ Ioi 0` to `D ⊆ Ici 0` for continuous nonnegative functions
vanishing at `0`. -/
theorem concaveOn_Ici_zero_of_concaveOn_Ioi {f : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hD_sub : D ⊆ Set.Ici 0) (hcont : ContinuousOn f D)
    (hzero : (0 : ℝ) ∈ D → f 0 = 0)
    (hconc : ConcaveOn ℝ (D ∩ Set.Ioi 0) f) :
    ConcaveOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · rw [add_comm (a • x) (b • y), add_comm (a • f x) (b • f y)]
    exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  have hx0 : 0 ≤ x := hD_sub hx
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rcases (hD_sub hy).eq_or_lt with hy0 | hy_pos
    · simp only [← hy0, smul_zero, add_zero, hzero hx, le_rfl]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simp only [ha1, one_smul, zero_smul, add_zero, le_rfl]
      · set z : ℝ := a • (0 : ℝ) + b • y
        have hz_pos : 0 < z := by
          simp only [z, smul_eq_mul, mul_zero, zero_add]
          exact mul_pos hb_pos hy_pos
        have hzy : z ≤ y := by
          simp only [z, smul_eq_mul, mul_zero, zero_add]
          exact mul_le_of_le_one_left hy_pos.le (by linarith)
        rcases hzy.eq_or_lt with hzy_eq | hzy_lt
        · have hb1 : b = 1 := by
            simp only [z, smul_eq_mul, mul_zero, zero_add] at hzy_eq
            exact mul_right_cancel₀ hy_pos.ne' (by linarith)
          have ha0 : a = 0 := by linarith
          simp only [hzy_eq, ha0, hb1, zero_smul, one_smul, zero_add, le_rfl]
        · have hz_mem : z ∈ D := hD hx hy ha hb hab
          have hlim : Tendsto (fun t : ℝ ↦ ((y - z) / (y - t)) * f t +
              ((z - t) / (y - t)) * f y) (𝓝[>] 0)
              (𝓝 (((y - z) / (y - 0)) * f 0 + ((z - 0) / (y - 0)) * f y)) := by
            have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
              have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[D] 0 := by
                calc 𝓝[>] (0 : ℝ) = 𝓝[Set.Iio y ∩ Set.Ioi 0] 0 :=
                      (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hy_pos))).symm
                  _ = 𝓝[Set.Ioi 0 ∩ Set.Iio y] 0 := by rw [Set.inter_comm]
                  _ ≤ 𝓝[D] 0 :=
                      nhdsWithin_mono 0 fun t ht ↦ hD.ordConnected.out hx hy ⟨ht.1.le, ht.2.le⟩
              exact (hcont 0 hx).tendsto.mono_left hle
            have hy0_ne : y - 0 ≠ 0 := (sub_pos.mpr hy_pos).ne'
            have hden_lim : Tendsto (fun t : ℝ ↦ y - t) (𝓝[>] 0) (𝓝 (y - 0)) :=
              (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
            have h1 : Tendsto (fun t : ℝ ↦ (y - z) / (y - t)) (𝓝[>] 0)
                (𝓝 ((y - z) / (y - 0))) :=
              tendsto_const_nhds.div hden_lim hy0_ne
            have h2 : Tendsto (fun t : ℝ ↦ (z - t) / (y - t)) (𝓝[>] 0)
                (𝓝 ((z - 0) / (y - 0))) :=
              ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).div
                hden_lim hy0_ne
            exact (h1.mul hf_lim).add (h2.mul tendsto_const_nhds)
          have hev : ∀ᶠ t in 𝓝[>] 0,
              ((y - z) / (y - t)) * f t + ((z - t) / (y - t)) * f y ≤ f z := by
            filter_upwards [Ioo_mem_nhdsGT hz_pos] with t ht
            have ht_mem : t ∈ D ∩ Set.Ioi 0 :=
              ⟨hD.ordConnected.out hx hz_mem ⟨ht.1.le, ht.2.le⟩, ht.1⟩
            have hyt : 0 < y - t := sub_pos.mpr (ht.2.trans hzy_lt)
            have ha' : 0 ≤ (y - z) / (y - t) := div_nonneg (sub_nonneg.mpr hzy_lt.le) hyt.le
            have hb' : 0 ≤ (z - t) / (y - t) := div_nonneg (sub_nonneg.mpr ht.2.le) hyt.le
            have hab' : (y - z) / (y - t) + (z - t) / (y - t) = 1 := by field_simp; ring
            have hcomb : ((y - z) / (y - t)) * t + ((z - t) / (y - t)) * y = z := by
              field_simp; ring
            have hstep := hconc.2 ht_mem ⟨hy, hy_pos⟩ ha' hb' hab'
            simp only [smul_eq_mul, hcomb] at hstep
            exact hstep
          have hge_lim := le_of_tendsto hlim hev
          have hzy_eq : (z - 0) / (y - 0) = b := by
            simp only [z, smul_eq_mul, mul_zero, zero_add, sub_zero]
            exact mul_div_cancel_right₀ b hy_pos.ne'
          rw [hzero hx, mul_zero, zero_add, hzy_eq] at hge_lim
          simpa only [smul_eq_mul, hzero hx, mul_zero, zero_add] using hge_lim
  · exact hconc.2 ⟨hx, hx_pos⟩ ⟨hy, hx_pos.trans_le hxy⟩ ha hb hab

/-- A convex function on `D ⊆ Ici 0` with `0 ∈ D` and nonnegative right derivative at `0` is
monotone nondecreasing on `D`. -/
theorem monotoneOn_of_convexOn_hasDerivWithinAt_zero {φ : ℝ → ℝ} {D : Set ℝ}
    (hconv : ConvexOn ℝ D φ) (h0 : (0 : ℝ) ∈ D) (hD_sub : D ⊆ Set.Ici 0) {d : ℝ}
    (hd_deriv : HasDerivWithinAt φ d (Set.Ici 0) 0) (hd_nonneg : 0 ≤ d) :
    MonotoneOn φ D := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hx0 : 0 ≤ x := hD_sub hx
    have hslope_from_zero : ∀ z ∈ D, 0 < z → d ≤ (φ z - φ 0) / (z - 0) := by
      intro z hz hz_pos
      have hsec : ∀ w ∈ Set.Ioo (0 : ℝ) z,
          (φ w - φ 0) / (w - 0) ≤ (φ z - φ 0) / (z - 0) := by
        intro w hw
        have h1 := hconv.slope_mono_adjacent h0 hz hw.1 hw.2
        have hzw : 0 < z - w := sub_pos.mpr hw.2
        have hw0 : 0 < w - 0 := sub_pos.mpr hw.1
        have hz0 : 0 < z - 0 := sub_pos.mpr hz_pos
        rw [div_le_div_iff₀ hw0 hzw] at h1
        rw [div_le_div_iff₀ hw0 hz0]
        nlinarith
      have hlim : Tendsto (fun w : ℝ ↦ (φ w - φ 0) / (w - 0)) (𝓝[>] 0) (𝓝 d) := by
        have hd' := hasDerivWithinAt_iff_tendsto_slope.mp hd_deriv
        have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
          ext t
          simp [lt_iff_le_and_ne, eq_comm]
        have hslope_eq : slope φ 0 = fun w ↦ (φ w - φ 0) / (w - 0) :=
          funext fun w ↦ slope_def_field φ 0 w
        rw [hdiff, hslope_eq] at hd'
        exact hd'
      exact le_of_tendsto hlim
        (by filter_upwards [Ioo_mem_nhdsGT hz_pos] with w hw; exact hsec w hw)
    rcases hx0.eq_or_lt with rfl | hx_pos
    · have hdz := hslope_from_zero y hy hlt
      rw [sub_zero] at hdz
      have hy_pos : 0 < y := hlt
      have hmul := mul_le_mul_of_nonneg_right (hd_nonneg.trans hdz) hy_pos.le
      rw [zero_mul, div_mul_cancel₀ _ hy_pos.ne'] at hmul
      linarith
    · have hdx := hslope_from_zero x hx hx_pos
      have hsec := hconv.slope_mono_adjacent h0 hy hx_pos hlt
      have hyx : 0 < y - x := sub_pos.mpr hlt
      have hmul := mul_le_mul_of_nonneg_right ((hd_nonneg.trans hdx).trans hsec) hyx.le
      rw [zero_mul, div_mul_cancel₀ _ hyx.ne'] at hmul
      linarith

/-- A concave function on `D ⊆ Ici 0` with `0 ∈ D` and nonpositive right derivative at `0` is
antitone on `D`. -/
theorem antitoneOn_of_concaveOn_hasDerivWithinAt_zero {φ : ℝ → ℝ} {D : Set ℝ}
    (hconc : ConcaveOn ℝ D φ) (h0 : (0 : ℝ) ∈ D) (hD_sub : D ⊆ Set.Ici 0) {d : ℝ}
    (hd_deriv : HasDerivWithinAt φ d (Set.Ici 0) 0) (hd_nonpos : d ≤ 0) :
    AntitoneOn φ D := by
  have hmono := monotoneOn_of_convexOn_hasDerivWithinAt_zero hconc.neg h0 hD_sub
    hd_deriv.neg (neg_nonneg.mpr hd_nonpos)
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (hmono hx hy hxy)

/-- Construct a real Borel measure from a monotone right-continuous function `G : ℝ → ℝ`. -/
@[expose] noncomputable def measureOfCdf (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) : Measure ℝ :=
  ({ toFun := G, mono' := hmono, right_continuous' := hrc } : StieltjesFunction ℝ).measure

/-- Definitional expansion of `measureOfCdf`. -/
theorem measureOfCdf_def (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) :
    measureOfCdf G hmono hrc =
      ({ toFun := G, mono' := hmono, right_continuous' := hrc } : StieltjesFunction ℝ).measure :=
  rfl

/-- `measureOfCdf` yields a probability measure whenever `G` tends to `0` at `-∞` and `1` at `+∞`.
-/
theorem isProbabilityMeasure_measureOfCdf (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1)) :
    IsProbabilityMeasure (measureOfCdf G hmono hrc) := by
  let S : StieltjesFunction ℝ := { toFun := G, mono' := hmono, right_continuous' := hrc }
  change IsProbabilityMeasure S.measure
  constructor
  rw [S.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]

/-- The cumulative distribution function of `measureOfCdf G hmono hrc` equals `G` pointwise. -/
@[simp]
theorem cdf_measureOfCdf (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1)) (x : ℝ) :
    cdf (measureOfCdf G hmono hrc) x = G x := by
  let S : StieltjesFunction ℝ := { toFun := G, mono' := hmono, right_continuous' := hrc }
  change cdf S.measure x = S x
  rw [cdf_measure_stieltjesFunction S hbot htop]

/-- The survival function of `measureOfCdf G hmono hrc` equals `1 - G` pointwise. -/
@[simp]
theorem survivalFun_measureOfCdf (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1)) (x : ℝ) :
    survivalFun (measureOfCdf G hmono hrc) x = 1 - G x := by
  rw [survivalFun_def, cdf_measureOfCdf G hmono hrc hbot htop]

/-- If `G 0 = 0`, then `measureOfCdf G hmono hrc` gives zero mass to `(-∞, 0]`. -/
theorem measureOfCdf_Iic_zero (G : ℝ → ℝ) (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x)
    (hbot : Tendsto G atBot (𝓝 0)) (h0 : G 0 = 0) :
    measureOfCdf G hmono hrc (Set.Iic 0) = 0 := by
  let S : StieltjesFunction ℝ := { toFun := G, mono' := hmono, right_continuous' := hrc }
  change S.measure (Set.Iic 0) = 0
  rw [S.measure_Iic hbot 0]
  change ENNReal.ofReal (G 0 - 0) = 0
  rw [h0, sub_zero, ENNReal.ofReal_zero]

private theorem ofReal_le_of_forall_lt {M : ℝ} {X : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → t < M → ENNReal.ofReal t ≤ X) :
    ENNReal.ofReal M ≤ X := by
  rcases le_or_gt M 0 with hM0 | hM0
  · rw [ENNReal.ofReal_of_nonpos hM0]
    exact bot_le
  · by_contra! hlt
    have hX_top : X ≠ ⊤ := hlt.ne_top
    have hX_real : X.toReal < M := ENNReal.toReal_lt_of_lt_ofReal hlt
    set t : ℝ := max (M / 2) ((X.toReal + M) / 2)
    have ht0 : 0 < t := lt_max_of_lt_left (half_pos hM0)
    have htM : t < M := max_lt (half_lt_self hM0) (by linarith)
    have hXt : X.toReal < t := (by linarith : X.toReal < (X.toReal + M) / 2).trans_le
      (le_max_right _ _)
    have hle := h t ht0 htM
    rw [← ENNReal.ofReal_toReal hX_top, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    exact hle.not_gt hXt

/-- Density identification for `measureOfCdf`: if `G` is continuous with limits `0` and `1` at
`±∞`, and `g ≥ 0` vanishes outside `U = {x | 0 < G x ∧ G x < 1}`, is continuous on `U`, and
satisfies `HasDerivAt G (g x) x` on `U`, then `measureOfCdf G` equals
`volume.withDensity (ENNReal.ofReal ∘ g)`. -/
theorem measureOfCdf_eq_withDensity (G g : ℝ → ℝ) (hmono : Monotone G)
    (hcont : Continuous G) (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1))
    (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_zero : ∀ x ∉ {y : ℝ | 0 < G y ∧ G y < 1}, g x = 0)
    (hg_cont : ContinuousOn g {y : ℝ | 0 < G y ∧ G y < 1})
    (hg_deriv : ∀ x ∈ {y : ℝ | 0 < G y ∧ G y < 1}, HasDerivAt G (g x) x) :
    measureOfCdf G hmono (fun _ ↦ hcont.continuousAt.continuousWithinAt) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  let S : StieltjesFunction ℝ :=
    { toFun := G
      mono' := hmono
      right_continuous' := fun _ ↦ hcont.continuousAt.continuousWithinAt }
  change S.measure = volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure S.measure :=
    isProbabilityMeasure_measureOfCdf G hmono _ hbot htop
  set ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  set U : Set ℝ := {y : ℝ | 0 < G y ∧ G y < 1}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage hcont).inter (isOpen_Iio.preimage hcont)
  have hU_ord : U.OrdConnected := ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (hmono hz.1), (hmono hz.2).trans_lt hy.2⟩⟩
  have hIoc_eq : ∀ a b : ℝ, a ∈ U → b ∈ U → a ≤ b →
      ν (Set.Ioc a b) = ENNReal.ofReal (G b - G a) := by
    intro a b ha hb hab
    have hsub : Set.uIcc a b ⊆ U := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx ↦ hU_ord.out ha hb hx
    have hint : IntervalIntegrable g volume a b :=
      (hg_cont.mono hsub).intervalIntegrable
    have hftc : ∫ x in a..b, g x = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hg_deriv x (hsub hx)) hint
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_of_all _ hg_nn),
      ← intervalIntegral.integral_of_le hab, hftc]
  have hν_U_compl : ν Uᶜ = 0 := by
    rw [withDensity_apply _ hU_open.isClosed_compl.measurableSet]
    exact MeasureTheory.setLIntegral_eq_zero hU_open.isClosed_compl.measurableSet
      fun x hx ↦ by simp [hg_zero x hx]
  have hν_eq_inter : ∀ A : Set ℝ, ν A = ν (A ∩ U) := by
    intro A
    have hA_sub : A ⊆ (A ∩ U) ∪ Uᶜ := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr hxU
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    exact (measure_mono hA_sub).trans ((measure_union_le _ _).trans (by rw [hν_U_compl, add_zero]))
  have hG_range : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, G x = t := by
    intro t ht
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot.eventually (eventually_lt_nhds ht.1))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_nhds ht.2))
    have hab : a ≤ b := by
      by_contra hba
      have h1 := hmono (not_le.mp hba).le
      linarith [ha a le_rfl, hb b le_rfl]
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab hcont.continuousOn ⟨(ha a le_rfl).le, (hb b le_rfl).le⟩
    exact ⟨x, hx⟩
  have hν_Iic_U : ∀ y ∈ U, ν (Set.Iic y) = ENNReal.ofReal (G y) := by
    intro y hy
    rw [hν_eq_inter]
    let Q : Type := {q : ℚ // (q : ℝ) ∈ U ∧ (q : ℝ) < y}
    have hdir : Directed (· ⊆ ·) (fun q : Q ↦ Set.Ioc (q.1 : ℝ) y) := by
      intro q₁ q₂
      refine ⟨⟨min q₁.1 q₂.1, ?_⟩, ?_, ?_⟩
      · cases le_total q₁.1 q₂.1 with
        | inl h => simpa [min_eq_left h] using q₁.2
        | inr h => simpa [min_eq_right h] using q₂.2
      · exact Set.Ioc_subset_Ioc_left (by exact_mod_cast min_le_left q₁.1 q₂.1)
      · exact Set.Ioc_subset_Ioc_left (by exact_mod_cast min_le_right q₁.1 q₂.1)
    have hunion : Set.Iic y ∩ U = ⋃ q : Q, Set.Ioc (q.1 : ℝ) y := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun ⟨hxy, hxU⟩ ↦ ?_,
        fun ⟨q, hqx, hxy⟩ ↦ ⟨hxy, hU_ord.out q.2.1 hy ⟨hqx.le, hxy⟩⟩⟩
      have hne_left : (U ∩ Set.Iio x).Nonempty := by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        have hxδ : x - δ / 2 ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        exact ⟨x - δ / 2, hball hxδ, sub_lt_self x (half_pos hδ)⟩
      obtain ⟨w, hw⟩ := hne_left
      obtain ⟨q, hqw, hqx⟩ := exists_rat_btwn hw.2
      exact ⟨⟨q, hU_ord.out hw.1 hxU ⟨hqw.le, hqx.le⟩, hqx.trans_le hxy⟩, hqx, hxy⟩
    rw [hunion, hdir.measure_iUnion]
    refine le_antisymm ?_ (ofReal_le_of_forall_lt fun t _ htG ↦ ?_)
    · refine iSup_le fun q ↦ ?_
      rw [hIoc_eq _ y q.2.1 hy q.2.2.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [q.2.1.1])
    · set r : ℝ := G y - t
      have hr0 : 0 < r := sub_pos.mpr htG
      obtain ⟨a, ha_eq⟩ := hG_range (r / 2) ⟨by positivity, by linarith [hy.2]⟩
      have haU : a ∈ U := ⟨by linarith, by linarith [hy.2]⟩
      have hay : a < y := by
        by_contra hya
        have h1 := hmono (not_lt.mp hya)
        linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont) a
        (show G a < r by linarith)
      obtain ⟨q, hqa, hq_lt⟩ := exists_rat_btwn (show a < min y (a + δ) by
        exact lt_min hay (by linarith))
      have hqy : (q : ℝ) < y := hq_lt.trans_le (min_le_left _ _)
      have hqU : (q : ℝ) ∈ U := hU_ord.out haU hy ⟨hqa.le, hqy.le⟩
      have hq_lt_r : G (q : ℝ) < r := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqa)]
        linarith [hq_lt.trans_le (min_le_right y (a + δ))])
      refine le_trans (ENNReal.ofReal_le_ofReal (show t ≤ G y - G (q : ℝ) by linarith)) ?_
      rw [← hIoc_eq _ y hqU hy hqy.le]
      exact le_iSup (fun q' : Q ↦ ν (Set.Ioc (q'.1 : ℝ) y)) ⟨q, hqU, hqy⟩
  refine Measure.ext_of_Iic S.measure ν fun y ↦ ?_
  rw [S.measure_Iic hbot y]
  have hSy : (S y : ℝ) = G y := rfl
  rw [hSy, sub_zero]
  by_cases hyU : y ∈ U
  · exact (hν_Iic_U y hyU).symm
  · rw [hν_eq_inter]
    rcases (Set.Iic y ∩ U).eq_empty_or_nonempty with hemp | ⟨z, hzy, hzU⟩
    · rw [hemp, measure_empty]
      have hGy0 : G y = 0 := by
        have hnonneg : 0 ≤ G y := by
          refine le_of_tendsto_of_tendsto hbot tendsto_const_nhds ?_
          filter_upwards [eventually_le_atBot y] with u huy
          exact hmono huy
        by_contra hne
        have hpos : 0 < G y := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hge1 : 1 ≤ G y := by
          by_contra hlt
          exact hyU ⟨hpos, not_le.mp hlt⟩
        obtain ⟨x₀, hx₀⟩ := hG_range (1 / 2) ⟨by norm_num, by norm_num⟩
        have hx₀U : x₀ ∈ U := ⟨by linarith, by linarith⟩
        have hx₀y : x₀ ≤ y := by
          by_contra hyx
          have hyx' : y < x₀ := not_le.mp hyx
          have h1 := hmono hyx'.le
          linarith
        exact Set.notMem_empty x₀ (hemp ▸ ⟨hx₀y, hx₀U⟩)
      rw [hGy0, ENNReal.ofReal_zero]
    · have hGy1 : G y = 1 := by
        have hle1 : G y ≤ 1 := by
          refine le_of_tendsto_of_tendsto tendsto_const_nhds htop ?_
          filter_upwards [eventually_ge_atTop y] with u hyu
          exact hmono hyu
        by_contra hne
        exact hyU ⟨hzU.1.trans_le (hmono hzy), lt_of_le_of_ne hle1 hne⟩
      have hsub_U : Set.Iic y ∩ U = U := by
        refine Set.inter_eq_right.mpr fun u hu ↦ ?_
        by_contra hyu
        have h1 := hmono (not_le.mp hyu).le
        linarith [hu.2]
      rw [hsub_U, hGy1, ENNReal.ofReal_one]
      let P : Type := {p : ℚ × ℚ // (p.1 : ℝ) ∈ U ∧ (p.2 : ℝ) ∈ U ∧ p.1 ≤ p.2}
      have hdirP : Directed (· ⊆ ·) (fun p : P ↦ Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ)) := by
        intro p₁ p₂
        refine ⟨⟨(min p₁.1.1 p₂.1.1, max p₁.1.2 p₂.1.2), ?_, ?_, ?_⟩, ?_, ?_⟩
        · cases le_total p₁.1.1 p₂.1.1 with
          | inl h => simpa [min_eq_left h] using p₁.2.1
          | inr h => simpa [min_eq_right h] using p₂.2.1
        · cases le_total p₁.1.2 p₂.1.2 with
          | inl h => simpa [max_eq_right h] using p₂.2.2.1
          | inr h => simpa [max_eq_left h] using p₁.2.2.1
        · exact (min_le_left _ _).trans (p₁.2.2.2.trans (le_max_left _ _))
        · exact Set.Ioc_subset_Ioc (by exact_mod_cast min_le_left _ _)
            (by exact_mod_cast le_max_left _ _)
        · exact Set.Ioc_subset_Ioc (by exact_mod_cast min_le_right _ _)
            (by exact_mod_cast le_max_right _ _)
      have hunionP : U = ⋃ p : P, Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun hxU ↦ ?_, fun ⟨p, hqx, hxr⟩ ↦
          hU_ord.out p.2.1 p.2.2.1 ⟨hqx.le, hxr⟩⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        obtain ⟨q, hqx, hqx_lt⟩ := exists_rat_btwn (show x - δ < x by linarith)
        obtain ⟨r, hxr_gt, hxr⟩ := exists_rat_btwn (show x < x + δ by linarith)
        have hqU : (q : ℝ) ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        have hrU : (r : ℝ) ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        exact ⟨⟨(q, r), hqU, hrU, by exact_mod_cast (hqx_lt.trans hxr_gt).le⟩, hqx_lt, hxr_gt.le⟩
      rw [hunionP, hdirP.measure_iUnion, ← ENNReal.ofReal_one]
      refine (le_antisymm ?_ (ofReal_le_of_forall_lt fun t _ ht1 ↦ ?_)).symm
      · refine iSup_le fun p ↦ ?_
        rw [hIoc_eq _ _ p.2.1 p.2.2.1 (by exact_mod_cast p.2.2.2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [p.2.1.1, p.2.2.1.2])
      · set r : ℝ := 1 - t
        have hr0 : 0 < r := sub_pos.mpr ht1
        have hr1 : r < 1 := by linarith
        obtain ⟨a, ha_eq⟩ := hG_range (r / 4) ⟨by positivity, by linarith⟩
        obtain ⟨b, hb_eq⟩ := hG_range (1 - r / 4) ⟨by linarith, by linarith⟩
        have haU : a ∈ U := ⟨by linarith, by linarith⟩
        have hbU : b ∈ U := ⟨by linarith, by linarith⟩
        have hab : a < b := by
          by_contra hba
          have h1 := hmono (not_lt.mp hba)
          linarith
        obtain ⟨δa, hδa, hballa⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont) a
          (show G a < r / 2 by linarith)
        obtain ⟨δb, hδb, hballb⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hcont) b
          (show 1 - r / 2 < G b by linarith)
        obtain ⟨q, haq, haq_lt⟩ := exists_rat_btwn (show a < min b (a + δa) by
          exact lt_min hab (by linarith))
        have hqb : (q : ℝ) < b := haq_lt.trans_le (min_le_left _ _)
        obtain ⟨s, hqs, hsb⟩ := exists_rat_btwn (show max (q : ℝ) (b - δb) < b by
          exact max_lt hqb (by linarith))
        have hqU : (q : ℝ) ∈ U := hU_ord.out haU hbU ⟨haq.le, hqb.le⟩
        have hsU : (s : ℝ) ∈ U :=
          hU_ord.out hqU hbU ⟨(le_max_left _ _).trans hqs.le, hsb.le⟩
        have hqs_le : q ≤ s := by exact_mod_cast (le_max_left (q : ℝ) (b - δb)).trans hqs.le
        have hGq : G (q : ℝ) < r / 2 := hballa (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr haq)]
          linarith [haq_lt.trans_le (min_le_right b (a + δa))])
        have hGs : 1 - r / 2 < G (s : ℝ) := hballb (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)]
          linarith [le_max_right (q : ℝ) (b - δb)])
        refine le_trans
          (ENNReal.ofReal_le_ofReal (show t ≤ G (s : ℝ) - G (q : ℝ) by linarith)) ?_
        rw [← hIoc_eq _ _ hqU hsU (by exact_mod_cast hqs_le)]
        exact le_iSup (fun p : P ↦ ν (Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ))) ⟨(q, s), hqU, hsU, hqs_le⟩

end CalculusAndStieltjes

/-! ### Reference distributions and convex-transform characterizations -/

section ReferenceDistributions

/-- Standard exponential distribution $\mathcal{E}(x) = 1 - e^{-x}$ (`x ≥ 0`). -/
@[expose] noncomputable def stdExpMeasure : Measure ℝ := expMeasure 1

/-- Standard log-logistic distribution $\mathcal{L}(x) = x / (x + 1)$ (`x ≥ 0`). -/
@[expose] noncomputable def stdLogLogisticMeasure : Measure ℝ :=
  TauCeti.Probability.logLogisticMeasure 1 1

/-- Definitional expansion of `stdExpMeasure`. -/
theorem stdExpMeasure_def : stdExpMeasure = expMeasure 1 := rfl

/-- Definitional expansion of `stdLogLogisticMeasure`. -/
theorem stdLogLogisticMeasure_def :
    stdLogLogisticMeasure = TauCeti.Probability.logLogisticMeasure 1 1 := rfl

/-- `stdExpMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStdExpMeasure : IsProbabilityMeasure stdExpMeasure :=
  isProbabilityMeasure_expMeasure one_pos

/-- `stdLogLogisticMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStdLogLogisticMeasure :
    IsProbabilityMeasure stdLogLogisticMeasure :=
  TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure one_pos one_pos

/-- CDF of `stdExpMeasure` on `[0, ∞)`. -/
@[simp]
theorem cdf_stdExpMeasure_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cdf stdExpMeasure x = 1 - Real.exp (-x) := by
  rw [stdExpMeasure_def, cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul]

/-- CDF of `stdExpMeasure` on `(-∞, 0]`. -/
@[simp]
theorem cdf_stdExpMeasure_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    cdf stdExpMeasure x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · rw [stdExpMeasure_def, cdf_expMeasure_eq one_pos, ite_eq_right (not_le.mpr hlt)]

/-- Positivity of `survivalFun stdExpMeasure` everywhere on `ℝ`. -/
theorem survivalFun_stdExpMeasure_pos (x : ℝ) : 0 < survivalFun stdExpMeasure x :=
  survivalFun_expMeasure_pos one_pos x

/-- Survival function of `stdExpMeasure` on `[0, ∞)`. -/
@[simp]
theorem survivalFun_stdExpMeasure_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    survivalFun stdExpMeasure x = Real.exp (-x) := by
  rw [survivalFun_def, cdf_stdExpMeasure_of_nonneg hx, sub_sub_cancel]

/-- Quantile of `stdExpMeasure` on `(0, 1)`. -/
theorem quantile_stdExpMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdExpMeasure.quantile u = -Real.log (1 - u) := by
  rw [stdExpMeasure_def, TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]

/-- CDF of `stdLogLogisticMeasure` on `[0, ∞)`. -/
@[simp]
theorem cdf_stdLogLogisticMeasure_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cdf stdLogLogisticMeasure x = x / (x + 1) := by
  rw [stdLogLogisticMeasure_def, TauCeti.Probability.cdf_logLogisticMeasure_eq one_pos one_pos]
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right hpos.not_ge, div_one, Real.rpow_neg_one]
    field_simp

/-- CDF of `stdLogLogisticMeasure` on `(-∞, 0]`. -/
@[simp]
theorem cdf_stdLogLogisticMeasure_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    cdf stdLogLogisticMeasure x = 0 := by
  rw [stdLogLogisticMeasure_def, TauCeti.Probability.cdf_logLogisticMeasure_eq one_pos one_pos,
    ite_eq_left hx]

/-- Positivity of `survivalFun stdLogLogisticMeasure` everywhere on `ℝ`. -/
theorem survivalFun_stdLogLogisticMeasure_pos (x : ℝ) :
    0 < survivalFun stdLogLogisticMeasure x :=
  survivalFun_logLogisticMeasure_pos one_pos one_pos x

/-- Odds function of `stdLogLogisticMeasure` on `[0, ∞)`. -/
theorem oddsFun_stdLogLogisticMeasure {x : ℝ} (hx : 0 ≤ x) :
    oddsFun stdLogLogisticMeasure x = x := by
  rw [stdLogLogisticMeasure_def, oddsFun_logLogisticMeasure one_pos one_pos hx, div_one,
    Real.rpow_one]

/-- Quantile of `stdLogLogisticMeasure` on `(0, 1)`. -/
theorem quantile_stdLogLogisticMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdLogLogisticMeasure.quantile u = u / (1 - u) := by
  rw [stdLogLogisticMeasure_def, TauCeti.Probability.quantile_logLogisticMeasure one_pos one_pos hu]
  simp

private theorem openCdfDomain_stdLogLogisticMeasure :
    {y : ℝ | 0 < cdf stdLogLogisticMeasure y ∧ cdf stdLogLogisticMeasure y < 1} = Set.Ioi 0 := by
  ext y
  rcases le_or_gt y 0 with hy | hy
  · simp [cdf_stdLogLogisticMeasure_of_nonpos hy, not_lt.mpr hy]
  · rw [Set.mem_ofPred_eq, cdf_stdLogLogisticMeasure_of_nonneg hy.le]
    refine ⟨fun _ ↦ hy, fun hy0 ↦ ⟨div_pos hy0 (by positivity), ?_⟩⟩
    rw [div_lt_one (by positivity)]
    linarith

private theorem openCdfDomain_subset_posSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1} ⊆ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} := by
  intro x hx
  have hx0 : 0 ≤ x := by
    by_contra hlt
    have hle : cdf μ x ≤ 0 := by
      have hsub : Set.Iic x ⊆ Set.Iio 0 := fun y hy ↦ hy.trans_lt (not_le.mp hlt)
      rw [cdf_eq_real, measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
    exact hx.1.not_ge hle
  exact ⟨hx0, by rw [survivalFun_def]; exact sub_pos.mpr hx.2⟩

private theorem exists_zero_cutoff_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ (∀ x ≤ x₀, cdf μ x = 0) ∧ (∀ x > x₀, 0 < cdf μ x) := by
  have hnoatom : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  set S : Set ℝ := {x : ℝ | cdf μ x = 0}
  have hS_ne : S.Nonempty := ⟨0, hcdf0⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds zero_lt_one))
    refine ⟨M, fun x hx ↦ ?_⟩
    by_contra hMx
    have h1 : 0 < cdf μ x := (hM M le_rfl).trans_le (monotone_cdf μ (not_le.mp hMx).le)
    have h2 : cdf μ x = 0 := hx
    linarith
  refine ⟨sSup S, le_csSup hS_bdd hcdf0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hclosed : IsClosed S := isClosed_singleton.preimage hcont
    have hx₀ : sSup S ∈ S := hclosed.csSup_mem hS_ne hS_bdd
    have hx₀_eq : cdf μ (sSup S) = 0 := hx₀
    exact le_antisymm (hx₀_eq ▸ monotone_cdf μ hx) (cdf_nonneg μ x)
  · by_contra hle
    have hxS : x ∈ S := le_antisymm (not_lt.mp hle) (cdf_nonneg μ x)
    exact hx.not_ge (le_csSup hS_bdd hxS)

private theorem concaveOn_of_strictMono_inv_convexOn {s t : Set ℝ} (hs : Convex ℝ s)
    (ht : Convex ℝ t) {f g : ℝ → ℝ} (hf_maps : Set.MapsTo f s t) (hg_maps : Set.MapsTo g t s)
    (hf_mono : MonotoneOn f s) (hg_mono : MonotoneOn g t)
    (hfg : ∀ y ∈ t, f (g y) = y) (hgf : ∀ x ∈ s, g (f x) = x) :
    ConcaveOn ℝ s f ↔ ConvexOn ℝ t g := by
  constructor
  · intro hconc
    refine ⟨ht, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have hx₁ : g y₁ ∈ s := hg_maps hy₁
    have hx₂ : g y₂ ∈ s := hg_maps hy₂
    have hcomb : a • g y₁ + b • g y₂ ∈ s := hs hx₁ hx₂ ha hb hab
    have hf_ineq := hconc.2 hx₁ hx₂ ha hb hab
    rw [hfg y₁ hy₁, hfg y₂ hy₂] at hf_ineq
    have hg_ineq := hg_mono (ht hy₁ hy₂ ha hb hab) (hf_maps hcomb) hf_ineq
    rwa [hgf _ hcomb] at hg_ineq
  · intro hconv
    refine ⟨hs, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hy₁ : f x₁ ∈ t := hf_maps hx₁
    have hy₂ : f x₂ ∈ t := hf_maps hx₂
    have hcomb : a • f x₁ + b • f x₂ ∈ t := ht hy₁ hy₂ ha hb hab
    have hg_ineq := hconv.2 hy₁ hy₂ ha hb hab
    rw [hgf x₁ hx₁, hgf x₂ hx₂] at hg_ineq
    have hf_ineq := hf_mono (hg_maps hcomb) (hs hx₁ hx₂ ha hb hab) hg_ineq
    rwa [hfg _ hcomb] at hf_ineq

/-- Characterization `F ∈ IHR ↔ F ≤_c E` via the standard exponential law `stdExpMeasure`. -/
theorem isIFR_iff_convexTransformLe_stdExp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) :
    IsIFR μ ↔ ConvexTransformLe μ stdExpMeasure := by
  rw [isIFR_iff_convexOn_cumHazardFun,
    convexTransformLe_iff_convexOn_comp (fun _ hu ↦ quantile_stdExpMeasure hu),
    openSupportIoo_def]
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set U : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hU_sub : U ⊆ D := openCdfDomain_subset_posSurvival h0
  have heq : (fun u : ℝ ↦ -Real.log (1 - u)) ∘ cdf μ = cumHazardFun μ := funext fun x ↦ by
    simp only [Function.comp_apply, cumHazardFun_def, survivalFun_def]
  rw [heq]
  constructor
  · intro hconv
    exact hconv.subset hU_sub (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ)
  · intro hconvU
    obtain ⟨x₀, _, hle_zero, hgt_pos⟩ := exists_zero_cutoff_of_continuous_cdf h0 hcont
    have hcont_Λ : ContinuousOn (cumHazardFun μ) D := fun x hx ↦ by
      have heqΛ : cumHazardFun μ = fun t ↦ -Real.log (survivalFun μ t) :=
        funext (cumHazardFun_def μ)
      rw [heqΛ]
      have hS : ContinuousAt (fun t ↦ survivalFun μ t) x := by
        have hS_eq : (fun t ↦ survivalFun μ t) = fun t ↦ 1 - cdf μ t :=
          funext (survivalFun_def μ)
        rw [hS_eq]
        exact continuousAt_const.sub hcont.continuousAt
      exact (hS.log hx.2.ne').neg.continuousWithinAt
    have hnn_Λ : ∀ x ∈ D, 0 ≤ cumHazardFun μ x := fun x hx ↦ by
      rw [cumHazardFun_def, neg_nonneg]
      exact Real.log_nonpos (survivalFun_nonneg μ x) (survivalFun_le_one μ x)
    have hzero_Λ : ∀ x ∈ D, x ≤ x₀ → cumHazardFun μ x = 0 := fun x _ hx ↦ by
      rw [cumHazardFun_def, survivalFun_def, hle_zero x hx, sub_zero, Real.log_one, neg_zero]
    have hDU : D ∩ Set.Ioi x₀ = U := by
      ext x
      simp only [D, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, survivalFun_def, sub_pos]
      refine ⟨fun ⟨⟨_, hS⟩, hx⟩ ↦ ⟨hgt_pos x hx, hS⟩, fun ⟨hpos, hlt⟩ ↦ ?_⟩
      refine ⟨⟨(openCdfDomain_subset_posSurvival h0 ⟨hpos, hlt⟩).1, hlt⟩, ?_⟩
      by_contra hle
      linarith [hle_zero x (not_lt.mp hle)]
    exact convexOn_Ici_of_eq_zero_of_convexOn_Ioi hD hcont_Λ hnn_Λ hzero_Λ (hDU ▸ hconvU)

/-- Characterization `F ∈ IOR ↔ F ≤_c L` via the standard log-logistic law
`stdLogLogisticMeasure`. -/
theorem isIOR_iff_convexTransformLe_stdLogLogistic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) :
    IsIOR μ ↔ ConvexTransformLe μ stdLogLogisticMeasure := by
  rw [isIOR_iff,
    convexTransformLe_iff_convexOn_comp (fun _ hu ↦ quantile_stdLogLogisticMeasure hu),
    openSupportIoo_def]
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set U : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hU_sub : U ⊆ D := openCdfDomain_subset_posSurvival h0
  have heq : (fun u : ℝ ↦ u / (1 - u)) ∘ cdf μ = oddsFun μ := funext fun x ↦ by
    simp only [Function.comp_apply, oddsFun_apply, survivalFun_def]
  rw [heq]
  constructor
  · intro hconv
    exact hconv.subset hU_sub (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ)
  · intro hconvU
    obtain ⟨x₀, _, hle_zero, hgt_pos⟩ := exists_zero_cutoff_of_continuous_cdf h0 hcont
    have hcont_O : ContinuousOn (oddsFun μ) D := fun x hx ↦ by
      have heqO : oddsFun μ = fun t ↦ cdf μ t / survivalFun μ t := funext (oddsFun_apply μ)
      rw [heqO]
      have hS : ContinuousAt (fun t ↦ survivalFun μ t) x := by
        have hS_eq : (fun t ↦ survivalFun μ t) = fun t ↦ 1 - cdf μ t :=
          funext (survivalFun_def μ)
        rw [hS_eq]
        exact continuousAt_const.sub hcont.continuousAt
      exact (hcont.continuousAt.div hS hx.2.ne').continuousWithinAt
    have hnn_O : ∀ x ∈ D, 0 ≤ oddsFun μ x := fun x _ ↦ oddsFun_nonneg μ x
    have hzero_O : ∀ x ∈ D, x ≤ x₀ → oddsFun μ x = 0 := fun x _ hx ↦ by
      rw [oddsFun_apply, hle_zero x hx, zero_div]
    have hDU : D ∩ Set.Ioi x₀ = U := by
      ext x
      simp only [D, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, survivalFun_def, sub_pos]
      refine ⟨fun ⟨⟨_, hS⟩, hx⟩ ↦ ⟨hgt_pos x hx, hS⟩, fun ⟨hpos, hlt⟩ ↦ ?_⟩
      refine ⟨⟨(openCdfDomain_subset_posSurvival h0 ⟨hpos, hlt⟩).1, hlt⟩, ?_⟩
      by_contra hle
      linarith [hle_zero x (not_lt.mp hle)]
    exact convexOn_Ici_of_eq_zero_of_convexOn_Ioi hD hcont_O hnn_O hzero_O (hDU ▸ hconvU)

private theorem forall_survivalFun_pos_of_convexOn_Ioi {μ : Measure ℝ}
    {f g : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) g)
    (hmaps_g : Set.MapsTo g (Set.Ioi 0) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    (hmono_g : MonotoneOn g (Set.Ioi 0))
    (hfg : ∀ y ∈ Set.Ioi (0 : ℝ), f (g y) = y) :
    ∀ t : ℝ, 0 < survivalFun μ t := by
  intro t
  by_contra! hle
  have hSt0 : survivalFun μ t = 0 := le_antisymm hle (survivalFun_nonneg μ t)
  have hct1 : cdf μ t = 1 := by rw [survivalFun_def] at hSt0; linarith
  have hg_lt_t : ∀ y ∈ Set.Ioi (0 : ℝ), g y < t := by
    intro y hy
    by_contra! hty
    have h1 : 1 ≤ cdf μ (g y) := hct1 ▸ monotone_cdf μ hty
    exact (hmaps_g hy).2.not_ge h1
  have hg12_ne : g 1 ≠ g 2 := by
    intro heq
    have h12 : (1 : ℝ) = 2 := by
      calc (1 : ℝ) = f (g 1) := (hfg 1 one_pos).symm
        _ = f (g 2) := by rw [heq]
        _ = 2 := hfg 2 two_pos
    norm_num at h12
  have hg12_lt : g 1 < g 2 :=
    lt_of_le_of_ne (hmono_g one_pos two_pos one_le_two) hg12_ne
  set δ : ℝ := g 2 - g 1
  have hδ : 0 < δ := sub_pos.mpr hg12_lt
  set z : ℝ := 2 + (t - g 2 + 1) / δ
  have htg2 : 0 < t - g 2 := sub_pos.mpr (hg_lt_t 2 two_pos)
  have hpos_div : 0 < (t - g 2 + 1) / δ := div_pos (by linarith) hδ
  have hz2 : 2 < z := by simp only [z]; linarith
  have hz_mem : z ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hslope := hconv.slope_mono_adjacent one_pos hz_mem one_lt_two hz2
  have hgz_lt : g z < t := hg_lt_t z hz_mem
  have h1 : (g 2 - g 1) / (2 - 1) = δ := by norm_num [δ]
  have hz2_ne : z - 2 ≠ 0 := (sub_pos.mpr hz2).ne'
  have h2 : (z - 2) * δ = t - g 2 + 1 := by
    simp only [z]
    field_simp
    ring
  rw [h1, le_div_iff₀ (sub_pos.mpr hz2)] at hslope
  have h3 : g z - g 2 ≤ t - g 2 := sub_le_sub_right hgz_lt.le (g 2)
  linarith

/-- Characterization `F ∈ DHR ↔ E ≤_c F` via the standard exponential law `stdExpMeasure`
for laws supported on `[0, ∞)` with positive CDF on `(0, ∞)`. -/
theorem isDFR_iff_stdExp_convexTransformLe {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (hpos : ∀ x : ℝ, 0 < x → 0 < cdf μ x)
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}) :
    IsDFR μ ↔ ConvexTransformLe stdExpMeasure μ := by
  have hnoatom : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  have hS0 : 0 < survivalFun μ 0 := by rw [survivalFun_def, hcdf0]; norm_num
  rw [isDFR_iff_concaveOn_cumHazardFun hS0, convexTransformLe_iff, openSupportIoo_def]
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set U : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hD_sub : D ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have hU_sub : U ⊆ D := openCdfDomain_subset_posSurvival h0
  have hDU : D ∩ Set.Ioi 0 = U := by
    ext x
    simp only [D, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, survivalFun_def, sub_pos]
    exact ⟨fun ⟨⟨_, hS⟩, hx⟩ ↦ ⟨hpos x hx, hS⟩,
      fun ⟨hp, hlt⟩ ↦ ⟨⟨(openCdfDomain_subset_posSurvival h0 ⟨hp, hlt⟩).1, hlt⟩,
        lt_of_le_of_ne (openCdfDomain_subset_posSurvival h0 ⟨hp, hlt⟩).1
          (fun h ↦ by rw [← h, hcdf0] at hp; exact lt_irrefl 0 hp)⟩⟩
  have hdomE : {y : ℝ | 0 < cdf stdExpMeasure y ∧ cdf stdExpMeasure y < 1} = Set.Ioi 0 := by
    ext y
    rcases le_or_gt y 0 with hy | hy
    · simp [cdf_stdExpMeasure_of_nonpos hy, not_lt.mpr hy]
    · rw [Set.mem_ofPred_eq, cdf_stdExpMeasure_of_nonneg hy.le]
      refine ⟨fun _ ↦ hy, fun hy0 ↦
        ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-y)]⟩⟩
  rw [hdomE]
  have hmaps_f : Set.MapsTo (cumHazardFun μ) U (Set.Ioi 0) := fun x hx ↦ by
    rw [Set.mem_Ioi, cumHazardFun_def, survivalFun_def, neg_pos]
    exact Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
  have hmaps_g : Set.MapsTo (fun y ↦ μ.quantile (cdf stdExpMeasure y)) (Set.Ioi 0) U := by
    intro y (hy : 0 < y)
    have hu : cdf stdExpMeasure y ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdExpMeasure_of_nonneg hy.le]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-y)]⟩
    change 0 < cdf μ (μ.quantile (cdf stdExpMeasure y)) ∧
      cdf μ (μ.quantile (cdf stdExpMeasure y)) < 1
    rwa [Measure.cdf_quantile μ hcont hu.1 hu.2]
  have hmono_f : MonotoneOn (cumHazardFun μ) U := fun x hx y hy hxy ↦
    monotoneOn_cumHazardFun μ (hU_sub hx).2 (hU_sub hy).2 hxy
  have hmono_g : MonotoneOn (fun y ↦ μ.quantile (cdf stdExpMeasure y)) (Set.Ioi 0) := by
    intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) hy
    have hu₁ : cdf stdExpMeasure y₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdExpMeasure_of_nonneg hy₁.le]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-y₁)]⟩
    have hu₂ : cdf stdExpMeasure y₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdExpMeasure_of_nonneg hy₂.le]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-y₂)]⟩
    exact Measure.monotoneOn_quantile μ hu₁ hu₂ (monotone_cdf stdExpMeasure hy)
  have hfg : ∀ y ∈ Set.Ioi (0 : ℝ), cumHazardFun μ (μ.quantile (cdf stdExpMeasure y)) = y := by
    intro y (hy : 0 < y)
    have hu : cdf stdExpMeasure y ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdExpMeasure_of_nonneg hy.le]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-y)]⟩
    rw [cumHazardFun_def, survivalFun_def, Measure.cdf_quantile μ hcont hu.1 hu.2,
      cdf_stdExpMeasure_of_nonneg hy.le, sub_sub_cancel, Real.log_exp, neg_neg]
  have hgf : ∀ x ∈ U, μ.quantile (cdf stdExpMeasure (cumHazardFun μ x)) = x := by
    intro x hx
    have hy : 0 < cumHazardFun μ x := hmaps_f hx
    rw [cdf_stdExpMeasure_of_nonneg hy.le, cumHazardFun_def, survivalFun_def, neg_neg,
      Real.exp_log (sub_pos.mpr hx.2), sub_sub_cancel]
    exact Measure.quantile_cdf μ hstrict hx
  have hinv := concaveOn_of_strictMono_inv_convexOn
    (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ) (convex_Ioi 0)
    hmaps_f hmaps_g hmono_f hmono_g hfg hgf
  constructor
  · rintro ⟨hS_pos, hconc⟩
    have hIci_sub : U ⊆ Set.Ici 0 := fun _ hx ↦ (hU_sub hx).1
    exact hinv.mp
      (hconc.subset hIci_sub (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ))
  · intro hconv
    have hS_pos : ∀ t ≥ 0, 0 < survivalFun μ t := fun t _ ↦
      forall_survivalFun_pos_of_convexOn_Ioi hconv hmaps_g hmono_g hfg t
    have hD_eq : D = Set.Ici 0 := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hS_pos x hx⟩⟩
    have hconcU : ConcaveOn ℝ U (cumHazardFun μ) := hinv.mpr hconv
    have hcont_Λ : ContinuousOn (cumHazardFun μ) D := fun x hx ↦ by
      have heqΛ : cumHazardFun μ = fun t ↦ -Real.log (survivalFun μ t) :=
        funext (cumHazardFun_def μ)
      rw [heqΛ]
      have hS : ContinuousAt (fun t ↦ survivalFun μ t) x := by
        have hS_eq : (fun t ↦ survivalFun μ t) = fun t ↦ 1 - cdf μ t :=
          funext (survivalFun_def μ)
        rw [hS_eq]
        exact continuousAt_const.sub hcont.continuousAt
      exact (hS.log hx.2.ne').neg.continuousWithinAt
    have hzero_Λ : (0 : ℝ) ∈ D → cumHazardFun μ 0 = 0 := fun _ ↦ by
      rw [cumHazardFun_def, survivalFun_def, hcdf0, sub_zero, Real.log_one, neg_zero]
    exact ⟨hS_pos, hD_eq ▸ concaveOn_Ici_zero_of_concaveOn_Ioi hD hD_sub hcont_Λ hzero_Λ
      (hDU ▸ hconcU)⟩

/-- Characterization `F ∈ DOR ↔ L ≤_c F` via the standard log-logistic law
`stdLogLogisticMeasure` for laws supported on `[0, ∞)` with positive CDF on `(0, ∞)`. -/
theorem isDOR_iff_stdLogLogistic_convexTransformLe {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (hpos : ∀ x : ℝ, 0 < x → 0 < cdf μ x)
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}) :
    IsDOR μ ↔ ConvexTransformLe stdLogLogisticMeasure μ := by
  rw [isDOR_iff, convexTransformLe_iff, openSupportIoo_def]
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set U : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hD_sub : D ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have hU_sub : U ⊆ D := openCdfDomain_subset_posSurvival h0
  have hnoatom : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  have hDU : D ∩ Set.Ioi 0 = U := by
    ext x
    simp only [D, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, survivalFun_def, sub_pos]
    exact ⟨fun ⟨⟨_, hS⟩, hx⟩ ↦ ⟨hpos x hx, hS⟩,
      fun ⟨hp, hlt⟩ ↦ ⟨⟨(openCdfDomain_subset_posSurvival h0 ⟨hp, hlt⟩).1, hlt⟩,
        lt_of_le_of_ne (openCdfDomain_subset_posSurvival h0 ⟨hp, hlt⟩).1
          (fun h ↦ by rw [← h, hcdf0] at hp; exact lt_irrefl 0 hp)⟩⟩
  rw [openCdfDomain_stdLogLogisticMeasure]
  have hmaps_f : Set.MapsTo (oddsFun μ) U (Set.Ioi 0) := fun x hx ↦ by
    rw [Set.mem_Ioi, oddsFun_apply, survivalFun_def]
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  have hmaps_g : Set.MapsTo (fun y ↦ μ.quantile (cdf stdLogLogisticMeasure y)) (Set.Ioi 0) U := by
    intro y (hy : 0 < y)
    have hu : cdf stdLogLogisticMeasure y ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdLogLogisticMeasure_of_nonneg hy.le]
      exact ⟨div_pos hy (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    change 0 < cdf μ (μ.quantile (cdf stdLogLogisticMeasure y)) ∧
      cdf μ (μ.quantile (cdf stdLogLogisticMeasure y)) < 1
    rwa [Measure.cdf_quantile μ hcont hu.1 hu.2]
  have hmono_f : MonotoneOn (oddsFun μ) U := fun x hx y hy hxy ↦
    monotoneOn_oddsFun μ (hU_sub hx).2 (hU_sub hy).2 hxy
  have hmono_g : MonotoneOn (fun y ↦ μ.quantile (cdf stdLogLogisticMeasure y)) (Set.Ioi 0) := by
    intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) hy
    have hu₁ : cdf stdLogLogisticMeasure y₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdLogLogisticMeasure_of_nonneg hy₁.le]
      exact ⟨div_pos hy₁ (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hu₂ : cdf stdLogLogisticMeasure y₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdLogLogisticMeasure_of_nonneg hy₂.le]
      exact ⟨div_pos hy₂ (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    exact Measure.monotoneOn_quantile μ hu₁ hu₂ (monotone_cdf stdLogLogisticMeasure hy)
  have hfg : ∀ y ∈ Set.Ioi (0 : ℝ),
      oddsFun μ (μ.quantile (cdf stdLogLogisticMeasure y)) = y := by
    intro y (hy : 0 < y)
    have hu : cdf stdLogLogisticMeasure y ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_stdLogLogisticMeasure_of_nonneg hy.le]
      exact ⟨div_pos hy (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    rw [oddsFun_apply, survivalFun_def, Measure.cdf_quantile μ hcont hu.1 hu.2,
      cdf_stdLogLogisticMeasure_of_nonneg hy.le]
    field_simp
    ring
  have hgf : ∀ x ∈ U, μ.quantile (cdf stdLogLogisticMeasure (oddsFun μ x)) = x := by
    intro x hx
    have hy : 0 < oddsFun μ x := hmaps_f hx
    rw [cdf_stdLogLogisticMeasure_of_nonneg hy.le, oddsFun_apply, survivalFun_def]
    have h1F : 0 < 1 - cdf μ x := sub_pos.mpr hx.2
    have hfrac : (cdf μ x / (1 - cdf μ x)) / (cdf μ x / (1 - cdf μ x) + 1) = cdf μ x := by
      field_simp
      ring
    rw [hfrac]
    exact Measure.quantile_cdf μ hstrict hx
  have hinv := concaveOn_of_strictMono_inv_convexOn
    (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ) (convex_Ioi 0)
    hmaps_f hmaps_g hmono_f hmono_g hfg hgf
  rw [← hinv]
  constructor
  · intro hconc
    exact hconc.subset hU_sub (by simpa only [openSupportIoo_def] using convex_openSupportIoo μ)
  · intro hconcU
    have hcont_O : ContinuousOn (oddsFun μ) D := fun x hx ↦ by
      have heqO : oddsFun μ = fun t ↦ cdf μ t / survivalFun μ t := funext (oddsFun_apply μ)
      rw [heqO]
      have hS : ContinuousAt (fun t ↦ survivalFun μ t) x := by
        have hS_eq : (fun t ↦ survivalFun μ t) = fun t ↦ 1 - cdf μ t :=
          funext (survivalFun_def μ)
        rw [hS_eq]
        exact continuousAt_const.sub hcont.continuousAt
      exact (hcont.continuousAt.div hS hx.2.ne').continuousWithinAt
    have hzero_O : (0 : ℝ) ∈ D → oddsFun μ 0 = 0 := fun _ ↦ by
      rw [oddsFun_apply, hcdf0, zero_div]
    exact concaveOn_Ici_zero_of_concaveOn_Ioi hD hD_sub hcont_O hzero_O (hDU ▸ hconcU)

/-- Shaked--Shanthikumar Theorem 3.B.13(a): if `DispersiveLe μ ν`, `cdf μ 0 = 0`,
`0 < cdf μ x` on `(0, ∞)`, and `cdf ν 0 = 0`, then `StochOrderLe μ ν`. -/
theorem stochOrderLe_of_dispersiveLe_of_cdf_zero {μ ν : Measure ℝ}
    (hdisp : DispersiveLe μ ν)
    (hμ0 : cdf μ 0 = 0) (hν0 : cdf ν 0 = 0)
    (hμ_pos : ∀ x : ℝ, 0 < x → 0 < cdf μ x) :
    StochOrderLe μ ν := by
  rw [stochOrderLe_iff_quantile_le]
  intro p hp0 hp1
  have hlim_μ : Tendsto μ.quantile (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcdf_pos : 0 < cdf μ (ε / 2) := hμ_pos (ε / 2) (by positivity)
    refine ⟨min 1 (cdf μ (ε / 2)), lt_min one_pos hcdf_pos, fun q hq0 hq_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hq0] at hq_dist
    have hq_pos : 0 < q := hq0
    have hq_le : μ.quantile q ≤ ε / 2 :=
      (Measure.quantile_le_iff μ hq_pos (hq_dist.trans_le (min_le_left _ _))).mpr
        (hq_dist.trans_le (min_le_right _ _)).le
    have hq_ge : 0 ≤ μ.quantile q := by
      by_contra hlt
      have h1 : q ≤ cdf μ 0 := (Measure.quantile_le_iff μ hq_pos
        (hq_dist.trans_le (min_le_left _ _))).mp (not_le.mp hlt).le
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_ge]
    linarith
  have hlim_sub : Tendsto (fun q : ℝ ↦ μ.quantile p - μ.quantile q) (𝓝[>] 0)
      (𝓝 (μ.quantile p - 0)) :=
    tendsto_const_nhds.sub hlim_μ
  have hev : ∀ᶠ q in 𝓝[>] 0, μ.quantile p - μ.quantile q ≤ ν.quantile p := by
    filter_upwards [Ioo_mem_nhdsGT hp0] with q hq
    have hq_lt1 : q < 1 := hq.2.trans hp1
    have hν_nonneg : 0 ≤ ν.quantile q := by
      by_contra hlt
      have h1 : q ≤ cdf ν 0 := (Measure.quantile_le_iff ν hq.1 hq_lt1).mp (not_le.mp hlt).le
      linarith [hq.1]
    have hd := dispersiveLe_iff.mp hdisp hq.1 hq.2 hp1
    linarith
  have hle := le_of_tendsto hlim_sub hev
  simpa using hle

/-- Standard logistic cumulative distribution function $F(x) = (1 + e^{-x})^{-1}$ on `ℝ`. -/
@[expose] noncomputable def stdLogisticCdf (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Definitional expansion of `stdLogisticCdf`. -/
theorem stdLogisticCdf_def (x : ℝ) : stdLogisticCdf x = (1 + Real.exp (-x))⁻¹ := rfl

private theorem monotone_stdLogisticCdf : Monotone stdLogisticCdf := fun _ _ hxy ↦
  inv_anti₀ (add_pos one_pos (Real.exp_pos _)) (by gcongr)

private theorem continuous_stdLogisticCdf : Continuous stdLogisticCdf :=
  (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    fun x ↦ (add_pos one_pos (Real.exp_pos (-x))).ne'

private theorem tendsto_stdLogisticCdf_atBot : Tendsto stdLogisticCdf atBot (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

private theorem tendsto_stdLogisticCdf_atTop : Tendsto stdLogisticCdf atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [show stdLogisticCdf = fun x ↦ (1 + Real.exp (-x))⁻¹ from rfl]
  simpa using hden.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- Standard logistic probability measure on `ℝ` with CDF $F(x) = (1 + e^{-x})^{-1}$. -/
noncomputable def stdLogisticMeasure : Measure ℝ :=
  measureOfCdf stdLogisticCdf monotone_stdLogisticCdf
    fun _ ↦ continuous_stdLogisticCdf.continuousAt.continuousWithinAt

/-- `stdLogisticMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStdLogisticMeasure : IsProbabilityMeasure stdLogisticMeasure :=
  isProbabilityMeasure_measureOfCdf stdLogisticCdf monotone_stdLogisticCdf _
    tendsto_stdLogisticCdf_atBot tendsto_stdLogisticCdf_atTop

/-- CDF of `stdLogisticMeasure` everywhere on `ℝ`. -/
@[simp]
theorem cdf_stdLogisticMeasure (x : ℝ) : cdf stdLogisticMeasure x = (1 + Real.exp (-x))⁻¹ :=
  cdf_measureOfCdf stdLogisticCdf monotone_stdLogisticCdf _
    tendsto_stdLogisticCdf_atBot tendsto_stdLogisticCdf_atTop x

/-- Survival function of `stdLogisticMeasure` everywhere on `ℝ`. -/
@[simp]
theorem survivalFun_stdLogisticMeasure (x : ℝ) :
    survivalFun stdLogisticMeasure x = Real.exp (-x) / (1 + Real.exp (-x)) := by
  have hpos : (0 : ℝ) < 1 + Real.exp (-x) := add_pos one_pos (Real.exp_pos (-x))
  rw [survivalFun_def, cdf_stdLogisticMeasure]; field_simp; ring

/-- Odds function of `stdLogisticMeasure`: $\Lambda(x) = e^x$ everywhere on `ℝ`. -/
theorem oddsFun_stdLogisticMeasure (x : ℝ) : oddsFun stdLogisticMeasure x = Real.exp x := by
  have hpos1 : (0 : ℝ) < 1 + Real.exp (-x) := add_pos one_pos (Real.exp_pos (-x))
  have hpos2 : (0 : ℝ) < Real.exp (-x) := Real.exp_pos (-x)
  rw [oddsFun_apply, cdf_stdLogisticMeasure, survivalFun_stdLogisticMeasure]
  rw [show (1 + Real.exp (-x))⁻¹ / (Real.exp (-x) / (1 + Real.exp (-x))) = (Real.exp (-x))⁻¹
    from by field_simp, ← Real.exp_neg, neg_neg]

/-- The strict-odds domain of `stdLogisticMeasure` is all of `ℝ`. -/
@[simp]
theorem openOddsDomain_stdLogisticMeasure : openOddsDomain stdLogisticMeasure = Set.univ := by
  ext x
  simp only [openOddsDomain_def, Set.mem_ofPred_eq, cdf_stdLogisticMeasure,
    survivalFun_stdLogisticMeasure, Set.mem_univ, iff_true]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  exact ⟨inv_pos.mpr (by linarith), div_pos hexp (by linarith)⟩

/-- `stdLogisticMeasure` has convex log-odds (`IsLogOddsConvex`), with linear log-odds `id`. -/
instance instIsLogOddsConvexStdLogisticMeasure : IsLogOddsConvex stdLogisticMeasure :=
  ⟨openOddsDomain_stdLogisticMeasure.symm ▸
    (convexOn_id convex_univ).congr fun _ _ ↦ by rw [oddsFun_stdLogisticMeasure, Real.log_exp]; rfl⟩

/-- `stdLogisticMeasure` also has concave log-odds (`IsLogOddsConcave`). -/
theorem isLogOddsConcave_stdLogisticMeasure : IsLogOddsConcave stdLogisticMeasure :=
  ⟨openOddsDomain_stdLogisticMeasure.symm ▸ (concaveOn_id convex_univ).congr fun _ _ ↦ by
    rw [oddsFun_stdLogisticMeasure, Real.log_exp]; rfl⟩

/-- The strict-odds domain of `stdLogLogisticMeasure` is `(0, ∞)`. -/
@[simp]
theorem openOddsDomain_stdLogLogisticMeasure :
    openOddsDomain stdLogLogisticMeasure = Set.Ioi 0 := by
  ext x
  rw [openOddsDomain_def, Set.mem_ofPred_eq, Set.mem_Ioi]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨?_, survivalFun_stdLogLogisticMeasure_pos x⟩⟩
  · by_contra! hle
    linarith [cdf_stdLogLogisticMeasure_of_nonpos hle]
  · rw [cdf_stdLogLogisticMeasure_of_nonneg hx.le]
    exact div_pos hx (by positivity)

/-- `stdLogLogisticMeasure` has concave log-odds (`IsLogOddsConcave`): $\log \Lambda(x) = \log x$
on `(0, ∞)`. -/
instance instIsLogOddsConcaveStdLogLogisticMeasure : IsLogOddsConcave stdLogLogisticMeasure :=
  ⟨openOddsDomain_stdLogLogisticMeasure.symm ▸
    strictConcaveOn_log_Ioi.concaveOn.congr fun x (hx : 0 < x) ↦ by
      rw [oddsFun_stdLogLogisticMeasure hx.le]⟩

/-- `stdLogLogisticMeasure` is strictly not log-odds convex (`¬ IsLogOddsConvex`). -/
theorem not_isLogOddsConvex_stdLogLogisticMeasure : ¬ IsLogOddsConvex stdLogLogisticMeasure := by
  intro h
  have hconv := (isLogOddsConvex_iff.mp h).2
  rw [openOddsDomain_stdLogLogisticMeasure] at hconv
  have hmid := hconv (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num,
    oddsFun_stdLogLogisticMeasure (by norm_num), oddsFun_stdLogLogisticMeasure (by norm_num),
    oddsFun_stdLogLogisticMeasure (by norm_num), Real.log_one, mul_zero, zero_add] at hmid
  have hlog4 : Real.log (2 ^ (2 : ℕ)) ≤ Real.log 3 := by
    rw [Real.log_pow]; push_cast; linarith
  have h4_le_3 : (4 : ℝ) ≤ 3 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mp (by norm_num at hlog4; exact hlog4)
  norm_num at h4_le_3

/-- Explicit strictly log-odds-convex probability law on `ℝ` (`IsLogOddsConvex μ ∧
¬ IsLogOddsConcave μ`), constructed via the logistic transform of `x + Real.exp x`. -/
theorem exists_isLogOddsConvex_and_not_isLogOddsConcave :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsLogOddsConvex μ ∧ ¬ IsLogOddsConcave μ := by
  let φ : ℝ → ℝ := fun x ↦ x + Real.exp x
  let G : ℝ → ℝ := fun x ↦ (1 + Real.exp (-φ x))⁻¹
  have hφ_mono : Monotone φ := monotone_id.add Real.exp_monotone
  have hφ_cont : Continuous φ := continuous_id.add Real.continuous_exp
  have hφ_bot : Tendsto φ atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot 1 tendsto_id)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact add_le_add le_rfl (Real.exp_le_one_iff.mpr hx)
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_right (Real.exp_pos x).le) tendsto_id
  have hG_mono : Monotone G := fun _ _ hxy ↦
    inv_anti₀ (add_pos one_pos (Real.exp_pos _)) (by gcongr; exact hφ_mono hxy)
  have hG_cont : Continuous G :=
    (continuous_const.add (Real.continuous_exp.comp hφ_cont.neg)).inv₀
      fun x ↦ (add_pos one_pos (Real.exp_pos _)).ne'
  have hG_bot : Tendsto G atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
        (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hφ_bot)))
  have hG_top : Tendsto G atTop (𝓝 1) := by
    have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-φ x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hφ_top))
    simpa [G] using hden.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  let μ : Measure ℝ := measureOfCdf G hG_mono fun _ ↦ hG_cont.continuousAt.continuousWithinAt
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_measureOfCdf G hG_mono _ hG_bot hG_top
  have hcdf : ∀ x : ℝ, cdf μ x = G x := cdf_measureOfCdf G hG_mono _ hG_bot hG_top
  have hS : ∀ x : ℝ, survivalFun μ x = Real.exp (-φ x) / (1 + Real.exp (-φ x)) := fun x ↦ by
    have hpos : (0 : ℝ) < 1 + Real.exp (-φ x) := add_pos one_pos (Real.exp_pos _)
    rw [survivalFun_def, hcdf x]; dsimp only [G]; field_simp; ring
  have hodds : ∀ x : ℝ, oddsFun μ x = Real.exp (φ x) := fun x ↦ by
    have hpos1 : (0 : ℝ) < 1 + Real.exp (-φ x) := add_pos one_pos (Real.exp_pos _)
    have hpos2 : (0 : ℝ) < Real.exp (-φ x) := Real.exp_pos _
    rw [oddsFun_apply, hcdf x, hS x]; dsimp only [G]
    rw [show (1 + Real.exp (-φ x))⁻¹ / (Real.exp (-φ x) / (1 + Real.exp (-φ x))) =
      (Real.exp (-φ x))⁻¹ from by field_simp, ← Real.exp_neg, neg_neg]
  have hdom : openOddsDomain μ = Set.univ := by
    ext x
    simp only [openOddsDomain_def, Set.mem_ofPred_eq, hcdf x, hS x, Set.mem_univ, iff_true]
    have hexp : 0 < Real.exp (-φ x) := Real.exp_pos _
    exact ⟨inv_pos.mpr (by linarith), div_pos hexp (by linarith)⟩
  have hconv : IsLogOddsConvex μ :=
    ⟨hdom.symm ▸ ((convexOn_id convex_univ).add convexOn_exp).congr fun x _ ↦ by
      rw [hodds, Real.log_exp]; rfl⟩
  refine ⟨μ, hprob, hconv, fun hconc ↦ ?_⟩
  have hconc' := (isLogOddsConcave_iff.mp hconc).2
  rw [hdom] at hconc'
  have hmid := hconc' (Set.mem_univ (-1)) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hodds, Real.log_exp] at hmid
  rw [show (1 / 2 : ℝ) * -1 + (1 / 2 : ℝ) * 1 = 0 by norm_num] at hmid
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexpm1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  dsimp only [φ] at hmid; norm_num at hmid; linarith

end ReferenceDistributions

end Papers.arxiv_2411_03828
