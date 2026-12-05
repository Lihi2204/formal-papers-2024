module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v1), https://arxiv.org/abs/2402.00501v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2402_00501.AdmissibleMultipliers

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma Distribution Examples for Reverse-KL ERM-$f$DR and Hellinger Counterexample

This module formalizes Section IV-F of `arXiv:2402.00501v1` (Examples 1 and 2, `\label{Ex1_Type2}`
and `\label{Ex3_Type2}`) on canonical `ProbabilityTheory.gammaMeasure` carriers, together with a
$\mathrm{Gamma}(5, 2)$ Hellinger counterexample refuting the remark after Lemma 4 at
`ISIT_2024a__Arxiv_V2.tex` line 790, under standard Lean axioms.

## Main declarations

- **Canonical $\mathrm{Gamma}(3, 2)$ setup**:
  `Papers.arxiv_2402_00501.gammaPDFReal_three_two_eq`,
  `Papers.arxiv_2402_00501.gammaPDFReal_three_two_of_neg`,
  `Papers.arxiv_2402_00501.support_gammaMeasure_eq_Ici`,
  `Papers.arxiv_2402_00501.example1Pred`, `Papers.arxiv_2402_00501.example1Loss`,
  `Papers.arxiv_2402_00501.example1Dataset`,
  `Papers.arxiv_2402_00501.empiricalRisk_example1Dataset`,
  `Papers.arxiv_2402_00501.example2Dataset`,
  `Papers.arxiv_2402_00501.empiricalRisk_example2Dataset`.
- **Example 1 (`\label{Ex1_Type2}`, `Example1Type_II.tex`)**:
  `Papers.arxiv_2402_00501.example1_rnDeriv_volume_ae`,
  `Papers.arxiv_2402_00501.example1_rnDeriv_volume_ae_Ioi`,
  `Papers.arxiv_2402_00501.example1_boundary_integral_eq_two`,
  `Papers.arxiv_2402_00501.example1_validBetaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example1_aeValidBetaSet_eq_Ici`,
  `Papers.arxiv_2402_00501.example1_integrableBetaSet_eq_Ici`,
  `Papers.arxiv_2402_00501.example1_isNormalizingBetaAE_half_zero`,
  `Papers.arxiv_2402_00501.example1_aeNormalizationFun_half_eq_zero`,
  `Papers.arxiv_2402_00501.example1_permissibleLambdaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example1_aePermissibleLambdaSet_eq_Ici`,
  `Papers.arxiv_2402_00501.example1_optimalMeasure_eq_gammaMeasure_one_two`,
  `Papers.arxiv_2402_00501.example1_optimalMeasure_isUniqueMinimizer`.
- **Example 2 (`\label{Ex3_Type2}`, `Example3Type_II.tex`)**:
  `Papers.arxiv_2402_00501.example2_boundary_lintegral_eq_top`,
  `Papers.arxiv_2402_00501.example2_not_integrableOn_boundary`,
  `Papers.arxiv_2402_00501.example2_zero_notMem_integrableBetaSet`,
  `Papers.arxiv_2402_00501.example2_validBetaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example2_aeValidBetaSet_eq_Ici`,
  `Papers.arxiv_2402_00501.example2_integrableBetaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example2_permissibleLambdaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example2_aePermissibleLambdaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.example2_zero_notMem_aePermissibleLambdaSet`.
- **Hellinger Lemma 4 remark counterexample**:
  `Papers.arxiv_2402_00501.hellinger_gamma5_2_integral_le`,
  `Papers.arxiv_2402_00501.hellinger_gamma5_2_no_solution_counterexample`.

## Source correspondence

Corresponds to `Example1Type_II.tex`,
`Example3Type_II.tex`, and
`ISIT_2024a__Arxiv_V2.tex`, Section IV-F (lines 778–800).

## Formalization Notes

See `Papers/arxiv_2402_00501/README.md` (`## Formalization Notes`) for the Lemma 4 remark
counterexample at `ISIT_2024a__Arxiv_V2.tex:790` (`hellinger_gamma5_2_no_solution_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

local instance instIsProbGamma12 : IsProbabilityMeasure (gammaMeasure 1 2) :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

local instance instIsProbGamma32 : IsProbabilityMeasure (gammaMeasure 3 2) :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

local instance instIsProbGamma52 : IsProbabilityMeasure (gammaMeasure 5 2) :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-! ### Canonical Gamma(3, 2) Setup and Empirical Risk Definitions -/

/-- Closed-form density of $\mathrm{Gamma}(3, 2)$ on $[0, \infty)$:
$f_{3, 2}(\theta) = 4 \theta^2 \exp(-2\theta)$. -/
theorem gammaPDFReal_three_two_eq {θ : ℝ} (hθ : 0 ≤ θ) :
    gammaPDFReal 3 2 θ = 4 * θ ^ 2 * Real.exp (-2 * θ) := by
  have h := TauCeti.Probability.gammaPDFReal_nat_eq (k := 3) (r := 2) (by norm_num) hθ
  norm_num [Nat.factorial] at h
  rw [show -(2 * θ) = -2 * θ by ring] at h
  exact h

/-- On $(-\infty, 0)$, the $\mathrm{Gamma}(3, 2)$ density vanishes identically. -/
theorem gammaPDFReal_three_two_of_neg {θ : ℝ} (hθ : θ < 0) :
    gammaPDFReal 3 2 θ = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr hθ)]

/-- Closed-form density of $\mathrm{Gamma}(1, 2)$ on $[0, \infty)$:
$f_{1, 2}(\theta) = 2 \exp(-2\theta)$. -/
theorem gammaPDFReal_one_two_eq {θ : ℝ} (hθ : 0 ≤ θ) :
    gammaPDFReal 1 2 θ = 2 * Real.exp (-2 * θ) := by
  have h := TauCeti.Probability.gammaPDFReal_nat_eq (k := 1) (r := 2) le_rfl hθ
  norm_num [Nat.factorial] at h
  rw [show -(2 * θ) = -2 * θ by ring] at h
  exact h

/-- Closed-form density of $\mathrm{Gamma}(5, 2)$ on $[0, \infty)$:
$f_{5, 2}(\theta) = \frac{4}{3} \theta^4 \exp(-2\theta)$. -/
theorem gammaPDFReal_five_two_eq {θ : ℝ} (hθ : 0 ≤ θ) :
    gammaPDFReal 5 2 θ = (4 / 3) * θ ^ 4 * Real.exp (-2 * θ) := by
  have h := TauCeti.Probability.gammaPDFReal_nat_eq (k := 5) (r := 2) (by norm_num) hθ
  norm_num [Nat.factorial] at h
  rw [show -(2 * θ) = -2 * θ by ring] at h
  exact h

private lemma gammaMeasure_Ioo_pos {a r c d : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 ≤ c) (hcd : c < d) :
    0 < (gammaMeasure a r) (Set.Ioo c d) := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioo,
    lintegral_pos_iff_support (TauCeti.Probability.measurable_gammaPDF a r)]
  have hsub : Set.Ioo c d ⊆ Function.support (gammaPDF a r) := by
    intro y hy
    simp only [Function.mem_support, gammaPDF_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have hy_pos : 0 < y := lt_of_le_of_lt hc hy.1
    rw [ite_eq_left hy_pos.le]
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha))
      (Real.rpow_pos_of_pos hy_pos (a - 1))) (Real.exp_pos _)
  have hvol : 0 < (volume.restrict (Set.Ioo c d)) (Set.Ioo c d) := by
    rw [Measure.restrict_apply_self, Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hcd
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- For every shape $a > 0$ and rate $r > 0$, the topological support of `gammaMeasure a r` is
the closed half-line $[0, \infty)$. -/
theorem support_gammaMeasure_eq_Ici {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r).support = Set.Ici 0 := by
  ext x
  rw [Set.mem_Ici]
  constructor
  · intro hx
    by_contra hlt
    push Not at hlt
    rw [Measure.mem_support_iff] at hx
    apply hx
    rw [Filter.eventually_smallSets]
    refine ⟨Set.Iio 0, Iio_mem_nhds hlt, fun U hU ↦ ?_⟩
    have hae : ∀ᵐ θ ∂gammaMeasure a r, θ ∈ Set.Ici 0 :=
      (TauCeti.Probability.ae_pos_gammaMeasure a r).mono fun _ h ↦ h.le
    have hcompl0 : (gammaMeasure a r) (Set.Ici 0)ᶜ = 0 := ae_iff.mp hae
    rw [Set.compl_Ici] at hcompl0
    exact (le_antisymm (hcompl0 ▸ measure_mono hU) zero_le).not_gt
  · intro hx
    rw [Measure.mem_support_iff]
    intro hnot
    rw [Filter.eventually_smallSets] at hnot
    obtain ⟨U, hU, h0⟩ := hnot
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Set.Ioo x (x + δ) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hpos_oo : 0 < (gammaMeasure a r) (Set.Ioo x (x + δ)) :=
      gammaMeasure_Ioo_pos ha hr hx (by linarith)
    exact h0 (Set.Ioo x (x + δ)) hsub hpos_oo

/-- Linear hypothesis map $h(\theta, x) = x \theta$ used in Examples 1 and 2. -/
def example1Pred (θ x : ℝ) : ℝ :=
  x * θ

/-- Definitional formula for `example1Pred`. -/
theorem example1Pred_def : example1Pred = fun θ x : ℝ ↦ x * θ := by rfl

/-- Evaluation of `example1Pred`. -/
@[simp, grind =]
theorem example1Pred_apply (θ x : ℝ) : example1Pred θ x = x * θ := by rfl

/-- Squared error loss $\ell(\hat{y}, y) = (\hat{y} - y)^2$ used in Examples 1 and 2. -/
def example1Loss (y₁ y₂ : ℝ) : ℝ :=
  (y₁ - y₂) ^ 2

/-- Definitional formula for `example1Loss`. -/
theorem example1Loss_def : example1Loss = fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2 := by rfl

/-- Evaluation of `example1Loss`. -/
@[simp, grind =]
theorem example1Loss_apply (y₁ y₂ : ℝ) : example1Loss y₁ y₂ = (y₁ - y₂) ^ 2 := by rfl

/-- Single-point dataset $\boldsymbol{z} = ((1, 0))$ of Example 1. -/
def example1Dataset : Fin 1 → ℝ × ℝ :=
  fun _ ↦ (1, 0)

/-- Definitional formula for `example1Dataset`. -/
theorem example1Dataset_def : example1Dataset = fun _ : Fin 1 ↦ (1, 0) := by rfl

/-- Evaluation of `example1Dataset`. -/
@[simp, grind =]
theorem example1Dataset_apply (i : Fin 1) : example1Dataset i = (1, 0) := by rfl

/-- Empirical risk for Example 1: $\mathsf{L}_{\boldsymbol{z}}(\theta) = \theta^2$. -/
theorem empiricalRisk_example1Dataset (θ : ℝ) :
    empiricalRisk example1Pred example1Loss example1Dataset θ = θ ^ 2 := by
  simp [empiricalRisk_apply]

/-- Single-point dataset $\boldsymbol{z} = ((1, 1))$ of Example 2. -/
def example2Dataset : Fin 1 → ℝ × ℝ :=
  fun _ ↦ (1, 1)

/-- Definitional formula for `example2Dataset`. -/
theorem example2Dataset_def : example2Dataset = fun _ : Fin 1 ↦ (1, 1) := by rfl

/-- Evaluation of `example2Dataset`. -/
@[simp, grind =]
theorem example2Dataset_apply (i : Fin 1) : example2Dataset i = (1, 1) := by rfl

/-- Empirical risk for Example 2: $\mathsf{L}_{\boldsymbol{z}}(\theta) = (\theta - 1)^2$. -/
theorem empiricalRisk_example2Dataset (θ : ℝ) :
    empiricalRisk example1Pred example1Loss example2Dataset θ = (θ - 1) ^ 2 := by
  simp [empiricalRisk_apply]

/-! ### Private Helpers for Gamma Integrals and Densities -/

private lemma sInf_Ioi_eq (a : ℝ) : sInf (Set.Ioi a) = a :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦
      csInf_le ⟨a, fun _ h ↦ h.le⟩ (Set.mem_Ioi.mpr (by linarith)))
    (le_csInf ⟨a + 1, by simp⟩ fun _ h ↦ h.le)

private lemma withDensity_mul_eq (μ : Measure ℝ) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).withDensity g = μ.withDensity (fun x ↦ f x * g x) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hf hg hs]
  simp only [Pi.mul_apply]

private lemma measurable_L1 :
    Measurable (empiricalRisk example1Pred example1Loss example1Dataset) := by
  rw [show empiricalRisk example1Pred example1Loss example1Dataset = fun θ : ℝ ↦ θ ^ 2 from
    funext empiricalRisk_example1Dataset]
  fun_prop

private lemma measurable_L2 :
    Measurable (empiricalRisk example1Pred example1Loss example2Dataset) := by
  rw [show empiricalRisk example1Pred example1Loss example2Dataset =
    fun θ : ℝ ↦ (θ - 1) ^ 2 from funext empiricalRisk_example2Dataset]
  fun_prop

private lemma measurable_ermFDROptimalDensity_revKl {L : ℝ → ℝ} (hL : Measurable L)
    (lam beta : ℝ) :
    Measurable (ermFDROptimalDensity L revKlGenDerivInv lam beta) := by
  rw [ermFDROptimalDensity_def, revKlGenDerivInv_def]
  have h1 : Measurable fun θ : ℝ ↦
      (-1 : ℝ) * (1 / (((-1 : ℝ) * (beta + L θ)) / lam)) :=
    measurable_const.mul
      (measurable_const.div ((measurable_const.mul (measurable_const.add hL)).div_const lam))
  convert h1 using 1
  ext θ
  ring

private lemma measurable_ermFDROptimalDensity_hellinger {L : ℝ → ℝ} (hL : Measurable L)
    (lam beta : ℝ) :
    Measurable (ermFDROptimalDensity L hellingerGenDerivInv lam beta) := by
  rw [ermFDROptimalDensity_def, hellingerGenDerivInv_def]
  have h1 : Measurable fun θ : ℝ ↦
      (1 - (((-1 : ℝ) * (beta + L θ)) / lam))⁻¹ ^ 2 :=
    ((measurable_const.sub
      ((measurable_const.mul (measurable_const.add hL)).div_const lam)).inv).pow_const 2
  convert h1 using 1
  ext θ
  ring

private lemma integral_exp_neg_two_Ioi :
    ∫ θ in Set.Ioi (0 : ℝ), 4 * Real.exp (-2 * θ) = 2 := by
  have h0 : ∫ θ in Set.Ioi (0 : ℝ), θ ^ ((1 : ℝ) - 1) * Real.exp (-(2 * θ)) = 1 / 2 := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one two_pos, Real.Gamma_one]
    norm_num
  have hcongr : ∫ θ in Set.Ioi (0 : ℝ), 4 * Real.exp (-2 * θ) =
      4 * ∫ θ in Set.Ioi (0 : ℝ), θ ^ ((1 : ℝ) - 1) * Real.exp (-(2 * θ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [show -(2 * θ) = -2 * θ by ring, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  rw [hcongr, h0]
  norm_num

/-! ### Section IV-F, Example 1 (`\label{Ex1_Type2}`, `Example1Type_II.tex`) -/

/-- **Radon–Nikodym derivative of the Example 1 optimal measure with respect to Lebesgue measure**
(Equation `\label{EqRDdPdmu}`): for $\lambda > 0$ and $\beta \in \mathbb{R}$,
$\frac{\mathrm{d}P}{\mathrm{d}\mu}(\theta) = \frac{\lambda}{\theta^2 + \beta} 4\theta^2
e^{-2\theta}$
for $\theta \ge 0$ and $0$ for $\theta < 0$, Lebesgue-almost everywhere. -/
theorem example1_rnDeriv_volume_ae {lam beta : ℝ} (hlam : 0 < lam) :
    (ermFDROptimalMeasure (gammaMeasure 3 2)
        (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv lam beta).rnDeriv volume =ᵐ[volume]
      fun θ : ℝ ↦ if 0 ≤ θ then
        ENNReal.ofReal ((lam / (θ ^ 2 + beta)) * (4 * θ ^ 2 * Real.exp (-2 * θ)))
      else 0 := by
  have hmeas_d := measurable_ermFDROptimalDensity_revKl measurable_L1 lam beta
  have hprod_meas : Measurable (fun θ : ℝ ↦
      gammaPDF 3 2 θ * ENNReal.ofReal (ermFDROptimalDensity
        (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv lam beta θ)) :=
    (TauCeti.Probability.measurable_gammaPDF 3 2).mul hmeas_d.ennreal_ofReal
  rw [ermFDROptimalMeasure_def, gammaMeasure, withDensity_mul_eq _
    (TauCeti.Probability.measurable_gammaPDF 3 2) hmeas_d.ennreal_ofReal]
  filter_upwards [Measure.rnDeriv_withDensity volume hprod_meas] with θ hθ
  rw [hθ]
  by_cases hnonneg : 0 ≤ θ
  · rw [ite_eq_left hnonneg, gammaPDF, gammaPDFReal_three_two_eq hnonneg,
      ermFDROptimalDensity_revKlGenDerivInv _ hlam, empiricalRisk_example1Dataset,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · rw [ite_eq_right hnonneg, gammaPDF_of_neg (not_le.mp hnonneg), zero_mul]

/-- Restriction of `example1_rnDeriv_volume_ae` to $(0, \infty)$: for $\lambda > 0$ and
$\beta \in \mathbb{R}$,
$\frac{\mathrm{d}P}{\mathrm{d}\mu}(\theta) = \frac{\lambda}{\theta^2 + \beta} 4\theta^2
e^{-2\theta}$
for Lebesgue-almost every $\theta \in (0, \infty)$. -/
theorem example1_rnDeriv_volume_ae_Ioi {lam beta : ℝ} (hlam : 0 < lam) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (ermFDROptimalMeasure (gammaMeasure 3 2)
          (empiricalRisk example1Pred example1Loss example1Dataset)
          revKlGenDerivInv lam beta).rnDeriv volume θ =
        ENNReal.ofReal ((lam / (θ ^ 2 + beta)) * (4 * θ ^ 2 * Real.exp (-2 * θ))) := by
  have hae :=
    ae_restrict_of_ae (s := Set.Ioi (0 : ℝ)) (example1_rnDeriv_volume_ae (beta := beta) hlam)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with θ hθ hpos
  rw [hθ, ite_eq_left hpos.le]

/-- **Boundary integral evaluation for Example 1** (Equations `\label{EqEx1dPdmu_s1}`–
`\label{EqEx1dPdmu_s6}`): at $t^\star_{Q, \boldsymbol{z}} = 0$,
$\int \frac{1}{\mathsf{L}_{\boldsymbol{z}}(\theta) + 0}\,\mathrm{d}Q(\theta) =
\int_0^\infty 4 e^{-2\theta}\,\mathrm{d}\theta = 2$, and at $\lambda = 1/2$, the optimal density
at $\beta = 0$ integrates to $1$. -/
theorem example1_boundary_integral_eq_two :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    (∫ θ, (1 / (L₁ θ + 0)) ∂Q = ∫ θ in Set.Ioi (0 : ℝ), 4 * Real.exp (-2 * θ)) ∧
      (∫ θ, (1 / (L₁ θ + 0)) ∂Q = 2) ∧
      (∫ θ, ermFDROptimalDensity L₁ revKlGenDerivInv (1 / 2) 0 θ ∂Q = 1) := by
  intro Q L₁
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hQ_eq : ∫ θ, (1 / (L₁ θ + 0)) ∂Q = ∫ θ in Set.Ioi (0 : ℝ), 4 * Real.exp (-2 * θ) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by norm_num) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hpow : θ ^ ((3 : ℝ) - 1) = θ ^ 2 := by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hgamma : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    simp only [smul_eq_mul, hL₁, add_zero, hpow, hgamma]
    field_simp [hθ_ne]
    ring
  have hval2 : ∫ θ, (1 / (L₁ θ + 0)) ∂Q = 2 := hQ_eq.trans integral_exp_neg_two_Ioi
  have hhalf : ∫ θ, ermFDROptimalDensity L₁ revKlGenDerivInv (1 / 2) 0 θ ∂Q = 1 := by
    have hcongr : ermFDROptimalDensity L₁ revKlGenDerivInv (1 / 2) 0 =
        fun θ ↦ (1 / 2) * (1 / (L₁ θ + 0)) := by
      ext θ
      rw [ermFDROptimalDensity_revKlGenDerivInv L₁ (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hcongr, integral_const_mul, hval2]
    norm_num
  exact ⟨hQ_eq, hval2, hhalf⟩

private lemma example1_integrable_optimalDensity {lam beta : ℝ} (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) :
    Integrable
      (ermFDROptimalDensity (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv lam beta)
      (gammaMeasure 3 2) := by
  have hinv_int : Integrable (fun θ : ℝ ↦ (θ ^ 2)⁻¹) (gammaMeasure 3 2) :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (by norm_num) (by norm_num) 2).mpr
      (by norm_num)
  have hmeas : AEStronglyMeasurable
      (ermFDROptimalDensity (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv lam beta)
      (gammaMeasure 3 2) :=
    (measurable_ermFDROptimalDensity_revKl measurable_L1 lam beta).aestronglyMeasurable
  refine (hinv_int.const_mul lam).mono' hmeas ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
  rw [ermFDROptimalDensity_revKlGenDerivInv _ hlam, empiricalRisk_example1Dataset,
    Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ hθ2 (by linarith : θ ^ 2 ≤ beta + θ ^ 2)) hlam.le

/-- Pointwise admissible multiplier set $\mathcal{B} = (0, \infty)$ and $t^\star = 0$ for
Example 1 for every $\lambda > 0$. -/
theorem example1_validBetaSet_eq_Ioi {lam : ℝ} (hlam : 0 < lam) :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    validBetaSet Q L₁ revKlGenDerivInv lam = Set.Ioi 0 ∧
      tStar Q L₁ revKlGenDerivInv lam = 0 := by
  intro Q L₁
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hB : validBetaSet Q L₁ revKlGenDerivInv lam = Set.Ioi 0 := by
    ext t
    rw [mem_validBetaSet_iff, support_gammaMeasure_eq_Ici (by norm_num) (by norm_num),
      Set.mem_Ioi]
    constructor
    · intro ht
      have h0 := revKlGenDerivInv_pos_iff.mp (ht 0 (Set.mem_Ici.mpr le_rfl))
      rw [hL₁ 0, div_lt_iff₀ hlam] at h0
      linarith
    · intro ht θ _
      rw [revKlGenDerivInv_pos_iff, div_lt_iff₀ hlam, hL₁ θ]
      linarith [sq_nonneg θ]
  exact ⟨hB, by rw [tStar_def, hB, sInf_Ioi_eq]⟩

/-- $Q$-a.e. admissible multiplier set $\mathcal{B}_{\mathrm{a.e.}} = [0, \infty)$,
$t^\star_{\mathrm{a.e.}} = 0$, and integrable multiplier set
$\mathcal{B}_{\mathrm{int}} = [0, \infty)$ for Example 1 for every $\lambda > 0$. -/
theorem example1_aeValidBetaSet_eq_Ici {lam : ℝ} (hlam : 0 < lam) :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    aeValidBetaSet Q L₁ revKlGenDerivInv lam = Set.Ici 0 ∧
      aeTStar Q L₁ revKlGenDerivInv lam = 0 ∧
      integrableBetaSet Q L₁ revKlGenDerivInv lam = Set.Ici 0 := by
  intro Q L₁
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hB_ae : aeValidBetaSet Q L₁ revKlGenDerivInv lam = Set.Ici 0 := by
    ext t
    rw [mem_aeValidBetaSet_iff, Set.mem_Ici]
    constructor
    · intro ht
      by_contra hlt
      push Not at hlt
      set δ := √(-t)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
      have hpos_m : 0 < Q (Set.Ioo 0 δ) :=
        gammaMeasure_Ioo_pos (by norm_num) (by norm_num) le_rfl hδ_pos
      have hne_zero : Q.restrict (Set.Ioo 0 δ) ≠ 0 := by
        intro h0
        have h1 : (Q.restrict (Set.Ioo 0 δ)) Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at h1
        exact hpos_m.ne' h1
      have hnb : NeBot (ae (Q.restrict (Set.Ioo 0 δ))) :=
        Filter.NeBot.mk fun hbot ↦ hne_zero (ae_eq_bot.mp hbot)
      obtain ⟨θ, hpos_θ, hθ_mem⟩ :=
        ((ae_restrict_of_ae ht).and
          (ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := δ)))).exists
      have hu := revKlGenDerivInv_pos_iff.mp hpos_θ
      rw [div_lt_iff₀ hlam, hL₁ θ] at hu
      have hsq : θ ^ 2 < -t := by
        calc θ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [hθ_mem.1]) hθ_mem.2
          _ = -t := Real.sq_sqrt (neg_pos.mpr hlt).le
      linarith
    · intro ht
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
      rw [revKlGenDerivInv_pos_iff, div_lt_iff₀ hlam, hL₁ θ]
      linarith [sq_pos_of_pos hθ]
  have hB_int : integrableBetaSet Q L₁ revKlGenDerivInv lam = Set.Ici 0 := by
    ext t
    rw [mem_integrableBetaSet_iff, hB_ae, Set.mem_Ici]
    exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, example1_integrable_optimalDensity hlam ht⟩⟩
  exact ⟨hB_ae, by rw [aeTStar_def, hB_ae, csInf_Ici], hB_int⟩

/-- At $\lambda = 1/2$, $\beta = 0$ is a $Q$-a.e. normalizing multiplier (`IsNormalizingBetaAE`)
and $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}(1/2) = 0$ in Example 1. -/
theorem example1_isNormalizingBetaAE_half_zero :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    IsNormalizingBetaAE Q L₁ revKlGenDerivInv (1 / 2) 0 ∧
      aeNormalizationFun Q L₁ revKlGenDerivInv (1 / 2) = 0 := by
  intro Q L₁
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hB_ae := (example1_aeValidBetaSet_eq_Ici (by norm_num : (0 : ℝ) < 1 / 2)).1
  have h0_mem : (0 : ℝ) ∈ aeValidBetaSet Q L₁ revKlGenDerivInv (1 / 2) := by
    rw [hB_ae]; exact Set.mem_Ici.mpr le_rfl
  have hnorm : IsNormalizingBetaAE Q L₁ revKlGenDerivInv (1 / 2) 0 :=
    isNormalizingBetaAE_iff.mpr
      ⟨h0_mem, example1_integrable_optimalDensity (by norm_num) le_rfl,
        example1_boundary_integral_eq_two.2.2⟩
  have hmono : StrictMonoOn revKlGenDerivInv (Set.Iio 0) :=
    fun u _ v hv huv ↦ by
      rw [revKlGenDerivInv_apply, revKlGenDerivInv_apply,
        show -(1 / u) = 1 / (-u) by ring, show -(1 / v) = 1 / (-v) by ring]
      exact one_div_lt_one_div_of_lt (neg_pos.mpr (Set.mem_Iio.mp hv)) (neg_lt_neg huv)
  have hN_spec := aeNormalizationFun_spec (Q := Q) (L := L₁)
    (fDerivInv := revKlGenDerivInv) (gam := 1 / 2)
    (mem_aePermissibleLambdaSet_iff.mpr ⟨by norm_num, 0, hnorm⟩)
  have hN_nonneg : 0 ≤ aeNormalizationFun Q L₁ revKlGenDerivInv (1 / 2) := by
    have hmem := hN_spec.mem_aeValidBetaSet
    rwa [hB_ae, Set.mem_Ici] at hmem
  have hN_eq : aeNormalizationFun Q L₁ revKlGenDerivInv (1 / 2) = 0 := by
    refine aeNormalizationFun_eq_of_isNormalizingBetaAE_on (by norm_num) hmono hnorm ?_ ?_
    · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
      rw [Set.mem_Iio, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2), hL₁ θ]
      linarith [sq_pos_of_pos hθ]
    · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
      rw [Set.mem_Iio, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2), hL₁ θ]
      linarith [sq_pos_of_pos hθ]
  exact ⟨hnorm, hN_eq⟩

/-- Evaluation $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}(1/2) = 0$ in Example 1. -/
theorem example1_aeNormalizationFun_half_eq_zero :
    aeNormalizationFun (gammaMeasure 3 2)
      (empiricalRisk example1Pred example1Loss example1Dataset)
      revKlGenDerivInv (1 / 2) = 0 :=
  example1_isNormalizingBetaAE_half_zero.2

private lemma example1_integral_at_zero {gam : ℝ} (hgam : 0 < gam) :
    ∫ θ, ermFDROptimalDensity
        (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv gam 0 θ ∂(gammaMeasure 3 2) = 2 * gam := by
  have hcongr : ermFDROptimalDensity
      (empiricalRisk example1Pred example1Loss example1Dataset) revKlGenDerivInv gam 0 =
      fun θ ↦ gam * (1 / (empiricalRisk example1Pred example1Loss example1Dataset θ + 0)) := by
    ext θ
    rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam]
    ring
  rw [hcongr, integral_const_mul, example1_boundary_integral_eq_two.2.1]
  ring

private lemma example1_integral_lt_two_mul_of_pos {gam t : ℝ} (hgam : 0 < gam) (ht : 0 < t) :
    ∫ θ, ermFDROptimalDensity
        (empiricalRisk example1Pred example1Loss example1Dataset)
        revKlGenDerivInv gam t θ ∂(gammaMeasure 3 2) < 2 * gam := by
  set Q := gammaMeasure 3 2
  set L₁ := empiricalRisk example1Pred example1Loss example1Dataset
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hint_t := example1_integrable_optimalDensity hgam ht.le
  have hint_0 := example1_integrable_optimalDensity hgam le_rfl
  rw [← example1_integral_at_zero hgam, ← sub_pos, ← integral_sub hint_0 hint_t]
  have hsub_pos : ∀ᵐ θ ∂Q,
      0 < ermFDROptimalDensity L₁ revKlGenDerivInv gam 0 θ -
        ermFDROptimalDensity L₁ revKlGenDerivInv gam t θ := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
    rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam,
      ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₁ θ]
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    exact sub_pos.mpr (div_lt_div_of_pos_left hgam (by linarith) (by linarith))
  by_contra hle
  push Not at hle
  have hzero : ∫ θ, (ermFDROptimalDensity L₁ revKlGenDerivInv gam 0 θ -
      ermFDROptimalDensity L₁ revKlGenDerivInv gam t θ) ∂Q = 0 :=
    le_antisymm hle (integral_nonneg_of_ae (hsub_pos.mono fun _ h ↦ h.le))
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (hsub_pos.mono fun _ h ↦ h.le) (hint_0.sub hint_t)).mp hzero
  have hfalse : ∀ᵐ θ ∂Q, False := by
    filter_upwards [hae0, hsub_pos] with θ h0 hp; exact hp.ne' h0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero Q hfalse

/-- Exact characterization of the permissible regularization-factor sets for Example 1:
$\mathcal{A} = (1/2, \infty)$ with $\lambda^\star = 1/2$, and
$\mathcal{A}_{\mathrm{a.e.}} = [1/2, \infty)$ with $\lambda^\star_{\mathrm{a.e.}} = 1/2$. -/
theorem example1_permissibleLambdaSet_eq_Ioi :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    permissibleLambdaSet Q L₁ revKlGenDerivInv = Set.Ioi (1 / 2) ∧
      lambdaStar Q L₁ revKlGenDerivInv = 1 / 2 ∧
      aePermissibleLambdaSet Q L₁ revKlGenDerivInv = Set.Ici (1 / 2) ∧
      aeLambdaStar Q L₁ revKlGenDerivInv = 1 / 2 := by
  intro Q L₁
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hA_ae : aePermissibleLambdaSet Q L₁ revKlGenDerivInv = Set.Ici (1 / 2) := by
    ext gam
    rw [mem_aePermissibleLambdaSet_iff, Set.mem_Ici]
    constructor
    · rintro ⟨hgam, t, ht_norm_ae⟩
      obtain ⟨ht_mem, _, ht_norm⟩ := isNormalizingBetaAE_iff.mp ht_norm_ae
      rw [(example1_aeValidBetaSet_eq_Ici hgam).1, Set.mem_Ici] at ht_mem
      rcases eq_or_lt_of_le ht_mem with rfl | ht_pos
      · have hval := example1_integral_at_zero hgam
        linarith
      · have hlt := example1_integral_lt_two_mul_of_pos hgam ht_pos
        linarith
    · intro hgam_ge
      have hgam : 0 < gam := lt_of_lt_of_le (by norm_num) hgam_ge
      rcases eq_or_lt_of_le hgam_ge with rfl | hgam_gt
      · exact ⟨hgam, 0, example1_isNormalizingBetaAE_half_zero.1⟩
      · refine ⟨hgam, ?_⟩
        set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L₁ revKlGenDerivInv gam t θ ∂Q
        have hΦ0_eq : Φ 0 = 2 * gam := example1_integral_at_zero hgam
        have hΦ0 : 1 ≤ Φ 0 := by linarith
        have hΦ2 : Φ (2 * gam) ≤ 1 := by
          have hpt : ∀ᵐ θ ∂Q, ermFDROptimalDensity L₁ revKlGenDerivInv gam (2 * gam) θ ≤ 1 := by
            filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
            rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₁ θ,
              div_le_one (by nlinarith [sq_pos_of_pos hθ])]
            nlinarith [sq_pos_of_pos hθ]
          calc Φ (2 * gam) ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
                integral_mono_ae (example1_integrable_optimalDensity hgam (by linarith))
                  (integrable_const 1) hpt
            _ = 1 := by simp [Measure.real]
        have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (2 * gam)) := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_
          have hdom_int : Integrable (fun θ : ℝ ↦ gam * (θ ^ 2)⁻¹) Q :=
            ((TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff
              (by norm_num) (by norm_num) 2).mpr (by norm_num)).const_mul gam
          refine tendsto_integral_of_dominated_convergence (fun θ : ℝ ↦ gam * (θ ^ 2)⁻¹)
            (fun n ↦ (measurable_ermFDROptimalDensity_revKl measurable_L1 gam (u n).1)
              |>.aestronglyMeasurable)
            hdom_int (fun n ↦ ?_) ?_
          · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
            have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
            have hu_lo : 0 ≤ (u n).1 := (Set.mem_Icc.mp (u n).2).1
            rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₁ θ,
              Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ hθ2 (by linarith : θ ^ 2 ≤ (u n).1 + θ ^ 2)) hgam.le
          · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
            have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
            have hx_lo : 0 ≤ x.1 := (Set.mem_Icc.mp x.2).1
            simp only [ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₁ θ]
            have hcont_t : ContinuousAt (fun t : ℝ ↦ gam / (t + θ ^ 2)) x.1 :=
              continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
            exact hcont_t.tendsto.comp ((continuous_subtype_val.tendsto x).comp hu)
        obtain ⟨t, ht_mem, ht_eq⟩ :=
          intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ 2 * gam) hΦ_cont ⟨hΦ2, hΦ0⟩
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht_mem.1 with rfl | hpos
          · linarith
          · exact hpos
        refine ⟨t, isNormalizingBetaAE_iff.mpr
          ⟨?_, example1_integrable_optimalDensity hgam ht_pos.le, ht_eq⟩⟩
        rw [(example1_aeValidBetaSet_eq_Ici hgam).1]
        exact Set.mem_Ici.mpr ht_pos.le
  have hA : permissibleLambdaSet Q L₁ revKlGenDerivInv = Set.Ioi (1 / 2) := by
    ext gam
    rw [mem_permissibleLambdaSet_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hgam, t, ht_norm_pt⟩
      obtain ⟨ht_mem, _, ht_norm⟩ := isNormalizingBeta_iff.mp ht_norm_pt
      rw [(example1_validBetaSet_eq_Ioi hgam).1, Set.mem_Ioi] at ht_mem
      have hlt := example1_integral_lt_two_mul_of_pos hgam ht_mem
      linarith
    · intro hgam_gt
      have hgam_ge : (1 / 2 : ℝ) ≤ gam := hgam_gt.le
      have hmem_ae : gam ∈ aePermissibleLambdaSet Q L₁ revKlGenDerivInv := by
        rw [hA_ae]; exact hgam_ge
      obtain ⟨hgam, t, ht_norm_ae⟩ := mem_aePermissibleLambdaSet_iff.mp hmem_ae
      obtain ⟨ht_ae, ht_int, ht_norm⟩ := isNormalizingBetaAE_iff.mp ht_norm_ae
      rw [(example1_aeValidBetaSet_eq_Ici hgam).1, Set.mem_Ici] at ht_ae
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht_ae with rfl | hpos
        · have hval := example1_integral_at_zero hgam
          linarith
        · exact hpos
      refine ⟨hgam, t, isNormalizingBeta_iff.mpr ⟨?_, ht_int, ht_norm⟩⟩
      rw [(example1_validBetaSet_eq_Ioi hgam).1]
      exact ht_pos
  exact ⟨hA, by rw [lambdaStar_def, hA, sInf_Ioi_eq], hA_ae,
    by rw [aeLambdaStar_def, hA_ae, csInf_Ici]⟩

/-- Exact characterization of the $Q$-a.e. permissible regularization-factor set
$\mathcal{A}_{\mathrm{a.e.}} = [1/2, \infty)$ for Example 1. -/
theorem example1_aePermissibleLambdaSet_eq_Ici :
    aePermissibleLambdaSet (gammaMeasure 3 2)
      (empiricalRisk example1Pred example1Loss example1Dataset)
      revKlGenDerivInv = Set.Ici (1 / 2) :=
  example1_permissibleLambdaSet_eq_Ioi.2.2.1

/-- **Exact optimal measure identification in Example 1**: at $\lambda = 1/2$ and $\beta = 0$, the
reverse-KL optimal measure $P_{Q, \boldsymbol{z}}^{(\mathrm{rKL}, 1/2)}$ equals
$\mathrm{Gamma}(1, 2)$. -/
theorem example1_optimalMeasure_eq_gammaMeasure_one_two :
    ermFDROptimalMeasure (gammaMeasure 3 2)
      (empiricalRisk example1Pred example1Loss example1Dataset)
      revKlGenDerivInv (1 / 2) 0 = gammaMeasure 1 2 := by
  have hmeas_d := measurable_ermFDROptimalDensity_revKl measurable_L1 (1 / 2) 0
  rw [ermFDROptimalMeasure_def, gammaMeasure, gammaMeasure,
    withDensity_mul_eq _ (TauCeti.Probability.measurable_gammaPDF 3 2) hmeas_d.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with θ hθ_ne
  rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
  · rw [gammaPDF_of_neg hneg, gammaPDF_of_neg hneg, zero_mul]
  · rw [gammaPDF, gammaPDF, gammaPDFReal_three_two_eq hpos.le,
      gammaPDFReal_one_two_eq hpos.le,
      ermFDROptimalDensity_revKlGenDerivInv _ (by norm_num : (0 : ℝ) < 1 / 2),
      empiricalRisk_example1Dataset, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hθ_ne]
    ring

private lemma integrable_log_gammaMeasure_three_two :
    Integrable (fun θ : ℝ ↦ Real.log θ) (gammaMeasure 3 2) := by
  set Q := gammaMeasure 3 2
  have h1 : Integrable (fun θ : ℝ ↦ θ) Q := by
    have h := TauCeti.Probability.integrable_pow_gammaMeasure
      (a := 3) (r := 2) (by norm_num) (by norm_num) 1
    simpa only [pow_one] using h
  have h2 : Integrable (fun θ : ℝ ↦ θ⁻¹) Q := by
    have h := (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff
      (a := 3) (r := 2) (by norm_num) (by norm_num) 1).mpr (by norm_num)
    simpa only [pow_one] using h
  refine (h1.add h2).mono' (Real.measurable_log.aemeasurable.aestronglyMeasurable) ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 1 θ with hge1 | hlt1
  · rw [abs_of_nonneg (Real.log_nonneg hge1)]
    have hlog_le : Real.log θ ≤ θ - 1 := Real.log_le_sub_one_of_pos hθ
    linarith [inv_pos.mpr hθ]
  · rw [abs_of_neg (Real.log_neg hθ hlt1), ← Real.log_inv]
    have hlog_le : Real.log θ⁻¹ ≤ θ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ)
    linarith

/-- **Unique global optimality of $\mathrm{Gamma}(1, 2)$ in Example 1**: over all probability
measures $P \ll \mathrm{Gamma}(3, 2)$ with `Integrable L₁ P`, $\mathrm{Gamma}(1, 2)$ is the
unique global minimizer of `ermFDRObjectiveFDiv L₁ revKlGen (gammaMeasure 3 2) (1 / 2)`. -/
theorem example1_optimalMeasure_isUniqueMinimizer :
    let Q := gammaMeasure 3 2
    let L₁ := empiricalRisk example1Pred example1Loss example1Dataset
    let Pstar := gammaMeasure 1 2
    Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveFDiv L₁ revKlGen Q (1 / 2) Pstar =
        (ermFDRObjective L₁ revKlGen Q (1 / 2) Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L₁ P →
        ermFDRObjectiveFDiv L₁ revKlGen Q (1 / 2) Pstar ≤
          ermFDRObjectiveFDiv L₁ revKlGen Q (1 / 2) P ∧
        (ermFDRObjectiveFDiv L₁ revKlGen Q (1 / 2) P =
          ermFDRObjectiveFDiv L₁ revKlGen Q (1 / 2) Pstar ↔ P = Pstar)) := by
  intro Q L₁ Pstar
  have hL₁ : ∀ θ : ℝ, L₁ θ = θ ^ 2 := empiricalRisk_example1Dataset
  have hL_meas : Measurable L₁ := measurable_L1
  have hdenom_pos : ∀ᵐ θ ∂Q, 0 < 0 + L₁ θ := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
    rw [hL₁ θ]
    linarith [sq_pos_of_pos hθ]
  have hr_int := example1_integrable_optimalDensity (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have hr_norm := example1_boundary_integral_eq_two.2.2
  have hLPstar : Integrable L₁ (ermFDROptimalMeasure Q L₁ revKlGenDerivInv (1 / 2) 0) := by
    rw [example1_optimalMeasure_eq_gammaMeasure_one_two,
      show L₁ = fun θ : ℝ ↦ θ ^ 2 from funext hL₁]
    exact TauCeti.Probability.integrable_pow_gammaMeasure (by norm_num) (by norm_num) 2
  have hfPstar : Integrable
      (fun θ ↦ revKlGen ((ermFDROptimalMeasure Q L₁ revKlGenDerivInv (1 / 2) 0).rnDeriv Q θ).toReal)
      Q := by
    have hr_meas := measurable_ermFDROptimalDensity_revKl measurable_L1 (1 / 2) 0
    have hr_nn : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L₁ revKlGenDerivInv (1 / 2) 0 θ :=
      hdenom_pos.mono fun θ hθ ↦
        ((ermFDROptimalDensity_revKlGenDerivInv_pos_iff L₁ (by norm_num) 0 θ).mpr hθ).le
    have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nn
    have hlog_int : Integrable (fun θ : ℝ ↦ Real.log 2 + 2 * Real.log θ) Q :=
      (integrable_const (Real.log 2)).add (integrable_log_gammaMeasure_three_two.const_mul 2)
    refine hlog_int.congr ?_
    filter_upwards [hrn, TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ_rn hθ_pos
    rw [hθ_rn, revKlGen_apply,
      ermFDROptimalDensity_revKlGenDerivInv _ (by norm_num : (0 : ℝ) < 1 / 2),
      empiricalRisk_example1Dataset, zero_add]
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
    rw [show (1 / 2 : ℝ) / θ ^ 2 = (2 * θ ^ 2)⁻¹ by field_simp [hθ_ne, h2_ne],
      Real.log_inv, neg_neg, Real.log_mul h2_ne (pow_ne_zero 2 hθ_ne), Real.log_pow]
    norm_num
  obtain ⟨hmem, _, hobj, hmin⟩ := ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer
    (by norm_num : (0 : ℝ) < 1 / 2) hL_meas hdenom_pos hr_int hr_norm hLPstar hfPstar
  rw [example1_optimalMeasure_eq_gammaMeasure_one_two] at hmem hobj hmin
  exact ⟨hmem, hobj, hmin⟩

/-! ### Section IV-F, Example 2 (`\label{Ex3_Type2}`, `Example3Type_II.tex`) -/

/-- **Boundary integral divergence for Example 2** (Equations `\label{EqProofT2Ex3Integral_s1}`–
`\label{EqProofT2Ex3Integral_s5}`): at $t^\star_{Q, \boldsymbol{z}} = 0$ with
$\boldsymbol{z} = ((1, 1))$,
$\int \frac{1}{\mathsf{L}_{\boldsymbol{z}}(\theta) - 0}\,\mathrm{d}Q(\theta) =
\int_0^\infty \frac{4\theta^2 e^{-2\theta}}{(\theta - 1)^2}\,\mathrm{d}\theta = \infty$. -/
theorem example2_boundary_lintegral_eq_top :
    let Q := gammaMeasure 3 2
    let L₂ := empiricalRisk example1Pred example1Loss example2Dataset
    (∫⁻ θ, ENNReal.ofReal (1 / (L₂ θ - 0)) ∂Q = ⊤) ∧
      (∫⁻ θ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) = ⊤) := by
  intro Q L₂
  have hIoo_top :
      ∫⁻ θ in Set.Ioo (1 : ℝ) 2,
        ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) = ⊤ := by
    have hnot_int : ¬ IntegrableOn (fun θ : ℝ ↦ ((θ - 1) ^ 2)⁻¹) (Set.Ioo 1 2) volume := by
      intro hint
      have hshift : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioo 0 1) volume := by
        have hmap : volume.map (fun u : ℝ ↦ u + 1) = volume :=
          (measurePreserving_add_right volume (1 : ℝ)).map_eq
        have hcomp : IntegrableOn ((fun θ : ℝ ↦ ((θ - 1) ^ 2)⁻¹) ∘ (fun u : ℝ ↦ u + 1))
            ((fun u : ℝ ↦ u + 1) ⁻¹' Set.Ioo 1 2) volume := by
          rw [← hmap] at hint
          exact (MeasureTheory.integrableOn_map_equiv (MeasurableEquiv.addRight (1 : ℝ))).mp hint
        have hpre : (fun u : ℝ ↦ u + 1) ⁻¹' Set.Ioo 1 2 = Set.Ioo 0 1 := by
          ext u
          simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith
        rw [hpre] at hcomp
        refine hcomp.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
        simp only [Function.comp_apply, add_sub_cancel_right]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.1.le,
          Real.rpow_natCast]
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hshift
      linarith
    have hlin_top : ∫⁻ θ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (((θ - 1) ^ 2)⁻¹) = ⊤ := by
      by_contra hne_top
      apply hnot_int
      refine ⟨(by fun_prop : Measurable (fun θ : ℝ ↦ ((θ - 1) ^ 2)⁻¹)).aestronglyMeasurable, ?_⟩
      have heq : (fun θ : ℝ ↦ ‖((θ - 1) ^ 2)⁻¹‖ₑ) = fun θ ↦ ENNReal.ofReal (((θ - 1) ^ 2)⁻¹) := by
        ext θ; exact Real.eNorm_of_nonneg (by positivity)
      rw [HasFiniteIntegral, heq]
      exact lt_top_iff_ne_top.mpr hne_top
    set c : ℝ := 4 * Real.exp (-4)
    have hc_pos : 0 < c := by positivity
    have hle : ∫⁻ θ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal c * ENNReal.ofReal (((θ - 1) ^ 2)⁻¹) ≤
        ∫⁻ θ in Set.Ioo (1 : ℝ) 2,
          ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) := by
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
      rw [← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : 0 < (θ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hθ.1)
      have hsq : (1 : ℝ) ≤ θ ^ 2 := by nlinarith [hθ.1]
      have hexp : Real.exp (-4) ≤ Real.exp (-2 * θ) := Real.exp_le_exp.mpr (by linarith [hθ.2])
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by dsimp [c]; nlinarith [Real.exp_pos (-4)]) (by positivity)
    rw [lintegral_const_mul _ (by fun_prop), hlin_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
    exact top_le_iff.mp hle
  have hIoi_top :
      ∫⁻ θ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) = ⊤ := by
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans zero_lt_one h.1
    exact top_le_iff.mp (hIoo_top ▸ lintegral_mono_set hsub)
  have hQ_top : ∫⁻ θ, ENNReal.ofReal (1 / (L₂ θ - 0)) ∂Q = ⊤ := by
    have hmeas_g : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (1 / (L₂ θ - 0))) :=
      (measurable_const.div (measurable_L2.sub measurable_const)).ennreal_ofReal
    have hcongr : ∫⁻ θ, ENNReal.ofReal (1 / (L₂ θ - 0)) ∂Q =
        ∫⁻ θ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) := by
      dsimp only [Q]
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 3 2,
        lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioi (0 : ℝ)))
          (TauCeti.Probability.measurable_gammaPDF 3 2) hmeas_g]
      refine setLIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      change ENNReal.ofReal (gammaPDFReal 3 2 θ) * ENNReal.ofReal (1 / (L₂ θ - 0)) = _
      rw [gammaPDFReal_three_two_eq hθ.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [L₂, empiricalRisk_example2Dataset, sub_zero]
      ring
    rw [hcongr, hIoi_top]
  exact ⟨hQ_top, hIoi_top⟩

/-- The boundary integrand $\theta \mapsto 1 / (\mathsf{L}_{\boldsymbol{z}}(\theta) - 0)$ is not
$Q$-integrable in Example 2. -/
theorem example2_not_integrableOn_boundary :
    ¬ Integrable
      (fun θ ↦ 1 / (empiricalRisk example1Pred example1Loss example2Dataset θ - 0))
      (gammaMeasure 3 2) := by
  intro hint
  have hlt := hint.2
  have heq : (fun θ : ℝ ↦
      ‖1 / (empiricalRisk example1Pred example1Loss example2Dataset θ - 0)‖ₑ) =
      fun θ ↦ ENNReal.ofReal (1 / (empiricalRisk example1Pred example1Loss example2Dataset θ -
        0)) := by
    ext θ
    refine Real.eNorm_of_nonneg ?_
    simp only [empiricalRisk_example2Dataset, sub_zero]
    positivity
  rw [HasFiniteIntegral, heq, example2_boundary_lintegral_eq_top.1] at hlt
  exact lt_irrefl ⊤ hlt

/-- Consequently, $t^\star_{Q, \boldsymbol{z}} = 0 \notin \mathcal{B}_{\mathrm{int}}$ in Example 2
for every $\lambda > 0$. -/
theorem example2_zero_notMem_integrableBetaSet {lam : ℝ} (hlam : 0 < lam) :
    (0 : ℝ) ∉ integrableBetaSet (gammaMeasure 3 2)
      (empiricalRisk example1Pred example1Loss example2Dataset)
      revKlGenDerivInv lam := by
  intro hmem
  have hint := (mem_integrableBetaSet_iff.mp hmem).2
  have hcongr : (fun θ ↦ 1 / (empiricalRisk example1Pred example1Loss example2Dataset θ - 0)) =
      fun θ ↦ lam⁻¹ * ermFDROptimalDensity
        (empiricalRisk example1Pred example1Loss example2Dataset) revKlGenDerivInv lam 0 θ := by
    ext θ
    rw [ermFDROptimalDensity_revKlGenDerivInv _ hlam]
    field_simp [hlam.ne']
    ring
  exact example2_not_integrableOn_boundary (hcongr ▸ hint.const_mul lam⁻¹)

private lemma example2_integrable_optimalDensity_of_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    Integrable
      (ermFDROptimalDensity (empiricalRisk example1Pred example1Loss example2Dataset)
        revKlGenDerivInv lam t)
      (gammaMeasure 3 2) := by
  have hmeas : AEStronglyMeasurable
      (ermFDROptimalDensity (empiricalRisk example1Pred example1Loss example2Dataset)
        revKlGenDerivInv lam t)
      (gammaMeasure 3 2) :=
    (measurable_ermFDROptimalDensity_revKl measurable_L2 lam t).aestronglyMeasurable
  refine (integrable_const (lam / t)).mono' hmeas ?_
  filter_upwards with θ
  rw [ermFDROptimalDensity_revKlGenDerivInv _ hlam, empiricalRisk_example2Dataset,
    Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hlam.le ht (by linarith [sq_nonneg (θ - 1)])

/-- Pointwise admissible multiplier set $\mathcal{B} = (0, \infty)$ and $t^\star = 0$ for
Example 2 for every $\lambda > 0$. -/
theorem example2_validBetaSet_eq_Ioi {lam : ℝ} (hlam : 0 < lam) :
    let Q := gammaMeasure 3 2
    let L₂ := empiricalRisk example1Pred example1Loss example2Dataset
    validBetaSet Q L₂ revKlGenDerivInv lam = Set.Ioi 0 ∧
      tStar Q L₂ revKlGenDerivInv lam = 0 := by
  intro Q L₂
  have hL₂ : ∀ θ : ℝ, L₂ θ = (θ - 1) ^ 2 := empiricalRisk_example2Dataset
  have hB : validBetaSet Q L₂ revKlGenDerivInv lam = Set.Ioi 0 := by
    ext t
    rw [mem_validBetaSet_iff, support_gammaMeasure_eq_Ici (by norm_num) (by norm_num),
      Set.mem_Ioi]
    constructor
    · intro ht
      have h1 := revKlGenDerivInv_pos_iff.mp (ht 1 (Set.mem_Ici.mpr zero_le_one))
      rw [hL₂ 1, div_lt_iff₀ hlam] at h1
      linarith
    · intro ht θ _
      rw [revKlGenDerivInv_pos_iff, div_lt_iff₀ hlam, hL₂ θ]
      linarith [sq_nonneg (θ - 1)]
  exact ⟨hB, by rw [tStar_def, hB, sInf_Ioi_eq]⟩

/-- $Q$-a.e. admissible multiplier set $\mathcal{B}_{\mathrm{a.e.}} = [0, \infty)$,
$t^\star_{\mathrm{a.e.}} = 0$, and integrable multiplier set
$\mathcal{B}_{\mathrm{int}} = (0, \infty)$ for Example 2 for every $\lambda > 0$. -/
theorem example2_aeValidBetaSet_eq_Ici {lam : ℝ} (hlam : 0 < lam) :
    let Q := gammaMeasure 3 2
    let L₂ := empiricalRisk example1Pred example1Loss example2Dataset
    aeValidBetaSet Q L₂ revKlGenDerivInv lam = Set.Ici 0 ∧
      aeTStar Q L₂ revKlGenDerivInv lam = 0 ∧
      integrableBetaSet Q L₂ revKlGenDerivInv lam = Set.Ioi 0 := by
  intro Q L₂
  have hL₂ : ∀ θ : ℝ, L₂ θ = (θ - 1) ^ 2 := empiricalRisk_example2Dataset
  have hB_ae : aeValidBetaSet Q L₂ revKlGenDerivInv lam = Set.Ici 0 := by
    ext t
    rw [mem_aeValidBetaSet_iff, Set.mem_Ici]
    constructor
    · intro ht
      by_contra hlt
      push Not at hlt
      set δ := min (1 : ℝ) (√(-t))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (neg_pos.mpr hlt))
      have hpos_m : 0 < Q (Set.Ioo (1 - δ) (1 + δ)) :=
        gammaMeasure_Ioo_pos (by norm_num) (by norm_num)
          (by linarith [min_le_left (1 : ℝ) (√(-t))]) (by linarith)
      have hne_zero : Q.restrict (Set.Ioo (1 - δ) (1 + δ)) ≠ 0 := by
        intro h0
        have h1 : (Q.restrict (Set.Ioo (1 - δ) (1 + δ))) Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at h1
        exact hpos_m.ne' h1
      have hnb : NeBot (ae (Q.restrict (Set.Ioo (1 - δ) (1 + δ)))) :=
        Filter.NeBot.mk fun hbot ↦ hne_zero (ae_eq_bot.mp hbot)
      obtain ⟨θ, hpos_θ, hθ_mem⟩ :=
        ((ae_restrict_of_ae ht).and
          (ae_restrict_mem (measurableSet_Ioo (a := 1 - δ) (b := 1 + δ)))).exists
      have hu := revKlGenDerivInv_pos_iff.mp hpos_θ
      rw [div_lt_iff₀ hlam, hL₂ θ] at hu
      have habs : |θ - 1| < √(-t) := by
        rw [abs_lt]
        exact ⟨by linarith [hθ_mem.1, min_le_right (1 : ℝ) (√(-t))],
          by linarith [hθ_mem.2, min_le_right (1 : ℝ) (√(-t))]⟩
      have hsq : (θ - 1) ^ 2 < -t := by
        calc (θ - 1) ^ 2 = |θ - 1| ^ 2 := (sq_abs _).symm
          _ < (√(-t)) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (θ - 1)]) habs
          _ = -t := Real.sq_sqrt (neg_pos.mpr hlt).le
      linarith
    · intro ht
      filter_upwards [Q.ae_ne 1] with θ hθ
      rw [revKlGenDerivInv_pos_iff, div_lt_iff₀ hlam, hL₂ θ]
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hθ)]
  have hB_int : integrableBetaSet Q L₂ revKlGenDerivInv lam = Set.Ioi 0 := by
    ext t
    rw [mem_integrableBetaSet_iff, hB_ae, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro ⟨ht_ge, hint⟩
      rcases eq_or_lt_of_le ht_ge with rfl | hpos
      · exact False.elim (example2_zero_notMem_integrableBetaSet hlam
          (mem_integrableBetaSet_iff.mpr ⟨by rw [hB_ae]; exact Set.mem_Ici.mpr le_rfl, hint⟩))
      · exact hpos
    · intro hpos
      exact ⟨hpos.le, example2_integrable_optimalDensity_of_pos hlam hpos⟩
  exact ⟨hB_ae, by rw [aeTStar_def, hB_ae, csInf_Ici], hB_int⟩

/-- Exact characterization of the permissible regularization-factor sets for Example 2:
$\mathcal{A} = \mathcal{A}_{\mathrm{a.e.}} = (0, \infty)$. -/
theorem example2_permissibleLambdaSet_eq_Ioi :
    let Q := gammaMeasure 3 2
    let L₂ := empiricalRisk example1Pred example1Loss example2Dataset
    permissibleLambdaSet Q L₂ revKlGenDerivInv = Set.Ioi 0 ∧
      aePermissibleLambdaSet Q L₂ revKlGenDerivInv = Set.Ioi 0 := by
  intro Q L₂
  have hL₂ : ∀ θ : ℝ, L₂ θ = (θ - 1) ^ 2 := empiricalRisk_example2Dataset
  have hA_sub : Set.Ioi 0 ⊆ permissibleLambdaSet Q L₂ revKlGenDerivInv := by
    intro gam hgam
    rw [Set.mem_Ioi] at hgam
    rw [mem_permissibleLambdaSet_iff]
    refine ⟨hgam, ?_⟩
    set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L₂ revKlGenDerivInv gam t θ ∂Q
    set c : ℝ := gam * Real.exp (-4)
    have hc_pos : 0 < c := by positivity
    set t₁ : ℝ := min 1 (c ^ 2)
    have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (sq_pos_of_pos hc_pos)
    have ht₁_le_one : t₁ ≤ 1 := min_le_left _ _
    have hsqrt_le : √t₁ ≤ c := by
      calc √t₁ ≤ √(c ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c := Real.sqrt_sq hc_pos.le
    have hΦ_t₁ : 1 ≤ Φ t₁ := by
      set r := √t₁
      have hr_pos : 0 < r := Real.sqrt_pos.mpr ht₁_pos
      have hr_le_one : r ≤ 1 := by
        calc r ≤ √1 := Real.sqrt_le_sqrt ht₁_le_one
          _ = 1 := Real.sqrt_one
      set h_val : ℝ := gam / (2 * t₁)
      set ind : ℝ → ℝ := Set.indicator (Set.Ioo 1 (1 + r)) (fun _ ↦ h_val)
      have hind_int : Integrable ind Q :=
        (integrable_const h_val).indicator measurableSet_Ioo
      have hind_le : ind ≤ᵐ[Q] ermFDROptimalDensity L₂ revKlGenDerivInv gam t₁ := by
        filter_upwards with θ
        by_cases hmem : θ ∈ Set.Ioo 1 (1 + r)
        · dsimp only [ind]
          rw [Set.indicator_of_mem hmem, ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₂ θ]
          have hsub_pos : 0 < θ - 1 := sub_pos.mpr hmem.1
          have hsub_lt : θ - 1 < r := by linarith [hmem.2]
          have hsq_lt : (θ - 1) ^ 2 < t₁ := by
            calc (θ - 1) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hsub_lt
              _ = t₁ := Real.sq_sqrt ht₁_pos.le
          exact div_le_div_of_nonneg_left hgam.le (by linarith [sq_nonneg (θ - 1)]) (by linarith)
        · dsimp only [ind]
          rw [Set.indicator_of_notMem hmem, ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₂ θ]
          positivity
      have hQ_Ioo : 2 * Real.exp (-4) * r ≤ (Q (Set.Ioo 1 (1 + r))).toReal := by
        have hlt_top : Q (Set.Ioo 1 (1 + r)) < ⊤ := measure_lt_top Q _
        rw [← ENNReal.ofReal_le_iff_le_toReal hlt_top.ne]
        dsimp only [Q]
        rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 3 2,
          withDensity_apply _ measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr fun _ (h : _ ∈ Set.Ioo 1 (1 + r)) ↦ lt_trans zero_lt_one h.1]
        have hvol_eq : ENNReal.ofReal (2 * Real.exp (-4) * r) =
            ∫⁻ _ in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal (2 * Real.exp (-4)) := by
          rw [setLIntegral_const, Real.volume_Ioo,
            show 1 + r - 1 = r by ring, ← ENNReal.ofReal_mul (by positivity)]
        rw [hvol_eq]
        refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
        rw [gammaPDF, gammaPDFReal_three_two_eq (lt_trans zero_lt_one hθ.1).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (1 : ℝ) ≤ θ ^ 2 := by nlinarith [hθ.1]
        have hexp : Real.exp (-4) ≤ Real.exp (-2 * θ) :=
          Real.exp_le_exp.mpr (by linarith [hθ.2, hr_le_one])
        nlinarith [Real.exp_pos (-4)]
      have hind_int_val : ∫ θ, ind θ ∂Q = h_val * (Q (Set.Ioo 1 (1 + r))).toReal := by
        dsimp only [ind]
        rw [integral_indicator measurableSet_Ioo, integral_const, Measure.real,
          Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      calc (1 : ℝ) ≤ c / r := by
            rw [le_div_iff₀ hr_pos]; linarith
        _ = h_val * (2 * Real.exp (-4) * r) := by
            have hr_ne : r ≠ 0 := hr_pos.ne'
            have hsq_r : r ^ 2 = t₁ := Real.sq_sqrt ht₁_pos.le
            dsimp [h_val, c]
            rw [← hsq_r]
            field_simp [hr_ne]
        _ ≤ h_val * (Q (Set.Ioo 1 (1 + r))).toReal :=
            mul_le_mul_of_nonneg_left hQ_Ioo (by dsimp [h_val]; positivity)
        _ = ∫ θ, ind θ ∂Q := hind_int_val.symm
        _ ≤ Φ t₁ :=
            integral_mono_ae hind_int
              (example2_integrable_optimalDensity_of_pos hgam ht₁_pos) hind_le
    set a := min t₁ gam
    have ha_pos : 0 < a := lt_min ht₁_pos hgam
    have ha_le_t₁ : a ≤ t₁ := min_le_left _ _
    have ha_le_gam : a ≤ gam := min_le_right _ _
    have hΦ_a : 1 ≤ Φ a := by
      refine le_trans hΦ_t₁ (integral_mono_ae
        (example2_integrable_optimalDensity_of_pos hgam ht₁_pos)
        (example2_integrable_optimalDensity_of_pos hgam ha_pos) ?_)
      filter_upwards with θ
      rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam,
        ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₂ θ]
      exact div_le_div_of_nonneg_left hgam.le (by linarith [sq_nonneg (θ - 1)])
        (by linarith [sq_nonneg (θ - 1)])
    have hΦ_gam : Φ gam ≤ 1 := by
      have hpt : ∀ᵐ θ ∂Q, ermFDROptimalDensity L₂ revKlGenDerivInv gam gam θ ≤ 1 := by
        filter_upwards with θ
        rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₂ θ,
          div_le_one (by linarith [sq_nonneg (θ - 1)])]
        linarith [sq_nonneg (θ - 1)]
      calc Φ gam ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
            integral_mono_ae (example2_integrable_optimalDensity_of_pos hgam hgam)
              (integrable_const 1) hpt
        _ = 1 := by simp [Measure.real]
    have hΦ_cont : ContinuousOn Φ (Set.Icc a gam) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      have hs_lo : a ≤ s := (Set.mem_Icc.mp hs).1
      refine ⟨ε * a ^ 2 / (2 * gam), by positivity, fun s' hs' hdist ↦ ?_⟩
      have hs'_lo : a ≤ s' := (Set.mem_Icc.mp hs').1
      have hpt : ∀ᵐ θ ∂Q,
          ‖ermFDROptimalDensity L₂ revKlGenDerivInv gam s' θ -
            ermFDROptimalDensity L₂ revKlGenDerivInv gam s θ‖ ≤ ε / 2 := by
        filter_upwards with θ
        have h1_pos : 0 < s' + (θ - 1) ^ 2 := by linarith [sq_nonneg (θ - 1)]
        have h2_pos : 0 < s + (θ - 1) ^ 2 := by linarith [sq_nonneg (θ - 1)]
        rw [ermFDROptimalDensity_revKlGenDerivInv _ hgam,
          ermFDROptimalDensity_revKlGenDerivInv _ hgam, hL₂ θ, Real.norm_eq_abs]
        have heq : gam / (s' + (θ - 1) ^ 2) - gam / (s + (θ - 1) ^ 2) =
            gam * (s - s') / ((s' + (θ - 1) ^ 2) * (s + (θ - 1) ^ 2)) := by
          field_simp [h1_pos.ne', h2_pos.ne']
          ring
        rw [heq, abs_div, abs_mul, abs_of_pos hgam, abs_of_pos (mul_pos h1_pos h2_pos),
          div_le_iff₀ (mul_pos h1_pos h2_pos)]
        have hdist' : |s - s'| < ε * a ^ 2 / (2 * gam) := by
          rwa [Real.dist_eq, abs_sub_comm] at hdist
        have hprod : a ^ 2 ≤ (s' + (θ - 1) ^ 2) * (s + (θ - 1) ^ 2) := by
          nlinarith [sq_nonneg (θ - 1)]
        calc gam * |s - s'| ≤ gam * (ε * a ^ 2 / (2 * gam)) :=
              mul_le_mul_of_nonneg_left hdist'.le hgam.le
          _ = ε / 2 * a ^ 2 := by field_simp [hgam.ne']
          _ ≤ ε / 2 * ((s' + (θ - 1) ^ 2) * (s + (θ - 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hprod (by linarith)
      dsimp [Φ]
      rw [Real.dist_eq, ← Real.norm_eq_abs,
        ← integral_sub
          (example2_integrable_optimalDensity_of_pos hgam (lt_of_lt_of_le ha_pos hs'_lo))
          (example2_integrable_optimalDensity_of_pos hgam (lt_of_lt_of_le ha_pos hs_lo))]
      calc ‖∫ θ, (ermFDROptimalDensity L₂ revKlGenDerivInv gam s' θ -
              ermFDROptimalDensity L₂ revKlGenDerivInv gam s θ) ∂Q‖
          ≤ ∫ θ, ‖ermFDROptimalDensity L₂ revKlGenDerivInv gam s' θ -
              ermFDROptimalDensity L₂ revKlGenDerivInv gam s θ‖ ∂Q :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ, (ε / 2) ∂Q :=
            integral_mono_ae
              ((example2_integrable_optimalDensity_of_pos hgam (lt_of_lt_of_le ha_pos hs'_lo)).sub
                (example2_integrable_optimalDensity_of_pos hgam
                  (lt_of_lt_of_le ha_pos hs_lo))).norm
              (integrable_const _) hpt
        _ = ε / 2 := by simp [Measure.real]
        _ < ε := half_lt_self hε
    obtain ⟨beta, hbeta_mem, hbeta_eq⟩ := intermediate_value_Icc' ha_le_gam hΦ_cont ⟨hΦ_gam, hΦ_a⟩
    have hbeta_pos : 0 < beta := lt_of_lt_of_le ha_pos hbeta_mem.1
    refine ⟨beta, isNormalizingBeta_iff.mpr
      ⟨?_, example2_integrable_optimalDensity_of_pos hgam hbeta_pos, hbeta_eq⟩⟩
    rw [(example2_validBetaSet_eq_Ioi hgam).1]
    exact hbeta_pos
  have hA : permissibleLambdaSet Q L₂ revKlGenDerivInv = Set.Ioi 0 :=
    Set.Subset.antisymm (permissibleLambdaSet_subset_Ioi Q L₂ _) hA_sub
  have hA_ae : aePermissibleLambdaSet Q L₂ revKlGenDerivInv = Set.Ioi 0 :=
    Set.Subset.antisymm (aePermissibleLambdaSet_subset_Ioi Q L₂ _)
      (hA ▸ permissibleLambdaSet_subset_aePermissibleLambdaSet Q L₂ _)
  exact ⟨hA, hA_ae⟩

/-- Exact characterization of the $Q$-a.e. permissible regularization-factor set
$\mathcal{A}_{\mathrm{a.e.}} = (0, \infty)$ for Example 2. -/
theorem example2_aePermissibleLambdaSet_eq_Ioi :
    aePermissibleLambdaSet (gammaMeasure 3 2)
      (empiricalRisk example1Pred example1Loss example2Dataset)
      revKlGenDerivInv = Set.Ioi 0 :=
  example2_permissibleLambdaSet_eq_Ioi.2

/-- Zero does not belong to $\mathcal{A}_{\mathrm{a.e.}}$ (nor $\mathcal{A}$) in Example 2, so the
normalization function $N_{Q, \boldsymbol{z}}$ is undefined at $0$. -/
theorem example2_zero_notMem_aePermissibleLambdaSet :
    let Q := gammaMeasure 3 2
    let L₂ := empiricalRisk example1Pred example1Loss example2Dataset
    (0 : ℝ) ∉ aePermissibleLambdaSet Q L₂ revKlGenDerivInv ∧
      (0 : ℝ) ∉ permissibleLambdaSet Q L₂ revKlGenDerivInv := by
  intro Q L₂
  rw [example2_permissibleLambdaSet_eq_Ioi.1, example2_aePermissibleLambdaSet_eq_Ioi]
  simp

/-! ### Section IV-E Remark Counterexample (`ISIT_2024a__Arxiv_V2.tex` Line 790) -/

/-- **Upper bound on the Hellinger optimal density integral under $\mathrm{Gamma}(5, 2)$**: for
$Q = \mathrm{Gamma}(5, 2)$, $L(\theta) = \theta^2$, and any $\lambda > 0$, whenever $\beta \in
\mathbb{R}$
lies in the Hellinger inverse-derivative domain $-(\beta + L(\theta))/\lambda < 1$ $Q$-almost
everywhere, the density $\theta \mapsto \dot{f}^{-1}(-(\beta + L(\theta))/\lambda) =
\left(\frac{\lambda}{\beta + \lambda + \theta^2}\right)^2$ is $Q$-integrable and satisfies
$\int \left(\frac{\lambda}{\beta + \lambda + \theta^2}\right)^2 \mathrm{d}Q(\theta) \le
\frac{2}{3}\lambda^2$. -/
theorem hellinger_gamma5_2_integral_le {lam beta : ℝ} (hlam : 0 < lam)
    (hdom : ∀ᵐ θ ∂(gammaMeasure 5 2),
      -(beta + empiricalRisk example1Pred example1Loss example1Dataset θ) / lam < 1) :
    let Q := gammaMeasure 5 2
    let L := empiricalRisk example1Pred example1Loss example1Dataset
    Integrable (ermFDROptimalDensity L hellingerGenDerivInv lam beta) Q ∧
      ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q ≤ (2 / 3) * lam ^ 2 := by
  intro Q L
  have hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + θ ^ 2 := by
    filter_upwards [hdom] with θ hθ
    rw [div_lt_iff₀ hlam, empiricalRisk_example1Dataset] at hθ
    linarith
  have hshift_nonneg : 0 ≤ beta + lam := by
    by_contra hlt
    push Not at hlt
    set δ := √(-(beta + lam))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
    have hpos_m : 0 < Q (Set.Ioo 0 δ) :=
      gammaMeasure_Ioo_pos (by norm_num) (by norm_num) le_rfl hδ_pos
    have hne_zero : Q.restrict (Set.Ioo 0 δ) ≠ 0 := by
      intro h0
      have h1 : (Q.restrict (Set.Ioo 0 δ)) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ] at h1
      exact hpos_m.ne' h1
    have hnb : NeBot (ae (Q.restrict (Set.Ioo 0 δ))) :=
      Filter.NeBot.mk fun hbot ↦ hne_zero (ae_eq_bot.mp hbot)
    obtain ⟨θ, hpos_θ, hθ_mem⟩ :=
      ((ae_restrict_of_ae hdenom_pos).and
        (ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := δ)))).exists
    have hsq : θ ^ 2 < -(beta + lam) := by
      calc θ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [hθ_mem.1]) hθ_mem.2
        _ = -(beta + lam) := Real.sq_sqrt (neg_pos.mpr hlt).le
    linarith
  have hinv4_int : Integrable (fun θ : ℝ ↦ (θ ^ 4)⁻¹) Q :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (by norm_num) (by norm_num) 4).mpr
      (by norm_num)
  have hinv4_val : ∫ θ, (θ ^ 4)⁻¹ ∂Q = 2 / 3 := by
    rw [TauCeti.Probability.integral_inv_pow_gammaMeasure two_pos 4 (by norm_num)]
    have h1 : Real.Gamma ((5 : ℝ) - (4 : ℕ)) = 1 := by
      rw [show (5 : ℝ) - (4 : ℕ) = 1 by norm_num, Real.Gamma_one]
    have h5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [h1, h5]
    norm_num
  have hmeas : AEStronglyMeasurable
      (ermFDROptimalDensity (empiricalRisk example1Pred example1Loss example1Dataset)
        hellingerGenDerivInv lam beta)
      Q :=
    (measurable_ermFDROptimalDensity_hellinger measurable_L1 lam beta).aestronglyMeasurable
  have hpt_le : ∀ᵐ θ ∂Q,
      ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ≤ lam ^ 2 * (θ ^ 4)⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 5 2] with θ hθ
    rw [ermFDROptimalDensity_hellingerGenDerivInv _ hlam]
    dsimp only [L]
    rw [empiricalRisk_example1Dataset]
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    have hdiv_le : lam / (beta + lam + θ ^ 2) ≤ lam / θ ^ 2 :=
      div_le_div_of_nonneg_left hlam.le hθ2 (by linarith)
    have hsq_le : (lam / (beta + lam + θ ^ 2)) ^ 2 ≤ (lam / θ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv_le 2
    convert hsq_le using 1
    ring
  have hint : Integrable (ermFDROptimalDensity L hellingerGenDerivInv lam beta) Q := by
    refine (hinv4_int.const_mul (lam ^ 2)).mono' hmeas ?_
    filter_upwards [hpt_le] with θ hle
    rw [Real.norm_of_nonneg (by rw [ermFDROptimalDensity_hellingerGenDerivInv _ hlam]; positivity)]
    exact hle
  have hint_le : ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q ≤
      (2 / 3) * lam ^ 2 := by
    calc ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q
        ≤ ∫ θ, lam ^ 2 * (θ ^ 4)⁻¹ ∂Q :=
          integral_mono_ae hint (hinv4_int.const_mul (lam ^ 2)) hpt_le
      _ = (2 / 3) * lam ^ 2 := by
          rw [integral_const_mul, hinv4_val]
          ring
  exact ⟨hint, hint_le⟩

/-- **Concrete counterexample to the Lemma 4 Hellinger remark (`ISIT_2024a__Arxiv_V2.tex:790`)**:
although the Hellinger inverse derivative $\dot{f}^{-1}(u) = (1 - u)^{-2}$ is nonnegative and
$\mathcal{B}$ is nonempty, on $Q = \mathrm{Gamma}(5, 2)$ with $L(\theta) = \theta^2$ and
$\lambda = 1$ (indeed for every $0 < \lambda < \sqrt{3/2}$), every $\beta \in \mathbb{R}$ in the
inverse-derivative domain $-(\beta + L(\theta))/\lambda < 1$ $Q$-a.e. has total integral strictly
less than $1$. Consequently, no normalizing multiplier $\beta \in \mathbb{R}$ exists at
$\lambda = 1$, $1 \notin \mathcal{A}$, and $\mathcal{A} \neq (0, \infty)$. -/
theorem hellinger_gamma5_2_no_solution_counterexample :
    let Q := gammaMeasure 5 2
    let L := empiricalRisk example1Pred example1Loss example1Dataset
    (∀ u : ℝ, 0 ≤ hellingerGenDerivInv u) ∧
      (validBetaSet Q L hellingerGenDerivInv 1).Nonempty ∧
      (∀ lam : ℝ, 0 < lam → lam < √(3 / 2) → ∀ beta : ℝ,
        (∀ᵐ θ ∂Q, -(beta + L θ) / lam < 1) →
        ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q < 1) ∧
      (¬ ∃ beta : ℝ,
        (∀ᵐ θ ∂Q, -(beta + L θ) / 1 < 1) ∧
        ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv 1 beta θ ∂Q = 1) ∧
      (1 : ℝ) ∉ permissibleLambdaSet Q L hellingerGenDerivInv ∧
      permissibleLambdaSet Q L hellingerGenDerivInv ≠ Set.Ioi 0 := by
  intro Q L
  have hnonneg : ∀ u : ℝ, 0 ≤ hellingerGenDerivInv u := fun u ↦ by
    rw [hellingerGenDerivInv_apply]; positivity
  have hB_ne : (validBetaSet Q L hellingerGenDerivInv 1).Nonempty := by
    refine ⟨0, mem_validBetaSet_iff.mpr fun θ hθ ↦ ?_⟩
    rw [support_gammaMeasure_eq_Ici (by norm_num) (by norm_num), Set.mem_Ici] at hθ
    rw [hellingerGenDerivInv_apply]
    dsimp only [L]
    rw [empiricalRisk_example1Dataset]
    have hpos : 0 < 1 - -(0 + θ ^ 2) / 1 := by nlinarith [sq_nonneg θ]
    exact sq_pos_of_pos (inv_pos.mpr hpos)
  have hlt_one : ∀ lam : ℝ, 0 < lam → lam < √(3 / 2) → ∀ beta : ℝ,
      (∀ᵐ θ ∂Q, -(beta + L θ) / lam < 1) →
      ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q < 1 := by
    intro lam hlam hlam_lt beta hdom
    have hle := (hellinger_gamma5_2_integral_le hlam hdom).2
    have hsq_lt : lam ^ 2 < 3 / 2 := by
      calc lam ^ 2 < (√(3 / 2)) ^ 2 := sq_lt_sq' (by linarith) hlam_lt
        _ = 3 / 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hno_one : ¬ ∃ beta : ℝ,
      (∀ᵐ θ ∂Q, -(beta + L θ) / 1 < 1) ∧
      ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv 1 beta θ ∂Q = 1 := by
    rintro ⟨beta, hdom, heq⟩
    have h1_lt : (1 : ℝ) < √(3 / 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hlt := hlt_one 1 zero_lt_one h1_lt beta hdom
    linarith
  have hnot_mem : (1 : ℝ) ∉ permissibleLambdaSet Q L hellingerGenDerivInv := by
    intro hmem
    obtain ⟨_, beta, hnorm⟩ := mem_permissibleLambdaSet_iff.mp hmem
    obtain ⟨hbeta_valid, _, hbeta_eq⟩ := isNormalizingBeta_iff.mp hnorm
    have hne : ∀ θ : ℝ, 0 ≤ θ → 1 + beta + θ ^ 2 ≠ 0 := by
      intro θ hθ heq
      have hpos := mem_validBetaSet_iff.mp hbeta_valid θ
        (by rw [support_gammaMeasure_eq_Ici (by norm_num) (by norm_num)]; exact hθ)
      rw [hellingerGenDerivInv_apply] at hpos
      dsimp only [L] at hpos
      rw [empiricalRisk_example1Dataset] at hpos
      have hzero : 1 - -(beta + θ ^ 2) / 1 = 0 := by linarith
      rw [hzero, inv_zero, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
    have h1beta_pos : 0 < 1 + beta := by
      by_contra hle
      push Not at hle
      have hnonneg' : 0 ≤ -1 - beta := by linarith
      apply hne (√(-1 - beta)) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hnonneg']
      ring
    have hdom : ∀ᵐ θ ∂Q, -(beta + L θ) / 1 < 1 := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      dsimp only [L]
      rw [empiricalRisk_example1Dataset, div_one]
      linarith [sq_nonneg θ]
    exact hno_one ⟨beta, hdom, hbeta_eq⟩
  have hA_ne : permissibleLambdaSet Q L hellingerGenDerivInv ≠ Set.Ioi 0 := by
    intro heq
    apply hnot_mem
    rw [heq]
    exact Set.mem_Ioi.mpr zero_lt_one
  exact ⟨hnonneg, hB_ne, hlt_one, hno_one, hnot_mem, hA_ne⟩

end Papers.arxiv_2402_00501
