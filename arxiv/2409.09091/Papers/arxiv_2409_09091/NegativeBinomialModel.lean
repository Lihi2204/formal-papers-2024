module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.KingmanBound
public import Papers.arxiv_2409_09091.FiltrationConditional
public import TauCeti.Probability.Distributions.Gamma.Poisson
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.Probability.Distributions.Poisson.Basic
import PaperLib.Analysis.DiscreteFractional.FactorialPower
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# The Negative Binomial Claims Reporting Model and Conditional Summation Identities

This module formalizes the analytical portion of Section 6 of Lindskog and Wüthrich
(`arXiv:2409.09091v1`): Kingman mean and Markov tail bounds showing Poisson reportings yield
negligible backlogs under non-degenerate capacity slack, the Gamma-Poisson negative binomial
reporting model (MGF, convolution aggregation, moments, coefficient of variation, and concrete
parametrization), and the closed-form conditional expectation
$\mathbb{E}[X \mid X + Y] = \frac{r_1}{r_1 + r_2}(X + Y)$ for independent negative binomial
variables sharing a success probability. The concrete joint runoff probability space witness
is constructed in `NegativeBinomialWitness`.

## Main declarations

- `Papers.«arxiv-2409.09091».integral_id_lindleyStationaryMeasure_poisson_le`,
  `Papers.«arxiv-2409.09091».measureReal_Ioi_lindleyStationaryMeasure_poisson_le`:
  Kingman mean backlog bound and Markov tail bound for the Poisson `D/G/1` stationary backlog.
- `Papers.«arxiv-2409.09091».negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».bind_gammaMeasure_poissonMeasure_negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».mgf_id_map_cast_negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».iIndepFun_hasLaw_sum_negativeBinomialMeasure`,
  `Papers.«arxiv-2409.09091».hasLaw_sum_range_cast_negativeBinomialMeasure`,
  `Papers.«arxiv-2409.09091».mgf_sum_range_cast_negativeBinomialMeasure`:
  Gamma-Poisson mixture, negative binomial MGF, and convolution closure.
- `Papers.«arxiv-2409.09091».integral_of_hasLaw_negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».variance_of_hasLaw_negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».cv_of_hasLaw_negBinSuccessProb`,
  `Papers.«arxiv-2409.09091».negBin_calibration_witness`:
  moments, coefficient of variation, and concrete numerical calibration.
- `Papers.«arxiv-2409.09091».condExp_natCast_left_eq_mul_add_of_negativeBinomial`,
  `Papers.«arxiv-2409.09091».condExp_natCast_right_eq_mul_add_of_negativeBinomial`:
  exact conditional expectation of one negative binomial summand given the sum.

## Source correspondence

- `Backlog_v5.tex:297-304` (`\label{rem:poisson_backlog}`):
  `integral_id_lindleyStationaryMeasure_poisson_le`.
- `Backlog_v5.tex:664-668`: `measureReal_Ioi_lindleyStationaryMeasure_poisson_le`.
- `Backlog_v5.tex:673-695`: `negBinSuccessProb`,
  `bind_gammaMeasure_poissonMeasure_negBinSuccessProb`, `mgf_id_map_cast_negBinSuccessProb`,
  `mgf_id_gammaMeasure_exp_sub_one`, `hasLaw_sum_range_cast_negativeBinomialMeasure`,
  `mgf_sum_range_cast_negativeBinomialMeasure`.
- `Backlog_v5.tex:696-722`: `integral_of_hasLaw_negBinSuccessProb`,
  `variance_of_hasLaw_negBinSuccessProb`, `cv_of_hasLaw_negBinSuccessProb`,
  `negBin_calibration_witness`.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Poisson Backlog Mean and Tail Bounds -/

section PoissonTailBound

/-- Kingman's `D/G/1` stationary mean backlog upper bound for Poisson-distributed reportings
with mean `μ > 0` and constant capacity `c > μ`. -/
theorem integral_id_lindleyStationaryMeasure_poisson_le {μ c : ℝ} (hμ : 0 < μ) (hc : μ < c) :
    let μS : Measure ℝ := (poissonMeasure μ.toNNReal).map (Nat.cast : ℕ → ℝ)
    let π : Measure ℝ := lindleyStationaryMeasure (μS.map (fun r ↦ r - c))
    ∫ w, w ∂π ≤ (1 / (c / μ - 1)) * (1 / 2) := by
  intro μS π
  have hS2 : MemLp id 2 μS := TauCeti.Probability.memLp_id_map_cast_poissonMeasure μ.toNNReal 2
  have hmean : ∫ s, s ∂μS = μ := by
    change ∫ s, s ∂Po(ℝ, μ.toNNReal) = μ
    rw [TauCeti.Probability.integral_id_map_cast_poissonMeasure, Real.coe_toNNReal μ hμ.le]
  have hvar : variance id μS = μ := by
    change variance id Po(ℝ, μ.toNNReal) = μ
    rw [TauCeti.Probability.variance_id_map_cast_poissonMeasure, Real.coe_toNNReal μ hμ.le]
  have hking := integral_id_lindleyStationaryMeasure_map_sub_le hS2 (c := c) (by linarith)
  rw [hmean, hvar] at hking
  have hcm : 0 < c - μ := sub_pos.mpr hc
  exact hking.trans_eq (by field_simp [hμ.ne', hcm.ne'])

/-- Markov tail inequality for the stationary backlog distribution under Poisson reportings with
mean `μ > 0` and constant capacity `c > μ`: `π(B > c) ≤ (1 / (c / μ - 1)) * (1 / (2 * c))`. -/
theorem measureReal_Ioi_lindleyStationaryMeasure_poisson_le {μ c : ℝ} (hμ : 0 < μ) (hc : μ < c) :
    let μS : Measure ℝ := (poissonMeasure μ.toNNReal).map (Nat.cast : ℕ → ℝ)
    let π : Measure ℝ := lindleyStationaryMeasure (μS.map (fun r ↦ r - c))
    π.real (Set.Ioi c) ≤ (1 / (c / μ - 1)) * (1 / (2 * c)) := by
  intro μS π
  have hc0 : 0 < c := lt_trans hμ hc
  have hS2 : MemLp id 2 μS := TauCeti.Probability.memLp_id_map_cast_poissonMeasure μ.toNNReal 2
  have hmean : ∫ s, s ∂μS = μ := by
    change ∫ s, s ∂Po(ℝ, μ.toNNReal) = μ
    rw [TauCeti.Probability.integral_id_map_cast_poissonMeasure, Real.coe_toNNReal μ hμ.le]
  have hint : Integrable id π :=
    integrable_id_lindleyStationaryMeasure_map_sub hS2 (c := c) (by rw [hmean]; exact hc)
  have hnonneg : 0 ≤ᵐ[π] (id : ℝ → ℝ) := by
    change ∀ᵐ w ∂π, 0 ≤ id w
    rw [ae_iff, show {w : ℝ | ¬ (0 : ℝ) ≤ id w} = Set.Iio 0 by ext w; simp]
    exact lindleyStationaryMeasure_Iio_zero _
  have hmarkov : c * π.real (Set.Ioi c) ≤ ∫ w, w ∂π :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun _ hx ↦ le_of_lt hx) hc0.le).trans
      (mul_meas_ge_le_integral_of_nonneg hnonneg hint c)
  have hdiv : π.real (Set.Ioi c) ≤ ((1 / (c / μ - 1)) * (1 / 2)) / c :=
    (le_div_iff₀' hc0).mpr (hmarkov.trans (integral_id_lindleyStationaryMeasure_poisson_le hμ hc))
  exact hdiv.trans_eq (by ring)

end PoissonTailBound

/-! ### 2. Gamma-Poisson Negative Binomial Model, MGF, Convolution, Moments, and Calibration -/

section NegativeBinomialModel

/-- Success probability `p = β / (β + 1)` corresponding to the Gamma-Poisson rate parameter
`β > 0`. -/
noncomputable def negBinSuccessProb (β : ℝ) : ℝ := β / (β + 1)

/-- Unapplied definitional equation for `negBinSuccessProb`. -/
theorem negBinSuccessProb_def : negBinSuccessProb = fun β : ℝ ↦ β / (β + 1) := by rfl

@[simp, grind =]
theorem negBinSuccessProb_apply (β : ℝ) : negBinSuccessProb β = β / (β + 1) := by rfl

/-- For `β > 0`, `negBinSuccessProb β` is strictly positive. -/
theorem negBinSuccessProb_pos {β : ℝ} (hβ : 0 < β) : 0 < negBinSuccessProb β := by
  rw [negBinSuccessProb_apply]; positivity

/-- For `β > 0`, `negBinSuccessProb β` is strictly less than `1`. -/
theorem negBinSuccessProb_lt_one {β : ℝ} (hβ : 0 < β) : negBinSuccessProb β < 1 := by
  rw [negBinSuccessProb_apply, div_lt_one (by positivity)]; linarith

private lemma one_sub_negBinSuccessProb {β : ℝ} (hβ : 0 < β) :
    1 - negBinSuccessProb β = 1 / (β + 1) := by
  rw [negBinSuccessProb_apply]; field_simp [show β + 1 ≠ 0 by positivity]; ring

private lemma negBinSuccessProb_div_one_sub {β : ℝ} (hβ : 0 < β) :
    negBinSuccessProb β / (1 - negBinSuccessProb β) = β := by
  rw [one_sub_negBinSuccessProb hβ, negBinSuccessProb_apply]
  field_simp [show β + 1 ≠ 0 by positivity]

/-- A Gamma-Poisson mixture with rate `Λ ~ Gamma(α, β)` produces the negative binomial law
`NegBin(α, β / (β + 1))`. -/
theorem bind_gammaMeasure_poissonMeasure_negBinSuccessProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (gammaMeasure α β).bind (fun lam ↦ poissonMeasure lam.toNNReal) =
      negativeBinomialMeasure α (negBinSuccessProb β) := by
  have h := TauCeti.Probability.bind_gammaMeasure_poissonMeasure hα
    (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ)
  rwa [negBinSuccessProb_div_one_sub hβ] at h

/-- Moment generating function of the negative binomial distribution parametrized by `(α, β)` on
its full natural exponential domain `x < log (β + 1)`. -/
theorem mgf_id_map_cast_negBinSuccessProb {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hx : x < Real.log (β + 1)) :
    mgf id ((negativeBinomialMeasure α (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) x =
      (β / (β - (Real.exp x - 1))) ^ α := by
  have hexp : Real.exp x < β + 1 := (Real.lt_log_iff_exp_lt (by positivity)).mp hx
  have hdom : (1 - negBinSuccessProb β) * Real.exp x < 1 := by
    rw [one_sub_negBinSuccessProb hβ, one_div, inv_mul_lt_one₀ (by positivity)]; exact hexp
  rw [TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hα
    (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le hdom]
  congr 1
  rw [one_sub_negBinSuccessProb hβ, negBinSuccessProb_apply]
  field_simp [show β + 1 ≠ 0 by positivity, show β - (Real.exp x - 1) ≠ 0 by linarith]
  ring

/-- Iterated Gamma moment generating function `𝔼[exp (Λ (e^x - 1))] = (β / (β - (e^x - 1))) ^ α`
for `Λ ~ Gamma(α, β)` and `x < log (β + 1)`. -/
theorem mgf_id_gammaMeasure_exp_sub_one {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x < Real.log (β + 1)) :
    mgf id (gammaMeasure α β) (Real.exp x - 1) = (β / (β - (Real.exp x - 1))) ^ α := by
  have hexp : Real.exp x < β + 1 := (Real.lt_log_iff_exp_lt (by positivity)).mp hx
  have hden : 0 < β - (Real.exp x - 1) := by linarith
  rw [TauCeti.Probability.mgf_id_gammaMeasure hα hβ (by linarith)]
  have hbase : 1 - (Real.exp x - 1) / β = (β / (β - (Real.exp x - 1)))⁻¹ := by
    field_simp [hβ.ne', hden.ne']
  rw [hbase, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

/-- Equality between the negative binomial MGF and the Gamma-mixed Poisson MGF
`𝔼[exp (Λ (e^x - 1))]` for `0 < α, 0 < β, x < log (β + 1)`. -/
theorem mgf_id_map_cast_negBin_eq_mgf_gammaMeasure {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x < Real.log (β + 1)) :
    mgf id ((negativeBinomialMeasure α (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) x =
      mgf id (gammaMeasure α β) (Real.exp x - 1) := by
  rw [mgf_id_map_cast_negBinSuccessProb hα.le hβ hx, mgf_id_gammaMeasure_exp_sub_one hα hβ hx]

/-- A finite sum of mutually independent `ℕ`-valued negative binomial random variables sharing
success probability `p ∈ (0, 1]` follows a negative binomial law with summed shape parameter. -/
theorem iIndepFun_hasLaw_sum_negativeBinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ι → Ω → ℕ} {α : ι → ℝ} {p : ℝ}
    (hindep : iIndepFun R P) (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset ι)
    (hα : ∀ j ∈ s, 0 ≤ α j) (hR : ∀ j ∈ s, HasLaw (R j) (negativeBinomialMeasure (α j) p) P) :
    HasLaw (fun ω ↦ ∑ j ∈ s, R j ω) (negativeBinomialMeasure (∑ j ∈ s, α j) p) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun j : s ↦ R j.1) P := hindep.precomp Subtype.val_injective
  have key : ∀ t : Finset s,
      HasLaw (fun ω ↦ ∑ j ∈ t, R j.1 ω) (negativeBinomialMeasure (∑ j ∈ t, α j.1) p) P := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, TauCeti.Probability.negativeBinomialMeasure_zero hp hp1]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | insert i t hi ih =>
      have hαi : 0 ≤ α i.1 := hα i.1 i.2
      have hαt : 0 ≤ ∑ j ∈ t, α j.1 := Finset.sum_nonneg fun j _ ↦ hα j.1 j.2
      have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hαi hp hp1
      have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hαt hp hp1
      have hind : IndepFun (R i.1) (fun ω ↦ ∑ j ∈ t, R j.1 ω) P :=
        (show (∑ j ∈ t, fun ω ↦ R j.1 ω) = fun ω ↦ ∑ j ∈ t, R j.1 ω by ext ω; simp) ▸
          (hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hR j.1 j.2).aemeasurable) hi).symm
      have hadd := hind.hasLaw_add (hR i.1 i.2) ih
      have hfun : (R i.1 + fun ω ↦ ∑ j ∈ t, R j.1 ω) = fun ω ↦ ∑ j ∈ insert i t, R j.1 ω := by
        ext ω; simp [Finset.sum_insert hi]
      rwa [hfun, TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure hαi hαt,
        ← Finset.sum_insert (f := fun j : s ↦ α j.1) hi] at hadd
  rw [show (fun ω ↦ ∑ j ∈ s, R j ω) = fun ω ↦ ∑ j ∈ s.attach, R j.1 ω from
    funext fun ω ↦ (Finset.sum_attach s (fun j ↦ R j ω)).symm, ← Finset.sum_attach s α]
  exact key s.attach

/-- Convolution aggregation of `J + 1` independent `NegBin(α_j, β)` claims counts cast to `ℝ`. -/
theorem hasLaw_sum_range_cast_negativeBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ℕ → Ω → ℕ} {α : ℕ → ℝ} {β : ℝ} (J : ℕ)
    (hindep : iIndepFun R P) (hβ : 0 < β)
    (hα : ∀ j ∈ Finset.range (J + 1), 0 ≤ α j)
    (hR : ∀ j ∈ Finset.range (J + 1),
      HasLaw (R j) (negativeBinomialMeasure (α j) (negBinSuccessProb β)) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (J + 1), (R j ω : ℝ))
      ((negativeBinomialMeasure (∑ j ∈ Finset.range (J + 1), α j)
        (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) P := by
  have hsum := iIndepFun_hasLaw_sum_negativeBinomialMeasure hindep (negBinSuccessProb_pos hβ)
    (negBinSuccessProb_lt_one hβ).le (Finset.range (J + 1)) hα hR
  simpa only [Nat.cast_sum] using
    (hasLaw_map (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp hsum

/-- Product MGF identity for a finite sum of independent `NegBin(α_j, β)` variables for
`x < log (β + 1)`. -/
theorem mgf_sum_range_cast_negativeBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ℕ → Ω → ℕ} {α : ℕ → ℝ} {β x : ℝ} (J : ℕ)
    (hindep : iIndepFun R P) (hβ : 0 < β)
    (hα : ∀ j ∈ Finset.range (J + 1), 0 ≤ α j)
    (hR : ∀ j ∈ Finset.range (J + 1),
      HasLaw (R j) (negativeBinomialMeasure (α j) (negBinSuccessProb β)) P)
    (hx : x < Real.log (β + 1)) :
    mgf (fun ω ↦ ∑ j ∈ Finset.range (J + 1), (R j ω : ℝ)) P x =
      ∏ j ∈ Finset.range (J + 1), mgf (fun ω ↦ (R j ω : ℝ)) P x ∧
    mgf (fun ω ↦ ∑ j ∈ Finset.range (J + 1), (R j ω : ℝ)) P x =
      (β / (β - (Real.exp x - 1))) ^ (∑ j ∈ Finset.range (J + 1), α j) := by
  have hsub : iIndepFun (fun j : Finset.range (J + 1) ↦ fun ω ↦ (R j ω : ℝ)) P :=
    (hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ))
      fun _ ↦ (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))).precomp Subtype.val_injective
  have hmgf_prod : mgf (fun ω ↦ ∑ j ∈ Finset.range (J + 1), (R j ω : ℝ)) P x =
      ∏ j ∈ Finset.range (J + 1), mgf (fun ω ↦ (R j ω : ℝ)) P x := by
    have h1 := hsub.mgf_sum₀ (t := x)
      (fun j ↦ (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
        (hR j j.2).aemeasurable) Finset.univ
    rw [show (∑ j : Finset.range (J + 1), fun ω ↦ (R j.1 ω : ℝ)) =
        fun ω ↦ ∑ j ∈ Finset.range (J + 1), (R j ω : ℝ) by
      ext ω; rw [Finset.sum_apply, ← Finset.sum_coe_sort (Finset.range (J + 1))
        fun j ↦ (R j ω : ℝ)]] at h1
    rwa [Finset.prod_coe_sort (Finset.range (J + 1)) (fun j ↦ mgf (fun ω ↦ (R j ω : ℝ)) P x)]
      at h1
  have hlaw := hasLaw_sum_range_cast_negativeBinomialMeasure J hindep hβ hα hR
  refine ⟨hmgf_prod, ?_⟩
  rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq]
  exact mgf_id_map_cast_negBinSuccessProb (Finset.sum_nonneg hα) hβ hx

/-- Expectation of a real-cast `NegBin(α, β / (β + 1))` random variable is `α / β`. -/
theorem integral_of_hasLaw_negBinSuccessProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure α (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) P)
    (hα : 0 ≤ α) (hβ : 0 < β) :
    P[X] = α / β := by
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure hX hα
      (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le,
    one_sub_negBinSuccessProb hβ, negBinSuccessProb_apply]
  field_simp [show β + 1 ≠ 0 by positivity]

/-- Variance of a real-cast `NegBin(α, β / (β + 1))` random variable is
`α / β + α / β ^ 2 = P[X] * (1 + 1 / β)`. -/
theorem variance_of_hasLaw_negBinSuccessProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure α (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) P)
    (hα : 0 ≤ α) (hβ : 0 < β) :
    variance X P = α / β + α / β ^ 2 ∧ variance X P = P[X] * (1 + 1 / β) := by
  have hvar := TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure hX hα
    (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le
  rw [one_sub_negBinSuccessProb hβ, negBinSuccessProb_apply] at hvar
  have h1 : variance X P = α / β + α / β ^ 2 := by
    rw [hvar]; field_simp [show β + 1 ≠ 0 by positivity, hβ.ne']
  exact ⟨h1, by rw [h1, integral_of_hasLaw_negBinSuccessProb hX hα hβ]; field_simp [hβ.ne']⟩

/-- Coefficient of variation of a positive-shape `NegBin(α, β / (β + 1))` random variable:
`√Var[X] / 𝔼[X] = √(β / α + 1 / α) = √(1 / 𝔼[X] + (1 / β) / 𝔼[X])`. -/
theorem cv_of_hasLaw_negBinSuccessProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure α (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) P)
    (hα : 0 < α) (hβ : 0 < β) :
    Real.sqrt (variance X P) / P[X] = Real.sqrt (β / α + 1 / α) ∧
      Real.sqrt (variance X P) / P[X] = Real.sqrt (1 / P[X] + (1 / β) / P[X]) := by
  have hmean := integral_of_hasLaw_negBinSuccessProb hX hα.le hβ
  have hmean_pos : 0 < P[X] := by rw [hmean]; positivity
  have ⟨hvar1, _⟩ := variance_of_hasLaw_negBinSuccessProb hX hα.le hβ
  have hsqrt : Real.sqrt (variance X P) / P[X] = Real.sqrt (variance X P / P[X] ^ 2) := by
    conv_lhs => rhs; rw [← Real.sqrt_sq hmean_pos.le]
    rw [← Real.sqrt_div (variance_nonneg X P)]
  have halg1 : variance X P / P[X] ^ 2 = β / α + 1 / α := by
    rw [hvar1, hmean]; field_simp [hα.ne', hβ.ne']
  have halg2 : β / α + 1 / α = 1 / P[X] + (1 / β) / P[X] := by
    rw [hmean]; field_simp [hα.ne', hβ.ne']
  exact ⟨hsqrt.trans (congrArg Real.sqrt halg1),
    hsqrt.trans (congrArg Real.sqrt (halg1.trans halg2))⟩

/-- Concrete parameter calibration check: `α = 2`, `β = 2 / 1000`, `α_vec = ![1, 3/5, 3/10, 1/10]`
(`J = 3`), mean `1000`, `0.70 < CV < 0.71`, and `c = 1.2 * 1000 = 1200`. -/
theorem negBin_calibration_witness :
    let α : ℝ := 2
    let β : ℝ := 2 / 1000
    let α_vec : Fin 4 → ℝ := ![1, 3 / 5, 3 / 10, 1 / 10]
    let cv : ℝ := Real.sqrt (β / α + 1 / α)
    let μ : ℝ := α / β
    let c : ℝ := 1.2 * μ
    (∑ j : Fin 4, α_vec j = α) ∧
      (α_vec 0 / β, α_vec 1 / β, α_vec 2 / β, α_vec 3 / β) = (500, 300, 150, 50) ∧
      μ = 1000 ∧ (0.70 < cv ∧ cv < 0.71) ∧ c = 1200 := by
  intro α β α_vec cv μ c
  refine ⟨by norm_num [α_vec, α, Fin.sum_univ_four], by norm_num [α_vec, β],
    by norm_num [μ, α, β], ⟨?_, ?_⟩, by norm_num [c, μ, α, β]⟩
  · rw [show (0.70 : ℝ) = Real.sqrt (0.70 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [β, α])
  · rw [show (0.71 : ℝ) = Real.sqrt (0.71 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num [β, α]) (by norm_num [β, α])

end NegativeBinomialModel

/-! ### 3. Closed-Form Conditional Expectation of Independent Negative Binomial Summands -/

section NegBinCondExp

private lemma sum_natCast_mul_multichoose {R : Type*} [CommRing R] [BinomialRing R]
    (r₁ r₂ : R) (k : ℕ) :
    (r₁ + r₂) *
        ∑ i ∈ Finset.range (k + 1),
          (i : R) * Ring.multichoose r₁ i * Ring.multichoose r₂ (k - i) =
      r₁ * (k : R) * Ring.multichoose (r₁ + r₂) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
    have hterm (m : ℕ) (_ : m ∈ Finset.range (k + 1)) :
        ((m + 1 : ℕ) : R) * Ring.multichoose r₁ (m + 1) * Ring.multichoose r₂ (k + 1 - (m + 1)) =
          r₁ * (Ring.multichoose r₁ m * Ring.multichoose r₂ (k - m)) +
            (m : R) * Ring.multichoose r₁ m * Ring.multichoose r₂ (k - m) := by
      have hm1 : ((m + 1 : ℕ) : R) * Ring.multichoose r₁ (m + 1) =
          Ring.multichoose r₁ m * (r₁ + (m : R)) := by
        simpa [nsmul_eq_mul] using TauCeti.Ring.add_one_nsmul_multichoose_add_one r₁ m
      rw [show k + 1 - (m + 1) = k - m by omega, hm1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Ring.multichoose_add_eq_sum_range, mul_add, ih]
    have hsucc : ((k + 1 : ℕ) : R) * Ring.multichoose (r₁ + r₂) (k + 1) =
        Ring.multichoose (r₁ + r₂) k * (r₁ + r₂ + (k : R)) := by
      simpa [nsmul_eq_mul] using TauCeti.Ring.add_one_nsmul_multichoose_add_one (r₁ + r₂) k
    calc
      (r₁ + r₂) * (r₁ * Ring.multichoose (r₁ + r₂) k) +
          r₁ * (k : R) * Ring.multichoose (r₁ + r₂) k
          = r₁ * (Ring.multichoose (r₁ + r₂) k * (r₁ + r₂ + (k : R))) := by ring
      _ = r₁ * (((k + 1 : ℕ) : R) * Ring.multichoose (r₁ + r₂) (k + 1)) := by rw [← hsucc]
      _ = r₁ * ((k + 1 : ℕ) : R) * Ring.multichoose (r₁ + r₂) (k + 1) := by ring

/-- Exact conditional expectation `𝔼[X | X + Y] = (r₁ / (r₁ + r₂)) * (X + Y)` for independent
negative binomial counts `X ~ NegBin(r₁, p)` and `Y ~ NegBin(r₂, p)` sharing `p ∈ (0, 1]`. -/
theorem condExp_natCast_left_eq_mul_add_of_negativeBinomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ} {r₁ r₂ p : ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hX : HasLaw X (negativeBinomialMeasure r₁ p) P)
    (hY : HasLaw Y (negativeBinomialMeasure r₂ p) P)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp : 0 < p) (hp1 : p ≤ 1) :
    P[(fun ω ↦ (X ω : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ ((X ω + Y ω : ℕ) : ℝ)) inferInstance] =ᵐ[P]
      fun ω ↦ (r₁ / (r₁ + r₂)) * ((X ω + Y ω : ℕ) : ℝ) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁.le hp hp1
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₂.le hp hp1
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S : Ω → ℕ := fun ω ↦ X ω + Y ω
  have hSm : Measurable S := hXm.add hYm
  have hcomap :
      MeasurableSpace.comap (fun ω ↦ ((X ω + Y ω : ℕ) : ℝ)) inferInstance =
        MeasurableSpace.comap S inferInstance := by
    change MeasurableSpace.comap ((Nat.cast : ℕ → ℝ) ∘ S) inferInstance = _
    rw [← MeasurableSpace.comap_comp, MeasurableEmbedding.natCast.comap_eq]
  rw [hcomap]
  have hS_law : HasLaw S (negativeBinomialMeasure (r₁ + r₂) p) P := by
    have h := hXY.hasLaw_add hX hY
    rwa [TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure hr₁.le hr₂.le]
      at h
  have hcast : ∀ {r} {Z : Ω → ℕ}, 0 ≤ r → HasLaw Z (negativeBinomialMeasure r p) P →
      Integrable (fun ω ↦ (Z ω : ℝ)) P := fun {r} {Z} _ hZ ↦
    ((hasLaw_map (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp
      hZ).integrable (memLp_one_iff_integrable.mp
        (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1))
  have hIntX : Integrable (fun ω ↦ (X ω : ℝ)) P := hcast hr₁.le hX
  have hIntG : Integrable (fun ω ↦ (r₁ / (r₁ + r₂)) * (S ω : ℝ)) P :=
    (hcast (add_pos hr₁ hr₂).le hS_law).const_mul (r₁ / (r₁ + r₂))
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap S inferInstance]
      (fun ω ↦ (r₁ / (r₁ + r₂)) * (S ω : ℝ)) P :=
    (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_iff_comap_le.mpr le_rfl)).const_mul _).aestronglyMeasurable
  symm
  refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hSm hIntX hIntG hgm
    fun k ↦ ?_
  have hfiber : S ⁻¹' {k} = ⋃ i ∈ Finset.range (k + 1), (X ⁻¹' {i} ∩ Y ⁻¹' {k - i}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_range, S]
    exact ⟨fun h ↦ ⟨X ω, by omega, ⟨rfl, by omega⟩⟩, fun ⟨i, _, hXω, hYω⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      fun i ↦ X ⁻¹' {i} ∩ Y ⁻¹' {k - i} := fun i _ j _ hij ↦
    Set.disjoint_iff.mpr fun _ ⟨⟨hiω, _⟩, ⟨hjω, _⟩⟩ ↦ hij (hiω.symm.trans hjω)
  have hmeas_piece : ∀ i ∈ Finset.range (k + 1), MeasurableSet (X ⁻¹' {i} ∩ Y ⁻¹' {k - i}) :=
    fun i _ ↦ (hXm (measurableSet_singleton i)).inter (hYm (measurableSet_singleton (k - i)))
  have hLHS :
      ∫ ω in S ⁻¹' {k}, (r₁ / (r₁ + r₂)) * (S ω : ℝ) ∂P =
        ((r₁ / (r₁ + r₂)) * (k : ℝ)) * (P.real (S ⁻¹' {k})) := by
    have hcongr : Set.EqOn (fun ω ↦ (r₁ / (r₁ + r₂)) * (S ω : ℝ))
        (fun _ ↦ (r₁ / (r₁ + r₂)) * (k : ℝ)) (S ⁻¹' {k}) := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; dsimp only; rw [hω]
    rw [setIntegral_congr_fun (hSm (measurableSet_singleton k)) hcongr, setIntegral_const,
      smul_eq_mul, mul_comm]
  have hRHS :
      ∫ ω in S ⁻¹' {k}, (X ω : ℝ) ∂P =
        ∑ i ∈ Finset.range (k + 1), (i : ℝ) * (P.real (X ⁻¹' {i} ∩ Y ⁻¹' {k - i})) := by
    rw [hfiber, integral_biUnion_finset (Finset.range (k + 1)) hmeas_piece hdisj
      fun _ _ ↦ hIntX.integrableOn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcongr : Set.EqOn (fun ω ↦ (X ω : ℝ)) (fun _ ↦ (i : ℝ))
        (X ⁻¹' {i} ∩ Y ⁻¹' {k - i}) := fun ω hω ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω
      dsimp only; rw [hω.1]
    rw [setIntegral_congr_fun (hmeas_piece i hi) hcongr,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hPS : P.real (S ⁻¹' {k}) = negativeBinomialWeightReal (r₁ + r₂) p k := by
    have h := hS_law.measureReal_eq (p := fun n ↦ n = k) (measurableSet_singleton k)
    change P.real (S ⁻¹' {k}) = (negativeBinomialMeasure (r₁ + r₂) p).real {k} at h
    rw [h, TauCeti.Probability.negativeBinomialMeasure_real_singleton (add_pos hr₁ hr₂).le hp hp1]
  have hPXY (i : ℕ) :
      P.real (X ⁻¹' {i} ∩ Y ⁻¹' {k - i}) =
        negativeBinomialWeightReal r₁ p i * negativeBinomialWeightReal r₂ p (k - i) := by
    rw [measureReal_def, hXY.measure_inter_preimage_eq_mul {i} {k - i} (measurableSet_singleton i)
      (measurableSet_singleton (k - i)), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have h1 := hX.measureReal_eq (p := fun n ↦ n = i) (measurableSet_singleton i)
    have h2 := hY.measureReal_eq (p := fun n ↦ n = k - i) (measurableSet_singleton (k - i))
    change P.real (X ⁻¹' {i}) = (negativeBinomialMeasure r₁ p).real {i} at h1
    change P.real (Y ⁻¹' {k - i}) = (negativeBinomialMeasure r₂ p).real {k - i} at h2
    rw [h1, h2, TauCeti.Probability.negativeBinomialMeasure_real_singleton hr₁.le hp hp1,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr₂.le hp hp1]
  rw [hLHS, hRHS, hPS]
  simp_rw [hPXY, TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr₁.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr₂.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (add_pos hr₁ hr₂).le]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (i : ℝ) * ((Ring.multichoose r₁ i * Real.rpow p r₁ * (1 - p) ^ i) *
        (Ring.multichoose r₂ (k - i) * Real.rpow p r₂ * (1 - p) ^ (k - i))) =
        ((i : ℝ) * Ring.multichoose r₁ i * Ring.multichoose r₂ (k - i)) *
          (Real.rpow p (r₁ + r₂) * (1 - p) ^ k) := by
    rw [Finset.mem_range] at hi
    have hpow : Real.rpow p r₁ * Real.rpow p r₂ = Real.rpow p (r₁ + r₂) := by
      change p ^ r₁ * p ^ r₂ = p ^ (r₁ + r₂)
      exact (Real.rpow_add hp r₁ r₂).symm
    calc
      (i : ℝ) * ((Ring.multichoose r₁ i * Real.rpow p r₁ * (1 - p) ^ i) *
          (Ring.multichoose r₂ (k - i) * Real.rpow p r₂ * (1 - p) ^ (k - i)))
          = ((i : ℝ) * Ring.multichoose r₁ i * Ring.multichoose r₂ (k - i)) *
            ((Real.rpow p r₁ * Real.rpow p r₂) * ((1 - p) ^ i * (1 - p) ^ (k - i))) := by ring
      _ = _ := by rw [hpow, ← pow_add, show i + (k - i) = k by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hrsum : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
  have hcoef :
      ∑ i ∈ Finset.range (k + 1),
          (i : ℝ) * Ring.multichoose r₁ i * Ring.multichoose r₂ (k - i) =
        (r₁ / (r₁ + r₂)) * (k : ℝ) * Ring.multichoose (r₁ + r₂) k := by
    rw [← mul_div_cancel_left₀ (∑ i ∈ Finset.range (k + 1), _) hrsum,
      sum_natCast_mul_multichoose r₁ r₂ k]; ring
  rw [hcoef]; ring

/-- Symmetric closed-form conditional expectation `𝔼[Y | X + Y] = (r₂ / (r₁ + r₂)) * (X + Y)`
for independent negative binomial counts `X ~ NegBin(r₁, p)` and `Y ~ NegBin(r₂, p)`. -/
theorem condExp_natCast_right_eq_mul_add_of_negativeBinomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ} {r₁ r₂ p : ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hX : HasLaw X (negativeBinomialMeasure r₁ p) P)
    (hY : HasLaw Y (negativeBinomialMeasure r₂ p) P)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp : 0 < p) (hp1 : p ≤ 1) :
    P[(fun ω ↦ (Y ω : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ ((X ω + Y ω : ℕ) : ℝ)) inferInstance] =ᵐ[P]
      fun ω ↦ (r₂ / (r₁ + r₂)) * ((X ω + Y ω : ℕ) : ℝ) := by
  have h := condExp_natCast_left_eq_mul_add_of_negativeBinomial hYm hXm hXY.symm
    hY hX hr₂ hr₁ hp hp1
  rw [show (fun ω ↦ ((Y ω + X ω : ℕ) : ℝ)) = fun ω ↦ ((X ω + Y ω : ℕ) : ℝ) from
    funext fun ω ↦ by rw [Nat.add_comm]] at h
  filter_upwards [h] with ω hω
  rw [hω, Nat.add_comm (Y ω) (X ω), add_comm r₂ r₁]

end NegBinCondExp

end Papers.arxiv_2409_09091

