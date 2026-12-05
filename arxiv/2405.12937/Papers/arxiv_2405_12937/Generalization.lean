module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Baiocchi, Asmad Razzaque,
   "Asymptotic analysis of sum-rate under SIC", arXiv:2405.12937 (v2),
   https://arxiv.org/abs/2405.12937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.OrderStatAsymptotics
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Papers.arxiv_2405_12937.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Quantile

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Generalized Fading Analysis for SIC Sum-Rate

This module formalizes Section V (Generalization) of Andrea Baiocchi and Asmad Razzaque,
*"Asymptotic analysis of sum-rate under SIC"* (`arXiv:2405.12937v2`), extending the Rayleigh fading
SIC sum-rate analysis to general nonnegative channel gain laws under standard Lean axioms. All
indices on `Fin n` are 0-based.

## Main declarations

- Generalized channel law & outage calibration (Section V): `generalCCDF`,
  `generalCCDF_def`, `generalCCDF_nonneg`, `generalCCDF_le_one`, `generalCCDF_antitone`,
  `generalInvCCDF`, `generalInvCCDF_def`, `generalInvCCDF_antitoneOn`,
  `generalInvCCDF_expMeasure`, `generalOutageConst`, `generalOutageConst_def`,
  `generalOutageConst_eq_generalInvCCDF`, `generalOutageConst_expMeasure`,
  `measureReal_general_snr_ge`, `measureReal_general_snr_ge_of_continuous_cdf`, `scov`, `scov_def`.
- Order statistics, SNIR rearrangement, and mean inequality: `orderStatMean`,
  `orderStatMean_def`, `orderStatMean_eq_betaIntegral`, `orderStatMean_eq_choose`,
  `orderStatMean_eq_iid`, `generalSicSNIR_ge_iff`, `generalMeanLHS`, `generalMeanLHS_def`.
- Asymptotic regime & Binomial CLT: `tendsto_orderStatMean`,
  `inv_alpha_mul_sum_orderStatMean_eq_binomial_tail`,
  `inv_alpha_mul_sum_filter_orderStatMean_eq_binomial_tail`, `tendsto_binomial_clt`,
  `tendsto_binomial_tail_limits`, `generalLimitLHS`, `generalLimitLHS_def`,
  `tendsto_inv_alpha_mul_sum_orderStatMean`, `tendsto_generalMeanLHS`,
  `generalLimitLHS_expMeasure`.
- Change of variables and repaired decoding threshold:
  `setIntegral_generalInvCCDF_eq_setIntegral_id`, `generalLimitLHS_eq_setIntegral_Ioo`,
  `generalLimitLHS_eq_density_integral`, `generalYStar`, `generalYStar_def`, `generalXStar`,
  `generalXStar_def`, `generalYStar_mem_Icc`, `generalXStar_mem_Icc`,
  `generalXStar_mem_Icc_of_continuous_cdf`.
- Gamma specialization & two-level power randomization: `integral_id_gammaMeasure_self`,
  `scov_gammaMeasure_self`, `generalOutageConst_gammaMeasure_self`,
  `setIntegral_id_Ioo_gammaMeasure_self`, `generalLimitLHS_gammaMeasure_self`, `twoLevelZLaw`,
  `twoLevelZLaw_def`, `isProbabilityMeasure_twoLevelZLaw`, `integral_twoLevelZLaw`,
  `integral_id_twoLevelZLaw`, `integral_sq_twoLevelZLaw`, `memLp_twoLevelZLaw`,
  `integral_mul_of_hasLaw_expMeasure_twoLevelZLaw`,
  `integral_mul_sq_of_hasLaw_expMeasure_twoLevelZLaw`,
  `variance_div_sq_integral_mul_of_hasLaw_expMeasure_twoLevelZLaw`,
  `scov_map_mul_expMeasure_prod_twoLevelZLaw`.
- Section V counterexample witnesses: `erratum_line_1095_inf_x_collapse`,
  `erratum_eq_46_omits_inv_alpha`.

## Source correspondence

- `paper_v2.tex` (`arXiv:2405.12937v2`), Section V (Generalization), Eqs. (29)–(52):
  - Generalized CCDF, inverse CCDF, outage calibration, and SCOV.
  - Order-statistic expectation identities, SNIR rearrangement, and mean inequality
    (Eqs. (29)–(34)).
  - Beta concentration limit, Binomial-tail representation, Binomial CLT, asymptotic mean
    inequality, and exponential recovery (Eqs. (35)–(48)).
  - Quantile-to-CDF change of variables, density integral form, repaired decoding thresholds
    $y^*$ and $x^*$, and bounds (Eqs. (49)–(50) and following prose).
  - Unit-mean Gamma specialization (Eqs. (51)–(52)) and two-level transmission power
    randomization. Note that in the source paper $\Gamma(a, x)$ denotes the lower incomplete gamma
    function $\gamma(a, x) = \int_0^x u^{a-1} e^{-u}\,du$, so
    $\Gamma(\eta + 1, \eta y)/\Gamma(\eta + 1)$ equals
    `TauCeti.regularizedGamma (η + 1) (η * y)`.

## Formalization notes

1. Immediately after Eq. (48), Section V describes $x^*(\alpha)$ as the smallest value of
   $x \in (0, 1)$ satisfying Eq. (48), whereas for unbounded distributions such as the unit-rate
   exponential law the left-hand side diverges to $+\infty$ as $x \to 0^+$, collapsing the infimum
   to $0$ (`erratum_line_1095_inf_x_collapse`).
2. Eq. (50) (the displayed formula for $y^*$) omits the factor $1/\alpha$ before
   $\int_0^z u f(u)\,du$ from Eq. (49), which violates the bound $y^* \le c + 1/\alpha$ stated
   immediately afterwards for $\alpha > 1$ (`erratum_eq_46_omits_inv_alpha`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_12937

/-! ### 1. Generalized Channel Law, Outage Calibration, and SCOV -/

section GeneralCalibration

/-- Complementary cumulative distribution function $G(t) = 1 - F(t)$ of a real law $\mu$. -/
def generalCCDF (μ : Measure ℝ) (t : ℝ) : ℝ := 1 - cdf μ t

/-- Definitional expansion of `generalCCDF`. -/
theorem generalCCDF_def (μ : Measure ℝ) (t : ℝ) : generalCCDF μ t = 1 - cdf μ t := rfl

/-- `generalCCDF μ t` is always nonnegative. -/
theorem generalCCDF_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ generalCCDF μ t :=
  sub_nonneg.mpr (cdf_le_one μ t)

/-- `generalCCDF μ t` never exceeds `1`. -/
theorem generalCCDF_le_one (μ : Measure ℝ) (t : ℝ) : generalCCDF μ t ≤ 1 :=
  sub_le_self 1 (cdf_nonneg μ t)

/-- `generalCCDF μ` is antitone on `ℝ`. -/
theorem generalCCDF_antitone (μ : Measure ℝ) : Antitone (generalCCDF μ) := fun _ _ hab ↦
  sub_le_sub_left (monotone_cdf μ hab) 1

/-- Inverse complementary cumulative distribution function $G^{-1}(u) = F^{-1}(1 - u)$. -/
def generalInvCCDF (μ : Measure ℝ) (u : ℝ) : ℝ := μ.quantile (1 - u)

/-- Definitional expansion of `generalInvCCDF`. -/
theorem generalInvCCDF_def (μ : Measure ℝ) (u : ℝ) : generalInvCCDF μ u = μ.quantile (1 - u) := rfl

/-- `generalInvCCDF μ` is antitone on the open unit interval `(0, 1)`. -/
theorem generalInvCCDF_antitoneOn (μ : Measure ℝ) :
    AntitoneOn (generalInvCCDF μ) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  exact μ.monotoneOn_quantile ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)

/-- For the unit-rate exponential law, `generalInvCCDF (expMeasure 1) u = -log u` on `(0, 1)`. -/
theorem generalInvCCDF_expMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    generalInvCCDF (expMeasure 1) u = -Real.log u := by
  rw [generalInvCCDF_def,
    TauCeti.Probability.quantile_expMeasure one_pos ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    sub_sub_cancel, div_one]

/-- Generalized outage calibration constant $c = G^{-1}(1 - \varepsilon) = F^{-1}(\varepsilon)$. -/
def generalOutageConst (μ : Measure ℝ) (ε : ℝ) : ℝ := μ.quantile ε

/-- Definitional expansion of `generalOutageConst`. -/
theorem generalOutageConst_def (μ : Measure ℝ) (ε : ℝ) :
    generalOutageConst μ ε = μ.quantile ε := rfl

/-- Identity $c = G^{-1}(1 - \varepsilon)$ matching the CCDF inverse convention. -/
theorem generalOutageConst_eq_generalInvCCDF (μ : Measure ℝ) (ε : ℝ) :
    generalOutageConst μ ε = generalInvCCDF μ (1 - ε) := by
  rw [generalOutageConst_def, generalInvCCDF_def, sub_sub_cancel]

/-- For unit-rate exponential fading, `generalOutageConst` recovers `outageConst`. -/
theorem generalOutageConst_expMeasure {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    generalOutageConst (expMeasure 1) ε = outageConst ε := by
  rw [generalOutageConst_def, expMeasure, TauCeti.Probability.quantile_gammaMeasure one_pos one_pos,
    TauCeti.inverseRegularizedGamma_one hε, div_one, outageConst_def]

/-- Single-user outage calibration for an atomless probability law: setting
`S₀ = γ / generalOutageConst μ ε` achieves success probability `1 - ε`. -/
theorem measureReal_general_snr_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε γ S₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : 0 < γ)
    (hc : 0 < generalOutageConst μ ε) (hS₀ : S₀ = γ / generalOutageConst μ ε) :
    μ.real {y | γ ≤ S₀ * y} = 1 - ε := by
  have hevent : {y : ℝ | γ ≤ S₀ * y} = Set.Ici (generalOutageConst μ ε) := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_Ici, hS₀, div_mul_eq_mul_div, le_div_iff₀ hc]
    exact ⟨fun hle ↦ le_of_mul_le_mul_left (by linarith) hγ,
      fun hle ↦ mul_le_mul_of_nonneg_left hle hγ.le⟩
  rw [hevent, measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := generalOutageConst μ ε)).symm,
    Measure.measureReal_Ioi_eq_one_sub_cdf, generalOutageConst_def,
    Measure.cdf_quantile_of_noAtoms μ hε.1 hε.2]

/-- Single-user outage calibration under continuity of `cdf μ`. -/
theorem measureReal_general_snr_ge_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {ε γ S₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : 0 < γ)
    (hc : 0 < generalOutageConst μ ε) (hS₀ : S₀ = γ / generalOutageConst μ ε) :
    μ.real {y | γ ≤ S₀ * y} = 1 - ε := by
  have _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact measureReal_general_snr_ge hε hγ hc hS₀

/-- Squared coefficient of variation $\mathrm{SCOV}(Y) = \mathrm{Var}(Y) / (\mathrm{E}[Y])^2$. -/
def scov (μ : Measure ℝ) : ℝ := Var[id; μ] / (∫ x, x ∂μ) ^ 2

/-- Definitional expansion of `scov`. -/
theorem scov_def (μ : Measure ℝ) : scov μ = Var[id; μ] / (∫ x, x ∂μ) ^ 2 := rfl

end GeneralCalibration

/-! ### 2. Order Statistics, Generalized SNIR, and Mean Inequality -/

section OrderStatsAndSNIR

/-- Mean $\mu_h = \mathrm{E}[Y_{(h)}]$ of the `h`-th descending order statistic (0-based). -/
def orderStatMean (μ : Measure ℝ) (n : ℕ) (h : Fin n) : ℝ :=
  ∫ x : Fin n → ℝ, Tuple.descendingSort x h ∂(Measure.pi fun _ ↦ μ)

/-- Definitional expansion of `orderStatMean`. -/
theorem orderStatMean_def (μ : Measure ℝ) (n : ℕ) (h : Fin n) :
    orderStatMean μ n h =
      ∫ x : Fin n → ℝ, Tuple.descendingSort x h ∂(Measure.pi fun _ ↦ μ) := rfl

/-- Beta–quantile integral formula for `orderStatMean`. -/
theorem orderStatMean_eq_betaIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (h : Fin n) :
    orderStatMean μ n h =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        betaPDFReal ((h : ℝ) + 1) ((n : ℝ) - h) u * generalInvCCDF μ u :=
  ProbabilityTheory.integral_descendingSort_eval_pi h

/-- Binomial-weight integral formula for `orderStatMean`. -/
theorem orderStatMean_eq_choose {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (h : Fin n) :
    orderStatMean μ n h = (n : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
      generalInvCCDF μ u * (((n - 1).choose h : ℝ) * u ^ (h : ℕ) * (1 - u) ^ (n - 1 - h)) := by
  rw [orderStatMean_eq_betaIntegral h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpdf := ProbabilityTheory.betaPDFReal_div_eq_choose_mul_pow (Fin.pos h) h hu
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos h).ne'
  rw [← hpdf]
  field_simp [hn0]

/-- Random-variable `HasLaw` form of `orderStatMean`. -/
theorem orderStatMean_eq_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (h : Fin n) :
    ∫ ω, Tuple.descendingSort (fun i ↦ Y i ω) h ∂P = orderStatMean μ n h :=
  (ProbabilityTheory.integral_descendingSort_eval_iid hindep hlaw h).trans
    (orderStatMean_eq_betaIntegral h).symm

/-- Equivalence between the generalized SNIR decoding threshold and the linear difference
inequality $Y_{(h)} - \gamma \sum_{i = h+1}^n Y_{(i)} \ge c$. -/
theorem generalSicSNIR_ge_iff {n : ℕ} {c γ S₀ : ℝ} {y : Fin n → ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hS₀ : S₀ = γ / c) (hy : ∀ i, 0 ≤ y i) (h : Fin n) :
    γ ≤ (S₀ * Tuple.descendingSort y h) /
        (1 + ∑ i ∈ Finset.Ioi h, S₀ * Tuple.descendingSort y i) ↔
      c ≤ Tuple.descendingSort y h - γ * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i := by
  have hd_nonneg : ∀ i : Fin n, 0 ≤ Tuple.descendingSort y i := fun i ↦ by
    rw [Tuple.descendingSort_apply]
    exact hy _
  have hS₀_pos : 0 < S₀ := by rw [hS₀]; exact div_pos hγ hc
  have hden_pos : 0 < 1 + ∑ i ∈ Finset.Ioi h, S₀ * Tuple.descendingSort y i :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg hS₀_pos.le (hd_nonneg i))
  rw [le_div_iff₀ hden_pos, ← Finset.mul_sum, hS₀]
  have hmul : γ * (1 + (γ / c) * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i) ≤
      (γ / c) * Tuple.descendingSort y h ↔
      c + γ * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i ≤ Tuple.descendingSort y h := by
    have hcr : 0 < c / γ := div_pos hc hγ
    constructor <;> intro hle
    · have := mul_le_mul_of_nonneg_left hle hcr.le
      have h1 : (c / γ) * (γ * (1 + (γ / c) * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i)) =
          c + γ * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i := by
        field_simp [hc.ne', hγ.ne']
      have h2 : (c / γ) * ((γ / c) * Tuple.descendingSort y h) = Tuple.descendingSort y h := by
        field_simp [hc.ne', hγ.ne']
      linarith
    · have hgc : 0 < γ / c := div_pos hγ hc
      have := mul_le_mul_of_nonneg_left hle hgc.le
      have h1 : (γ / c) * (c + γ * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i) =
          γ * (1 + (γ / c) * ∑ i ∈ Finset.Ioi h, Tuple.descendingSort y i) := by
        field_simp [hc.ne', hγ.ne']
      linarith
  rw [hmul]
  constructor <;> intro h' <;> linarith

/-- Left-hand side $\mu_h - \gamma \sum_{i = h+1}^n \mu_i$ of the generalized mean inequality. -/
def generalMeanLHS (μ : Measure ℝ) (n : ℕ) (γ : ℝ) (h : Fin n) : ℝ :=
  orderStatMean μ n h - γ * ∑ i ∈ Finset.Ioi h, orderStatMean μ n i

/-- Definitional expansion of `generalMeanLHS`. -/
theorem generalMeanLHS_def (μ : Measure ℝ) (n : ℕ) (γ : ℝ) (h : Fin n) :
    generalMeanLHS μ n γ h =
      orderStatMean μ n h - γ * ∑ i ∈ Finset.Ioi h, orderStatMean μ n i := rfl

end OrderStatsAndSNIR

/-! ### 3. Asymptotic Regime, Binomial CLT, and Exponential Recovery -/

section AsymptoticsAndBinomialCLT

private lemma tendsto_nat_inv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_nat_pred_div_one :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_nat_inv_zero
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn, Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Asymptotic convergence $\mu_{h_n} \to G^{-1}(x)$ as $h_n / n \to x \in (0, 1)$. -/
theorem tendsto_orderStatMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (generalInvCCDF μ) x) {h : ℕ → ℕ}
    (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ if hn : h n < n then orderStatMean μ n ⟨h n, hn⟩ else 0)
      Filter.atTop (𝓝 (generalInvCCDF μ x)) :=
  ProbabilityTheory.tendsto_integral_descendingSort_eval_pi hμ hx hcont hlt htend

/-- Exact Binomial-tail integral representation for `1 / (α * n)` times the tail sum of
`orderStatMean` over strictly weaker indices `i ∈ Finset.Ioi h`. -/
theorem inv_alpha_mul_sum_orderStatMean_eq_binomial_tail {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (α : ℝ) {n : ℕ} (h : Fin n) :
    (1 / (α * (n : ℝ))) * ∑ i ∈ Finset.Ioi h, orderStatMean μ n i =
      α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, generalInvCCDF μ u *
        ∑ j ∈ Finset.Icc ((h : ℕ) + 1) (n - 1),
          ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j) := by
  have hfilter : Finset.Ioi h = Finset.univ.filter (fun i : Fin n ↦ (h : ℕ) + 1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hfilter, show (1 : ℝ) / (α * (n : ℝ)) = α⁻¹ * (n : ℝ)⁻¹ by ring, mul_assoc]
  simp only [orderStatMean_def]
  rw [ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail
      (Fin.pos h) hμ ((h : ℕ) + 1)]
  rfl

/-- Exact Binomial-tail integral representation for the `k ≤ i.val` tail sum of `orderStatMean`. -/
theorem inv_alpha_mul_sum_filter_orderStatMean_eq_binomial_tail {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (α : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (1 / (α * (n : ℝ))) * ∑ i : Fin n with k ≤ i.val, orderStatMean μ n i =
      α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, generalInvCCDF μ u *
        ∑ j ∈ Finset.Icc k (n - 1),
          ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j) := by
  rw [show (1 : ℝ) / (α * (n : ℝ)) = α⁻¹ * (n : ℝ)⁻¹ by ring, mul_assoc]
  simp only [orderStatMean_def]
  rw [ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail hn hμ k]
  rfl

/-- Central limit theorem for the `Bin(n - 1, u)` distribution normalized by `n * u` and
`√(n * u * (1 - u))`. -/
theorem tendsto_binomial_clt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Bin(ℝ, n - 1, ⟨u, hu.1.le, hu.2.le⟩).real
        {z : ℝ | (z - (n : ℝ) * u) / Real.sqrt ((n : ℝ) * u * (1 - u)) ≤ t})
      Filter.atTop (𝓝 (cdf (gaussianReal 0 1) t)) := by
  let p : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p))
  have hσ_sq : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  let σ : ℝ := Real.sqrt (u * (1 - u))
  have hσ : 0 < σ := Real.sqrt_pos.mpr hσ_sq
  have hσ2 : σ ^ 2 = u * (1 - u) := Real.sq_sqrt hσ_sq.le
  let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ ((ω j : ℝ) - u) / σ
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    ((Measurable.of_discrete.comp (measurable_pi_apply j)).sub measurable_const).div_const σ
  have hber (j : ℕ) : HasLaw (fun ω : ℕ → ℕ ↦ (ω j : ℝ)) Ber((1 : ℝ), 0, p) P₀ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) j).hasLaw
  have hX_law (j : ℕ) : HasLaw (X j) (Ber((1 : ℝ), 0, p).map (fun y ↦ (y - u) / σ)) P₀ :=
    (HasLaw.mk (by fun_prop : Measurable fun y : ℝ ↦ (y - u) / σ).aemeasurable rfl).comp
      (hber j)
  have hindep : iIndepFun X P₀ := by
    have h0 : iIndepFun (fun i (ω : ℕ → ℕ) ↦ (ω i : ℝ)) P₀ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ber((1 : ℕ), 0, p))
        (X := fun _ (x : ℕ) ↦ (x : ℝ)) (fun _ ↦ Measurable.of_discrete)
    exact h0.comp (fun _ y ↦ (y - u) / σ) (fun _ ↦ by fun_prop)
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P₀ P₀ :=
    ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable,
      by rw [(hX_law j).map_eq, (hX_law 0).map_eq]⟩
  have hmean0 : ∫ ω, X 0 ω ∂P₀ = 0 := by
    have h0' : (fun ω : ℕ → ℕ ↦ X 0 ω) = (fun y : ℝ ↦ (y - u) / σ) ∘ (fun ω ↦ (ω 0 : ℝ)) := rfl
    rw [h0', (hber 0).integral_comp (by fun_prop), integral_div,
      integral_sub (integrable_bernoulliMeasure _ _ _ _) (integrable_const _),
      TauCeti.Probability.integral_id_bernoulliMeasure, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    simp [p]
  have hvar0 : ∫ ω, X 0 ω ^ 2 ∂P₀ = 1 := by
    have h0' : (fun ω : ℕ → ℕ ↦ X 0 ω ^ 2) =
        (fun y : ℝ ↦ ((y - u) / σ) ^ 2) ∘ (fun ω ↦ (ω 0 : ℝ)) := rfl
    rw [h0', (hber 0).integral_comp (by fun_prop)]
    have hsq : (fun y : ℝ ↦ ((y - u) / σ) ^ 2) = fun y ↦ (σ ^ 2)⁻¹ * (y - u) ^ 2 := by
      funext y; ring
    have hvar : Var[id; Ber((1 : ℝ), 0, p)] =
        ∫ y : ℝ, (y - ∫ z, z ∂Ber((1 : ℝ), 0, p)) ^ 2 ∂Ber((1 : ℝ), 0, p) :=
      variance_eq_integral (by fun_prop)
    have hp : (p : ℝ) = u := rfl
    rw [hsq, integral_const_mul, ← hp, ← TauCeti.Probability.integral_id_bernoulliMeasure p,
      ← hvar, TauCeti.Probability.variance_id_bernoulliMeasure p, hp, hσ2]
    change (u * (1 - u))⁻¹ * (u * (1 - u)) = 1
    exact inv_mul_cancel₀ hσ_sq.ne'
  let k : ℕ → ℕ := fun n ↦ n - 1
  let c : ℕ → ℕ → ℝ := fun n _ ↦ (Real.sqrt (n : ℝ))⁻¹
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), c n j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_nat_pred_div_one.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [c, k, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hn0.le, div_eq_mul_inv, mul_comm]
  have hc_cube : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), |c n j| ^ 3) atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hsum : ∑ j ∈ Finset.range (k n), |c n j| ^ 3 =
        ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
      simp [c, k, abs_of_nonneg (inv_nonneg.mpr hsn.le)]
    rw [hsum]
    have hm_le : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc
      ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 3
          ≤ (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (Real.sqrt (n : ℝ))⁻¹ := by
        conv_lhs =>
          lhs
          rw [← Real.sq_sqrt hn0.le]
        field_simp [hsn.ne']
  let S : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), c n j * X j ω
  have hS_dist : TendstoInDistribution S atTop id (fun _ ↦ P₀) (gaussianReal 0 1) :=
    ProbabilityTheory.tendstoInDistribution_sum_mul_of_tendsto_sum_abs_pow_three
      hmean0 hvar0 hindep hident hc_sq hc_cube (HasLaw.id (μ := gaussianReal 0 1))
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦
    ((∑ j ∈ Finset.range (n - 1), (ω j : ℝ)) - (n : ℝ) * u) / Real.sqrt ((n : ℝ) * u * (1 - u))
  have hY_meas (n : ℕ) : Measurable (Y n) :=
    ((Finset.measurable_sum _ fun j _ ↦
      Measurable.of_discrete.comp (measurable_pi_apply j)).sub measurable_const).div_const _
  have hdiff_zero : Tendsto (fun n : ℕ ↦ -u / Real.sqrt ((n : ℝ) * u * (1 - u))) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * u * (1 - u))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const hσ_sq).congr fun n ↦ by ring)
    simpa only [neg_div, neg_zero] using (tendsto_const_nhds (x := u)).div_atTop hden |>.neg
  have hYS : TendstoInMeasure P₀ (Y - S) atTop 0 := by
    intro ε hε
    have hnorm : ∀ᶠ n : ℕ in atTop, ‖-u / Real.sqrt ((n : ℝ) * u * (1 - u))‖ₑ < ε := by
      have h1 : Tendsto (fun n : ℕ ↦ ‖-u / Real.sqrt ((n : ℝ) * u * (1 - u))‖ₑ) atTop (𝓝 0) := by
        simpa [eNorm_zero] using hdiff_zero.eNorm
      exact (tendsto_order.mp h1).2 ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hnorm] with n hn hεn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt_eq : Real.sqrt ((n : ℝ) * u * (1 - u)) = Real.sqrt (n : ℝ) * σ := by
      rw [mul_assoc, Real.sqrt_mul hn0.le]
    have hdiff_eq : ∀ ω, (Y - S) n ω = -u / Real.sqrt ((n : ℝ) * u * (1 - u)) := fun ω ↦ by
      simp only [Pi.sub_apply, Y, S, c, X, k]
      have hsum_split : ∑ j ∈ Finset.range (n - 1), (Real.sqrt (n : ℝ))⁻¹ * (((ω j : ℝ) - u) / σ) =
          ((∑ j ∈ Finset.range (n - 1), (ω j : ℝ)) - ((n - 1 : ℕ) : ℝ) * u) /
            (Real.sqrt (n : ℝ) * σ) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, inv_mul_eq_div, div_div, mul_comm σ _]
      rw [hsum_split, ← hsqrt_eq, Nat.cast_sub hn, Nat.cast_one]
      ring
    have hempty : {ω : ℕ → ℕ | ε ≤ edist ((Y - S) n ω) (0 : ℝ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        edist_zero_right, hdiff_eq ω]
      exact hεn
    simp only [Pi.zero_apply]
    rw [hempty, measure_empty]
  have hY_dist : TendstoInDistribution Y atTop id (fun _ ↦ P₀) (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendstoInMeasure_sub Y id hS_dist hYS fun n ↦ (hY_meas n).aemeasurable
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hY_dist.tendsto
    (E := Set.Iic t) (by
      rw [frontier_Iic, ProbabilityMeasure.coe_mk, Measure.map_id]
      exact measure_singleton t)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  have hreal : Tendsto (fun n ↦ (P₀.map (Y n)).real (Set.Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic t))).comp hport
    simpa only [Function.comp_def, measureReal_def] using ht
  have hbin_eq (n : ℕ) : (P₀.map (Y n)).real (Set.Iic t) =
      Bin(ℝ, n - 1, p).real
        {z : ℝ | (z - (n : ℝ) * u) / Real.sqrt ((n : ℝ) * u * (1 - u)) ≤ t} := by
    have hsum_law : HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (n - 1), (ω j : ℝ))
        Bin(ℝ, n - 1, p) P₀ := by
      let Z : Fin (n - 1) → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i.val
      have hZ_indep : iIndepFun Z P₀ :=
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ber((1 : ℕ), 0, p))
          (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)).precomp Fin.val_injective
      have hZ_law (i : Fin (n - 1)) : HasLaw (Z i) Ber((1 : ℕ), 0, p) P₀ :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) i.val).hasLaw
      have hbin_nat : HasLaw (fun ω : ℕ → ℕ ↦ ∑ i : Fin (n - 1), Z i ω) Bin(n - 1, p) P₀ := by
        simpa only [Fintype.card_fin] using
          TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hZ_indep hZ_law
      have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n - 1, p) Bin(n - 1, p) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      refine (hcast.comp hbin_nat).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Function.comp_def, Nat.cast_sum, Z]
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ (ω j : ℝ)) (n - 1)).symm
    let g : ℝ → ℝ := fun z ↦ (z - (n : ℝ) * u) / Real.sqrt ((n : ℝ) * u * (1 - u))
    have hg_meas : Measurable g := (measurable_id.sub measurable_const).div_const _
    have hg_law : HasLaw (Y n) (Bin(ℝ, n - 1, p).map g) P₀ := by
      simpa only [Function.comp_def, Y, g] using (HasLaw.mk hg_meas.aemeasurable rfl).comp hsum_law
    rw [hg_law.map_eq, map_measureReal_apply hg_meas measurableSet_Iic]
    rfl
  simpa only [hbin_eq, ← cdf_eq_real] using hreal

/-- Pointwise asymptotic 0/1 limits of the Binomial upper tail away from `u = x`. -/
theorem tendsto_binomial_tail_limits {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {h : ℕ → ℕ} (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    (u < x → Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.Icc (h n) (n - 1),
        ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) Filter.atTop (𝓝 0)) ∧
      (x < u → Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.Icc (h n) (n - 1),
        ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) Filter.atTop (𝓝 1)) :=
  ⟨fun hux ↦ ProbabilityTheory.tendsto_binomial_tail_of_lt hu hux htend,
   fun hxu ↦ ProbabilityTheory.tendsto_binomial_tail_of_gt hu hxu htend⟩

/-- Limiting left-hand side $G^{-1}(x) - \alpha^{-1} \int_x^1 G^{-1}(u)\,du$ of the asymptotic
mean inequality. -/
def generalLimitLHS (μ : Measure ℝ) (α x : ℝ) : ℝ :=
  generalInvCCDF μ x - α⁻¹ * ∫ u in Set.Ioo x 1, generalInvCCDF μ u

/-- Definitional expansion of `generalLimitLHS`. -/
theorem generalLimitLHS_def (μ : Measure ℝ) (α x : ℝ) :
    generalLimitLHS μ α x =
      generalInvCCDF μ x - α⁻¹ * ∫ u in Set.Ioo x 1, generalInvCCDF μ u := rfl

private lemma tendsto_add_one_div_atTop {h : ℕ → ℕ} {x : ℝ}
    (htend : Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n ↦ ((h n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
    htend.add tendsto_nat_inv_zero
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn0]

/-- Asymptotic convergence of `(1 / (α * n)) * ∑ i ∈ Finset.Ioi ⟨h n, hn⟩, orderStatMean μ n i`
to `α⁻¹ * ∫ u in Set.Ioo x 1, generalInvCCDF μ u`. -/
theorem tendsto_inv_alpha_mul_sum_orderStatMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {h : ℕ → ℕ} (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ if hn : h n < n then
        (1 / (α * (n : ℝ))) * ∑ i ∈ Finset.Ioi ⟨h n, hn⟩, orderStatMean μ n i else 0)
      Filter.atTop (𝓝 (α⁻¹ * ∫ u in Set.Ioo x 1, generalInvCCDF μ u)) := by
  have htend' := tendsto_add_one_div_atTop htend
  have hlim :=
    (ProbabilityTheory.tendsto_inv_mul_sum_integral_descendingSort hμ hx htend').const_mul α⁻¹
  refine hlim.congr' ?_
  filter_upwards [hlt] with n hn
  rw [dite_eq_left hn]
  have hfilt : Finset.Ioi (⟨h n, hn⟩ : Fin n) =
      Finset.univ.filter (fun i : Fin n ↦ h n + 1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hfilt, show (1 : ℝ) / (α * (n : ℝ)) = α⁻¹ * (n : ℝ)⁻¹ by ring, mul_assoc]
  rfl

/-- Asymptotic convergence of `generalMeanLHS μ n (1 / (α * n)) ⟨h n, hn⟩` to
`generalLimitLHS μ α x`. -/
theorem tendsto_generalMeanLHS {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (generalInvCCDF μ) x) {h : ℕ → ℕ}
    (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ if hn : h n < n then generalMeanLHS μ n (1 / (α * (n : ℝ))) ⟨h n, hn⟩ else 0)
      Filter.atTop (𝓝 (generalLimitLHS μ α x)) := by
  have hsub := (tendsto_orderStatMean hμ hx hcont hlt htend).sub
    (tendsto_inv_alpha_mul_sum_orderStatMean hμ α hx hlt htend)
  refine hsub.congr' ?_
  filter_upwards [hlt] with n hn
  rw [dite_eq_left hn, dite_eq_left hn, dite_eq_left hn, generalMeanLHS_def]

/-- Recovery of the exponential asymptotic curve $-(1 + x/\alpha) \log x - (1 - x)/\alpha$
for `expMeasure 1`. -/
theorem generalLimitLHS_expMeasure {α x : ℝ} (hα : α ≠ 0) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    generalLimitLHS (expMeasure 1) α x = -(1 + x / α) * Real.log x - (1 - x) / α := by
  have hcongr : ∫ u in Set.Ioo x 1, generalInvCCDF (expMeasure 1) u =
      ∫ u in Set.Ioo x 1, -Real.log u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    exact generalInvCCDF_expMeasure ⟨hx.1.trans hu.1, hu.2⟩
  have hint_log : ∫ u in Set.Ioo x 1, -Real.log u = 1 - x + x * Real.log x := by
    rw [integral_neg, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hx.2.le, integral_log]
    simp only [Real.log_one, mul_zero, zero_sub]
    ring
  rw [generalLimitLHS_def, generalInvCCDF_expMeasure hx, hcongr, hint_log]
  field_simp [hα]
  ring

end AsymptoticsAndBinomialCLT

/-! ### 4. Change of Variables, Repaired Decoding Threshold, and Bounds -/

section ChangeOfVariablesAndThresholds

/-- Quantile-to-CDF change of variables:
$\int_x^1 G^{-1}(u)\,du = \int_{(-\infty, G^{-1}(x)]} t\,d\mu(t)$. -/
theorem setIntegral_generalInvCCDF_eq_setIntegral_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Ioo x 1, generalInvCCDF μ u = ∫ t in Set.Iic (generalInvCCDF μ x), t ∂μ := by
  have hq : ∫ u in Set.Ioo x 1, generalInvCCDF μ u = ∫ v in Set.Ioo 0 (1 - x), μ.quantile v :=
    ProbabilityTheory.setIntegral_quantile_one_sub_Ioo_eq μ hx
  have hmap : ∫ t in Set.Iic (generalInvCCDF μ x), t ∂μ =
      ∫ v in μ.quantile ⁻¹' Set.Iic (μ.quantile (1 - x)) ∩ Set.Ioo 0 1, μ.quantile v := by
    have hrew : ∫ t in Set.Iic (generalInvCCDF μ x), t ∂μ =
        ∫ t in Set.Iic (generalInvCCDF μ x), id t
          ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) :=
      congrArg (fun ν ↦ ∫ t in Set.Iic (generalInvCCDF μ x), t ∂ν)
        (Measure.map_quantile_volume_Ioo μ).symm
    rw [hrew, setIntegral_map measurableSet_Iic aestronglyMeasurable_id
      (Measure.measurable_quantile μ).aemeasurable,
      Measure.restrict_restrict ((Measure.measurable_quantile μ) measurableSet_Iic)]
    rfl
  have hset : μ.quantile ⁻¹' Set.Iic (μ.quantile (1 - x)) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) (1 - x) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    have ht1 : 0 < 1 - x := sub_pos.mpr hx.2
    have ht2 : 1 - x < 1 := sub_lt_self 1 hx.1
    constructor
    · rintro ⟨hvq, hv0, hv1⟩
      have hle := (Measure.quantile_le_iff μ hv0 hv1).mp hvq
      rw [Measure.cdf_quantile_of_noAtoms μ ht1 ht2] at hle
      exact ⟨hv0, hle⟩
    · rintro ⟨hv0, hvx⟩
      have hv1 : v < 1 := hvx.trans_lt ht2
      refine ⟨(Measure.quantile_le_iff μ hv0 hv1).mpr ?_, hv0, hv1⟩
      rwa [Measure.cdf_quantile_of_noAtoms μ ht1 ht2]
  rw [hq, hmap, hset, ← setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Moment-integral form of `generalLimitLHS` for a nonnegative atomless probability law:
`generalLimitLHS μ α x = y - α⁻¹ * ∫ t in Set.Ioo 0 y, t ∂μ` where `y = generalInvCCDF μ x`. -/
theorem generalLimitLHS_eq_setIntegral_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hnn : ∀ᵐ t ∂μ, 0 ≤ t) (hμ : Integrable id μ) (α : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y : ℝ := generalInvCCDF μ x
    generalLimitLHS μ α x = y - α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) y, t ∂μ := by
  intro y
  have hy_nonneg : 0 ≤ y := Set.OrdConnected.quantile_mem ordConnected_Ici hnn
    (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)
  have hsplit1 : Set.Iic y = Set.Iio 0 ∪ Set.Icc 0 y := by
    ext t
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun hty ↦ (lt_or_ge t 0).imp id fun h0 ↦ ⟨h0, hty⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.le.trans hy_nonneg) fun h1 ↦ h1.2⟩
  have hIio0 : μ (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hnn.mono fun _ ht hlt ↦ not_le_of_gt hlt ht)
  have hIio_int : ∫ t in Set.Iio (0 : ℝ), t ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.mpr hIio0, integral_zero_measure]
  have hIic_eq : ∫ t in Set.Iic y, t ∂μ = ∫ t in Set.Ioo 0 y, t ∂μ := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 y) :=
      Set.disjoint_left.mpr fun t (ht1 : t < 0) (ht2 : 0 ≤ t ∧ t ≤ y) ↦ not_le_of_gt ht1 ht2.1
    rw [hsplit1, setIntegral_union (f := fun t : ℝ ↦ t) hdisj measurableSet_Icc
        (hμ.integrableOn : IntegrableOn (fun t : ℝ ↦ t) _ _)
        (hμ.integrableOn : IntegrableOn (fun t : ℝ ↦ t) _ _),
      hIio_int, zero_add, setIntegral_congr_set Ioo_ae_eq_Icc]
  rw [generalLimitLHS_def, setIntegral_generalInvCCDF_eq_setIntegral_id hx, hIic_eq]

/-- Density-integral form of `generalLimitLHS`: when `μ` has density `f` supported on `[0, ∞)`,
`generalLimitLHS μ α x = y - α⁻¹ * ∫ t in Set.Ioo 0 y, t * f t` at `y = generalInvCCDF μ x`. -/
theorem generalLimitLHS_eq_density_integral {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_supp : ∀ t < 0, f t = 0)
    (hμ_dens : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hμ_int : Integrable id μ) (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y : ℝ := generalInvCCDF μ x
    generalLimitLHS μ α x = y - α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) y, t * f t := by
  have _ : NullSingletonClass μ := hμ_dens ▸ inferInstance
  have hnn : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [hμ_dens, ae_withDensity_iff (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (f t))]
    filter_upwards with t hne
    by_contra hlt
    exact hne (by simp [hf_supp t (not_le.mp hlt)])
  intro y
  have hy_eq : y = generalInvCCDF μ x := rfl
  rw [generalLimitLHS_eq_setIntegral_Ioo hnn hμ_int α hx]
  congr 2
  calc
    ∫ t in Set.Ioo (0 : ℝ) y, t ∂μ
        = ∫ t in Set.Ioo (0 : ℝ) y, t ∂(volume.withDensity fun s ↦ ENNReal.ofReal (f s)) := by
          conv_lhs => rw [hμ_dens]
    _ = ∫ t in Set.Ioo (0 : ℝ) y, f t * t := by
          rw [restrict_withDensity measurableSet_Ioo,
            TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable
              (ae_of_all _ hf_nn)]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [smul_eq_mul]
    _ = ∫ t in Set.Ioo (0 : ℝ) y, t * f t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm (f t) t

/-- Repaired asymptotic decoding threshold $y^*$ (including the $1/\alpha$ factor on the integral):
$y^* = \inf \{y : \forall z > y,\, c + \alpha^{-1} \int_0^z t\,d\mu(t) \le z\}$. -/
def generalYStar (μ : Measure ℝ) (α ε : ℝ) : ℝ :=
  sInf {y : ℝ | ∀ z, y < z → generalOutageConst μ ε + α⁻¹ * (∫ t in Set.Ioo 0 z, t ∂μ) ≤ z}

/-- Definitional expansion of `generalYStar`. -/
theorem generalYStar_def (μ : Measure ℝ) (α ε : ℝ) :
    generalYStar μ α ε =
      sInf {y : ℝ | ∀ z, y < z →
        generalOutageConst μ ε + α⁻¹ * (∫ t in Set.Ioo 0 z, t ∂μ) ≤ z} := rfl

/-- Decoded packet fraction threshold $x^* = G(y^*)$. -/
def generalXStar (μ : Measure ℝ) (α ε : ℝ) : ℝ := generalCCDF μ (generalYStar μ α ε)

/-- Definitional expansion of `generalXStar`. -/
theorem generalXStar_def (μ : Measure ℝ) (α ε : ℝ) :
    generalXStar μ α ε = generalCCDF μ (generalYStar μ α ε) := rfl

/-- Threshold bounds $c \le y^* \le c + 1/\alpha$ for a nonnegative unit-mean law. -/
theorem generalYStar_mem_Icc {μ : Measure ℝ}
    (hnn : ∀ᵐ t ∂μ, 0 ≤ t) (hμ : Integrable id μ) (hmean : ∫ t, t ∂μ = 1)
    {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    generalOutageConst μ ε ≤ generalYStar μ α ε ∧
      generalYStar μ α ε ≤ generalOutageConst μ ε + α⁻¹ := by
  let c : ℝ := generalOutageConst μ ε
  let S : Set ℝ := {y : ℝ | ∀ z, y < z → c + α⁻¹ * (∫ t in Set.Ioo 0 z, t ∂μ) ≤ z}
  have hlb : ∀ y ∈ S, c ≤ y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    let z : ℝ := (y + c) / 2
    have hyz : y < z := by dsimp [z]; linarith
    have hzc : z < c := by dsimp [z]; linarith
    have hint_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) z, t ∂μ :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ht.1.le
    have hmul_nn : 0 ≤ α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) z, t ∂μ :=
      mul_nonneg (inv_pos.mpr hα).le hint_nn
    have hz_mem := hy z hyz
    linarith
  have hmem : c + α⁻¹ ∈ S := by
    intro z hz
    have hint_le : ∫ t in Set.Ioo (0 : ℝ) z, t ∂μ ≤ 1 :=
      (setIntegral_le_integral hμ hnn).trans_eq hmean
    have hmul_le : α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) z, t ∂μ ≤ α⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hα).le
    linarith
  refine ⟨?_, ?_⟩
  · exact le_csInf ⟨c + α⁻¹, hmem⟩ hlb
  · exact csInf_le ⟨c, hlb⟩ hmem

/-- Decoded fraction bounds $G(c + 1/\alpha) \le x^* \le 1 - \varepsilon$ for an atomless
nonnegative unit-mean law. -/
theorem generalXStar_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hnn : ∀ᵐ t ∂μ, 0 ≤ t) (hμ : Integrable id μ) (hmean : ∫ t, t ∂μ = 1)
    {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    generalCCDF μ (generalOutageConst μ ε + α⁻¹) ≤ generalXStar μ α ε ∧
      generalXStar μ α ε ≤ 1 - ε := by
  obtain ⟨hlow, hupp⟩ := generalYStar_mem_Icc hnn hμ hmean hα ε
  refine ⟨generalCCDF_antitone μ hupp, ?_⟩
  have h1 : generalXStar μ α ε ≤ generalCCDF μ (generalOutageConst μ ε) :=
    generalCCDF_antitone μ hlow
  rw [generalCCDF_def, generalOutageConst_def, Measure.cdf_quantile_of_noAtoms μ hε.1 hε.2] at h1
  exact h1

/-- Decoded fraction bounds under continuity of `cdf μ`. -/
theorem generalXStar_mem_Icc_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hnn : ∀ᵐ t ∂μ, 0 ≤ t) (hμ : Integrable id μ)
    (hmean : ∫ t, t ∂μ = 1) {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    generalCCDF μ (generalOutageConst μ ε + α⁻¹) ≤ generalXStar μ α ε ∧
      generalXStar μ α ε ≤ 1 - ε := by
  have _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact generalXStar_mem_Icc hnn hμ hmean hα hε

end ChangeOfVariablesAndThresholds

/-! ### 5. Gamma Specialization and Two-Level Power Randomization -/

section GammaAndTwoLevel

/-- Mean of the unit-mean Gamma law `gammaMeasure η η` is `1`. -/
theorem integral_id_gammaMeasure_self {η : ℝ} (hη : 0 < η) :
    ∫ t, t ∂gammaMeasure η η = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hη hη, div_self hη.ne']

/-- SCOV of `gammaMeasure η η` equals `η⁻¹`. -/
theorem scov_gammaMeasure_self {η : ℝ} (hη : 0 < η) :
    scov (gammaMeasure η η) = η⁻¹ := by
  rw [scov_def, TauCeti.Probability.variance_id_gammaMeasure hη hη,
    integral_id_gammaMeasure_self hη, one_pow, div_one, sq, div_mul_eq_div_div,
    div_self hη.ne', one_div]

/-- Outage calibration constant for `gammaMeasure η η`:
$c = \Gamma^{-1}(\eta, \varepsilon \Gamma(\eta)) / \eta$. -/
theorem generalOutageConst_gammaMeasure_self {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    generalOutageConst (gammaMeasure η η) ε = TauCeti.inverseRegularizedGamma η ε / η := by
  rw [generalOutageConst_def, TauCeti.Probability.quantile_gammaMeasure hη hη]

/-- Closed form of the truncated first moment of `gammaMeasure η η`:
$\int_0^y t\,d\gamma_{\eta,\eta}(t) = P(\eta + 1, \eta y)$ for $y \ge 0$. -/
theorem setIntegral_id_Ioo_gammaMeasure_self {η y : ℝ} (hη : 0 < η) (hy : 0 ≤ y) :
    ∫ t in Set.Ioo (0 : ℝ) y, t ∂gammaMeasure η η = TauCeti.regularizedGamma (η + 1) (η * y) := by
  have hdens : ∫ t in Set.Ioo (0 : ℝ) y, t ∂gammaMeasure η η =
      ∫ t in Set.Ioo (0 : ℝ) y, gammaPDFReal η η t * t := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      restrict_withDensity measurableSet_Ioo,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_gammaPDFReal η η).aemeasurable
        (ae_of_all _ (gammaPDFReal_nonneg hη hη))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul]
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) y, gammaPDFReal η η t * t =
      (Real.Gamma (η + 1))⁻¹ * η *
        ∫ t in (0 : ℝ)..y, (η * t) ^ ((η + 1) - 1) * Real.exp (-(η * t)) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (Set.uIcc_of_le hy ▸ ht : t ∈ Set.Icc 0 y).1
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht0, add_sub_cancel_right,
      Real.mul_rpow hη.le ht0, Real.Gamma_add_one hη.ne']
    rcases ht0.eq_or_lt with rfl | ht_pos
    · have hη1 : η - 1 + 1 = η := by ring
      have hne : η ≠ 0 := hη.ne'
      simp [Real.zero_rpow hne]
    · have ht_pow : t ^ (η - 1) * t = t ^ η := by
        calc
          t ^ (η - 1) * t = t ^ (η - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((η - 1) + 1) := (Real.rpow_add ht_pos (η - 1) 1).symm
          _ = t ^ η := by ring_nf
      calc
        (η ^ η / Real.Gamma η * t ^ (η - 1) * Real.exp (-(η * t))) * t
            = (η ^ η / Real.Gamma η) * (t ^ (η - 1) * t) * Real.exp (-(η * t)) := by ring
        _ = (η ^ η / Real.Gamma η) * t ^ η * Real.exp (-(η * t)) := by rw [ht_pow]
        _ = (η * Real.Gamma η)⁻¹ * η * (η ^ η * t ^ η * Real.exp (-(η * t))) := by
          field_simp [hη.ne', (Real.Gamma_pos_of_pos hη).ne']
  have hsubst : ∫ t in (0 : ℝ)..y, (η * t) ^ ((η + 1) - 1) * Real.exp (-(η * t)) =
      η⁻¹ * ∫ u in (0 : ℝ)..(η * y), u ^ ((η + 1) - 1) * Real.exp (-u) := by
    simpa only [mul_zero, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (a := 0) (b := y) (c := η)
        (fun u : ℝ ↦ u ^ ((η + 1) - 1) * Real.exp (-u)) hη.ne'
  rw [hdens, hcongr, hsubst, ← TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hη.le hy),
    TauCeti.regularizedGamma_eq_div]
  field_simp [hη.ne']

/-- Specialization of `generalLimitLHS` to `gammaMeasure η η`:
$y - \alpha^{-1} P(\eta + 1, \eta y)$ at $y = G^{-1}(x)$. -/
theorem generalLimitLHS_gammaMeasure_self {η : ℝ} (hη : 0 < η) (α : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y : ℝ := generalInvCCDF (gammaMeasure η η) x
    generalLimitLHS (gammaMeasure η η) α x =
      y - α⁻¹ * TauCeti.regularizedGamma (η + 1) (η * y) := by
  intro y
  have _ : IsProbabilityMeasure (gammaMeasure η η) := isProbabilityMeasure_gammaMeasure hη hη
  have hnn : ∀ᵐ t ∂gammaMeasure η η, 0 ≤ t :=
    (TauCeti.Probability.ae_pos_gammaMeasure η η).mono fun _ h ↦ h.le
  have hint : Integrable id (gammaMeasure η η) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hη hη).integrable one_le_two
  have hy_nonneg : 0 ≤ y := Set.OrdConnected.quantile_mem ordConnected_Ici hnn
    (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)
  rw [generalLimitLHS_eq_setIntegral_Ioo hnn hint α hx,
    setIntegral_id_Ioo_gammaMeasure_self hη hy_nonneg]

/-- Two-level transmission power randomization law:
$Z = 1/b$ with probability $b/(1 + b)$ and $Z = b$ with probability $1/(1 + b)$. -/
def twoLevelZLaw (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b / (1 + b)) • Measure.dirac (1 / b) +
    ENNReal.ofReal (1 / (1 + b)) • Measure.dirac b

/-- Definitional expansion of `twoLevelZLaw`. -/
theorem twoLevelZLaw_def (b : ℝ) :
    twoLevelZLaw b = ENNReal.ofReal (b / (1 + b)) • Measure.dirac (1 / b) +
      ENNReal.ofReal (1 / (1 + b)) • Measure.dirac b := rfl

/-- `twoLevelZLaw b` is a probability measure for `1 ≤ b`. -/
theorem isProbabilityMeasure_twoLevelZLaw {b : ℝ} (hb : 1 ≤ b) :
    IsProbabilityMeasure (twoLevelZLaw b) := by
  refine ⟨?_⟩
  have h1b : 0 < 1 + b := by linarith
  have hw1 : 0 ≤ b / (1 + b) := div_nonneg (by linarith) h1b.le
  have hw2 : 0 ≤ 1 / (1 + b) := div_nonneg zero_le_one h1b.le
  rw [twoLevelZLaw_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw1 hw2,
    show b / (1 + b) + 1 / (1 + b) = 1 by field_simp [h1b.ne']; ring, ENNReal.ofReal_one]

/-- Expectation of any real observable under `twoLevelZLaw b`. -/
theorem integral_twoLevelZLaw {b : ℝ} (hb : 1 ≤ b) (f : ℝ → ℝ) :
    ∫ z, f z ∂twoLevelZLaw b = (b / (1 + b)) * f (1 / b) + (1 / (1 + b)) * f b := by
  have h1b : 0 < 1 + b := by linarith
  have hw1 : 0 ≤ b / (1 + b) := div_nonneg (by linarith) h1b.le
  have hw2 : 0 ≤ 1 / (1 + b) := div_nonneg zero_le_one h1b.le
  have hi1 : Integrable f (ENNReal.ofReal (b / (1 + b)) • Measure.dirac (1 / b)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi2 : Integrable f (ENNReal.ofReal (1 / (1 + b)) • Measure.dirac b) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [twoLevelZLaw_def, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, smul_eq_mul, smul_eq_mul]

/-- Mean of `twoLevelZLaw b` is `1` for `1 ≤ b`. -/
theorem integral_id_twoLevelZLaw {b : ℝ} (hb : 1 ≤ b) : ∫ z, z ∂twoLevelZLaw b = 1 := by
  rw [integral_twoLevelZLaw hb (fun z ↦ z)]
  have hb0 : b ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  field_simp [hb0, h1b]

/-- Second moment of `twoLevelZLaw b` is `b + 1 / b - 1` for `1 ≤ b`. -/
theorem integral_sq_twoLevelZLaw {b : ℝ} (hb : 1 ≤ b) :
    ∫ z, z ^ 2 ∂twoLevelZLaw b = b + 1 / b - 1 := by
  rw [integral_twoLevelZLaw hb (fun z ↦ z ^ 2)]
  have hb0 : b ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  field_simp [hb0, h1b]
  ring

/-- `id` belongs to `L²(twoLevelZLaw b)`. -/
theorem memLp_twoLevelZLaw (b : ℝ) : MemLp id 2 (twoLevelZLaw b) := by
  have hi1 : Integrable (fun z : ℝ ↦ z ^ 2)
      (ENNReal.ofReal (b / (1 + b)) • Measure.dirac (1 / b)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2)
      (ENNReal.ofReal (1 / (1 + b)) • Measure.dirac b) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
  rw [twoLevelZLaw_def]
  exact hi1.add_measure hi2

/-- Mean of `X * Z` equals `1` for independent `X ~ Exp(1)` and `Z ~ twoLevelZLaw b`. -/
theorem integral_mul_of_hasLaw_expMeasure_twoLevelZLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : Ω → ℝ} {b : ℝ} (hb : 1 ≤ b) (hXZ : IndepFun X Z P)
    (hX : HasLaw X (expMeasure 1) P) (hZ : HasLaw Z (twoLevelZLaw b) P) :
    ∫ ω, X ω * Z ω ∂P = 1 := by
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hXZ
      hX.aemeasurable.aestronglyMeasurable hZ.aemeasurable.aestronglyMeasurable,
    hX.integral_eq, hZ.integral_eq, TauCeti.Probability.integral_id_expMeasure one_pos,
    inv_one, integral_id_twoLevelZLaw hb, mul_one]

/-- Second moment of `X * Z` equals `2 * (b + 1 / b - 1)` for independent `X ~ Exp(1)` and
`Z ~ twoLevelZLaw b`. -/
theorem integral_mul_sq_of_hasLaw_expMeasure_twoLevelZLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : Ω → ℝ} {b : ℝ} (hb : 1 ≤ b) (hXZ : IndepFun X Z P)
    (hX : HasLaw X (expMeasure 1) P) (hZ : HasLaw Z (twoLevelZLaw b) P) :
    ∫ ω, (X ω * Z ω) ^ 2 ∂P = 2 * (b + 1 / b - 1) := by
  have hsq : (fun ω ↦ (X ω * Z ω) ^ 2) = fun ω ↦ X ω ^ 2 * Z ω ^ 2 := funext fun _ ↦ by ring
  have hind_sq : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Z ω ^ 2) P :=
    ProbabilityTheory.IndepFun.comp hXZ (φ := fun x ↦ x ^ 2) (ψ := fun z ↦ z ^ 2)
      (by fun_prop) (by fun_prop)
  rw [hsq, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_sq
      (hX.aemeasurable.aestronglyMeasurable.pow 2)
      (hZ.aemeasurable.aestronglyMeasurable.pow 2),
    show (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X from rfl,
    show (fun ω ↦ Z ω ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ Z from rfl,
    hX.integral_comp (by fun_prop), hZ.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_expMeasure one_pos, one_pow, div_one,
    integral_sq_twoLevelZLaw hb]

/-- Normalized variance (SCOV) of `X * Z` equals `2 * (b + 1 / b - 1) - 1`. -/
theorem variance_div_sq_integral_mul_of_hasLaw_expMeasure_twoLevelZLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (hXZ : IndepFun X Z P) (hX : HasLaw X (expMeasure 1) P)
    (hZ : HasLaw Z (twoLevelZLaw b) P) :
    Var[fun ω ↦ X ω * Z ω; P] / (∫ ω, X ω * Z ω ∂P) ^ 2 = 2 * (b + 1 / b - 1) - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (twoLevelZLaw b) := isProbabilityMeasure_twoLevelZLaw hb
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hind_sq : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Z ω ^ 2) P :=
    ProbabilityTheory.IndepFun.comp hXZ (φ := fun x ↦ x ^ 2) (ψ := fun z ↦ z ^ 2)
      (by fun_prop) (by fun_prop)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P :=
    hX.integrable_comp (f := fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.integrable_pow_expMeasure one_pos 2)
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P :=
    hZ.integrable_comp (f := fun z : ℝ ↦ z ^ 2) ((memLp_twoLevelZLaw b).integrable_sq)
  have hXZ2 : Integrable (fun ω ↦ (X ω * Z ω) ^ 2) P := by
    have hmul := ProbabilityTheory.IndepFun.integrable_mul hind_sq hX2 hZ2
    exact hmul.congr (ae_of_all _ fun ω ↦ by simp [mul_pow])
  have hmem : MemLp (fun ω ↦ X ω * Z ω) 2 P :=
    (memLp_two_iff_integrable_sq
      (hX.aemeasurable.aestronglyMeasurable.mul hZ.aemeasurable.aestronglyMeasurable)).mpr hXZ2
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_mul_of_hasLaw_expMeasure_twoLevelZLaw hb hXZ hX hZ,
    integral_mul_sq_of_hasLaw_expMeasure_twoLevelZLaw hb hXZ hX hZ,
    one_pow, div_one]

/-- Concrete product-space realization of `scov` for `Y = X * Z` on
`(expMeasure 1).prod (twoLevelZLaw b)`. -/
theorem scov_map_mul_expMeasure_prod_twoLevelZLaw {b : ℝ} (hb : 1 ≤ b) :
    scov (((expMeasure 1).prod (twoLevelZLaw b)).map (fun ω : ℝ × ℝ ↦ ω.1 * ω.2)) =
      2 * (b + 1 / b - 1) - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (twoLevelZLaw b) := isProbabilityMeasure_twoLevelZLaw hb
  let P : Measure (ℝ × ℝ) := (expMeasure 1).prod (twoLevelZLaw b)
  have hX : HasLaw Prod.fst (expMeasure 1) P :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hZ : HasLaw Prod.snd (twoLevelZLaw b) P :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hXZ : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
          one_smul, one_smul]
        change P.map id = P
        rw [Measure.map_id])
  have hlaw : HasLaw (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) (P.map (fun ω : ℝ × ℝ ↦ ω.1 * ω.2)) P :=
    ⟨(measurable_fst.mul measurable_snd).aemeasurable, rfl⟩
  rw [scov_def, ← hlaw.variance_eq, ← hlaw.integral_eq]
  exact variance_div_sq_integral_mul_of_hasLaw_expMeasure_twoLevelZLaw hb hXZ hX hZ

end GammaAndTwoLevel

/-! ### 6. Section V Counterexample Witnesses -/

section SectionFourErrata

/-- Counterexample showing that defining $x^*(\alpha)$ as the infimum of all $x \in (0, 1)$
satisfying $G^{-1}(x) - \alpha^{-1} \int_x^1 G^{-1}(u)\,du \ge c$ collapses to $0$ under
`expMeasure 1` (at $\alpha = 1$, $\varepsilon = 1/10$). -/
theorem erratum_line_1095_inf_x_collapse :
    sInf {x ∈ Set.Ioo (0 : ℝ) 1 |
        generalOutageConst (expMeasure 1) (1 / 10) ≤ generalLimitLHS (expMeasure 1) 1 x} = 0 := by
  let S : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 |
    generalOutageConst (expMeasure 1) (1 / 10) ≤ generalLimitLHS (expMeasure 1) 1 x}
  have hc_lt : generalOutageConst (expMeasure 1) (1 / 10) < 1 := by
    rw [generalOutageConst_expMeasure ⟨by norm_num, by norm_num⟩, outageConst_def]
    have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)
    norm_num at hlog
    linarith
  have hmem_small : ∀ x : ℝ, 0 < x → x ≤ Real.exp (-2) → x ∈ S := by
    intro x hx0 hx_le
    have hexp2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx_le.trans_lt hexp2⟩
    refine ⟨hx, ?_⟩
    rw [generalLimitLHS_expMeasure one_ne_zero hx, div_one, div_one]
    have hlogx : Real.log x ≤ -2 := by
      simpa only [Real.log_exp] using Real.log_le_log hx0 hx_le
    have h1x : 1 ≤ 1 + x := by linarith
    have hprod : 2 ≤ -(1 + x) * Real.log x := by nlinarith
    have hval : 1 ≤ -(1 + x) * Real.log x - (1 - x) := by linarith
    exact hc_lt.le.trans hval
  have hne : S.Nonempty :=
    ⟨Real.exp (-2), hmem_small (Real.exp (-2)) (Real.exp_pos _) le_rfl⟩
  have hlb : BddBelow S := ⟨0, fun x hx ↦ hx.1.1.le⟩
  refine le_antisymm ?_ (le_csInf hne fun x hx ↦ hx.1.1.le)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  let x₀ : ℝ := min (δ / 2) (Real.exp (-2))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (Real.exp_pos _)
  have hx₀_mem : x₀ ∈ S := hmem_small x₀ hx₀_pos (min_le_right _ _)
  exact (csInf_le hlb hx₀_mem).trans ((min_le_left _ _).trans (half_lt_self hδ).le)

/-- Counterexample showing that omitting the factor `α⁻¹` in the $y^*$ threshold definition yields
`yErr > c + α⁻¹` for `expMeasure 1`, `α = 3`, `ε = 1 - exp (-1)` (`c = 1`), violating the upper
bound `y* ≤ c + 1/α`. -/
theorem erratum_eq_46_omits_inv_alpha :
    let ε : ℝ := 1 - Real.exp (-1)
    let yErr : ℝ := sInf {y : ℝ | ∀ z, y < z →
      1 + ∫ t in Set.Ioo (0 : ℝ) z, t ∂expMeasure 1 ≤ z}
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧ generalOutageConst (expMeasure 1) ε = 1 ∧
      generalOutageConst (expMeasure 1) ε + (3 : ℝ)⁻¹ < yErr := by
  intro ε yErr
  have he1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr he1_lt, sub_lt_self 1 (Real.exp_pos _)⟩
  have hc : generalOutageConst (expMeasure 1) ε = 1 := by
    rw [generalOutageConst_expMeasure hε, outageConst_def]
    simp [ε]
  refine ⟨hε, hc, ?_⟩
  rw [hc]
  let S : Set ℝ := {y : ℝ | ∀ z, y < z → 1 + ∫ t in Set.Ioo (0 : ℝ) z, t ∂expMeasure 1 ≤ z}
  have hint_exp (z : ℝ) (hz : 0 ≤ z) :
      ∫ t in Set.Ioo (0 : ℝ) z, t ∂expMeasure 1 = 1 - (1 + z) * Real.exp (-z) := by
    rw [expMeasure, setIntegral_id_Ioo_gammaMeasure_self one_pos hz, one_mul,
      show (1 : ℝ) + 1 = 1 + 1 from rfl, TauCeti.regularizedGamma_add_one one_pos hz,
      TauCeti.regularizedGamma_one hz, Real.rpow_one,
      show (1 : ℝ) + 1 = 2 by norm_num,
      show Real.Gamma 2 = 1 from by simp, div_one]
    ring
  have hpt : (27 / 20 : ℝ) < 1 + ∫ t in Set.Ioo (0 : ℝ) (27 / 20), t ∂expMeasure 1 := by
    rw [hint_exp (27 / 20) (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (x := (27 / 20 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
    norm_num at hsum
    have hexp_lt : Real.exp (-(27 / 20 : ℝ)) < 13 / 47 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    nlinarith
  have hlb : ∀ y ∈ S, (27 / 20 : ℝ) ≤ y := by
    intro y hy
    by_contra hlt
    exact (not_le_of_gt hpt) (hy (27 / 20) (not_le.mp hlt))
  have hne : S.Nonempty := by
    refine ⟨2, fun z hz ↦ ?_⟩
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hnn : ∀ᵐ t ∂expMeasure 1, 0 ≤ t :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
    have hint1 : Integrable id (expMeasure 1) :=
      (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
    have hle1 : ∫ t in Set.Ioo (0 : ℝ) z, t ∂expMeasure 1 ≤ 1 :=
      (setIntegral_le_integral hint1 hnn).trans_eq
        (by simp [TauCeti.Probability.integral_id_expMeasure one_pos])
    linarith
  have hy_ge : (27 / 20 : ℝ) ≤ yErr := le_csInf hne hlb
  linarith

end SectionFourErrata

end Papers.arxiv_2405_12937
