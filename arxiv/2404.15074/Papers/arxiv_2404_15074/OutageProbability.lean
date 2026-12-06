module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mounir Bensalem, Admela Jukan, "Outage
   Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces",
   arXiv:2404.15074 (v1), https://arxiv.org/abs/2404.15074. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15074.OutageAnalysis

/-!
# Probability-Space Derivation of Proposition 2 (`arXiv:2404.15074v1`, Section IV.A)

This module constructs genuine probability measures for the normalized channel power gain
distributions in Section IV.A of Mounir Bensalem and Admela Jukan, *"Outage Probability Analysis
of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces"* (`arXiv:2404.15074v1`), and
derives Eq. (12) and Proposition 2 (repaired Eq. (17)) directly from the outage event
$\Pr(\overline{\iota}_{U(R_{k,j})} < \gamma_T) = \Pr(X \cdot Y \cdot \Upsilon_{U,k,j} <
\gamma_T)$ on a product probability space of independent channel gains:

1. **Normalization of order-statistic and conditional CSI densities**:
   proves nonnegativity and unit total integral $\int_0^\infty f = 1$ for `outdatedMaxPDF`
   (Eq. (23)), `repairedCondPDF` (repaired Eq. (20)), and `repairedInstantPDF` (repaired
   Eq. (25)). (By `counterexample_displayedInstantPDF_not_normalized` in `OutageAnalysis.lean`,
   the paper's displayed density `displayedInstantPDF` of Eq. (25) integrates to $\frac{1}{2}
   \neq 1$ at $N = J = 1, \lambda_U = 1, \rho_1 = 0$, so it does not induce a probability measure
   in general.)
2. **Probability measure `repairedInstantMeasure`**:
   constructs the Lebesgue-weighted probability measure `repairedInstantMeasure K lamU ρ1` on
   $\mathbb{R}$ supported on $(0, \infty)$, and proves its CDF on $[0, \infty)$ equals
   `repairedInstantCDF K lamU ρ1`.
3. **Derivation of Eq. (12) and Proposition 2 from $\Pr(X \cdot Y \cdot \Upsilon < \gamma_T)$**:
   proves `prob_mul_lt_eq_outageIntegral` on any probability space `(Ω, ℙ)` carrying independent
   random variables `X` and `Y`, specializes to Proposition 2 in abstract
   (`prop_two_repaired_outage_eq_prob`), end-to-end `pathSNR`
   (`prop_two_repaired_outage_pathSNR_prob`), and canonical product-measure
   (`prop_two_repaired_outage_prod_measure`) forms, and establishes `[0, 1]` probability bounds.
4. **Piecewise boundary-guarded conditional outage probabilities**:
   defines `conditionalRepairedOutageProb` and `conditionalDisplayedOutageProb` with explicit
   piecewise branches at $\Upsilon \le 0$ and $\gamma_T \le 0$ (avoiding division-by-zero
   conventions), and proves `prop_two_repaired_outage_eq_prob_of_nonneg` for all $\Upsilon \ge 0$
   and $\gamma_T \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2404_15074.outdatedMaxPDF_nonneg`,
  `Papers.arxiv_2404_15074.integral_outdatedMaxPDF_Ioi_eq_one`,
  `Papers.arxiv_2404_15074.repairedCondPDF_nonneg`,
  `Papers.arxiv_2404_15074.integral_repairedCondPDF_Ioi_eq_one`,
  `Papers.arxiv_2404_15074.repairedInstantPDF_nonneg`:
  normalization and nonnegativity of the outdated and repaired instantaneous CSI densities.
- `Papers.arxiv_2404_15074.repairedInstantMeasure`,
  `Papers.arxiv_2404_15074.isProbabilityMeasure_repairedInstantMeasure`,
  `Papers.arxiv_2404_15074.repairedInstantMeasure_real_Iio`:
  genuine probability measure on $\mathbb{R}$ matching `repairedInstantCDF`.
- `Papers.arxiv_2404_15074.prob_mul_lt_eq_outageIntegral`:
  derivation of Eq. (12) from $\Pr(X \cdot Y \cdot \Upsilon < \gamma_T)$ for independent $X, Y$.
- `Papers.arxiv_2404_15074.prop_two_repaired_outage_eq_prob`,
  `Papers.arxiv_2404_15074.prop_two_repaired_outage_pathSNR_prob`,
  `Papers.arxiv_2404_15074.prop_two_repaired_outage_prod_measure`,
  `Papers.arxiv_2404_15074.repairedOutageProb_mem_Icc`:
  product-probability-space derivations and `[0, 1]` bounds for Proposition 2.
- `Papers.arxiv_2404_15074.conditionalRepairedOutageProb`,
  `Papers.arxiv_2404_15074.conditionalDisplayedOutageProb`,
  `Papers.arxiv_2404_15074.conditionalRepairedOutageProb_mem_Icc`,
  `Papers.arxiv_2404_15074.prop_two_repaired_outage_eq_prob_of_nonneg`:
  explicit piecewise boundary-guarded conditional outage probabilities for $\Upsilon \ge 0$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace Papers.arxiv_2404_15074

/-! ### Probability Measures and Product-Space Derivation of Proposition 2 (Eqs. (12) and (17)) -/

private lemma integral_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at h
  rw [h]; ring

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * x))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

/-- Nonnegativity of the outdated CSI maximum order-statistic PDF `outdatedMaxPDF K lamU y` for
$K \ge 1$, $\lambda_U > 0$, and $y \ge 0$. -/
theorem outdatedMaxPDF_nonneg {K : ℕ} (hK : 1 ≤ K) {lamU y : ℝ} (hlam : 0 < lamU) (hy : 0 ≤ y) :
    0 ≤ outdatedMaxPDF K lamU y := by
  rw [outdatedMaxPDF_eq_mul_pow hK]
  have hexp : 0 ≤ expLinkPDF lamU y := by rw [expLinkPDF_def]; positivity
  have hcdf : 0 ≤ expLinkCDF lamU y := by
    rw [expLinkCDF_def, sub_nonneg, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hlam.le
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hexp) (pow_nonneg hcdf _)

/-- Total probability mass $\int_0^\infty f_{|\tilde{g}_{UR_{k,j}}|^2}(y)\,dy = 1$ of the
outdated CSI maximum order-statistic density for $K \ge 1$ and $\lambda_U > 0$. -/
theorem integral_outdatedMaxPDF_Ioi_eq_one {K : ℕ} (hK : 1 ≤ K) {lamU : ℝ} (hlam : 0 < lamU) :
    ∫ y in Ioi (0 : ℝ), outdatedMaxPDF K lamU y = 1 := by
  simp only [outdatedMaxPDF_def]
  rw [integral_const_mul]
  have hcongr :
      (fun y : ℝ ↦
        ∑ s ∈ Finset.range K,
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-(((s : ℝ) + 1) * y) / lamU)) =
      fun y : ℝ ↦
        ∑ s ∈ Finset.range K,
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-((((s : ℝ) + 1) / lamU) * y)) := by
    ext y; refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 2; ring
  have hint_s' :
      ∀ s : ℕ,
        IntegrableOn
          (fun y : ℝ ↦
            (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-((((s : ℝ) + 1) / lamU) * y)))
          (Ioi 0) :=
    fun s ↦ (integrableOn_exp_neg_mul_Ioi (by positivity : 0 < ((s : ℝ) + 1) / lamU)).const_mul _
  rw [hcongr, integral_finsetSum _ (fun s _ ↦ hint_s' s)]
  have hsum :
      (∑ s ∈ Finset.range K,
        ∫ y in Ioi (0 : ℝ),
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-((((s : ℝ) + 1) / lamU) * y))) =
      lamU * ∑ s ∈ Finset.range K, (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hc : 0 < ((s : ℝ) + 1) / lamU := by positivity
    rw [integral_const_mul, integral_exp_neg_div_Ioi hc]
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hsum, show (K : ℝ) / lamU * (lamU * ∑ s ∈ Finset.range K,
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1)) =
    ((K : ℝ) / lamU * lamU) * ∑ s ∈ Finset.range K,
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) by ring,
    div_mul_cancel₀ _ hlam.ne', sum_alternating_choose_div_succ hK]

/-- Nonnegativity of the normalized conditional density `repairedCondPDF lamU ρ1 x y` for
$\lambda_U > 0$ and $\rho_1^2 < 1$. -/
theorem repairedCondPDF_nonneg {lamU ρ1 : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) (x y : ℝ) :
    0 ≤ repairedCondPDF lamU ρ1 x y := by
  rw [repairedCondPDF_def]
  have h1 : 0 < (1 - ρ1 ^ 2) * lamU := mul_pos (sub_pos.mpr hρ) hlam
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le h1.le) (Real.besselI_zero_left_pos _).le

/-- Total conditional probability mass $\int_0^\infty f_{|g|^2 \mid |\tilde{g}|^2}^{\mathrm{rep}}
(x \mid y)\,dx = 1$ for every $y \ge 0$, $\lambda_U > 0$, and $\rho_1^2 < 1$. -/
theorem integral_repairedCondPDF_Ioi_eq_one {lamU ρ1 y : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1)
    (hy : 0 ≤ y) :
    ∫ x in Ioi (0 : ℝ), repairedCondPDF lamU ρ1 x y = 1 := by
  simp only [repairedCondPDF_def]
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  let α := 1 / ((1 - ρ1 ^ 2) * lamU)
  let β := ρ1 * Real.sqrt y / ((1 - ρ1 ^ 2) * lamU)
  have hα : 0 < α := by positivity
  have hcongr :
      (fun x : ℝ ↦
        Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU) *
          Real.besselI 0 (2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU))) =
      fun x : ℝ ↦
        (Real.exp (-(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU)) *
          (Real.exp (-(α * x)) * Real.besselI 0 (2 * β * Real.sqrt x)) := by
    ext x
    have hexp :
        Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) =
          Real.exp (-(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) * Real.exp (-(α * x)) := by
      dsimp only [α]
      rw [← Real.exp_add]
      congr 1
      ring
    have hsqrt :
        2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU) = 2 * β * Real.sqrt x := by
      dsimp only [β]
      rw [mul_comm x y, Real.sqrt_mul hy]
      ring
    rw [hexp, hsqrt]
    ring
  rw [hcongr, integral_const_mul, integral_exp_mul_besselI_zero hα β]
  have hβ2 : β ^ 2 / α = ρ1 ^ 2 * y / ((1 - ρ1 ^ 2) * lamU) := by
    dsimp only [α, β]
    rw [div_pow, mul_pow, Real.sq_sqrt hy]
    field_simp
  rw [hβ2, show 1 / α = (1 - ρ1 ^ 2) * lamU by dsimp only [α]; field_simp]
  have hprod :
      Real.exp (-(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) *
          Real.exp (ρ1 ^ 2 * y / ((1 - ρ1 ^ 2) * lamU)) = 1 := by
    rw [← Real.exp_add, show -(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU) +
        ρ1 ^ 2 * y / ((1 - ρ1 ^ 2) * lamU) = 0 by ring, Real.exp_zero]
  calc
    Real.exp (-(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU) *
        (((1 - ρ1 ^ 2) * lamU) * Real.exp (ρ1 ^ 2 * y / ((1 - ρ1 ^ 2) * lamU))) =
      (Real.exp (-(ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) *
          Real.exp (ρ1 ^ 2 * y / ((1 - ρ1 ^ 2) * lamU))) *
        (((1 - ρ1 ^ 2) * lamU) / ((1 - ρ1 ^ 2) * lamU)) := by ring
    _ = 1 := by rw [hprod, one_mul, div_self (mul_pos h1 hlam).ne']

/-- Nonnegativity of `repairedInstantPDF K lamU ρ1 x` for $K \ge 1$, $\lambda_U > 0$,
$\rho_1^2 < 1$, and $x \ge 0$, proved via the marginalization representation
`integral_repairedCondPDF_mul_outdatedMaxPDF`. -/
theorem repairedInstantPDF_nonneg {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 x : ℝ}
    (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) (hx : 0 ≤ x) :
    0 ≤ repairedInstantPDF K lamU ρ1 x := by
  rw [← integral_repairedCondPDF_mul_outdatedMaxPDF K hlam hρ hx]
  exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
    mul_nonneg (repairedCondPDF_nonneg hlam hρ x y) (outdatedMaxPDF_nonneg hK hlam hy.le)

/-- Integrability of `repairedInstantPDF K lamU ρ1` on `(0, ∞)` for $\lambda_U > 0$ and
$\rho_1^2 < 1$. -/
theorem integrableOn_repairedInstantPDF_Ioi (K : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) :
    IntegrableOn (repairedInstantPDF K lamU ρ1) (Ioi 0) := by
  have hfn :
      repairedInstantPDF K lamU ρ1 = fun x : ℝ ↦
        ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
            Real.exp (-(repairedExpRate s lamU ρ1 * x)) :=
    funext (repairedInstantPDF_def K lamU ρ1)
  rw [hfn]
  refine (integrable_finsetSum (Finset.range K) fun s _ ↦ ?_).const_mul _
  exact (integrableOn_exp_neg_mul_Ioi (repairedExpRate_pos s hlam hρ)).const_mul _

/-- Real-valued density of `repairedInstantPDF K lamU ρ1` supported on `(0, ∞)` and vanishing on
`(-∞, 0]`. -/
@[nolint defsWithUnderscore]
def repairedInstantPDFReal (K : ℕ) (lamU ρ1 x : ℝ) : ℝ :=
  if 0 < x then repairedInstantPDF K lamU ρ1 x else 0

/-- `ℝ≥0∞`-valued Lebesgue density of the repaired instantaneous CSI channel power gain. -/
@[nolint defsWithUnderscore]
def repairedInstantDensity (K : ℕ) (lamU ρ1 x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (repairedInstantPDFReal K lamU ρ1 x)

/-- Probability measure on `ℝ` for the repaired instantaneous CSI channel power gain
$|g_{UR_{k,j}}|^2$ (or $|g_{R_{k,j}B}|^2$), defined as Lebesgue measure weighted by
`repairedInstantDensity`. -/
@[nolint defsWithUnderscore]
def repairedInstantMeasure (K : ℕ) (lamU ρ1 : ℝ) : Measure ℝ :=
  volume.withDensity (repairedInstantDensity K lamU ρ1)

@[fun_prop]
theorem measurable_repairedInstantPDFReal (K : ℕ) (lamU ρ1 : ℝ) :
    Measurable (repairedInstantPDFReal K lamU ρ1) := by
  unfold repairedInstantPDFReal
  have hfn :
      repairedInstantPDF K lamU ρ1 = fun x : ℝ ↦
        ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
            Real.exp (-(repairedExpRate s lamU ρ1 * x)) :=
    funext (repairedInstantPDF_def K lamU ρ1)
  have hcont : Continuous (repairedInstantPDF K lamU ρ1) := by rw [hfn]; fun_prop
  exact Measurable.ite measurableSet_Ioi hcont.measurable measurable_const

@[fun_prop]
theorem measurable_repairedInstantDensity (K : ℕ) (lamU ρ1 : ℝ) :
    Measurable (repairedInstantDensity K lamU ρ1) :=
  (measurable_repairedInstantPDFReal K lamU ρ1).ennreal_ofReal

theorem repairedInstantPDFReal_nonneg {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) (x : ℝ) :
    0 ≤ repairedInstantPDFReal K lamU ρ1 x := by
  unfold repairedInstantPDFReal
  split_ifs with hx
  · exact repairedInstantPDF_nonneg hK hlam hρ hx.le
  · exact le_rfl

theorem integrable_repairedInstantPDFReal (K : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) :
    Integrable (repairedInstantPDFReal K lamU ρ1) := by
  have hind : repairedInstantPDFReal K lamU ρ1 = (Ioi 0).indicator (repairedInstantPDF K lamU ρ1) :=
    funext fun x ↦ by simp [repairedInstantPDFReal, Set.indicator, mem_Ioi]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_repairedInstantPDF_Ioi K hlam hρ

theorem integral_repairedInstantPDFReal_eq_one {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 : ℝ}
    (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) :
    ∫ x, repairedInstantPDFReal K lamU ρ1 x = 1 := by
  have hind : repairedInstantPDFReal K lamU ρ1 = (Ioi 0).indicator (repairedInstantPDF K lamU ρ1) :=
    funext fun x ↦ by simp [repairedInstantPDFReal, Set.indicator, mem_Ioi]
  rw [hind, integral_indicator measurableSet_Ioi, integral_repairedInstantPDF_Ioi_eq_one hK hlam hρ]

/-- `repairedInstantMeasure K lamU ρ1` is a genuine probability measure on `ℝ` for $K \ge 1$,
$\lambda_U > 0$, and $\rho_1^2 < 1$. -/
theorem isProbabilityMeasure_repairedInstantMeasure {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 : ℝ}
    (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) :
    IsProbabilityMeasure (repairedInstantMeasure K lamU ρ1) := by
  refine ⟨?_⟩
  rw [repairedInstantMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq :
      ENNReal.ofReal (∫ x, repairedInstantPDFReal K lamU ρ1 x) =
        ∫⁻ x, repairedInstantDensity K lamU ρ1 x :=
    ofReal_integral_eq_lintegral_ofReal (integrable_repairedInstantPDFReal K hlam hρ)
      (ae_of_all _ (repairedInstantPDFReal_nonneg hK hlam hρ))
  rw [← heq, integral_repairedInstantPDFReal_eq_one hK hlam hρ, ENNReal.ofReal_one]

/-- `repairedInstantMeasure K lamU ρ1` assigns measure zero to `(-∞, 0]`. -/
@[simp]
theorem repairedInstantMeasure_Iic_zero (K : ℕ) (lamU ρ1 : ℝ) :
    repairedInstantMeasure K lamU ρ1 (Iic 0) = 0 := by
  rw [repairedInstantMeasure, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  have hnot : ¬ (0 < x) := not_lt.mpr hx
  simp [repairedInstantDensity, repairedInstantPDFReal, hnot]

/-- Samples from `repairedInstantMeasure K lamU ρ1` are almost surely strictly positive. -/
theorem ae_pos_repairedInstantMeasure (K : ℕ) (lamU ρ1 : ℝ) :
    ∀ᵐ x ∂repairedInstantMeasure K lamU ρ1, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using repairedInstantMeasure_Iic_zero K lamU ρ1

/-- Nonnegativity of `repairedInstantCDF K lamU ρ1 x` for $K \ge 1$, $\lambda_U > 0$,
$\rho_1^2 < 1$, and $x \ge 0$. -/
theorem repairedInstantCDF_nonneg {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 x : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) (hx : 0 ≤ x) :
    0 ≤ repairedInstantCDF K lamU ρ1 x := by
  rw [← integral_repairedInstantPDF_eq_repairedInstantCDF K hlam hρ x]
  exact intervalIntegral.integral_nonneg hx fun u hu ↦
    repairedInstantPDF_nonneg hK hlam hρ hu.1

/-- For $K \ge 1$, $\lambda_U > 0$, $\rho_1^2 < 1$, and $x \ge 0$, the cumulative distribution
function `(repairedInstantMeasure K lamU ρ1).real (Iio x)` equals `repairedInstantCDF K lamU ρ1 x`
(and `0` for $x \le 0$). -/
theorem repairedInstantMeasure_real_Iio {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) (x : ℝ) :
    (repairedInstantMeasure K lamU ρ1).real (Iio x) =
      if 0 ≤ x then repairedInstantCDF K lamU ρ1 x else 0 := by
  split_ifs with hx
  · rw [Measure.real_def, repairedInstantMeasure, withDensity_apply _ measurableSet_Iio]
    have hl :
        ∫⁻ u in Iio x, repairedInstantDensity K lamU ρ1 u =
          ENNReal.ofReal (∫ u in Ioo (0 : ℝ) x, repairedInstantPDF K lamU ρ1 u) := by
      have hsplit : Iio x = (Iio x ∩ Iic 0) ∪ Ioo (0 : ℝ) x := by
        ext u; simp only [mem_union, mem_inter_iff, mem_Iio, mem_Iic, mem_Ioo]; constructor
        · intro hu; rcases le_or_gt u 0 with hu0 | hu0
          · exact Or.inl ⟨hu, hu0⟩
          · exact Or.inr ⟨hu0, hu⟩
        · rintro (⟨hu, _⟩ | ⟨_, hu⟩) <;> exact hu
      have hdisj : Disjoint (Iio x ∩ Iic 0) (Ioo (0 : ℝ) x) := by
        rw [Set.disjoint_left]
        rintro u ⟨_, hu0⟩ ⟨hu0', _⟩
        exact not_lt.mpr hu0 hu0'
      rw [hsplit, Measure.restrict_union hdisj measurableSet_Ioo, lintegral_add_measure]
      have hzero : ∫⁻ u in Iio x ∩ Iic 0, repairedInstantDensity K lamU ρ1 u = 0 := by
        refine setLIntegral_eq_zero (measurableSet_Iio.inter measurableSet_Iic) fun u hu ↦ ?_
        simp [repairedInstantDensity, repairedInstantPDFReal, not_lt.mpr hu.2]
      rw [hzero, zero_add]
      have hcongr_l :
          EqOn (repairedInstantDensity K lamU ρ1)
            (fun u ↦ ENNReal.ofReal (repairedInstantPDF K lamU ρ1 u)) (Ioo 0 x) := by
        intro u hu
        simp [repairedInstantDensity, repairedInstantPDFReal, hu.1]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_l]
      have hint_Ioo : IntegrableOn (repairedInstantPDF K lamU ρ1) (Ioo 0 x) :=
        (integrableOn_repairedInstantPDF_Ioi K hlam hρ).mono_set Ioo_subset_Ioi_self
      have hnn : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) x)), 0 ≤ repairedInstantPDF K lamU ρ1 u :=
        (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
          repairedInstantPDF_nonneg hK hlam hρ hu.1.le
      exact (ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn).symm
    rw [hl, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
      integral_repairedInstantPDF_eq_repairedInstantCDF K hlam hρ x,
      ENNReal.toReal_ofReal (repairedInstantCDF_nonneg hK hlam hρ hx)]
  · rw [Measure.real_def]
    have hsub : Iio x ⊆ Iic 0 := fun u hu ↦ le_of_lt (lt_trans hu (not_le.mp hx))
    have hzero : repairedInstantMeasure K lamU ρ1 (Iio x) = 0 :=
      measure_mono_null hsub (repairedInstantMeasure_Iic_zero K lamU ρ1)
    rw [hzero, ENNReal.toReal_zero]

/-- **Derivation of Eq. (12) from $\Pr(X \cdot Y \cdot \Upsilon < \gamma_T)$ on a probability space
of independent random variables**:
for any probability space `(Ω, P_meas)` and independent positive random variables
$X, Y : \Omega \to \mathbb{R}$ where $X$ has CDF `cdfUR` on $(0, \infty)$ and $Y$ has Lebesgue
density `pdfRB` on $(0, \infty)$,
$P_{\mathrm{meas}}(X \cdot Y \cdot \Upsilon < \gamma_T) = \int_0^\infty F_X\left(\frac{\gamma_T}{y
\Upsilon}\right) f_Y(y)\,dy$ whenever $\Upsilon > 0$ and $\gamma_T > 0$. -/
theorem prob_mul_lt_eq_outageIntegral {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    [IsProbabilityMeasure P_meas] {X Y : Ω → ℝ} {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {cdfUR pdfRB : ℝ → ℝ} (hIndep : X ⟂ᵢ[P_meas] Y) (hX : HasLaw X μX P_meas)
    (hY : HasLaw Y
      (volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then pdfRB y else 0))) P_meas)
    (hX_cdf : ∀ x : ℝ, 0 < x → μX.real (Iio x) = cdfUR x)
    (hpdf_meas : Measurable pdfRB) (hpdf_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ pdfRB y)
    (hpdf_int : IntegrableOn pdfRB (Ioi 0)) {Υ γT : ℝ} (hΥ : 0 < Υ) (hγT : 0 < γT) :
    P_meas.real {ω | X ω * Y ω * Υ < γT} = outageIntegral cdfUR pdfRB Υ γT := by
  let μY : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then pdfRB y else 0))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 * Υ < γT}
  have hS_meas : MeasurableSet S :=
    measurableSet_Iio.preimage ((measurable_fst.mul measurable_snd).mul_const Υ)
  have hXY_law : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P_meas := hIndep.hasLaw_prod hX hY
  have hmap_real : P_meas.real {ω | X ω * Y ω * Υ < γT} = (μX.prod μY).real S := by
    have hpre : {ω | X ω * Y ω * Υ < γT} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
    rw [hpre, Measure.real_def, Measure.real_def, ← hXY_law.map_eq,
      Measure.map_apply_of_aemeasurable hXY_law.aemeasurable hS_meas]
  rw [hmap_real, Measure.real_def, Measure.prod_apply_symm hS_meas]
  have hY_dens_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then pdfRB y else 0)) :=
    (Measurable.ite measurableSet_Ioi hpdf_meas measurable_const).ennreal_ofReal
  have hslice_meas : Measurable (fun y : ℝ ↦ μX {x | (x, y) ∈ S}) := by
    simpa [S] using measurable_measure_prodMk_right hS_meas
  change (∫⁻ y : ℝ, μX {x | (x, y) ∈ S} ∂μY).toReal = outageIntegral cdfUR pdfRB Υ γT
  dsimp only [μY]
  rw [lintegral_withDensity_eq_lintegral_mul volume hY_dens_meas hslice_meas]
  let g : ℝ → ℝ := fun y ↦ (μX {x | (x, y) ∈ S}).toReal * (if 0 < y then pdfRB y else 0)
  have hg_meas : Measurable g :=
    hslice_meas.ennreal_toReal.mul (Measurable.ite measurableSet_Ioi hpdf_meas measurable_const)
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    refine mul_nonneg ENNReal.toReal_nonneg ?_
    split_ifs with hy
    · exact hpdf_nonneg y hy
    · exact le_rfl
  have hg_int : Integrable g := by
    have hind : Integrable (fun y : ℝ ↦ if 0 < y then pdfRB y else 0) := by
      have heq : (fun y : ℝ ↦ if 0 < y then pdfRB y else 0) = (Ioi 0).indicator pdfRB :=
        funext fun y ↦ by simp [Set.indicator, mem_Ioi]
      rw [heq, integrable_indicator_iff measurableSet_Ioi]
      exact hpdf_int
    refine hind.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y)]
    dsimp only [g]
    have hle1 : (μX {x | (x, y) ∈ S}).toReal ≤ 1 := by
      rw [← Measure.real_def]; exact measureReal_le_one
    split_ifs with hy
    · calc
        (μX {x | (x, y) ∈ S}).toReal * pdfRB y ≤ 1 * pdfRB y :=
          mul_le_mul_of_nonneg_right hle1 (hpdf_nonneg y hy)
        _ = pdfRB y := one_mul _
    · simp
  have hofReal :
      ENNReal.ofReal (∫ y, g y) =
        ∫⁻ y, ENNReal.ofReal (if 0 < y then pdfRB y else 0) * μX {x | (x, y) ∈ S} := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [g]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μX _), mul_comm]
  simp only [Pi.mul_apply]
  rw [← hofReal, ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)]
  have hg_ind :
      (∫ y, g y) = ∫ y in Ioi (0 : ℝ), cdfUR (γT / (y * Υ)) * pdfRB y := by
    have heq : g = (Ioi 0).indicator (fun y ↦ cdfUR (γT / (y * Υ)) * pdfRB y) := by
      ext y
      dsimp only [g]
      by_cases hy : 0 < y
      · have hslice : {x : ℝ | (x, y) ∈ S} = Iio (γT / (y * Υ)) := by
          ext x
          exact (outage_event_iff hΥ hy).1.trans (outage_event_iff hΥ hy).2
        have harg_pos : 0 < γT / (y * Υ) := div_pos hγT (mul_pos hy hΥ)
        simp only [hy, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr hy)]
        rw [hslice, ← Measure.real_def, hX_cdf _ harg_pos]
      · simp [hy, Set.indicator_of_notMem]
    rw [heq, integral_indicator measurableSet_Ioi]
  rw [outageIntegral_def]
  exact hg_ind

/-- **Proposition 2 (product probability space derivation of repaired Eq. (17), `outage24.tex`,
lines 377–379, 385–388, 412–417)**:
for any probability space `(Ω, P_meas)` and independent random variables
$X, Y : \Omega \to \mathbb{R}$ with
$X \sim \mathrm{repairedInstantMeasure}(NJ, \lambda_U, \rho_1)$ and
$Y \sim \mathrm{repairedInstantMeasure}(NJ, \lambda_B, \rho_2)$, the outage probability
$P_{\mathrm{meas}}(X \cdot Y \cdot \Upsilon < \gamma_T)$ equals both the outage integral Eq. (12)
and the closed-form Bessel-$K_1$ expression `repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`. -/
theorem prop_two_repaired_outage_eq_prob {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    [IsProbabilityMeasure P_meas] {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 Υ γT : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1)
    (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 < Υ) (hγT : 0 < γT) {X Y : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P_meas] Y) (hX : HasLaw X (repairedInstantMeasure (N * J) lamU ρ1) P_meas)
    (hY : HasLaw Y (repairedInstantMeasure (N * J) lamB ρ2) P_meas) :
    P_meas.real {ω | X ω * Y ω * Υ < γT} =
        outageIntegral (repairedInstantCDF (N * J) lamU ρ1)
          (repairedInstantPDF (N * J) lamB ρ2) Υ γT ∧
      P_meas.real {ω | X ω * Y ω * Υ < γT} =
        repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  have hK : 1 ≤ N * J := Nat.mul_pos hN hJ
  have : IsProbabilityMeasure (repairedInstantMeasure (N * J) lamU ρ1) :=
    isProbabilityMeasure_repairedInstantMeasure hK hlamU hρ1
  have hfn :
      repairedInstantPDF (N * J) lamB ρ2 = fun x : ℝ ↦
        (((N * J : ℕ) : ℝ) / lamB) * ∑ s ∈ Finset.range (N * J),
          (-1 : ℝ) ^ s * ((N * J - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ2 ^ 2 + 1) *
            Real.exp (-(repairedExpRate s lamB ρ2 * x)) :=
    funext (repairedInstantPDF_def (N * J) lamB ρ2)
  have hpdf_meas : Measurable (repairedInstantPDF (N * J) lamB ρ2) := by rw [hfn]; fun_prop
  have hprob :
      P_meas.real {ω | X ω * Y ω * Υ < γT} =
        outageIntegral (repairedInstantCDF (N * J) lamU ρ1)
          (repairedInstantPDF (N * J) lamB ρ2) Υ γT :=
    prob_mul_lt_eq_outageIntegral hIndep hX hY
      (fun x hx ↦ by
        rw [repairedInstantMeasure_real_Iio hK hlamU hρ1 x]; simp [hx.le])
      hpdf_meas (fun y hy ↦ repairedInstantPDF_nonneg hK hlamB hρ2 hy.le)
      (integrableOn_repairedInstantPDF_Ioi (N * J) hlamB hρ2) hΥ hγT
  exact ⟨hprob, hprob.trans (prop_two_repaired_outage_eq_integral N J hlamU hlamB hρ1 hρ2 hΥ hγT)⟩

/-- **Proposition 2 in terms of end-to-end `pathSNR` (`outage24.tex`, Eqs. (5), (12), and (17))**:
on any probability space `(Ω, P_meas)` carrying independent complex channel gains
$g_{UR}, g_{RB} : \Omega \to \mathbb{C}$ whose squared moduli $|g_{UR}|^2$ and $|g_{RB}|^2$ follow
`repairedInstantMeasure (N * J) lamU ρ1` and `repairedInstantMeasure (N * J) lamB ρ2`,
the outage probability $P_{\mathrm{meas}}(\overline{\iota}_{U(R_{k,j})} < \gamma_T)$ for target rate
$r > 0$ ($\gamma_T = 2^{2r} - 1$) equals `repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`. -/
theorem prop_two_repaired_outage_pathSNR_prob {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {N J M' : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 P ν N0 dUR dRB r : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB)
    (hρ1 : ρ1 ^ 2 < 1) (hρ2 : ρ2 ^ 2 < 1) {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ)
    (hΥ : 0 < upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ) (hr : 0 < r)
    {gUR gRB : Ω → ℂ}
    (hIndep : (fun ω ↦ ‖gUR ω‖ ^ 2) ⟂ᵢ[P_meas] (fun ω ↦ ‖gRB ω‖ ^ 2))
    (hX : HasLaw (fun ω ↦ ‖gUR ω‖ ^ 2) (repairedInstantMeasure (N * J) lamU ρ1) P_meas)
    (hY : HasLaw (fun ω ↦ ‖gRB ω‖ ^ 2) (repairedInstantMeasure (N * J) lamB ρ2) P_meas) :
    P_meas.real {ω | pathSNR P ν N0 (gUR ω) (gRB ω) a dUR dRB δ Ψ θ Φ < snrThreshold r} =
      repairedOutageProb N J lamU lamB ρ1 ρ2 (upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ)
        (snrThreshold r) := by
  have hev :
      {ω | pathSNR P ν N0 (gUR ω) (gRB ω) a dUR dRB δ Ψ θ Φ < snrThreshold r} =
        {ω | ‖gUR ω‖ ^ 2 * ‖gRB ω‖ ^ 2 * upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ <
          snrThreshold r} := by
    ext ω
    simp only [mem_ofPred_eq, pathSNR_eq_gains_mul_upsilonParam P ν N0 (gUR ω) (gRB ω) ha hdUR hdRB]
  rw [hev]
  exact (prop_two_repaired_outage_eq_prob hN hJ hlamU hlamB hρ1 hρ2 hΥ (snrThreshold_pos hr)
    hIndep hX hY).2

/-- **Canonical product-probability-space instantiation of Proposition 2**:
on `ℝ × ℝ` equipped with the product probability measure
`μ := (repairedInstantMeasure (N * J) lamU ρ1).prod (repairedInstantMeasure (N * J) lamB ρ2)`,
the coordinate projections `Prod.fst` and `Prod.snd` are independent and
`μ.real {p | p.1 * p.2 * Υ < γT} = repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`. -/
theorem prop_two_repaired_outage_prod_measure {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 Υ γT : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1)
    (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 < Υ) (hγT : 0 < γT) :
    let μX := repairedInstantMeasure (N * J) lamU ρ1
    let μY := repairedInstantMeasure (N * J) lamB ρ2
    IsProbabilityMeasure (μX.prod μY) ∧
      ((Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μX.prod μY] (Prod.snd : ℝ × ℝ → ℝ)) ∧
      (μX.prod μY).real {p : ℝ × ℝ | p.1 * p.2 * Υ < γT} =
        repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  intro μX μY
  have hK : 1 ≤ N * J := Nat.mul_pos hN hJ
  have : IsProbabilityMeasure μX := isProbabilityMeasure_repairedInstantMeasure hK hlamU hρ1
  have : IsProbabilityMeasure μY := isProbabilityMeasure_repairedInstantMeasure hK hlamB hρ2
  have : IsProbabilityMeasure (μX.prod μY) := inferInstance
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μX.prod μY] (Prod.snd : ℝ × ℝ → ℝ) :=
    indepFun_prod measurable_id measurable_id
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μX (μX.prod μY) :=
    MeasurePreserving.hasLaw measurePreserving_fst
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μY (μX.prod μY) :=
    MeasurePreserving.hasLaw measurePreserving_snd
  refine ⟨inferInstance, hIndep, ?_⟩
  exact (prop_two_repaired_outage_eq_prob hN hJ hlamU hlamB hρ1 hρ2 hΥ hγT hIndep hX hY).2

/-- Since `repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT` equals a probability on a product
probability space, it lies in `[0, 1]` for all $N, J \ge 1$, $\lambda_U, \lambda_B > 0$,
$\rho_1^2, \rho_2^2 < 1$, $\Upsilon > 0$, and $\gamma_T > 0$. -/
theorem repairedOutageProb_mem_Icc {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 Υ γT : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1)
    (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 < Υ) (hγT : 0 < γT) :
    0 ≤ repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT ∧
      repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT ≤ 1 := by
  have hprod := prop_two_repaired_outage_prod_measure hN hJ hlamU hlamB hρ1 hρ2 hΥ hγT
  have : IsProbabilityMeasure ((repairedInstantMeasure (N * J) lamU ρ1).prod
      (repairedInstantMeasure (N * J) lamB ρ2)) := hprod.1
  rw [← hprod.2.2]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Piecewise boundary-guarded conditional outage probability $F_{\overline{\iota}_{U(R_{k,j})}}
(\gamma_T \mid \Upsilon)$ covering both the active-path regime ($\Upsilon > 0, \gamma_T > 0$) and
the all-failed / zero-gain boundary ($\Upsilon \le 0$, where $\mathrm{SNR} = 0 < \gamma_T$ holds
iff $\gamma_T > 0$) without relying on division-by-zero conventions. -/
@[nolint defsWithUnderscore]
def conditionalRepairedOutageProb (N J : ℕ) (lamU lamB ρ1 ρ2 Υ γT : ℝ) : ℝ :=
  if 0 < Υ then
    if 0 < γT then repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT else 0
  else if 0 < γT then 1 else 0

/-- Piecewise boundary-guarded conditional outage probability for the paper's displayed formula
`displayedOutageProb`, covering $\Upsilon \le 0$ and $\gamma_T \le 0$ explicitly without relying on
division-by-zero conventions. -/
@[nolint defsWithUnderscore]
def conditionalDisplayedOutageProb (N J : ℕ) (lamU lamB ρ1 ρ2 Υ γT : ℝ) : ℝ :=
  if 0 < Υ then
    if 0 < γT then displayedOutageProb N J lamU lamB ρ1 ρ2 Υ γT else 0
  else if 0 < γT then 1 else 0

@[simp]
theorem conditionalRepairedOutageProb_of_pos {N J : ℕ} {lamU lamB ρ1 ρ2 Υ γT : ℝ}
    (hΥ : 0 < Υ) (hγT : 0 < γT) :
    conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT =
      repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  simp [conditionalRepairedOutageProb, hΥ, hγT]

@[simp]
theorem conditionalRepairedOutageProb_zero_upsilon (N J : ℕ) (lamU lamB ρ1 ρ2 γT : ℝ) :
    conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 0 γT = if 0 < γT then 1 else 0 := by
  simp [conditionalRepairedOutageProb]

@[simp]
theorem conditionalDisplayedOutageProb_of_pos {N J : ℕ} {lamU lamB ρ1 ρ2 Υ γT : ℝ}
    (hΥ : 0 < Υ) (hγT : 0 < γT) :
    conditionalDisplayedOutageProb N J lamU lamB ρ1 ρ2 Υ γT =
      displayedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  simp [conditionalDisplayedOutageProb, hΥ, hγT]

@[simp]
theorem conditionalDisplayedOutageProb_zero_upsilon (N J : ℕ) (lamU lamB ρ1 ρ2 γT : ℝ) :
    conditionalDisplayedOutageProb N J lamU lamB ρ1 ρ2 0 γT = if 0 < γT then 1 else 0 := by
  simp [conditionalDisplayedOutageProb]

/-- `conditionalRepairedOutageProb` always lies in `[0, 1]` on the valid parameter domain, including
the boundary $\Upsilon = 0$ and $\gamma_T \le 0$. -/
theorem conditionalRepairedOutageProb_mem_Icc {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 Υ : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1)
    (hρ2 : ρ2 ^ 2 < 1) (γT : ℝ) :
    0 ≤ conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT ∧
      conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT ≤ 1 := by
  unfold conditionalRepairedOutageProb
  split_ifs with hΥ hγT hγT'
  · exact repairedOutageProb_mem_Icc hN hJ hlamU hlamB hρ1 hρ2 hΥ hγT
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- For every $\Upsilon \ge 0$ and $\gamma_T \in \mathbb{R}$ (including $\Upsilon = 0$ and
$\gamma_T \le 0$), the outage probability
$P_{\mathrm{meas}}(X \cdot Y \cdot \Upsilon < \gamma_T)$ on any product-law probability space
equals `conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`. -/
theorem prop_two_repaired_outage_eq_prob_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {lamU lamB ρ1 ρ2 Υ : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1)
    (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 ≤ Υ) (γT : ℝ) {X Y : Ω → ℝ} (hIndep : X ⟂ᵢ[P_meas] Y)
    (hX : HasLaw X (repairedInstantMeasure (N * J) lamU ρ1) P_meas)
    (hY : HasLaw Y (repairedInstantMeasure (N * J) lamB ρ2) P_meas) :
    P_meas.real {ω | X ω * Y ω * Υ < γT} =
      conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  rcases hΥ.eq_or_lt with rfl | hΥpos
  · simp only [mul_zero, conditionalRepairedOutageProb_zero_upsilon]
    split_ifs with hγT
    · have huniv : {ω : Ω | (0 : ℝ) < γT} = Set.univ := Set.ext fun _ ↦ iff_true_intro hγT
      rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    · have hempty : {ω : Ω | (0 : ℝ) < γT} = ∅ := Set.ext fun _ ↦ iff_false_intro hγT
      rw [hempty, measureReal_empty]
  · by_cases hγT : 0 < γT
    · rw [conditionalRepairedOutageProb_of_pos hΥpos hγT]
      exact (prop_two_repaired_outage_eq_prob hN hJ hlamU hlamB hρ1 hρ2 hΥpos hγT hIndep hX hY).2
    · simp only [conditionalRepairedOutageProb, hΥpos, ↓reduceIte, hγT]
      have hX_pos : ∀ᵐ ω ∂P_meas, 0 < X ω :=
        ae_of_ae_map hX.aemeasurable
          (by rw [hX.map_eq]; exact ae_pos_repairedInstantMeasure (N * J) lamU ρ1)
      have hY_pos : ∀ᵐ ω ∂P_meas, 0 < Y ω :=
        ae_of_ae_map hY.aemeasurable
          (by rw [hY.map_eq]; exact ae_pos_repairedInstantMeasure (N * J) lamB ρ2)
      have hnull : P_meas {ω | X ω * Y ω * Υ < γT} = 0 := by
        refine measure_mono_null (s := {ω | X ω * Y ω * Υ < γT})
          (t := {ω | ¬ (0 < X ω)} ∪ {ω | ¬ (0 < Y ω)}) ?_ ?_
        · intro ω hω
          by_contra hnot
          simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
          have hpos : 0 < X ω * Y ω * Υ := mul_pos (mul_pos hnot.1 hnot.2) hΥpos
          exact hγT (lt_trans hpos hω)
        · exact measure_union_null (ae_iff.mp hX_pos) (ae_iff.mp hY_pos)
      rw [Measure.real_def, hnull, ENNReal.toReal_zero]

end Papers.arxiv_2404_15074
