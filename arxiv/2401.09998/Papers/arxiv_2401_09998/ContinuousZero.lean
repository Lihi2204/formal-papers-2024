module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, and Yuan Tan,
   "On the anti-concentration functions of some familiar families of distributions",
   arXiv:2401.09998 (2024-01-18), https://arxiv.org/abs/2401.09998.
   Original paper copyright (c) 2024 Ze-Chun Hu, Renming Song, and Yuan Tan, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2401_09998.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Continuous Vanishing Anti-Concentration Functions

Vanishing of the standardized anti-concentration function `antiConcFun P X y = 0` for `y > 0`
across the five continuous distribution families (Gamma, Pareto, Weibull, log-normal, and Beta)
studied in Ze-Chun Hu, Renming Song, and Yuan Tan, *On the anti-concentration functions of some
familiar families of distributions* (`arXiv:2401.09998`, staged at
`main.tex`, dated `2024-01-18`).

## Main declarations

- `Papers.arxiv_2401_09998.gammaPDFReal_scale_eq`,
  `Papers.arxiv_2401_09998.antiConcFun_gammaMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_gammaMeasure_rate`,
  `Papers.arxiv_2401_09998.antiConcFun_gamma`: vanishing of `antiConcFun` for positive-parameter
  Gamma distributions (in both scale and rate parameterizations).
- `Papers.arxiv_2401_09998.antiConcFun_paretoMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_pareto`: vanishing of `antiConcFun` for Pareto distributions
  with shape `r > 2` and threshold `A > 0`.
- `Papers.arxiv_2401_09998.weibullPDFReal_rate_eq`,
  `Papers.arxiv_2401_09998.antiConcFun_weibullMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_weibullMeasure_scale`,
  `Papers.arxiv_2401_09998.antiConcFun_weibull`: vanishing of `antiConcFun` for positive-parameter
  Weibull distributions (in both rate and scale parameterizations).
- `Papers.arxiv_2401_09998.logNormalPDFReal_stdDev_eq`,
  `Papers.arxiv_2401_09998.antiConcFun_logNormalMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_logNormalMeasure_real`,
  `Papers.arxiv_2401_09998.antiConcFun_logNormal`: vanishing of `antiConcFun` for log-normal
  distributions (both for `α, σ > 0` and for arbitrary `α ∈ ℝ`, `σ > 0`).
- `Papers.arxiv_2401_09998.antiConcFun_betaMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_beta`: vanishing of `antiConcFun` for positive-parameter Beta
  distributions.

## Source correspondence

- `main.tex`, Sections 3.5–3.9 (`lines 468-670`):
  - Section 3.5 (`\label{thmgamma}`): `gammaPDFReal_scale_eq`, `antiConcFun_gammaMeasure`,
    `antiConcFun_gammaMeasure_rate`, `antiConcFun_gamma`.
  - Section 3.6 (`\label{thmpareto}`): `antiConcFun_paretoMeasure`, `antiConcFun_pareto`.
  - Section 3.7 (`\label{thmweibull}`): `weibullPDFReal_rate_eq`, `antiConcFun_weibullMeasure`,
    `antiConcFun_weibullMeasure_scale`, `antiConcFun_weibull`.
  - Section 3.8 (`\label{thmlog}`): `logNormalPDFReal_stdDev_eq`,
    `antiConcFun_logNormalMeasure`, `antiConcFun_logNormalMeasure_real`, `antiConcFun_logNormal`.
  - Section 3.9 (`\label{thmbeta}`): `antiConcFun_betaMeasure`, `antiConcFun_beta`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat NNReal Topology

namespace Papers.arxiv_2401_09998

private lemma tendsto_inv_natCast_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    |>.congr (fun k ↦ by rw [one_div]), Eventually.of_forall fun k ↦ ?_⟩
  simp only [mem_Ioi, inv_pos]
  positivity

private lemma tendsto_rpow_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (x * Real.log x)) (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_mul] using
        (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hmul
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos hx x, mul_comm]

/-! ### Section 3.5: Gamma Distribution -/

section Gamma

/-- Mathlib's `gammaPDFReal α β⁻¹ x` matches the scale-parameterized Gamma density
`x ^ (α - 1) * exp (-(x / β)) / (Γ(α) * β ^ α)` for `β > 0` and `x > 0`. -/
theorem gammaPDFReal_scale_eq {α β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    gammaPDFReal α β⁻¹ x = x ^ (α - 1) * Real.exp (-(x / β)) / (Real.Gamma α * β ^ α) := by
  rw [gammaPDFReal_of_nonneg hx.le, Real.inv_rpow hβ.le, ← div_eq_inv_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma antiConcProb_gammaMeasure_one_tendsto_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℕ ↦ antiConcProb (gammaMeasure ((k : ℝ) + 1)⁻¹ 1) id y) atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by simp only [α]; positivity
  have hα_lim : Tendsto α atTop (𝓝[>] 0) := tendsto_inv_natCast_add_one
  have hev_lt : ∀ᶠ k in atTop, α k < y ^ 2 :=
    (hα_lim.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (sq_pos_of_pos hy))
  have hbound : ∀ᶠ k in atTop,
      antiConcProb (gammaMeasure (α k) 1) id y ≤
        1 - Real.exp (-(α k)) * (α k) ^ (α k) / Real.Gamma (α k + 1) := by
    filter_upwards [hev_lt] with k hk
    have ha : 0 < α k := hα_pos k
    have hp : IsProbabilityMeasure (gammaMeasure (α k) 1) :=
      isProbabilityMeasure_gammaMeasure ha one_pos
    have hlow : ∫ x, x ∂gammaMeasure (α k) 1 - y * √Var[id; gammaMeasure (α k) 1] ≤ 0 := by
      rw [integral_id_gammaMeasure ha one_pos, variance_id_gammaMeasure ha one_pos, one_pow,
        div_one, sub_nonpos]
      calc
        α k = √(α k) * √(α k) := (Real.mul_self_sqrt ha.le).symm
        _ ≤ y * √(α k) := by
          gcongr
          exact (Real.sqrt_lt' hy).mpr hk |>.le
    rw [antiConcProb_eq_cdf_add_one_sub_cdf (gammaMeasure (α k) 1) hy.le,
      cdf_gammaMeasure_eq ha one_pos, cdf_gammaMeasure_eq ha one_pos, one_mul, one_mul,
      regularizedGamma_eq_zero_of_nonpos_right _ hlow, zero_add,
      integral_id_gammaMeasure ha one_pos, variance_id_gammaMeasure ha one_pos, one_pow,
      div_one]
    have hmono : regularizedGamma (α k) (α k) ≤
        regularizedGamma (α k) (α k + y * √(α k)) :=
      regularizedGamma_monotone (α k) (le_add_of_nonneg_right (by positivity))
    have hrec : regularizedGamma (α k) (α k) -
        Real.exp (-(α k)) * (α k) ^ (α k) / Real.Gamma (α k + 1) =
        regularizedGamma (α k + 1) (α k) := by
      rw [mul_comm (Real.exp (-(α k))), ← regularizedGamma_add_one ha ha.le]
    have hnonneg : 0 ≤ regularizedGamma (α k + 1) (α k) := regularizedGamma_nonneg _ _
    linarith [hmono, hrec, hnonneg]
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦ 1 - Real.exp (-(α k)) * (α k) ^ (α k) / Real.Gamma (α k + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        ((Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ x ^ x) (𝓝[>] 0) (𝓝 1) := tendsto_rpow_self_nhdsGT_zero
    have h3 : Tendsto (fun x : ℝ ↦ (Real.Gamma (x + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc := (Real.continuous_inv_Gamma.comp (continuous_add_const (1 : ℝ))).continuousAt
        (x := (0 : ℝ))
      simpa [Function.comp_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto
        (fun x : ℝ ↦ 1 - Real.exp (-x) * x ^ x * (Real.Gamma (x + 1))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((h1.mul h2).mul h3)
    exact (hprod.comp hα_lim).congr fun k ↦ by
      simp only [Function.comp_apply, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun k ↦ antiConcProb_nonneg _ _ _) hbound

/-- The anti-concentration function of the canonical Gamma family in scale parameterization
vanishes identically for `y > 0`. -/
theorem antiConcFun_gammaMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ gammaMeasure p.1.1 p.1.2⁻¹)
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(((k : ℝ) + 1)⁻¹, 1), by positivity, one_pos⟩) ?_
  simpa only [inv_one] using antiConcProb_gammaMeasure_one_tendsto_zero hy

/-- The anti-concentration function of the canonical Gamma family in rate parameterization
vanishes identically for `y > 0`. -/
theorem antiConcFun_gammaMeasure_rate {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ gammaMeasure p.1.1 p.1.2)
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(((k : ℝ) + 1)⁻¹, 1), by positivity, one_pos⟩) ?_
  exact antiConcProb_gammaMeasure_one_tendsto_zero hy

/-- The anti-concentration function of any family of positive-parameter Gamma random variables
(in scale parameterization) vanishes identically for `y > 0`. -/
theorem antiConcFun_gamma {Ω : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) (gammaMeasure p.1.1 p.1.2⁻¹) (P p)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_gammaMeasure hy]

end Gamma

/-! ### Section 3.6: Pareto Distribution -/

section Pareto

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (paretoMeasure t r) := by
  rw [paretoMeasure_eq_withDensity_ofReal]
  infer_instance

/-- The anti-concentration function of the canonical Pareto family with shape `r > 2` and
threshold `A > 0` vanishes identically for `y > 0`. -/
theorem antiConcFun_paretoMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // 2 < p.1 ∧ 0 < p.2} ↦ paretoMeasure p.1.2 p.1.1)
        (fun _ ↦ id) y = 0 := by
  let r : ℕ → ℝ := fun k ↦ 2 + ((k : ℝ) + 1)⁻¹
  have hr_gt : ∀ k : ℕ, 2 < r k := fun k ↦ by
    simp only [r, lt_add_iff_pos_right]
    positivity
  have hr_lim : Tendsto r atTop (𝓝 2) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).add
        (tendsto_inv_natCast_add_one.mono_right nhdsWithin_le_nhds)
  have hev_lt : ∀ᶠ k in atTop, r k - 2 < r k * y ^ 2 := by
    have hdiff : Tendsto (fun k : ℕ ↦ r k * y ^ 2 - (r k - 2)) atTop (𝓝 (2 * y ^ 2)) := by
      have h := (hr_lim.mul_const (y ^ 2)).sub (hr_lim.sub (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [sub_self, sub_zero] using h
    filter_upwards [hdiff.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 2 * y ^ 2))] with k hk
    linarith
  have hprob_eq : ∀ᶠ k in atTop,
      antiConcProb (paretoMeasure 1 (r k)) id y =
        ((r k - 1) / (r k + y * √(r k / (r k - 2)))) ^ (r k) := by
    filter_upwards [hev_lt] with k hk
    have hrk : 2 < r k := hr_gt k
    have hrk_pos : 0 < r k := by linarith
    have hr1_pos : 0 < r k - 1 := by linarith
    have hr2_pos : 0 < r k - 2 := by linarith
    have hp : IsProbabilityMeasure (paretoMeasure 1 (r k)) :=
      isProbabilityMeasure_paretoMeasure one_pos hrk_pos
    have hnull : NullSingletonClass (paretoMeasure 1 (r k)) :=
      nullSingletonClass_paretoMeasure 1 (r k)
    have hsqrt : √(r k * 1 ^ 2 / ((r k - 1) ^ 2 * (r k - 2))) =
        √(r k / (r k - 2)) / (r k - 1) := by
      rw [one_pow, mul_one, div_mul_eq_div_div_swap, Real.sqrt_div (by positivity),
        Real.sqrt_sq hr1_pos.le]
    have hlow_lt : r k * 1 / (r k - 1) - y * (√(r k / (r k - 2)) / (r k - 1)) < 1 := by
      have hsq : (r k / (r k - 2))⁻¹ < y ^ 2 := by
        rw [inv_div, div_lt_iff₀ hrk_pos]
        linarith
      have hratio : √((r k - 2) / r k) < y := by
        rw [Real.sqrt_lt' hy, ← inv_div]
        exact hsq
      have hinv : √((r k - 2) / r k) = 1 / √(r k / (r k - 2)) := by
        rw [Real.sqrt_div hr2_pos.le, Real.sqrt_div hrk_pos.le, one_div, inv_div]
      rw [hinv, div_lt_iff₀ (Real.sqrt_pos.mpr (div_pos hrk_pos hr2_pos))] at hratio
      have hnum : r k - y * √(r k / (r k - 2)) < r k - 1 := by linarith
      rw [mul_one, ← mul_div_assoc, ← sub_div, div_lt_one hr1_pos]
      exact hnum
    have hhigh_ge : 1 ≤ r k * 1 / (r k - 1) + y * (√(r k / (r k - 2)) / (r k - 1)) := by
      have hpos : 0 ≤ y * (√(r k / (r k - 2)) / (r k - 1)) := by positivity
      have h1 : (1 : ℝ) ≤ r k * 1 / (r k - 1) := by
        rw [mul_one, one_le_div hr1_pos]
        linarith
      linarith
    have hhigh_eq : r k * 1 / (r k - 1) + y * (√(r k / (r k - 2)) / (r k - 1)) =
        (r k + y * √(r k / (r k - 2))) / (r k - 1) := by
      rw [mul_one, ← mul_div_assoc, ← add_div]
    rw [antiConcProb_eq_cdf_add_one_sub_cdf (paretoMeasure 1 (r k)) hy.le,
      integral_id_paretoMeasure one_pos (by linarith), variance_id_paretoMeasure one_pos hrk,
      hsqrt, cdf_paretoMeasure_eq one_pos hrk_pos, cdf_paretoMeasure_eq one_pos hrk_pos,
      ite_eq_left hlow_lt, ite_eq_right (not_lt.mpr hhigh_ge), hhigh_eq, one_div_div, zero_add,
      sub_sub_cancel]
  have hlim_zero :
      Tendsto (fun k : ℕ ↦ ((r k - 1) / (r k + y * √(r k / (r k - 2)))) ^ (r k)) atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ r k + y * √(r k / (r k - 2))) atTop atTop := by
      have hinner : Tendsto (fun k : ℕ ↦ r k / (r k - 2)) atTop atTop := by
        have heq : ∀ k : ℕ, r k / (r k - 2) = 2 * ((k : ℝ) + 1) + 1 := fun k ↦ by
          have hk0 : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
          simp only [r, add_sub_cancel_left]
          field_simp
        simp_rw [heq]
        exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          two_pos).atTop_add tendsto_const_nhds
      exact Filter.Tendsto.add_atTop hr_lim
        (Real.tendsto_sqrt_atTop.comp hinner |>.const_mul_atTop hy)
    have hbase : Tendsto (fun k : ℕ ↦ (r k - 1) / (r k + y * √(r k / (r k - 2)))) atTop (𝓝 0) :=
      (hr_lim.sub tendsto_const_nhds).div_atTop hden
    simpa [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using
      hbase.rpow hr_lim (Or.inr two_pos)
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(r k, 1), hr_gt k, one_pos⟩) ?_
  exact hlim_zero.congr' (hprob_eq.mono fun _ h ↦ h.symm)

/-- The anti-concentration function of any family of Pareto random variables with shape `r > 2`
and threshold `A > 0` vanishes identically for `y > 0`. -/
theorem antiConcFun_pareto {Ω : {p : ℝ × ℝ // 2 < p.1 ∧ 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) (paretoMeasure p.1.2 p.1.1) (P p)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_paretoMeasure hy]

end Pareto

/-! ### Section 3.7: Weibull Distribution -/

section Weibull

private lemma nullSingletonClass_weibullMeasure (k lam : ℝ) :
    NullSingletonClass (weibullMeasure k lam) := by
  rw [weibullMeasure_def]
  infer_instance

/-- TauCeti's scale-parameterized `weibullPDFReal α (lam ^ (-α⁻¹)) x` matches the
rate-parameterized Weibull density `α * lam * x ^ (α - 1) * exp (-(lam * x ^ α))` for
`α, lam, x > 0`. -/
theorem weibullPDFReal_rate_eq {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    weibullPDFReal α (lam ^ (-α⁻¹)) x = α * lam * x ^ (α - 1) * Real.exp (-(lam * x ^ α)) := by
  have hs_pos : 0 < lam ^ (-α⁻¹) := Real.rpow_pos_of_pos hlam _
  have h1 : -α⁻¹ * (α - 1) = -1 + α⁻¹ := by
    field_simp
    ring
  have h2 : -α⁻¹ * α = -1 := by field_simp
  rw [weibullPDFReal_of_pos hα hs_pos hx, Real.div_rpow hx.le hs_pos.le,
    Real.div_rpow hx.le hs_pos.le, ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
    h1, h2, Real.rpow_add hlam, Real.rpow_neg hlam.le, Real.rpow_neg_one]
  field_simp

private lemma pow_le_factorial_sq (m : ℕ) : m ^ m ≤ (m !) ^ 2 := by
  have h1 : m ! = ∏ j ∈ Finset.range m, (j + 1) := Nat.factorial_eq_prod_range_add_one m
  have h2 : m ! = ∏ j ∈ Finset.range m, (m - j) := by
    rw [h1, ← Finset.prod_range_reflect (fun j ↦ j + 1) m]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < m := Finset.mem_range.mp hj
    omega
  calc
    m ^ m = ∏ _j ∈ Finset.range m, m := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range m, (j + 1) * (m - j) := by
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      obtain ⟨b, hb⟩ : ∃ b, m = j + 1 + b := ⟨m - j - 1, by omega⟩
      subst hb
      have hsub : j + 1 + b - j = b + 1 := by omega
      rw [hsub]
      nlinarith
    _ = (∏ j ∈ Finset.range m, (j + 1)) * (∏ j ∈ Finset.range m, (m - j)) :=
      Finset.prod_mul_distrib
    _ = (m !) ^ 2 := by rw [← h1, ← h2, sq]

private lemma sqrt_le_factorial_rpow_inv {m : ℕ} (hm : 0 < m) :
    √(m : ℝ) ≤ (m ! : ℝ) ^ (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_nat : ((m : ℝ) ^ m) ≤ (m ! : ℝ) ^ 2 := by exact_mod_cast pow_le_factorial_sq m
  have h_rpow : (m : ℝ) ^ (m : ℝ) ≤ (m ! : ℝ) ^ (2 : ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_two] using h_nat
  have h_root :=
    Real.rpow_le_rpow (by positivity) h_rpow (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ))⁻¹)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h_root
  have h_left : (m : ℝ) * (2 * (m : ℝ))⁻¹ = 1 / 2 := by field_simp
  have h_right : (2 : ℝ) * (2 * (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by field_simp
  rw [h_left, h_right, ← Real.sqrt_eq_rpow] at h_root
  exact h_root

private lemma tendsto_choose_two_mul_div_atTop :
    Tendsto (fun m : ℕ ↦ ((2 * m)! : ℝ) / (m ! : ℝ) ^ 2) atTop atTop := by
  have hle : ∀ m : ℕ, (2 : ℝ) ^ m / 3 ≤ ((2 * m)! : ℝ) / (m ! : ℝ) ^ 2 := by
    intro m
    have hcb : (4 : ℕ) ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
      simpa only [Nat.centralBinom_eq_two_mul_choose] using
        Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
    have hcb_real : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hcb
    have hchoose : ((2 * m).choose m : ℝ) * (m ! : ℝ) ^ 2 = ((2 * m)! : ℝ) := by
      have hn : (2 * m).choose m * m ! * m ! = (2 * m)! := by
        simpa [two_mul] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
      exact_mod_cast (by linear_combination hn : (2 * m).choose m * (m !) ^ 2 = (2 * m)!)
    have hfac_ne : (m ! : ℝ) ≠ 0 := by positivity
    have hchoose_eq : ((2 * m).choose m : ℝ) = ((2 * m)! : ℝ) / (m ! : ℝ) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 hfac_ne) hchoose
    have hm_pow : (2 : ℝ) * (m : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ m := by
      have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      linarith
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    have h_mul : (2 * (m : ℝ) + 1) * (2 : ℝ) ^ m ≤
        (2 * (m : ℝ) + 1) * (3 * ((2 * m).choose m : ℝ)) := by
      calc
        (2 * (m : ℝ) + 1) * (2 : ℝ) ^ m ≤ (3 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by gcongr
        _ = 3 * (4 : ℝ) ^ m := by rw [h4]; ring
        _ ≤ 3 * ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) := by gcongr
        _ = (2 * (m : ℝ) + 1) * (3 * ((2 * m).choose m : ℝ)) := by ring
    have h3 : (2 : ℝ) ^ m ≤ 3 * ((2 * m).choose m : ℝ) :=
      le_of_mul_le_mul_left h_mul (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)
    rw [← hchoose_eq, div_le_iff₀ (by positivity)]
    linarith
  have h2m : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m / 3) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const (by norm_num)
  exact tendsto_atTop_mono hle h2m

private lemma antiConcProb_weibullMeasure_tendsto_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℕ ↦ antiConcProb (weibullMeasure ((k : ℝ) + 1)⁻¹ 1) id y) atTop (𝓝 0) := by
  let m : ℕ → ℕ := fun k ↦ k + 1
  have hm_pos : ∀ k : ℕ, 0 < m k := fun k ↦ Nat.succ_pos k
  have hm_top : Tendsto m atTop atTop := tendsto_add_atTop_nat 1
  have hratio_top : Tendsto (fun k : ℕ ↦ ((2 * m k)! : ℝ) / ((m k)! : ℝ) ^ 2) atTop atTop :=
    tendsto_choose_two_mul_div_atTop.comp hm_top
  have hev_ratio : ∀ᶠ k in atTop,
      (1 + y ^ 2) / y ^ 2 ≤ ((2 * m k)! : ℝ) / ((m k)! : ℝ) ^ 2 :=
    hratio_top.eventually_ge_atTop ((1 + y ^ 2) / y ^ 2)
  have hbound : ∀ᶠ k : ℕ in atTop,
      antiConcProb (weibullMeasure ((k : ℝ) + 1)⁻¹ 1) id y ≤
        Real.exp (-(((m k)! : ℝ) ^ ((m k : ℝ)⁻¹))) := by
    filter_upwards [hev_ratio] with k hk
    let α : ℝ := ((k : ℝ) + 1)⁻¹
    have hα_pos : 0 < α := by simp only [α]; positivity
    have hα_inv : 1 / α = (m k : ℝ) := by
      simp only [α, m, Nat.cast_add, Nat.cast_one, one_div, inv_inv]
    have hα_inv2 : 2 / α = ((2 * m k : ℕ) : ℝ) := by
      simp only [α, m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, div_inv_eq_mul]
    have hp : IsProbabilityMeasure (weibullMeasure α 1) :=
      isProbabilityMeasure_weibullMeasure hα_pos one_pos
    have hnull : NullSingletonClass (weibullMeasure α 1) := nullSingletonClass_weibullMeasure α 1
    have hmean : ∫ x, x ∂weibullMeasure α 1 = ((m k)! : ℝ) := by
      rw [integral_id_weibullMeasure hα_pos one_pos, one_mul, hα_inv, add_comm,
        Real.Gamma_nat_eq_factorial]
    have hvar : Var[id; weibullMeasure α 1] = ((2 * m k)! : ℝ) - ((m k)! : ℝ) ^ 2 := by
      rw [variance_id_weibullMeasure hα_pos one_pos, one_pow, one_mul, hα_inv, hα_inv2,
        add_comm 1 (m k : ℝ), add_comm 1 ((2 * m k : ℕ) : ℝ),
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    have hsq_le : (1 + y ^ 2) * ((m k)! : ℝ) ^ 2 ≤ y ^ 2 * ((2 * m k)! : ℝ) := by
      have h1 : (1 + y ^ 2) / y ^ 2 * ((m k)! : ℝ) ^ 2 ≤ ((2 * m k)! : ℝ) := by
        rwa [le_div_iff₀ (by positivity)] at hk
      calc
        (1 + y ^ 2) * ((m k)! : ℝ) ^ 2 = y ^ 2 * ((1 + y ^ 2) / y ^ 2 * ((m k)! : ℝ) ^ 2) := by
          field_simp
        _ ≤ y ^ 2 * ((2 * m k)! : ℝ) := by gcongr
    have hvar_nonneg : 0 ≤ ((2 * m k)! : ℝ) - ((m k)! : ℝ) ^ 2 := by
      nlinarith [sq_pos_of_pos hy, sq_nonneg ((m k)! : ℝ)]
    have hlow : ∫ x, x ∂weibullMeasure α 1 - y * √Var[id; weibullMeasure α 1] ≤ 0 := by
      rw [hmean, hvar, sub_nonpos]
      have hsq : ((m k)! : ℝ) ^ 2 ≤ (y * √(((2 * m k)! : ℝ) - ((m k)! : ℝ) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hvar_nonneg]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hhigh_ge : ((m k)! : ℝ) ≤
        ∫ x, x ∂weibullMeasure α 1 + y * √Var[id; weibullMeasure α 1] := by
      rw [hmean]
      exact le_add_of_nonneg_right (by positivity)
    have hhigh_pos : 0 < ∫ x, x ∂weibullMeasure α 1 + y * √Var[id; weibullMeasure α 1] :=
      lt_of_lt_of_le (by positivity) hhigh_ge
    rw [antiConcProb_eq_cdf_add_one_sub_cdf (weibullMeasure α 1) hy.le,
      cdf_weibullMeasure_eq hα_pos one_pos, ite_eq_left hlow, zero_add,
      cdf_weibullMeasure_eq hα_pos one_pos, ite_eq_right (not_le.mpr hhigh_pos),
      div_one, sub_sub_cancel, Real.exp_le_exp, neg_le_neg_iff]
    have hrpow := Real.rpow_le_rpow (by positivity) hhigh_ge hα_pos.le
    have hα_eq : (m k : ℝ)⁻¹ = α := by
      simp only [α, m, Nat.cast_add, Nat.cast_one]
    rwa [hα_eq]
  have hlim_rhs : Tendsto (fun k : ℕ ↦ Real.exp (-(((m k)! : ℝ) ^ ((m k : ℝ)⁻¹)))) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun k : ℕ ↦ √(m k : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    have hpow_top : Tendsto (fun k : ℕ ↦ ((m k)! : ℝ) ^ ((m k : ℝ)⁻¹)) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ sqrt_le_factorial_rpow_inv (hm_pos k)) hsqrt_top
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun k ↦ antiConcProb_nonneg _ _ _) hbound

/-- The anti-concentration function of the canonical Weibull family in rate parameterization
vanishes identically for `y > 0`. -/
theorem antiConcFun_weibullMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun
        (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ weibullMeasure p.1.1 (p.1.2 ^ (-p.1.1⁻¹)))
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(((k : ℝ) + 1)⁻¹, 1), by positivity, one_pos⟩) ?_
  simpa only [Real.one_rpow] using antiConcProb_weibullMeasure_tendsto_zero hy

/-- The anti-concentration function of the canonical Weibull family in scale parameterization
vanishes identically for `y > 0`. -/
theorem antiConcFun_weibullMeasure_scale {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ weibullMeasure p.1.1 p.1.2)
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(((k : ℝ) + 1)⁻¹, 1), by positivity, one_pos⟩) ?_
  exact antiConcProb_weibullMeasure_tendsto_zero hy

/-- The anti-concentration function of any family of positive-parameter Weibull random variables
(in rate parameterization) vanishes identically for `y > 0`. -/
theorem antiConcFun_weibull {Ω : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) (weibullMeasure p.1.1 (p.1.2 ^ (-p.1.1⁻¹))) (P p))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_weibullMeasure hy]

end Weibull

/-! ### Section 3.8: Log-Normal Distribution -/

section LogNormal

private lemma nullSingletonClass_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (logNormalMeasure m v) := by
  rw [logNormalMeasure_eq_withDensity m hv]
  infer_instance

/-- TauCeti's variance-parameterized `logNormalPDFReal α ⟨σ ^ 2, _⟩ x` matches the
standard-deviation-parameterized log-normal density
`(σ * x * √(2 * π))⁻¹ * exp (-((log x - α) ^ 2 / (2 * σ ^ 2)))` for `σ > 0` and `x > 0`. -/
theorem logNormalPDFReal_stdDev_eq {α σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    logNormalPDFReal α ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (σ * x * √(2 * Real.pi))⁻¹ * Real.exp (-((Real.log x - α) ^ 2 / (2 * σ ^ 2))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change logNormalPDFReal α v x = _
  rw [logNormalPDFReal_of_pos hx]
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = σ * √(2 * Real.pi) := by
    change √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hsqrt, hv_coe]
  ring_nf

private lemma antiConcProb_logNormalMeasure_tendsto_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℕ ↦
      antiConcProb (logNormalMeasure 1 (NNReal.mk (((k : ℝ) + 1) ^ 2) (sq_nonneg _))) id y)
      atTop (𝓝 0) := by
  let σ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hσ_pos : ∀ k : ℕ, 0 < σ k := fun k ↦ by simp only [σ]; positivity
  have hσ_top : Tendsto σ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hev_cond : ∀ᶠ k in atTop, 1 ≤ y * √(Real.exp (σ k ^ 2) - 1) := by
    have hexp : Tendsto (fun k : ℕ ↦ y * √(Real.exp (σ k ^ 2) - 1)) atTop atTop := by
      have hsq : Tendsto (fun k : ℕ ↦ σ k ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hσ_top
      have he : Tendsto (fun k : ℕ ↦ Real.exp (σ k ^ 2) - 1) atTop atTop :=
        (Real.tendsto_exp_atTop.comp hsq).atTop_add tendsto_const_nhds
      exact (Real.tendsto_sqrt_atTop.comp he).const_mul_atTop hy
    exact hexp.eventually_ge_atTop 1
  have hbound : ∀ᶠ k in atTop,
      antiConcProb (logNormalMeasure 1 (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k)))) id y ≤
        (1 - Real.erf (σ k / (2 * √2))) / 2 := by
    filter_upwards [hev_cond] with k hk
    let v : ℝ≥0 := NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))
    have hv_coe : (v : ℝ) = σ k ^ 2 := rfl
    have hv : v ≠ 0 := by
      intro h
      have h0 : σ k ^ 2 = 0 := congrArg NNReal.toReal h
      exact (pow_pos (hσ_pos k) 2).ne' h0
    have hnull : NullSingletonClass (logNormalMeasure 1 v) :=
      nullSingletonClass_logNormalMeasure 1 hv
    have hm : ∫ x, x ∂logNormalMeasure 1 v = Real.exp (1 + σ k ^ 2 / 2) := by
      rw [integral_id_logNormalMeasure 1 v, hv_coe]
    have hsqrt_var : √Var[id; logNormalMeasure 1 v] =
        Real.exp (1 + σ k ^ 2 / 2) * √(Real.exp (σ k ^ 2) - 1) := by
      rw [variance_id_logNormalMeasure 1 v, hv_coe]
      have h2 : Real.exp (2 * 1 + σ k ^ 2) = Real.exp (1 + σ k ^ 2 / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h2, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    have hlow : ∫ x, x ∂logNormalMeasure 1 v - y * √Var[id; logNormalMeasure 1 v] ≤ 0 := by
      rw [hm, hsqrt_var]
      have hexp_pos : 0 ≤ Real.exp (1 + σ k ^ 2 / 2) := (Real.exp_pos _).le
      nlinarith
    have harg_le : σ k / (2 * √2) ≤
        (Real.log (Real.exp (1 + σ k ^ 2 / 2) +
          y * (Real.exp (1 + σ k ^ 2 / 2) * √(Real.exp (σ k ^ 2) - 1))) - 1) /
          √(2 * (σ k ^ 2)) := by
      have hfac : Real.exp (1 + σ k ^ 2 / 2) +
          y * (Real.exp (1 + σ k ^ 2 / 2) * √(Real.exp (σ k ^ 2) - 1)) =
          Real.exp (1 + σ k ^ 2 / 2) * (1 + y * √(Real.exp (σ k ^ 2) - 1)) := by ring
      have h1pos : 0 < 1 + y * √(Real.exp (σ k ^ 2) - 1) := by positivity
      have hlog_ge : 0 ≤ Real.log (1 + y * √(Real.exp (σ k ^ 2) - 1)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have hden : √(2 * σ k ^ 2) = √2 * σ k := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (hσ_pos k).le]
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' h1pos.ne', Real.log_exp, hden]
      have hden_pos : 0 < √2 * σ k := by positivity
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hmul : σ k * (√2 * σ k) ≤ 2 * √2 * (σ k ^ 2 / 2) := by ring_nf; exact le_rfl
      nlinarith [Real.sqrt_nonneg 2, hlog_ge]
    change antiConcProb (logNormalMeasure 1 v) id y ≤ (1 - Real.erf (σ k / (2 * √2))) / 2
    rw [antiConcProb_eq_cdf_add_one_sub_cdf (logNormalMeasure 1 v) hy.le,
      cdf_logNormalMeasure_eq 1 hv, ite_eq_left hlow, zero_add,
      cdf_logNormalMeasure_eq 1 hv]
    have hhigh_pos : 0 < ∫ x, x ∂logNormalMeasure 1 v + y * √Var[id; logNormalMeasure 1 v] := by
      rw [hm, hsqrt_var]
      positivity
    rw [ite_eq_right (not_le.mpr hhigh_pos), hm, hsqrt_var, hv_coe]
    have herf_le := Real.strictMono_erf.monotone harg_le
    linarith
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (1 - Real.erf (σ k / (2 * √2))) / 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ σ k / (2 * √2)) atTop atTop :=
      hσ_top.atTop_div_const (by positivity)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_erf_atTop.comp hdiv)).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun k ↦ antiConcProb_nonneg _ _ _) hbound

/-- The anti-concentration function of the canonical log-normal family with `α > 0` and `σ > 0`
vanishes identically for `y > 0`. -/
theorem antiConcFun_logNormalMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun
        (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦
          logNormalMeasure p.1.1 ⟨p.1.2 ^ 2, sq_nonneg p.1.2⟩)
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(1, (k : ℝ) + 1), one_pos, by positivity⟩) ?_
  exact antiConcProb_logNormalMeasure_tendsto_zero hy

/-- The anti-concentration function of the canonical log-normal family with `α ∈ ℝ` and `σ > 0`
vanishes identically for `y > 0`. -/
theorem antiConcFun_logNormalMeasure_real {y : ℝ} (hy : 0 < y) :
    antiConcFun
        (fun p : {p : ℝ × ℝ // 0 < p.2} ↦
          logNormalMeasure p.1.1 ⟨p.1.2 ^ 2, sq_nonneg p.1.2⟩)
        (fun _ ↦ id) y = 0 := by
  refine antiConcFun_eq_zero_of_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(1, (k : ℝ) + 1), by positivity⟩) ?_
  exact antiConcProb_logNormalMeasure_tendsto_zero hy

/-- The anti-concentration function of any family of log-normal random variables with `α, σ > 0`
vanishes identically for `y > 0`. -/
theorem antiConcFun_logNormal {Ω : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) (logNormalMeasure p.1.1 ⟨p.1.2 ^ 2, sq_nonneg p.1.2⟩) (P p))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_logNormalMeasure hy]

end LogNormal

/-! ### Section 3.9: Beta Distribution -/

section Beta

private lemma nullSingletonClass_betaMeasure (α β : ℝ) :
    NullSingletonClass (betaMeasure α β) := by
  rw [betaMeasure_eq_withDensity_ofReal]
  infer_instance

/-- The anti-concentration function of the canonical Beta family with positive shape parameters
vanishes identically for `y > 0`. -/
theorem antiConcFun_betaMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ betaMeasure p.1.1 p.1.2)
        (fun _ ↦ id) y = 0 := by
  let q : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hq_pos : ∀ k : ℕ, 0 < q k := fun k ↦ by simp only [q]; positivity
  have hq_lim : Tendsto q atTop (𝓝[>] 0) := tendsto_inv_natCast_add_one
  have hev_one : ∀ᶠ k in atTop,
      1 ≤ 1 / (1 + q k) + y * √(1 * q k / ((1 + q k) ^ 2 * (1 + q k + 1))) := by
    have hprod : Tendsto (fun k : ℕ ↦ √(q k) * √(1 + q k + 1)) atTop (𝓝 0) := by
      have hq0 : Tendsto q atTop (𝓝 0) := hq_lim.mono_right nhdsWithin_le_nhds
      have hsqrt1 : Tendsto (fun k : ℕ ↦ √(q k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hq0
      have hsqrt2 : Tendsto (fun k : ℕ ↦ √(1 + q k + 1)) atTop (𝓝 √2) := by
        have hsum : Tendsto (fun k : ℕ ↦ 1 + q k + 1) atTop (𝓝 2) := by
          convert ((tendsto_const_nhds (x := (1 : ℝ))).add hq0).add
            (tendsto_const_nhds (x := (1 : ℝ))) using 1
          norm_num
        exact Real.continuous_sqrt.continuousAt.tendsto.comp hsum
      simpa using hsqrt1.mul hsqrt2
    filter_upwards [hprod.eventually_le_const hy] with k hk
    have hqk : 0 < q k := hq_pos k
    have h1q : 0 < 1 + q k := by positivity
    have h2q : 0 < 1 + q k + 1 := by positivity
    have hsqrt : √(1 * q k / ((1 + q k) ^ 2 * (1 + q k + 1))) =
        √(q k) / ((1 + q k) * √(1 + q k + 1)) := by
      rw [one_mul, Real.sqrt_div hqk.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1q.le]
    rw [hsqrt]
    have hmul : q k ≤ y * √(q k) / √(1 + q k + 1) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h2q)]
      calc
        q k * √(1 + q k + 1) = √(q k) * (√(q k) * √(1 + q k + 1)) := by
          rw [← mul_assoc, Real.mul_self_sqrt hqk.le]
        _ ≤ √(q k) * y := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
        _ = y * √(q k) := mul_comm _ _
    have hdiv : q k / (1 + q k) ≤ y * (√(q k) / ((1 + q k) * √(1 + q k + 1))) := by
      calc
        q k / (1 + q k) ≤ (y * √(q k) / √(1 + q k + 1)) / (1 + q k) :=
          div_le_div_of_nonneg_right hmul h1q.le
        _ = y * (√(q k) / ((1 + q k) * √(1 + q k + 1))) := by
          field_simp
    have hsum : 1 / (1 + q k) + q k / (1 + q k) = 1 := by
      rw [← add_div, div_self h1q.ne']
    linarith
  have hbound : ∀ᶠ k in atTop,
      antiConcProb (betaMeasure 1 (q k)) id y ≤ 1 - (q k / (1 + q k)) ^ (q k) := by
    filter_upwards [hev_one] with k hk
    have hqk : 0 < q k := hq_pos k
    have hp : IsProbabilityMeasure (betaMeasure 1 (q k)) := isProbabilityMeasureBeta one_pos hqk
    have hnull : NullSingletonClass (betaMeasure 1 (q k)) := nullSingletonClass_betaMeasure 1 (q k)
    rw [antiConcProb_eq_cdf_add_one_sub_cdf (betaMeasure 1 (q k)) hy.le,
      integral_id_betaMeasure one_pos hqk, variance_id_betaMeasure one_pos hqk,
      cdf_betaMeasure_eq one_pos hqk, cdf_betaMeasure_eq one_pos hqk,
      regularizedIncompleteBeta_eq_one_of_one_le zero_le_one hqk hk, sub_self, add_zero]
    have hle : 1 / (1 + q k) - y * √(1 * q k / ((1 + q k) ^ 2 * (1 + q k + 1))) ≤ 1 / (1 + q k) :=
      sub_le_self _ (by positivity)
    have hmono : regularizedIncompleteBeta 1 (q k)
        (1 / (1 + q k) - y * √(1 * q k / ((1 + q k) ^ 2 * (1 + q k + 1)))) ≤
        regularizedIncompleteBeta 1 (q k) (1 / (1 + q k)) :=
      regularizedIncompleteBeta_monotone 1 (q k) hle
    have h1q : 0 < 1 + q k := by positivity
    have hval : regularizedIncompleteBeta 1 (q k) (1 / (1 + q k)) =
        1 - (q k / (1 + q k)) ^ (q k) := by
      rw [regularizedIncompleteBeta_one_left hqk (by positivity)
        (div_le_one h1q |>.mpr (by linarith))]
      congr 2
      field_simp
      ring
    exact hmono.trans_eq hval
  have hlim_rhs : Tendsto (fun k : ℕ ↦ 1 - (q k / (1 + q k)) ^ (q k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ x) (𝓝[>] 0) (𝓝 1) := tendsto_rpow_self_nhdsGT_zero
    have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ x) (𝓝[>] 0) (𝓝 1) := by
      have hbase : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (continuous_id.tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hexp : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hbase.rpow hexp (Or.inl one_ne_zero)
    have hdiv : Tendsto (fun x : ℝ ↦ 1 - (x / (1 + x)) ^ x) (𝓝[>] 0) (𝓝 0) := by
      have hq : Tendsto (fun x : ℝ ↦ 1 - x ^ x / (1 + x) ^ x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.div h2 one_ne_zero)
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
      rw [Real.div_rpow (mem_Ioi.mp hx).le hx1.le]
    exact hdiv.comp hq_lim
  refine antiConcFun_eq_zero_of_le_tendsto _ _ y (l := atTop)
    (f := fun k : ℕ ↦ ⟨(1, q k), one_pos, hq_pos k⟩) hbound hlim_rhs

/-- The anti-concentration function of any family of positive-parameter Beta random variables
vanishes identically for `y > 0`. -/
theorem antiConcFun_beta {Ω : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) (betaMeasure p.1.1 p.1.2) (P p)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_betaMeasure hy]

end Beta

end Papers.arxiv_2401_09998

end
