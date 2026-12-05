module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2412_08277.StochasticBaselines
public import Papers.arxiv_2412_08277.SystemModel
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Continuous-Time Connection, `Geo-Geo` AoI/AoSI, and Infinitesimal-Slot Scaling Limits

Formalizes Section IV of Chen, Qu, Pappas, Tang, Wang, and Quek (`arXiv:2412.08277v1`),
connecting discrete-time dual-queue systems (`Geo-D`, `Geo-Geo`) to continuous-time (`M-D`, `M-M`)
as the slot duration `1 / δ` tends to zero (`δ → ∞`):

* Sec. IV-A (`\eqref{GtoM}`, `Theorem 2`, `\cite{mmmd}` Eqs. (3)–(4), `main.tex`
  lines 829, 838): `expMeasure_cdf_eq_one_sub_exp`, `tendsto_rescaledGeomService_cdf`,
  `integral_id_expMeasure_eq`, `tendsto_integral_rescaledGeomService`, `mdAvgAoI_eq`,
  `mdAvgPAoI_eq`, `tendsto_geoDAoIRateExpr_mdAvgAoI`, `tendsto_geoDStatedPAoIRateExpr_mdAvgPAoI`,
  `tendsto_geoDExactPAoIRateExpr_mdAvgPAoI`.
* Sec. IV-B (`Lemma 2`, `\eqref{togeogeo}`, `Theorem 3`,
  `\cite{mmmd}` Eq. (2), `\cite{geogeo}`, `main.tex` lines 1047–1050, 1053–1055, 1065–1066,
  1114): `geoGeoAoI_add_geoGeoAoSI`, `geoGeoAvgAoI_eq`, `geoGeoAvgAoI_add_geoGeoAvgAoSI_eq`,
  `geoGeoAvgAoSI_eq`, `zwMAvgAoI_eq`, `mmAvgAoI_eq`, `tendsto_geoGeoAvgAoI_mmAvgAoI`.
* Sec. IV-C (`main.tex` line 1124): `md_equal_rate_reduction_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2412_08277

/-! ### 1. Geometric-to-Exponential Distribution and Mean Convergence -/

/-- Rescaled per-slot probability `μ / δ` clamped into `unitInterval` (`0` outside `[0, 1]`). -/
noncomputable def unitOfScaled (μ δ : ℝ) : unitInterval :=
  if h : 0 ≤ μ / δ ∧ μ / δ ≤ 1 then ⟨μ / δ, h⟩ else 0

lemma unitOfScaled_def (μ δ : ℝ) :
    unitOfScaled μ δ = if h : 0 ≤ μ / δ ∧ μ / δ ≤ 1 then ⟨μ / δ, h⟩ else 0 := rfl

/-- When `0 ≤ μ ≤ δ`, `unitOfScaled μ δ` evaluates in `ℝ` to `μ / δ`. -/
@[simp] theorem coe_unitOfScaled_of_le {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : μ ≤ δ) :
    (unitOfScaled μ δ : ℝ) = μ / δ := by
  rw [unitOfScaled_def, dite_eq_left
    ⟨div_nonneg hμ (le_trans hμ hδ), div_le_one_of_le₀ hδ (le_trans hμ hδ)⟩]

/-- Per-slot geometric parameter `r / l` in `unitInterval` at integer subdivision scale `l`. -/
noncomputable def pOfRate (r : ℝ) (l : ℕ) : unitInterval := unitOfScaled r (l : ℝ)

lemma pOfRate_def (r : ℝ) (l : ℕ) : pOfRate r l = unitOfScaled r (l : ℝ) := rfl

/-- When `0 ≤ r ≤ l`, `pOfRate r l` evaluates in `ℝ` to `r / l`. -/
@[simp] theorem coe_pOfRate_of_le {r : ℝ} {l : ℕ} (hr : 0 ≤ r) (hrl : r ≤ (l : ℝ)) :
    (pOfRate r l : ℝ) = r / (l : ℝ) := by
  rw [pOfRate_def, coe_unitOfScaled_of_le hr hrl]

private lemma pOfRate_ne_zero {r : ℝ} {l : ℕ} (hr : 0 < r) (hrl : r ≤ (l : ℝ)) : pOfRate r l ≠ 0 :=
  unitInterval.pos_iff_ne_zero.mp <| unitInterval.coe_pos.mp <| by
    rw [coe_pOfRate_of_le hr.le hrl]; exact div_pos hr (lt_of_lt_of_le hr hrl)

/-- Continuous-time rescaled service duration `(k + 1) / l` associated with `k` failed slots
before completion at slot `k + 1` when one second is divided into `l` slots. -/
noncomputable def rescaledGeomService (l k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) / (l : ℝ)

lemma rescaledGeomService_def (l k : ℕ) :
    rescaledGeomService l k = ((k + 1 : ℕ) : ℝ) / (l : ℝ) := rfl

@[simp] lemma rescaledGeomService_apply (l k : ℕ) :
    rescaledGeomService l k = ((k + 1 : ℕ) : ℝ) / (l : ℝ) := rfl

/-- Exponential CDF evaluation `cdf (expMeasure r) m = 1 - exp (-(r * m))` for `0 < r`, `0 ≤ m`. -/
theorem expMeasure_cdf_eq_one_sub_exp {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    ProbabilityTheory.cdf (expMeasure r) m = 1 - Real.exp (-(r * m)) := by
  rw [ProbabilityTheory.cdf_expMeasure_eq hr m, ite_eq_left hm]

/-- Real measure of `Set.Iic m` under `expMeasure r` equals `1 - exp (-(r * m))`. -/
theorem expMeasure_real_Iic_eq {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    (expMeasure r).real (Set.Iic m) = 1 - Real.exp (-(r * m)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ProbabilityTheory.cdf_eq_real (μ := expMeasure r) m, expMeasure_cdf_eq_one_sub_exp hr hm]

/-- Geometric-to-exponential CDF convergence: for `0 < r` and `0 ≤ m`, the rescaled 1-indexed
geometric service time `(k + 1) / l` converges in CDF to `1 - exp (-(r * m))`. -/
theorem tendsto_rescaledGeomService_cdf {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    Tendsto (fun l : ℕ ↦
        (geometricMeasure (pOfRate r l)).real {k : ℕ | rescaledGeomService l k ≤ m})
      atTop (nhds (1 - Real.exp (-(r * m)))) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp only [mul_zero, neg_zero, Real.exp_zero, sub_self]
    refine tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with l hl
      rw [show {k : ℕ | rescaledGeomService l k ≤ 0} = ∅ by
        ext k; simp only [rescaledGeomService_apply, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_le]; exact div_pos (by positivity) (by exact_mod_cast hl), measureReal_empty])
  · have hfloor : Tendsto (fun l : ℕ ↦ (Nat.floor ((l : ℝ) * m) : ℝ) / l) atTop (nhds m) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa only [sub_zero] using tendsto_const_nhds (x := m).sub
          (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop))
        tendsto_const_nhds
        (by filter_upwards [eventually_ge_atTop 1] with l hl
            have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
            rw [sub_div' hlpos.ne', div_le_div_iff_of_pos_right hlpos]
            linarith [(Nat.sub_one_lt_floor ((l : ℝ) * m)).le])
        (by filter_upwards [eventually_ge_atTop 1] with l hl
            rw [div_le_iff₀ (by exact_mod_cast hl), mul_comm m (l : ℝ)]
            exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg l) hm_pos.le))
    have hexp_arg : Tendsto (fun l : ℕ ↦ (Nat.floor ((l : ℝ) * m) : ℝ) * Real.log (1 + (-r) / l))
        atTop (nhds (-(r * m))) := by
      have hprod := hfloor.mul
        ((Real.tendsto_mul_log_one_add_div_atTop (-r)).comp tendsto_natCast_atTop_atTop)
      rw [show m * (-r) = -(r * m) by ring] at hprod
      refine hprod.congr' (by
        filter_upwards [eventually_ge_atTop 1] with l hl
        have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Function.comp_apply]; field_simp [hlne])
    have hpow : Tendsto (fun l : ℕ ↦ (1 - r / l) ^ Nat.floor ((l : ℝ) * m))
        atTop (nhds (Real.exp (-(r * m)))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil r)] with l hl
      have hrl : r < l := lt_of_le_of_lt (Nat.le_ceil r) (by exact_mod_cast hl)
      have hbase : 0 < 1 - r / l := sub_pos.mpr ((div_lt_one (lt_trans hr hrl)).mpr hrl)
      simp only [Function.comp_apply]
      rw [show 1 + (-r) / l = 1 - r / l by ring, Real.exp_nat_mul, Real.exp_log hbase]
    refine (tendsto_const_nhds.sub hpow).congr' ?_
    filter_upwards [eventually_ge_atTop (max (Nat.ceil r + 1) (Nat.ceil (1 / m) + 1))] with l hl
    have hrl : r ≤ l := le_trans (Nat.le_ceil r) (by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hl)).le)
    have hfl_pos : 1 ≤ Nat.floor ((l : ℝ) * m) := Nat.le_floor <| by
      rw [Nat.cast_one, ← div_le_iff₀ hm_pos]
      exact le_trans (Nat.le_ceil (1 / m)) (by
        exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hl)).le)
    rw [show {k : ℕ | rescaledGeomService l k ≤ m} = {k : ℕ | k ≤ Nat.floor ((l : ℝ) * m) - 1} by
        ext k; simp only [mem_ofPred_eq, rescaledGeomService_def]
        rw [div_le_iff₀ (lt_of_lt_of_le hr hrl), mul_comm m (l : ℝ),
          ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg l) hm_pos.le)]; omega,
      TauCeti.Probability.geometricMeasure_real_Iic (pOfRate_ne_zero hr hrl),
      Nat.sub_add_cancel hfl_pos, coe_pOfRate_of_le hr.le hrl]

/-- Geometric-to-exponential CDF convergence written via `ProbabilityTheory.cdf (expMeasure r)`. -/
theorem tendsto_rescaledGeomService_cdf_expMeasure {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    Tendsto (fun l : ℕ ↦
        (geometricMeasure (pOfRate r l)).real {k : ℕ | rescaledGeomService l k ≤ m})
      atTop (nhds (ProbabilityTheory.cdf (expMeasure r) m)) := by
  rw [expMeasure_cdf_eq_one_sub_exp hr hm]; exact tendsto_rescaledGeomService_cdf hr hm

/-- Mean of `expMeasure r` equals `1 / r` for `0 < r`. -/
theorem integral_id_expMeasure_eq {r : ℝ} (hr : 0 < r) : ∫ x, x ∂expMeasure r = 1 / r := by
  rw [TauCeti.Probability.integral_id_expMeasure hr, one_div]

/-- Mean of `rescaledGeomService l` under `geometricMeasure (pOfRate r l)` converges to `1 / r`. -/
theorem tendsto_integral_rescaledGeomService {r : ℝ} (hr : 0 < r) :
    Tendsto (fun l : ℕ ↦ ∫ k, rescaledGeomService l k ∂geometricMeasure (pOfRate r l))
      atTop (nhds (1 / r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil r + 1)] with l hl
  have hrl : r ≤ l := le_trans (Nat.le_ceil r) (by exact_mod_cast (Nat.lt_of_succ_le hl).le)
  have hmean : ∫ k : ℕ, (k : ℝ) ∂geometricMeasure (pOfRate r l) =
      (1 - (pOfRate r l : ℝ)) / (pOfRate r l : ℝ) := by
    have hmap := integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      (μ := geometricMeasure (pOfRate r l)) aestronglyMeasurable_id
    simpa using hmap.symm.trans TauCeti.Probability.integral_id_map_cast_geometricMeasure
  rw [show (fun k : ℕ ↦ rescaledGeomService l k) = fun k : ℕ ↦ (1 / (l : ℝ)) * ((k : ℝ) + 1)
      from funext fun k ↦ by rw [rescaledGeomService_def]; push_cast; ring,
    integral_const_mul,
    integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    hmean, integral_const, probReal_univ, one_smul, coe_pOfRate_of_le hr.le hrl]
  have hrne : r ≠ 0 := hr.ne'; have hlne : (l : ℝ) ≠ 0 := (lt_of_lt_of_le hr hrl).ne'
  field_simp; ring

/-! ### 2. Continuous-Time `ZW/M/1`, `M-M`, and `M-D` Queueing Expectations -/

private lemma prod_real_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (s : Set α) (t : Set β) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by simp [measureReal_def, Measure.prod_prod]

private lemma integrable_fst_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : α × β ↦ f z.1) (μ.prod ν) := by
  simpa using hf.mul_prod (integrable_const (1 : ℝ))

private lemma integrable_snd_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun z : α × β ↦ g z.2) (μ.prod ν) := by
  simpa using (integrable_const (1 : ℝ)).mul_prod hg

private lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : ℝ ↦ u) (expMeasure r) := by
  simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1

private lemma abs_min_le_add_abs (a b : ℝ) : |min a b| ≤ |a| + |b| := by
  rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp [abs_nonneg]

private lemma hasDerivAt_const_add_lin_mul_exp (c a b r d x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u + (a * u + b) * Real.exp (-(r * (u + d))))
      (c + (a - r * (a * x + b)) * Real.exp (-(r * (x + d)))) x := by
  have h2 := (by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
      HasDerivAt (fun u ↦ a * u + b) a x).mul
    (by simpa using ((((hasDerivAt_id x).add_const d).const_mul r).neg).exp :
      HasDerivAt (fun u ↦ Real.exp (-(r * (u + d)))) (Real.exp (-(r * (x + d))) * (-r)) x)
  rw [show a * Real.exp (-(r * (x + d))) + (a * x + b) * (Real.exp (-(r * (x + d))) * (-r)) =
      (a - r * (a * x + b)) * Real.exp (-(r * (x + d))) by ring] at h2
  exact (by simpa using (hasDerivAt_id x).const_mul c : HasDerivAt (fun u ↦ c * u) c x).add h2

private lemma integral_Ioc_lin_exp {c a b A B r d T : ℝ} (hT : 0 ≤ T)
    (hder : ∀ x : ℝ, A - r * (A * x + B) = a * x + b) :
    ∫ x in Ioc 0 T, (c + (a * x + b) * Real.exp (-(r * (x + d)))) =
      c * T + (A * T + B) * Real.exp (-(r * (T + d))) - B * Real.exp (-(r * d)) := by
  rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ by simpa [hder x] using hasDerivAt_const_add_lin_mul_exp c A B r d x)
    ((by continuity : Continuous fun x : ℝ ↦
      c + (a * x + b) * Real.exp (-(r * (x + d)))).intervalIntegrable 0 T)]
  simp only [mul_zero, zero_add]

private lemma integral_Ioi_lin_mul_exp {a b r c : ℝ} (hr : 0 < r)
    (hnn : ∀ y ∈ Ici c, 0 ≤ (a * y + b) * Real.exp (-(r * y))) :
    ∫ y in Ioi c, (a * y + b) * Real.exp (-(r * y)) =
      (a * c / r + (a + r * b) / r ^ 2) * Real.exp (-(r * c)) := by
  have hlin := Filter.Tendsto.const_mul_atTop hr tendsto_id
  have h0 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have h1 : Tendsto (fun y : ℝ ↦ (r * y) * Real.exp (-(r * y))) atTop (nhds 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).congr fun y ↦ by simp
  let A : ℝ := -a / r; let B : ℝ := -(a + r * b) / r ^ 2; have hrne : r ≠ 0 := hr.ne'
  have hderiv : ∀ y ∈ Ici c, HasDerivAt (fun u : ℝ ↦ (A * u + B) * Real.exp (-(r * u)))
      ((a * y + b) * Real.exp (-(r * y))) y := fun y _ ↦ by
    have h := hasDerivAt_const_add_lin_mul_exp 0 A B r 0 y
    rw [show A - r * (A * y + B) = a * y + b by dsimp [A, B]; field_simp; ring] at h
    simpa [zero_mul, zero_add, add_zero] using h
  have hlim : Tendsto (fun u : ℝ ↦ (A * u + B) * Real.exp (-(r * u))) atTop (nhds 0) := by
    rw [show (fun u : ℝ ↦ (A * u + B) * Real.exp (-(r * u))) =
        fun u ↦ (A / r) * ((r * u) * Real.exp (-(r * u))) + B * Real.exp (-(r * u))
      from funext fun u ↦ by field_simp]
    simpa using (h1.const_mul (A / r)).add (h0.const_mul B)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun y hy ↦ hnn y hy.le) hlim]
  dsimp only [A, B]; field_simp; ring

/-- Stationary expected AoI of a continuous-time `ZW/M/1` queue with service rate `lam`, defined
as the expectation of `elapsed + prevService` under `(expMeasure lam).prod (expMeasure lam)`. -/
noncomputable def zwMAvgAoI (lam : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, (x.1 + x.2) ∂((expMeasure lam).prod (expMeasure lam))

lemma zwMAvgAoI_def (lam : ℝ) :
    zwMAvgAoI lam = ∫ x : ℝ × ℝ, (x.1 + x.2) ∂((expMeasure lam).prod (expMeasure lam)) := rfl

/-- Stationary `ZW/M/1` expected AoI equals `2 / lam` for `0 < lam`. -/
theorem zwMAvgAoI_eq {lam : ℝ} (hlam : 0 < lam) : zwMAvgAoI lam = 2 / lam := by
  have := isProbabilityMeasure_expMeasure hlam; have hid := integrable_id_expMeasure hlam
  have hx1 : ∫ x : ℝ × ℝ, x.1 ∂((expMeasure lam).prod (expMeasure lam)) = lam⁻¹ := by
    simpa [TauCeti.Probability.integral_id_expMeasure hlam] using integral_prod_mul
      (μ := expMeasure lam) (ν := expMeasure lam) (fun u : ℝ ↦ u) (fun _ ↦ (1 : ℝ))
  have hx2 : ∫ x : ℝ × ℝ, x.2 ∂((expMeasure lam).prod (expMeasure lam)) = lam⁻¹ := by
    simpa [TauCeti.Probability.integral_id_expMeasure hlam] using integral_prod_mul
      (μ := expMeasure lam) (ν := expMeasure lam) (fun _ ↦ (1 : ℝ)) (fun u : ℝ ↦ u)
  rw [zwMAvgAoI_def, integral_add (integrable_fst_of_prod hid) (integrable_snd_of_prod hid),
    hx1, hx2]; ring

private lemma integrable_min_const_expMeasure {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun y : ℝ ↦ min a y) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  refine ((integrable_const |a|).add (integrable_id_expMeasure hr).abs).mono'
    (continuous_const.min continuous_id).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_min_le_add_abs a y)

private lemma integrable_min_sum_expProd {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ min c (z.1 + z.2)) ((expMeasure r).prod (expMeasure r)) := by
  have := isProbabilityMeasure_expMeasure hr; have hid := (integrable_id_expMeasure hr).abs
  refine (((integrable_const |c|).add (integrable_fst_of_prod hid)).add
    (integrable_snd_of_prod hid)).mono'
    (continuous_const.min (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      exact le_trans (abs_min_le_add_abs c (z.1 + z.2)) (by linarith [abs_add_le z.1 z.2]))

private lemma integral_expMeasure_split {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) {g : ℝ → ℝ}
    (hg : Integrable g (expMeasure r)) :
    ∫ x, g x ∂expMeasure r =
      (∫ x in Ioc 0 c, r * Real.exp (-(r * x)) * g x) +
        ∫ x in Ioi c, r * Real.exp (-(r * x)) * g x := by
  have hint : IntegrableOn (fun x ↦ r * Real.exp (-(r * x)) * g x) (Ioi 0) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr g).mp hg
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr g]; simp only [smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hc, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hc))]

private lemma integral_min_expMeasure {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ y, min a y ∂expMeasure r = if 0 ≤ a then (1 - Real.exp (-(r * a))) / r else a := by
  have := isProbabilityMeasure_expMeasure hr; have hrne : r ≠ 0 := hr.ne'
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha, integral_expMeasure_split hr ha (integrable_min_const_expMeasure hr a),
      setIntegral_congr_fun measurableSet_Ioc
        (g := fun y ↦ 0 + (r * y + 0) * Real.exp (-(r * (y + 0))))
        (fun y hy ↦ by simp [min_eq_right hy.2]; ring),
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun y ↦ (0 * y + (r * a)) * Real.exp (-(r * y)))
        (fun y hy ↦ by simp [min_eq_left hy.out.le]; ring),
      integral_Ioc_lin_exp (A := -1) (B := -1 / r) ha (fun x ↦ by field_simp; ring),
      integral_Ioi_lin_mul_exp hr (fun y _ ↦ by
        rw [zero_mul, zero_add]; exact mul_nonneg (mul_nonneg hr.le ha) (Real.exp_pos _).le)]
    simp only [add_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero]; field_simp; ring
  · rw [ite_eq_right ha, integral_congr_ae (by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
      exact min_eq_left (by linarith)), integral_const]; simp

private lemma integral_min_sum_expProd {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ z : ℝ × ℝ, min c (z.1 + z.2) ∂((expMeasure r).prod (expMeasure r)) =
      2 / r - (c + 2 / r) * Real.exp (-(r * c)) := by
  have := isProbabilityMeasure_expMeasure hr; have hrne : r ≠ 0 := hr.ne'
  rw [integral_prod _ (integrable_min_sum_expProd hr c)]
  have dinner : ∀ x : ℝ, ∫ y, min c (x + y) ∂expMeasure r =
      if x ≤ c then x + (1 - Real.exp (-(r * (c - x)))) / r else c := fun x ↦ by
    rw [show (fun y : ℝ ↦ min c (x + y)) = fun y ↦ x + min (c - x) y from funext fun y ↦ by
        rcases le_total c (x + y) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; ring
        · rw [min_eq_right h, min_eq_right (by linarith)],
      integral_add (integrable_const x) (integrable_min_const_expMeasure hr (c - x)),
      integral_const, probReal_univ, one_smul, integral_min_expMeasure hr (c - x)]
    by_cases hxc : x ≤ c
    · rw [ite_eq_left (sub_nonneg.mpr hxc), ite_eq_left hxc]
    · rw [ite_eq_right (by linarith : ¬ (0 ≤ c - x)), ite_eq_right hxc]; ring
  simp_rw [dinner]
  let g : ℝ → ℝ := fun x ↦ if x ≤ c then x + (1 - Real.exp (-(r * (c - x)))) / r else c
  rw [integral_expMeasure_split hr hc
      (by simpa [dinner] using (integrable_min_sum_expProd hr c).integral_prod_left :
        Integrable g (expMeasure r)),
    setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦
      -Real.exp (-(r * c)) + (r * x + 1) * Real.exp (-(r * (x + 0)))) (fun x hx ↦ by
      dsimp only [g]; rw [ite_eq_left hx.2, add_zero]
      rw [show Real.exp (-(r * c)) = Real.exp (-(r * x)) * Real.exp (-(r * (c - x))) by
        rw [← Real.exp_add]; congr 1; ring]; field_simp; ring),
    setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ (0 * x + (r * c)) * Real.exp (-(r * x)))
      (fun x hx ↦ by dsimp only [g]; rw [ite_eq_right (not_le.mpr hx), zero_mul, zero_add]; ring),
    integral_Ioc_lin_exp (A := -1) (B := -2 / r) hc (fun x ↦ by field_simp; ring),
    integral_Ioi_lin_mul_exp hr (fun _ _ ↦ by
      rw [zero_mul, zero_add]; exact mul_nonneg (mul_nonneg hr.le hc) (Real.exp_pos _).le)]
  simp only [add_zero, mul_zero, neg_zero, Real.exp_zero]; field_simp; ring

/-- Stationary probability measure for continuous-time `M-M` with rates `μA`, `μB`. -/
noncomputable def mmStationaryMeasure (μA μB : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((expMeasure μA).prod (expMeasure μA)).prod ((expMeasure μB).prod (expMeasure μB))

lemma mmStationaryMeasure_def (μA μB : ℝ) : mmStationaryMeasure μA μB =
    ((expMeasure μA).prod (expMeasure μA)).prod ((expMeasure μB).prod (expMeasure μB)) := rfl

/-- Stationary expected AoI of `M-M` under `mmStationaryMeasure μA μB`. -/
noncomputable def mmAvgAoI (μA μB : ℝ) : ℝ :=
  ∫ ω, min (ω.1.1 + ω.1.2) (ω.2.1 + ω.2.2) ∂mmStationaryMeasure μA μB

lemma mmAvgAoI_def (μA μB : ℝ) :
    mmAvgAoI μA μB = ∫ ω, min (ω.1.1 + ω.1.2) (ω.2.1 + ω.2.2) ∂mmStationaryMeasure μA μB := rfl

private lemma integral_exp_neg_mul_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂expMeasure r = r / (r + s) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (by linarith : -s < r)
  rw [show (fun x : ℝ ↦ Real.exp (-(s * x))) = fun x : ℝ ↦ Real.exp ((-s) * id x)
    from funext fun x ↦ by simp [neg_mul]]
  change mgf id (expMeasure r) (-s) = r / (r + s); rw [hmgf, sub_neg_eq_add]

private lemma integrable_id_mul_exp_neg_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ x * Real.exp (-(s * x))) (expMeasure r) := by
  refine (integrable_id_expMeasure hr).abs.mono'
    (by continuity : Continuous fun x : ℝ ↦ x * Real.exp (-(s * x))).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integral_id_mul_exp_neg_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x, x * Real.exp (-(s * x)) ∂expMeasure r = r / (r + s) ^ 2 := by
  have hrs : 0 < r + s := by linarith
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]; simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ (r * x + 0) * Real.exp (-((r + s) * x)))
      (fun x _ ↦ by dsimp only; rw [add_zero, show -((r + s) * x) = -(r * x) + -(s * x) by ring,
        Real.exp_add]; ring),
    integral_Ioi_lin_mul_exp hrs (fun y hy ↦ by have := hy.out; rw [add_zero]; positivity)]
  simp only [mul_zero, zero_div, add_zero, zero_add, neg_zero, Real.exp_zero]; ring

/-- Closed-form stationary `M-M` expected AoI:
`mmAvgAoI μA μB = 2 * (μA^2 + 3 * μA * μB + μB^2) / (μA + μB)^3` for `0 < μA` and `0 < μB`. -/
theorem mmAvgAoI_eq {μA μB : ℝ} (hA : 0 < μA) (hB : 0 < μB) :
    mmAvgAoI μA μB = 2 * (μA ^ 2 + 3 * μA * μB + μB ^ 2) / (μA + μB) ^ 3 := by
  have := isProbabilityMeasure_expMeasure hA; have := isProbabilityMeasure_expMeasure hB
  let QA := (expMeasure μA).prod (expMeasure μA); let QB := (expMeasure μB).prod (expMeasure μB)
  have hidA := (integrable_id_expMeasure hA).abs; have hidB := (integrable_id_expMeasure hB).abs
  have hint : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ min (ω.1.1 + ω.1.2) (ω.2.1 + ω.2.2))
      (QA.prod QB) :=
    ((integrable_fst_of_prod ((integrable_fst_of_prod hidA).add (integrable_snd_of_prod hidA))).add
      (integrable_snd_of_prod ((integrable_fst_of_prod hidB).add (integrable_snd_of_prod hidB))))
      |>.mono' (((continuous_fst.fst.add continuous_fst.snd).min
        (continuous_snd.fst.add continuous_snd.snd)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        exact le_trans (abs_min_le_add_abs _ _)
          (by linarith [abs_add_le ω.1.1 ω.1.2, abs_add_le ω.2.1 ω.2.2]))
  rw [mmAvgAoI_def, mmStationaryMeasure_def, integral_prod _ hint, integral_congr_ae (by
    filter_upwards [measurePreserving_fst (μ := expMeasure μA) (ν := expMeasure μA)
        |>.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure μA),
      measurePreserving_snd (μ := expMeasure μA) (ν := expMeasure μA)
        |>.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure μA)] with u h1 h2
    rw [integral_min_sum_expProd hB (by linarith),
      show -(μB * (u.1 + u.2)) = -(μB * u.1) + -(μB * u.2) by ring, Real.exp_add])]
  have he : Integrable (fun x : ℝ ↦ Real.exp (-(μB * x))) (expMeasure μA) := by
    simpa [neg_mul] using
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hA (t := -μB)).mpr (by linarith)
  have hxe := integrable_id_mul_exp_neg_expMeasure hA hB.le
  let f1 : ℝ × ℝ → ℝ := fun u ↦ (u.1 * Real.exp (-(μB * u.1))) * Real.exp (-(μB * u.2))
  let f2 : ℝ × ℝ → ℝ := fun u ↦ Real.exp (-(μB * u.1)) * (u.2 * Real.exp (-(μB * u.2)))
  let f3 : ℝ × ℝ → ℝ := fun u ↦ (2 / μB * Real.exp (-(μB * u.1))) * Real.exp (-(μB * u.2))
  have ht1 := hxe.mul_prod he; have ht2 := he.mul_prod hxe
  have ht3 := (he.const_mul (2 / μB)).mul_prod he
  have hsub := integral_sub (integrable_const (2 / μB)) ((ht1.add ht2).add ht3)
  have hadd1 := integral_add (ht1.add ht2) ht3; have hadd2 := integral_add ht1 ht2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd1 hadd2
  have hE1 := integral_exp_neg_mul_expMeasure hA hB.le
  have hE2 := integral_id_mul_exp_neg_expMeasure hA hB.le
  rw [show (fun u : ℝ × ℝ ↦
        2 / μB - (u.1 + u.2 + 2 / μB) * (Real.exp (-(μB * u.1)) * Real.exp (-(μB * u.2)))) =
      fun u ↦ 2 / μB - (f1 u + f2 u + f3 u) from funext fun u ↦ by dsimp [f1, f2, f3]; ring,
    hsub, integral_const, probReal_univ, one_smul, hadd1, hadd2,
    show ∫ u : ℝ × ℝ, f1 u ∂QA = (μA / (μA + μB) ^ 2) * (μA / (μA + μB)) by
      simpa [f1, hE1, hE2] using integral_prod_mul (μ := expMeasure μA) (ν := expMeasure μA)
        (f := fun x ↦ x * Real.exp (-(μB * x))) (g := fun y ↦ Real.exp (-(μB * y))),
    show ∫ u : ℝ × ℝ, f2 u ∂QA = (μA / (μA + μB)) * (μA / (μA + μB) ^ 2) by
      simpa [f2, hE1, hE2] using integral_prod_mul (μ := expMeasure μA) (ν := expMeasure μA)
        (f := fun x ↦ Real.exp (-(μB * x))) (g := fun y ↦ y * Real.exp (-(μB * y))),
    show ∫ u : ℝ × ℝ, f3 u ∂QA = (2 / μB * (μA / (μA + μB))) * (μA / (μA + μB)) by
      simpa [f3, hE1, integral_const_mul] using integral_prod_mul (μ := expMeasure μA)
        (ν := expMeasure μA) (f := fun x ↦ 2 / μB * Real.exp (-(μB * x)))
        (g := fun y ↦ Real.exp (-(μB * y)))]
  have hBne : μB ≠ 0 := hB.ne'; have hABne : μA + μB ≠ 0 := (add_pos hA hB).ne'; field_simp; ring

/-- Instantaneous expected AoI at period offset `t ∈ [0, TM)` for continuous-time `M-D`. -/
noncomputable def mdInstExpectedAoI (lam TM t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, min (t + TM) (z.1 + z.2) ∂((expMeasure lam).prod (expMeasure lam))

lemma mdInstExpectedAoI_def (lam TM t : ℝ) : mdInstExpectedAoI lam TM t =
    ∫ z : ℝ × ℝ, min (t + TM) (z.1 + z.2) ∂((expMeasure lam).prod (expMeasure lam)) := rfl

/-- Period-averaged expected AoI of `M-D` over one deterministic period `(0, TM]`. -/
noncomputable def mdAvgAoI (lam TM : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 TM, mdInstExpectedAoI lam TM t) / TM

lemma mdAvgAoI_def (lam TM : ℝ) :
    mdAvgAoI lam TM = (∫ t in Set.Ioc 0 TM, mdInstExpectedAoI lam TM t) / TM := rfl

/-- Closed-form stationary `M-D` average AoI in negative-exponential form. -/
theorem mdAvgAoI_eq_exp_neg {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    mdAvgAoI lam TM =
      2 / lam - (1 + 3 / (lam * TM)) * Real.exp (-(lam * TM)) / lam +
        (2 + 3 / (lam * TM)) * Real.exp (-(2 * lam * TM)) / lam := by
  have hlam_ne : lam ≠ 0 := hlam.ne'; have hTM_ne : TM ≠ 0 := hTM.ne'
  rw [mdAvgAoI_def,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦
      2 / lam + ((-1) * t + -(TM + 2 / lam)) * Real.exp (-(lam * (t + TM)))) (fun t ht ↦ by
      rw [mdInstExpectedAoI_def, integral_min_sum_expProd hlam (by linarith [ht.1])]; ring),
    integral_Ioc_lin_exp (A := 1 / lam) (B := (TM + 3 / lam) / lam) hTM.le
      (fun x ↦ by field_simp; ring),
    show -(lam * (TM + TM)) = -(2 * lam * TM) by ring]
  field_simp; ring

/-- Closed-form stationary `M-D` average AoI in positive-exponential form. -/
theorem mdAvgAoI_eq {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    mdAvgAoI lam TM =
      (3 + 2 * TM * lam +
          Real.exp (TM * lam) * (-3 + (-1 + 2 * Real.exp (TM * lam)) * TM * lam)) /
        (TM * lam ^ 2 * Real.exp (2 * TM * lam)) := by
  rw [mdAvgAoI_eq_exp_neg hlam hTM]
  have hlam_ne : lam ≠ 0 := hlam.ne'; have hTM_ne : TM ≠ 0 := hTM.ne'
  have hexp_ne : Real.exp (TM * lam) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-(lam * TM)) = (Real.exp (TM * lam))⁻¹ by rw [Real.exp_neg, mul_comm],
    show Real.exp (-(2 * lam * TM)) = (Real.exp (TM * lam) ^ 2)⁻¹ by
      rw [Real.exp_neg, show 2 * lam * TM = (2 : ℕ) * (TM * lam) by push_cast; ring,
        Real.exp_nat_mul],
    show Real.exp (2 * TM * lam) = Real.exp (TM * lam) ^ 2 by
      rw [show 2 * TM * lam = (2 : ℕ) * (TM * lam) by push_cast; ring, Real.exp_nat_mul]]
  field_simp; ring

/-- Expected number of valid updates per period `(0, TM]` in continuous-time `M-D`. -/
noncomputable def mdPeriodValidCount (lam TM : ℝ) : ℝ :=
  ((expMeasure lam).prod (expMeasure lam)).real {z : ℝ × ℝ | TM < z.1 + z.2} +
    ∫ t in Set.Ioc 0 TM,
      lam * ((expMeasure lam).prod (expMeasure lam)).real {z : ℝ × ℝ | z.1 < t + TM}

lemma mdPeriodValidCount_def (lam TM : ℝ) : mdPeriodValidCount lam TM =
    ((expMeasure lam).prod (expMeasure lam)).real {z : ℝ × ℝ | TM < z.1 + z.2} +
      ∫ t in Set.Ioc 0 TM,
        lam * ((expMeasure lam).prod (expMeasure lam)).real {z : ℝ × ℝ | z.1 < t + TM} := rfl

/-- Expected sum of valid peak AoI values per period `(0, TM]` in continuous-time `M-D`. -/
noncomputable def mdPeriodPeakSum (lam TM : ℝ) : ℝ :=
  (∫ z in {z : ℝ × ℝ | TM < z.1 + z.2}, min (2 * TM) (z.1 + z.2)
      ∂((expMeasure lam).prod (expMeasure lam))) +
    ∫ t in Set.Ioc 0 TM,
      lam * (∫ z in {z : ℝ × ℝ | z.1 < t + TM}, min (t + TM) (z.1 + z.2)
        ∂((expMeasure lam).prod (expMeasure lam)))

lemma mdPeriodPeakSum_def (lam TM : ℝ) : mdPeriodPeakSum lam TM =
    (∫ z in {z : ℝ × ℝ | TM < z.1 + z.2}, min (2 * TM) (z.1 + z.2)
        ∂((expMeasure lam).prod (expMeasure lam))) +
      ∫ t in Set.Ioc 0 TM,
        lam * (∫ z in {z : ℝ × ℝ | z.1 < t + TM}, min (t + TM) (z.1 + z.2)
          ∂((expMeasure lam).prod (expMeasure lam))) := rfl

/-- Average Peak AoI of the continuous-time `M-D` dual-queue system. -/
noncomputable def mdAvgPAoI (lam TM : ℝ) : ℝ := mdPeriodPeakSum lam TM / mdPeriodValidCount lam TM

lemma mdAvgPAoI_def (lam TM : ℝ) :
    mdAvgPAoI lam TM = mdPeriodPeakSum lam TM / mdPeriodValidCount lam TM := rfl

private lemma expProd_real_sum_gt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ((expMeasure r).prod (expMeasure r)).real {z : ℝ × ℝ | c < z.1 + z.2} =
      (1 + r * c) * Real.exp (-(r * c)) := by
  have := isProbabilityMeasure_expMeasure hr; have hrne : r ≠ 0 := hr.ne'
  let Q := (expMeasure r).prod (expMeasure r); let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | c < z.1 + z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  rw [show Q.real S = ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂Q by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one],
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hS)]
  have dinner : ∀ x : ℝ, ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂expMeasure r =
      if x ≤ c then Real.exp (-(r * (c - x))) else 1 := fun x ↦ by
    rw [show (fun y : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
        (Ioi (c - x)).indicator (fun _ ↦ (1 : ℝ)) from funext fun y ↦ by
        by_cases h : c < x + y <;> simp [S, h, sub_lt_iff_lt_add'],
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr (c - x)]
    by_cases hxc : x ≤ c
    · rw [ite_eq_left (sub_nonneg.mpr hxc), ite_eq_left hxc]
    · rw [ite_eq_right (by linarith : ¬ (0 ≤ c - x)), ite_eq_right hxc]
  simp_rw [dinner]
  let g : ℝ → ℝ := fun x ↦ if x ≤ c then Real.exp (-(r * (c - x))) else 1
  rw [integral_expMeasure_split hr hc
      (by simpa [dinner] using
        ((integrable_const (μ := Q) (1 : ℝ)).indicator hS).integral_prod_left : Integrable g _),
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ r * Real.exp (-(r * c))) fun x hx ↦ by
      dsimp only [g]; rw [ite_eq_left hx.2, mul_assoc, ← Real.exp_add]; congr 2; ring,
    setIntegral_const, Real.volume_real_Ioc_of_le hc, sub_zero, smul_eq_mul,
    setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ (0 * x + r) * Real.exp (-(r * x)))
      fun x hx ↦ by dsimp only [g]; rw [ite_eq_right (not_le.mpr hx), zero_mul, zero_add, mul_one],
    integral_Ioi_lin_mul_exp hr (fun _ _ ↦ by
      rw [zero_mul, zero_add]; exact mul_nonneg hr.le (Real.exp_pos _).le)]
  field_simp; ring

private lemma expProd_real_fst_lt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ((expMeasure r).prod (expMeasure r)).real {z : ℝ × ℝ | z.1 < c} = 1 - Real.exp (-(r * c)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [show {z : ℝ × ℝ | z.1 < c} = Iio c ×ˢ Set.univ by ext z; simp,
    prod_real_prod, probReal_univ, mul_one]
  have hprob : (expMeasure r).real (Iio c) + (expMeasure r).real (Ici c) = 1 := by
    rw [← compl_Iio, probReal_add_probReal_compl measurableSet_Iio]
  have hIci : (expMeasure r).real (Ici c) = Real.exp (-(r * c)) := by
    rw [← show ({c} : Set ℝ) ∪ Ioi c = Ici c by ext x; simp [le_iff_eq_or_lt],
      measureReal_union (by simp) measurableSet_Ioi,
      show (expMeasure r).real ({c} : Set ℝ) = 0 by simp [measureReal_def], zero_add,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr c, ite_eq_left hc]
  linarith

/-- Closed-form evaluation of `mdPeriodValidCount lam TM` for `0 < lam` and `0 < TM`. -/
theorem mdPeriodValidCount_eq {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    mdPeriodValidCount lam TM =
      Real.exp (-(2 * lam * TM)) + lam * TM * Real.exp (-(lam * TM)) + lam * TM := by
  rw [mdPeriodValidCount_def, expProd_real_sum_gt hlam hTM.le,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦
      lam + (0 * t + (-lam)) * Real.exp (-(lam * (t + TM)))) fun t ht ↦ by
      rw [expProd_real_fst_lt hlam (by linarith [ht.1])]; ring,
    integral_Ioc_lin_exp (A := 0) (B := 1) hTM.le (fun _ ↦ by ring),
    show -(lam * (TM + TM)) = -(2 * lam * TM) by ring]; ring

/-- Closed-form evaluation of `mdPeriodPeakSum lam TM` for `0 < lam` and `0 < TM`. -/
theorem mdPeriodPeakSum_eq {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    mdPeriodPeakSum lam TM =
      (2 * lam * TM + ((lam * TM) ^ 2 - 2) * Real.exp (-(lam * TM)) +
        (2 * lam * TM + 2) * Real.exp (-(2 * lam * TM))) / lam := by
  have := isProbabilityMeasure_expMeasure hlam; have hlam_ne : lam ≠ 0 := hlam.ne'
  let Q := (expMeasure lam).prod (expMeasure lam)
  let S₁ : Set (ℝ × ℝ) := {z : ℝ × ℝ | TM < z.1 + z.2}
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hP1 : ∫ z in S₁, min (2 * TM) (z.1 + z.2) ∂Q =
      ((lam * TM) ^ 2 + 2 * lam * TM + 2) * Real.exp (-(lam * TM)) / lam -
        (2 * lam * TM + 2) * Real.exp (-(2 * lam * TM)) / lam := by
    let f2T : ℝ × ℝ → ℝ := fun z ↦ min (2 * TM) (z.1 + z.2)
    let f1T : ℝ × ℝ → ℝ := fun z ↦ min TM (z.1 + z.2)
    have hpt : S₁.indicator f2T = (f2T - f1T) + S₁.indicator (fun _ ↦ TM) := by
      ext z; simp only [Pi.add_apply, Pi.sub_apply, f2T, f1T]
      by_cases hz : TM < z.1 + z.2
      · rw [indicator_of_mem hz, indicator_of_mem hz, min_eq_left hz.le]; ring
      · rw [indicator_of_notMem hz, indicator_of_notMem hz,
          min_eq_right (by linarith : z.1 + z.2 ≤ 2 * TM), min_eq_right (not_lt.mp hz)]; ring
    have hi2 := integrable_min_sum_expProd hlam (2 * TM)
    have hi1 := integrable_min_sum_expProd hlam TM
    have hadd := integral_add (hi2.sub hi1) ((integrable_const TM).indicator hS₁)
    have hsub := integral_sub hi2 hi1; dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [← integral_indicator hS₁, hpt]; dsimp only [Pi.add_apply, Pi.sub_apply, f2T, f1T, Q]
    rw [hadd, hsub, integral_indicator hS₁, setIntegral_const, smul_eq_mul,
      integral_min_sum_expProd hlam (by positivity : 0 ≤ 2 * TM),
      integral_min_sum_expProd hlam hTM.le, expProd_real_sum_gt hlam hTM.le,
      show -(lam * (2 * TM)) = -(2 * lam * TM) by ring]; field_simp; ring
  have hinner_lt : ∀ c : ℝ, 0 ≤ c → ∫ z in {z : ℝ × ℝ | z.1 < c}, min c (z.1 + z.2) ∂Q =
      2 / lam - (2 * c + 2 / lam) * Real.exp (-(lam * c)) := fun c hc ↦ by
    let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | c ≤ z.1}
    have hA : MeasurableSet A := measurableSet_le measurable_const measurable_fst
    have hcompl : Aᶜ = {z : ℝ × ℝ | z.1 < c} := by ext z; simp [A]
    have hQA : Q.real A = Real.exp (-(lam * c)) := by
      have hprob := probReal_add_probReal_compl (μ := Q) hA
      rw [hcompl, expProd_real_fst_lt hlam hc] at hprob; linarith
    rw [← hcompl, setIntegral_compl hA (integrable_min_sum_expProd hlam c),
      integral_min_sum_expProd hlam hc, integral_congr_ae ((ae_restrict_iff' hA).mpr (by
        filter_upwards [measurePreserving_snd (μ := expMeasure lam) (ν := expMeasure lam)
          |>.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure lam)] with z hz2 hzA
        exact min_eq_left (by dsimp [A] at hzA; linarith))),
      setIntegral_const, smul_eq_mul, hQA]; ring
  have hP2 : ∫ t in Set.Ioc 0 TM,
        lam * (∫ z in {z : ℝ × ℝ | z.1 < t + TM}, min (t + TM) (z.1 + z.2) ∂Q) =
      (2 * lam * TM - (2 * lam * TM + 4) * Real.exp (-(lam * TM)) +
        (4 * lam * TM + 4) * Real.exp (-(2 * lam * TM))) / lam := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦
        2 + ((-2 * lam) * t + -(2 * lam * TM + 2)) * Real.exp (-(lam * (t + TM)))) fun t ht ↦ by
        rw [hinner_lt (t + TM) (by linarith [ht.1])]; field_simp; ring,
      integral_Ioc_lin_exp (A := 2) (B := (2 * lam * TM + 4) / lam) hTM.le
        (fun x ↦ by field_simp; ring), show -(lam * (TM + TM)) = -(2 * lam * TM) by ring]
    field_simp; ring
  rw [mdPeriodPeakSum_def, hP1, hP2]; field_simp; ring

/-- Closed-form stationary `M-D` average Peak AoI for `0 < lam` and `0 < TM`. -/
theorem mdAvgPAoI_eq {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    mdAvgPAoI lam TM =
      (2 + 2 * lam * TM +
          Real.exp (lam * TM) * (-2 + lam * TM * (2 * Real.exp (lam * TM) + lam * TM))) /
        (lam * (1 + Real.exp (lam * TM) * (1 + Real.exp (lam * TM)) * lam * TM)) := by
  rw [mdAvgPAoI_def, mdPeriodPeakSum_eq hlam hTM, mdPeriodValidCount_eq hlam hTM]
  have hlam_ne : lam ≠ 0 := hlam.ne'; have hexp_pos : 0 < Real.exp (lam * TM) := Real.exp_pos _
  have hexp_ne : Real.exp (lam * TM) ≠ 0 := hexp_pos.ne'
  have hden_pos : 0 < 1 + Real.exp (lam * TM) * (1 + Real.exp (lam * TM)) * lam * TM := by
    positivity
  rw [show Real.exp (-(lam * TM)) = (Real.exp (lam * TM))⁻¹ from Real.exp_neg _,
    show Real.exp (-(2 * lam * TM)) = (Real.exp (lam * TM) ^ 2)⁻¹ by
      rw [Real.exp_neg, show 2 * lam * TM = (2 : ℕ) * (lam * TM) by push_cast; ring,
        Real.exp_nat_mul]]
  have hval_ne : (Real.exp (lam * TM) ^ 2)⁻¹ + lam * TM * (Real.exp (lam * TM))⁻¹ + lam * TM ≠ 0 :=
    by positivity
  field_simp; ring

/-- Continuous-time equal-rate (`TM = 1 / lam`) AoI reduction ratio `2 / e - 5 / (2 e^2)`
relative to `ZW/M/1`. -/
theorem md_equal_rate_reduction_ratio {lam : ℝ} (hlam : 0 < lam) :
    (zwMAvgAoI lam - mdAvgAoI lam (1 / lam)) / zwMAvgAoI lam =
      2 / Real.exp 1 - 5 / (2 * Real.exp 2) := by
  have hTM : 0 < 1 / lam := div_pos one_pos hlam; have hlam_ne : lam ≠ 0 := hlam.ne'
  have hprod1 : lam * (1 / lam) = 1 := mul_one_div_cancel hlam_ne
  rw [zwMAvgAoI_eq hlam, mdAvgAoI_eq_exp_neg hlam hTM, hprod1,
    show 2 * lam * (1 / lam) = 2 by rw [mul_assoc, hprod1, mul_one], Real.exp_neg, Real.exp_neg]
  have he1 := (Real.exp_pos 1).ne'; have he2 := (Real.exp_pos 2).ne'; field_simp; ring

/-! ### 3. Discrete-Time `Geo-Geo` System, `AoSI`, Lemma 2, and Theorem 3 -/

/-- Instantaneous AoI at slot `n` for the discrete-time `Geo-Geo` dual-queue system. -/
def geoGeoAoI (fA fB : ℕ → Bool) (stA stB : ℤ × ℤ) (n : ℕ) : ℤ :=
  min (zwGeoAoI fA stA n) (zwGeoAoI fB stB n)

lemma geoGeoAoI_def (fA fB : ℕ → Bool) (stA stB : ℤ × ℤ) (n : ℕ) :
    geoGeoAoI fA fB stA stB n = min (zwGeoAoI fA stA n) (zwGeoAoI fB stB n) := rfl

/-- Instantaneous Age of the Stalest Information (AoSI) at slot `n` for `Geo-Geo`. -/
def geoGeoAoSI (fA fB : ℕ → Bool) (stA stB : ℤ × ℤ) (n : ℕ) : ℤ :=
  max (zwGeoAoI fA stA n) (zwGeoAoI fB stB n)

lemma geoGeoAoSI_def (fA fB : ℕ → Bool) (stA stB : ℤ × ℤ) (n : ℕ) :
    geoGeoAoSI fA fB stA stB n = max (zwGeoAoI fA stA n) (zwGeoAoI fB stB n) := rfl

/-- Pathwise decomposition equating `geoGeoAoI + geoGeoAoSI` to the sum of single-queue
`ZW/Geo/1` AoIs. -/
theorem geoGeoAoI_add_geoGeoAoSI (fA fB : ℕ → Bool) (stA stB : ℤ × ℤ) (n : ℕ) :
    geoGeoAoI fA fB stA stB n + geoGeoAoSI fA fB stA stB n =
      zwGeoAoI fA stA n + zwGeoAoI fB stB n := by
  rw [geoGeoAoI_def, geoGeoAoSI_def]; exact min_add_max _ _

/-- Canonical stationary probability measure for `Geo-Geo` with probabilities `pA` and `pB`. -/
noncomputable def geoGeoStationaryMeasure (pA pB : unitInterval) :
    Measure (canonicalZWGeoStationaryOmega × canonicalZWGeoStationaryOmega) :=
  (canonicalZWGeoStationaryMeasure pA).prod (canonicalZWGeoStationaryMeasure pB)

lemma geoGeoStationaryMeasure_def (pA pB : unitInterval) :
    geoGeoStationaryMeasure pA pB =
      (canonicalZWGeoStationaryMeasure pA).prod (canonicalZWGeoStationaryMeasure pB) := rfl

instance isProbabilityMeasure_geoGeoStationaryMeasure (pA pB : unitInterval) :
    IsProbabilityMeasure (geoGeoStationaryMeasure pA pB) := by
  rw [geoGeoStationaryMeasure_def]; infer_instance

/-- Stationary expected AoI of `Geo-Geo` on `geoGeoStationaryMeasure pA pB`. -/
noncomputable def geoGeoAvgAoI (pA pB : unitInterval) : ℝ :=
  ∫ ω, (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
      (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)
    ∂geoGeoStationaryMeasure pA pB

lemma geoGeoAvgAoI_def (pA pB : unitInterval) :
    geoGeoAvgAoI pA pB =
      ∫ ω, (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
          (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)
        ∂geoGeoStationaryMeasure pA pB := rfl

/-- Stationary expected AoSI of `Geo-Geo` on `geoGeoStationaryMeasure pA pB`. -/
noncomputable def geoGeoAvgAoSI (pA pB : unitInterval) : ℝ :=
  ∫ ω, (geoGeoAoSI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
      (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)
    ∂geoGeoStationaryMeasure pA pB

lemma geoGeoAvgAoSI_def (pA pB : unitInterval) :
    geoGeoAvgAoSI pA pB =
      ∫ ω, (geoGeoAoSI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
          (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)
        ∂geoGeoStationaryMeasure pA pB := rfl

private lemma coe_pos_ne_zero {p : unitInterval} (hp : 0 < (p : ℝ)) : p ≠ 0 :=
  unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp)

private lemma geomProd_real_sum_ge {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    ((geometricMeasure p).prod (geometricMeasure p)).real {u : ℕ × ℕ | k ≤ u.1 + u.2} =
      (1 - (p : ℝ)) ^ k * (1 + (k : ℝ) * (p : ℝ)) := by
  let G := (geometricMeasure p).prod (geometricMeasure p)
  induction k with
  | zero => rw [show {u : ℕ × ℕ | 0 ≤ u.1 + u.2} = Set.univ by ext u; simp]; simp
  | succ k ih =>
    let Eqk : Set (ℕ × ℕ) := {u : ℕ × ℕ | u.1 + u.2 = k}
    let Gek1 : Set (ℕ × ℕ) := {u : ℕ × ℕ | k + 1 ≤ u.1 + u.2}
    have hunion : {u : ℕ × ℕ | k ≤ u.1 + u.2} = Gek1 ∪ Eqk := by
      ext u; simp only [mem_ofPred_eq, mem_union, Gek1, Eqk]; omega
    have hEqk_biUnion : Eqk = ⋃ s ∈ Finset.range (k + 1), ({(s, k - s)} : Set (ℕ × ℕ)) := by
      ext ⟨s, r⟩; simp only [Eqk, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_singleton_iff,
        Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨s, by omega, rfl, by omega⟩, fun ⟨_, _, hs, hr⟩ ↦ by omega⟩
    have hEqk_prob : G.real Eqk = ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ 2 := by
      rw [hEqk_biUnion, measureReal_biUnion_finset
          (fun s₁ _ s₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).1)
          (fun _ _ ↦ MeasurableSet.of_discrete), Finset.sum_congr rfl fun s hs ↦ by
          rw [← Set.singleton_prod_singleton, prod_real_prod, geometricMeasure_real_singleton hp s,
            geometricMeasure_real_singleton hp (k - s),
            show (1 - (p : ℝ)) ^ s * (p : ℝ) * ((1 - (p : ℝ)) ^ (k - s) * (p : ℝ)) =
              (1 - (p : ℝ)) ^ s * (1 - (p : ℝ)) ^ (k - s) * (p : ℝ) ^ 2 by ring,
            ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hunion, measureReal_union (Set.disjoint_left.mpr fun u h1 h2 ↦ by
        simp only [mem_ofPred_eq, Gek1, Eqk] at h1 h2; omega) MeasurableSet.of_discrete,
      hEqk_prob] at ih
    have halg : (1 - (p : ℝ)) ^ k * (1 + (k : ℝ) * (p : ℝ)) -
        ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ 2 =
        (1 - (p : ℝ)) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (p : ℝ)) := by push_cast; ring
    change G.real Gek1 = _; rw [← halg]; linarith

private lemma integrable_min_nat_geomProd (pA pB : unitInterval) :
    Integrable (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ ((min (z.1.1 + z.1.2) (z.2.1 + z.2.2) : ℕ) : ℝ))
      (((geometricMeasure pA).prod (geometricMeasure pA)).prod
        ((geometricMeasure pB).prod (geometricMeasure pB))) := by
  have hcast := TauCeti.Probability.integrable_cast_geometricMeasure (p := pA)
  refine (integrable_fst_of_prod ((integrable_fst_of_prod hcast).add
    (integrable_snd_of_prod hcast))).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  dsimp only [Pi.add_apply]; rw [← Nat.cast_add]; exact_mod_cast Nat.min_le_left _ _

private lemma integral_min_geomProd {pA pB : unitInterval}
    (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) :
    ∫ z : (ℕ × ℕ) × (ℕ × ℕ), ((min (z.1.1 + z.1.2) (z.2.1 + z.2.2) : ℕ) : ℝ)
        ∂(((geometricMeasure pA).prod (geometricMeasure pA)).prod
          ((geometricMeasure pB).prod (geometricMeasure pB))) =
      2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
        3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
        2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
        ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 - 2 := by
  let M := ((geometricMeasure pA).prod (geometricMeasure pA)).prod
    ((geometricMeasure pB).prod (geometricMeasure pB))
  let Ev : ℕ → Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun k ↦ {u : ℕ × ℕ | k + 1 ≤ u.1 + u.2} ×ˢ {v : ℕ × ℕ | k + 1 ≤ v.1 + v.2}
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (integrable_min_nat_geomProd pA pB).aestronglyMeasurable,
    show (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
          ENNReal.ofReal ((min (z.1.1 + z.1.2) (z.2.1 + z.2.2) : ℕ) : ℝ)) =
        fun z ↦ ∑' k : ℕ, (Ev k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z from funext fun z ↦ by
      let m := min (z.1.1 + z.1.2) (z.2.1 + z.2.2)
      rw [tsum_eq_sum (s := Finset.range m) (fun k hk ↦ indicator_of_notMem (fun hm ↦ by
          have : k + 1 ≤ m := le_min hm.1 hm.2; rw [Finset.mem_range] at hk; omega : z ∉ Ev k) _),
        Finset.sum_congr rfl fun k hk ↦ indicator_of_mem (⟨le_trans (Finset.mem_range.mp hk)
          (Nat.min_le_left _ _), le_trans (Finset.mem_range.mp hk) (Nat.min_le_right _ _)⟩ :
          z ∈ Ev k) _, Finset.sum_const, Finset.card_range, nsmul_one, ENNReal.ofReal_natCast],
    lintegral_tsum (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  let q : ℝ := (1 - (pA : ℝ)) * (1 - (pB : ℝ))
  have hq0 : 0 ≤ q := mul_nonneg (sub_nonneg.mpr pA.2.2) (sub_nonneg.mpr pB.2.2)
  have hq1 : q < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_right (sub_nonneg.mpr pA.2.2) (sub_le_self 1 pB.2.1)) (sub_lt_self 1 hpA)
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  let term : ℕ → ℝ := fun k ↦ q ^ k * (1 + (k : ℝ) * (pA : ℝ)) * (1 + (k : ℝ) * (pB : ℝ))
  have hterm_nn : ∀ k, 0 ≤ term k := fun k ↦ by
    dsimp only [term]; have := pA.2.1; have := pB.2.1; positivity
  have hEv : ∀ k : ℕ, ∫⁻ z, (Ev k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂M =
      ENNReal.ofReal (term (k + 1)) := fun k ↦ by
    rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const, one_mul,
      ← ENNReal.ofReal_toReal (measure_ne_top M (Ev k))]
    congr 1; change M.real (Ev k) = term (k + 1); dsimp only [M, Ev, term, q]
    rw [prod_real_prod, geomProd_real_sum_ge (coe_pos_ne_zero hpA) (k + 1),
      geomProd_real_sum_ge (coe_pos_ne_zero hpB) (k + 1), mul_pow]; ring
  have hsum0 : HasSum term ((1 - q)⁻¹ + ((pA : ℝ) + (pB : ℝ)) * (q / (1 - q) ^ 2) +
      ((pA : ℝ) * (pB : ℝ)) * (q * (1 + q) / (1 - q) ^ 3)) := by
    rw [show term = fun k : ℕ ↦ q ^ k + ((pA : ℝ) + (pB : ℝ)) * ((k : ℝ) * q ^ k) +
        ((pA : ℝ) * (pB : ℝ)) * ((k : ℝ) ^ 2 * q ^ k) by ext k; dsimp only [term]; ring]
    exact ((hasSum_geometric_of_lt_one hq0 hq1).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hqn).mul_left ((pA : ℝ) + (pB : ℝ)))).add
      ((hasSum_sq_mul_geometric_of_norm_lt_one hqn).mul_left ((pA : ℝ) * (pB : ℝ)))
  have hsum1 := (hasSum_nat_add_iff' 1).mpr hsum0
  rw [show ∑ i ∈ Finset.range 1, term i = 1 by simp [term]] at hsum1
  rw [tsum_congr hEv, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn (k + 1)) hsum1.summable,
    hsum1.tsum_eq,
    ENNReal.toReal_ofReal (by rw [← hsum1.tsum_eq]; exact tsum_nonneg fun k ↦ hterm_nn (k + 1))]
  have h1q_eq : 1 - q = (pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ) := by dsimp only [q]; ring
  have hden_ne : (pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ) ≠ 0 := by
    rw [← h1q_eq]; exact (sub_pos.mpr hq1).ne'
  rw [h1q_eq]; dsimp only [q]; field_simp; ring

private def stepRS (b : Bool) (sr : ℕ × ℕ) : ℕ × ℕ := if b then (0, sr.1) else (sr.1 + 1, sr.2)

private def srAfter : (n : ℕ) → (Fin n → Bool) → ℕ × ℕ → ℕ × ℕ
  | 0, _, sr => sr
  | n + 1, b, sr => stepRS (b (Fin.last n)) (srAfter n (fun i ↦ b i.castSucc) sr)

private lemma zwGeoState_eq_of_srAfter (f : ℕ → Bool) (s₀ r₀ : ℕ) (n : ℕ) :
    zwGeoState f (-(s₀ : ℤ) - (r₀ : ℤ) - 1, -(s₀ : ℤ)) n =
      ((n : ℤ) - (srAfter n (fun i ↦ f i.1) (s₀, r₀)).1 -
          (srAfter n (fun i ↦ f i.1) (s₀, r₀)).2 - 1,
        (n : ℤ) - (srAfter n (fun i ↦ f i.1) (s₀, r₀)).1) := by
  induction n with
  | zero => simp [srAfter]
  | succ n ih =>
    rw [zwGeoState_succ, ih]
    simp only [srAfter, stepRS, zwGeoStep_def, Fin.val_last, Fin.val_castSucc]
    cases f n
    · simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> push_cast <;> ring
    · simp only [↓reduceIte]
      rw [max_eq_right (by omega : (n : ℤ) - ↑(srAfter n (fun i ↦ f i.1) (s₀, r₀)).1 -
        ↑(srAfter n (fun i ↦ f i.1) (s₀, r₀)).2 - 1 ≤
        (n : ℤ) - ↑(srAfter n (fun i ↦ f i.1) (s₀, r₀)).1)]
      ext <;> push_cast <;> ring

private lemma stepRS_map_geomProd {p : unitInterval} (hp : p ≠ 0) :
    ((boolBernoulli p).prod ((geometricMeasure p).prod (geometricMeasure p))).map
        (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) =
      (geometricMeasure p).prod (geometricMeasure p) := by
  apply Measure.ext_of_singleton; rintro ⟨s, r⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (s, r))]
  have hprod_sr : ((geometricMeasure p).prod (geometricMeasure p)) {(s, r)} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ s * p) * ENNReal.ofReal ((1 - (p : ℝ)) ^ r * p) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, geometricMeasure_singleton hp s,
      geometricMeasure_singleton hp r]
  rcases s with _ | k
  · rw [show (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) ⁻¹' {(0, r)} =
        ({true} : Set Bool) ×ˢ (({r} : Set ℕ) ×ˢ (Set.univ : Set ℕ)) by
        ext ⟨b, s', r'⟩; simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_univ,
          and_true, stepRS]; cases b <;> simp [Prod.ext_iff, eq_comm],
      Measure.prod_prod, Measure.prod_prod, boolBernoulli_singleton_true,
      geometricMeasure_singleton hp r, measure_univ, mul_one, hprod_sr,
      ← ENNReal.ofReal_coe_nnreal]; simp
  · rw [show (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) ⁻¹' {(k + 1, r)} =
        ({false} : Set Bool) ×ˢ ({(k, r)} : Set (ℕ × ℕ)) by
        ext ⟨b, s', r'⟩; simp only [mem_preimage, mem_singleton_iff, mem_prod, stepRS]
        cases b <;> simp [Prod.ext_iff],
      Measure.prod_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
      boolBernoulli_singleton_false, geometricMeasure_singleton hp k,
      geometricMeasure_singleton hp r, hprod_sr,
      show ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (p : ℝ)) by rw [← ENNReal.ofReal_coe_nnreal]; simp,
      ← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
    congr 2; ring

private lemma srAfter_map_pi_prod {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ boolBernoulli p).prod
        ((geometricMeasure p).prod (geometricMeasure p))).map
        (fun x : (Fin n → Bool) × (ℕ × ℕ) ↦ srAfter n x.1 x.2) =
      (geometricMeasure p).prod (geometricMeasure p) := by
  let G := (geometricMeasure p).prod (geometricMeasure p)
  induction n with
  | zero =>
    change ((Measure.pi fun _ : Fin 0 ↦ boolBernoulli p).prod G).map Prod.snd = G
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  | succ n ih =>
    have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) (Fin.last n) :
        (Fin (n + 1) → Bool) → Bool × (Fin n → Bool)) =
        fun b ↦ (b (Fin.last n), fun i ↦ b i.castSucc) := by
      funext b
      refine Prod.ext rfl ?_
      ext i
      simp [MeasurableEquiv.piFinSuccAbove]; rfl
    have hsplit : MeasurePreserving
        (fun b : Fin (n + 1) → Bool ↦ (b (Fin.last n), fun i : Fin n ↦ b i.castSucc))
        (Measure.pi fun _ : Fin (n + 1) ↦ boolBernoulli p)
        ((boolBernoulli p).prod (Measure.pi fun _ : Fin n ↦ boolBernoulli p)) := by
      rw [← heq]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ boolBernoulli p) (Fin.last n)
    have htot := ((MeasurePreserving.id (boolBernoulli p)).prod
      (⟨Measurable.of_discrete, ih⟩ :
        MeasurePreserving (fun y : (Fin n → Bool) × (ℕ × ℕ) ↦ srAfter n y.1 y.2)
          ((Measure.pi fun _ : Fin n ↦ boolBernoulli p).prod G) G)).comp
      ((measurePreserving_prodAssoc (boolBernoulli p)
        (Measure.pi fun _ : Fin n ↦ boolBernoulli p) G).comp
        (hsplit.prod (MeasurePreserving.id G)))
    have hmap_eq : Measure.map (fun x : (Fin (n + 1) → Bool) × (ℕ × ℕ) ↦
          (x.1 (Fin.last n), srAfter n (fun i ↦ x.1 i.castSucc) x.2))
          ((Measure.pi fun _ : Fin (n + 1) ↦ boolBernoulli p).prod G) =
        (boolBernoulli p).prod G := htot.map_eq
    dsimp only [G] at hmap_eq
    rw [show (fun x : (Fin (n + 1) → Bool) × (ℕ × ℕ) ↦ srAfter (n + 1) x.1 x.2) =
          (fun z : Bool × (ℕ × ℕ) ↦ stepRS z.1 z.2) ∘ (fun x : (Fin (n + 1) → Bool) × (ℕ × ℕ) ↦
            (x.1 (Fin.last n), srAfter n (fun i ↦ x.1 i.castSucc) x.2)) from rfl,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_eq,
      stepRS_map_geomProd hp]

private lemma hasLaw_zwGeoAoI_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : p ≠ 0) {finish : ℕ → Ω → Bool} {st₀ : Ω → ℤ × ℤ}
    (hindep : iIndepFun finish P) (hlaw : ∀ k, HasLaw (finish k) (boolBernoulli p) P)
    (hstat : IsStationaryZWGeoInit p finish st₀ P) (n : ℕ) :
    HasLaw (fun ω ↦ zwGeoAoI (fun k ↦ finish k ω) (st₀ ω) n)
      (((geometricMeasure p).prod (geometricMeasure p)).map
        (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2)) P := by
  have := hindep.isProbabilityMeasure
  rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
  have hsr_law : HasLaw (fun ω ↦ (s₀ ω, r₀ ω)) ((geometricMeasure p).prod (geometricMeasure p)) P :=
    ⟨hs₀.aemeasurable.prodMk hr₀.aemeasurable, by
      rw [hind_sr.map_prod_eq_prod_map_map hs₀.aemeasurable hr₀.aemeasurable,
        hs₀.map_eq, hr₀.map_eq]⟩
  have hae_sub : ∀ i : Fin n, AEMeasurable (fun ω ↦ finish i.1 ω) P :=
    fun i ↦ (hlaw i.1).aemeasurable
  have hpref_law : HasLaw (fun ω (i : Fin n) ↦ finish i.1 ω)
      (Measure.pi fun _ : Fin n ↦ boolBernoulli p) P :=
    ⟨AEMeasurable.of_eval hae_sub, by
      rw [(hindep.precomp (Fin.val_injective (n := n))).map_fun_eq_pi_map hae_sub]
      exact congrArg Measure.pi (funext fun i ↦ (hlaw i.1).map_eq)⟩
  have hpair_law : HasLaw (fun ω ↦ ((fun i : Fin n ↦ finish i.1 ω), (s₀ ω, r₀ ω)))
      ((Measure.pi fun _ : Fin n ↦ boolBernoulli p).prod
        ((geometricMeasure p).prod (geometricMeasure p))) P :=
    ⟨hpref_law.aemeasurable.prodMk hsr_law.aemeasurable, by
      have hind_pref := hind_proc.symm.comp
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1) measurable_id
      rw [hind_pref.map_prod_eq_prod_map_map hpref_law.aemeasurable hsr_law.aemeasurable,
        hpref_law.map_eq, hsr_law.map_eq]⟩
  have hsr_n : HasLaw (fun ω ↦ srAfter n (fun i ↦ finish i.1 ω) (s₀ ω, r₀ ω))
      ((geometricMeasure p).prod (geometricMeasure p)) P := by
    have hm := (hasLaw_map (Measurable.of_discrete (f := fun x : (Fin n → Bool) × (ℕ × ℕ) ↦
      srAfter n x.1 x.2)).aemeasurable).comp hpair_law
    rwa [srAfter_map_pi_prod hp n] at hm
  rw [show (fun ω ↦ zwGeoAoI (fun k ↦ finish k ω) (st₀ ω) n) =
      (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2) ∘
        (fun ω ↦ srAfter n (fun i ↦ finish i.1 ω) (s₀ ω, r₀ ω)) from funext fun ω ↦ by
      simp only [Function.comp_apply]; rw [hst₀ ω, zwGeoAoI_def, zwGeoState_eq_of_srAfter]; omega]
  exact (hasLaw_map (Measurable.of_discrete (f := fun sr : ℕ × ℕ ↦
    (sr.1 : ℤ) + (sr.2 : ℤ) + 2)).aemeasurable).comp hsr_n

private lemma measurable_evalZwGeoAoI (n : ℕ) :
    Measurable (fun x : (ℕ → Bool) × (ℤ × ℤ) ↦ zwGeoAoI x.1 x.2 n) := by
  have hst : ∀ k : ℕ, Measurable (fun x : (ℕ → Bool) × (ℤ × ℤ) ↦ zwGeoState x.1 x.2 k) := fun k ↦ by
    induction k with
    | zero => exact measurable_snd
    | succ k ih => exact (Measurable.of_discrete (f := fun y : (ℤ × ℤ) × Bool ↦
        zwGeoStep k y.1 y.2)).comp (ih.prodMk ((measurable_pi_apply k).comp measurable_fst))
  rw [show (fun x : (ℕ → Bool) × (ℤ × ℤ) ↦ zwGeoAoI x.1 x.2 n) =
      fun x ↦ (n + 1 : ℤ) - (zwGeoState x.1 x.2 n).1 from funext fun x ↦ zwGeoAoI_def x.1 x.2 n]
  exact (Measurable.of_discrete (f := fun z : ℤ × ℤ ↦ (n + 1 : ℤ) - z.1)).comp (hst n)

private lemma integral_min_mapped_geomProd {pA pB : unitInterval}
    (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) :
    ∫ ab : ℤ × ℤ, ((min ab.1 ab.2 : ℤ) : ℝ)
        ∂((((geometricMeasure pA).prod (geometricMeasure pA)).map
            (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2)).prod
          (((geometricMeasure pB).prod (geometricMeasure pB)).map
            (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2))) =
      2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
        3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
        2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
        ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 := by
  let gA : ℕ × ℕ → ℤ := fun sr ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2
  rw [Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    show (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ ((min (Prod.map gA gA z).1 (Prod.map gA gA z).2 : ℤ) : ℝ)) =
        fun z ↦ 2 + ((min (z.1.1 + z.1.2) (z.2.1 + z.2.2) : ℕ) : ℝ) from funext fun z ↦ by
      dsimp only [Prod.map, gA]
      rw [show min ((z.1.1 : ℤ) + (z.1.2 : ℤ) + 2) ((z.2.1 : ℤ) + (z.2.2 : ℤ) + 2) =
          2 + ((min (z.1.1 + z.1.2) (z.2.1 + z.2.2) : ℕ) : ℤ) by omega]; push_cast; ring,
    integral_add (integrable_const 2) (integrable_min_nat_geomProd pA pB),
    integral_const, probReal_univ, one_smul, integral_min_geomProd hpA hpB]; ring

/-- Stationary expected `Geo-Geo` AoI at any slot `n` for two independent stationary
`ZW/Geo/1` queues. -/
theorem geoGeo_stationary_aoi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pA pB : unitInterval} (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ))
    {fA fB : ℕ → Ω → Bool} {stA stB : Ω → ℤ × ℤ}
    (hindepA : iIndepFun fA P) (hlawA : ∀ k, HasLaw (fA k) (boolBernoulli pA) P)
    (hstatA : IsStationaryZWGeoInit pA fA stA P)
    (hindepB : iIndepFun fB P) (hlawB : ∀ k, HasLaw (fB k) (boolBernoulli pB) P)
    (hstatB : IsStationaryZWGeoInit pB fB stB P)
    (hindAB : IndepFun (fun ω ↦ (fun k ↦ fA k ω, stA ω))
      (fun ω ↦ (fun k ↦ fB k ω, stB ω)) P) (n : ℕ) :
    ∫ ω, (geoGeoAoI (fun k ↦ fA k ω) (fun k ↦ fB k ω) (stA ω) (stB ω) n : ℝ) ∂P =
      2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
        3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
        2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
        ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 := by
  have := hindepA.isProbabilityMeasure
  have hLA := hasLaw_zwGeoAoI_stationary (coe_pos_ne_zero hpA) hindepA hlawA hstatA n
  have hLB := hasLaw_zwGeoAoI_stationary (coe_pos_ne_zero hpB) hindepB hlawB hstatB n
  let jointFn : Ω → ℤ × ℤ :=
    fun ω ↦ (zwGeoAoI (fun k ↦ fA k ω) (stA ω) n, zwGeoAoI (fun k ↦ fB k ω) (stB ω) n)
  have hjoint : HasLaw jointFn
      ((((geometricMeasure pA).prod (geometricMeasure pA)).map
          (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2)).prod
        (((geometricMeasure pB).prod (geometricMeasure pB)).map
          (fun sr : ℕ × ℕ ↦ (sr.1 : ℤ) + (sr.2 : ℤ) + 2))) P :=
    ⟨hLA.aemeasurable.prodMk hLB.aemeasurable, by
      have hind_aoi := hindAB.comp (measurable_evalZwGeoAoI n) (measurable_evalZwGeoAoI n)
      rw [hind_aoi.map_prod_eq_prod_map_map hLA.aemeasurable hLB.aemeasurable,
        hLA.map_eq, hLB.map_eq]⟩
  have him := integral_map hjoint.aemeasurable
    (Measurable.of_discrete (f := fun ab : ℤ × ℤ ↦ ((min ab.1 ab.2 : ℤ) : ℝ))).aestronglyMeasurable
  rw [show (fun ω ↦ (geoGeoAoI (fun k ↦ fA k ω) (fun k ↦ fB k ω) (stA ω) (stB ω) n : ℝ)) =
      fun ω ↦ ((min (jointFn ω).1 (jointFn ω).2 : ℤ) : ℝ)
      from funext fun ω ↦ by simp [geoGeoAoI_def, jointFn],
    ← him, hjoint.map_eq, integral_min_mapped_geomProd hpA hpB]

private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {P' : Measure Ω'}
    {proj : Ω → Ω'} (hmp : MeasurePreserving proj P P')
    {f : ∀ i, Ω' → β i} (hf : iIndepFun f P') (hm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (proj ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  rw [show P (⋂ i ∈ S, (fun ω ↦ f i (proj ω)) ⁻¹' sets i) = P' (⋂ i ∈ S, (f i) ⁻¹' sets i) by
      rw [show (⋂ i ∈ S, (fun ω ↦ f i (proj ω)) ⁻¹' sets i) =
          proj ⁻¹' (⋂ i ∈ S, (f i) ⁻¹' sets i) by ext ω; simp]
      exact hmp.measure_preimage
        (Finset.measurableSet_biInter S fun i hi ↦ (hm i) (hsets i hi)).nullMeasurableSet,
    hf.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hmp.measure_preimage ((hm i) (hsets i hi)).nullMeasurableSet]; rfl

private lemma canonicalZWGeoStationary_iIndepFun (p : unitInterval) :
    iIndepFun (fun k (ω : canonicalZWGeoStationaryOmega) ↦ ω.1 k)
      (canonicalZWGeoStationaryMeasure p) :=
  iIndepFun_comp_mp (measurePreserving_fst (μ := canonicalGeoDMeasure p)
      (ν := (geometricMeasure p).prod (geometricMeasure p)))
    (canonicalGeoD_iIndepFun p) measurable_pi_apply

private lemma canonicalZWGeoStationary_hasLaw (p : unitInterval) (k : ℕ) :
    HasLaw (fun ω : canonicalZWGeoStationaryOmega ↦ ω.1 k) (boolBernoulli p)
      (canonicalZWGeoStationaryMeasure p) :=
  (canonicalGeoD_hasLaw p k).comp (measurePreserving_fst (μ := canonicalGeoDMeasure p)
    (ν := (geometricMeasure p).prod (geometricMeasure p))).hasLaw

private lemma integrable_canonicalZWGeoAoI {p : unitInterval} (hp : 0 < (p : ℝ)) :
    Integrable (fun u : canonicalZWGeoStationaryOmega ↦
        (zwGeoAoI (fun k ↦ u.1 k) (canonicalZWGeoStationaryInit u) 0 : ℝ))
      (canonicalZWGeoStationaryMeasure p) := by
  have hL := hasLaw_zwGeoAoI_stationary (coe_pos_ne_zero hp)
    (canonicalZWGeoStationary_iIndepFun p) (canonicalZWGeoStationary_hasLaw p)
    (canonicalZWGeoStationary_isStationary p) 0
  have hcast := TauCeti.Probability.integrable_cast_geometricMeasure (p := p)
  refine (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hL.aemeasurable).mp ?_
  rw [hL.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable]
  convert ((integrable_fst_of_prod hcast).add (integrable_snd_of_prod hcast)).add
    (integrable_const (2 : ℝ)) using 1; ext sr; simp

private lemma indepFun_comp_mp {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {proj : Ω → Ω'} (hmp : MeasurePreserving proj P P') {X : Ω' → α} {Y : Ω' → β}
    (hXY : IndepFun X Y P') (hX : AEMeasurable X P') (hY : AEMeasurable Y P') :
    IndepFun (fun ω ↦ X (proj ω)) (fun ω ↦ Y (proj ω)) P := by
  change IndepFun (X ∘ proj) (Y ∘ proj) P
  have hq := hmp.quasiMeasurePreserving; have hac := hmp.map_eq.absolutelyContinuous
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.comp_quasiMeasurePreserving hq)
    (hY.comp_quasiMeasurePreserving hq)]
  change P.map ((fun u ↦ (X u, Y u)) ∘ proj) = (P.map (X ∘ proj)).prod (P.map (Y ∘ proj))
  rw [← AEMeasurable.map_map_of_aemeasurable ((hX.prodMk hY).mono_ac hac) hmp.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (hX.mono_ac hac) hmp.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (hY.mono_ac hac) hmp.aemeasurable,
    hmp.map_eq, hXY.map_prod_eq_prod_map_map hX hY]

private lemma isStationaryZWGeoInit_comp_mp {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {p : unitInterval} {proj : Ω → Ω'}
    (hmp : MeasurePreserving proj P P') {f : ℕ → Ω' → Bool} {st : Ω' → ℤ × ℤ}
    (hlaw : ∀ k, HasLaw (f k) (boolBernoulli p) P') (hstat : IsStationaryZWGeoInit p f st P') :
    IsStationaryZWGeoInit p (fun k ω ↦ f k (proj ω)) (fun ω ↦ st (proj ω)) P := by
  rcases hstat with ⟨s₀, r₀, hst, hs₀, hr₀, hind_sr, hind_proc⟩
  exact ⟨fun ω ↦ s₀ (proj ω), fun ω ↦ r₀ (proj ω), fun ω ↦ hst (proj ω),
    hs₀.comp hmp.hasLaw, hr₀.comp hmp.hasLaw,
    indepFun_comp_mp hmp hind_sr hs₀.aemeasurable hr₀.aemeasurable,
    indepFun_comp_mp hmp hind_proc (hs₀.aemeasurable.prodMk hr₀.aemeasurable)
      (AEMeasurable.of_eval fun k ↦ (hlaw k).aemeasurable)⟩

/-- Stationary expected `Geo-Geo` AoI on `geoGeoStationaryMeasure pA pB` at any slot `n : ℕ`. -/
theorem geoGeoStationary_aoi_eq_at_slot {pA pB : unitInterval}
    (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) (n : ℕ) :
    ∫ ω, (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
        (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) n : ℝ)
      ∂geoGeoStationaryMeasure pA pB =
      2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
        3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
        2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
        ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 := by
  let QA := canonicalZWGeoStationaryMeasure pA; let QB := canonicalZWGeoStationaryMeasure pB
  have hm_f : ∀ k : ℕ, Measurable (fun u : canonicalZWGeoStationaryOmega ↦ u.1 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hfs : IndepFun (Prod.fst : canonicalZWGeoStationaryOmega × _ → _) Prod.snd (QA.prod QB) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  have hmInit : Measurable canonicalZWGeoStationaryInit :=
    (Measurable.of_discrete (f := fun sr : ℕ × ℕ ↦
      (-(sr.1 : ℤ) - (sr.2 : ℤ) - 1, -(sr.1 : ℤ)))).comp measurable_snd
  rw [geoGeoStationaryMeasure_def]
  exact geoGeo_stationary_aoi_eq hpA hpB
    (iIndepFun_comp_mp measurePreserving_fst (canonicalZWGeoStationary_iIndepFun pA) hm_f)
    (fun k ↦ (canonicalZWGeoStationary_hasLaw pA k).comp measurePreserving_fst.hasLaw)
    (isStationaryZWGeoInit_comp_mp measurePreserving_fst (canonicalZWGeoStationary_hasLaw pA)
      (canonicalZWGeoStationary_isStationary pA))
    (iIndepFun_comp_mp measurePreserving_snd (canonicalZWGeoStationary_iIndepFun pB) hm_f)
    (fun k ↦ (canonicalZWGeoStationary_hasLaw pB k).comp measurePreserving_snd.hasLaw)
    (isStationaryZWGeoInit_comp_mp measurePreserving_snd (canonicalZWGeoStationary_hasLaw pB)
      (canonicalZWGeoStationary_isStationary pB))
    (hfs.comp (measurable_fst.prodMk hmInit) (measurable_fst.prodMk hmInit)) n

/-- Closed-form stationary average AoI of the discrete-time `Geo-Geo` system. -/
theorem geoGeoAvgAoI_eq {pA pB : unitInterval} (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) :
    geoGeoAvgAoI pA pB =
      2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
        3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
        2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
        ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 := by
  rw [geoGeoAvgAoI_def]; exact geoGeoStationary_aoi_eq_at_slot hpA hpB 0

/-- Stationary expectation identity relating `Geo-Geo` average AoI and average AoSI. -/
theorem geoGeoAvgAoI_add_geoGeoAvgAoSI_eq {pA pB : unitInterval}
    (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) :
    geoGeoAvgAoI pA pB + geoGeoAvgAoSI pA pB = 2 / (pA : ℝ) + 2 / (pB : ℝ) := by
  let QA := canonicalZWGeoStationaryMeasure pA; let QB := canonicalZWGeoStationaryMeasure pB
  let zw := fun (p : canonicalZWGeoStationaryOmega) ↦
    zwGeoAoI (fun k ↦ p.1 k) (canonicalZWGeoStationaryInit p) 0
  let gA : canonicalZWGeoStationaryOmega × canonicalZWGeoStationaryOmega → ℝ := fun ω ↦ (zw ω.1 : ℝ)
  let gB : canonicalZWGeoStationaryOmega × canonicalZWGeoStationaryOmega → ℝ := fun ω ↦ (zw ω.2 : ℝ)
  have hintA := integrable_fst_of_prod (ν := QB) (integrable_canonicalZWGeoAoI hpA)
  have hintB := integrable_snd_of_prod (μ := QA) (integrable_canonicalZWGeoAoI hpB)
  have hmU : Measurable zw := (measurable_evalZwGeoAoI 0).comp (measurable_fst.prodMk
    ((Measurable.of_discrete (f := fun sr : ℕ × ℕ ↦
      (-(sr.1 : ℤ) - (sr.2 : ℤ) - 1, -(sr.1 : ℤ)))).comp measurable_snd))
  have hint_min : Integrable (fun ω ↦ (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
      (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ))
      (QA.prod QB) := by
    refine (hintA.abs.add hintB.abs).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hm : AEStronglyMeasurable (fun ω : canonicalZWGeoStationaryOmega × _ ↦
          ((min (zw ω.1) (zw ω.2) : ℤ) : ℝ)) (QA.prod QB) :=
        ((Measurable.of_discrete (f := fun ab : ℤ × ℤ ↦ ((min ab.1 ab.2 : ℤ) : ℝ))).comp
          ((hmU.comp measurable_fst).prodMk (hmU.comp measurable_snd))).aestronglyMeasurable
      simpa only [geoGeoAoI_def, zw] using hm
    · dsimp only [Pi.add_apply]; rw [geoGeoAoI_def, Int.cast_min, Real.norm_eq_abs]
      exact abs_min_le_add_abs _ _
  have hsum_fn : (fun ω : canonicalZWGeoStationaryOmega × canonicalZWGeoStationaryOmega ↦
        (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
            (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ) +
          (geoGeoAoSI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
            (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)) =
      fun ω ↦ gA ω + gB ω := funext fun ω ↦ by
    dsimp only [gA, gB, zw]; rw [← Int.cast_add, geoGeoAoI_add_geoGeoAoSI, Int.cast_add]
  have hint_max : Integrable (fun ω ↦ (geoGeoAoSI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
      (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ))
      (QA.prod QB) := by
    rw [show (fun ω ↦ (geoGeoAoSI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
          (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)) =
        fun ω ↦ gA ω + gB ω - (geoGeoAoI (fun k ↦ ω.1.1 k) (fun k ↦ ω.2.1 k)
          (canonicalZWGeoStationaryInit ω.1) (canonicalZWGeoStationaryInit ω.2) 0 : ℝ)
      from funext fun ω ↦ eq_sub_of_add_eq' (congrFun hsum_fn ω)]
    exact (hintA.add hintB).sub hint_min
  have hi : ∀ (p : unitInterval) (hp : 0 < (p : ℝ)),
      ∫ u, (zw u : ℝ) ∂canonicalZWGeoStationaryMeasure p = 2 / (p : ℝ) := fun p hp ↦
    zwGeo_stationary_aoi_eq hp (canonicalZWGeoStationary_iIndepFun p)
      (canonicalZWGeoStationary_hasLaw p) (canonicalZWGeoStationary_isStationary p) 0
  have hiA : ∫ ω, gA ω ∂(QA.prod QB) = 2 / (pA : ℝ) := by
    have hm := integral_prod_mul (μ := QA) (ν := QB) (fun u ↦ (zw u : ℝ)) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at hm
    change ∫ ω, gA ω ∂(QA.prod QB) = _; rw [hm]; exact hi pA hpA
  have hiB : ∫ ω, gB ω ∂(QA.prod QB) = 2 / (pB : ℝ) := by
    have hm := integral_prod_mul (μ := QA) (ν := QB) (fun _ ↦ (1 : ℝ)) (fun u ↦ (zw u : ℝ))
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hm
    change ∫ ω, gB ω ∂(QA.prod QB) = _; rw [hm]; exact hi pB hpB
  rw [geoGeoAvgAoI_def, geoGeoAvgAoSI_def, geoGeoStationaryMeasure_def,
    ← integral_add hint_min hint_max, hsum_fn, integral_add hintA hintB, hiA, hiB]

/-- Closed-form stationary average Age of the Stalest Information (AoSI) of `Geo-Geo`. -/
theorem geoGeoAvgAoSI_eq {pA pB : unitInterval} (hpA : 0 < (pA : ℝ)) (hpB : 0 < (pB : ℝ)) :
    geoGeoAvgAoSI pA pB =
      2 / (pA : ℝ) + 2 / (pB : ℝ) -
        2 * ((pA : ℝ) ^ 2 + (pB : ℝ) ^ 2 + 3 * (pA : ℝ) * (pB : ℝ) -
          3 * (pA : ℝ) ^ 2 * (pB : ℝ) - 3 * (pA : ℝ) * (pB : ℝ) ^ 2 +
          2 * (pA : ℝ) ^ 2 * (pB : ℝ) ^ 2) /
          ((pA : ℝ) + (pB : ℝ) - (pA : ℝ) * (pB : ℝ)) ^ 3 := by
  linarith [geoGeoAvgAoI_add_geoGeoAvgAoSI_eq hpA hpB, geoGeoAvgAoI_eq hpA hpB]

/-- Infinitesimal-slot scaling limit showing `(1 / δ) * geoGeoAvgAoI (μA / δ) (μB / δ)`
converges to `mmAvgAoI μA μB` as `δ → ∞`. -/
theorem tendsto_geoGeoAvgAoI_mmAvgAoI {μA μB : ℝ} (hA : 0 < μA) (hB : 0 < μB) :
    Tendsto (fun δ : ℝ ↦ (1 / δ) * geoGeoAvgAoI (unitOfScaled μA δ) (unitOfScaled μB δ))
      atTop (nhds (mmAvgAoI μA μB)) := by
  rw [mmAvgAoI_eq hA hB]
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun δ : ℝ ↦
      2 * (μA ^ 2 + μB ^ 2 + 3 * μA * μB - (3 * μA ^ 2 * μB + 3 * μA * μB ^ 2) * δ⁻¹ +
        (2 * μA ^ 2 * μB ^ 2) * (δ⁻¹) ^ 2)) atTop
      (nhds (2 * (μA ^ 2 + 3 * μA * μB + μB ^ 2))) := by
    convert (((tendsto_const_nhds (x := μA ^ 2 + μB ^ 2 + 3 * μA * μB).sub
      (hinv.const_mul (3 * μA ^ 2 * μB + 3 * μA * μB ^ 2))).add
      ((hinv.pow 2).const_mul (2 * μA ^ 2 * μB ^ 2))).const_mul 2) using 2; ring
  have hden :
      Tendsto (fun δ : ℝ ↦ (μA + μB - (μA * μB) * δ⁻¹) ^ 3) atTop (nhds ((μA + μB) ^ 3)) := by
    convert (tendsto_const_nhds (x := μA + μB).sub (hinv.const_mul (μA * μB))).pow 3 using 2; ring
  refine (Tendsto.div hnum hden (pow_ne_zero 3 (add_pos hA hB).ne')).congr' ?_
  filter_upwards [eventually_ge_atTop (max μA μB + 1)] with δ hδ
  have hAδ : μA ≤ δ := by linarith [le_max_left μA μB]
  have hBδ : μB ≤ δ := by linarith [le_max_right μA μB]
  have hδpos : 0 < δ := lt_of_lt_of_le hA hAδ
  rw [geoGeoAvgAoI_eq (by rw [coe_unitOfScaled_of_le hA.le hAδ]; exact div_pos hA hδpos)
      (by rw [coe_unitOfScaled_of_le hB.le hBδ]; exact div_pos hB hδpos),
    coe_unitOfScaled_of_le hA.le hAδ, coe_unitOfScaled_of_le hB.le hBδ]
  have hsub_ne : μA + μB - μA * μB * δ⁻¹ ≠ 0 := by
    have := mul_le_of_le_one_right hA.le ((div_le_one hδpos).mpr hBδ)
    linarith [show μA * μB * δ⁻¹ = μA * (μB / δ) by ring]
  have hden_δ_ne : μA / δ + μB / δ - μA / δ * (μB / δ) ≠ 0 := by
    rw [show μA / δ + μB / δ - μA / δ * (μB / δ) = (μA + μB - μA * μB * δ⁻¹) / δ by
      field_simp [hδpos.ne']]
    exact div_ne_zero hsub_ne hδpos.ne'
  dsimp only [Pi.div_apply]; field_simp [hδpos.ne', hsub_ne, hden_δ_ne]; ring

/-! ### 4. Rate-Parametrized `Geo-D` Expressions and Scaling Limit to `M-D` (Theorem 2) -/

/-- Real rate-parametrized `Geo-D` average AoI expression with Sensor A per-slot rate `p`
and real period `T`, using `Real.rpow` for `(1 - p) ^ T` and `(1 - p) ^ (2 * T)`. -/
noncomputable def geoDAoIRateExpr (p T : ℝ) : ℝ :=
  2 / p + ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)) +
    ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T))

lemma geoDAoIRateExpr_def (p T : ℝ) :
    geoDAoIRateExpr p T =
      2 / p + ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)) +
        ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T)) := rfl

/-- At integer period `T : ℕ`, `geoDAoIRateExpr p (T : ℝ)` agrees with natural-number powers. -/
theorem geoDAoIRateExpr_natCast (p : ℝ) (T : ℕ) :
    geoDAoIRateExpr p (T : ℝ) =
      2 / p + ((1 - p) ^ T / p) * (-1 + 2 / (T : ℝ) - 3 / (p * (T : ℝ))) +
        ((1 - p) ^ (2 * T) / p) * (2 - 2 / (T : ℝ) + 3 / (p * (T : ℝ))) := by
  rw [geoDAoIRateExpr_def, Real.rpow_natCast,
    show (2 : ℝ) * (T : ℝ) = ((2 * T : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Real rate-parametrized `Geo-D` stated average PAoI expression. -/
noncomputable def geoDStatedPAoIRateExpr (p T : ℝ) : ℝ :=
  (2 * T + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * (T - 1)) +
      (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - T * p / 2 + T ^ 2 * p)) /
    ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * (T - 1) * p + T * p)

lemma geoDStatedPAoIRateExpr_def (p T : ℝ) :
    geoDStatedPAoIRateExpr p T =
      (2 * T + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * (T - 1)) +
          (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - T * p / 2 + T ^ 2 * p)) /
        ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * (T - 1) * p + T * p) := rfl

private lemma rpow_sub_one_natCast {p : ℝ} {T : ℕ} (hT : 1 ≤ T) :
    (1 - p) ^ ((T : ℝ) - 1) = (1 - p) ^ (T - 1) ∧
      (1 - p) ^ (2 * (T : ℝ) - 1) = (1 - p) ^ (2 * T - 1) := by
  rw [show (T : ℝ) - 1 = ((T - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hT]; simp,
    show 2 * (T : ℝ) - 1 = ((2 * T - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * T)]; push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]; exact ⟨rfl, rfl⟩

/-- At positive integer period `T ≥ 1`, `geoDStatedPAoIRateExpr p (T : ℝ)` agrees with
natural-number powers `(1 - p) ^ (2 * T - 1)` and `(1 - p) ^ (T - 1)`. -/
theorem geoDStatedPAoIRateExpr_natCast (p : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    geoDStatedPAoIRateExpr p (T : ℝ) =
      (2 * (T : ℝ) + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * ((T : ℝ) - 1)) +
          (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - (T : ℝ) * p / 2 + (T : ℝ) ^ 2 * p)) /
        ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * ((T : ℝ) - 1) * p + (T : ℝ) * p) := by
  rw [geoDStatedPAoIRateExpr_def, (rpow_sub_one_natCast hT).1, (rpow_sub_one_natCast hT).2]

/-- Exact simultaneous-arrival-repaired rate-parametrized `Geo-D` average PAoI formula. -/
noncomputable def geoDExactPAoIRateExpr (p T : ℝ) : ℝ :=
  (2 * T + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * (T - 1)) +
      (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - T * p / 2 + T ^ 2 * p) -
      (T - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + T * p)) /
    ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * (T - 1) * p + T * p -
      (T - 1) * p ^ 2 * (1 - p) ^ (T - 1))

lemma geoDExactPAoIRateExpr_def (p T : ℝ) :
    geoDExactPAoIRateExpr p T =
      (2 * T + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * (T - 1)) +
          (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - T * p / 2 + T ^ 2 * p) -
          (T - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + T * p)) /
        ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * (T - 1) * p + T * p -
          (T - 1) * p ^ 2 * (1 - p) ^ (T - 1)) := rfl

/-- At positive integer period `T ≥ 1`, `geoDExactPAoIRateExpr p (T : ℝ)` uses `Nat` powers. -/
theorem geoDExactPAoIRateExpr_natCast (p : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    geoDExactPAoIRateExpr p (T : ℝ) =
      (2 * (T : ℝ) + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * ((T : ℝ) - 1)) +
          (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - (T : ℝ) * p / 2 + (T : ℝ) ^ 2 * p) -
          ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p)) /
        ((1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * ((T : ℝ) - 1) * p + (T : ℝ) * p -
          ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1)) := by
  rw [geoDExactPAoIRateExpr_def, (rpow_sub_one_natCast hT).1, (rpow_sub_one_natCast hT).2,
    Real.rpow_natCast]

private lemma tendsto_one_sub_div_rpow (lam c b : ℝ) :
    Tendsto (fun δ : ℝ ↦ (1 - lam / δ) ^ (c * δ + b)) atTop (nhds (Real.exp (-(lam * c)))) := by
  have hprod : Tendsto (fun δ : ℝ ↦ Real.log (1 + (-lam) / δ) * (c * δ + b))
      atTop (nhds (-(lam * c))) := by
    have hm := (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b) :
      Tendsto (fun δ : ℝ ↦ c + b * δ⁻¹) atTop (nhds c)).mul
      (Real.tendsto_mul_log_one_add_div_atTop (-lam))
    rw [show c * (-lam) = -(lam * c) by ring] at hm
    refine hm.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
                         field_simp [hδ.ne'])
  refine (Real.continuous_exp.continuousAt.tendsto.comp hprod).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 |lam| + 1)] with δ hδ
  have hδpos : 0 < δ := by linarith [le_max_left (0 : ℝ) |lam|]
  have hbase : 0 < 1 - lam / δ := sub_pos.mpr ((div_lt_one hδpos).mpr
    (lt_of_le_of_lt (le_abs_self lam) (by linarith [le_max_right (0 : ℝ) |lam|])))
  simp only [Function.comp_apply]
  rw [show 1 + (-lam) / δ = 1 - lam / δ by ring, ← Real.rpow_def_of_pos hbase]

private lemma tendsto_q_rpow (lam TM : ℝ) :
    Tendsto (fun δ : ℝ ↦ (1 - lam / δ) ^ (δ * TM)) atTop (nhds (Real.exp (-(lam * TM)))) ∧
    Tendsto (fun δ : ℝ ↦ (1 - lam / δ) ^ (δ * TM - 1)) atTop (nhds (Real.exp (-(lam * TM)))) :=
  ⟨by simpa [mul_comm TM, add_zero] using tendsto_one_sub_div_rpow lam TM 0,
    (tendsto_one_sub_div_rpow lam TM (-1)).congr fun δ ↦ by
      rw [show TM * δ + -1 = δ * TM - 1 by ring]⟩

private lemma tendsto_two_mul_q_rpow (lam TM : ℝ) :
    Tendsto (fun δ : ℝ ↦ (1 - lam / δ) ^ (2 * (δ * TM))) atTop
        (nhds (Real.exp (-(2 * lam * TM)))) ∧
      Tendsto (fun δ : ℝ ↦ (1 - lam / δ) ^ (2 * (δ * TM) - 1)) atTop
        (nhds (Real.exp (-(2 * lam * TM)))) := by
  have h := tendsto_q_rpow lam (2 * TM)
  rw [show lam * (2 * TM) = 2 * lam * TM by ring] at h
  exact ⟨h.1.congr fun δ ↦ by rw [show δ * (2 * TM) = 2 * (δ * TM) by ring],
    h.2.congr fun δ ↦ by rw [show δ * (2 * TM) = 2 * (δ * TM) by ring]⟩

/-- Infinitesimal-slot scaling limit of the `Geo-D` AoI rate expression:
`(1 / δ) * geoDAoIRateExpr (lam / δ) (δ * TM) → mdAvgAoI lam TM` as `δ → ∞`. -/
theorem tendsto_geoDAoIRateExpr_mdAvgAoI {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    Tendsto (fun δ : ℝ ↦ (1 / δ) * geoDAoIRateExpr (lam / δ) (δ * TM))
      atTop (nhds (mdAvgAoI lam TM)) := by
  rw [mdAvgAoI_eq_exp_neg hlam hTM]
  have hq1 := (tendsto_q_rpow lam TM).1; have hq2 := (tendsto_two_mul_q_rpow lam TM).1
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have ht1 : Tendsto (fun δ : ℝ ↦ ((1 - lam / δ) ^ (δ * TM) / lam) *
      (-1 + 2 * TM⁻¹ * δ⁻¹ - 3 / (lam * TM))) atTop
      (nhds (-(1 + 3 / (lam * TM)) * Real.exp (-(lam * TM)) / lam)) := by
    convert ((hq1.div_const lam).mul (((tendsto_const_nhds (x := (-1 : ℝ))).add
      (hinv.const_mul (2 * TM⁻¹))).sub (tendsto_const_nhds (x := 3 / (lam * TM))))) using 2; ring
  have ht2 : Tendsto (fun δ : ℝ ↦ ((1 - lam / δ) ^ (2 * (δ * TM)) / lam) *
      (2 - 2 * TM⁻¹ * δ⁻¹ + 3 / (lam * TM))) atTop
      (nhds ((2 + 3 / (lam * TM)) * Real.exp (-(2 * lam * TM)) / lam)) := by
    convert ((hq2.div_const lam).mul (((tendsto_const_nhds (x := (2 : ℝ))).sub
      (hinv.const_mul (2 * TM⁻¹))).add (tendsto_const_nhds (x := 3 / (lam * TM))))) using 2; ring
  refine ((by convert ((tendsto_const_nhds (x := 2 / lam)).add ht1).add ht2 using 2; ring :
    Tendsto (fun δ : ℝ ↦ 2 / lam +
      ((1 - lam / δ) ^ (δ * TM) / lam) * (-1 + 2 * TM⁻¹ * δ⁻¹ - 3 / (lam * TM)) +
      ((1 - lam / δ) ^ (2 * (δ * TM)) / lam) * (2 - 2 * TM⁻¹ * δ⁻¹ + 3 / (lam * TM))) atTop
      (nhds (2 / lam - (1 + 3 / (lam * TM)) * Real.exp (-(lam * TM)) / lam +
        (2 + 3 / (lam * TM)) * Real.exp (-(2 * lam * TM)) / lam)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  rw [geoDAoIRateExpr_def]; field_simp [hδ.ne', hlam.ne', hTM.ne']

private noncomputable def geoDPAoINumScaled (lam TM δ : ℝ) : ℝ :=
  2 * TM + (1 - lam / δ) ^ (2 * (δ * TM) - 1) * (2 / lam - (lam / 2 * δ⁻¹ - 2) * (TM - δ⁻¹)) +
    (1 - lam / δ) ^ (δ * TM - 1) *
      (2 * δ⁻¹ - 2 / lam - lam / 2 * (δ⁻¹) ^ 2 - TM * lam / 2 * δ⁻¹ + TM ^ 2 * lam)

private noncomputable def geoDPAoIDenScaled (lam TM δ : ℝ) : ℝ :=
  (1 - lam / δ) ^ (2 * (δ * TM) - 1) +
    (1 - lam / δ) ^ (δ * TM - 1) * (lam * TM - lam * δ⁻¹) + lam * TM

private lemma tendsto_geoDPAoI_scaled_parts {lam TM : ℝ} (hlam : 0 < lam) :
    Tendsto (geoDPAoINumScaled lam TM) atTop
      (nhds ((2 * lam * TM + ((lam * TM) ^ 2 - 2) * Real.exp (-(lam * TM)) +
        (2 * lam * TM + 2) * Real.exp (-(2 * lam * TM))) / lam)) ∧
    Tendsto (geoDPAoIDenScaled lam TM) atTop
      (nhds (Real.exp (-(2 * lam * TM)) + lam * TM * Real.exp (-(lam * TM)) + lam * TM)) := by
  have hq1 := (tendsto_q_rpow lam TM).2; have hq2 := (tendsto_two_mul_q_rpow lam TM).2
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hp2 : Tendsto (fun δ : ℝ ↦ 2 / lam - (lam / 2 * δ⁻¹ - 2) * (TM - δ⁻¹))
      atTop (nhds (2 / lam + 2 * TM)) := by
    convert (tendsto_const_nhds (x := 2 / lam)).sub
      (((hinv.const_mul (lam / 2)).sub (tendsto_const_nhds (x := (2 : ℝ)))).mul
        ((tendsto_const_nhds (x := TM)).sub hinv)) using 2; ring
  have hp1 : Tendsto (fun δ : ℝ ↦
      2 * δ⁻¹ - 2 / lam - lam / 2 * (δ⁻¹) ^ 2 - TM * lam / 2 * δ⁻¹ + TM ^ 2 * lam)
      atTop (nhds (TM ^ 2 * lam - 2 / lam)) := by
    convert ((((hinv.const_mul 2).sub (tendsto_const_nhds (x := 2 / lam))).sub
      ((hinv.pow 2).const_mul (lam / 2))).sub (hinv.const_mul (TM * lam / 2))).add
      (tendsto_const_nhds (x := TM ^ 2 * lam)) using 2; ring
  refine ⟨?_, ?_⟩
  · rw [← show 2 * TM + Real.exp (-(2 * lam * TM)) * (2 / lam + 2 * TM) +
        Real.exp (-(lam * TM)) * (TM ^ 2 * lam - 2 / lam) =
        (2 * lam * TM + ((lam * TM) ^ 2 - 2) * Real.exp (-(lam * TM)) +
          (2 * lam * TM + 2) * Real.exp (-(2 * lam * TM))) / lam by
        have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp; ring]
    exact ((tendsto_const_nhds (x := 2 * TM)).add (hq2.mul hp2)).add (hq1.mul hp1)
  · rw [← show Real.exp (-(2 * lam * TM)) + Real.exp (-(lam * TM)) * (lam * TM - lam * 0) +
        lam * TM = Real.exp (-(2 * lam * TM)) + lam * TM * Real.exp (-(lam * TM)) + lam * TM
        by ring]
    exact (hq2.add (hq1.mul ((tendsto_const_nhds (x := lam * TM)).sub
      (hinv.const_mul lam)))).add (tendsto_const_nhds (x := lam * TM))

/-- Infinitesimal-slot scaling limit of the stated `Geo-D` PAoI rate expression:
`(1 / δ) * geoDStatedPAoIRateExpr (lam / δ) (δ * TM) → mdAvgPAoI lam TM` as `δ → ∞`. -/
theorem tendsto_geoDStatedPAoIRateExpr_mdAvgPAoI {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    Tendsto (fun δ : ℝ ↦ (1 / δ) * geoDStatedPAoIRateExpr (lam / δ) (δ * TM))
      atTop (nhds (mdAvgPAoI lam TM)) := by
  rw [mdAvgPAoI_def, mdPeriodPeakSum_eq hlam hTM, mdPeriodValidCount_eq hlam hTM]
  obtain ⟨hnum, hden⟩ := tendsto_geoDPAoI_scaled_parts (TM := TM) hlam
  refine (Tendsto.div hnum hden (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  rw [geoDStatedPAoIRateExpr_def]; dsimp only [Pi.div_apply, geoDPAoINumScaled, geoDPAoIDenScaled]
  field_simp [hδ.ne', hlam.ne']

/-- Infinitesimal-slot scaling limit of the exact repaired `Geo-D` PAoI rate expression:
`(1 / δ) * geoDExactPAoIRateExpr (lam / δ) (δ * TM) → mdAvgPAoI lam TM` as `δ → ∞`. -/
theorem tendsto_geoDExactPAoIRateExpr_mdAvgPAoI {lam TM : ℝ} (hlam : 0 < lam) (hTM : 0 < TM) :
    Tendsto (fun δ : ℝ ↦ (1 / δ) * geoDExactPAoIRateExpr (lam / δ) (δ * TM))
      atTop (nhds (mdAvgPAoI lam TM)) := by
  rw [mdAvgPAoI_def, mdPeriodPeakSum_eq hlam hTM, mdPeriodValidCount_eq hlam hTM]
  obtain ⟨hnumS, hdenS⟩ := tendsto_geoDPAoI_scaled_parts (TM := TM) hlam
  obtain ⟨hq0, hq1⟩ := tendsto_q_rpow lam TM
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have htieN : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ((lam * TM - lam * δ⁻¹) *
      (1 - lam / δ) ^ (δ * TM - 1) * ((1 - (1 - lam / δ) ^ (δ * TM)) / 2 + lam * TM)))
      atTop (nhds 0) := by
    simpa using hinv.mul ((((tendsto_const_nhds (x := lam * TM)).sub (hinv.const_mul lam)).mul
      hq1).mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub hq0).div_const 2).add
        (tendsto_const_nhds (x := lam * TM))))
  have htieD : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ((lam * TM - lam * δ⁻¹) * lam *
      (1 - lam / δ) ^ (δ * TM - 1))) atTop (nhds 0) := by
    simpa using hinv.mul
      ((((tendsto_const_nhds (x := lam * TM)).sub (hinv.const_mul lam)).mul_const lam).mul hq1)
  refine (Tendsto.div (by simpa using hnumS.sub htieN) (by simpa using hdenS.sub htieD)
    (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  rw [geoDExactPAoIRateExpr_def]; dsimp only [Pi.div_apply, geoDPAoINumScaled, geoDPAoIDenScaled]
  field_simp [hδ.ne', hlam.ne']

end Papers.arxiv_2412_08277
