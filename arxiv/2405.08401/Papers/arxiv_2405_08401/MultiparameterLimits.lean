module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_08401.Kinematics
public import Papers.arxiv_2405_08401.FubiniDecomposition
public import Papers.arxiv_2405_08401.SubstitutionCalculus
public import Papers.arxiv_2405_08401.PushforwardLimits

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic

/-!
# Multiparameter Regularized Pushforward Limits (`MultiparameterLimits`)

Formalization of the multiparameter $\boldsymbol{\varepsilon} \to \boldsymbol{0}^+$ regularized
pushforward limits (Eqs. (25)–(27)) and their single-parameter diagonal specializations for
F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global
Optimization of a Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical / Electronical
Failures in Automated Driving"*, `arXiv:2405.08401v1`.

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Ordered multiparameter filters**: `epsFilter2`, `epsFilter2_def`, `epsFilter3`,
  `epsFilter3_def`.
* **Region $\mathbf{C}$ limits**: `epsIntegralCMulti`, `epsIntegralCMulti_def`,
  `tendsto_epsIntegralCMulti`, `tendsto_epsIntegralCMulti_eq_penaltyC`, `epsIntegralC`,
  `epsIntegralC_def`, `tendsto_eps_integral_C`.
* **Region $\mathbf{B}$ limits**: `epsIntegralBPlayMulti`, `epsIntegralBPlayMulti_def`,
  `tendsto_epsIntegralBPlayMulti`, `epsIntegralBPlaySplitMulti`, `epsIntegralBPlaySplitMulti_def`,
  `tendsto_epsIntegralBPlaySplitMulti`, `epsIntegralBStopMulti`, `epsIntegralBStopMulti_def`,
  `tendsto_epsIntegralBStopMulti`, `tendsto_epsIntegralBMulti`, `epsIntegralBBandMulti`,
  `tendsto_epsIntegralBBandMulti`, `tendsto_epsIntegralBThreeZone_eq_quadApprox`,
  `epsIntegralBPlay`, `epsIntegralBPlay_def`, `tendsto_eps_integral_BPlay`, `epsIntegralBStop`,
  `epsIntegralBStop_def`, `tendsto_eps_integral_BStop`, `tendsto_eps_integral_B`.

## Source correspondence

* Section IV, Eqs. (25)–(27) (`\label{eq:area-p-b-tau}`, and limit
  identity $\langle P \rangle - \langle P \rangle^{\mathbf{A}} = \lim_{\boldsymbol{\varepsilon} \to
  \boldsymbol{0}} (\langle P \rangle^{\mathbf{B}}_{\boldsymbol{\varepsilon}} + \langle P
  \rangle^{\mathbf{C}}_{\boldsymbol{\varepsilon}})$ under $\varepsilon_1 \ge \varepsilon_2$ and
  $\varepsilon_3 \ge \varepsilon_4$): `epsFilter2`, `epsFilter3`, `epsIntegralCMulti`,
  `tendsto_epsIntegralCMulti`, `tendsto_epsIntegralCMulti_eq_penaltyC`, `epsIntegralBPlayMulti`,
  `tendsto_epsIntegralBPlayMulti`, `epsIntegralBPlaySplitMulti`,
  `tendsto_epsIntegralBPlaySplitMulti`, `epsIntegralBStopMulti`, `tendsto_epsIntegralBStopMulti`,
  `tendsto_epsIntegralBMulti`, `epsIntegralBBandMulti`, `tendsto_epsIntegralBBandMulti`,
  `tendsto_epsIntegralBThreeZone_eq_quadApprox`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Ordered Multiparameter Filters and Continuous Integral Helpers -/

/-- Two-parameter filter `(ε₁, ε₂) → (0⁺, 0⁺)` restricted to the ordered cone `0 < ε₂ ≤ ε₁`
matching `ε₁ ≥ ε₂` and `ε₃ ≥ ε₄` in Eqs. (25)–(27). -/
def epsFilter2 : Filter (ℝ × ℝ) :=
  𝓝[({p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1})] (0, 0)

/-- Three-parameter filter `(ε₁, ε₂, ε₃) → (0⁺, 0⁺, 0⁺)` restricted to the cone
`0 < ε₂ ≤ ε₁ ∧ 0 < ε₃` matching `(ε₁, ε₂, ε₅)` and `(ε₃, ε₄, ε₆)` in Eqs. (25)–(27). -/
def epsFilter3 : Filter (ℝ × ℝ × ℝ) :=
  𝓝[({p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.1 ≤ p.1 ∧ 0 < p.2.2})] (0, 0, 0)

/-- Definitional unfolding of `epsFilter2`. -/
theorem epsFilter2_def :
    epsFilter2 = 𝓝[({p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1})] (0, 0) := rfl

/-- Definitional unfolding of `epsFilter3`. -/
theorem epsFilter3_def :
    epsFilter3 = 𝓝[({p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.1 ≤ p.1 ∧ 0 < p.2.2})] (0, 0, 0) := rfl

private theorem epsFilter2_mem_ball {r : ℝ} (hr : 0 < r) :
    {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 < r} ∈ epsFilter2 := by
  rw [epsFilter2_def, Metric.mem_nhdsWithin_iff]
  refine ⟨r, hr, fun p ⟨hball, hcone⟩ => ?_⟩
  have h1 : |p.1| < r := by
    have hle : dist p.1 0 ≤ dist p (0, 0) := le_max_left _ _
    simpa [Real.dist_eq] using lt_of_le_of_lt hle (Metric.mem_ball.mp hball)
  exact ⟨hcone.1, hcone.2, (abs_lt.mp h1).2⟩

private theorem epsFilter3_mem_ball {δ : ℝ} (hδ : 0 < δ) :
    {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 < δ ∧ 0 < p.2.2 ∧ p.2.2 < δ} ∈ epsFilter3 := by
  rw [epsFilter3_def, Metric.mem_nhdsWithin_iff]
  refine ⟨δ, hδ, fun p ⟨hball, hcone⟩ => ?_⟩
  have h1 : |p.1| < δ := by
    have hle : dist p.1 0 ≤ dist p (0, 0, 0) := le_max_left _ _
    simpa [Real.dist_eq] using lt_of_le_of_lt hle (Metric.mem_ball.mp hball)
  have h3 : |p.2.2| < δ := by
    have hle1 : dist p.2 (0, 0) ≤ dist p (0, 0, 0) := le_max_right _ _
    have hle2 : dist p.2.2 0 ≤ dist p.2 (0, 0) := le_max_right _ _
    simpa [Real.dist_eq] using lt_of_le_of_lt (le_trans hle2 hle1) (Metric.mem_ball.mp hball)
  exact ⟨hcone.1, hcone.2.1, (abs_lt.mp h1).2, hcone.2.2, (abs_lt.mp h3).2⟩

private theorem continuous_double_stoppingTiming {v₀ aNext : ℝ} (hv : 0 ≤ v₀) (ha : aNext < 0) :
    Continuous (fun p : ℝ × ℝ => stoppingTiming v₀ p.2 aNext p.1) := by
  have heq : (fun p : ℝ × ℝ => stoppingTiming v₀ p.2 aNext p.1) = fun p =>
      v₀ * min p.1 (stoppingTime v₀ p.2 aNext) +
        aNext * (max (min p.1 (stoppingTime v₀ p.2 aNext) - p.2) 0) ^ 2 / 2 :=
    funext fun _ => stoppingTiming_eq_min_max hv ha
  rw [heq]; simp only [stoppingTime_def]
  have hmin : Continuous (fun p : ℝ × ℝ => min p.1 (p.2 - v₀ / aNext)) :=
    continuous_fst.min (continuous_snd.sub continuous_const)
  exact (continuous_const.mul hmin).add
    ((continuous_const.mul (((hmin.sub continuous_snd).max continuous_const).pow 2)).div_const 2)

private theorem continuous_integral_diag (F : ℝ → ℝ → ℝ) (a : ℝ)
    (hF : Continuous (Function.uncurry F)) : Continuous (fun t => ∫ τ in a..t, F t τ) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro δ hδ
  let K := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (min a (t₀ - 1)) (max a (t₀ + 1))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := K) hF.continuousOn
  have hM₀0 : 0 ≤ M₀ := le_trans (norm_nonneg _)
    (hM₀ (t₀, a) ⟨⟨by linarith, by linarith⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩)
  have hbase : ContinuousAt (fun x => ∫ τ in a..t₀, F x τ) t₀ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF a t₀).continuousAt
  rw [Metric.continuousAt_iff] at hbase
  obtain ⟨η₁, hη₁, hball₁⟩ := hbase (δ / 2) (half_pos hδ)
  let η₂ := min 1 (δ / (2 * (M₀ + 1)))
  refine ⟨min η₁ η₂, lt_min hη₁ (lt_min zero_lt_one (div_pos hδ (by positivity))), fun {t} ht => ?_⟩
  have ht1 : dist t t₀ < η₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t - t₀| < η₂ := by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
  have ht_le1 : |t - t₀| ≤ 1 := (lt_of_lt_of_le ht2 (min_le_left _ _)).le
  have hF_t : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  have hsplit : (∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ) = ∫ τ in t₀..t, F t τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_t.intervalIntegrable (μ := volume) a t₀) (hF_t.intervalIntegrable (μ := volume) t₀ t)
    linarith
  have htail : |∫ τ in t₀..t, F t τ| ≤ M₀ * |t - t₀| := by
    have hle : ∀ τ ∈ uIoc t₀ t, ‖F t τ‖ ≤ M₀ := fun τ hτ => by
      have hτ' := uIoc_subset_uIcc hτ; rw [abs_le] at ht_le1
      have ht_mem : t ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
      rcases le_total t₀ t with hle' | hle'
      · rw [uIcc_of_le hle'] at hτ'
        exact hM₀ (t, τ) ⟨ht_mem, ⟨le_trans (min_le_right _ _) (by linarith [hτ'.1]),
          le_trans hτ'.2 (le_trans ht_mem.2 (le_max_right _ _))⟩⟩
      · rw [uIcc_comm, uIcc_of_le hle'] at hτ'
        exact hM₀ (t, τ) ⟨ht_mem, ⟨le_trans (min_le_right _ _) (le_trans ht_mem.1 hτ'.1),
          le_trans hτ'.2 (le_trans (by linarith) (le_max_right _ _))⟩⟩
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hne : M₀ + 1 ≠ 0 := by positivity
  have htail' : |∫ τ in t₀..t, F t τ| < δ / 2 := calc
    |∫ τ in t₀..t, F t τ| ≤ M₀ * |t - t₀| := htail
    _ ≤ (M₀ + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M₀ + 1) * (δ / (2 * (M₀ + 1))) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le ht2 (min_le_right _ _)) (by positivity)
    _ = δ / 2 := by field_simp
  have h1 := hball₁ ht1; rw [Real.dist_eq] at h1 ⊢
  calc |(∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t₀ τ)|
      = |((∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ)) +
          ((∫ τ in a..t₀, F t τ) - (∫ τ in a..t₀, F t₀ τ))| := by ring_nf
    _ ≤ |(∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ)| +
          |(∫ τ in a..t₀, F t τ) - (∫ τ in a..t₀, F t₀ τ)| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hsplit ▸ htail') h1
    _ = δ := add_halves δ

private theorem tendsto_triangle_double_integral_multi (F : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hF : Continuous (Function.uncurry F)) :
    Tendsto (fun p : ℝ × ℝ => ∫ t in (a + p.1)..b, ∫ τ in a..(t - p.2), F t τ)
      epsFilter2 (𝓝 (∫ t in a..b, ∫ τ in a..t, F t τ)) := by
  have hH_cont : Continuous (fun t => ∫ τ in a..t, F t τ) := continuous_integral_diag F a hF
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc a b))
    |>.exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (a, a) ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hab.le⟩⟩)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hC : 0 < 2 * M * (b - a) + 1 := by nlinarith [sub_pos.mpr hab]
  set r := min (b - a) (δ / (2 * M * (b - a) + 1))
  have hr : 0 < r := lt_min (sub_pos.mpr hab) (div_pos hδ hC)
  filter_upwards [epsFilter2_mem_ball hr] with p hp
  rcases hp with ⟨hε2_pos, hε2_le, hε1_lt⟩
  have hε1_pos : 0 < p.1 := lt_of_lt_of_le hε2_pos hε2_le
  have hab_ε1 : a + p.1 ≤ b := by linarith [lt_of_lt_of_le hε1_lt (min_le_left _ _)]
  have hF_t : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_const.prodMk continuous_id)
  have hint1 : IntervalIntegrable (fun t => ∫ τ in a..(t - p.2), F t τ) volume (a + p.1) b := by
    have hF' : Continuous (Function.uncurry fun t s => F t (s - p.2)) :=
      hF.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    have heq : (fun t => ∫ τ in a..(t - p.2), F t τ) =
        fun t => ∫ s in (a + p.2)..t, F t (s - p.2) :=
      funext fun t => by
        have hcomp :=
          intervalIntegral.integral_comp_sub_right (f := F t) p.2 (a := a + p.2) (b := t)
        rw [add_sub_cancel_right] at hcomp; exact hcomp.symm
    rw [heq]
    exact (continuous_integral_diag (fun t s => F t (s - p.2)) (a + p.2) hF').intervalIntegrable
      (μ := volume) (a + p.1) b
  have hint2 : IntervalIntegrable (fun t => ∫ τ in a..t, F t τ) volume (a + p.1) b :=
    hH_cont.intervalIntegrable (μ := volume) (a + p.1) b
  have hsplitOuter := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hH_cont.intervalIntegrable (μ := volume) a (a + p.1)) hint2).symm
  have hsubOuter := (intervalIntegral.integral_sub hint1 hint2).symm
  have hboundA : |∫ t in (a + p.1)..b, ((∫ τ in a..(t - p.2), F t τ) - (∫ τ in a..t, F t τ))| ≤
      M * p.2 * (b - a) := by
    have hpt : ∀ t ∈ uIoc (a + p.1) b,
        ‖(∫ τ in a..(t - p.2), F t τ) - (∫ τ in a..t, F t τ)‖ ≤ M * p.2 := fun t ht => by
      rw [uIoc_of_le hab_ε1] at ht
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hF_t t).intervalIntegrable (μ := volume) a (t - p.2))
        ((hF_t t).intervalIntegrable (μ := volume) (t - p.2) t)
      rw [Real.norm_eq_abs, show (∫ τ in a..(t - p.2), F t τ) - (∫ τ in a..t, F t τ) =
          -(∫ τ in (t - p.2)..t, F t τ) by linarith, abs_neg]
      have hle : ∀ τ ∈ uIoc (t - p.2) t, ‖F t τ‖ ≤ M := fun τ hτ => by
        rw [uIoc_of_le (sub_le_self t hε2_pos.le)] at hτ
        exact hM (t, τ) ⟨⟨by linarith [ht.1], ht.2⟩,
          ⟨by linarith [ht.1, hτ.1, hε2_le], le_trans hτ.2 ht.2⟩⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rwa [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hε2_pos] at hnorm
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab_ε1)] at hnorm
    exact le_trans hnorm (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hε2_pos.le))
  have hboundB : |∫ t in a..(a + p.1), ∫ τ in a..t, F t τ| ≤ M * (b - a) * p.1 := by
    have hpt : ∀ t ∈ uIoc a (a + p.1), ‖∫ τ in a..t, F t τ‖ ≤ M * (b - a) := fun t ht => by
      rw [uIoc_of_le (le_add_of_nonneg_right hε1_pos.le)] at ht
      have hle : ∀ τ ∈ uIoc a t, ‖F t τ‖ ≤ M := fun τ hτ => by
        rw [uIoc_of_le ht.1.le] at hτ
        exact hM (t, τ) ⟨⟨ht.1.le, by linarith [ht.2]⟩,
          ⟨hτ.1.le, le_trans hτ.2 (by linarith [ht.2])⟩⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hnorm
      exact le_trans hnorm (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hε1_pos] at hnorm
  rw [Real.dist_eq]
  have hdiffEq : (∫ t in (a + p.1)..b, ∫ τ in a..(t - p.2), F t τ) -
      (∫ t in a..b, ∫ τ in a..t, F t τ) =
      (∫ t in (a + p.1)..b, ((∫ τ in a..(t - p.2), F t τ) - (∫ τ in a..t, F t τ))) -
      (∫ t in a..(a + p.1), ∫ τ in a..t, F t τ) := by linarith [hsplitOuter, hsubOuter]
  have htri : |(∫ t in (a + p.1)..b, ∫ τ in a..(t - p.2), F t τ) -
      (∫ t in a..b, ∫ τ in a..t, F t τ)| ≤
      |∫ t in (a + p.1)..b, ((∫ τ in a..(t - p.2), F t τ) - (∫ τ in a..t, F t τ))| +
      |∫ t in a..(a + p.1), ∫ τ in a..t, F t τ| := by
    rw [hdiffEq]; exact abs_sub _ _
  have hsum_lt : M * p.2 * (b - a) + M * (b - a) * p.1 < δ := by
    have hstep : M * p.2 * (b - a) ≤ M * p.1 * (b - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2_le hM0) (sub_nonneg.mpr hab.le)
    calc
      M * p.2 * (b - a) + M * (b - a) * p.1
          ≤ M * p.1 * (b - a) + M * (b - a) * p.1 := add_le_add hstep le_rfl
      _ = 2 * M * (b - a) * p.1 := by ring
      _ ≤ (2 * M * (b - a) + 1) * p.1 := mul_le_mul_of_nonneg_right (by linarith) hε1_pos.le
      _ < (2 * M * (b - a) + 1) * (δ / (2 * M * (b - a) + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hε1_lt (min_le_right _ _)) hC
      _ = δ := by field_simp
  linarith

private theorem tendsto_left_limit_integral {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t in (a + ε)..b, g t) (𝓝[>] 0) (𝓝 (∫ t in a..b, g t)) := by
  have hprim := continuous_integral_diag (fun _ t => g t) a (hg.comp continuous_snd)
  have hcont : Continuous (fun ε : ℝ => ∫ t in (a + ε)..b, g t) := by
    have heq : (fun ε : ℝ => ∫ t in (a + ε)..b, g t) =
        fun ε : ℝ => (∫ t in a..b, g t) - (∫ t in a..(a + ε), g t) := funext fun ε => by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable (μ := volume) a (a + ε))
        (hg.intervalIntegrable (μ := volume) (a + ε) b)
      linarith
    rw [heq]; exact continuous_const.sub (hprim.comp (continuous_const.add continuous_id))
  simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

private theorem tendsto_epsFilter3_proj12 :
    Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) epsFilter3 epsFilter2 := by
  rw [epsFilter3_def, epsFilter2_def]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (0, 0, 0)).mono_left
      nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun p hp => ⟨hp.1, hp.2.1⟩

private theorem tendsto_epsFilter3_proj3 :
    Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) epsFilter3 (𝓝[>] 0) := by
  rw [epsFilter3_def]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_snd.comp continuous_snd).tendsto (0, 0, 0)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun p hp => hp.2.2

private theorem tendsto_diag_epsFilter3 :
    Tendsto (fun ε : ℝ => (ε, ε, ε)) (𝓝[>] 0) epsFilter3 := by
  rw [epsFilter3_def]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_id.prodMk (continuous_id.prodMk continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun ε hε => ⟨hε, le_rfl, hε⟩

/-! ### Region `C` Multiparameter and Single-Parameter Limits -/

/-- Multiparameter `(ε₃, ε₄, ε₆)`-regularized spatial pushforward integral over region
`C = C₁ ∪ C₂` (Eq. (26), with repaired `σ^C` upper limits). -/
noncomputable def epsIntegralCMulti
    (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn ε₃ ε₄ ε₆ : ℝ) : ℝ :=
  (∫ t in (tValve + ε₃)..tPlan, ∫ s in (stoppingTiming v₀ tValve aNext t)..
    (stoppingTiming v₀ (t - ε₄) aNext t), W t s * derivTauC v₀ aNext t s) +
  (∫ t in (tPlan + ε₆)..tHzn, ∫ s in (stoppingTiming v₀ tValve aNext t)..
    (stoppingTiming v₀ tPlan aNext t), W t s * derivTauC v₀ aNext t s)

/-- Definitional unfolding of `epsIntegralCMulti`. -/
theorem epsIntegralCMulti_def (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn ε₃ ε₄ ε₆ : ℝ) :
    epsIntegralCMulti W v₀ aNext tValve tPlan tHzn ε₃ ε₄ ε₆ =
      (∫ t in (tValve + ε₃)..tPlan, ∫ s in (stoppingTiming v₀ tValve aNext t)..
        (stoppingTiming v₀ (t - ε₄) aNext t), W t s * derivTauC v₀ aNext t s) +
      (∫ t in (tPlan + ε₆)..tHzn, ∫ s in (stoppingTiming v₀ tValve aNext t)..
        (stoppingTiming v₀ tPlan aNext t), W t s * derivTauC v₀ aNext t s) := rfl

/-- Multiparameter convergence `(ε₃, ε₄, ε₆) → 0⁺` (`ε₃ ≥ ε₄ > 0, ε₆ > 0`) of
`epsIntegralCMulti` to `expectedPenaltyC`. -/
theorem tendsto_epsIntegralCMulti (W : ℝ → ℝ → ℝ) {v₀ aNext tValve tPlan tHzn : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0) (ht1 : tValve < tPlan) (ht2 : tPlan < tHzn)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ => epsIntegralCMulti W v₀ aNext tValve tPlan tHzn p.1 p.2.1 p.2.2)
      epsFilter3 (𝓝 (expectedPenaltyC W v₀ aNext tValve tPlan tHzn)) := by
  let F : ℝ → ℝ → ℝ := fun t tFail => W t (stoppingTiming v₀ tFail aNext t)
  have hF : Continuous (Function.uncurry F) :=
    hW.comp (continuous_fst.prodMk (continuous_double_stoppingTiming hv.le ha))
  have heq : ∀ᶠ p : ℝ × ℝ × ℝ in epsFilter3,
      epsIntegralCMulti W v₀ aNext tValve tPlan tHzn p.1 p.2.1 p.2.2 =
        (∫ t in (tValve + p.1)..tPlan, ∫ tFail in tValve..(t - p.2.1), F t tFail) +
        (∫ t in (tPlan + p.2.2)..tHzn, ∫ tFail in tValve..tPlan, F t tFail) := by
    filter_upwards [epsFilter3_mem_ball (lt_min (sub_pos.mpr ht1) (sub_pos.mpr ht2))] with p hp
    rcases hp with ⟨h4pos, h4le3, h3lt, h6pos, h6lt⟩
    rw [epsIntegralCMulti_def]; congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [lt_of_lt_of_le h3lt (min_le_left _ _)])] at ht
      exact (integral_stoppingTiming_C_eq W hv ha (by linarith [ht.1, h4le3]) (by linarith)
        (hW.comp (continuous_const.prodMk continuous_id))).symm
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [lt_of_lt_of_le h6lt (min_le_right _ _)])] at ht
      exact (integral_stoppingTiming_C_eq W hv ha ht1.le (by linarith [ht.1])
        (hW.comp (continuous_const.prodMk continuous_id))).symm
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 := (tendsto_triangle_double_integral_multi F ht1 hF).comp tendsto_epsFilter3_proj12
  have h2 := (tendsto_left_limit_integral
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF tValve tPlan) tPlan tHzn).comp tendsto_epsFilter3_proj3
  simpa only [expectedPenaltyC_def, Function.comp_def] using h1.add h2

/-- Multiparameter convergence of `epsIntegralCMulti` directly to `penaltyC` from
`FubiniDecomposition`. -/
theorem tendsto_epsIntegralCMulti_eq_penaltyC (W : ℝ → ℝ → ℝ)
    {v₀ aNext tNow κ aPrev tPlan tHzn : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0)
    (ht1 : valveTransitionTime tNow κ aPrev aNext < tPlan) (ht2 : tPlan < tHzn)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralCMulti W v₀ aNext (valveTransitionTime tNow κ aPrev aNext) tPlan tHzn
          p.1 p.2.1 p.2.2)
      epsFilter3 (𝓝 (penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext)) :=
  tendsto_epsIntegralCMulti W hv ha ht1 ht2 hW

/-- Single-parameter diagonal specialization `ε₃ = ε₄ = ε₆ = ε` of `epsIntegralCMulti`. -/
noncomputable def epsIntegralC (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn ε : ℝ) : ℝ :=
  epsIntegralCMulti W v₀ aNext tValve tPlan tHzn ε ε ε

/-- Definitional unfolding of `epsIntegralC`. -/
theorem epsIntegralC_def (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn ε : ℝ) :
    epsIntegralC W v₀ aNext tValve tPlan tHzn ε =
      (∫ t in (tValve + ε)..tPlan, ∫ s in (stoppingTiming v₀ tValve aNext t)..
        (stoppingTiming v₀ (t - ε) aNext t), W t s * derivTauC v₀ aNext t s) +
      (∫ t in (tPlan + ε)..tHzn, ∫ s in (stoppingTiming v₀ tValve aNext t)..
        (stoppingTiming v₀ tPlan aNext t), W t s * derivTauC v₀ aNext t s) := rfl

/-- Convergence as `ε → 0⁺` (`𝓝[>] 0`) of `epsIntegralC` to `expectedPenaltyC`. -/
theorem tendsto_eps_integral_C (W : ℝ → ℝ → ℝ) {v₀ aNext tValve tPlan tHzn : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0) (ht1 : tValve < tPlan) (ht2 : tPlan < tHzn)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (epsIntegralC W v₀ aNext tValve tPlan tHzn) (𝓝[>] 0)
      (𝓝 (expectedPenaltyC W v₀ aNext tValve tPlan tHzn)) := by
  have heq : (fun p : ℝ × ℝ × ℝ =>
        epsIntegralCMulti W v₀ aNext tValve tPlan tHzn p.1 p.2.1 p.2.2) ∘
        (fun ε : ℝ => (ε, ε, ε)) =
      epsIntegralC W v₀ aNext tValve tPlan tHzn :=
    funext fun _ => rfl
  rw [← heq]
  exact (tendsto_epsIntegralCMulti W hv ha ht1 ht2 hW).comp tendsto_diag_epsFilter3

/-! ### Region `B` Multiparameter and Single-Parameter Limits -/

/-- Multiparameter `(ε₁, ε₂, ε₅)`-regularized spatial pushforward integral over the decelerating
transition region `B_▶ = B₁ ∪ B₂` (Eq. (25)). -/
noncomputable def epsIntegralBPlayMulti
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve tHzn ε₁ ε₂ ε₅ : ℝ) : ℝ :=
  (∫ t in ε₁..tValve, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
    (approxSigmaBPlay v₀ aPrev κ (t - ε₂) t), W t s * derivTauBPlay v₀ aPrev κ signBranch t s) +
  (∫ t in (tValve + ε₅)..tHzn, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
    (approxSigmaBPlay v₀ aPrev κ tValve t), W t s * derivTauBPlay v₀ aPrev κ signBranch t s)

/-- Definitional unfolding of `epsIntegralBPlayMulti`. -/
theorem epsIntegralBPlayMulti_def
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve tHzn ε₁ ε₂ ε₅ : ℝ) :
    epsIntegralBPlayMulti W v₀ aPrev κ signBranch tValve tHzn ε₁ ε₂ ε₅ =
      (∫ t in ε₁..tValve, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ (t - ε₂) t),
        W t s * derivTauBPlay v₀ aPrev κ signBranch t s) +
      (∫ t in (tValve + ε₅)..tHzn, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ tValve t),
        W t s * derivTauBPlay v₀ aPrev κ signBranch t s) := rfl

private theorem continuous_approxSigmaBPlay_uncurry (v₀ aPrev κ : ℝ) :
    Continuous (fun p : ℝ × ℝ => approxSigmaBPlay v₀ aPrev κ p.2 p.1) := by
  simp only [approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
  fun_prop

/-- Multiparameter convergence `(ε₁, ε₂, ε₅) → 0⁺` (`ε₁ ≥ ε₂ > 0, ε₅ > 0`) of
`epsIntegralBPlayMulti` to `expectedPenaltyBPlay` on any non-singular transition domain. -/
theorem tendsto_epsIntegralBPlayMulti (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signBranch tValve tHzn : ℝ}
    (hσ : signBranch ^ 2 = 1) (ht1 : 0 < tValve) (ht2 : tValve < tHzn)
    (hderiv : ∀ t ∈ Icc 0 tHzn, ∀ tFail ∈ Ioo 0 (min t tValve),
      0 < signBranch * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlayMulti W v₀ aPrev κ signBranch tValve tHzn p.1 p.2.1 p.2.2)
      epsFilter3 (𝓝 (expectedPenaltyBPlay W v₀ aPrev κ tValve tHzn)) := by
  let F : ℝ → ℝ → ℝ := fun t tFail => W t (approxSigmaBPlay v₀ aPrev κ tFail t)
  have hF : Continuous (Function.uncurry F) :=
    hW.comp (continuous_fst.prodMk (continuous_approxSigmaBPlay_uncurry v₀ aPrev κ))
  have heq : ∀ᶠ p : ℝ × ℝ × ℝ in epsFilter3,
      epsIntegralBPlayMulti W v₀ aPrev κ signBranch tValve tHzn p.1 p.2.1 p.2.2 =
        (∫ t in (0 + p.1)..tValve, ∫ tFail in (0 : ℝ)..(t - p.2.1), F t tFail) +
        (∫ t in (tValve + p.2.2)..tHzn, ∫ tFail in (0 : ℝ)..tValve, F t tFail) := by
    filter_upwards [epsFilter3_mem_ball (lt_min ht1 (sub_pos.mpr ht2))] with p hp
    rcases hp with ⟨h2pos, h2le1, h1lt, h5pos, h5lt⟩
    rw [epsIntegralBPlayMulti_def, zero_add]; congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (lt_of_lt_of_le h1lt (min_le_left _ _)).le] at ht
      simp_rw [derivTauBPlay_def]
      exact (integral_approxSigmaBPlay_eq W hσ (by linarith [ht.1, h2le1]) fun x hx =>
        hderiv t ⟨le_trans (lt_of_lt_of_le h2pos h2le1).le ht.1, le_trans ht.2 ht2.le⟩ x
          ⟨hx.1, lt_min (by linarith [hx.2]) (lt_of_lt_of_le (by linarith [hx.2]) ht.2)⟩).symm
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [lt_of_lt_of_le h5lt (min_le_right _ _)])] at ht
      simp_rw [derivTauBPlay_def]
      exact (integral_approxSigmaBPlay_eq W hσ ht1.le fun x hx =>
        hderiv t ⟨by linarith [ht1, ht.1], ht.2⟩ x
          ⟨hx.1, lt_min (by linarith [hx.2, ht.1]) hx.2⟩).symm
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 := (tendsto_triangle_double_integral_multi F ht1 hF).comp tendsto_epsFilter3_proj12
  have h2 := (tendsto_left_limit_integral
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 tValve) tValve tHzn).comp tendsto_epsFilter3_proj3
  simpa only [expectedPenaltyBPlay_def, Function.comp_def] using h1.add h2

/-- Multiparameter regularized spatial pushforward integral over `B_▶` splitting at the interior
extremum `tExt(t)` whenever `approxSigmaBPlay` reverses monotonicity across `(0, min t tValve)`.
-/
noncomputable def epsIntegralBPlaySplitMulti
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ sign₁ sign₂ tValve tHzn : ℝ)
    (tExt : ℝ → ℝ) (ε₁ ε₂ ε₅ : ℝ) : ℝ :=
  (∫ t in ε₁..tValve,
    (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ (min (tExt t) (t - ε₂)) t),
      W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) +
    (∫ s in (approxSigmaBPlay v₀ aPrev κ (min (tExt t) (t - ε₂)) t)..
        (approxSigmaBPlay v₀ aPrev κ (t - ε₂) t),
      W t s * derivTauBPlay v₀ aPrev κ sign₂ t s)) +
  (∫ t in (tValve + ε₅)..tHzn,
    (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ (min (tExt t) tValve) t),
      W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) +
    (∫ s in (approxSigmaBPlay v₀ aPrev κ (min (tExt t) tValve) t)..
        (approxSigmaBPlay v₀ aPrev κ tValve t),
      W t s * derivTauBPlay v₀ aPrev κ sign₂ t s))

/-- Definitional unfolding of `epsIntegralBPlaySplitMulti`. -/
theorem epsIntegralBPlaySplitMulti_def
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ sign₁ sign₂ tValve tHzn : ℝ)
    (tExt : ℝ → ℝ) (ε₁ ε₂ ε₅ : ℝ) :
    epsIntegralBPlaySplitMulti W v₀ aPrev κ sign₁ sign₂ tValve tHzn tExt ε₁ ε₂ ε₅ =
      (∫ t in ε₁..tValve,
        (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
            (approxSigmaBPlay v₀ aPrev κ (min (tExt t) (t - ε₂)) t),
          W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) +
        (∫ s in (approxSigmaBPlay v₀ aPrev κ (min (tExt t) (t - ε₂)) t)..
            (approxSigmaBPlay v₀ aPrev κ (t - ε₂) t),
          W t s * derivTauBPlay v₀ aPrev κ sign₂ t s)) +
      (∫ t in (tValve + ε₅)..tHzn,
        (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
            (approxSigmaBPlay v₀ aPrev κ (min (tExt t) tValve) t),
          W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) +
        (∫ s in (approxSigmaBPlay v₀ aPrev κ (min (tExt t) tValve) t)..
            (approxSigmaBPlay v₀ aPrev κ tValve t),
          W t s * derivTauBPlay v₀ aPrev κ sign₂ t s)) := rfl

/-- Multiparameter convergence of the extremum-split pushforward integral
`epsIntegralBPlaySplitMulti` to `expectedPenaltyBPlay` when `0 ≤ tExt t`, the derivative has
sign `sign₁` on `(0, min (tExt t) (min t tValve))`, and sign `sign₂` on
`(min (tExt t) (min t tValve), min t tValve)`. -/
theorem tendsto_epsIntegralBPlaySplitMulti (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ sign₁ sign₂ tValve tHzn : ℝ} {tExt : ℝ → ℝ}
    (hσ₁ : sign₁ ^ 2 = 1) (hσ₂ : sign₂ ^ 2 = 1) (ht1 : 0 < tValve) (ht2 : tValve < tHzn)
    (htExt : ∀ t ∈ Icc 0 tHzn, 0 ≤ tExt t)
    (hderiv₁ : ∀ t ∈ Icc 0 tHzn, ∀ tFail ∈ Ioo 0 (min (tExt t) (min t tValve)),
      0 < sign₁ * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hderiv₂ : ∀ t ∈ Icc 0 tHzn, ∀ tFail ∈ Ioo (min (tExt t) (min t tValve)) (min t tValve),
      0 < sign₂ * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlaySplitMulti W v₀ aPrev κ sign₁ sign₂ tValve tHzn tExt p.1 p.2.1 p.2.2)
      epsFilter3 (𝓝 (expectedPenaltyBPlay W v₀ aPrev κ tValve tHzn)) := by
  let F : ℝ → ℝ → ℝ := fun t tFail => W t (approxSigmaBPlay v₀ aPrev κ tFail t)
  have hF : Continuous (Function.uncurry F) :=
    hW.comp (continuous_fst.prodMk (continuous_approxSigmaBPlay_uncurry v₀ aPrev κ))
  have hF_t : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_const.prodMk continuous_id)
  have heq : ∀ᶠ p : ℝ × ℝ × ℝ in epsFilter3,
      epsIntegralBPlaySplitMulti W v₀ aPrev κ sign₁ sign₂ tValve tHzn tExt p.1 p.2.1 p.2.2 =
        (∫ t in (0 + p.1)..tValve, ∫ tFail in (0 : ℝ)..(t - p.2.1), F t tFail) +
        (∫ t in (tValve + p.2.2)..tHzn, ∫ tFail in (0 : ℝ)..tValve, F t tFail) := by
    filter_upwards [epsFilter3_mem_ball (lt_min ht1 (sub_pos.mpr ht2))] with p hp
    rcases hp with ⟨h2pos, h2le1, h1lt, h5pos, h5lt⟩
    rw [epsIntegralBPlaySplitMulti_def, zero_add]; congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (lt_of_lt_of_le h1lt (min_le_left _ _)).le] at ht
      have htMem : t ∈ Icc (0 : ℝ) tHzn :=
        ⟨le_trans (lt_of_lt_of_le h2pos h2le1).le ht.1, le_trans ht.2 ht2.le⟩
      have hsub_nonneg : 0 ≤ t - p.2.1 := by linarith [ht.1, h2le1]
      set m := min (tExt t) (t - p.2.1)
      have hm0 : 0 ≤ m := le_min (htExt t htMem) hsub_nonneg
      have hm1 : m ≤ t - p.2.1 := min_le_right _ _
      have hminEq : min t tValve = t := min_eq_left ht.2
      have hpart1 : (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..(approxSigmaBPlay v₀ aPrev κ m t),
            W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) = ∫ tFail in (0 : ℝ)..m, F t tFail := by
        simp_rw [derivTauBPlay_def]
        refine (integral_approxSigmaBPlay_eq W hσ₁ hm0 fun x hx => ?_).symm
        refine hderiv₁ t htMem x ⟨hx.1, ?_⟩
        rw [hminEq]
        exact lt_min (lt_of_lt_of_le hx.2 (min_le_left _ _))
          (lt_of_lt_of_le hx.2 (by linarith [hm1]))
      have hpart2 : (∫ s in (approxSigmaBPlay v₀ aPrev κ m t)..
              (approxSigmaBPlay v₀ aPrev κ (t - p.2.1) t),
            W t s * derivTauBPlay v₀ aPrev κ sign₂ t s) =
          ∫ tFail in m..(t - p.2.1), F t tFail := by
        simp_rw [derivTauBPlay_def]
        refine (integral_approxSigmaBPlay_eq W hσ₂ hm1 fun x hx => ?_).symm
        have hlt_ext : tExt t < t - p.2.1 := by
          by_contra hge
          have heq_m : m = t - p.2.1 := min_eq_right (not_lt.mp hge)
          linarith [hx.1, hx.2, heq_m]
        have hm_eq : m = tExt t := min_eq_left hlt_ext.le
        have hmin_tExt : min (tExt t) (min t tValve) = tExt t := by
          rw [hminEq]; exact min_eq_left (by linarith)
        refine hderiv₂ t htMem x ⟨?_, ?_⟩
        · rw [hmin_tExt, ← hm_eq]; exact hx.1
        · rw [hminEq]; linarith [hx.2]
      rw [hpart1, hpart2, intervalIntegral.integral_add_adjacent_intervals
        ((hF_t t).intervalIntegrable (μ := volume) 0 m)
        ((hF_t t).intervalIntegrable (μ := volume) m (t - p.2.1))]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith [lt_of_lt_of_le h5lt (min_le_right _ _)])] at ht
      have htMem : t ∈ Icc (0 : ℝ) tHzn := ⟨by linarith [ht1, ht.1], ht.2⟩
      set m := min (tExt t) tValve
      have hm0 : 0 ≤ m := le_min (htExt t htMem) ht1.le
      have hm1 : m ≤ tValve := min_le_right _ _
      have hminEq : min t tValve = tValve := min_eq_right (by linarith [ht.1])
      have hpart1 : (∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..(approxSigmaBPlay v₀ aPrev κ m t),
            W t s * derivTauBPlay v₀ aPrev κ sign₁ t s) = ∫ tFail in (0 : ℝ)..m, F t tFail := by
        simp_rw [derivTauBPlay_def]
        refine (integral_approxSigmaBPlay_eq W hσ₁ hm0 fun x hx => ?_).symm
        refine hderiv₁ t htMem x ⟨hx.1, ?_⟩
        rw [hminEq]; exact hx.2
      have hpart2 : (∫ s in (approxSigmaBPlay v₀ aPrev κ m t)..
              (approxSigmaBPlay v₀ aPrev κ tValve t),
            W t s * derivTauBPlay v₀ aPrev κ sign₂ t s) =
          ∫ tFail in m..tValve, F t tFail := by
        simp_rw [derivTauBPlay_def]
        refine (integral_approxSigmaBPlay_eq W hσ₂ hm1 fun x hx => ?_).symm
        refine hderiv₂ t htMem x ⟨?_, ?_⟩
        · rw [hminEq]; exact hx.1
        · rw [hminEq]; exact hx.2
      rw [hpart1, hpart2, intervalIntegral.integral_add_adjacent_intervals
        ((hF_t t).intervalIntegrable (μ := volume) 0 m)
        ((hF_t t).intervalIntegrable (μ := volume) m tValve)]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 := (tendsto_triangle_double_integral_multi F ht1 hF).comp tendsto_epsFilter3_proj12
  have h2 := (tendsto_left_limit_integral
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 tValve) tValve tHzn).comp tendsto_epsFilter3_proj3
  simpa only [expectedPenaltyBPlay_def, Function.comp_def] using h1.add h2

/-- Multiparameter regularized spatial pushforward integral over the stopped transition region
`B_■`, parameterized by the lower time-offset `ε₅ > 0`. -/
noncomputable def epsIntegralBStopMulti
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve t₀ tHzn ε₅ : ℝ) : ℝ :=
  ∫ t in (t₀ + ε₅)..tHzn, ∫ s in (sigmaBStop v₀ aPrev κ 0)..(sigmaBStop v₀ aPrev κ tValve),
    W t s * derivTauBStop v₀ aPrev κ signBranch s

/-- Definitional unfolding of `epsIntegralBStopMulti`. -/
theorem epsIntegralBStopMulti_def
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve t₀ tHzn ε₅ : ℝ) :
    epsIntegralBStopMulti W v₀ aPrev κ signBranch tValve t₀ tHzn ε₅ =
      ∫ t in (t₀ + ε₅)..tHzn, ∫ s in (sigmaBStop v₀ aPrev κ 0)..(sigmaBStop v₀ aPrev κ tValve),
        W t s * derivTauBStop v₀ aPrev κ signBranch s := rfl

/-- Convergence as `ε₅ → 0⁺` (`𝓝[>] 0`) of `epsIntegralBStopMulti` to `expectedPenaltyBStop` on
any non-singular stopped transition domain. -/
theorem tendsto_epsIntegralBStopMulti (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signBranch tValve t₀ tHzn : ℝ}
    (hv : 0 < v₀) (hσ : signBranch ^ 2 = 1) (htv : 0 ≤ tValve)
    (hA : ∀ tFail ∈ Icc 0 tValve, aPrev + κ * tFail < 0)
    (hderiv : ∀ tFail ∈ Ioo 0 tValve, signBranch * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (epsIntegralBStopMulti W v₀ aPrev κ signBranch tValve t₀ tHzn) (𝓝[>] 0)
      (𝓝 (expectedPenaltyBStop W v₀ aPrev κ tValve t₀ tHzn)) := by
  let clamp : ℝ → ℝ := fun tFail => max 0 (min tValve tFail)
  have hclamp_eq : ∀ tFail ∈ Icc 0 tValve, clamp tFail = tFail := fun tFail ht => by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hsigma_contOn : ContinuousOn (sigmaBStop v₀ aPrev κ) (Icc 0 tValve) := by
    refine (continuous_id.const_mul v₀).continuousOn.sub
      (continuousOn_const.div ((continuous_id.const_mul (2 * κ)).const_add (2 * aPrev)).continuousOn
        fun x hx => ?_)
    rw [show 2 * aPrev + 2 * κ * x = 2 * (aPrev + κ * x) by ring]
    exact mul_ne_zero two_ne_zero (hA x hx).ne
  have hf_cont := hsigma_contOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun tFail =>
    ⟨le_max_left _ _, max_le htv (min_le_left _ _)⟩
  let F : ℝ → ℝ → ℝ := fun t tFail => W t (sigmaBStop v₀ aPrev κ (clamp tFail))
  have hF : Continuous (Function.uncurry F) :=
    hW.comp (continuous_fst.prodMk (hf_cont.comp continuous_snd))
  have hinner : ∀ t : ℝ, (∫ s in (sigmaBStop v₀ aPrev κ 0)..(sigmaBStop v₀ aPrev κ tValve),
      W t s * derivTauBStop v₀ aPrev κ signBranch s) = ∫ tFail in (0 : ℝ)..tValve, F t tFail :=
    fun t => by
      have hsub := integral_sigmaBStop_eq W (t := t) hv hσ htv hA hderiv
      simp_rw [← derivTauBStop_def] at hsub; rw [← hsub]
      exact intervalIntegral.integral_congr fun tFail ht =>
        by dsimp only [F]; rw [hclamp_eq tFail (uIcc_of_le htv ▸ ht)]
  have heq : epsIntegralBStopMulti W v₀ aPrev κ signBranch tValve t₀ tHzn =
      fun ε => ∫ t in (t₀ + ε)..tHzn, ∫ tFail in (0 : ℝ)..tValve, F t tFail :=
    funext fun ε => by simp only [epsIntegralBStopMulti_def, hinner]
  have hlim : expectedPenaltyBStop W v₀ aPrev κ tValve t₀ tHzn =
      ∫ t in t₀..tHzn, ∫ tFail in (0 : ℝ)..tValve, F t tFail := by
    rw [expectedPenaltyBStop_def]; exact intervalIntegral.integral_congr fun t _ =>
      intervalIntegral.integral_congr fun tFail ht =>
        by dsimp only [F]; rw [hclamp_eq tFail (uIcc_of_le htv ▸ ht)]
  rw [heq, hlim]; exact tendsto_left_limit_integral
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 tValve) t₀ tHzn

/-- Combined multiparameter `(ε₁, ε₂, ε₅) → 0⁺` convergence on `B = B_▶ ∪ B_■` splitting at
`tSplit`. -/
theorem tendsto_epsIntegralBMulti (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signPlay signStop tValve tSplit tHzn : ℝ}
    (hv : 0 < v₀) (hσPlay : signPlay ^ 2 = 1) (hσStop : signStop ^ 2 = 1)
    (ht1 : 0 < tValve) (ht2 : tValve < tSplit)
    (hderivPlay : ∀ t ∈ Icc 0 tSplit, ∀ tFail ∈ Ioo 0 (min t tValve),
      0 < signPlay * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hA : ∀ tFail ∈ Icc 0 tValve, aPrev + κ * tFail < 0)
    (hderivStop : ∀ tFail ∈ Ioo 0 tValve, signStop * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlayMulti W v₀ aPrev κ signPlay tValve tSplit p.1 p.2.1 p.2.2 +
          epsIntegralBStopMulti W v₀ aPrev κ signStop tValve tSplit tHzn p.2.2)
      epsFilter3
      (𝓝 (expectedPenaltyBPlay W v₀ aPrev κ tValve tSplit +
        expectedPenaltyBStop W v₀ aPrev κ tValve tSplit tHzn)) :=
  (tendsto_epsIntegralBPlayMulti W hσPlay ht1 ht2 hderivPlay hW).add
    ((tendsto_epsIntegralBStopMulti W hv hσStop ht1.le hA hderivStop hW).comp
      tendsto_epsFilter3_proj3)

/-- Multiparameter regularized spatial pushforward integral over the mixed stopping-band
`[tPlayEnd, tStopStart]` on `B`, splitting each time slice at `stopDistThresholdB v₀ aPrev κ t`
between `derivTauBStop` (`s ≤ s_■^B(t)`) and `derivTauBPlay` (`s > s_■^B(t)`). -/
noncomputable def epsIntegralBBandMulti
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart ε₅ : ℝ) : ℝ :=
  ∫ t in (tPlayEnd + ε₅)..tStopStart,
    ((∫ s in (sigmaBStop v₀ aPrev κ 0)..
        (sigmaBStop v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t)))),
        W t s * derivTauBStop v₀ aPrev κ signStop s) +
      (∫ s in (approxSigmaBPlay v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) t)..
        (approxSigmaBPlay v₀ aPrev κ tValve t),
        W t s * derivTauBPlay v₀ aPrev κ signPlay t s))

/-- Definitional unfolding of `epsIntegralBBandMulti`. -/
theorem epsIntegralBBandMulti_def
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart ε₅ : ℝ) :
    epsIntegralBBandMulti W v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart ε₅ =
      ∫ t in (tPlayEnd + ε₅)..tStopStart,
        ((∫ s in (sigmaBStop v₀ aPrev κ 0)..
            (sigmaBStop v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t)))),
            W t s * derivTauBStop v₀ aPrev κ signStop s) +
          (∫ s in
            (approxSigmaBPlay v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) t)..
            (approxSigmaBPlay v₀ aPrev κ tValve t),
            W t s * derivTauBPlay v₀ aPrev κ signPlay t s)) := rfl

private theorem slice_band_pushforward_eq (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signPlay signStop tValve t : ℝ}
    (hv : 0 < v₀) (hσPlay : signPlay ^ 2 = 1) (hσStop : signStop ^ 2 = 1)
    (htv : 0 ≤ tValve)
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κ * x < 0)
    (hStopSub : ∀ x ∈ Ioo 0 (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))),
      stoppingTime v₀ x (aPrev + κ * x) ≤ t)
    (hPlaySub : ∀ x ∈ Ioc (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
      t < stoppingTime v₀ x (aPrev + κ * x))
    (hderivPlay : ∀ x ∈ Ioo (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
      0 < signPlay * (2 * alphaBPlay aPrev κ t * x + betaBPlay aPrev κ t))
    (hderivStop : ∀ x ∈ Ioo 0 (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))),
      signStop * (2 * (aPrev + κ * x) ^ 2 + κ * v₀) < 0)
    (hWt : Continuous (W t)) :
    (∫ s in (sigmaBStop v₀ aPrev κ 0)..
        (sigmaBStop v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t)))),
        W t s * derivTauBStop v₀ aPrev κ signStop s) +
      (∫ s in (approxSigmaBPlay v₀ aPrev κ (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) t)..
        (approxSigmaBPlay v₀ aPrev κ tValve t),
        W t s * derivTauBPlay v₀ aPrev κ signPlay t s) =
      ∫ x in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κ x t) := by
  set m := max (0 : ℝ) (min tValve (tauStopCurveB v₀ aPrev κ t))
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : m ≤ tValve := max_le htv (min_le_left _ _)
  have h1 : (∫ s in (sigmaBStop v₀ aPrev κ 0)..(sigmaBStop v₀ aPrev κ m),
      W t s * derivTauBStop v₀ aPrev κ signStop s) =
      ∫ x in (0 : ℝ)..m, W t (sigmaBStop v₀ aPrev κ x) := by
    simp_rw [derivTauBStop_def]
    exact (integral_sigmaBStop_eq W hv hσStop hm0
      (fun x hx => hA x ⟨hx.1, le_trans hx.2 hm1⟩) hderivStop).symm
  have h2 : (∫ s in (approxSigmaBPlay v₀ aPrev κ m t)..(approxSigmaBPlay v₀ aPrev κ tValve t),
      W t s * derivTauBPlay v₀ aPrev κ signPlay t s) =
      ∫ x in m..tValve, W t (approxSigmaBPlay v₀ aPrev κ x t) := by
    simp_rw [derivTauBPlay_def]
    exact (integral_approxSigmaBPlay_eq W hσPlay hm1 hderivPlay).symm
  have hStopEq : (∫ x in (0 : ℝ)..m, W t (sigmaBStop v₀ aPrev κ x)) =
      ∫ x in (0 : ℝ)..m, W t (sigmaBQuadApprox v₀ aPrev κ x t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ m} = 0)] with x hxm hx
    rw [uIoc_of_le hm0] at hx
    have hle := hStopSub x ⟨hx.1, lt_of_le_of_ne hx.2 hxm⟩
    rw [sigmaBQuadApprox_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hle))]
  have hPlayEq : (∫ x in m..tValve, W t (approxSigmaBPlay v₀ aPrev κ x t)) =
      ∫ x in m..tValve, W t (sigmaBQuadApprox v₀ aPrev κ x t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ m} = 0)] with x _hxm hx
    rw [uIoc_of_le hm1] at hx
    have hlt := hPlaySub x hx
    rw [sigmaBQuadApprox_def, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  have hStop_contOn : ContinuousOn (fun x => W t (sigmaBStop v₀ aPrev κ x)) (Icc 0 m) := by
    refine hWt.continuousOn.comp
      ((continuous_id.const_mul v₀).continuousOn.sub
        (continuousOn_const.div
          ((continuous_id.const_mul (2 * κ)).const_add (2 * aPrev)).continuousOn
          fun x hx => ?_)) (mapsTo_univ _ _)
    rw [show 2 * aPrev + 2 * κ * x = 2 * (aPrev + κ * x) by ring]
    exact mul_ne_zero two_ne_zero (hA x ⟨hx.1, le_trans hx.2 hm1⟩).ne
  have hPlay_cont : Continuous (fun x => W t (approxSigmaBPlay v₀ aPrev κ x t)) := by
    have hpoly : Continuous (fun x => approxSigmaBPlay v₀ aPrev κ x t) := by
      simp only [approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
      fun_prop
    exact hWt.comp hpoly
  have hintStop : IntervalIntegrable (fun x => W t (sigmaBQuadApprox v₀ aPrev κ x t))
      volume 0 m := by
    refine (hStop_contOn.intervalIntegrable_of_Icc hm0).congr_ae ?_
    rw [Filter.EventuallyEq, uIoc_of_le hm0, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ m} = 0)] with x hxm hx
    have hle := hStopSub x ⟨hx.1, lt_of_le_of_ne hx.2 hxm⟩
    rw [sigmaBQuadApprox_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hle))]
  have hintPlay : IntervalIntegrable (fun x => W t (sigmaBQuadApprox v₀ aPrev κ x t))
      volume m tValve := by
    refine (hPlay_cont.intervalIntegrable (μ := volume) m tValve).congr fun x hx => ?_
    rw [uIoc_of_le hm1] at hx
    have hlt := hPlaySub x hx
    rw [sigmaBQuadApprox_def, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  rw [h1, h2, hStopEq, hPlayEq,
    intervalIntegral.integral_add_adjacent_intervals hintStop hintPlay]

/-- Convergence as `ε₅ → 0⁺` (`𝓝[>] 0`) of `epsIntegralBBandMulti` to the exact quadratic-approx
time-band integral
`∫ t in tPlayEnd..tStopStart, ∫ tFail in 0..tValve, W t (sigmaBQuadApprox ...)`. -/
theorem tendsto_epsIntegralBBandMulti (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart : ℝ}
    (hv : 0 < v₀) (hσPlay : signPlay ^ 2 = 1) (hσStop : signStop ^ 2 = 1)
    (htv : 0 ≤ tValve) (hpe0 : 0 ≤ tPlayEnd) (hband : tPlayEnd < tStopStart)
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κ * x < 0)
    (hStopSub : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioo 0 (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))),
        stoppingTime v₀ x (aPrev + κ * x) ≤ t)
    (hPlaySub : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioc (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
        t < stoppingTime v₀ x (aPrev + κ * x))
    (hderivPlay : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioo (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
        0 < signPlay * (2 * alphaBPlay aPrev κ t * x + betaBPlay aPrev κ t))
    (hderivStop : ∀ x ∈ Ioo 0 tValve,
      signStop * (2 * (aPrev + κ * x) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (epsIntegralBBandMulti W v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart)
      (𝓝[>] 0)
      (𝓝 (∫ t in tPlayEnd..tStopStart,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κ tFail t))) := by
  let g : ℝ → ℝ := fun t => ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κ tFail t)
  have hprim_tendsto : Tendsto (fun ε : ℝ => ∫ t in tPlayEnd..(tPlayEnd + ε), g t)
      (𝓝[>] 0) (𝓝 0) := by
    let K₁ : Set (ℝ × ℝ) := Icc tPlayEnd tStopStart ×ˢ Icc 0 tValve
    have hK₁c : IsCompact K₁ := isCompact_Icc.prod isCompact_Icc
    have hPlay_cont :
        Continuous (fun p : ℝ × ℝ => W p.1 (approxSigmaBPlay v₀ aPrev κ p.2 p.1)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => approxSigmaBPlay v₀ aPrev κ p.2 p.1) := by
        simp only [approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
        fun_prop
      exact hW.comp (continuous_fst.prodMk h1)
    have hStop_contOn : ContinuousOn (fun p : ℝ × ℝ => W p.1 (sigmaBStop v₀ aPrev κ p.2)) K₁ := by
      have h2 : ContinuousOn (fun p : ℝ × ℝ => sigmaBStop v₀ aPrev κ p.2) K₁ :=
        (continuous_snd.const_mul v₀).continuousOn.sub
          (continuousOn_const.div
            ((continuous_snd.const_mul (2 * κ)).const_add (2 * aPrev)).continuousOn
            fun p hp => by
              rw [show 2 * aPrev + 2 * κ * p.2 = 2 * (aPrev + κ * p.2) by ring]
              exact mul_ne_zero two_ne_zero (hA p.2 hp.2).ne)
      exact hW.continuousOn.comp (continuous_fst.continuousOn.prodMk h2) (mapsTo_univ _ _)
    obtain ⟨M₁, hM₁⟩ := hK₁c.exists_bound_of_continuousOn hPlay_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := hK₁c.exists_bound_of_continuousOn hStop_contOn
    set M := max (0 : ℝ) (max M₁ M₂)
    have hM0 : 0 ≤ M := le_max_left _ _
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hden : 0 < M * tValve + 1 := by positivity
    set r := min (tStopStart - tPlayEnd) (δ / (M * tValve + 1))
    have hr : 0 < r := lt_min (sub_pos.mpr hband) (div_pos hδ hden)
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    have hε_le : tPlayEnd + ε ≤ tStopStart := by
      linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)]
    have hε_lt : ε < δ / (M * tValve + 1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hg_le : ∀ t ∈ uIoc tPlayEnd (tPlayEnd + ε), ‖g t‖ ≤ M * tValve := fun t ht => by
      rw [uIoc_of_le (by linarith [hε.1])] at ht
      have htMem : t ∈ Icc tPlayEnd tStopStart := ⟨ht.1.le, le_trans ht.2 hε_le⟩
      have hinner : ∀ x ∈ uIoc (0 : ℝ) tValve,
          ‖W t (sigmaBQuadApprox v₀ aPrev κ x t)‖ ≤ M := fun x hx => by
        rw [uIoc_of_le htv] at hx
        have hpMem : (t, x) ∈ K₁ := ⟨htMem, ⟨hx.1.le, hx.2⟩⟩
        rw [sigmaBQuadApprox_def]
        split_ifs
        · exact le_trans (hM₁ (t, x) hpMem)
            (le_trans (le_max_left M₁ M₂) (le_max_right 0 _))
        · exact le_trans (hM₂ (t, x) hpMem)
            (le_trans (le_max_right M₁ M₂) (le_max_right 0 _))
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hinner
      rwa [sub_zero, abs_of_nonneg htv] at hnorm
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const hg_le
    rw [add_sub_cancel_left, abs_of_pos hε.1, Real.norm_eq_abs] at houter
    rw [Real.dist_eq, sub_zero]
    calc |∫ t in tPlayEnd..(tPlayEnd + ε), g t|
        ≤ M * tValve * ε := houter
      _ ≤ (M * tValve + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
      _ < (M * tValve + 1) * (δ / (M * tValve + 1)) := mul_lt_mul_of_pos_left hε_lt hden
      _ = δ := by field_simp
  have htail_tendsto : Tendsto (fun ε : ℝ => ∫ t in (tPlayEnd + ε)..tStopStart, g t)
      (𝓝[>] 0) (𝓝 (∫ t in tPlayEnd..tStopStart, g t)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ t in (tPlayEnd + ε)..tStopStart, g t) =
          (∫ t in tPlayEnd..tStopStart, g t) - (∫ t in tPlayEnd..(tPlayEnd + ε), g t) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hband)] with ε hε
      have hint1 : IntervalIntegrable g volume tPlayEnd (tPlayEnd + ε) :=
        intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW hpe0 (by linarith [hε.1])
      have hint2 : IntervalIntegrable g volume (tPlayEnd + ε) tStopStart :=
        intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW
          (by linarith [hpe0, hε.1]) (by linarith [hε.2])
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    simpa only [sub_zero] using tendsto_const_nhds.sub hprim_tendsto
  have hbandEq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      epsIntegralBBandMulti W v₀ aPrev κ signPlay signStop tValve tPlayEnd tStopStart ε =
        ∫ t in (tPlayEnd + ε)..tStopStart, g t := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hband)] with ε hε
    rw [epsIntegralBBandMulti_def]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith [hε.2])] at ht
    have htMem : t ∈ Icc tPlayEnd tStopStart := ⟨by linarith [ht.1, hε.1], ht.2⟩
    exact slice_band_pushforward_eq W hv hσPlay hσStop htv hA
      (hStopSub t htMem) (hPlaySub t htMem) (hderivPlay t htMem)
      (fun x hx => hderivStop x ⟨hx.1, lt_of_lt_of_le hx.2
        (max_le htv (min_le_left _ _))⟩)
      (hW.comp (continuous_const.prodMk continuous_id))
  exact htail_tendsto.congr' (EventuallyEq.symm hbandEq)

/-- Sound three-phase multiparameter `(ε₁, ε₂, ε₅) → 0⁺` convergence on `B` directly to
`expectedPenaltyBQuadApprox`, decomposing `[0, tHzn]` into pure decelerating `[0, tPlayEnd]`
(allowing an extremum turning curve `tExt` on `B_▶` per Section IV-A1), the mixed stopping band
`[tPlayEnd, tStopStart]` split along `tauStopCurveB`, and pure stopped `[tStopStart, tHzn]`. -/
theorem tendsto_epsIntegralBThreeZone_eq_quadApprox (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ sign₁ sign₂ signStop tValve tPlayEnd tStopStart tHzn : ℝ}
    {tExt : ℝ → ℝ}
    (hv : 0 < v₀) (hσ₁ : sign₁ ^ 2 = 1) (hσ₂ : sign₂ ^ 2 = 1) (hσStop : signStop ^ 2 = 1)
    (ht1 : 0 < tValve) (ht2 : tValve < tPlayEnd) (hband : tPlayEnd < tStopStart)
    (ht3 : tStopStart ≤ tHzn)
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κ * x < 0)
    (hPlay : ∀ t ∈ Icc 0 tPlayEnd, ∀ tFail ∈ Icc 0 (min t tValve),
      t < stoppingTime v₀ tFail (aPrev + κ * tFail))
    (hStop : ∀ t ∈ Icc tStopStart tHzn, ∀ tFail ∈ Icc 0 tValve,
      stoppingTime v₀ tFail (aPrev + κ * tFail) ≤ t)
    (hStopSub : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioo 0 (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))),
        stoppingTime v₀ x (aPrev + κ * x) ≤ t)
    (hPlaySub : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioc (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
        t < stoppingTime v₀ x (aPrev + κ * x))
    (htExt : ∀ t ∈ Icc 0 tPlayEnd, 0 ≤ tExt t)
    (hderiv₁ : ∀ t ∈ Icc 0 tPlayEnd, ∀ tFail ∈ Ioo 0 (min (tExt t) (min t tValve)),
      0 < sign₁ * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hderiv₂ : ∀ t ∈ Icc 0 tPlayEnd, ∀ tFail ∈ Ioo (min (tExt t) (min t tValve)) (min t tValve),
      0 < sign₂ * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hderivBandPlay : ∀ t ∈ Icc tPlayEnd tStopStart,
      ∀ x ∈ Ioo (max 0 (min tValve (tauStopCurveB v₀ aPrev κ t))) tValve,
        0 < sign₁ * (2 * alphaBPlay aPrev κ t * x + betaBPlay aPrev κ t))
    (hderivStop : ∀ tFail ∈ Ioo 0 tValve,
      signStop * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlaySplitMulti W v₀ aPrev κ sign₁ sign₂ tValve tPlayEnd tExt p.1 p.2.1 p.2.2 +
          epsIntegralBBandMulti W v₀ aPrev κ sign₁ signStop tValve tPlayEnd tStopStart p.2.2 +
          epsIntegralBStopMulti W v₀ aPrev κ signStop tValve tStopStart tHzn p.2.2)
      epsFilter3 (𝓝 (expectedPenaltyBQuadApprox W v₀ aPrev κ tValve tHzn)) := by
  rw [expectedPenaltyBQuadApprox_eq_play_add_middle_add_stop W ht1.le ht2.le hband.le ht3
    hA hPlay hStop hW]
  have hP := tendsto_epsIntegralBPlaySplitMulti W (v₀ := v₀) hσ₁ hσ₂ ht1 ht2 htExt
    hderiv₁ hderiv₂ hW
  have hM := (tendsto_epsIntegralBBandMulti W hv hσ₁ hσStop ht1.le
    (le_trans ht1.le ht2.le) hband hA hStopSub hPlaySub hderivBandPlay hderivStop hW).comp
    tendsto_epsFilter3_proj3
  have hS := (tendsto_epsIntegralBStopMulti W hv hσStop ht1.le hA hderivStop hW
    (t₀ := tStopStart) (tHzn := tHzn)).comp tendsto_epsFilter3_proj3
  exact (hP.add hM).add hS

/-- Single-parameter diagonal specialization `ε₁ = ε₂ = ε₅ = ε` of `epsIntegralBPlayMulti`. -/
noncomputable def epsIntegralBPlay
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve tHzn ε : ℝ) : ℝ :=
  epsIntegralBPlayMulti W v₀ aPrev κ signBranch tValve tHzn ε ε ε

/-- Definitional unfolding of `epsIntegralBPlay`. -/
theorem epsIntegralBPlay_def (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve tHzn ε : ℝ) :
    epsIntegralBPlay W v₀ aPrev κ signBranch tValve tHzn ε =
      (∫ t in ε..tValve, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ (t - ε) t), W t s * derivTauBPlay v₀ aPrev κ signBranch t s) +
      (∫ t in (tValve + ε)..tHzn, ∫ s in (approxSigmaBPlay v₀ aPrev κ 0 t)..
        (approxSigmaBPlay v₀ aPrev κ tValve t),
        W t s * derivTauBPlay v₀ aPrev κ signBranch t s) := rfl

/-- Convergence as `ε → 0⁺` (`𝓝[>] 0`) of `epsIntegralBPlay` to `expectedPenaltyBPlay`. -/
theorem tendsto_eps_integral_BPlay (W : ℝ → ℝ → ℝ) {v₀ aPrev κ signBranch tValve tHzn : ℝ}
    (hσ : signBranch ^ 2 = 1) (ht1 : 0 < tValve) (ht2 : tValve < tHzn)
    (hderiv : ∀ t ∈ Icc 0 tHzn, ∀ tFail ∈ Ioo 0 (min t tValve),
      0 < signBranch * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (epsIntegralBPlay W v₀ aPrev κ signBranch tValve tHzn) (𝓝[>] 0)
      (𝓝 (expectedPenaltyBPlay W v₀ aPrev κ tValve tHzn)) := by
  have heq : (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlayMulti W v₀ aPrev κ signBranch tValve tHzn p.1 p.2.1 p.2.2) ∘
        (fun ε : ℝ => (ε, ε, ε)) =
      epsIntegralBPlay W v₀ aPrev κ signBranch tValve tHzn :=
    funext fun _ => rfl
  rw [← heq]
  exact (tendsto_epsIntegralBPlayMulti W hσ ht1 ht2 hderiv hW).comp tendsto_diag_epsFilter3

/-- Single-parameter regularized spatial pushforward integral over `B_■`. -/
noncomputable def epsIntegralBStop
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve t₀ tHzn ε : ℝ) : ℝ :=
  epsIntegralBStopMulti W v₀ aPrev κ signBranch tValve t₀ tHzn ε

/-- Definitional unfolding of `epsIntegralBStop`. -/
theorem epsIntegralBStop_def (W : ℝ → ℝ → ℝ) (v₀ aPrev κ signBranch tValve t₀ tHzn ε : ℝ) :
    epsIntegralBStop W v₀ aPrev κ signBranch tValve t₀ tHzn ε =
      ∫ t in (t₀ + ε)..tHzn, ∫ s in (sigmaBStop v₀ aPrev κ 0)..(sigmaBStop v₀ aPrev κ tValve),
        W t s * derivTauBStop v₀ aPrev κ signBranch s := rfl

/-- Convergence as `ε → 0⁺` (`𝓝[>] 0`) of `epsIntegralBStop` to `expectedPenaltyBStop`. -/
theorem tendsto_eps_integral_BStop (W : ℝ → ℝ → ℝ) {v₀ aPrev κ signBranch tValve t₀ tHzn : ℝ}
    (hv : 0 < v₀) (hσ : signBranch ^ 2 = 1) (htv : 0 ≤ tValve)
    (hA : ∀ tFail ∈ Icc 0 tValve, aPrev + κ * tFail < 0)
    (hderiv : ∀ tFail ∈ Ioo 0 tValve, signBranch * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (epsIntegralBStop W v₀ aPrev κ signBranch tValve t₀ tHzn) (𝓝[>] 0)
      (𝓝 (expectedPenaltyBStop W v₀ aPrev κ tValve t₀ tHzn)) :=
  tendsto_epsIntegralBStopMulti W hv hσ htv hA hderiv hW

/-- Combined `ε → 0⁺` (`𝓝[>] 0`) convergence on `B = B_▶ ∪ B_■` splitting at `tSplit`. -/
theorem tendsto_eps_integral_B (W : ℝ → ℝ → ℝ) {v₀ aPrev κ signPlay signStop tValve tSplit tHzn : ℝ}
    (hv : 0 < v₀) (hσPlay : signPlay ^ 2 = 1) (hσStop : signStop ^ 2 = 1)
    (ht1 : 0 < tValve) (ht2 : tValve < tSplit)
    (hderivPlay : ∀ t ∈ Icc 0 tSplit, ∀ tFail ∈ Ioo 0 (min t tValve),
      0 < signPlay * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t))
    (hA : ∀ tFail ∈ Icc 0 tValve, aPrev + κ * tFail < 0)
    (hderivStop : ∀ tFail ∈ Ioo 0 tValve, signStop * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0)
    (hW : Continuous (Function.uncurry W)) :
    Tendsto (fun ε : ℝ => epsIntegralBPlay W v₀ aPrev κ signPlay tValve tSplit ε +
      epsIntegralBStop W v₀ aPrev κ signStop tValve tSplit tHzn ε) (𝓝[>] 0)
      (𝓝 (expectedPenaltyBPlay W v₀ aPrev κ tValve tSplit +
        expectedPenaltyBStop W v₀ aPrev κ tValve tSplit tHzn)) :=
  (tendsto_eps_integral_BPlay W hσPlay ht1 ht2 hderivPlay hW).add
    (tendsto_eps_integral_BStop W hv hσStop ht1.le hA hderivStop hW)

end Papers.arxiv_2405_08401
