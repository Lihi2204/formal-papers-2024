module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Covering.AsymptoticallyDoubling
public import Mathlib.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.MeasurableSelection

/-!
# Basic Definitions and Foundational Optimal-Transport Lemmas

This module provides the shared measure-theoretic and optimal-transport infrastructure for
Shucheng Li, Mattia Magnabosco, and Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

- Local doubling in the pointwise-neighborhood sense of the paper (`IsLocallyDoublingMeasure`) and
  its bridge to `MeasureTheory.IsAsymptoticallyDoubling` and open-ball Lebesgue density.
- Optimal transport plan predicates (`HasOptimalTransportPlan`, `IsInducedByMap`).
- The diagonal-nonconcentration lemma for the squared disintegration measure
  `η = ∫ (π_x × π_x) dμ(x)` (`diagProdMeasure`, `diagProdMeasure_diagonal_lt_one_of_not_induced`,
  Lemma `lem:NotConcDiag`).
- Optimality and non-determinism preservation under restriction to closed balls
  (`isOptimalCoupling_restrict_closedBall`, `exists_restrict_closedBall_not_isInducedByMap`,
  Lemma `lem:RestrictOptimal`).
- Uniqueness of optimal transport plans and Monge maps once every optimal plan is induced by a
  map (`unique_optimalCoupling_and_mongeMap_of_all_induced`).

## Main declarations

- `Papers.arxiv_2410_22567.IsLocallyDoublingMeasure`
- `Papers.arxiv_2410_22567.ae_tendsto_openBall_density`
- `Papers.arxiv_2410_22567.HasOptimalTransportPlan`
- `Papers.arxiv_2410_22567.IsInducedByMap`
- `Papers.arxiv_2410_22567.diagProdMeasure`
- `Papers.arxiv_2410_22567.isProbabilityMeasure_diagProdMeasure`
- `Papers.arxiv_2410_22567.diagProdMeasure_diagonal_lt_one_of_not_induced`
- `Papers.arxiv_2410_22567.isOptimalCoupling_restrict_closedBall`
- `Papers.arxiv_2410_22567.exists_restrict_closedBall_not_isInducedByMap`
- `Papers.arxiv_2410_22567.unique_optimalCoupling_and_mongeMap_of_all_induced`

## Source correspondence

- `main.tex` (`arXiv:2410.22567`):
  - Section 1 (Introduction, locally doubling definition, lines 205–209):
    `IsLocallyDoublingMeasure`.
  - Section 1 (`\label{prop:cmonotonicity}`, lines 232–235):
    `TauCeti.IsOptimalCoupling.exists_isCyclicallyMonotone_of_lowerSemicontinuous`.
  - Section 2 (`\label{lem:NotConcDiag}`, lines 432–444): `diagProdMeasure`,
    `isProbabilityMeasure_diagProdMeasure`,
    `diagProdMeasure_diagonal_lt_one_of_not_induced`.
  - Section 2 (`\label{lem:RestrictOptimal}`, lines 449–475):
    `isOptimalCoupling_restrict_closedBall`,
    `exists_restrict_closedBall_not_isInducedByMap`.
  - Section 2 (uniqueness argument at start of Proof of `\label{thm: LMTC -> !OTM}`,
    lines 486–490): `unique_optimalCoupling_and_mongeMap_of_all_induced`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22567

/-! ### 1. Locally Doubling Measures and Open-Ball Lebesgue Density -/

section LocallyDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A Borel measure `m` on a metric space `X` is *locally doubling* if around every point
`x₀ ∈ X` there exist `R > 0` and `C > 0` such that `m (B(x, 2r)) ≤ C · m (B(x, r))` whenever
`B(x, 2r) ⊆ B(x₀, R)` and `r > 0`. -/
def IsLocallyDoublingMeasure (m : Measure X) : Prop :=
  ∀ x₀ : X, ∃ R > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (x : X) (r : ℝ), 0 < r → ball x (2 * r) ⊆ ball x₀ R →
      m (ball x (2 * r)) ≤ ENNReal.ofReal C * m (ball x r)

/-- Definitional unfolding of `IsLocallyDoublingMeasure`. -/
theorem isLocallyDoublingMeasure_def (m : Measure X) :
    IsLocallyDoublingMeasure m =
      (∀ x₀ : X, ∃ R > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ (x : X) (r : ℝ), 0 < r → ball x (2 * r) ⊆ ball x₀ R →
          m (ball x (2 * r)) ≤ ENNReal.ofReal C * m (ball x r)) := rfl

/-- Characterization of `IsLocallyDoublingMeasure`. -/
@[simp]
theorem isLocallyDoublingMeasure_iff {m : Measure X} :
    IsLocallyDoublingMeasure m ↔
      ∀ x₀ : X, ∃ R > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ (x : X) (r : ℝ), 0 < r → ball x (2 * r) ⊆ ball x₀ R →
          m (ball x (2 * r)) ≤ ENNReal.ofReal C * m (ball x r) := Iff.rfl

/-- Every uniformly locally doubling measure in Mathlib's sense is locally doubling. -/
theorem IsUnifLocDoublingMeasure.isLocallyDoublingMeasure (m : Measure X)
    [IsUnifLocDoublingMeasure m] : IsLocallyDoublingMeasure m := by
  let C : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf m 4
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one
    (by exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf m 4)
  let R : ℝ := IsUnifLocDoublingMeasure.scalingScaleOf m 4
  have hR_pos : 0 < R := IsUnifLocDoublingMeasure.scalingScaleOf_pos m 4
  intro x₀
  refine ⟨R, hR_pos, (C : ℝ), hC_pos, fun x r hr hsub ↦ ?_⟩
  by_cases hle : r / 2 ≤ R
  · have hstep : m (closedBall x (4 * (r / 2))) ≤ (C : ℝ≥0∞) * m (closedBall x (r / 2)) :=
      IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul m ⟨by norm_num, le_rfl⟩ hle
    rw [show (4 : ℝ) * (r / 2) = 2 * r by ring, ← ENNReal.ofReal_coe_nnreal] at hstep
    exact (measure_mono ball_subset_closedBall).trans <|
      hstep.trans (mul_le_mul_of_nonneg_left
        (measure_mono (closedBall_subset_ball (by linarith))) zero_le)
  · push Not at hle
    have hx_in : x ∈ ball x₀ R := hsub (mem_ball_self (by linarith))
    have hsub_r : ball x (2 * r) ⊆ ball x r := fun y hy ↦ by
      rw [mem_ball]
      have hy0 : dist y x₀ < R := hsub hy
      have hx0 : dist x x₀ < R := hx_in
      calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
        _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
        _ < R + R := add_lt_add hy0 hx0
        _ < r := by linarith
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf m 4
    calc m (ball x (2 * r)) ≤ m (ball x r) := measure_mono hsub_r
      _ = 1 * m (ball x r) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (C : ℝ) * m (ball x r) := mul_le_mul_left h1 _

/-- Every globally doubling measure is locally doubling. -/
theorem IsDoublingMeasure.isLocallyDoublingMeasure (m : Measure X) [IsDoublingMeasure m] :
    IsLocallyDoublingMeasure m :=
  IsUnifLocDoublingMeasure.isLocallyDoublingMeasure m

/-- Local doubling yields a small-scale closed-ball doubling inequality at every point `x₀`. -/
theorem IsLocallyDoublingMeasure.closedBall_two_mul_le {m : Measure X}
    (hm : IsLocallyDoublingMeasure m) (x₀ : X) :
    ∃ (C : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
      m (closedBall x₀ (2 * r)) ≤ (C : ℝ≥0∞) * m (closedBall x₀ r) := by
  obtain ⟨R, hR, C, hC, hdoub⟩ := hm x₀
  let C2 : ℝ≥0 := ⟨C * C, by positivity⟩
  refine ⟨C2, R / 5, by positivity, fun r ⟨hr, hrR⟩ ↦ ?_⟩
  have h1 : m (ball x₀ (2 * (2 * r))) ≤ ENNReal.ofReal C * m (ball x₀ (2 * r)) :=
    hdoub x₀ (2 * r) (by linarith) (ball_subset_ball (by linarith))
  have h2 : m (ball x₀ (2 * r)) ≤ ENNReal.ofReal C * m (ball x₀ r) :=
    hdoub x₀ r hr (ball_subset_ball (by linarith))
  have hcb1 : m (closedBall x₀ (2 * r)) ≤ m (ball x₀ (2 * (2 * r))) :=
    measure_mono (closedBall_subset_ball (by linarith))
  have hcb2 : m (ball x₀ r) ≤ m (closedBall x₀ r) := measure_mono ball_subset_closedBall
  have hCC : ENNReal.ofReal C * ENNReal.ofReal C = (C2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_coe_nnreal]
    rfl
  calc m (closedBall x₀ (2 * r))
      ≤ m (ball x₀ (2 * (2 * r))) := hcb1
    _ ≤ ENNReal.ofReal C * m (ball x₀ (2 * r)) := h1
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * m (ball x₀ r)) := mul_le_mul_right h2 _
    _ = (C2 : ℝ≥0∞) * m (ball x₀ r) := by rw [← mul_assoc, hCC]
    _ ≤ (C2 : ℝ≥0∞) * m (closedBall x₀ r) := mul_le_mul_right hcb2 _

/-- A locally finite locally doubling Borel measure on a separable pseudometric space is
asymptotically doubling (`MeasureTheory.IsAsymptoticallyDoubling`). -/
theorem IsLocallyDoublingMeasure.isAsymptoticallyDoubling [SeparableSpace X]
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m) :
    IsAsymptoticallyDoubling m := by
  rw [isAsymptoticallyDoubling_iff_ae_exists]
  filter_upwards [m.support_mem_ae] with x hx
  refine ⟨?_, hm.closedBall_two_mul_le x⟩
  obtain ⟨U, hxU, hU_open, hU_fin⟩ := m.exists_isOpen_measure_lt_top x
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU_open x hxU
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
  refine ⟨?_, lt_of_le_of_lt (measure_mono ((closedBall_subset_ball hr_lt).trans hr₀U)) hU_fin⟩
  exact lt_of_lt_of_le ((Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr_pos))
    (measure_mono ball_subset_closedBall)

/-- **Open-ball Lebesgue density theorem** for a locally finite locally doubling Borel measure on
a separable pseudometric space: for any subset `S : Set X` (not necessarily measurable), for
`m`-almost every `x ∈ S`, `m (S ∩ B(x, r)) / m (B(x, r)) → 1` as `r → 0⁺`. -/
theorem ae_tendsto_openBall_density [SeparableSpace X] [BorelSpace X]
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m) (S : Set X) :
    ∀ᵐ x ∂m, x ∈ S →
      Tendsto (fun r : ℝ ↦ m (S ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let cov := m.finiteSpanningSetsInOpen'
  have hpiece : ∀ n : ℕ, ∀ᵐ x ∂m, x ∈ cov.set n → x ∈ S →
      Tendsto (fun r : ℝ ↦ m (S ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro n
    have hUn_open : IsOpen (cov.set n) := cov.set_mem n
    set mₙ : Measure X := m.restrict (cov.set n)
    have : IsFiniteMeasure mₙ := ⟨by simp [mₙ, cov.finite n]⟩
    have hmₙ_ad : IsAsymptoticallyDoubling mₙ := by
      rw [isAsymptoticallyDoubling_iff_ae_exists]
      have h_ae := (isAsymptoticallyDoubling_iff_ae_exists.mp hm.isAsymptoticallyDoubling)
      have h_ac : mₙ ≪ m := Measure.restrict_le_self.absolutelyContinuous
      filter_upwards [h_ac.ae_le h_ae, ae_restrict_mem hUn_open.measurableSet] with x hx hxU
      obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hUn_open x hxU
      have heq : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), mₙ (closedBall x r) = m (closedBall x r) := by
        filter_upwards [Ioo_mem_nhdsGT hrU] with r ⟨_, hr⟩
        rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
          inter_eq_left.mpr ((closedBall_subset_ball hr).trans hballU)]
      refine ⟨?_, ?_⟩
      · filter_upwards [hx.1, heq] with r hr hreq; rwa [hreq]
      · obtain ⟨C, R, hR, hdoub⟩ := hx.2
        refine ⟨C, min R (rU / 2), lt_min hR (half_pos hrU), fun r ⟨hr0, hrmin⟩ ↦ ?_⟩
        have hrR : r < R := lt_of_lt_of_le hrmin (min_le_left _ _)
        have h2rU : 2 * r < rU := by linarith [lt_of_lt_of_le hrmin (min_le_right R (rU / 2))]
        rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
          inter_eq_left.mpr ((closedBall_subset_ball h2rU).trans hballU),
          Measure.restrict_apply isClosed_closedBall.measurableSet,
          inter_eq_left.mpr ((closedBall_subset_ball (by linarith)).trans hballU)]
        exact hdoub r ⟨hr0, hrR⟩
    have hcb_ae := ae_tendsto_closedBall_density hmₙ_ad (fun y t ↦ measure_lt_top mₙ _) S
    have hcb_m : ∀ᵐ x ∂m, x ∈ cov.set n → x ∈ S →
        Tendsto (fun r : ℝ ↦ mₙ (S ∩ closedBall x r) / mₙ (closedBall x r))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rwa [ae_restrict_iff' hUn_open.measurableSet] at hcb_ae
    filter_upwards [hcb_m, m.support_mem_ae] with x hx_cb hx_supp hxU hxS
    have hcb := hx_cb hxU hxS
    obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hUn_open x hxU
    obtain ⟨R, hR, C, hC, hdoub⟩ := hm x
    set T : Set X := toMeasurable mₙ S
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable mₙ S
    have h_mₙ_eq : ∀ {A : Set X}, MeasurableSet A → mₙ (S ∩ A) = mₙ (T ∩ A) := fun hA ↦
      (Measure.measure_toMeasurable_inter_of_sfinite hA S).symm
    have h_compl_tend : Tendsto (fun r : ℝ ↦ mₙ (Tᶜ ∩ closedBall x r) / mₙ (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h_sub : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          mₙ (Tᶜ ∩ closedBall x r) / mₙ (closedBall x r) =
            1 - mₙ (S ∩ closedBall x r) / mₙ (closedBall x r) := by
        filter_upwards [Ioo_mem_nhdsGT hrU] with r ⟨hr0, hr_lt⟩
        have hpos : 0 < mₙ (closedBall x r) := by
          rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
            inter_eq_left.mpr ((closedBall_subset_ball hr_lt).trans hballU)]
          exact lt_of_lt_of_le
            ((Measure.mem_support_iff_forall x).mp hx_supp _ (ball_mem_nhds x hr0))
            (measure_mono ball_subset_closedBall)
        have hfin : mₙ (closedBall x r) ≠ ⊤ := measure_ne_top mₙ _
        have hsplit : mₙ (T ∩ closedBall x r) + mₙ (Tᶜ ∩ closedBall x r) =
            mₙ (closedBall x r) := by
          rw [inter_comm T, inter_comm Tᶜ]
          exact measure_inter_add_sdiff (closedBall x r) hT_meas
        rw [h_mₙ_eq isClosed_closedBall.measurableSet, ← ENNReal.div_self hpos.ne' hfin,
          ← ENNReal.sub_div (fun _ _ ↦ hpos.ne')]
        congr 1
        exact (ENNReal.sub_eq_of_eq_add_rev
          (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)) hsplit.symm).symm
      have h10 : Tendsto (fun r : ℝ ↦ (1 : ℝ≥0∞) - mₙ (S ∩ closedBall x r) / mₙ (closedBall x r))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds hcb (Or.inl ENNReal.one_ne_top)
      rw [tsub_self] at h10
      exact h10.congr' (h_sub.mono fun r hr ↦ hr.symm)
    have h_open_compl : Tendsto (fun r : ℝ ↦ mₙ (Tᶜ ∩ ball x r) / mₙ (ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h_upper : Tendsto
          (fun r : ℝ ↦ ENNReal.ofReal C * (mₙ (Tᶜ ∩ closedBall x r) / mₙ (closedBall x r)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_compl_tend
          (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hrU) (half_pos hR))] with r ⟨hr0, hr_lt⟩
      have hrU' : 2 * r < rU := by linarith [lt_of_lt_of_le hr_lt (min_le_left _ _)]
      have hrR' : 2 * r < R := by linarith [lt_of_lt_of_le hr_lt (min_le_right _ _)]
      have hball_eq : mₙ (ball x r) = m (ball x r) := by
        rw [Measure.restrict_apply isOpen_ball.measurableSet,
          inter_eq_left.mpr ((ball_subset_ball (by linarith)).trans hballU)]
      have hcb_eq : mₙ (closedBall x r) = m (closedBall x r) := by
        rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
          inter_eq_left.mpr ((closedBall_subset_ball (by linarith)).trans hballU)]
      have hdoub_cb : mₙ (closedBall x r) ≤ ENNReal.ofReal C * mₙ (ball x r) := by
        rw [hball_eq, hcb_eq]
        exact (measure_mono (closedBall_subset_ball (by linarith))).trans
          (hdoub x r hr0 (ball_subset_ball hrR'.le))
      have hball_pos : 0 < mₙ (ball x r) := by
        rw [hball_eq]; exact (Measure.mem_support_iff_forall x).mp hx_supp _ (ball_mem_nhds x hr0)
      have hcb_pos : 0 < mₙ (closedBall x r) :=
        lt_of_lt_of_le hball_pos (measure_mono ball_subset_closedBall)
      have hcb_fin : mₙ (closedBall x r) ≠ ⊤ := measure_ne_top mₙ _
      have hball_fin : mₙ (ball x r) ≠ ⊤ := measure_ne_top mₙ _
      have hnum : mₙ (Tᶜ ∩ ball x r) ≤ mₙ (Tᶜ ∩ closedBall x r) :=
        measure_mono (inter_subset_inter_right Tᶜ ball_subset_closedBall)
      rw [ENNReal.div_le_iff hball_pos.ne' hball_fin]
      rw [div_eq_mul_inv, mul_right_comm, ← mul_assoc, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hcb_pos.ne') (Or.inl hcb_fin)]
      calc mₙ (Tᶜ ∩ ball x r) * mₙ (closedBall x r)
          ≤ mₙ (Tᶜ ∩ closedBall x r) * (ENNReal.ofReal C * mₙ (ball x r)) :=
            mul_le_mul' hnum hdoub_cb
        _ = ENNReal.ofReal C * mₙ (ball x r) * mₙ (Tᶜ ∩ closedBall x r) := by ring
    have h_eq_eventually : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        m (S ∩ ball x r) / m (ball x r) = 1 - mₙ (Tᶜ ∩ ball x r) / mₙ (ball x r) := by
      filter_upwards [Ioo_mem_nhdsGT hrU] with r ⟨hr0, hr_lt⟩
      have hsubU : ball x r ⊆ cov.set n := (ball_subset_ball hr_lt.le).trans hballU
      have hball_eq : mₙ (ball x r) = m (ball x r) := by
        rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hsubU]
      have hS_eq : mₙ (S ∩ ball x r) = m (S ∩ ball x r) := by
        rw [Measure.restrict_apply' hUn_open.measurableSet,
          inter_eq_left.mpr (inter_subset_right.trans hsubU)]
      have hball_pos : 0 < mₙ (ball x r) := by
        rw [hball_eq]; exact (Measure.mem_support_iff_forall x).mp hx_supp _ (ball_mem_nhds x hr0)
      have hball_fin : mₙ (ball x r) ≠ ⊤ := measure_ne_top mₙ _
      have hsplit : mₙ (T ∩ ball x r) + mₙ (Tᶜ ∩ ball x r) = mₙ (ball x r) := by
        rw [inter_comm T, inter_comm Tᶜ]
        exact measure_inter_add_sdiff (ball x r) hT_meas
      rw [← hS_eq, ← hball_eq, h_mₙ_eq isOpen_ball.measurableSet,
        ← ENNReal.div_self hball_pos.ne' hball_fin, ← ENNReal.sub_div (fun _ _ ↦ hball_pos.ne')]
      congr 1
      exact (ENNReal.sub_eq_of_eq_add
        (ne_top_of_le_ne_top hball_fin (measure_mono inter_subset_right)) hsplit.symm).symm
    have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ≥0∞) - mₙ (Tᶜ ∩ ball x r) / mₙ (ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h_open_compl (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    exact h1.congr' (h_eq_eventually.mono fun r hr ↦ hr.symm)
  filter_upwards [ae_all_iff.mpr hpiece] with x hx hxS
  obtain ⟨n, hn⟩ := mem_iUnion.mp (cov.spanning ▸ mem_univ x)
  exact hx n hn hxS

/-- Open-ball Lebesgue density theorem: if `m S > 0` for a locally finite locally doubling Borel
measure `m` on a separable pseudometric space, then there exists `x ∈ S` such that
`m (S ∩ B(x, r)) / m (B(x, r)) → 1` as `r → 0⁺`. -/
theorem exists_openBall_density_point [SeparableSpace X] [BorelSpace X]
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m)
    {S : Set X} (hS : 0 < m S) :
    ∃ x ∈ S, Tendsto (fun r : ℝ ↦ m (S ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  by_contra h
  push Not at h
  have hzero : m S = 0 := by
    have hae := ae_tendsto_openBall_density hm S
    have hsub : S ⊆ {x | ¬ (x ∈ S →
        Tendsto (fun r : ℝ ↦ m (S ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1))} :=
      fun x hx hx' ↦ h x hx (hx' hx)
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hS.ne' hzero

/-- **Open-ball Lebesgue density theorem for asymptotically doubling finite Borel measures**:
if `μ` is a finite asymptotically doubling Borel measure on a pseudometric space, then for any
subset `S : Set X`, for `μ`-almost every `x ∈ S`, `μ (S ∩ B(x, r)) / μ (B(x, r)) → 1` as
`r → 0⁺`. -/
theorem ae_tendsto_openBall_density_of_isAsymptoticallyDoubling [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsAsymptoticallyDoubling μ) (S : Set X) :
    ∀ᵐ x ∂μ, x ∈ S →
      Tendsto (fun r : ℝ ↦ μ (S ∩ ball x r) / μ (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcb_ae := ae_tendsto_closedBall_density hμ (fun _ _ ↦ measure_lt_top μ _) S
  have had_ae := isAsymptoticallyDoubling_iff_ae_exists.mp hμ
  set T : Set X := toMeasurable μ S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ S
  have h_eq : ∀ {A : Set X}, MeasurableSet A → μ (S ∩ A) = μ (T ∩ A) := fun hA ↦
    (Measure.measure_toMeasurable_inter_of_sfinite hA S).symm
  filter_upwards [hcb_ae, had_ae] with x hx_cb ⟨hpos_cb, C, R, hR, hdoub⟩ hxS
  have hcb := hx_cb hxS
  have h_compl_tend : Tendsto (fun r : ℝ ↦ μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_sub : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r) =
          1 - μ (S ∩ closedBall x r) / μ (closedBall x r) := by
      filter_upwards [hpos_cb] with r ⟨hpos, hfin⟩
      have hsplit : μ (T ∩ closedBall x r) + μ (Tᶜ ∩ closedBall x r) = μ (closedBall x r) := by
        rw [inter_comm T, inter_comm Tᶜ]
        exact measure_inter_add_sdiff (closedBall x r) hT_meas
      rw [h_eq isClosed_closedBall.measurableSet, ← ENNReal.div_self hpos.ne' hfin.ne,
        ← ENNReal.sub_div (fun _ _ ↦ hpos.ne')]
      congr 1
      exact (ENNReal.sub_eq_of_eq_add_rev
        (ne_top_of_le_ne_top hfin.ne (measure_mono inter_subset_right)) hsplit.symm).symm
    have h10 : Tendsto (fun r : ℝ ↦ (1 : ℝ≥0∞) - μ (S ∩ closedBall x r) / μ (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hcb (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h10
    exact h10.congr' (h_sub.mono fun r hr ↦ hr.symm)
  have hpos_half : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < μ (closedBall x (r / 2)) := by
    have h_half_tend : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun r : ℝ ↦ r / 2) 0 :=
          (continuous_id.div_const (2 : ℝ)).continuousAt
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using half_pos hr
    exact (h_half_tend.eventually hpos_cb).mono fun _ h ↦ h.1
  have h_open_compl : Tendsto (fun r : ℝ ↦ μ (Tᶜ ∩ ball x r) / μ (ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_upper : Tendsto
        (fun r : ℝ ↦ (C : ℝ≥0∞) * (μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_compl_tend (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos zero_lt_two hR), hpos_half] with r ⟨hr0, hr2R⟩ hphalf
    have hball_pos : 0 < μ (ball x r) :=
      lt_of_lt_of_le hphalf (measure_mono (closedBall_subset_ball (by linarith)))
    have hcb_pos : 0 < μ (closedBall x r) :=
      lt_of_lt_of_le hball_pos (measure_mono ball_subset_closedBall)
    have hcb_fin : μ (closedBall x r) ≠ ⊤ := measure_ne_top μ _
    have hball_fin : μ (ball x r) ≠ ⊤ := measure_ne_top μ _
    have hdoub_cb : μ (closedBall x r) ≤ (C : ℝ≥0∞) * μ (ball x r) := by
      have h2 := hdoub (r / 2) ⟨half_pos hr0, by linarith⟩
      rw [show (2 : ℝ) * (r / 2) = r by ring] at h2
      exact h2.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball (by linarith))) _)
    have hnum : μ (Tᶜ ∩ ball x r) ≤ μ (Tᶜ ∩ closedBall x r) :=
      measure_mono (inter_subset_inter_right Tᶜ ball_subset_closedBall)
    rw [ENNReal.div_le_iff hball_pos.ne' hball_fin, div_eq_mul_inv, mul_right_comm, ← mul_assoc,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hcb_pos.ne') (Or.inl hcb_fin)]
    calc μ (Tᶜ ∩ ball x r) * μ (closedBall x r)
        ≤ μ (Tᶜ ∩ closedBall x r) * ((C : ℝ≥0∞) * μ (ball x r)) := mul_le_mul' hnum hdoub_cb
      _ = (C : ℝ≥0∞) * μ (ball x r) * μ (Tᶜ ∩ closedBall x r) := by ring
  have h_eq_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (S ∩ ball x r) / μ (ball x r) = 1 - μ (Tᶜ ∩ ball x r) / μ (ball x r) := by
    filter_upwards [self_mem_nhdsWithin, hpos_half] with r hr0 hphalf
    have hball_pos : 0 < μ (ball x r) :=
      lt_of_lt_of_le hphalf (measure_mono (closedBall_subset_ball (by linarith [mem_Ioi.mp hr0])))
    have hball_fin : μ (ball x r) ≠ ⊤ := measure_ne_top μ _
    have hsplit : μ (T ∩ ball x r) + μ (Tᶜ ∩ ball x r) = μ (ball x r) := by
      rw [inter_comm T, inter_comm Tᶜ]
      exact measure_inter_add_sdiff (ball x r) hT_meas
    rw [h_eq isOpen_ball.measurableSet, ← ENNReal.div_self hball_pos.ne' hball_fin,
      ← ENNReal.sub_div (fun _ _ ↦ hball_pos.ne')]
    congr 1
    exact (ENNReal.sub_eq_of_eq_add
      (ne_top_of_le_ne_top hball_fin (measure_mono inter_subset_right)) hsplit.symm).symm
  have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ≥0∞) - μ (Tᶜ ∩ ball x r) / μ (ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h_open_compl (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  exact h1.congr' (h_eq_ev.mono fun r hr ↦ hr.symm)

end LocallyDoubling

/-! ### 2. Optimal Transport Plan Predicates and Uniqueness -/

section OptimalTransportDefs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `HasOptimalTransportPlan c μ ν` states that the Kantorovich problem has a finite optimal
transport cost and attains it at some optimal coupling (corresponding to `OptPlans(μ, ν) ≠ ∅`
in `arXiv:2410.22567`). -/
def HasOptimalTransportPlan (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : Prop :=
  transportCost c μ ν ≠ ∞ ∧ ∃ π : Measure (X × Y), IsOptimalCoupling c π μ ν

/-- Definitional unfolding of `HasOptimalTransportPlan`. -/
theorem hasOptimalTransportPlan_def (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    HasOptimalTransportPlan c μ ν =
      (transportCost c μ ν ≠ ∞ ∧ ∃ π : Measure (X × Y), IsOptimalCoupling c π μ ν) := rfl

/-- Characterization of `HasOptimalTransportPlan`. -/
@[simp]
theorem hasOptimalTransportPlan_iff {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} :
    HasOptimalTransportPlan c μ ν ↔
      transportCost c μ ν ≠ ∞ ∧ ∃ π : Measure (X × Y), IsOptimalCoupling c π μ ν := Iff.rfl

/-- A transport plan `π` on `X × Y` is *induced by a map* (with respect to source `μ`) if there
exists a `μ`-a.e. measurable map `T : X → Y` such that `π = graphPlan T μ = (id, T)_# μ`. -/
def IsInducedByMap (π : Measure (X × Y)) (μ : Measure X) : Prop :=
  ∃ T : X → Y, AEMeasurable T μ ∧ π = graphPlan T μ

/-- Definitional unfolding of `IsInducedByMap`. -/
theorem isInducedByMap_def (π : Measure (X × Y)) (μ : Measure X) :
    IsInducedByMap π μ = ∃ T : X → Y, AEMeasurable T μ ∧ π = graphPlan T μ := rfl

/-- Characterization of `IsInducedByMap`. -/
@[simp]
theorem isInducedByMap_iff {π : Measure (X × Y)} {μ : Measure X} :
    IsInducedByMap π μ ↔ ∃ T : X → Y, AEMeasurable T μ ∧ π = graphPlan T μ := Iff.rfl

/-- If a coupling `π` of `μ` and `ν` is induced by a map `T`, then `T` pushes `μ` to `ν`. -/
theorem hasLaw_of_isCoupling_eq_graphPlan {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsCoupling π μ ν) {T : X → Y} (hT : AEMeasurable T μ) (hgraph : π = graphPlan T μ) :
    HasLaw T ν μ :=
  (isCoupling_graphPlan_iff hT).mp (hgraph ▸ hπ)

/-- **Uniqueness from determinism of all optimal plans**: if `OptPlans(μ, ν)` is nonempty and
every optimal coupling `π ∈ OptPlans(μ, ν)` is induced by a map, then there is a unique optimal
coupling `π`, and it is induced by a `μ`-a.e. unique optimal transport map `T` solving both the
Kantorovich and Monge problems. (First paragraph of the proof of Theorem `thm: LMTC -> !OTM`.) -/
theorem unique_optimalCoupling_and_mongeMap_of_all_induced [MeasurableEq Y]
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) {μ : Measure X} {ν : Measure Y}
    (hopt : HasOptimalTransportPlan c μ ν)
    (hall : ∀ π, IsOptimalCoupling c π μ ν → IsInducedByMap π μ) :
    (∃! π : Measure (X × Y), IsOptimalCoupling c π μ ν) ∧
      ∃ T : X → Y, IsKantorovichOptimalTransportMap c μ ν T ∧
        IsMongeMinimizer c μ ν T ∧
        (∀ π, IsOptimalCoupling c π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → Y, IsMongeMinimizer c μ ν S → S =ᵐ[μ] T) := by
  obtain ⟨_, π₀, hπ₀⟩ := hopt
  obtain ⟨T₀, hT₀_meas, hπ₀_graph⟩ := hall π₀ hπ₀
  have hT₀_law : HasLaw T₀ ν μ := hasLaw_of_isCoupling_eq_graphPlan hπ₀.toIsCoupling hT₀_meas
    hπ₀_graph
  have hT₀_kopt : IsKantorovichOptimalTransportMap c μ ν T₀ :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT₀_law
      hc.aemeasurable).mpr (hπ₀_graph ▸ hπ₀)
  have huniq_plan : ∀ π, IsOptimalCoupling c π μ ν → π = π₀ := by
    intro π₁ hπ₁
    obtain ⟨T₁, hT₁_meas, hπ₁_graph⟩ := hall π₁ hπ₁
    have hsum : IsOptimalCoupling c (π₀ + π₁) (μ + μ) (ν + ν) := hπ₀.add hπ₁
    have hhalf : IsOptimalCoupling c ((2⁻¹ : ℝ≥0∞) • (π₀ + π₁)) μ ν := by
      have h := hsum.smul (a := (2⁻¹ : ℝ≥0∞)) (ENNReal.inv_ne_top.mpr two_ne_zero)
      have h2μ : (2⁻¹ : ℝ≥0∞) • (μ + μ) = μ := by
        rw [← two_smul ℝ≥0∞ μ, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_smul]
      have h2ν : (2⁻¹ : ℝ≥0∞) • (ν + ν) = ν := by
        rw [← two_smul ℝ≥0∞ ν, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_smul]
      rwa [h2μ, h2ν] at h
    obtain ⟨T₂, hT₂_meas, hhalf_graph⟩ := hall _ hhalf
    have hac₀ : π₀ ≪ graphPlan T₂ μ := by
      rw [← hhalf_graph]
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      simp only [smul_apply, smul_eq_mul, add_apply, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at h0
      exact h0.1
    have hac₁ : π₁ ≪ graphPlan T₂ μ := by
      rw [← hhalf_graph]
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      simp only [smul_apply, smul_eq_mul, add_apply, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at h0
      exact h0.2
    have h0_eq : π₀ = graphPlan T₂ μ := by
      have h := eq_graphPlan_of_absolutelyContinuous hT₂_meas hac₀
      rwa [hπ₀.toIsCoupling.fst_eq] at h
    have h1_eq : π₁ = graphPlan T₂ μ := by
      have h := eq_graphPlan_of_absolutelyContinuous hT₂_meas hac₁
      rwa [hπ₁.toIsCoupling.fst_eq] at h
    exact h1_eq.trans h0_eq.symm
  refine ⟨⟨π₀, hπ₀, huniq_plan⟩, T₀, hT₀_kopt, hT₀_kopt.isMongeMinimizer,
    fun π hπ ↦ (huniq_plan π hπ).trans hπ₀_graph, fun S hS ↦ ?_⟩
  have hS_kopt : IsKantorovichOptimalTransportMap c μ ν S :=
    isKantorovichOptimalTransportMap_iff.mpr ⟨hS, hT₀_kopt.mongeCost_eq_transportCost⟩
  have hS_plan : IsOptimalCoupling c (graphPlan S μ) μ ν :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hS.toHasLaw
      hc.aemeasurable).mp hS_kopt
  exact (graphPlan_eq_graphPlan_iff hS.toHasLaw.aemeasurable hT₀_meas).mp
    ((huniq_plan _ hS_plan).trans hπ₀_graph)

end OptimalTransportDefs

/-! ### 3. Disintegration Diagonal Non-Concentration (`lem:NotConcDiag`) -/

section NotConcDiag

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [PolishSpace X] [Nonempty X]

/-- The squared disintegration measure `η = ∫ (π_x × π_x) dμ(x)` on `X × X`, where `π_x` is the
regular conditional kernel `π.condKernel` of `π` along the first projection. -/
def diagProdMeasure (π : Measure (X × X)) [IsFiniteMeasure π] (μ : Measure X) :
    Measure (X × X) :=
  (ProbabilityTheory.Kernel.prod π.condKernel π.condKernel) ∘ₘ μ

/-- Definitional unfolding of `diagProdMeasure`. -/
theorem diagProdMeasure_def (π : Measure (X × X)) [IsFiniteMeasure π] (μ : Measure X) :
    diagProdMeasure π μ = (ProbabilityTheory.Kernel.prod π.condKernel π.condKernel) ∘ₘ μ := rfl

/-- Evaluation of `diagProdMeasure π μ` on a measurable set `s ⊆ X × X`. -/
theorem diagProdMeasure_apply (π : Measure (X × X)) [IsFiniteMeasure π] (μ : Measure X)
    {s : Set (X × X)} (hs : MeasurableSet s) :
    diagProdMeasure π μ s = ∫⁻ x, (π.condKernel x).prod (π.condKernel x) s ∂μ := by
  rw [diagProdMeasure_def, Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_congr fun x ↦ by rw [Kernel.prod_apply]

/-- Evaluation of `diagProdMeasure π μ` on a measurable rectangle `A ×ˢ B`. -/
theorem diagProdMeasure_prod (π : Measure (X × X)) [IsFiniteMeasure π] (μ : Measure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    diagProdMeasure π μ (A ×ˢ B) = ∫⁻ x, π.condKernel x A * π.condKernel x B ∂μ := by
  rw [diagProdMeasure_apply π μ (hA.prod hB)]
  exact lintegral_congr fun x ↦ Measure.prod_prod A B

/-- When `π` is a finite measure and `μ` is a probability measure, `diagProdMeasure π μ` is a
probability measure. -/
instance isProbabilityMeasure_diagProdMeasure (π : Measure (X × X)) [IsFiniteMeasure π]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (diagProdMeasure π μ) := by
  rw [diagProdMeasure_def]
  infer_instance

omit [Nonempty X] in
/-- A probability measure `ρ` on a Polish space gives measure `1` to the diagonal under `ρ × ρ`
if and only if `ρ` is a Dirac measure. -/
private lemma prod_diagonal_eq_one_iff_exists_dirac {ρ : Measure X} [IsProbabilityMeasure ρ] :
    (ρ.prod ρ) (Set.diagonal X) = 1 ↔ ∃ y : X, ρ = Measure.dirac y := by
  have hdiag_meas : MeasurableSet (Set.diagonal X) := isClosed_diagonal.measurableSet
  constructor
  · intro h1
    rw [Measure.prod_apply hdiag_meas] at h1
    have hsec : ∀ y : X, Prod.mk y ⁻¹' Set.diagonal X = {y} := fun y ↦ by
      ext z; simp [Set.diagonal, eq_comm]
    have hmeas_sing : Measurable (fun y : X ↦ ρ {y}) := by
      simpa only [hsec] using measurable_measure_prodMk_left hdiag_meas
    have hle : ∀ y : X, ρ {y} ≤ 1 := fun y ↦ (measure_mono (subset_univ _)).trans (by simp)
    simp_rw [hsec] at h1
    have hae : ∀ᵐ y ∂ρ, ρ {y} = 1 := by
      have h_int : ∫⁻ y, (1 - ρ {y}) ∂ρ = 0 := by
        have hadd : ∫⁻ y, (ρ {y} + (1 - ρ {y})) ∂ρ = ∫⁻ _, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_congr fun y ↦ add_tsub_cancel_of_le (hle y)
        rw [lintegral_add_left hmeas_sing, h1, lintegral_const, measure_univ, mul_one] at hadd
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
      have hm : AEMeasurable (fun y : X ↦ (1 : ℝ≥0∞) - ρ {y}) ρ :=
        (measurable_const.sub hmeas_sing).aemeasurable
      filter_upwards [(lintegral_eq_zero_iff' hm).mp h_int] with y hy
      exact le_antisymm (hle y) (tsub_eq_zero_iff_le.mp hy)
    obtain ⟨y, hy⟩ := hae.exists
    refine ⟨y, ?_⟩
    have hcompl : ρ {y}ᶜ = 0 := by
      have hsum := measure_add_measure_compl (μ := ρ) (measurableSet_singleton y)
      rw [hy, measure_univ] at hsum
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
    ext s hs
    by_cases hys : y ∈ s
    · rw [Measure.dirac_apply' y hs, Set.indicator_of_mem hys, Pi.one_apply]
      have hsub : {y} ⊆ s := singleton_subset_iff.mpr hys
      exact le_antisymm ((measure_mono (subset_univ _)).trans (by simp))
        (hy ▸ measure_mono hsub)
    · rw [Measure.dirac_apply' y hs, Set.indicator_of_notMem hys]
      exact measure_mono_null (subset_compl_singleton_iff.mpr hys) hcompl
  · rintro ⟨y, rfl⟩
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' (y, y) hdiag_meas,
      Set.indicator_of_mem (rfl : (y, y) ∈ Set.diagonal X), Pi.one_apply]

/-- **Lemma `lem:NotConcDiag`**: If a probability coupling `π` of `μ` and `ν` is not induced by
a transport map, then `η = ∫ (π_x × π_x) dμ(x)` is a probability measure not concentrated on the
diagonal `Δ = {(x, x) : x ∈ X}`, i.e. `η Δ < 1` (equivalently `0 < η Δᶜ`). -/
theorem diagProdMeasure_diagonal_lt_one_of_not_induced
    {π : Measure (X × X)} {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsFiniteMeasure π] (hπ : IsCoupling π μ ν) (hnot : ¬ IsInducedByMap π μ) :
    diagProdMeasure π μ (Set.diagonal X) < 1 := by
  have hdiag_meas : MeasurableSet (Set.diagonal X) := isClosed_diagonal.measurableSet
  rw [diagProdMeasure_apply π μ hdiag_meas]
  have hnot_ae_dirac : ¬ ∀ᵐ x ∂μ, ∃ y : X, π.condKernel x = Measure.dirac y := by
    intro hdirac
    obtain ⟨T, hT, -, hgraph⟩ := hπ.exists_graphPlan_of_ae_exists_condKernel_eq_dirac hdirac
    exact hnot ⟨T, hT.aemeasurable, hgraph⟩
  have hmeas_fn :
      Measurable (fun x : X ↦ (π.condKernel x).prod (π.condKernel x) (Set.diagonal X)) := by
    have := (ProbabilityTheory.Kernel.prod π.condKernel π.condKernel).measurable_coe hdiag_meas
    simpa only [Kernel.prod_apply] using this
  have hle_one : ∀ x : X, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ≤ 1 := fun x ↦
    (measure_mono (subset_univ _)).trans (by simp)
  have hpos_set : 0 < μ {x : X | (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) < 1} := by
    by_contra h0
    have h0' : μ {x : X | (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) < 1} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hae_eq : ∀ᵐ x ∂μ, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) = 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) h0'
      exact lt_of_le_of_ne (hle_one x) hx
    exact hnot_ae_dirac (hae_eq.mono fun x hx ↦ prod_diagonal_eq_one_iff_exists_dirac.mp hx)
  set A := {x : X | (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) < 1}
  have hA_meas : MeasurableSet A := measurableSet_lt hmeas_fn measurable_const
  have hA_lt : ∫⁻ x in A, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ < μ A := by
    have h_pos_diff : 0 < ∫⁻ x in A,
        (1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X)) ∂μ := by
      by_contra hle0
      have h0 : ∫⁻ x in A, (1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X)) ∂μ = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hle0)
      have hae0 : ∀ᵐ x ∂(μ.restrict A),
          1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) = 0 :=
        (lintegral_eq_zero_iff (measurable_const.sub hmeas_fn)).mp h0
      rw [ae_restrict_iff' hA_meas] at hae0
      have hnull : μ A = 0 := by
        refine measure_mono_null (t := {x | ¬ (x ∈ A →
          1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) = 0)}) (fun x hx h ↦ ?_)
          (ae_iff.mp hae0)
        exact not_le_of_gt hx (tsub_eq_zero_iff_le.mp (h hx))
      exact hpos_set.ne' hnull
    have hadd : ∫⁻ x in A, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ +
        ∫⁻ x in A, (1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X)) ∂μ = μ A := by
      rw [← lintegral_add_left hmeas_fn]
      have h1 : ∀ x : X, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) +
          (1 - (π.condKernel x).prod (π.condKernel x) (Set.diagonal X)) = 1 :=
        fun x ↦ add_tsub_cancel_of_le (hle_one x)
      simp_rw [h1, lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [← hadd]
    exact ENNReal.lt_add_right
      (ne_top_of_le_ne_top (measure_ne_top μ A) (hadd ▸ le_self_add)) h_pos_diff.ne'
  have hAc_le : ∫⁻ x in Aᶜ, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ ≤ μ Aᶜ := by
    calc ∫⁻ x in Aᶜ, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ
        ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂μ := lintegral_mono hle_one
      _ = μ Aᶜ := by simp
  have hsum : ∫⁻ x, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ =
      ∫⁻ x in A, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ +
      ∫⁻ x in Aᶜ, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ :=
    (lintegral_add_compl _ hA_meas).symm
  rw [hsum]
  calc ∫⁻ x in A, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ +
        ∫⁻ x in Aᶜ, (π.condKernel x).prod (π.condKernel x) (Set.diagonal X) ∂μ
      < μ A + μ Aᶜ :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top (measure_ne_top μ Aᶜ) hAc_le) hA_lt hAc_le
    _ = 1 := by rw [measure_add_measure_compl hA_meas, measure_univ]

/-- Corollary of Lemma `lem:NotConcDiag`: if `π` is not induced by a map, then there exist
distinct points `y ≠ z` in `X` belonging to the topological support of `diagProdMeasure π μ`,
so every product of open balls `B(y, r) × B(z, r)` has strictly positive `η`-measure. -/
theorem exists_ne_mem_support_diagProdMeasure_of_not_induced
    {π : Measure (X × X)} {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsFiniteMeasure π] (hπ : IsCoupling π μ ν) (hnot : ¬ IsInducedByMap π μ) :
    ∃ y z : X, y ≠ z ∧ (y, z) ∈ (diagProdMeasure π μ).support := by
  set η := diagProdMeasure π μ
  have hcompl_pos : 0 < η (Set.diagonal X)ᶜ := by
    have hlt := diagProdMeasure_diagonal_lt_one_of_not_induced hπ hnot
    have hsum := measure_add_measure_compl (μ := η) isClosed_diagonal.measurableSet
    rw [measure_univ] at hsum
    by_contra h0
    have h0' : η (Set.diagonal X)ᶜ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [h0', add_zero] at hsum
    exact hlt.ne hsum
  have hne : (η.support ∩ (Set.diagonal X)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Set.diagonal X)ᶜ ⊆ η.supportᶜ := fun p hp hsup ↦ by
      have : p ∈ η.support ∩ (Set.diagonal X)ᶜ := ⟨hsup, hp⟩
      rw [hemp] at this; exact this
    exact hcompl_pos.ne' (measure_mono_null hsub η.measure_compl_support)
  obtain ⟨⟨y, z⟩, hsup, hne_yz⟩ := hne
  exact ⟨y, z, hne_yz, hsup⟩

end NotConcDiag

/-! ### 4. Restricting Optimal Plans to Closed Balls (`lem:RestrictOptimal`) -/

section RestrictOptimal

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [PolishSpace X] [BorelSpace X] in
/-- **Lemma `lem:RestrictOptimal` (Part 1)**: If `π` is an optimal coupling of finite cost for
`c : X × X → ℝ≥0∞` and `S ⊆ X × X` is a measurable set with `0 < π S`, then the normalized
restriction `π̂ = (π S)⁻¹ • (π.restrict S)` is an optimal coupling of its own marginals
`μ̂ = π̂.fst` and `ν̂ = π̂.snd` with finite cost. -/
theorem isOptimalCoupling_restrict_normalized
    {c : X × X → ℝ≥0∞} {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ]
    (hπ : IsOptimalCoupling c π μ ν) (hfin : transportCost c μ ν ≠ ∞)
    {S : Set (X × X)} (hS : MeasurableSet S) (hπS : 0 < π S) :
    let π' : Measure (X × X) := (π S)⁻¹ • (π.restrict S)
    IsOptimalCoupling c π' π'.fst π'.snd ∧ transportCost c π'.fst π'.snd ≠ ∞ := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  set a : ℝ≥0∞ := π S
  have ha0 : a ≠ 0 := hπS.ne'
  have hatop : a ≠ ∞ := measure_ne_top π S
  set π₁ : Measure (X × X) := π.restrict S
  set π₂ : Measure (X × X) := π.restrict Sᶜ
  set π' : Measure (X × X) := a⁻¹ • π₁
  have hsplit : π₁ + π₂ = π := Measure.restrict_add_restrict_compl hS
  have hπ₁_eq : a • π' = π₁ := by
    rw [smul_smul, ENNReal.mul_inv_cancel ha0 hatop, one_smul]
  have hπ₁_fin : ∫⁻ z, c z ∂π₁ ≠ ∞ := by
    have hle : ∫⁻ z, c z ∂π₁ ≤ ∫⁻ z, c z ∂π := lintegral_mono' Measure.restrict_le_self le_rfl
    exact ne_top_of_le_ne_top (hπ.lintegral_eq ▸ hfin) hle
  have hπ₂_fin : ∫⁻ z, c z ∂π₂ ≠ ∞ := by
    have hle : ∫⁻ z, c z ∂π₂ ≤ ∫⁻ z, c z ∂π := lintegral_mono' Measure.restrict_le_self le_rfl
    exact ne_top_of_le_ne_top (hπ.lintegral_eq ▸ hfin) hle
  have hopt_π' : IsOptimalCoupling c π' π'.fst π'.snd := by
    rw [isOptimalCoupling_iff]
    refine ⟨⟨rfl, rfl⟩, fun σ hσ ↦ ?_⟩
    set πstar : Measure (X × X) := a • σ + π₂
    have hπstar_coup : IsCoupling πstar μ ν := by
      have hfst : πstar.fst = μ := by
        rw [Measure.fst, Measure.map_add _ _ measurable_fst,
          Measure.map_smul _ measurable_fst.aemeasurable]
        change a • σ.fst + π₂.fst = μ
        rw [hσ.fst_eq]
        have h1 : a • π'.fst = π₁.fst := by
          change a • (π'.map Prod.fst) = π₁.map Prod.fst
          rw [← Measure.map_smul a measurable_fst.aemeasurable, hπ₁_eq]
        rw [h1]
        have hsum : π₁.fst + π₂.fst = (π₁ + π₂).fst :=
          (Measure.map_add _ _ measurable_fst).symm
        rw [hsum, hsplit, hπ.toIsCoupling.fst_eq]
      have hsnd : πstar.snd = ν := by
        rw [Measure.snd, Measure.map_add _ _ measurable_snd,
          Measure.map_smul _ measurable_snd.aemeasurable]
        change a • σ.snd + π₂.snd = ν
        rw [hσ.snd_eq]
        have h1 : a • π'.snd = π₁.snd := by
          change a • (π'.map Prod.snd) = π₁.map Prod.snd
          rw [← Measure.map_smul a measurable_snd.aemeasurable, hπ₁_eq]
        rw [h1]
        have hsum : π₁.snd + π₂.snd = (π₁ + π₂).snd :=
          (Measure.map_add _ _ measurable_snd).symm
        rw [hsum, hsplit, hπ.toIsCoupling.snd_eq]
      exact ⟨hfst, hsnd⟩
    have hle : ∫⁻ z, c z ∂π ≤ ∫⁻ z, c z ∂πstar := hπ.lintegral_le hπstar_coup
    rw [← hsplit, lintegral_add_measure, ← hπ₁_eq] at hle
    simp only [πstar, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul] at hle
    have hmul : a * ∫⁻ z, c z ∂π' ≤ a * ∫⁻ z, c z ∂σ :=
      (ENNReal.add_le_add_iff_right hπ₂_fin).mp hle
    exact (ENNReal.mul_le_mul_iff_right ha0 hatop).mp hmul
  have hfin' : transportCost c π'.fst π'.snd ≠ ∞ := by
    rw [← hopt_π'.lintegral_eq]
    simp only [π', lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0) hπ₁_fin
  exact ⟨hopt_π', hfin'⟩

omit [PolishSpace X] in
/-- **Lemma `lem:RestrictOptimal` (Part 1, closed-ball specialization)**: restricting an optimal
plan of finite cost to `closedBall x₀ r ×ˢ closedBall x₀ r` of positive mass and normalizing
yields an optimal plan of finite cost between its marginals, with first marginal absolutely
continuous with respect to `μ`. -/
theorem isOptimalCoupling_restrict_closedBall
    {c : X × X → ℝ≥0∞} {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ]
    (hπ : IsOptimalCoupling c π μ ν) (hfin : transportCost c μ ν ≠ ∞)
    (x₀ : X) (r : ℝ) (hpos : 0 < π (closedBall x₀ r ×ˢ closedBall x₀ r)) :
    let S := closedBall x₀ r ×ˢ closedBall x₀ r
    let π' := (π S)⁻¹ • (π.restrict S)
    IsProbabilityMeasure π' ∧ IsProbabilityMeasure π'.fst ∧ IsProbabilityMeasure π'.snd ∧
      π'.fst ≪ μ ∧ IsOptimalCoupling c π' π'.fst π'.snd ∧ transportCost c π'.fst π'.snd ≠ ∞ := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  set S := closedBall x₀ r ×ˢ closedBall x₀ r
  have hS : MeasurableSet S :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  set π' := (π S)⁻¹ • (π.restrict S)
  have hprob_π' : IsProbabilityMeasure π' := by
    refine ⟨?_⟩
    simp only [π', smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top π S)
  have hprob_fst : IsProbabilityMeasure π'.fst := by
    rw [Measure.fst]; infer_instance
  have hprob_snd : IsProbabilityMeasure π'.snd := by
    rw [Measure.snd]; infer_instance
  have hac_π : π' ≪ π :=
    (Measure.restrict_le_self.absolutelyContinuous).smul_left (π S)⁻¹
  have hac_fst : π'.fst ≪ μ := by
    rw [← hπ.toIsCoupling.fst_eq]
    exact hac_π.map measurable_fst
  obtain ⟨hopt', hfin'⟩ := isOptimalCoupling_restrict_normalized hπ hfin hS hpos
  exact ⟨hprob_π', hprob_fst, hprob_snd, hac_fst, hopt', hfin'⟩

/-- General exhaustion form of Lemma `lem:RestrictOptimal` (Part 2): for any monotone sequence
of measurable sets `S n ⊆ X × X` exhausting `π` up to a null set, if `π` is not induced by a map
then there exists `n` with `0 < π (S n)` such that `(π (S n))⁻¹ • (π.restrict (S n))` is not
induced by a map. -/
theorem exists_restrict_not_isInducedByMap_of_exhaustion
    {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ]
    (hπ : IsCoupling π μ ν) (hnot : ¬ IsInducedByMap π μ)
    (S : ℕ → Set (X × X)) (hS_meas : ∀ n, MeasurableSet (S n)) (hS_mono : Monotone S)
    (hS_ae : π (⋃ n : ℕ, S n)ᶜ = 0) :
    ∃ n : ℕ, 0 < π (S n) ∧
      let π' := (π (S n))⁻¹ • (π.restrict (S n))
      ¬ IsInducedByMap π' π'.fst := by
  classical
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hne : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  obtain ⟨x₀⟩ := hne
  by_contra h_all
  push Not at h_all
  have h_restr_map : ∀ n : ℕ, ∃ T : X → X, Measurable T ∧
      ∀ᵐ z ∂(π.restrict (S n)), z.2 = T z.1 := by
    intro n
    by_cases h0 : π (S n) = 0
    · refine ⟨fun _ ↦ x₀, measurable_const, ?_⟩
      have hzero : π.restrict (S n) = 0 := Measure.restrict_eq_zero.mpr h0
      rw [hzero]; simp
    · have hpos : 0 < π (S n) := pos_iff_ne_zero.mpr h0
      have hind : IsInducedByMap ((π (S n))⁻¹ • (π.restrict (S n)))
          ((π (S n))⁻¹ • (π.restrict (S n))).fst :=
        not_not.mp (h_all n hpos)
      obtain ⟨T, hT_ae, hgraph⟩ := hind
      have hae_norm : ∀ᵐ z ∂((π (S n))⁻¹ • (π.restrict (S n))), z.2 = T z.1 := by
        rw [hgraph]; exact ae_snd_eq_graphPlan hT_ae
      have hT_meas : Measurable (hT_ae.mk T) := hT_ae.measurable_mk
      have hT_eq : T =ᵐ[((π (S n))⁻¹ • (π.restrict (S n))).fst] hT_ae.mk T := hT_ae.ae_eq_mk
      have hae_mk : ∀ᵐ z ∂((π (S n))⁻¹ • (π.restrict (S n))), z.2 = hT_ae.mk T z.1 := by
        have hpull : ∀ᵐ z ∂((π (S n))⁻¹ • (π.restrict (S n))), T z.1 = hT_ae.mk T z.1 :=
          ae_of_ae_map measurable_fst.aemeasurable hT_eq
        filter_upwards [hae_norm, hpull] with z hz1 hz2 using hz1.trans hz2
      refine ⟨hT_ae.mk T, hT_meas, ?_⟩
      have hinv_ne : (π (S n))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top π (S n))
      rw [ae_iff] at hae_mk ⊢
      simp only [smul_apply, smul_eq_mul, mul_eq_zero, hinv_ne, false_or] at hae_mk
      exact hae_mk
  choose T hT_meas hT_ae using h_restr_map
  have hfst_ac : ∀ n, (π.restrict (S n)).fst ≪ μ := fun n ↦ by
    rw [← hπ.fst_eq]
    exact Measure.restrict_le_self.absolutelyContinuous.map measurable_fst
  have hfst_fin : ∀ n, IsFiniteMeasure (π.restrict (S n)).fst := fun n ↦ by
    rw [Measure.fst]; infer_instance
  let A : ℕ → Set X := fun n ↦ {x : X | 0 < (π.restrict (S n)).fst.rnDeriv μ x}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hfst_A_compl : ∀ n, (π.restrict (S n)).fst (A n)ᶜ = 0 := by
    intro n
    have hwd := Measure.withDensity_rnDeriv_eq ((π.restrict (S n)).fst) μ (hfst_ac n)
    rw [← hwd, withDensity_apply _ (hA_meas n).compl]
    refine setLIntegral_eq_zero (hA_meas n).compl fun x hx ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq, A, not_lt, nonpos_iff_eq_zero] at hx
    exact hx
  let Tglob : X → X := fun x ↦
    if h : ∃ n, x ∈ A n then T (Nat.find h) x else x₀
  have hTglob_meas : Measurable Tglob := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : Tglob ⁻¹' U =
        (⋃ n : ℕ, (A n \ ⋃ k < n, A k) ∩ (T n ⁻¹' U)) ∪
          ((⋃ n : ℕ, A n)ᶜ ∩ {x : X | x₀ ∈ U}) := by
      ext x
      simp only [mem_preimage, Tglob, mem_union, mem_iUnion, mem_inter_iff, Set.mem_sdiff,
        mem_compl_iff, mem_ofPred_eq]
      by_cases hex : ∃ n, x ∈ A n
      · rw [dite_eq_left_of_eq_true (eq_true hex)]
        constructor
        · intro hU'
          exact Or.inl ⟨Nat.find hex,
            ⟨Nat.find_spec hex, fun ⟨k, hk, hxk⟩ ↦ Nat.find_min hex hk hxk⟩, hU'⟩
        · rintro (⟨n, ⟨hn, hmin⟩, hTn⟩ | ⟨hnone, _⟩)
          · have heq : Nat.find hex = n := by
              refine le_antisymm (Nat.find_min' hex hn) ?_
              by_contra hlt
              push Not at hlt
              exact hmin ⟨Nat.find hex, hlt, Nat.find_spec hex⟩
            rwa [heq]
          · exact False.elim (hnone hex)
      · rw [dite_eq_right_of_eq_false (eq_false hex)]
        constructor
        · intro hx0; exact Or.inr ⟨hex, hx0⟩
        · rintro (⟨n, ⟨hn, _⟩, _⟩ | ⟨_, hx0⟩)
          · exact False.elim (hex ⟨n, hn⟩)
          · exact hx0
    rw [hpre]
    refine (MeasurableSet.iUnion fun n ↦
      ((hA_meas n).diff (MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun _ ↦ hA_meas k)).inter (hT_meas n hU.measurableSet)).union
      ((MeasurableSet.iUnion hA_meas).compl.inter (MeasurableSet.const (x₀ ∈ U)))
  have hT_agree : ∀ m n : ℕ, m ≤ n → ∀ᵐ x ∂μ, x ∈ A m → T m x = T n x := by
    intro m n hmn
    have hle : π.restrict (S m) ≤ π.restrict (S n) := Measure.restrict_mono (hS_mono hmn) le_rfl
    have hae_m : ∀ᵐ z ∂(π.restrict (S m)), T m z.1 = T n z.1 := by
      filter_upwards [hT_ae m, ae_mono hle (hT_ae n)] with z h1 h2 using h1.symm.trans h2
    have hfst_ae : ∀ᵐ x ∂(π.restrict (S m)).fst, T m x = T n x := by
      have hmeas_eq : MeasurableSet {x : X | T m x = T n x} :=
        measurableSet_eq_fun (hT_meas m) (hT_meas n)
      exact (ae_map_iff measurable_fst.aemeasurable hmeas_eq).mpr hae_m
    have hwd := Measure.withDensity_rnDeriv_eq ((π.restrict (S m)).fst) μ (hfst_ac m)
    rw [← hwd] at hfst_ae
    rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hfst_ae
    filter_upwards [hfst_ae] with x hx hxm
    exact hx (ne_of_gt hxm)
  have hglob_ae_n : ∀ n : ℕ, ∀ᵐ z ∂(π.restrict (S n)), z.2 = Tglob z.1 := by
    intro n
    have h_all_agree : ∀ᵐ x ∂μ, ∀ k ≤ n, x ∈ A k → T k x = T n x := by
      rw [ae_all_iff]
      intro k
      by_cases hkn : k ≤ n
      · filter_upwards [hT_agree k n hkn] with x hx _ hxk using hx hxk
      · exact Eventually.of_forall fun x h _ ↦ absurd h hkn
    have hfst_agree : ∀ᵐ x ∂(π.restrict (S n)).fst,
        x ∈ A n ∧ ∀ k ≤ n, x ∈ A k → T k x = T n x := by
      have hAn : ∀ᵐ x ∂(π.restrict (S n)).fst, x ∈ A n := by
        rw [ae_iff]; exact hfst_A_compl n
      exact hAn.and ((hfst_ac n).ae_le h_all_agree)
    have hfst_glob : ∀ᵐ x ∂(π.restrict (S n)).fst, Tglob x = T n x := by
      filter_upwards [hfst_agree] with x ⟨hxn, hk⟩
      have hex : ∃ m, x ∈ A m := ⟨n, hxn⟩
      have hval : Tglob x = T (Nat.find hex) x := dite_eq_left_of_eq_true (eq_true hex)
      rw [hval]
      exact hk (Nat.find hex) (Nat.find_min' hex hxn) (Nat.find_spec hex)
    have hpull : ∀ᵐ z ∂(π.restrict (S n)), Tglob z.1 = T n z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable hfst_glob
    filter_upwards [hT_ae n, hpull] with z hz hzg using hz.trans hzg.symm
  have hglob_ae : ∀ᵐ z ∂π, z.2 = Tglob z.1 := by
    rw [ae_iff]
    have hsub : {z : X × X | ¬ z.2 = Tglob z.1} ⊆
        (⋃ n : ℕ, {z : X × X | ¬ z.2 = Tglob z.1} ∩ S n) ∪ (⋃ n : ℕ, S n)ᶜ := by
      intro z hz
      by_cases hmem : z ∈ ⋃ n, S n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
        exact Or.inl (mem_iUnion.mpr ⟨n, hz, hn⟩)
      · exact Or.inr hmem
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun n ↦ ?_) hS_ae)
    have h0 : (π.restrict (S n)) {z : X × X | ¬ z.2 = Tglob z.1} = 0 := ae_iff.mp (hglob_ae_n n)
    rwa [Measure.restrict_apply' (hS_meas n)] at h0
  have hgraph : π = graphPlan Tglob μ := by
    rw [← hπ.fst_eq]
    exact eq_graphPlan_of_ae_snd_eq hTglob_meas.aemeasurable hglob_ae
  exact hnot ⟨Tglob, hTglob_meas.aemeasurable, hgraph⟩

/-- **Lemma `lem:RestrictOptimal` (Part 2)**: If a probability coupling `π` of `μ` and `ν` is not
induced by a transport map, then for any basepoint `x₀ : X` there exists `r > 0` such that
`π (closedBall x₀ r ×ˢ closedBall x₀ r) > 0` and the normalized restriction of `π` to
`closedBall x₀ r ×ˢ closedBall x₀ r` is not induced by a map. -/
theorem exists_restrict_closedBall_not_isInducedByMap
    {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ]
    (hπ : IsCoupling π μ ν) (hnot : ¬ IsInducedByMap π μ) (x₀ : X) :
    ∃ r > (0 : ℝ), 0 < π (closedBall x₀ r ×ˢ closedBall x₀ r) ∧
      let S := closedBall x₀ r ×ˢ closedBall x₀ r
      let π' := (π S)⁻¹ • (π.restrict S)
      ¬ IsInducedByMap π' π'.fst := by
  set S : ℕ → Set (X × X) := fun n ↦ closedBall x₀ (n + 1 : ℝ) ×ˢ closedBall x₀ (n + 1 : ℝ)
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hS_mono : Monotone S := fun m n hmn ↦
    prod_mono (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hS_union : (⋃ n : ℕ, S n) = univ := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, S, mem_closedBall, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist x x₀) (dist y x₀))
    exact ⟨n, le_trans (le_max_left _ _) (by linarith), le_trans (le_max_right _ _) (by linarith)⟩
  obtain ⟨n, hpos, hnot'⟩ := exists_restrict_not_isInducedByMap_of_exhaustion hπ hnot S hS_meas
    hS_mono (by rw [hS_union, compl_univ, measure_empty])
  exact ⟨n + 1, by positivity, hpos, hnot'⟩

/-- **Polish compact restriction (tightness form of Lemma `lem:RestrictOptimal`)**: on any Polish
metric space (not necessarily proper), if a probability coupling `π` of `μ` and `ν` is not induced
by a transport map, then there exists a compact set `K ⊆ X` such that `0 < π (K ×ˢ K)` and the
normalized restriction of `π` to `K ×ˢ K` is not induced by a map. -/
theorem exists_restrict_compact_not_isInducedByMap
    {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hπ : IsCoupling π μ ν) (hnot : ¬ IsInducedByMap π μ) :
    ∃ K : Set X, IsCompact K ∧ 0 < π (K ×ˢ K) ∧
      let S := K ×ˢ K
      let π' := (π S)⁻¹ • (π.restrict S)
      ¬ IsInducedByMap π' π'.fst := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  -- By inner regularity of finite Borel measures on Polish spaces, find compact sets
  -- `K₁ n`, `K₂ n` exhausting `μ` and `ν` up to null sets.
  have hex_K : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ μ Kᶜ < (1 / (n + 1 : ℝ≥0∞)) ∧
      ν Kᶜ < (1 / (n + 1 : ℝ≥0∞)) := by
    intro n
    have hε : (1 / (n + 1 : ℝ≥0∞)) ≠ 0 := by simp
    obtain ⟨K₁, -, hK₁_comp, hK₁_lt⟩ :=
      MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top μ univ) hε
    obtain ⟨K₂, -, hK₂_comp, hK₂_lt⟩ :=
      MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν univ) hε
    refine ⟨K₁ ∪ K₂, hK₁_comp.union hK₂_comp, ?_, ?_⟩
    · calc μ (K₁ ∪ K₂)ᶜ ≤ μ K₁ᶜ := measure_mono (compl_subset_compl.mpr subset_union_left)
        _ = μ (univ \ K₁) := by rw [compl_eq_univ_sdiff]
        _ < 1 / (n + 1 : ℝ≥0∞) := hK₁_lt
    · calc ν (K₁ ∪ K₂)ᶜ ≤ ν K₂ᶜ := measure_mono (compl_subset_compl.mpr subset_union_right)
        _ = ν (univ \ K₂) := by rw [compl_eq_univ_sdiff]
        _ < 1 / (n + 1 : ℝ≥0∞) := hK₂_lt
  choose K₀ hK₀_comp hK₀_μ hK₀_ν using hex_K
  let K : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range (n + 1), K₀ i
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (Finset.finite_toSet _).isCompact_biUnion fun i _ ↦ hK₀_comp i
  have hK_mono : Monotone K := fun m n hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  let S : ℕ → Set (X × X) := fun n ↦ K n ×ˢ K n
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (hK_comp n).isClosed.measurableSet.prod (hK_comp n).isClosed.measurableSet
  have hS_mono : Monotone S := fun m n hmn ↦ prod_mono (hK_mono hmn) (hK_mono hmn)
  have hS_ae : π (⋃ n : ℕ, S n)ᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (ε : ℝ))
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
    have h_step : π (S n)ᶜ ≤ (ε : ℝ≥0∞) := by
      have hsub : (S n)ᶜ ⊆ (K n)ᶜ ×ˢ univ ∪ univ ×ˢ (K n)ᶜ := fun ⟨x, y⟩ hxy ↦ by
        simp only [S, mem_compl_iff, mem_prod, not_and_or] at hxy
        rcases hxy with hx | hy
        · exact Or.inl ⟨hx, trivial⟩
        · exact Or.inr ⟨trivial, hy⟩
      have hKn_sub : K₀ n ⊆ K n := subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have h1 : π ((K n)ᶜ ×ˢ univ) = μ (K n)ᶜ :=
        hπ.measure_prod_univ (hK_comp n).isClosed.measurableSet.compl
      have h2 : π (univ ×ˢ (K n)ᶜ) = ν (K n)ᶜ :=
        hπ.measure_univ_prod (hK_comp n).isClosed.measurableSet.compl
      calc π (S n)ᶜ ≤ π ((K n)ᶜ ×ˢ univ) + π (univ ×ˢ (K n)ᶜ) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = μ (K n)ᶜ + ν (K n)ᶜ := by rw [h1, h2]
        _ ≤ μ (K₀ n)ᶜ + ν (K₀ n)ᶜ := add_le_add
            (measure_mono (compl_subset_compl.mpr hKn_sub))
            (measure_mono (compl_subset_compl.mpr hKn_sub))
        _ ≤ 1 / (n + 1 : ℝ≥0∞) + 1 / (n + 1 : ℝ≥0∞) := add_le_add (hK₀_μ n).le (hK₀_ν n).le
        _ ≤ (ε : ℝ≥0∞) := by
            have hreal : (1 : ℝ) / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) ≤ (ε : ℝ) := by
              rw [← add_div, show (1 : ℝ) + 1 = 2 by ring, div_le_iff₀ hn_pos]
              have := (div_lt_iff₀ hε_pos).mp hn
              nlinarith
            have hcast := ENNReal.ofReal_le_ofReal hreal
            rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add (by positivity) (by positivity)]
              at hcast
            have hdiv : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) = 1 / (n + 1 : ℝ≥0∞) := by
              rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_one,
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
            rwa [hdiv] at hcast
    exact (measure_mono (compl_subset_compl.mpr (subset_iUnion S n))).trans h_step
  obtain ⟨n, hpos, hnot'⟩ := exists_restrict_not_isInducedByMap_of_exhaustion hπ hnot S hS_meas
    hS_mono hS_ae
  exact ⟨K n, hK_comp n, hpos, hnot'⟩

end RestrictOptimal

end Papers.arxiv_2410_22567
