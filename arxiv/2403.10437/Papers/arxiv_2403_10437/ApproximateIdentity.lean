module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10437.Defs
public import Papers.arxiv_2403_10437.AveragingBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-!
# $L^1$ Approximate Identity for Ball Averaging Operators (`r → 0⁺`)

This module formalizes $L^1$ convergence $A_{r_n, \mu} f \to f$ as $r_n \to 0^+$ and existence of
$\mu$-almost everywhere convergent subsequences on metric measure spaces with the equal-radius
Besicovitch intersection property (`[Al1, Theorem 3.1]`, `[Al2, Corollary 4.10]`), used in
`FilterBounds.lean` to prove the almost-everywhere Radon–Nikodym bound $0 \le f_{x, r} \le M$.

## Main declarations

* `tendsto_eLpNorm_openAveragingOp_sub_zero`: $\|A_{r_n, \mu} f - f\|_{L^1(\mu)} \to 0$ as
  $r_n \to 0^+$ for open-ball averages and $f \in L^1(\mu)$.
* `exists_subseq_ae_tendsto_openAveragingOp`: existence of a subsequence $r_{n_j} \to 0^+$ such that
  $A_{r_{n_j}, \mu} f(x) \to f(x)$ for $\mu$-a.e. $x \in X$.
* `tendsto_eLpNorm_closedAveragingOp_sub_zero`, `exists_subseq_ae_tendsto_closedAveragingOp`:
  closed-ball counterparts of the above results.

## Source correspondence

* `[Al1, Theorem 3.1]` and `[Al2, Corollary 4.10]`, cited in the proof of Theorem 2.12
  (`\label{constantEbis}`, `arXiv:2403.10437v1`): `tendsto_eLpNorm_openAveragingOp_sub_zero`,
  `exists_subseq_ae_tendsto_openAveragingOp`, `tendsto_eLpNorm_closedAveragingOp_sub_zero`,
  `exists_subseq_ae_tendsto_closedAveragingOp`.
-/

public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma exists_lipschitz_bounded_approx_indicator {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) (x₀ : X) {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) (hε_top : ε < ∞) :
    ∃ (φ : X → ℝ) (K : ℝ≥0) (R₀ : ℝ),
      0 < R₀ ∧ LipschitzWith K φ ∧ (∀ x, x ∉ Metric.ball x₀ R₀ → φ x = 0) ∧
        eLpNorm (φ - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ < ε := by
  have _ : BorelSpace X := hμ.borelSpace
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have hε3_top : ε / 3 ≠ ∞ := ENNReal.div_ne_top hε_top.ne (by simp)
  have hdiff_tendsto :
      Tendsto (fun N : ℕ ↦ μ (A \ Metric.ball x₀ ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have hinter : (⋂ N : ℕ, A \ Metric.ball x₀ ((N : ℝ) + 1)) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, Metric.mem_ball, not_lt, mem_empty_iff_false,
        iff_false, not_and, not_forall, not_le]
      obtain ⟨N, hN⟩ := exists_nat_gt (dist x x₀)
      exact ⟨N, fun _ ↦ by linarith⟩
    have ht : Tendsto (fun N : ℕ ↦ μ (A \ Metric.ball x₀ ((N : ℝ) + 1))) atTop
        (𝓝 (μ (⋂ N : ℕ, A \ Metric.ball x₀ ((N : ℝ) + 1)))) :=
      tendsto_measure_iInter_atTop
        (fun N ↦ (hA.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet)
        (fun i j hij ↦ sdiff_subset_sdiff_right (Metric.ball_subset_ball (by gcongr)))
        ⟨0, ((measure_mono sdiff_subset).trans_lt hμA).ne⟩
    rwa [hinter, measure_empty] at ht
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hdiff_tendsto (ε / 3) hε3).exists
  let B : Set X := Metric.ball x₀ ((N : ℝ) + 1)
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBfin : μ B < ∞ := isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x₀ _
  let ν : Measure X := μ.restrict B
  have _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin⟩
  have _ : Measure.WeaklyRegular ν :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace ν).weaklyRegular_of_finite
  have hinner := (hA.inter hBmeas).measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν _)
  have hsub_le : ∃ F : Set X, F ⊆ A ∩ B ∧ IsClosed F ∧ ν ((A ∩ B) \ F) < ε / 3 := by
    rcases lt_or_ge (ν (A ∩ B)) (ε / 3) with hlt_eps | hge_eps
    · refine ⟨∅, empty_subset _, isClosed_empty, ?_⟩
      rw [sdiff_empty]; exact hlt_eps
    · have hpos : ν (A ∩ B) ≠ 0 := (lt_of_lt_of_le hε3 hge_eps).ne'
      have hlt : ν (A ∩ B) - ε / 3 <
          ⨆ (F : Set X) (_ : F ⊆ A ∩ B) (_ : IsClosed F), ν F := by
        rw [← hinner]
        exact ENNReal.sub_lt_self (measure_ne_top ν _) hpos hε3.ne'
      rcases lt_iSup_iff.mp hlt with ⟨F, hlt1⟩
      rcases lt_iSup_iff.mp hlt1 with ⟨hFAB, hlt2⟩
      rcases lt_iSup_iff.mp hlt2 with ⟨hFcl, hlt3⟩
      refine ⟨F, hFAB, hFcl, ?_⟩
      rw [measure_sdiff hFAB hFcl.measurableSet.nullMeasurableSet (measure_ne_top ν _)]
      have hlt3' : ν (A ∩ B) < ν F + ε / 3 :=
        (ENNReal.sub_lt_iff_lt_right hε3_top hge_eps).mp hlt3
      have hF_top : ν F ≠ ∞ := measure_ne_top ν F
      exact (ENNReal.sub_lt_iff_lt_right hF_top (measure_mono hFAB)).mpr
        (by simpa [add_comm] using hlt3')
  obtain ⟨F, hFAB, hFcl, hFapprox⟩ := hsub_le
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · refine ⟨fun _ ↦ 0, 0, (N : ℝ) + 2, by positivity, LipschitzWith.const 0,
      fun _ _ ↦ rfl, ?_⟩
    have hdiff_eq : (fun _ : X ↦ (0 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ)) =
        -(A.indicator (fun _ ↦ (1 : ℝ))) := by ext x; simp
    rw [hdiff_eq, eLpNorm_neg, eLpNorm_indicator_const hA.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top]
    simp only [eNorm_one, ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one, one_mul]
    have hdecomp : A ⊆ (A \ B) ∪ (A ∩ B) := fun x hx ↦ by
      by_cases hxB : x ∈ B <;> simp [hx]
    rw [sdiff_empty, Measure.restrict_apply (hA.inter hBmeas),
      inter_eq_self_of_subset_left inter_subset_right] at hFapprox
    have hAB_ne_top : μ (A \ B) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hμA).ne
    calc
      μ A ≤ μ ((A \ B) ∪ (A ∩ B)) := measure_mono hdecomp
      _ ≤ μ (A \ B) + μ (A ∩ B) := measure_union_le _ _
      _ < ε / 3 + ε / 3 := ENNReal.add_lt_add_of_le_of_lt hAB_ne_top hN hFapprox
      _ ≤ ε := by
        calc
          ε / 3 + ε / 3 = 2 * (ε / 3) := by ring
          _ ≤ 3 * (ε / 3) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
          _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)
  · let ψ : ℕ → X → ℝ := fun m x ↦ max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x F)
    let B2 : Set X := Metric.ball x₀ ((N : ℝ) + 2)
    have hB2meas : MeasurableSet B2 := Metric.isOpen_ball.measurableSet
    have hB2fin : μ B2 < ∞ := isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x₀ _
    have hψ_supp : ∀ (m : ℕ) (x : X), x ∉ B2 → ψ m x = 0 := by
      intro m x hxB2
      dsimp only [ψ, B2] at hxB2 ⊢
      rw [Metric.mem_ball, not_lt] at hxB2
      have hinf : 1 ≤ Metric.infDist x F := by
        rw [Metric.le_infDist hFne]
        intro y hyF
        have hyB : dist y x₀ < (N : ℝ) + 1 := Metric.mem_ball.mp (hFAB hyF).2
        linarith [dist_triangle x y x₀]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact max_eq_left (by nlinarith)
    have hψ_lip : ∀ m : ℕ, LipschitzWith ⟨(m : ℝ) + 1, by positivity⟩ (ψ m) := by
      intro m
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq]
      have hmax : |max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist x F) -
          max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y F)| ≤
          |(1 - ((m : ℝ) + 1) * Metric.infDist x F) -
            (1 - ((m : ℝ) + 1) * Metric.infDist y F)| := by
        have h1 := abs_max_sub_max_le_max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist x F)
          0 (1 - ((m : ℝ) + 1) * Metric.infDist y F)
        rw [sub_self, abs_zero] at h1
        exact h1.trans (max_le (abs_nonneg _) le_rfl)
      have hdiff_id : (1 - ((m : ℝ) + 1) * Metric.infDist x F) -
          (1 - ((m : ℝ) + 1) * Metric.infDist y F) =
          ((m : ℝ) + 1) * (Metric.infDist y F - Metric.infDist x F) := by ring
      rw [hdiff_id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at hmax
      have hinf_lip : |Metric.infDist y F - Metric.infDist x F| ≤ dist x y := by
        refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
        · have h1 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := F)
          rw [dist_comm] at h1; linarith
        · linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := F)]
      exact hmax.trans (mul_le_mul_of_nonneg_left hinf_lip (by positivity))
    have hψ_tendsto :
        ∀ x : X, Tendsto (fun m ↦ ψ m x) atTop (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hxF : x ∈ F
      · rw [indicator_of_mem hxF]
        have hseq : (fun m ↦ ψ m x) = fun _ ↦ (1 : ℝ) := by
          ext m; dsimp only [ψ]; rw [Metric.infDist_zero_of_mem hxF]; norm_num
        rw [hseq]; exact tendsto_const_nhds
      · rw [indicator_of_notMem hxF]
        have hpos : 0 < Metric.infDist x F := (hFcl.notMem_iff_infDist_pos hFne).mp hxF
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Metric.infDist x F)⁻¹
        refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun m hm ↦ ?_
        dsimp only [ψ]
        have hprod : 1 ≤ ((m : ℝ) + 1) * Metric.infDist x F := by
          have hm' : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
          have h1 : 1 < (M₀ : ℝ) * Metric.infDist x F := (inv_lt_iff_one_lt_mul₀ hpos).mp hM₀
          nlinarith
        exact max_eq_left (by linarith)
    have hdom_bound : ∀ (m : ℕ) (x : X),
        ‖ψ m x - F.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ B2.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro m x
      rw [Real.norm_eq_abs]
      by_cases hxB2 : x ∈ B2
      · rw [indicator_of_mem hxB2]
        have hψ0 : 0 ≤ ψ m x := le_max_left _ _
        have hψ1 : ψ m x ≤ 1 := max_le zero_le_one (by
          have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist x F :=
            mul_nonneg (by positivity) Metric.infDist_nonneg
          linarith)
        have hind0 : 0 ≤ F.indicator (fun _ ↦ (1 : ℝ)) x :=
          indicator_nonneg (fun _ _ ↦ zero_le_one) x
        have hind1 : F.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 :=
          indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [indicator_of_notMem hxB2, hψ_supp m x hxB2,
          indicator_of_notMem (fun hxF ↦ hxB2 (Metric.ball_subset_ball (by linarith) (hFAB hxF).2))]
        simp
    have hdom_tendsto : Tendsto
        (fun m ↦ ∫ x, ‖ψ m x - F.indicator (fun _ ↦ (1 : ℝ)) x‖ ∂μ) atTop (𝓝 0) := by
      have hlim : (∫ _ : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← hlim]
      refine tendsto_integral_of_dominated_convergence (B2.indicator (fun _ ↦ (1 : ℝ)))
        (fun m ↦ ((hψ_lip m).continuous.measurable.sub
          (measurable_const.indicator hFcl.measurableSet)).aestronglyMeasurable.norm)
        ((integrable_indicator_iff hB2meas).mpr (integrableOn_const hB2fin.ne))
        (fun m ↦ Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs, abs_abs] using hdom_bound m x)
        (Eventually.of_forall fun x ↦ by
          have hsub0 : Tendsto (fun m ↦ ψ m x - F.indicator (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0) := by
            simpa [sub_self] using (hψ_tendsto x).sub_const (F.indicator (fun _ ↦ (1 : ℝ)) x)
          have habs0 := (continuous_abs.tendsto 0).comp hsub0
          rw [abs_zero] at habs0
          exact habs0)
    have hdom_enn : Tendsto
        (fun m ↦ eLpNorm (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) 1 μ) atTop (𝓝 0) := by
      have heq : ∀ m, eLpNorm (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) 1 μ =
          ENNReal.ofReal (∫ x, ‖ψ m x - F.indicator (fun _ ↦ (1 : ℝ)) x‖ ∂μ) := by
        intro m
        have haesm_m : AEStronglyMeasurable (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) μ :=
          ((hψ_lip m).continuous.measurable.sub
            (measurable_const.indicator hFcl.measurableSet)).aestronglyMeasurable
        have hint : Integrable (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) μ :=
          Integrable.mono'
            ((integrable_indicator_iff hB2meas).mpr (integrableOn_const hB2fin.ne))
            haesm_m (Eventually.of_forall (hdom_bound m))
        rw [eLpNorm_one_eq_lintegral_eNorm haesm_m,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint]
        rfl
      simp_rw [heq]
      simpa using ENNReal.tendsto_ofReal hdom_tendsto
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp hdom_enn (ε / 3) hε3).exists
    refine ⟨ψ m, ⟨(m : ℝ) + 1, by positivity⟩, (N : ℝ) + 2, by positivity, hψ_lip m,
      hψ_supp m, ?_⟩
    have hsplit : ψ m - A.indicator (fun _ ↦ (1 : ℝ)) =
        (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) +
          (F.indicator (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ))) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hAB_ne_top : μ (A \ B) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hμA).ne
    have hFA_bound : eLpNorm (F.indicator (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ <
        ε / 3 + ε / 3 := by
      have hdiff_ind : ∀ x, ‖F.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ≤
          ((A \ F).indicator (fun _ ↦ (1 : ℝ≥0∞))) x := by
        intro x
        by_cases hxF : x ∈ F
        · have hxA : x ∈ A := (hFAB hxF).1
          simp [hxF, hxA]
        · by_cases hxA : x ∈ A <;> simp [hxF, hxA]
      have haesm_FA : AEStronglyMeasurable
          (F.indicator (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ))) μ :=
        ((measurable_const.indicator hFcl.measurableSet).sub
          (measurable_const.indicator hA)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm haesm_FA]
      calc
        ∫⁻ x, ‖F.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ∂μ
          ≤ ∫⁻ x, ((A \ F).indicator (fun _ ↦ (1 : ℝ≥0∞))) x ∂μ := lintegral_mono hdiff_ind
        _ = μ (A \ F) := lintegral_indicator_one (hA.diff hFcl.measurableSet)
        _ ≤ μ ((A \ B) ∪ ((A ∩ B) \ F)) :=
            measure_mono fun x ⟨hxA, hxF⟩ ↦ by
              by_cases hxB : x ∈ B <;> simp [hxA, hxF, hxB]
        _ ≤ μ (A \ B) + μ ((A ∩ B) \ F) := measure_union_le _ _
        _ < ε / 3 + ε / 3 := by
            rw [Measure.restrict_apply ((hA.inter hBmeas).diff hFcl.measurableSet),
              inter_eq_self_of_subset_left (sdiff_subset.trans inter_subset_right)] at hFapprox
            exact ENNReal.add_lt_add_of_le_of_lt hAB_ne_top hN hFapprox
    have hm_ne_top : eLpNorm (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) 1 μ ≠ ∞ :=
      ne_top_of_le_ne_top hε3_top hm
    calc
      eLpNorm (ψ m - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ
        ≤ eLpNorm (ψ m - F.indicator (fun _ ↦ (1 : ℝ))) 1 μ +
            eLpNorm (F.indicator (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ := by
          rw [hsplit]; exact eLpNorm_add_le le_rfl
      _ < ε / 3 + (ε / 3 + ε / 3) := ENNReal.add_lt_add_of_le_of_lt hm_ne_top hm hFA_bound
      _ = ε := by
          calc
            ε / 3 + (ε / 3 + ε / 3) = 3 * (ε / 3) := by ring
            _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

private lemma exists_lipschitz_bounded_approx_memLp_one {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) (x₀ : X) {f : X → ℝ}
    (hf : MemLp f 1 μ) {ε : ℝ≥0∞} (hε : 0 < ε) (hε_top : ε < ∞) :
    ∃ (φ : X → ℝ) (K : ℝ≥0) (R₀ : ℝ),
      0 < R₀ ∧ LipschitzWith K φ ∧ (∀ x, x ∉ Metric.ball x₀ R₀ → φ x = 0) ∧
        eLpNorm (φ - f) 1 μ < ε := by
  have _ : BorelSpace X := hμ.borelSpace
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hε2_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hε_top.ne (by simp)
  let F : Lp ℝ 1 μ := hf.toLp f
  have hdense := Lp.simpleFunc.denseRange (E := ℝ) (p := 1) (μ := μ) ENNReal.one_ne_top
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp hdense F (ε / 2).toReal
    (ENNReal.toReal_pos hε2.ne' hε2_top)
  have hs_approx : ∀ s : Lp.simpleFunc ℝ 1 μ, ∀ δ : ℝ≥0∞, 0 < δ → δ < ∞ →
      ∃ (φ : X → ℝ) (K : ℝ≥0) (R₀ : ℝ),
        0 < R₀ ∧ LipschitzWith K φ ∧ (∀ x, x ∉ Metric.ball x₀ R₀ → φ x = 0) ∧
          eLpNorm (φ - (s : X → ℝ)) 1 μ < δ := by
    intro s
    refine Lp.simpleFunc.induction (E := ℝ) (p := 1) (μ := μ) one_ne_zero ENNReal.one_ne_top
      (P := fun s ↦ ∀ δ : ℝ≥0∞, 0 < δ → δ < ∞ →
        ∃ (φ : X → ℝ) (K : ℝ≥0) (R₀ : ℝ),
          0 < R₀ ∧ LipschitzWith K φ ∧ (∀ x, x ∉ Metric.ball x₀ R₀ → φ x = 0) ∧
            eLpNorm (φ - (s : X → ℝ)) 1 μ < δ)
      ?_ ?_ s
    · intro c A hA hμA δ hδ hδ_top
      rcases eq_or_ne c 0 with rfl | hc
      · refine ⟨fun _ ↦ 0, 0, 1, zero_lt_one, LipschitzWith.const 0, fun _ _ ↦ rfl, ?_⟩
        have hae : ((fun _ : X ↦ (0 : ℝ)) -
            (Lp.simpleFunc.indicatorConst 1 hA hμA.ne (0 : ℝ) : X → ℝ)) =ᵐ[μ] 0 := by
          filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hA) (hμs := hμA.ne)
            (c := (0 : ℝ))] with x hx
          simp only [Pi.sub_apply, Pi.zero_apply]
          change (0 : ℝ) - ((indicatorConstLp 1 hA hμA.ne (0 : ℝ) : Lp ℝ 1 μ) : X → ℝ) x = 0
          rw [hx]; simp
        rw [eLpNorm_congr_ae hae]; simpa using hδ
      · let c' : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
        have hc'_pos : 0 < (c' : ℝ≥0∞) := ENNReal.coe_pos.mpr (abs_pos.mpr hc)
        have hδc : 0 < δ / c' := ENNReal.div_pos hδ.ne' ENNReal.coe_ne_top
        have hδc_top : δ / c' < ∞ := ENNReal.div_lt_top hδ_top.ne hc'_pos.ne'
        obtain ⟨φ₀, K₀, R₀, hR₀, hlip₀, hsupp₀, happrox₀⟩ :=
          exists_lipschitz_bounded_approx_indicator hμ x₀ hA hμA hδc hδc_top
        refine ⟨fun x ↦ c * φ₀ x, c' * K₀, R₀, hR₀, ?_, fun x hx ↦ by simp [hsupp₀ x hx], ?_⟩
        · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hlip₀.dist_le_mul x y)
            (abs_nonneg c)
        · have hae : ((fun x ↦ c * φ₀ x) -
              (Lp.simpleFunc.indicatorConst 1 hA hμA.ne c : X → ℝ)) =ᵐ[μ]
              c • (φ₀ - A.indicator (fun _ ↦ (1 : ℝ))) := by
            filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hA) (hμs := hμA.ne)
              (c := c)] with x hx
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            change c * φ₀ x - ((indicatorConstLp 1 hA hμA.ne c : Lp ℝ 1 μ) : X → ℝ) x =
              c * (φ₀ x - A.indicator (fun _ ↦ (1 : ℝ)) x)
            rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA, mul_sub]
          rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
          have hnorm_c : ‖c‖ₑ = (c' : ℝ≥0∞) := by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_eq_coe_nnreal]; rfl
          calc
            ‖c‖ₑ * eLpNorm (φ₀ - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ
              = (c' : ℝ≥0∞) * eLpNorm (φ₀ - A.indicator (fun _ ↦ (1 : ℝ))) 1 μ := by rw [hnorm_c]
            _ < (c' : ℝ≥0∞) * (δ / c') :=
                ENNReal.mul_lt_mul_right hc'_pos.ne' ENNReal.coe_ne_top happrox₀
            _ = δ := ENNReal.mul_div_cancel hc'_pos.ne' ENNReal.coe_ne_top
    · intro s₁ s₂ hf₁ hf₂ _ ih₁ ih₂ δ hδ hδ_top
      have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
      have hδ2_top : δ / 2 < ∞ := ENNReal.div_lt_top hδ_top.ne (by simp)
      obtain ⟨φ₁, K₁, R₁, hR₁, hlip₁, hsupp₁, happrox₁⟩ := ih₁ (δ / 2) hδ2 hδ2_top
      obtain ⟨φ₂, K₂, R₂, hR₂, hlip₂, hsupp₂, happrox₂⟩ := ih₂ (δ / 2) hδ2 hδ2_top
      refine ⟨φ₁ + φ₂, K₁ + K₂, max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _),
        hlip₁.add hlip₂, fun x hx ↦ ?_, ?_⟩
      · have hx1 : x ∉ Metric.ball x₀ R₁ := fun h ↦
          hx (Metric.ball_subset_ball (le_max_left _ _) h)
        have hx2 : x ∉ Metric.ball x₀ R₂ := fun h ↦
          hx (Metric.ball_subset_ball (le_max_right _ _) h)
        simp [hsupp₁ x hx1, hsupp₂ x hx2]
      · have hae : ((φ₁ + φ₂) -
            ((⟨s₁.toLp hf₁, ⟨s₁, rfl⟩⟩ + ⟨s₂.toLp hf₂, ⟨s₂, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) :
              X → ℝ)) =ᵐ[μ]
            (φ₁ - ((⟨s₁.toLp hf₁, ⟨s₁, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ)) +
              (φ₂ - ((⟨s₂.toLp hf₂, ⟨s₂, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ)) := by
          filter_upwards [Lp.coeFn_add (↑(s₁.toLp hf₁) : Lp ℝ 1 μ)
              (↑(s₂.toLp hf₂) : Lp ℝ 1 μ)] with x hadd
          simp only [Pi.sub_apply, Pi.add_apply] at hadd ⊢
          change φ₁ x + φ₂ x -
              (((s₁.toLp hf₁ : Lp ℝ 1 μ) + (s₂.toLp hf₂ : Lp ℝ 1 μ) : Lp ℝ 1 μ) : X → ℝ) x =
            (φ₁ x - ((s₁.toLp hf₁ : Lp ℝ 1 μ) : X → ℝ) x) +
              (φ₂ x - ((s₂.toLp hf₂ : Lp ℝ 1 μ) : X → ℝ) x)
          rw [hadd]; ring
        rw [eLpNorm_congr_ae hae]
        calc
          eLpNorm ((φ₁ - ((⟨s₁.toLp hf₁, ⟨s₁, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ)) +
              (φ₂ - ((⟨s₂.toLp hf₂, ⟨s₂, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ))) 1 μ
            ≤ eLpNorm (φ₁ - ((⟨s₁.toLp hf₁, ⟨s₁, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ)) 1 μ +
                eLpNorm (φ₂ - ((⟨s₂.toLp hf₂, ⟨s₂, rfl⟩⟩ : Lp.simpleFunc ℝ 1 μ) : X → ℝ)) 1 μ :=
              eLpNorm_add_le le_rfl
          _ < δ / 2 + δ / 2 := ENNReal.add_lt_add happrox₁ happrox₂
          _ = δ := ENNReal.add_halves δ
  obtain ⟨φ, K, R₀, hR₀, hlip, hsupp, happrox⟩ :=
    hs_approx s (ε / 2) hε2 (ENNReal.div_lt_top hε_top.ne (by simp))
  refine ⟨φ, K, R₀, hR₀, hlip, hsupp, ?_⟩
  have hsf : eLpNorm ((s : X → ℝ) - f) 1 μ < ε / 2 := by
    have hcongr : ((s : X → ℝ) - f) =ᵐ[μ] ((s : Lp ℝ 1 μ) - F : Lp ℝ 1 μ) := by
      filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub (s : Lp ℝ 1 μ) F] with x hF hsub
      simp only [Pi.sub_apply] at hsub ⊢
      rw [hsub, hF]
    have hnorm_eq : eLpNorm ((s : Lp ℝ 1 μ) - F : Lp ℝ 1 μ) 1 μ =
        ENNReal.ofReal ‖(s : Lp ℝ 1 μ) - F‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [eLpNorm_congr_ae hcongr, hnorm_eq]
    rw [dist_comm, dist_eq_norm] at hs
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε2.ne' hε2_top)).mpr hs
    exact hlt.trans_eq (ENNReal.ofReal_toReal hε2_top)
  have hsplit : φ - f = (φ - (s : X → ℝ)) + ((s : X → ℝ) - f) := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  calc
    eLpNorm (φ - f) 1 μ
      ≤ eLpNorm (φ - (s : X → ℝ)) 1 μ + eLpNorm ((s : X → ℝ) - f) 1 μ := by
          rw [hsplit]; exact eLpNorm_add_le le_rfl
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add happrox hsf
    _ = ε := ENNReal.add_halves ε

private lemma eLpNorm_setAverage_lipschitz_sub_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) (ballFn : X → Set X) {s : ℝ} (hs0 : 0 < s)
    (hball_meas : ∀ x : X, MeasurableSet (ballFn x))
    (hball_sub : ∀ x : X, ballFn x ⊆ Metric.closedBall x s)
    (hball_pos : ∀ x ∈ μ.support, 0 < μ (ballFn x))
    (hball_fin : ∀ x : X, μ (ballFn x) < ∞)
    (haesm_avg : ∀ {g : X → ℝ}, AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun x ↦ ⨍ y in ballFn x, g y ∂μ) μ)
    {φ : X → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K φ) {x₀ : X} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsupp : ∀ x, x ∉ Metric.ball x₀ R₀ → φ x = 0) :
    eLpNorm ((fun x ↦ ⨍ y in ballFn x, φ y ∂μ) - φ) 1 μ ≤
      ENNReal.ofReal ((K : ℝ) * s) * μ (Metric.ball x₀ (R₀ + s + 1)) := by
  have _ : BorelSpace X := hμ.borelSpace
  let B1 : Set X := Metric.ball x₀ (R₀ + s + 1)
  have hB1meas : MeasurableSet B1 := Metric.isOpen_ball.measurableSet
  have hφ_bdd : ∀ y : X, ‖φ y‖ ≤ |φ x₀| + (K : ℝ) * R₀ := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x₀ R₀
    · rw [Real.norm_eq_abs]
      have hd : dist y x₀ ≤ R₀ := (Metric.mem_ball.mp hy).le
      have hlip_y : |φ y - φ x₀| ≤ (K : ℝ) * dist y x₀ := by
        simpa [Real.dist_eq] using hlip.dist_le_mul y x₀
      have htri_y : |φ y| ≤ |φ x₀| + |φ y - φ x₀| := by
        have h_eq : φ y = φ x₀ + (φ y - φ x₀) := by ring
        calc
          |φ y| = |φ x₀ + (φ y - φ x₀)| := by rw [← h_eq]
          _ ≤ |φ x₀| + |φ y - φ x₀| := abs_add_le _ _
      calc
        |φ y| ≤ |φ x₀| + |φ y - φ x₀| := htri_y
        _ ≤ |φ x₀| + (K : ℝ) * dist y x₀ := by gcongr
        _ ≤ |φ x₀| + (K : ℝ) * R₀ := by gcongr
    · rw [hsupp y hy, norm_zero]
      positivity
  have hae : ∀ᵐ x ∂μ,
      ‖(⨍ y in ballFn x, φ y ∂μ) - φ x‖ₑ ≤
        (B1.indicator (fun _ ↦ ENNReal.ofReal ((K : ℝ) * s))) x := by
    filter_upwards [hasFullSupport_iff_ae.mp hμ.hasFullSupport] with x hx
    by_cases hxB1 : x ∈ B1
    · rw [indicator_of_mem hxB1]
      have hpos : μ (ballFn x) ≠ 0 := (hball_pos x hx).ne'
      have hfin : μ (ballFn x) ≠ ∞ := (hball_fin x).ne
      have hint : IntegrableOn φ (ballFn x) μ :=
        IntegrableOn.of_bound (hball_fin x) hlip.continuous.aestronglyMeasurable
          (|φ x₀| + (K : ℝ) * R₀) (Eventually.of_forall hφ_bdd)
      have hconst_int : IntegrableOn (fun _ : X ↦ φ x) (ballFn x) μ :=
        integrableOn_const hfin
      have hsub_avg : (⨍ y in ballFn x, φ y ∂μ) - φ x =
          ⨍ y in ballFn x, (φ y - φ x) ∂μ := by
        have havg_c : (⨍ _y in ballFn x, φ x ∂μ) = φ x := by
          rw [setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul]
          exact inv_mul_cancel_left₀ (ENNReal.toReal_pos hpos hfin).ne' _
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
          integral_sub hint hconst_int, mul_sub]
        have hmul_c : (μ.real (ballFn x))⁻¹ * ∫ _y in ballFn x, φ x ∂μ = φ x := by
          simpa [setAverage_eq, smul_eq_mul] using havg_c
        rw [hmul_c]
      rw [hsub_avg, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm : |⨍ y in ballFn x, (φ y - φ x) ∂μ| ≤
          ⨍ y in ballFn x, |φ y - φ x| ∂μ := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul]
        exact mul_le_mul (le_of_eq (abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)))
          (by simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ φ y - φ x))
          (abs_nonneg _) (inv_nonneg.mpr measureReal_nonneg)
      refine hnorm.trans ?_
      rw [setAverage_eq, smul_eq_mul]
      have hle_int : ∫ y in ballFn x, |φ y - φ x| ∂μ ≤
          ∫ _y in ballFn x, ((K : ℝ) * s) ∂μ := by
        refine setIntegral_mono_on (hint.sub hconst_int).norm
          (integrableOn_const hfin) (hball_meas x) fun y hy ↦ ?_
        have hyd : dist y x ≤ s := Metric.mem_closedBall.mp (hball_sub x hy)
        have hlip_xy : |φ y - φ x| ≤ (K : ℝ) * dist y x := by
          simpa [Real.dist_eq] using hlip.dist_le_mul y x
        exact hlip_xy.trans (mul_le_mul_of_nonneg_left hyd K.coe_nonneg)
      rw [setIntegral_const, smul_eq_mul] at hle_int
      calc
        (μ.real (ballFn x))⁻¹ * ∫ y in ballFn x, |φ y - φ x| ∂μ
          ≤ (μ.real (ballFn x))⁻¹ * (μ.real (ballFn x) * ((K : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr ENNReal.toReal_nonneg)
        _ = (K : ℝ) * s := inv_mul_cancel_left₀ (ENNReal.toReal_pos hpos hfin).ne' _
    · rw [indicator_of_notMem hxB1]
      dsimp only [B1] at hxB1
      rw [Metric.mem_ball, not_lt] at hxB1
      have hφx : φ x = 0 := hsupp x (fun h ↦ by linarith [Metric.mem_ball.mp h])
      have hφy : ∀ y ∈ ballFn x, φ y = 0 := fun y hy ↦ by
        apply hsupp y; rw [Metric.mem_ball, not_lt]
        have hyd : dist x y ≤ s := by
          rw [dist_comm]; exact Metric.mem_closedBall.mp (hball_sub x hy)
        linarith [dist_triangle x y x₀]
      have havg0 : ⨍ y in ballFn x, φ y ∂μ = 0 := by
        rw [setAverage_eq, setIntegral_congr_fun (hball_meas x) (fun y hy ↦ hφy y hy)]
        simp
      simp [hφx, havg0]
  have haesm_sub : AEStronglyMeasurable ((fun x ↦ ⨍ y in ballFn x, φ y ∂μ) - φ) μ :=
    (haesm_avg hlip.continuous.aestronglyMeasurable).sub hlip.continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm haesm_sub]
  calc
    ∫⁻ x, ‖(⨍ y in ballFn x, φ y ∂μ) - φ x‖ₑ ∂μ
      ≤ ∫⁻ x, (B1.indicator (fun _ ↦ ENNReal.ofReal ((K : ℝ) * s))) x ∂μ := lintegral_mono_ae hae
    _ = ENNReal.ofReal ((K : ℝ) * s) * μ B1 := by
        rw [lintegral_indicator_const hB1meas, mul_comm]

private lemma tendsto_eLpNorm_setAverage_sub_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ}
    (ballFn : ℝ → X → Set X)
    (hball_meas : ∀ (s : ℝ) (x : X), MeasurableSet (ballFn s x))
    (hball_sub : ∀ (s : ℝ) (x : X), 0 < s → ballFn s x ⊆ Metric.closedBall x s)
    (hball_pos : ∀ (s : ℝ) (x : X), x ∈ μ.support → 0 < s → 0 < μ (ballFn s x))
    (hball_fin : ∀ (s : ℝ) (x : X), 0 < s → μ (ballFn s x) < ∞)
    (haesm : ∀ {g : X → ℝ} (s : ℝ), AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun x ↦ ⨍ y in ballFn s x, g y ∂μ) μ)
    (heLp1 : ∀ (s : ℝ) (g : X → ℝ), 0 < s →
      eLpNorm (fun x ↦ ⨍ y in ballFn s x, g y ∂μ) 1 μ ≤ ENNReal.ofReal E * eLpNorm g 1 μ)
    (f : X → ℝ) (hf : MemLp f 1 μ) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ ⨍ y in ballFn (r n) x, f y ∂μ) - f) 1 μ) atTop (𝓝 0) := by
  have _ : BorelSpace X := hμ.borelSpace
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact Eventually.of_forall fun _ ↦ le_top
    let C : ℝ≥0∞ := ENNReal.ofReal E + 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one le_add_self
    have hC_top : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
    have hε2_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hε_top.ne (by simp)
    have hε4 : 0 < (ε / 2) / 2 := ENNReal.div_pos hε2.ne' (by simp)
    have hδ : 0 < (ε / 2) / C := ENNReal.div_pos hε2.ne' hC_top
    have hδ_top : (ε / 2) / C < ∞ := ENNReal.div_lt_top hε2_top hC_pos.ne'
    obtain ⟨φ, K, R₀, hR₀, hlip, hsupp, happrox⟩ :=
      exists_lipschitz_bounded_approx_memLp_one hμ x₀ hf hδ hδ_top
    have hB1fin : μ (Metric.ball x₀ (R₀ + 2)) ≠ ∞ :=
      (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x₀ (R₀ + 2)).ne
    have h_lip_tendsto :
        Tendsto (fun n ↦ ENNReal.ofReal ((K : ℝ) * r n) * μ (Metric.ball x₀ (R₀ + 2)))
          atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ENNReal.ofReal ((K : ℝ) * r n)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n ↦ (K : ℝ) * r n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (K : ℝ))).mul hr_tendsto
        simpa using ENNReal.tendsto_ofReal hmul
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hB1fin)
    filter_upwards [ENNReal.tendsto_nhds_zero.mp h_lip_tendsto ((ε / 2) / 2) hε4,
      (Metric.tendsto_nhds.mp hr_tendsto 1 zero_lt_one)] with n hlip_small hr_small
    have hrn_lt1 : r n < 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hr_small; exact hr_small
    let avg : (X → ℝ) → X → ℝ := fun g x ↦ ⨍ y in ballFn (r n) x, g y ∂μ
    have hφ_bdd : ∀ y : X, ‖φ y‖ ≤ |φ x₀| + (K : ℝ) * R₀ := fun y ↦ by
      by_cases hy : y ∈ Metric.ball x₀ R₀
      · rw [Real.norm_eq_abs]
        have hd : dist y x₀ ≤ R₀ := (Metric.mem_ball.mp hy).le
        have hlip_y : |φ y - φ x₀| ≤ (K : ℝ) * dist y x₀ := by
          simpa [Real.dist_eq] using hlip.dist_le_mul y x₀
        have htri_y : |φ y| ≤ |φ x₀| + |φ y - φ x₀| := by
          have h_eq : φ y = φ x₀ + (φ y - φ x₀) := by ring
          calc
            |φ y| = |φ x₀ + (φ y - φ x₀)| := by rw [← h_eq]
            _ ≤ |φ x₀| + |φ y - φ x₀| := abs_add_le _ _
        calc
          |φ y| ≤ |φ x₀| + |φ y - φ x₀| := htri_y
          _ ≤ |φ x₀| + (K : ℝ) * dist y x₀ := by gcongr
          _ ≤ |φ x₀| + (K : ℝ) * R₀ := by gcongr
      · rw [hsupp y hy, norm_zero]
        positivity
    have hsplit : avg f - f = (avg (f - φ) + (avg φ - φ)) + (φ - f) := by
      ext x
      have hlin : avg f x - avg φ x = avg (f - φ) x := by
        dsimp only [avg]
        have _ : Fact (μ (ballFn (r n) x) < ∞) := ⟨hball_fin (r n) x (hr_pos n)⟩
        have hfB : IntegrableOn f (ballFn (r n) x) μ := (hf.restrict _).integrable le_rfl
        have hφB : IntegrableOn φ (ballFn (r n) x) μ :=
          IntegrableOn.of_bound (hball_fin (r n) x (hr_pos n)) hlip.continuous.aestronglyMeasurable
            (|φ x₀| + (K : ℝ) * R₀) (Eventually.of_forall hφ_bdd)
        simp only [setAverage_eq, smul_eq_mul, Pi.sub_apply]
        rw [← mul_sub, ← integral_sub hfB hφB]
      simp only [Pi.add_apply, Pi.sub_apply] at hlin ⊢
      linarith
    have h1 : eLpNorm (avg (f - φ)) 1 μ ≤ ENNReal.ofReal E * eLpNorm (f - φ) 1 μ :=
      heLp1 (r n) (f - φ) (hr_pos n)
    have hball_mono : μ (Metric.ball x₀ (R₀ + r n + 1)) ≤ μ (Metric.ball x₀ (R₀ + 2)) :=
      measure_mono (Metric.ball_subset_ball (by linarith))
    have h2 : eLpNorm (avg φ - φ) 1 μ < ε / 2 :=
      (eLpNorm_setAverage_lipschitz_sub_le hμ (ballFn (r n)) (hr_pos n)
        (fun x ↦ hball_meas (r n) x)
        (fun x ↦ hball_sub (r n) x (hr_pos n))
        (fun x hx ↦ hball_pos (r n) x hx (hr_pos n))
        (fun x ↦ hball_fin (r n) x (hr_pos n))
        (fun hg ↦ haesm (r n) hg)
        hlip hR₀ hsupp).trans_lt
          ((mul_le_mul_of_nonneg_left hball_mono zero_le).trans_lt
            (hlip_small.trans_lt (ENNReal.half_lt_self hε2.ne' hε2_top)))
    have h3 : eLpNorm (f - φ) 1 μ = eLpNorm (φ - f) 1 μ := by rw [← neg_sub φ f, eLpNorm_neg]
    have htri1 : eLpNorm ((fun x ↦ ⨍ y in ballFn (r n) x, f y ∂μ) - f) 1 μ ≤
        eLpNorm (avg (f - φ) + (avg φ - φ)) 1 μ + eLpNorm (φ - f) 1 μ := by
      change eLpNorm (avg f - f) 1 μ ≤ _
      rw [hsplit]
      exact eLpNorm_add_le le_rfl
    have htri2 : eLpNorm (avg (f - φ) + (avg φ - φ)) 1 μ ≤
        eLpNorm (avg (f - φ)) 1 μ + eLpNorm (avg φ - φ) 1 μ :=
      eLpNorm_add_le le_rfl
    have hC_eq : ENNReal.ofReal E * eLpNorm (φ - f) 1 μ + eLpNorm (avg φ - φ) 1 μ +
        eLpNorm (φ - f) 1 μ = C * eLpNorm (φ - f) 1 μ + eLpNorm (avg φ - φ) 1 μ := by
      dsimp only [C]; rw [add_mul, one_mul]; ac_rfl
    have hlt_eps : eLpNorm ((fun x ↦ ⨍ y in ballFn (r n) x, f y ∂μ) - f) 1 μ < ε := by
      calc
        eLpNorm ((fun x ↦ ⨍ y in ballFn (r n) x, f y ∂μ) - f) 1 μ
          ≤ eLpNorm (avg (f - φ) + (avg φ - φ)) 1 μ + eLpNorm (φ - f) 1 μ := htri1
        _ ≤ (eLpNorm (avg (f - φ)) 1 μ + eLpNorm (avg φ - φ) 1 μ) + eLpNorm (φ - f) 1 μ :=
            add_le_add_left htri2 _
        _ ≤ (ENNReal.ofReal E * eLpNorm (f - φ) 1 μ + eLpNorm (avg φ - φ) 1 μ) +
              eLpNorm (φ - f) 1 μ :=
            add_le_add_left (add_le_add_left h1 _) _
        _ = C * eLpNorm (φ - f) 1 μ + eLpNorm (avg φ - φ) 1 μ := by rw [h3, hC_eq]
        _ < C * ((ε / 2) / C) + ε / 2 :=
            ENNReal.add_lt_add (ENNReal.mul_lt_mul_right hC_pos.ne' hC_top happrox) h2
        _ = ε := by
            rw [ENNReal.mul_div_cancel hC_pos.ne' hC_top, ENNReal.add_halves]
    exact hlt_eps.le
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty μ]
    simp

/-- `[Al1, Theorem 3.1]`: on any metric measure space $(X, d, \mu)$ with the equal-radius
Besicovitch intersection property, open-ball averages $A_{r_n, \mu} f$ converge to $f$ in
$L^1(\mu)$ whenever $f \in L^1(\mu)$ and $r_n \to 0^+$. -/
theorem tendsto_eLpNorm_openAveragingOp_sub_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    (f : X → ℝ) (hf : MemLp f 1 μ) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (openAveragingOp μ f (r n) - f) 1 μ) atTop (𝓝 0) :=
  have _ : BorelSpace X := hμ.borelSpace
  tendsto_eLpNorm_setAverage_sub_zero hμ (fun s x ↦ Metric.ball x s)
    (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
    (fun _ _ _ ↦ Metric.ball_subset_closedBall)
    (fun _ _ hx hs ↦ measure_ball_pos_of_mem_support hx hs)
    (fun s x _ ↦ isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x s)
    (fun s hg ↦ (measurable_openAveragingOp_of_aestronglyMeasurable hg s).aestronglyMeasurable)
    (fun s g hs ↦ by
      have h := eLpNorm_openAveragingOp_le hE hμ.isTauAdditive hs g le_rfl ENNReal.one_ne_top
      simpa [openAveragingOp_def] using h)
    f hf hr_pos hr_tendsto

/-- Almost-everywhere convergent subsequence of open-ball averages $A_{r_n, \mu} f \to f$ as
$r_n \to 0^+$ for $f \in L^1(\mu)$. -/
theorem exists_subseq_ae_tendsto_openAveragingOp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    (f : X → ℝ) (hf : MemLp f 1 μ) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun j ↦ openAveragingOp μ f (r (φ j)) x) atTop (𝓝 (f x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_openAveragingOp_sub_zero hμ hE f hf hr_pos hr_tendsto)).exists_seq_tendsto_ae

/-- Closed-ball counterpart of `tendsto_eLpNorm_openAveragingOp_sub_zero`. -/
theorem tendsto_eLpNorm_closedAveragingOp_sub_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    (f : X → ℝ) (hf : MemLp f 1 μ) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (closedAveragingOp μ f (r n) - f) 1 μ) atTop (𝓝 0) :=
  have _ : BorelSpace X := hμ.borelSpace
  tendsto_eLpNorm_setAverage_sub_zero hμ (fun s x ↦ Metric.closedBall x s)
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun _ _ _ ↦ Subset.rfl)
    (fun _ _ hx hs ↦ measure_closedBall_pos_of_mem_support hx hs)
    (fun s x _ ↦ isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x s)
    (fun s hg ↦ aestronglyMeasurable_closedAveragingOp hμ hg s)
    (fun s g hs ↦ by
      have h := eLpNorm_closedAveragingOp_le hμ hE hs g le_rfl ENNReal.one_ne_top
      simpa [closedAveragingOp_def] using h)
    f hf hr_pos hr_tendsto

/-- Almost-everywhere convergent subsequence of closed-ball averages $A_{r_n, \mu} f \to f$ as
$r_n \to 0^+$ for $f \in L^1(\mu)$. -/
theorem exists_subseq_ae_tendsto_closedAveragingOp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    (f : X → ℝ) (hf : MemLp f 1 μ) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun j ↦ closedAveragingOp μ f (r (φ j)) x) atTop (𝓝 (f x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_closedAveragingOp_sub_zero hμ hE f hf hr_pos hr_tendsto)).exists_seq_tendsto_ae

end Papers.arxiv_2403_10437
