module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Dynamics.Attractor.Continuity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2405_11680.AttractorsAndErgodic
public import Papers.arxiv_2405_11680.ParameterSpace

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Pullback Upper Invariant Graph, Measure, and Continuity (`arXiv:2405.11680v1`)

This module formalizes Borel measurability of `measureBasin (skewMap α β σ) μ`, $\sigma$-compact
full-measure projection from the bilateral extension $\Theta$ to $\mathbb{S}^1$, almost-sure
vanishing of the Cesàro $\liminf$ under convergence in probability (`lemma:App_convprob`), and
the pullback upper branch $a^+_{\beta,\sigma}$, graph map $\Pi^+_{\beta,\sigma}$, ergodic measure
$\mu^+_{\beta,\sigma}$, and compact invariant attractor $\mathcal{A}^+_{\beta,\sigma}$ together
with joint, weak, and Hausdorff continuity from Appendices A.2–A.5 and A.17 of Ashwin, Newman,
and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `measurableSet_measureBasin_skewMap`: Borel measurability of `measureBasin (skewMap α β σ) μ`.
* `exists_fullMeasure_proj_of_ae_theta`: $\sigma$-compact Borel full-measure projection from
  $(\Theta, \tilde{\mathbb{P}})$ to $(\mathbb{S}^1, \mathbb{P})$.
* `ae_liminf_cesaro_eq_zero_of_tendstoInMeasure`: **Lemma 11 (`lemma:App_convprob`)** on
  almost-sure vanishing of $\liminf_{N \to \infty} \frac{1}{N}\sum_{n=1}^N X_n$.
* `upperSeq`, `upperLowerSeq`, `upperGraph`, `upperMap`, `upperMeasure`, `upperAttr`: upper-branch
  pullback graph, factor map, invariant measure, and compact support.
* `continuousOn_upperGraph`, `continuousOn_upperMap`, `continuousOn_upperMeasure`,
  `upperAttrCompacts`, `continuous_upperAttrCompacts`: joint, weak, and Hausdorff continuity.
* `upperGraph_thetaShift`, `semiconj_upperMap`, `ergodic_upperMeasure`,
  `isInvariantSet_upperAttr`, `support_upperMeasure_eq_upperAttr`: invariance and ergodicity.

## Source correspondence

* Section 3.1 (pp. 9–10) and Appendices A.2–A.5 (`sec:A1`–`sec:App_ergcts`, pp. 19–20):
  construction, invariance, ergodicity, support, and weak/Hausdorff continuity of
  $\mu^+_{\beta,\sigma}$ and $\mathcal{A}^+_{\beta,\sigma}$.
* Appendix A.17 (`lemma:App_convprob`, p. 25): Cesàro $\liminf$ vanishing under convergence in
  probability.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 0: Measure-basin measurability, $\Theta$-projection, and `lemma:App_convprob` -/

lemma tendsto_cesaro_shift_iff {u : ℕ → ℝ} {C c : ℝ} (hu : ∀ n : ℕ, |u n| ≤ C) :
    Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), u n) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), u (n + 1))
        atTop (𝓝 c) := by
  let A (N : ℕ) : ℝ := (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), u n
  let B (N : ℕ) : ℝ := (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), u (n + 1)
  have hB (N : ℕ) : |B N| ≤ C := by
    have hpos : (0 : ℝ) < N + 1 := by positivity
    calc |B N| = (N + 1 : ℝ)⁻¹ * |∑ n ∈ Finset.range (N + 1), u (n + 1)| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      _ ≤ (N + 1 : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), C := by
          gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hu _)
      _ = C := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hpos.ne']
  have hdiff (N : ℕ) : A (N + 1) - B N = (N + 2 : ℝ)⁻¹ * (u 0 - B N) := by
    have hsumB : ∑ n ∈ Finset.range (N + 1), u (n + 1) = (N + 1 : ℝ) * B N := by
      simp only [B]; field_simp [(by positivity : (0 : ℝ) < N + 1).ne']
    simp only [A, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ' u (N + 1), hsumB]
    field_simp [(by positivity : (0 : ℝ) < N + 2).ne']; ring
  have hzero : Tendsto (fun N : ℕ ↦ A (N + 1) - B N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) <| by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))).const_mul (|u 0| + C)
    rw [Real.norm_eq_abs, hdiff N, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ N + 2)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (u 0) (B N), hB N]) (by positivity)
  exact ⟨fun hA ↦ by simpa only [sub_zero] using
      (((tendsto_add_atTop_iff_nat 1).mpr hA).sub hzero).congr fun N ↦ sub_sub_cancel _ _,
    fun hB' ↦ (tendsto_add_atTop_iff_nat 1).mp <| by
      simpa only [zero_add] using (hzero.add hB').congr fun N ↦ sub_add_cancel _ _⟩

lemma mem_measureBasin_iff_map {F : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {μ : ProbabilityMeasure (ℝ × Circle2Pi)} {p : ℝ × Circle2Pi} :
    p ∈ measureBasin F μ ↔ F p ∈ measureBasin F μ := by
  simp only [mem_measureBasin_iff_forall_integral]
  exact forall_congr' fun g ↦ tendsto_cesaro_shift_iff fun n ↦ by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (F^[n] p)

private lemma skewMap_mem_abs_box (α β σ : ℝ) (p : ℝ × Circle2Pi) :
    skewMap α β σ p ∈ Set.Icc (β - |α| * (Real.pi / 2) - |σ| - 1)
        (β + |α| * (Real.pi / 2) + |σ| + 1) ×ˢ (Set.univ : Set Circle2Pi) := by
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  all_goals
    rw [skewMap_def, fiberMap_eq_arctan]
    have ha := abs_le.mp <| (abs_mul α (Real.arctan p.1)).trans_le
      (mul_le_mul_of_nonneg_left (abs_arctan_le_pi_div_two p.1) (abs_nonneg α))
    have hc := abs_le.mp <| (abs_mul σ (circleCos p.2)).trans_le
      (mul_le_of_le_one_right (abs_nonneg σ) (abs_circleCos_le_one p.2))
    linarith

private lemma measureBasin_eq_empty_of_compl_ne_zero {α β σ : ℝ}
    {μ : ProbabilityMeasure (ℝ × Circle2Pi)} {K : Set (ℝ × Circle2Pi)}
    (hK_cl : IsClosed K) (hKne : K.Nonempty) (hstep : ∀ p, skewMap α β σ p ∈ K)
    (hcompl : (μ : Measure (ℝ × Circle2Pi)) Kᶜ ≠ 0) : measureBasin (skewMap α β σ) μ = ∅ := by
  by_contra hne; obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h01 (w : ℝ × Circle2Pi) : 0 ≤ min 1 (Metric.infDist w K) ∧
      min 1 (Metric.infDist w K) ≤ 1 := ⟨le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩
  let f : (ℝ × Circle2Pi) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ min 1 (Metric.infDist z K), continuous_const.min (Metric.continuous_infDist_pt K)⟩
    1 fun z y ↦ by
    simp only [Real.dist_eq, ContinuousMap.coe_mk, abs_sub_le_iff]
    exact ⟨by linarith [(h01 z).2, (h01 y).1], by linarith [(h01 z).1, (h01 y).2]⟩
  have horb (n : ℕ) : f ((skewMap α β σ)^[n] (skewMap α β σ p)) = 0 := by
    have hmem : (skewMap α β σ)^[n] (skewMap α β σ p) ∈ K := by
      rw [← iterate_succ_apply, iterate_succ_apply']; exact hstep _
    simp [f, Metric.infDist_zero_of_mem hmem]
  have htend := (mem_measureBasin_iff_forall_integral.mp (mem_measureBasin_iff_map.mp hp)) f
  simp_rw [horb, Finset.sum_const_zero, mul_zero] at htend
  have hae_zero : (f : ℝ × Circle2Pi → ℝ) =ᵐ[(μ : Measure (ℝ × Circle2Pi))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z ↦ (h01 z).1)
      (f.integrable _)).mp (tendsto_nhds_unique htend tendsto_const_nhds)
  exact hcompl (measure_mono_null (fun z hz ↦
    (lt_min zero_lt_one ((hK_cl.notMem_iff_infDist_pos hKne).mp hz)).ne') (ae_iff.mp hae_zero))

/-- The measure basin of attraction `measureBasin (skewMap α β σ) μ` is a Borel measurable set in
$\mathbb{R} \times \mathbb{S}^1$ for every $\alpha, \beta, \sigma \in \mathbb{R}$ and every
probability measure $\mu$. -/
theorem measurableSet_measureBasin_skewMap (α β σ : ℝ)
    (μ : ProbabilityMeasure (ℝ × Circle2Pi)) :
    MeasurableSet (measureBasin (skewMap α β σ) μ) := by
  let a : ℝ := β - |α| * (Real.pi / 2) - |σ| - 1
  let b : ℝ := β + |α| * (Real.pi / 2) + |σ| + 1
  have hab : a ≤ b := by
    have h0 : 0 ≤ |α| * (Real.pi / 2) := by positivity
    dsimp [a, b]; linarith [abs_nonneg σ]
  let K : Set (ℝ × Circle2Pi) := Set.Icc a b ×ˢ (Set.univ : Set Circle2Pi)
  have hstep : ∀ p : ℝ × Circle2Pi, skewMap α β σ p ∈ K := skewMap_mem_abs_box α β σ
  by_cases hcompl : (μ : Measure (ℝ × Circle2Pi)) Kᶜ = 0
  · have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
    let clampK : C(ℝ × Circle2Pi, K) :=
      ⟨fun p ↦ ⟨(max a (min p.1 b), p.2),
        ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, mem_univ _⟩⟩,
      ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
        continuous_snd).subtype_mk _⟩
    let extFun (g : C(K, ℝ)) : (ℝ × Circle2Pi) →ᵇ ℝ :=
      (BoundedContinuousFunction.mkOfCompact g).compContinuous clampK
    let avg (h : (ℝ × Circle2Pi) →ᵇ ℝ) (q : ℝ × Circle2Pi) (N : ℕ) : ℝ :=
      (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), h ((skewMap α β σ)^[n] q)
    have hext_eq (g : C(K, ℝ)) {z : ℝ × Circle2Pi} (hz : z ∈ K) : extFun g z = g ⟨z, hz⟩ := by
      simp only [extFun, BoundedContinuousFunction.compContinuous_apply,
        BoundedContinuousFunction.mkOfCompact_apply]
      congr 1; ext <;> simp [clampK, min_eq_left hz.1.2, max_eq_right hz.1.1]
    let S : Set (ℝ × Circle2Pi) := {q | ∀ g ∈ D, Tendsto (avg (extFun g) q) atTop
      (𝓝 (∫ z, extFun g z ∂(μ : Measure (ℝ × Circle2Pi))))}
    have hiff_K : ∀ q ∈ K, q ∈ measureBasin (skewMap α β σ) μ ↔ q ∈ S := by
      intro q hqK
      refine ⟨fun hq g _ ↦ (mem_measureBasin_iff_forall_integral.mp hq) (extFun g), fun hqS ↦ ?_⟩
      rw [mem_measureBasin_iff_forall_integral]; intro f; rw [Metric.tendsto_atTop]; intro ε hε
      let fK : C(K, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨g, hgf, hgD⟩ := Metric.dense_iff.mp hD_dense fK (ε / 4) (by positivity)
      have hpt_K : ∀ z ∈ K, |extFun g z - f z| ≤ ε / 4 := fun z hz ↦ by
        rw [hext_eq g hz]; simpa [Real.dist_eq, fK] using
          ((ContinuousMap.dist_apply_le_dist _).trans_lt (Metric.mem_ball.mp hgf)).le
      have hint_diff : |∫ z, extFun g z ∂(μ : Measure (ℝ × Circle2Pi)) -
          ∫ z, f z ∂(μ : Measure (ℝ × Circle2Pi))| ≤ ε / 4 := by
        rw [← integral_sub ((extFun g).integrable _) (f.integrable _)]
        exact abs_integral_le_integral_abs.trans ((integral_mono_ae (((extFun g).integrable _).sub
          (f.integrable _)).abs (integrable_const _) (Eventually.mono (ae_iff.mpr hcompl)
          hpt_K)).trans_eq (by simp))
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hqS g hgD) (ε / 4) (by positivity)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have horb_K (n : ℕ) : (skewMap α β σ)^[n] q ∈ K := by
        cases n with | zero => exact hqK | succ m => rw [iterate_succ_apply']; exact hstep _
      have havg_diff : |avg f q N - avg (extFun g) q N| ≤ ε / 4 := by
        have hpos : (0 : ℝ) < N + 1 := by positivity
        dsimp only [avg]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n _ ↦ (abs_sub_comm _ _).trans_le (hpt_K _ (horb_K n))))
          (inv_nonneg.mpr hpos.le)).trans_eq ?_
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hpos.ne']
      rw [Real.dist_eq]; linarith [show |avg (extFun g) q N -
          ∫ z, extFun g z ∂(μ : Measure (ℝ × Circle2Pi))| < ε / 4 by
          simpa only [Real.dist_eq] using hN₀ N hN,
        abs_sub_le (avg f q N) (avg (extFun g) q N) (∫ z, f z ∂(μ : Measure (ℝ × Circle2Pi))),
        abs_sub_le (avg (extFun g) q N) (∫ z, extFun g z ∂(μ : Measure (ℝ × Circle2Pi)))
          (∫ z, f z ∂(μ : Measure (ℝ × Circle2Pi)))]
    have hS_meas : MeasurableSet S := by
      rw [show S = ⋂ g ∈ D, ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {q : ℝ × Circle2Pi |
          |avg (extFun g) q n - ∫ z, extFun g z ∂(μ : Measure (ℝ × Circle2Pi))| <
            (k + 1 : ℝ)⁻¹} from by
        ext q; simp only [S, mem_iInter, mem_ofPred_eq, mem_iUnion]
        refine forall₂_congr fun g _ ↦ ?_; rw [Metric.tendsto_atTop]
        refine ⟨fun h k ↦ h (k + 1 : ℝ)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun n hn ↦ lt_trans (hN n hn) (by simpa [one_div] using hk)⟩]
      refine MeasurableSet.biInter hD_count fun g _ ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (to_countable _) fun n _ ↦
          (isOpen_Iio.preimage ((continuous_const.mul (continuous_finsetSum _ fun j _ ↦
            (extFun g).continuous.comp ((continuous_skewMap α β σ).iterate j))).sub
            continuous_const).abs).measurableSet
    rw [show measureBasin (skewMap α β σ) μ = skewMap α β σ ⁻¹' S from
      Set.ext fun p ↦ by rw [mem_preimage, mem_measureBasin_iff_map, hiff_K _ (hstep p)]]
    exact hS_meas.preimage (measurable_skewMap α β σ)
  · simp [measureBasin_eq_empty_of_compl_ne_zero (isClosed_Icc.prod isClosed_univ)
      ⟨(a, 0), ⟨le_rfl, hab⟩, mem_univ _⟩ hstep hcompl]

/-- Given any $\tilde{\mathbb{P}}$-a.e. property $P$ on $\Theta$, inner regularity yields a Borel
set $R \subseteq \mathbb{S}^1$ of $\mathbb{P}$-full measure ($R^c$ has measure $0$) such that
every $\theta_0 \in R$ lifts to a bilateral orbit $\boldsymbol{\theta} \in \Theta$ satisfying
$\theta_0 = \boldsymbol{\theta}_0$ and $P(\boldsymbol{\theta})$. -/
theorem exists_fullMeasure_proj_of_ae_theta {P : Theta → Prop}
    (hP : ∀ᵐ θ : Theta ∂thetaProbMeasure, P θ) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      ∀ θ₀ ∈ R, ∃ θ : Theta, θ.1 0 = θ₀ ∧ P θ := by
  obtain ⟨N, hNP, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hS_meas : MeasurableSet Nᶜ := hN_meas.compl
  have hS_one : thetaProbMeasure Nᶜ = 1 := by
    rw [measure_compl hN_meas (measure_ne_top _ _), hN_zero, measure_univ, tsub_zero]
  have hreg := Measure.WeaklyRegular.innerRegular_measurable (μ := thetaProbMeasure)
  have hex (k : ℕ) : ∃ F : Set Theta, F ⊆ Nᶜ ∧ IsClosed F ∧
      (1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 2)⁻¹ < thetaProbMeasure F := by
    refine hreg ⟨hS_meas, measure_ne_top _ _⟩ ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 2)⁻¹) ?_
    rw [hS_one]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, by norm_num⟩))
  choose F hFN hF_cl hF_gt using hex
  let R : Set Circle2Pi := ⋃ k : ℕ, bilateralProj triplingMap 0 '' F k
  have hR_meas : MeasurableSet R := MeasurableSet.iUnion fun k ↦
    ((hF_cl k).isCompact.image (continuous_thetaProj 0)).isClosed.measurableSet
  have hR_one : circleProbMeasure R = 1 := by
    refine le_antisymm prob_le_one (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
    have hsub : F k ⊆ bilateralProj triplingMap 0 ⁻¹' R := fun θ hθ ↦
      mem_iUnion.mpr ⟨k, θ, hθ, rfl⟩
    have hle1 : thetaProbMeasure (F k) ≤ circleProbMeasure R :=
      (measure_mono hsub).trans_eq
        ((measurePreserving_thetaProj 0).measure_preimage hR_meas.nullMeasurableSet)
    have hinv_le : ((k : ℝ≥0∞) + 2)⁻¹ ≤ (ε : ℝ≥0∞) :=
      (ENNReal.inv_le_inv.mpr (le_add_of_le_of_nonneg le_rfl zero_le_two)).trans hk.le
    calc (1 : ℝ≥0∞) ≤ thetaProbMeasure (F k) + ((k : ℝ≥0∞) + 2)⁻¹ :=
          tsub_le_iff_right.mp (hF_gt k).le
      _ ≤ circleProbMeasure R + (ε : ℝ≥0∞) := add_le_add hle1 hinv_le
  refine ⟨R, hR_meas, ?_, fun θ₀ hθ₀ ↦ ?_⟩
  · rw [measure_compl hR_meas (measure_ne_top _ _), hR_one, measure_univ, tsub_self]
  · obtain ⟨k, θ, hθF, rfl⟩ := mem_iUnion.mp hθ₀
    exact ⟨θ, rfl, not_not.mp fun hnP ↦ hFN k hθF (hNP hnP)⟩

/-- **Lemma 11 (`lemma:App_convprob`)**: Let $(X_n)_{n \ge 0}$ be a uniformly bounded sequence of
nonnegative random variables on a probability space $(\Omega, P)$ that converges in probability to
$0$. Then $\liminf_{N \to \infty} \frac{1}{N+1}\sum_{n=0}^N X_n = 0$ almost surely. -/
theorem ae_liminf_cesaro_eq_zero_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {M : ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_nn : ∀ n : ℕ, ∀ ω : Ω, 0 ≤ X n ω)
    (hX_bd : ∀ n : ℕ, ∀ ω : Ω, X n ω ≤ M)
    (hconv : TendstoInMeasure P X atTop 0) :
    ∀ᵐ ω : Ω ∂P,
      Filter.liminf (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), X n ω) atTop = 0 := by
  have : Nonempty Ω := by
    by_contra hne
    have h0 : P Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
    exact one_ne_zero (measure_univ (μ := P) ▸ h0)
  have hM : 0 ≤ M := (hX_nn 0 (Classical.arbitrary Ω)).trans (hX_bd 0 _)
  have hint (n : ℕ) : Integrable (X n) P :=
    Integrable.of_bound (hX_meas n).aestronglyMeasurable M (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn n ω)]; exact hX_bd n ω)
  have hsum_int (s : Finset ℕ) : Integrable (fun ω ↦ ∑ n ∈ s, X n ω) P ∧
      ∫ ω, (∑ n ∈ s, X n ω) ∂P = ∑ n ∈ s, ∫ ω, X n ω ∂P := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, (integral_add (hint a) ih.1).trans (by rw [ih.2])⟩
  have hL1 : Tendsto (fun n : ℕ ↦ ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    have htoReal : Tendsto (fun n : ℕ ↦ (P {ω | ε / 2 ≤ ‖X n ω - 0‖}).toReal) atTop (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_norm.mp hconv) (ε / 2) hε2)
    have hmul0 : Tendsto (fun n ↦ (M + 1) * (P {ω | ε / 2 ≤ ‖X n ω - 0‖}).toReal)
        atTop (𝓝 0) := by
      have hm := htoReal.const_mul (M + 1); rwa [mul_zero] at hm
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmul0 (ε / 2) hε2
    refine ⟨N₀, fun n hn ↦ ?_⟩
    let E : Set Ω := {ω | ε / 2 ≤ ‖X n ω - 0‖}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const ((hX_meas n).sub measurable_const).norm
    have hpw : ∀ ω : Ω, X n ω ≤ ε / 2 + M * E.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, mul_one]; linarith [hX_bd n ω]
      · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have hlt : ‖X n ω - 0‖ < ε / 2 := not_le.mp hω
        rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hX_nn n ω)] at hlt; exact hlt.le
    have hint_E : Integrable (fun ω ↦ M * E.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_indicator_iff hE_meas).mpr
        (integrableOn_const (measure_ne_top P E))).const_mul M
    have hint_le : ∫ ω, X n ω ∂P ≤ ε / 2 + M * (P E).toReal := by
      calc ∫ ω, X n ω ∂P
          ≤ ∫ ω, (ε / 2 + M * E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
            integral_mono (hint n) ((integrable_const _).add hint_E) hpw
        _ = ε / 2 + M * (P E).toReal := by
            rw [integral_add (integrable_const _) hint_E, integral_const, probReal_univ, one_smul,
              integral_const_mul, integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]; rfl
    have hMP : M * (P E).toReal < ε / 2 := by
      have h1 : dist ((M + 1) * (P E).toReal) 0 < ε / 2 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      nlinarith [ENNReal.toReal_nonneg (a := P E)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hX_nn n))]; linarith
  let A (N : ℕ) (ω : Ω) : ℝ := (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), X n ω
  have hA_meas (N : ℕ) : Measurable (A N) :=
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ hX_meas n)
  have hA_nn (N : ℕ) (ω : Ω) : 0 ≤ A N ω :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun n _ ↦ hX_nn n ω)
  have hA_bd (N : ℕ) (ω : Ω) : A N ω ≤ M := by
    have hpos : (0 : ℝ) < N + 1 := by positivity
    calc A N ω ≤ (N + 1 : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hX_bd n ω) (inv_nonneg.mpr hpos.le)
      _ = M := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hpos.ne']
  have hA_int_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, A N ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1 (ε / 2) (half_pos hε)
    let S₀ : ℝ := ∑ n ∈ Finset.range N₀, ∫ ω, X n ω ∂P
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * S₀ / ε)
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    have hpos : (0 : ℝ) < N + 1 := by positivity
    have hA_int : ∫ ω, A N ω ∂P = (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫ ω, X n ω ∂P := by
      dsimp [A]; rw [integral_const_mul, (hsum_int (Finset.range (N + 1))).2]
    have hsplit : ∑ n ∈ Finset.range (N + 1), ∫ ω, X n ω ∂P ≤ S₀ + (N + 1 : ℝ) * (ε / 2) := by
      have hle : ∀ n ∈ Finset.range (N + 1),
          ∫ ω, X n ω ∂P ≤ (if n < N₀ then ∫ ω, X n ω ∂P else 0) + ε / 2 := fun n _ ↦ by
        split_ifs with hlt
        · linarith [half_pos hε]
        · have hd := hN₀ n (not_lt.mp hlt)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hX_nn n))] at hd; linarith
      calc ∑ n ∈ Finset.range (N + 1), ∫ ω, X n ω ∂P
          ≤ ∑ n ∈ Finset.range (N + 1), ((if n < N₀ then ∫ ω, X n ω ∂P else 0) + ε / 2) :=
            Finset.sum_le_sum hle
        _ = (∑ n ∈ Finset.range (N + 1), if n < N₀ then ∫ ω, X n ω ∂P else 0) +
              (N + 1 : ℝ) * (ε / 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; rfl
        _ ≤ S₀ + (N + 1 : ℝ) * (ε / 2) := by
            gcongr; rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
              (fun n _ _ ↦ integral_nonneg (hX_nn n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hA_nn N)), hA_int]
    have hS₀_div : S₀ / (N + 1 : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hpos]
      have hN_gt : 2 * S₀ / ε < (N : ℝ) :=
        hN₁.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
      linarith [(div_lt_iff₀ hε).mp hN_gt]
    calc (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫ ω, X n ω ∂P
        ≤ (N + 1 : ℝ)⁻¹ * (S₀ + (N + 1 : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr hpos.le)
      _ = S₀ / (N + 1 : ℝ) + ε / 2 := by field_simp [hpos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hA_inMeas : TendstoInMeasure P A atTop 0 := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hmarkov (N : ℕ) : P {ω | ε ≤ ‖A N ω - 0‖} ≤ ENNReal.ofReal ((∫ ω, A N ω ∂P) / ε) := by
      have hA_intN : Integrable (A N) P := (hsum_int (Finset.range (N + 1))).1.const_mul _
      have hmul := mul_meas_ge_le_lintegral₀ (μ := P) (hA_meas N).ennreal_ofReal.aemeasurable
        (ENNReal.ofReal ε)
      rw [(ofReal_integral_eq_lintegral_ofReal hA_intN
        (Eventually.of_forall (hA_nn N))).symm] at hmul
      have hset : {ω | ε ≤ ‖A N ω - 0‖} = {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (A N ω)} := by
        ext ω; simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hA_nn N ω),
          ENNReal.ofReal_le_ofReal_iff (hA_nn N ω)]
      rw [hset, ENNReal.ofReal_div_of_pos hε]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    have hrhs : Tendsto (fun N ↦ ENNReal.ofReal ((∫ ω, A N ω ∂P) / ε)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (by simpa [zero_div] using hA_int_tendsto.div_const ε)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ zero_le) hmarkov
  obtain ⟨ns, hns_mono, hae⟩ := hA_inMeas.exists_seq_tendsto_ae
  filter_upwards [hae] with ω hω
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun N ↦ A N ω) :=
    Filter.isCoboundedUnder_ge_of_le atTop (fun N ↦ hA_bd N ω)
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun N ↦ A N ω) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ hA_nn N ω)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_liminf_of_le hcobdd_ge (Eventually.of_forall fun N ↦ hA_nn N ω))
  rw [zero_add]
  refine Filter.liminf_le_of_frequently_le ?_ hbdd_ge
  rw [Filter.frequently_atTop]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hω ε hε
  intro N₀
  refine ⟨ns (max K N₀), (le_max_right K N₀).trans (hns_mono.id_le _), ?_⟩
  have hd := hK (max K N₀) (le_max_left K N₀)
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hA_nn _ ω)] at hd
  exact hd.le

/-! ### Section 1: Pullback upper branch $a^+$, $\Pi^+$, $\mu^+$, $\mathcal{A}^+$ -/

lemma coe_thetaProb : (thetaProb : Measure Theta) = thetaProbMeasure := by rfl

/-- Pullback $(k+1)$-step upper sequence
$f_{\beta,\sigma,\theta_{-(k+1)}, k+1}(\infty)$ on $\Theta$. -/
noncomputable def upperSeq (α β σ : ℝ) (θ : Theta) (k : ℕ) : ℝ :=
  extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k ⊤

lemma upperSeq_def (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    upperSeq α β σ θ k = extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k ⊤ := by rfl

/-- Pullback $(k+1)$-step critical-point sequence
$f_{\beta,\sigma,\theta_{-(k+1)}, k+1}(x^*)$ on $\Theta$. -/
noncomputable def upperLowerSeq (α β σ : ℝ) (θ : Theta) (k : ℕ) : ℝ :=
  extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k (critPt α : EReal)

lemma upperLowerSeq_def (α β σ : ℝ) (θ : Theta) (k : ℕ) : upperLowerSeq α β σ θ k =
    extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k (critPt α : EReal) := by rfl

lemma antitone_upperSeq {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    Antitone (upperSeq α β σ θ) := by
  refine antitone_nat_of_succ_le fun k ↦ extFiberIterPos_step_top_le hα β σ ?_ k
  rw [θ.2, show (-((k + 2 : ℕ) : ℤ)) + 1 = -((k + 1 : ℕ) : ℤ) by omega]

lemma critPt_le_fiberMap_of_regionSPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (θ₀ : Circle2Pi) {x : ℝ} (hx : critPt α ≤ x) :
    critPt α ≤ fiberMap α β σ θ₀ x := by
  calc critPt α = unforcedMap α (-critParam α) (critPt α) :=
        (unforcedMap_neg_critParam_critPt hα).symm
    _ ≤ unforcedMap α (β - σ) (critPt α) := monotone_unforcedMap_beta α _ hp.2
    _ ≤ unforcedMap α (β - σ) x := (strictMono_unforcedMap (by linarith) _).monotone hx
    _ ≤ fiberMap α β σ θ₀ x := unforcedMap_sub_le_fiberMap hp.1 θ₀ x

lemma critPt_le_extFiberIterPos_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (θ₀ : Circle2Pi) (k : ℕ) :
    critPt α ≤ extFiberIterPos α β σ θ₀ k (critPt α : EReal) := by
  induction k with
  | zero =>
    rw [extFiberIterPos_zero, extFiberMapθ_coe]
    exact critPt_le_fiberMap_of_regionSPlus hα hp θ₀ le_rfl
  | succ k ih => rw [extFiberIterPos_succ]; exact critPt_le_fiberMap_of_regionSPlus hα hp _ ih

lemma critPt_le_upperLowerSeq {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) (k : ℕ) : critPt α ≤ upperLowerSeq α β σ θ k :=
  critPt_le_extFiberIterPos_critPt hα hp _ k

lemma monotone_upperLowerSeq {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) : Monotone (upperLowerSeq α β σ θ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [upperLowerSeq_def, upperLowerSeq_def, extFiberIterPos_step_of_tripling (by
      rw [θ.2, show (-((k + 2 : ℕ) : ℤ)) + 1 = -((k + 1 : ℕ) : ℤ) by omega]),
    extFiberIterPos_coe α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k (critPt α)]
  exact monotone_fiberIter (by linarith) β σ _ (k + 1) <| by
    rw [extFiberMapθ_coe]; exact critPt_le_fiberMap_of_regionSPlus hα hp _ le_rfl

lemma upperLowerSeq_le_upperSeq {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) (k : ℕ) :
    upperLowerSeq α β σ θ k ≤ upperSeq α β σ θ k := extFiberIterPos_monotone hα β σ _ k le_top

lemma extFiberIterPos_top_sub_critPt_le {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ₀ : Circle2Pi) (k : ℕ) :
    extFiberIterPos α β σ θ₀ k ⊤ - extFiberIterPos α β σ θ₀ k (critPt α : EReal) ≤
      (auxPhi α)^[k] (auxPhiTop α) := by
  induction k with
  | zero =>
    rw [extFiberIterPos_zero, extFiberIterPos_zero, extFiberMapθ_def, extFiberMapθ_def,
      extFiberMap_coe, iterate_zero, id_eq]; exact auxPhiTop_step_bound hα _ le_rfl
  | succ k ih =>
    rw [extFiberIterPos_succ, extFiberIterPos_succ, iterate_succ_apply' (f := auxPhi α),
      fiberMap_def, fiberMap_def]
    exact (auxPhi_step_bound hα _ (critPt_le_extFiberIterPos_critPt hα hp θ₀ k)
      (extFiberIterPos_monotone (by linarith : 0 < α) β σ θ₀ k
        (le_top : (critPt α : EReal) ≤ ⊤))).trans (monotone_auxPhi (by linarith) ih)

/-- Pullback diameter bound: $a^+_{k,\text{upper}} - a^+_{k,\text{lower}} \le \varphi^k(\infty)$
on $S^+$. -/
theorem upperSeq_sub_upperLowerSeq_le {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) (k : ℕ) :
    upperSeq α β σ θ k - upperLowerSeq α β σ θ k ≤ (auxPhi α)^[k] (auxPhiTop α) :=
  extFiberIterPos_top_sub_critPt_le hα hp (θ.1 (-((k + 1 : ℕ) : ℤ))) k

lemma abs_extFiberIterPos_le (α β σ : ℝ) (θ₀ : Circle2Pi) (k : ℕ) (x : EReal) :
    |extFiberIterPos α β σ θ₀ k x| ≤ |α| * (Real.pi / 2) + |β| + |σ| := by
  have hbase (ψ : Circle2Pi) (y : EReal) :
      |extFiberMapθ α β σ ψ y| ≤ |α| * (Real.pi / 2) + |β| + |σ| := by
    have hcos : |σ * circleCos ψ| ≤ |σ| := (abs_mul σ (circleCos ψ)).trans_le
      (mul_le_of_le_one_right (abs_nonneg σ) (abs_circleCos_le_one ψ))
    have htri (a : ℝ) (ha : |a| ≤ |α| * (Real.pi / 2)) :
        |a + (β + σ * circleCos ψ)| ≤ |α| * (Real.pi / 2) + |β| + |σ| :=
      (abs_add_le _ _).trans (by linarith [abs_add_le β (σ * circleCos ψ)])
    have hpi : |α * (Real.pi / 2)| = |α| * (Real.pi / 2) :=
      (abs_mul α _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)])
    cases y with
    | bot => rw [extFiberMapθ_bot]; exact htri _ (by rw [neg_mul, abs_neg, hpi])
    | top => rw [extFiberMapθ_top]; exact htri _ hpi.le
    | coe r =>
      rw [extFiberMapθ_coe, fiberMap_eq_arctan, add_assoc]
      exact htri _ ((abs_mul α _).trans_le
        (mul_le_mul_of_nonneg_left (abs_arctan_le_pi_div_two r) (abs_nonneg α)))
  cases k with
  | zero => rw [extFiberIterPos_zero]; exact hbase θ₀ x
  | succ _ => rw [extFiberIterPos_succ, ← extFiberMapθ_coe]; exact hbase _ _

lemma bddBelow_upperSeq (α β σ : ℝ) (θ : Theta) : BddBelow (Set.range (upperSeq α β σ θ)) :=
  ⟨-(|α| * (Real.pi / 2) + |β| + |σ|), by
    rintro _ ⟨k, rfl⟩; exact (abs_le.mp (abs_extFiberIterPos_le α β σ _ k ⊤)).1⟩

/-- The pullback upper invariant graph $a^+_{\beta,\sigma}(\boldsymbol{\theta}) =
\inf_{k \ge 0} f_{\beta,\sigma,\theta_{-(k+1)}, k+1}(\infty)$ (Appendix A.2). -/
noncomputable def upperGraph (α β σ : ℝ) (θ : Theta) : ℝ := ⨅ k : ℕ, upperSeq α β σ θ k

lemma upperGraph_def (α β σ : ℝ) (θ : Theta) :
    upperGraph α β σ θ = ⨅ k : ℕ, upperSeq α β σ θ k := by rfl

lemma upperGraph_le_upperSeq (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    upperGraph α β σ θ ≤ upperSeq α β σ θ k := ciInf_le (bddBelow_upperSeq α β σ θ) k

lemma upperLowerSeq_le_upperGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) (k : ℕ) : upperLowerSeq α β σ θ k ≤ upperGraph α β σ θ :=
  le_ciInf fun m ↦ (monotone_upperLowerSeq hα hp θ (le_max_left k m)).trans <|
    (upperLowerSeq_le_upperSeq (by linarith) β σ θ (max k m)).trans
      (antitone_upperSeq (by linarith) β σ θ (le_max_right k m))

lemma critPt_le_upperGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) : critPt α ≤ upperGraph α β σ θ :=
  (critPt_le_upperLowerSeq hα hp θ 0).trans (upperLowerSeq_le_upperGraph hα hp θ 0)

theorem tendsto_upperSeq_upperGraph {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    Tendsto (upperSeq α β σ θ) atTop (𝓝 (upperGraph α β σ θ)) :=
  tendsto_atTop_ciInf (antitone_upperSeq hα β σ θ) (bddBelow_upperSeq α β σ θ)

theorem tendsto_upperLowerSeq_upperGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (θ : Theta) :
    Tendsto (upperLowerSeq α β σ θ) atTop (𝓝 (upperGraph α β σ θ)) := by
  have hzero :
      Tendsto (fun k : ℕ ↦ upperSeq α β σ θ k - upperLowerSeq α β σ θ k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sub_nonneg.mpr (upperLowerSeq_le_upperSeq (by linarith) β σ θ k))
      (upperSeq_sub_upperLowerSeq_le hα hp θ) (tendsto_iterate_auxPhiTop_zero hα)
  simpa using ((tendsto_upperSeq_upperGraph (by linarith : 0 < α) β σ θ).sub hzero).congr
    fun k ↦ sub_sub_cancel _ _

lemma continuous_extFiberIterPos_theta_const (α : ℝ) (x₀ : EReal) (k : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × Theta ↦
      extFiberIterPos α p.1.1 p.1.2 (p.2.1 (-((k + 1 : ℕ) : ℤ))) k x₀) :=
  (continuous_extFiberIterPos_joint α k).comp (continuous_fst.prodMk (continuous_const.prodMk
    ((continuous_thetaProj (-((k + 1 : ℕ) : ℤ))).comp continuous_snd)))

@[fun_prop] lemma measurable_upperGraph (α β σ : ℝ) : Measurable (upperGraph α β σ) := by
  refine measurable_of_Iio fun r ↦ ?_
  rw [show upperGraph α β σ ⁻¹' Set.Iio r = ⋃ k : ℕ, {θ : Theta | upperSeq α β σ θ k < r} from by
    ext θ; simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, upperGraph_def]
    exact ⟨fun h ↦ by by_contra hnot; push Not at hnot; exact absurd (le_ciInf hnot) h.not_ge,
      fun ⟨k, hk⟩ ↦ (ciInf_le (bddBelow_upperSeq α β σ θ) k).trans_lt hk⟩]
  exact MeasurableSet.iUnion fun k ↦ (isOpen_Iio.preimage ((continuous_extFiberIterPos_theta_const
    α ⊤ k).comp (continuous_const (y := (β, σ)) |>.prodMk continuous_id))).measurableSet

/-- The graph map $\Pi^+_{\beta,\sigma}(\boldsymbol{\theta}) =
(a^+_{\beta,\sigma}(\boldsymbol{\theta}), \theta_0)$ from $\Theta$ into
$\mathbb{R} \times \mathbb{S}^1$ (Appendix A.2). -/
@[expose]
noncomputable def upperMap (α β σ : ℝ) (θ : Theta) : ℝ × Circle2Pi := (upperGraph α β σ θ, θ.1 0)

lemma upperMap_def (α β σ : ℝ) (θ : Theta) :
    upperMap α β σ θ = (upperGraph α β σ θ, θ.1 0) := by rfl

@[simp, grind =] lemma upperMap_fst (α β σ : ℝ) (θ : Theta) :
    (upperMap α β σ θ).1 = upperGraph α β σ θ := by rfl

@[simp, grind =] lemma upperMap_snd (α β σ : ℝ) (θ : Theta) : (upperMap α β σ θ).2 = θ.1 0 := by rfl

@[fun_prop] lemma measurable_upperMap (α β σ : ℝ) : Measurable (upperMap α β σ) :=
  (measurable_upperGraph α β σ).prodMk (continuous_thetaProj 0).measurable

/-- The invariant probability measure
$\mu^+_{\beta,\sigma} = (\Pi^+_{\beta,\sigma})_* \tilde{\mathbb{P}}$ on
$\mathbb{R} \times \mathbb{S}^1$ (Appendix A.2). -/
noncomputable def upperMeasure (α β σ : ℝ) : ProbabilityMeasure (ℝ × Circle2Pi) :=
  thetaProb.map (upperMap α β σ)

lemma upperMeasure_def (α β σ : ℝ) : upperMeasure α β σ = thetaProb.map (upperMap α β σ) := by rfl

@[simp, grind =] lemma coe_upperMeasure (α β σ : ℝ) :
    (upperMeasure α β σ : Measure (ℝ × Circle2Pi)) = thetaProbMeasure.map (upperMap α β σ) := by
  rw [upperMeasure_def, ProbabilityMeasure.toMeasure_map, coe_thetaProb]

/-- The $\theta$-marginal of $\mu^+_{\beta,\sigma}$ is normalized Lebesgue measure $\mathbb{P}$. -/
theorem upperMeasure_map_snd (α β σ : ℝ) :
    (upperMeasure α β σ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  rw [coe_upperMeasure, Measure.map_map measurable_snd (measurable_upperMap α β σ)]
  exact (measurePreserving_thetaProj 0).map_eq

/-- The compact invariant upper-branch attractor
$\mathcal{A}^+_{\beta,\sigma} = \Pi^+_{\beta,\sigma}(\Theta) \subseteq
\mathbb{R} \times \mathbb{S}^1$. -/
@[expose]
noncomputable def upperAttr (α β σ : ℝ) : Set (ℝ × Circle2Pi) := upperMap α β σ '' Set.univ

lemma upperAttr_def (α β σ : ℝ) : upperAttr α β σ = upperMap α β σ '' Set.univ := by rfl

@[simp, grind =] lemma mem_upperAttr_iff {α β σ : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ upperAttr α β σ ↔ ∃ θ : Theta, upperMap α β σ θ = p := by simp [upperAttr_def]

/-! ### Section 2: Continuity of $a^+$ and $\Pi^+$ (`sec:App_cont`) -/

/-- Joint continuity of
$((\beta,\sigma), \boldsymbol{\theta}) \mapsto a^+_{\beta,\sigma}(\boldsymbol{\theta})$
on $S^+ \times \Theta$ (Appendix A.3). -/
theorem continuousOn_upperGraph {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Theta ↦ upperGraph α p.1.1 p.1.2 p.2)
      (regionSPlus α ×ˢ Set.univ) := by
  intro p₀ hp₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; simp_rw [eventually_nhdsWithin_iff]
  intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_upperLowerSeq_upperGraph hα hp₀.1 p₀.2) (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_upperSeq_upperGraph (by linarith : 0 < α) p₀.1.1 p₀.1.2 p₀.2) (ε / 2) hε2
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left N₁ N₂); have h2 := hN₂ N (le_max_right N₁ N₂)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hev (x₀ : EReal) : ∀ᶠ p : (ℝ × ℝ) × Theta in 𝓝 p₀, dist
      (extFiberIterPos α p.1.1 p.1.2 (p.2.1 (-((N + 1 : ℕ) : ℤ))) N x₀)
      (extFiberIterPos α p₀.1.1 p₀.1.2 (p₀.2.1 (-((N + 1 : ℕ) : ℤ))) N x₀) < ε / 2 :=
    (Metric.tendsto_nhds.mp (continuous_extFiberIterPos_theta_const α x₀ N).continuousAt)
      (ε / 2) hε2
  filter_upwards [hev (critPt α : EReal), hev ⊤] with p hp_low hp_high hpS
  rw [Real.dist_eq, abs_lt] at hp_low hp_high ⊢
  have hm1 := upperLowerSeq_le_upperGraph hα hpS.1 p.2 N
  have hm2 := upperGraph_le_upperSeq α p.1.1 p.1.2 p.2 N
  dsimp only [upperLowerSeq, upperSeq] at hm1 hm2 h1 h2; exact ⟨by linarith, by linarith⟩

/-- Joint continuity of
$((\beta,\sigma), \boldsymbol{\theta}) \mapsto \Pi^+_{\beta,\sigma}(\boldsymbol{\theta})$
on $S^+ \times \Theta$ (Appendix A.3). -/
theorem continuousOn_upperMap {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Theta ↦ upperMap α p.1.1 p.1.2 p.2)
      (regionSPlus α ×ˢ Set.univ) :=
  (continuousOn_upperGraph hα).prodMk ((continuous_thetaProj 0).comp continuous_snd).continuousOn

@[fun_prop] theorem continuous_upperGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α) :
    Continuous (upperGraph α β σ) :=
  (continuousOn_upperGraph hα).comp_continuous (continuous_const.prodMk continuous_id)
    fun θ ↦ ⟨hp, mem_univ θ⟩

@[fun_prop] theorem continuous_upperMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α) :
    Continuous (upperMap α β σ) :=
  (continuous_upperGraph hα hp).prodMk (continuous_thetaProj 0)

/-! ### Section 3: Invariant-graph, ergodicity, and continuity (`sec:App_inv`, `sec:App_ergcts`) -/

lemma upperSeq_thetaShift_succ (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    upperSeq α β σ (thetaShift θ) (k + 1) = fiberMap α β σ (θ.1 0) (upperSeq α β σ θ k) := by
  rw [upperSeq_def, show (thetaShift θ).1 (-((k + 2 : ℕ) : ℤ)) = θ.1 (-((k + 1 : ℕ) : ℤ)) from by
    rw [thetaShift_apply_val]; exact congrArg θ.1 (by omega), extFiberIterPos_succ,
    show triplingMap^[k + 1] (θ.1 (-((k + 1 : ℕ) : ℤ))) = θ.1 0 from by
    rw [bilateralExtension_iterate_val]; exact congrArg θ.1 (by omega), upperSeq_def]

/-- **Invariant-graph identity** (Appendix A.4):
$a^+_{\beta,\sigma}(\tilde{g}(\boldsymbol{\theta})) =
f_{\beta,\sigma,\theta_0}(a^+_{\beta,\sigma}(\boldsymbol{\theta}))$. -/
theorem upperGraph_thetaShift {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    upperGraph α β σ (thetaShift θ) = fiberMap α β σ (θ.1 0) (upperGraph α β σ θ) :=
  tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_upperSeq_upperGraph hα β σ (thetaShift θ)))
    ((((continuous_fiberMap α β σ).comp
      (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (tendsto_upperSeq_upperGraph hα β σ θ)).congr
      fun k ↦ (upperSeq_thetaShift_succ α β σ θ k).symm)

/-- Factor semiconjugacy
$\Pi^+_{\beta,\sigma} \circ \tilde{g} = G_{\beta,\sigma} \circ \Pi^+_{\beta,\sigma}$
(Appendix A.5). -/
theorem semiconj_upperMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Semiconj (upperMap α β σ) thetaShift (skewMap α β σ) := fun θ ↦ by
  rw [upperMap_def, upperMap_def, skewMap_def]
  exact Prod.ext (upperGraph_thetaShift hα β σ θ)
    (by simpa [thetaShift_apply_val] using (θ.2 0).symm)

/-- Ergodicity (and hence invariance) of $\mu^+_{\beta,\sigma}$ under $G_{\beta,\sigma}$
(Appendix A.5). -/
theorem ergodic_upperMeasure {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Ergodic (skewMap α β σ) (upperMeasure α β σ : Measure (ℝ × Circle2Pi)) :=
  (⟨measurable_upperMap α β σ, (coe_upperMeasure α β σ).symm⟩ :
      MeasurePreserving (upperMap α β σ) thetaProbMeasure _).ergodic_of_ergodic_semiconj
    ergodic_thetaShift (measurable_skewMap α β σ) (semiconj_upperMap hα β σ)

/-- For $(\beta, \sigma) \in S^+$, $\mathcal{A}^+_{\beta,\sigma}$ is a compact
$G_{\beta,\sigma}$-invariant set (Appendix A.5). -/
theorem isInvariantSet_upperAttr {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α) :
    IsInvariantSet (skewMap α β σ) (upperAttr α β σ) := by
  have hrange : Set.range thetaShift = Set.univ := Set.range_eq_univ.mpr fun θ ↦
    ⟨bilateralShiftInv triplingMap θ, by
      rw [thetaShift_def]; exact bilateralShift_bilateralShiftInv triplingMap θ⟩
  refine ⟨⟨upperMap α β σ constZeroTheta, constZeroTheta, mem_univ _, rfl⟩,
    isCompact_univ.image (continuous_upperMap hα hp), ?_⟩
  rw [upperAttr_def, ← Set.image_comp, ← (semiconj_upperMap (by linarith : 0 < α) β σ).comp_eq,
    Set.image_comp, Set.image_univ, hrange, Set.image_univ]

lemma support_map_eq_range_of_continuous {F : Theta → ℝ × Circle2Pi}
    (hF : Continuous F) : (thetaProbMeasure.map F).support = F '' Set.univ := by
  have hcomp : IsCompact (F '' Set.univ) := isCompact_univ.image hF
  refine Subset.antisymm (Measure.support_subset_of_isClosed hcomp.isClosed ?_) ?_
  · rw [mem_ae_iff, Measure.map_apply hF.measurable hcomp.isClosed.measurableSet.compl,
      show F ⁻¹' (F '' Set.univ)ᶜ = ∅ from Set.ext fun _ ↦ by simp, measure_empty]
  · rintro _ ⟨θ₀, _, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVsub, hVo, hmemV⟩ := _root_.mem_nhds_iff.mp hU
    exact ((Measure.map_apply hF.measurable hVo.measurableSet).symm ▸
      (hVo.preimage hF).measure_pos thetaProbMeasure ⟨θ₀, hmemV⟩).trans_le (measure_mono hVsub)

/-- For $(\beta, \sigma) \in S^+$, the topological support of $\mu^+_{\beta,\sigma}$ is
precisely $\mathcal{A}^+_{\beta,\sigma}$ (Appendix A.5). -/
theorem support_upperMeasure_eq_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    (upperMeasure α β σ : Measure (ℝ × Circle2Pi)).support = upperAttr α β σ := by
  rw [coe_upperMeasure, upperAttr_def]
  exact support_map_eq_range_of_continuous (continuous_upperMap hα hp)

/-- Weak continuity of $(\beta, \sigma) \mapsto \mu^+_{\beta,\sigma}$ on $S^+$ (Appendix A.5). -/
theorem continuousOn_upperMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ upperMeasure α p.1 p.2) (regionSPlus α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  change Tendsto (fun n : ℕ ↦ ∫ z, f z ∂(upperMeasure α (pₙ n).1.1 (pₙ n).1.2 : Measure _))
    atTop (𝓝 (∫ z, f z ∂(upperMeasure α p₀.1.1 p₀.1.2 : Measure _)))
  simp_rw [coe_upperMeasure,
    integral_map (measurable_upperMap _ _ _).aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp (continuous_upperMap hα (pₙ n).2)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ Eventually.of_forall fun θ ↦ f.norm_coe_le_norm _)
    (Eventually.of_forall fun θ ↦ f.continuous.continuousAt.tendsto.comp
      (((continuousOn_upperMap hα).continuousWithinAt ⟨p₀.2, mem_univ θ⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun n ↦ ⟨(pₙ n).2, mem_univ θ⟩⟩)))

/-- Compact attractor family $\mathcal{A}^+_{\beta,\sigma}$ on $S^+$ valued in
`TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi)`. -/
noncomputable def upperAttrCompacts {α : ℝ} (hα : 1 < α) (p : regionSPlus α) :
    TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi) :=
  ⟨⟨upperAttr α p.1.1 p.1.2, (isInvariantSet_upperAttr hα p.2).2.1⟩,
    (isInvariantSet_upperAttr hα p.2).1⟩

lemma upperAttrCompacts_def {α : ℝ} (hα : 1 < α) (p : regionSPlus α) :
    upperAttrCompacts hα p = ⟨⟨upperAttr α p.1.1 p.1.2, (isInvariantSet_upperAttr hα p.2).2.1⟩,
      (isInvariantSet_upperAttr hα p.2).1⟩ := by rfl

@[simp, grind =] lemma coe_upperAttrCompacts {α : ℝ} (hα : 1 < α) (p : regionSPlus α) :
    (upperAttrCompacts hα p : Set (ℝ × Circle2Pi)) = upperAttr α p.1.1 p.1.2 := by rfl

lemma continuous_range_nonemptyCompacts_of_compact {M K Y : Type*}
    [TopologicalSpace M] [TopologicalSpace K] [CompactSpace K] [MetricSpace Y]
    {F : M → K → Y} (hF : Continuous fun p : M × K ↦ F p.1 p.2)
    (G : M → TopologicalSpace.NonemptyCompacts Y)
    (hG : ∀ p, (G p : Set Y) = Set.range (F p)) : Continuous G := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [Metric.continuousAt_iff']; intro ε hε
  have hpt (θ : K) : ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 θ, IsOpen V ∧
      ∀ p ∈ U, ∀ ψ ∈ V, dist (F p ψ) (F p₀ θ) < ε / 4 := by
    have hnb : (fun q : M × K ↦ F q.1 q.2) ⁻¹' Metric.ball (F p₀ θ) (ε / 4) ∈ 𝓝 (p₀, θ) :=
      (hF.continuousAt (x := (p₀, θ))).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnb; obtain ⟨U, hU, V, hV, hUV⟩ := hnb
    obtain ⟨V', hV's, hV'o, hθV'⟩ := _root_.mem_nhds_iff.mp hV
    exact ⟨U, hU, V', hV'o.mem_nhds hθV', hV'o, fun p hp ψ hψ ↦
      Metric.mem_ball.mp (hUV (Set.mk_mem_prod hp (hV's hψ)))⟩
  choose U hU V hV hVo hbound using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun θ _ ↦
    mem_iUnion.mpr ⟨θ, mem_of_mem_nhds (hV θ)⟩
  filter_upwards [(Filter.biInter_finset_mem t).mpr fun θ _ ↦ hU θ] with p hpU
  have hdist (ψ : K) : dist (F p ψ) (F p₀ ψ) ≤ ε / 2 := by
    obtain ⟨θ, hθt, hψV⟩ := mem_iUnion₂.mp (ht (mem_univ ψ))
    linarith [hbound θ p (mem_iInter₂.mp hpU θ hθt) ψ hψV, hbound θ p₀ (mem_of_mem_nhds (hU θ)) ψ
      hψV, dist_triangle (F p ψ) (F p₀ θ) (F p₀ ψ), dist_comm (F p₀ θ) (F p₀ ψ)]
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, hG p, hG p₀]
  exact (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
    (by rintro _ ⟨ψ, rfl⟩; exact ⟨F p₀ ψ, ⟨ψ, rfl⟩, hdist ψ⟩)
    (by rintro _ ⟨ψ, rfl⟩; exact ⟨F p ψ, ⟨ψ, rfl⟩, (dist_comm _ _).trans_le (hdist ψ)⟩)).trans_lt
    (half_lt_self hε)

/-- Hausdorff-metric continuity of $(\beta, \sigma) \mapsto \mathcal{A}^+_{\beta,\sigma}$ on
$S^+$ (Appendix A.5). -/
theorem continuous_upperAttrCompacts {α : ℝ} (hα : 1 < α) :
    Continuous (upperAttrCompacts hα) :=
  continuous_range_nonemptyCompacts_of_compact ((continuousOn_upperMap hα).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun q ↦ ⟨q.1.2, mem_univ q.2⟩) (upperAttrCompacts hα)
    fun p ↦ by rw [coe_upperAttrCompacts, upperAttr_def, Set.image_univ]

end Papers.arxiv_2405_11680
