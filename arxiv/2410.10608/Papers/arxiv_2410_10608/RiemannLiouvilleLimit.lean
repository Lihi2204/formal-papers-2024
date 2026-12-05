module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Papers.arxiv_2410_10608.GammaLimit

/-!
# Fractional-Order Limit Continuity of Riemann–Liouville Integrals

Proves strong limit continuity of the left-sided Riemann–Liouville fractional integral
$I_{0^+}^\varepsilon f(t) \to f(t)$ as $\varepsilon \to 0^+$ and the equivalent unit-order left
limit $I_{0^+}^{1 - \mu} f(t) \to f(t)$ as $\mu \to 1^-$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Real Topology

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ a ^ ε) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ a ^ ε) 0 := Real.continuousAt_const_rpow ha.ne'
  have hc0 : Tendsto (fun ε : ℝ ↦ a ^ ε) (𝓝[>] 0) (𝓝 (a ^ (0 : ℝ))) :=
    hc.continuousWithinAt (s := Ioi 0)
  rwa [Real.rpow_zero] at hc0

private lemma tendsto_rl_const_smul_nhdsGT_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (ht : 0 < t) (v : E) :
    Tendsto (fun ε ↦ (t ^ ε / Real.Gamma (ε + 1)) • v) (𝓝[>] 0) (𝓝 v) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ t ^ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_rpow_nhdsGT_zero ht).div tendsto_gamma_add_one_nhdsGT_zero one_ne_zero
    rwa [div_one] at h1
  simpa only [one_smul] using hdiv.smul_const v

private lemma riemannLiouvilleIntegral_sub_add_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (hf : ContinuousOn f (Icc 0 t)) :
    MeasureTheory.riemannLiouvilleIntegral ε 0 (fun τ ↦ f τ - f t) t +
        (t ^ ε / Real.Gamma (ε + 1)) • f t =
      MeasureTheory.riemannLiouvilleIntegral ε 0 f t := by
  have hconst_c : ContinuousOn (fun _ : ℝ ↦ f t) (Icc 0 t) := continuousOn_const
  have h1 : RiemannLiouvilleIntegrable ε 0 (fun τ ↦ f τ - f t) t :=
    (hf.sub hconst_c).riemannLiouvilleIntegrable hε
  have h2 : RiemannLiouvilleIntegrable ε 0 (fun _ : ℝ ↦ f t) t :=
    hconst_c.riemannLiouvilleIntegrable hε
  have hconst := riemannLiouvilleIntegral_const hε ht (f t)
  rw [sub_zero] at hconst
  rw [← hconst, ← riemannLiouvilleIntegral_add h1 h2]
  exact riemannLiouvilleIntegral_congr fun τ _ ↦ sub_add_cancel (f τ) (f t)

private lemma riemannLiouvilleIntegral_split_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t δ ε : ℝ} (hδ0 : 0 < δ) (hδt : δ < t) (hε : 0 < ε)
    (hg : ContinuousOn g (Icc 0 t)) :
    MeasureTheory.riemannLiouvilleIntegral ε 0 g t =
      (∫ τ in Ioo 0 (t - δ), ((t - τ) ^ (ε - 1) / Real.Gamma ε) • g τ) +
        MeasureTheory.riemannLiouvilleIntegral ε (t - δ) g t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have h0_le : 0 ≤ t - δ := sub_nonneg.mpr hδt.le
  have hle_t : t - δ ≤ t := sub_le_self t hδ0.le
  have hunion : Ioc 0 t = Ioc 0 (t - δ) ∪ Ioc (t - δ) t :=
    (Ioc_union_Ioc_eq_Ioc h0_le hle_t).symm
  have hdisj : Disjoint (Ioc 0 (t - δ)) (Ioc (t - δ) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hint_all : IntegrableOn (fun τ ↦ ((t - τ) ^ (ε - 1) / Real.Gamma ε) • g τ) (Ioc 0 t) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hg.riemannLiouvilleIntegrable hε
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, hunion,
    setIntegral_union hdisj measurableSet_Ioc
      (hint_all.mono_set (by rw [hunion]; exact subset_union_left))
      (hint_all.mono_set (by rw [hunion]; exact subset_union_right))]

private lemma norm_Ioo_left_rl_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t δ ε M : ℝ} (hδ0 : 0 < δ) (hδt : δ < t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) :
    ‖∫ τ in Ioo 0 (t - δ), ((t - τ) ^ (ε - 1) / Real.Gamma ε) • g τ‖ ≤
      (t - δ) * M * δ ^ (ε - 1) * ε / Real.Gamma (ε + 1) := by
  have hG_pos : 0 < Real.Gamma ε := Real.Gamma_pos_of_pos hε0
  have hdom : IntegrableOn (fun _ : ℝ ↦ M * δ ^ (ε - 1) / Real.Gamma ε) (Ioo 0 (t - δ)) :=
    integrableOn_const (C := M * δ ^ (ε - 1) / Real.Gamma ε) (hs := measure_Ioo_lt_top.ne)
      (hC := ENNReal.coe_ne_top)
  calc ‖∫ τ in Ioo 0 (t - δ), ((t - τ) ^ (ε - 1) / Real.Gamma ε) • g τ‖
      ≤ ∫ _ in Ioo 0 (t - δ), M * δ ^ (ε - 1) / Real.Gamma ε := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have htτ : δ < t - τ :=
          lt_sub_iff_add_lt.mpr ((add_comm δ τ).symm ▸ lt_sub_iff_add_lt.mp hτ.2)
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (hδ0.trans htτ) _), abs_of_pos hG_pos]
        have hpow_le : (t - τ) ^ (ε - 1) ≤ δ ^ (ε - 1) :=
          Real.rpow_le_rpow_of_nonpos hδ0 htτ.le (sub_nonpos.mpr hε1.le)
        have hτ_mem : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le.trans (sub_le_self t hδ0.le)⟩
        have hf_le : ‖g τ‖ ≤ M := hM τ hτ_mem
        calc (t - τ) ^ (ε - 1) / Real.Gamma ε * ‖g τ‖
            ≤ δ ^ (ε - 1) / Real.Gamma ε * M :=
              mul_le_mul (div_le_div_of_nonneg_right hpow_le hG_pos.le) hf_le (norm_nonneg _)
                (div_nonneg (Real.rpow_pos_of_pos hδ0 _).le hG_pos.le)
          _ = M * δ ^ (ε - 1) / Real.Gamma ε := by rw [mul_comm, mul_div_assoc]
    _ = (t - δ) * (M * δ ^ (ε - 1) / Real.Gamma ε) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hδt.le), smul_eq_mul]
    _ = ((t - δ) * M * δ ^ (ε - 1)) / Real.Gamma ε := by
        rw [← mul_div_assoc, mul_assoc]
    _ = ((t - δ) * M * δ ^ (ε - 1) * ε) / (Real.Gamma ε * ε) :=
        (mul_div_mul_right _ _ hε0.ne').symm
    _ = (t - δ) * M * δ ^ (ε - 1) * ε / Real.Gamma (ε + 1) := by
        rw [Real.Gamma_add_one hε0.ne', mul_comm ε]

private lemma tendsto_rl_tail_bound {t δ M : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ (t - δ) * M * δ ^ (ε - 1) * ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (t - δ) * M * δ ^ (ε - 1) * ε) 0 :=
    ((continuousAt_const.mul ((Real.continuousAt_const_rpow hδ0.ne').comp
      (continuousAt_id.sub continuousAt_const))).mul continuousAt_id)
  have hnum : Tendsto (fun ε : ℝ ↦ (t - δ) * M * δ ^ (ε - 1) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div tendsto_gamma_add_one_nhdsGT_zero one_ne_zero
  rwa [zero_div] at hdiv

private lemma tendsto_rl_head_bound {r δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ (r / 4) * δ ^ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 (r / 4)) := by
  have hnum : Tendsto (fun ε : ℝ ↦ (r / 4) * δ ^ ε) (𝓝[>] 0) (𝓝 (r / 4)) := by
    simpa only [mul_one] using (tendsto_rpow_nhdsGT_zero hδ0).const_mul (r / 4)
  have hdiv := hnum.div tendsto_gamma_add_one_nhdsGT_zero one_ne_zero
  rwa [div_one] at hdiv

/-- Strong continuity at zero order: for $t > 0$ and $f$ continuous on $[0, t]$,
$\lim_{\varepsilon \to 0^+} (I_{0^+}^\varepsilon f)(t) = f(t)$. -/
theorem tendsto_riemannLiouvilleIntegral_nhdsGT_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {t : ℝ} (ht : 0 < t) (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun ε ↦ MeasureTheory.riemannLiouvilleIntegral ε 0 f t) (𝓝[>] 0) (𝓝 (f t)) := by
  suffices hdiff : Tendsto
      (fun ε ↦ MeasureTheory.riemannLiouvilleIntegral ε 0 (fun τ ↦ f τ - f t) t)
      (𝓝[>] 0) (𝓝 0) by
    have hsum := hdiff.add (tendsto_rl_const_smul_nhdsGT_zero ht (f t))
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact riemannLiouvilleIntegral_sub_add_const ht.le hε hf
  rw [Metric.tendsto_nhds]
  intro r hr
  have hf_sub : ContinuousOn (fun τ ↦ f τ - f t) (Icc 0 t) := hf.sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_sub
  have hcont_t : ContinuousWithinAt f (Icc 0 t) t := hf t ⟨ht.le, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcont_t
  have hr4 : 0 < r / 4 := div_pos hr (by norm_num)
  have hr24 : r / 4 < r / 2 := div_lt_div_of_pos_left hr zero_lt_two (by norm_num)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_t (r / 4) hr4
  set δ := min (t / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht) (half_pos hδ₀_pos)
  have hδ_lt_t : δ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hη_bound : ∀ τ ∈ Ioo (t - δ) t, ‖f τ - f t‖ ≤ r / 4 := by
    intro τ hτ
    have hmem : τ ∈ Icc 0 t := ⟨(sub_pos.mpr hδ_lt_t).trans hτ.1 |>.le, hτ.2.le⟩
    have hdist : dist τ t < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]
      linarith [hτ.1, min_le_right (t / 2) (δ₀ / 2), half_lt_self hδ₀_pos]
    rw [← dist_eq_norm]
    exact (hδ₀ hmem hdist).le
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (t - δ) * M * δ ^ (ε - 1) * ε / Real.Gamma (ε + 1) < r / 4 :=
    (tendsto_rl_tail_bound (t := t) (M := M) hδ_pos).eventually (gt_mem_nhds hr4)
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (r / 4) * δ ^ ε / Real.Gamma (ε + 1) < r / 2 :=
    (tendsto_rl_head_bound (r := r) hδ_pos).eventually (gt_mem_nhds hr24)
  have hev_lt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hev_lt1, hev1, hev2] with ε (hε0 : 0 < ε) (hε1 : ε < 1)
    h1 h2
  rw [dist_zero_right]
  have hb1 := norm_Ioo_left_rl_le hδ_pos hδ_lt_t hε0 hε1 hM
  have hb2 : ‖MeasureTheory.riemannLiouvilleIntegral ε (t - δ) (fun τ ↦ f τ - f t) t‖ ≤
      (r / 4) * δ ^ ε / Real.Gamma (ε + 1) := by
    have hle :=
      MeasureTheory.norm_riemannLiouvilleIntegral_le hε0 (sub_le_self t hδ_pos.le) hη_bound
    rwa [sub_sub_cancel] at hle
  calc ‖MeasureTheory.riemannLiouvilleIntegral ε 0 (fun τ ↦ f τ - f t) t‖
      ≤ ‖∫ τ in Ioo 0 (t - δ), ((t - τ) ^ (ε - 1) / Real.Gamma ε) • (f τ - f t)‖ +
          ‖MeasureTheory.riemannLiouvilleIntegral ε (t - δ) (fun τ ↦ f τ - f t) t‖ := by
        rw [riemannLiouvilleIntegral_split_Ioo hδ_pos hδ_lt_t hε0 hf_sub]
        exact norm_add_le _ _
    _ ≤ (t - δ) * M * δ ^ (ε - 1) * ε / Real.Gamma (ε + 1) +
          (r / 4) * δ ^ ε / Real.Gamma (ε + 1) := add_le_add hb1 hb2
    _ < r / 4 + r / 2 := add_lt_add h1 h2
    _ < r := by linarith

/-- Strong left-limit continuity at unit order: for $t > 0$ and $f$ continuous on $[0, t]$,
$\lim_{\mu \to 1^-} (I_{0^+}^{1 - \mu} f)(t) = f(t)$. -/
theorem tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {t : ℝ} (ht : 0 < t) (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun μ : ℝ ↦ MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0 f t)
      (𝓝[<] 1) (𝓝 (f t)) := by
  have hmap : Tendsto (fun μ : ℝ ↦ 1 - μ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun μ : ℝ ↦ 1 - μ) 1 := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · exact eventually_nhdsWithin_of_forall fun μ (hμ : μ < 1) ↦ sub_pos.mpr hμ
  exact (tendsto_riemannLiouvilleIntegral_nhdsGT_zero ht hf).comp hmap

end Papers.arxiv_2410_10608
