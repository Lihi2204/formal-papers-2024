module

public import PaperLib.Analysis.ODE.CaputoODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Caputo Mean Value Theorem, Anchor Monotonicity, and Counterexamples

Local proofs for the Caputo fractional mean value theorem, anchor sign comparison, and
associated counterexamples used in `WellPosedness.lean`.
-/

public section

namespace Papers.arxiv_2401_06734.CaputoInequalities

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory Set
open scoped ContDiff NNReal Real Topology

private lemma setIntegral_Ioo_pos_of_continuousOn_nonneg {a b : ℝ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo a b)) (hh_cont : ContinuousOn h (Ioo a b))
    (hh_nn : ∀ s ∈ Ioo a b, 0 ≤ h s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) (hs₀_pos : 0 < h s₀) :
    0 < ∫ s in Ioo a b, h s := by
  have hcontAt : ContinuousAt h s₀ := hh_cont.continuousAt (Ioo_mem_nhds hs₀.1 hs₀.2)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2)
      (hcontAt.eventually (Ioi_mem_nhds (half_lt_self hs₀_pos))))
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hsub : Ioo (s₀ - r') (s₀ + r') ⊆ Ioo a b := fun s hs ↦
    (hr (show dist s s₀ < r by
      dsimp only [r'] at hs
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hr_pos])).1
  have hge : ∀ s ∈ Ioo (s₀ - r') (s₀ + r'), h s₀ / 2 ≤ h s := fun s hs ↦
    (hr (show dist s s₀ < r by
      dsimp only [r'] at hs
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hr_pos])).2.le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ h s₀ / 2) (Ioo (s₀ - r') (s₀ + r')) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have h1 : ∫ _ in Ioo (s₀ - r') (s₀ + r'), h s₀ / 2 ≤ ∫ s in Ioo (s₀ - r') (s₀ + r'), h s :=
    setIntegral_mono_on hconst_int (hh_int.mono_set hsub) measurableSet_Ioo hge
  have h2 : ∫ s in Ioo (s₀ - r') (s₀ + r'), h s ≤ ∫ s in Ioo a b, h s :=
    setIntegral_mono_set hh_int (ae_restrict_of_forall_mem measurableSet_Ioo hh_nn)
      (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  have hvol : ∫ _ in Ioo (s₀ - r') (s₀ + r'), h s₀ / 2 = (2 * r') * (h s₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hpos : 0 < (2 * r') * (h s₀ / 2) := by positivity
  linarith

private lemma exists_Ioo_gt_of_continuousOn_Icc {a b v c : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hv : v ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) (hvc : c < g v) :
    ∃ s ∈ Ioo a b, c < g s := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hg v hv) (g v - c) (sub_pos.mpr hvc)
  by_cases hvt : v < b
  · let s := min ((v + b) / 2) (v + δ / 2)
    have hs_mem : s ∈ Ioo a b := ⟨lt_of_le_of_lt hv.1 (lt_min (by linarith) (by linarith)),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hdist : dist s v < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : v < s := lt_min (by linarith) (by linarith)
      have h2 : s ≤ v + δ / 2 := min_le_right _ _
      constructor <;> linarith
    have hg_lt := hδ (Ioo_subset_Icc_self hs_mem) hdist
    rw [Real.dist_eq, abs_lt] at hg_lt
    exact ⟨s, hs_mem, by linarith⟩
  · have hvb : v = b := le_antisymm hv.2 (not_lt.mp hvt)
    let s := max ((a + b) / 2) (b - δ / 2)
    have hs_mem : s ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩
    have hdist : dist s v < δ := by
      rw [hvb, Real.dist_eq, abs_lt]
      have h1 : b - δ / 2 ≤ s := le_max_right _ _
      have h2 : s < b := hs_mem.2
      constructor <;> linarith
    have hg_lt := hδ (Ioo_subset_Icc_self hs_mem) hdist
    rw [Real.dist_eq, abs_lt] at hg_lt
    exact ⟨s, hs_mem, by linarith⟩

/-- Generalized Caputo fractional mean value theorem with denominator $\Gamma(m + 1)$. -/
theorem caputo_mvt {m a b t : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioc a b) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ∃ ξ ∈ Ioc a t, f t = f a + g ξ * (t - a) ^ m / Real.Gamma (m + 1) := by
  have hat : a < t := ht.1
  have hvolt := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hf_cont hg_cont hcap t
    (Ioc_subset_Icc_self ht)
  have hW_pos : 0 < (t - a) ^ m / Real.Gamma (m + 1) := by
    have : 0 < t - a := sub_pos.mpr hat
    have : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  set W : ℝ := (t - a) ^ m / Real.Gamma (m + 1)
  set A : ℝ := riemannLiouvilleIntegral m a g t / W
  have hg_at : ContinuousOn g (Icc a t) := hg_cont.mono (Icc_subset_Icc_right ht.2)
  have hne : (Icc a t).Nonempty := nonempty_Icc.mpr hat.le
  obtain ⟨u, hu, hu_min⟩ := isCompact_Icc.exists_isMinOn hne hg_at
  obtain ⟨v, hv, hv_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_at
  have hG_pos : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hg_rl : RiemannLiouvilleIntegrable m a g t :=
    ContinuousOn.riemannLiouvilleIntegrable hm0 hg_at
  have hgu_le_gv : g u ≤ g v := hu_min hv
  rcases hgu_le_gv.eq_or_lt with heq | hlt
  · refine ⟨t, ⟨hat, le_rfl⟩, ?_⟩
    have hconst : EqOn g (fun _ ↦ g t) (Ioo a t) := fun s hs ↦ by
      have h1 : g u ≤ g s := hu_min (Ioo_subset_Icc_self hs)
      have h2 : g s ≤ g v := hv_max (Ioo_subset_Icc_self hs)
      have h3 : g u ≤ g t := hu_min (right_mem_Icc.mpr hat.le)
      have h4 : g t ≤ g v := hv_max (right_mem_Icc.mpr hat.le)
      linarith
    rw [hvolt, riemannLiouvilleIntegral_congr hconst, riemannLiouvilleIntegral_const hm0 hat.le,
      smul_eq_mul]
    ring
  · have hA_gt : g u < A := by
      have hsub_rl : RiemannLiouvilleIntegrable m a (fun s ↦ g s - g u) t :=
        hg_rl.sub (ContinuousOn.riemannLiouvilleIntegrable hm0 continuousOn_const)
      have hkern_cont : ContinuousOn (fun s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * (g s - g u))
          (Ioo a t) := by
        refine (((continuousOn_const.sub continuousOn_id).rpow_const
          fun s (hs : s ∈ Ioo a t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).mul
          ((hg_at.mono Ioo_subset_Icc_self).sub continuousOn_const)
      obtain ⟨s₀, hs₀, hs₀_gt⟩ := exists_Ioo_gt_of_continuousOn_Icc hat hv hg_at hlt
      have hpos : 0 < riemannLiouvilleIntegral m a (fun s ↦ g s - g u) t := by
        rw [riemannLiouvilleIntegral_def]
        have hcongr : ∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) • (g s - g u) =
            ∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) * (g s - g u) := rfl
        rw [hcongr]
        refine setIntegral_Ioo_pos_of_continuousOn_nonneg hsub_rl hkern_cont
          (fun s hs ↦ ?_) hs₀ ?_
        · have : 0 < t - s := sub_pos.mpr hs.2
          have : 0 ≤ g s - g u := sub_nonneg.mpr (hu_min (Ioo_subset_Icc_self hs))
          positivity
        · have : 0 < t - s₀ := sub_pos.mpr hs₀.2
          have : 0 < g s₀ - g u := sub_pos.mpr hs₀_gt
          positivity
      have hsub_eq : riemannLiouvilleIntegral m a (fun s ↦ g s - g u) t =
          riemannLiouvilleIntegral m a g t - W * g u := by
        have h := riemannLiouvilleIntegral_sub hg_rl
          (ContinuousOn.riemannLiouvilleIntegrable hm0 (f := fun _ ↦ g u) continuousOn_const)
        rw [riemannLiouvilleIntegral_const hm0 hat.le, smul_eq_mul] at h
        exact h
      rw [hsub_eq] at hpos
      exact (lt_div_iff₀ hW_pos).mpr (by linarith)
    have hA_lt : A < g v := by
      have hsub_rl : RiemannLiouvilleIntegrable m a (fun s ↦ g v - g s) t :=
        (ContinuousOn.riemannLiouvilleIntegrable hm0 continuousOn_const).sub hg_rl
      have hkern_cont : ContinuousOn (fun s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * (g v - g s))
          (Ioo a t) := by
        refine (((continuousOn_const.sub continuousOn_id).rpow_const
          fun s (hs : s ∈ Ioo a t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).mul
          (continuousOn_const.sub (hg_at.mono Ioo_subset_Icc_self))
      obtain ⟨s₀, hs₀, hs₀_gt⟩ := exists_Ioo_gt_of_continuousOn_Icc hat hu hg_at.neg
        (neg_lt_neg hlt)
      have hpos : 0 < riemannLiouvilleIntegral m a (fun s ↦ g v - g s) t := by
        rw [riemannLiouvilleIntegral_def]
        have hcongr : ∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) • (g v - g s) =
            ∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) * (g v - g s) := rfl
        rw [hcongr]
        refine setIntegral_Ioo_pos_of_continuousOn_nonneg hsub_rl hkern_cont
          (fun s hs ↦ ?_) hs₀ ?_
        · have : 0 < t - s := sub_pos.mpr hs.2
          have : 0 ≤ g v - g s := sub_nonneg.mpr (hv_max (Ioo_subset_Icc_self hs))
          positivity
        · have : 0 < t - s₀ := sub_pos.mpr hs₀.2
          have : 0 < g v - g s₀ := by simp only [Pi.neg_apply] at hs₀_gt; linarith
          positivity
      have hsub_eq : riemannLiouvilleIntegral m a (fun s ↦ g v - g s) t =
          W * g v - riemannLiouvilleIntegral m a g t := by
        have h := riemannLiouvilleIntegral_sub
          (ContinuousOn.riemannLiouvilleIntegrable hm0 (f := fun _ ↦ g v) continuousOn_const) hg_rl
        rw [riemannLiouvilleIntegral_const hm0 hat.le, smul_eq_mul] at h
        exact h
      rw [hsub_eq] at hpos
      exact (div_lt_iff₀ hW_pos).mpr (by linarith)
    have hξ : ∃ ξ ∈ Ioo a t, g ξ = A := by
      rcases le_or_gt u v with huv | hvu
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo huv
          (hg_at.mono (Icc_subset_Icc hu.1 hv.2)) ⟨hA_gt, hA_lt⟩
        exact ⟨ξ, ⟨lt_of_le_of_lt hu.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hv.2⟩, hξ_eq⟩
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo' hvu.le
          (hg_at.mono (Icc_subset_Icc hv.1 hu.2)) ⟨hA_gt, hA_lt⟩
        exact ⟨ξ, ⟨lt_of_le_of_lt hv.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hu.2⟩, hξ_eq⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hξ
    refine ⟨ξ, Ioo_subset_Ioc_self hξ_mem, ?_⟩
    rw [hvolt, hξ_eq]
    have hmul : A * W = riemannLiouvilleIntegral m a g t := div_mul_cancel₀ _ hW_pos.ne'
    dsimp only [W] at hmul
    linarith [mul_div_assoc A ((t - a) ^ m) (Real.Gamma (m + 1))]

/-- $C^1$ form of the Caputo fractional mean value theorem. -/
theorem caputo_mvt_of_contDiffOn {m a b t : ℝ} {f : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ ξ ∈ Ioc a t,
      f t = f a + caputoRegularizedDeriv m a f ξ * (t - a) ^ m / Real.Gamma (m + 1) := by
  have hab : a < b := ht.1.trans ht.2
  let g : ℝ → ℝ :=
    if m = 1 then derivWithin f (Icc a b)
    else riemannLiouvilleIntegral (1 - m) a (derivWithin f (Icc a b))
  have hdf_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hg_cont : ContinuousOn g (Icc a b) := by
    dsimp only [g]
    split_ifs with hm
    · exact hdf_cont
    · exact continuousOn_riemannLiouvilleIntegral (sub_pos.mpr (lt_of_le_of_ne hm1 hm)) hab.le
        hdf_cont
  have hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s := fun s hs ↦ by
    have h1 := hasCaputoDerivAt_caputoDerivExact_of_contDiffOn hm0 hm1 hf hs
    have heq : caputoDerivExact m a f s = g s := by
      dsimp only [g]
      rcases hm1.eq_or_lt with rfl | hlt
      · simp only [↓reduceIte]
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, caputoDerivExact_natCast 1,
          iteratedDeriv_one, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      · simp only [hlt.ne, ↓reduceIte]
        rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
          (by simpa using hlt), caputoDerivOrder_one, caputoDeriv_def]
        exact riemannLiouvilleIntegral_congr fun u hu ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans hs.2))).symm
    rwa [heq] at h1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := caputo_mvt hm0 hm1 (Ioo_subset_Ioc_self ht)
    hf.continuousOn hg_cont hcap
  have hξ_ioo : ξ ∈ Ioo a b := ⟨hξ_mem.1, hξ_mem.2.trans_lt ht.2⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [(hcap ξ hξ_ioo).caputoRegularizedDeriv]
  exact hξ_eq

/-- Counterexample showing $1 / \Gamma(m)$ is false in the fractional MVT at $m = 1/2$,
$f = \mathrm{id}$. -/
theorem caputo_mvt_gamma_m_counterexample :
    ContDiffOn ℝ 1 (id : ℝ → ℝ) (Icc 0 1) ∧
      ¬ ∃ ξ ∈ Icc (0 : ℝ) 1,
        (1 : ℝ) = (0 : ℝ) +
          caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) ξ *
            (1 - 0) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  refine ⟨contDiffOn_id, ?_⟩
  rintro ⟨ξ, hξ, heq⟩
  simp only [zero_add, sub_zero, Real.one_rpow, mul_one] at heq
  rcases hξ.1.eq_or_lt with rfl | hξ_pos
  · have hzero : caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) 0 = 0 := by
      rw [caputoRegularizedDeriv_of_ne_one (by norm_num), riemannLiouvilleDeriv_def]
      have hd : HasDerivAt (riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0)) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hev : (fun t : ℝ ↦ t⁻¹ •
            (riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0) (0 + t) -
              riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0) 0)) =ᶠ[𝓝[≠] 0]
            fun t : ℝ ↦ if 0 < t then
              (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1)) * t ^ (1 / 2 : ℝ) else 0 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          simp only [zero_add, smul_eq_mul, riemannLiouvilleIntegral_same, sub_zero]
          split_ifs with hpos
          · have hrl := riemannLiouvilleIntegral_sub_rpow (α := 1 - 1 / 2) (β := 1) (a := 0)
              (x := t) (by norm_num) (by norm_num) hpos
            have hfn : (fun s : ℝ ↦ s) = (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) :=
              funext fun s ↦ by simp
            rw [hfn, hrl, show (1 : ℝ) + 1 = 2 by norm_num, sub_zero]
            have hpow : t⁻¹ * t ^ (1 - (1 / 2 : ℝ) + 1) = t ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_neg_one t, ← Real.rpow_add hpos]
              congr 1; ring
            calc t⁻¹ * (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1) *
                    t ^ (1 - (1 / 2 : ℝ) + 1))
                = (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1)) *
                    (t⁻¹ * t ^ (1 - (1 / 2 : ℝ) + 1)) := by ring
              _ = (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1)) * t ^ (1 / 2 : ℝ) := by
                    rw [hpow]
          · have hle : t ≤ 0 := le_of_not_gt hpos
            rw [riemannLiouvilleIntegral_of_le hle, mul_zero]
        refine Filter.Tendsto.congr' hev.symm ?_
        have hpos_lim : Filter.Tendsto
            (fun t : ℝ ↦ (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1)) * t ^ (1 / 2 : ℝ))
            (𝓝[≠] 0) (𝓝 0) := by
          have h0 : ContinuousAt (fun t : ℝ ↦ (Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 1 + 1)) *
              t ^ (1 / 2 : ℝ)) 0 :=
            continuousAt_const.mul (Real.continuous_rpow_const (by norm_num)).continuousAt
          simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
            h0.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp hpos_lim)
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      exact hd.deriv
    rw [hzero, zero_div] at heq
    norm_num at heq
  · have hfn : (id : ℝ → ℝ) = fun s : ℝ ↦ (s - 0) ^ (1 : ℝ) := funext fun s ↦ by simp
    have hval := caputoRegularizedDeriv_sub_rpow (m := 1 / 2) (β := 1) (a := 0) (t := ξ)
      (by norm_num) (by norm_num) hξ_pos
    rw [← hfn] at hval
    rw [hval, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, hG2,
      show (1 : ℝ) - 1 / 2 + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at heq
    have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hG_sq : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = Real.pi := by
      rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
    have hpow_le : ξ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hξ_pos.le hξ.2 (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcalc : 1 / (1 / 2 * Real.Gamma (1 / 2)) * ξ ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) =
        2 * ξ ^ (1 / 2 : ℝ) / Real.pi := by
      rw [← hG_sq]; field_simp [hG_pos.ne']
    rw [hcalc] at heq
    have hlt : 2 * ξ ^ (1 / 2 : ℝ) / Real.pi < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith)
    linarith

/-- Anchor sign comparison on $[a, b]$ for a function with a continuous Caputo derivative. -/
theorem caputo_anchor_sign_comparison {m a b : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ((∀ s ∈ Ioo a b, 0 ≤ g s) → ∀ t ∈ Icc a b, f a ≤ f t) ∧
      ((∀ s ∈ Ioo a b, g s ≤ 0) → ∀ t ∈ Icc a b, f t ≤ f a) := by
  have hvolt := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hf_cont hg_cont hcap
  refine ⟨fun hnn t ht ↦ ?_, fun hnp t ht ↦ ?_⟩
  · rw [hvolt t ht]
    have hrl : 0 ≤ riemannLiouvilleIntegral m a g t :=
      riemannLiouvilleIntegral_nonneg hm0 fun s hs ↦ hnn s ⟨hs.1, hs.2.trans_le ht.2⟩
    linarith
  · rw [hvolt t ht]
    have hrl : 0 ≤ riemannLiouvilleIntegral m a (-g) t :=
      riemannLiouvilleIntegral_nonneg hm0 fun s hs ↦
        neg_nonneg.mpr (hnp s ⟨hs.1, hs.2.trans_le ht.2⟩)
    rw [riemannLiouvilleIntegral_neg] at hrl
    linarith

/-- Counterexample showing positive Caputo derivative on $(0, 1)$ does not imply global
monotonicity on $[0, 1]$. -/
theorem caputo_not_monotone_counterexample :
    let f : ℝ → ℝ := fun t ↦ t - (3 / 4 : ℝ) * t ^ 2
    ContDiffOn ℝ 1 f (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoRegularizedDeriv (1 / 2) 0 f t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoDeriv (1 / 2) 0 f t) ∧
      f 1 < f (2 / 3) ∧
      ¬ MonotoneOn f (Icc 0 1) := by
  intro f
  have hcd : ContDiffOn ℝ 1 f (Icc 0 1) := by
    dsimp only [f]; fun_prop
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoRegularizedDeriv (1 / 2) 0 f t := fun t ht ↦ by
    have h1 : HasCaputoDerivAt (1 / 2) 0 (fun s : ℝ ↦ s)
        (Real.Gamma (1 + 1) / Real.Gamma (1 - 1 / 2 + 1) * t ^ (1 - 1 / 2 : ℝ)) t := by
      simpa using hasCaputoDerivAt_sub_rpow (m := 1 / 2) (β := 1) (a := 0) (t := t)
        (by norm_num) (by norm_num) ht.1
    have h2 : HasCaputoDerivAt (1 / 2) 0 (fun s : ℝ ↦ s ^ 2)
        (Real.Gamma (2 + 1) / Real.Gamma (2 - 1 / 2 + 1) * t ^ (2 - 1 / 2 : ℝ)) t := by
      have hsq : (fun s : ℝ ↦ (s - 0) ^ (2 : ℝ)) = fun s : ℝ ↦ s ^ 2 :=
        funext fun s ↦ by rw [sub_zero, Real.rpow_two]
      simpa [hsq] using hasCaputoDerivAt_sub_rpow (m := 1 / 2) (β := 2) (a := 0) (t := t)
        (by norm_num) (by norm_num) ht.1
    have hf_cap := h1.sub (b := 1) (by norm_num) continuousOn_id
      (continuousOn_const.smul (continuousOn_id.pow 2)) ht (h2.const_smul (3 / 4 : ℝ))
    have heq : caputoRegularizedDeriv (1 / 2) 0 f t =
        Real.Gamma (1 + 1) / Real.Gamma (1 - 1 / 2 + 1) * t ^ (1 - 1 / 2 : ℝ) -
        (3 / 4 : ℝ) * (Real.Gamma (2 + 1) / Real.Gamma (2 - 1 / 2 + 1) * t ^ (2 - 1 / 2 : ℝ)) :=
      hf_cap.caputoRegularizedDeriv
    rw [heq]
    have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG2' : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, hG2]
    have hG3 : Real.Gamma (2 + 1) = 2 := by
      rw [Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0), hG2', mul_one]
    have hG32 : Real.Gamma (1 - 1 / 2 + 1) = 1 / 2 * Real.Gamma (1 / 2) := by
      rw [show (1 : ℝ) - 1 / 2 + 1 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hG52 : Real.Gamma (2 - 1 / 2 + 1) = 3 / 4 * Real.Gamma (1 / 2) := by
      rw [show (2 : ℝ) - 1 / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0),
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      ring
    have htpow : t ^ (2 - 1 / 2 : ℝ) = t ^ (1 - 1 / 2 : ℝ) * t := by
      rw [← Real.rpow_add_one ht.1.ne']; congr 1; ring
    rw [hG2, hG3, hG32, hG52, htpow]
    have hsimp : 1 / (1 / 2 * Real.Gamma (1 / 2)) * t ^ (1 - 1 / 2 : ℝ) -
        3 / 4 * (2 / (3 / 4 * Real.Gamma (1 / 2)) * (t ^ (1 - 1 / 2 : ℝ) * t)) =
        (2 / Real.Gamma (1 / 2)) * t ^ (1 - 1 / 2 : ℝ) * (1 - t) := by
      field_simp [hG_pos.ne']
    rw [hsimp]
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have htp : 0 < t ^ (1 - 1 / 2 : ℝ) := Real.rpow_pos_of_pos ht.1 _
    positivity
  have hlt : f 1 < f (2 / 3) := by dsimp only [f]; norm_num
  refine ⟨hcd, hpos, fun t ht ↦ ?_, hlt, fun hmono ↦ ?_⟩
  · rw [← caputoRegularizedDeriv_eq_caputoDeriv (by norm_num) (by norm_num) hcd ht]
    exact hpos t ht
  · exact not_lt_of_ge (hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)) hlt

end Papers.arxiv_2401_06734.CaputoInequalities
