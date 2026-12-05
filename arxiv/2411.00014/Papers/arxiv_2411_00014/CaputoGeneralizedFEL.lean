module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.RLGeneralizedFEL

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Caputo Generalized Free Electron Laser Initial-Value Problem

Complete formalization of Theorem 2.2 from Dharmendra Kumar Singh, *On Generalized Free Electron
Laser Equation* (`arXiv:2411.00014`, Section 2), establishing existence, the closed-form
series-integral solution formula `(2.17)`–`(2.18)` / `(2.20)`, and Volterra–Gronwall uniqueness
on $[0, T]$ for the generalized Free Electron Laser (FEL) integro-differential equation `(2.15)`
with upper-incomplete Prabhakar memory kernel $t^{b - 1} E_{\rho, b}^{[c; x]}(i\zeta t^\rho)$
and unified Caputo initial conditions `(2.16)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Theorem 2.2: Caputo Generalized FEL Initial-Value Problem -/

private lemma duhamelPowSucc_rlIntegral_one {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g' : ℝ → ℂ} {T μ : ℝ} (hg' : ContinuousOn g' (Icc 0 T)) (hμ : μ ∈ Ioc 0 T) :
    duhamelPowSucc (γ + 1) σ c «ω» ρ x ζ g' μ =
      ∫ τ in (0 : ℝ)..μ,
        powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ (μ - τ) *
          MeasureTheory.riemannLiouvilleIntegral 1 0 g' τ := by
  have hμ0 : 0 < μ := hμ.1
  let K : ℝ → ℂ := powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ
  have hK_cont : ContinuousOn K (Ioi 0) :=
    continuousOn_powCauchyPrabhakarSucc_Ioi γ hσ hc «ω» hρ hx ζ
  obtain ⟨M_K, hM_K0, hK_le⟩ := exists_norm_powCauchyPrabhakarSucc_le γ hσ hc «ω» hρ hx ζ T
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have hM_g0 : 0 ≤ M_g := (norm_nonneg (g' 0)).trans (hM_g 0 ⟨le_rfl, hμ.1.le.trans hμ.2⟩)
  let m : Measure ℝ := volume.restrict (Ioo 0 μ)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℂ := S.indicator fun p ↦ K (μ - p.1) * g' p.2
  have hF_meas : AEStronglyMeasurable F (m.prod m) := by
    have hK_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ K (μ - p.1) * g' p.2) ((m.prod m).restrict S) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ K (μ - p.1) * g' p.2)
          ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) :=
        (hK_cont.comp (continuousOn_const.sub continuous_fst.continuousOn)
          fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦ sub_pos.mpr hp.1.1.2).mul
          (hg'.comp continuous_snd.continuousOn
            fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦
              ⟨hp.1.2.1.le, hp.1.2.2.le.trans hμ.2⟩)
      have hres : ((m.prod m).restrict S) = volume.restrict ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) := by
        dsimp only [m]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict hS,
          inter_comm]
      rw [hres]
      exact hcont.aestronglyMeasurable ((measurableSet_Ioo.prod measurableSet_Ioo).inter hS)
    exact (aestronglyMeasurable_indicator_iff hS).mpr hK_prod
  have hF_int : Integrable F (m.prod m) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hint_ioo : Integrable
          ((Ioo 0 τ).indicator fun t : ℝ ↦ K (μ - τ) * g' t) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
        dsimp only [m]
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
        have hconst : Integrable (fun _ : ℝ ↦ ‖K (μ - τ)‖ * M_g) (volume.restrict (Ioo 0 τ)) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        refine hconst.mono' ?_ ?_
        · exact ((continuousOn_const (c := K (μ - τ))).mul
            (hg'.mono fun t (ht : t ∈ Ioo 0 τ) ↦
              ⟨ht.1.le, ht.2.le.trans (hτ.2.le.trans hμ.2)⟩)).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hM_g t ⟨ht.1.le, ht.2.le.trans (hτ.2.le.trans hμ.2)⟩) (norm_nonneg _)
      refine hint_ioo.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases htτ : t < τ
      · dsimp only [F]
        rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
          indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
      · dsimp only [F]
        rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
          indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
    · have hdom_τ : IntegrableOn
          (fun τ : ℝ ↦ (M_K * M_g) * ((μ - τ) ^ γ.re * τ)) (Ioo 0 μ) := by
        have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := 0) (q := μ) (α := 1) (β := γ.re) (by linarith) hγ
        have hbi : IntegrableOn (fun τ : ℝ ↦ (μ - τ) ^ γ.re * τ) (Ioo 0 μ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ0.le).mp (hb0.congr fun τ hτ ↦ ?_)
        · exact hbi.const_mul (M_K * M_g)
        · rw [uIoc_of_le hμ0.le] at hτ
          rw [sub_zero, Real.rpow_one, abs_of_pos hτ.1, abs_of_nonpos (sub_nonpos.mpr hτ.2),
            neg_sub, mul_comm]
      have hm_τ : AEStronglyMeasurable (fun τ : ℝ ↦ ∫ t : ℝ, ‖F (τ, t)‖ ∂m) m :=
        hF_meas.norm.integral_prod_right'
      refine hdom_τ.mono' hm_τ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ t : ℝ, ‖F (τ, t)‖ ∂m ≤
          ∫ t : ℝ, (Ioo 0 τ).indicator (fun _ ↦ M_K * (μ - τ) ^ γ.re * M_g) t ∂m := by
        have hrhs_int : Integrable
            (fun t : ℝ ↦ (Ioo 0 τ).indicator (fun _ ↦ M_K * (μ - τ) ^ γ.re * M_g) t) m := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
          dsimp only [m]
          rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
          exact integrableOn_const (C := M_K * (μ - τ) ^ γ.re * M_g) (hs := measure_Ioo_lt_top.ne)
        have hpoint : ∀ᵐ t ∂m,
            ‖F (τ, t)‖ ≤ (Ioo 0 τ).indicator (fun _ ↦ M_K * (μ - τ) ^ γ.re * M_g) t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases htτ : t < τ
          · rw [indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
            dsimp only [F]
            rw [indicator_of_mem (show (τ, t) ∈ S from htτ), norm_mul]
            exact mul_le_mul
              (hK_le (μ - τ) ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, hμ.2]⟩)
              (hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩) (norm_nonneg _)
              (mul_nonneg hM_K0 (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
          · dsimp only [F]
            rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
              indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2), norm_zero]
        have hF_aesm : AEStronglyMeasurable (fun t : ℝ ↦ ‖F (τ, t)‖) m := by
          have hind_m : AEStronglyMeasurable (fun t : ℝ ↦
              ‖(Ioo 0 τ).indicator (fun s : ℝ ↦ K (μ - τ) * g' s) t‖) m := by
            have hc : ContinuousOn (fun s : ℝ ↦ K (μ - τ) * g' s) (Ioo 0 τ) :=
              (continuousOn_const (c := K (μ - τ))).mul
                (hg'.mono fun s (hs : s ∈ Ioo 0 τ) ↦
                  ⟨hs.1.le, hs.2.le.trans (hτ.2.le.trans hμ.2)⟩)
            exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
              (hc.aestronglyMeasurable measurableSet_Ioo)).norm
          refine hind_m.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases htτ : t < τ
          · dsimp only [F]
            rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
              indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
          · dsimp only [F]
            rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
              indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
        refine integral_mono_ae (hrhs_int.mono' hF_aesm ?_) hrhs_int hpoint
        filter_upwards [hpoint] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ht
      refine h1.trans ?_
      rw [integral_indicator measurableSet_Ioo]
      dsimp only [m]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hτ.1.le, smul_eq_mul]
      exact le_of_eq (by ring)
  have hF_int' : Integrable (Function.uncurry fun τ t ↦ F (τ, t)) (m.prod m) := hF_int
  have hswap := integral_integral_swap hF_int'
  have hlhs : ∫ τ : ℝ, (∫ t : ℝ, F (τ, t) ∂m) ∂m =
      ∫ τ in (0 : ℝ)..μ, K (μ - τ) * MeasureTheory.riemannLiouvilleIntegral 1 0 g' τ := by
    rw [intervalIntegral.integral_of_le hμ0.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hinner : ∫ t : ℝ, F (τ, t) ∂m = ∫ t in Ioo 0 τ, K (μ - τ) * g' t := by
      have hcongr : ∫ t : ℝ, F (τ, t) ∂m =
          ∫ t : ℝ, (Ioo 0 τ).indicator (fun s ↦ K (μ - τ) * g' s) t ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases htτ : t < τ
        · dsimp only [F]
          rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
            indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
        · dsimp only [F]
          rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
            indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
      rw [hcongr, integral_indicator measurableSet_Ioo]
      dsimp only [m]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
    rw [hinner, integral_const_mul, MeasureTheory.riemannLiouvilleIntegral_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
  have hrhs : ∫ t : ℝ, (∫ τ : ℝ, F (τ, t) ∂m) ∂m =
      duhamelPowSucc (γ + 1) σ c «ω» ρ x ζ g' μ := by
    rw [duhamelPowSucc_def, intervalIntegral.integral_of_le hμ0.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hinner : ∫ τ : ℝ, F (τ, t) ∂m = ∫ τ in Ioo t μ, K (μ - τ) * g' t := by
      have hcongr : ∫ τ : ℝ, F (τ, t) ∂m =
          ∫ τ : ℝ, (Ioo t μ).indicator (fun u ↦ K (μ - u) * g' t) τ ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases htτ : t < τ
        · dsimp only [F]
          rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
            indicator_of_mem (show τ ∈ Ioo t μ from ⟨htτ, hτ.2⟩)]
        · dsimp only [F]
          rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
            indicator_of_notMem (show τ ∉ Ioo t μ from fun h ↦ htτ h.1)]
      rw [hcongr, integral_indicator measurableSet_Ioo]
      dsimp only [m]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le)]
    rw [hinner, integral_mul_const]
    congr 1
    have hflip := intervalIntegral.integral_comp_sub_left (a := t) (b := μ) K μ
    simp only [sub_self] at hflip
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le, hflip,
      intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le), integral_Ioc_eq_integral_Ioo]
    have hrl := riemannLiouvilleIntegral_powCauchyPrabhakarSucc zero_lt_one hγ hσ hc
      «ω» hρ hx ζ (sub_pos.mpr ht.2)
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hcongr1 : ∫ u in Ioo 0 (μ - t),
          (((μ - t) - u) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • K u =
        ∫ u in Ioo 0 (μ - t), K u :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
    rw [hcongr1] at hrl
    simp only [Complex.ofReal_one] at hrl
    exact hrl
  rw [← hrhs, ← hswap, hlhs]

private lemma caputo_v_tail_props {n : ℕ} {a T : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hg_reg : a = (n : ℝ) ∨ ContDiffOn ℝ n g (Icc 0 T)) :
    let v_tail := duhamelPowSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
    ContDiffOn ℝ n v_tail (Ioo 0 T) ∧
      IntegrableOn (iteratedDeriv n v_tail) (Ioo 0 T) ∧
      (∀ r < n, Tendsto (iteratedDeriv r v_tail) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ μ ∈ Ioo 0 T, caputoDeriv n a v_tail μ =
        duhamelPowSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ g μ) := by
  intro v_tail
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let γ_tail : ℂ := (a : ℂ) - 1 + ((a : ℂ) + b)
  have hγ_tail : -1 < γ_tail.re := by
    simp only [γ_tail, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  by_cases hgt : (n : ℝ) - 1 < γ_tail.re
  · obtain ⟨hcd, hid_n⟩ :=
      contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg n γ_tail hgt
    have hid_lt : ∀ r < n, ∀ μ ∈ Ioo 0 T,
        iteratedDeriv r v_tail μ =
          duhamelPowSucc (γ_tail - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g μ := by
      intro r hr μ hμ
      have hr_re : (r : ℝ) - 1 < γ_tail.re := by
        have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.le
        linarith
      exact (contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg
        r γ_tail hr_re).2 μ hμ
    have hre_n : -1 < (γ_tail - (n : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re]; linarith
    have hcont_n := continuousOn_duhamelPowSucc_Icc hre_n hσ hc «ω» hρ hx ζ hT hg
    refine ⟨hcd, ?_, ?_, fun μ hμ ↦ ?_⟩
    · exact (hcont_n.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun μ hμ ↦ (hid_n μ hμ).symm) measurableSet_Ioo
    · intro r hr
      have hev : iteratedDeriv r v_tail =ᶠ[𝓝[>] 0]
          duhamelPowSucc (γ_tail - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g := by
        filter_upwards [Ioo_mem_nhdsGT hT] with y hy using hid_lt r hr y hy
      have hre_r : -1 < (γ_tail - (r : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re]
        have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.le
        linarith
      have hcont_r := continuousOn_duhamelPowSucc_Icc hre_r hσ hc «ω» hρ hx ζ hT hg
      have hlim : Tendsto (duhamelPowSucc (γ_tail - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g)
          (𝓝[>] 0)
          (𝓝 (duhamelPowSucc (γ_tail - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g 0)) :=
        (hcont_r 0 ⟨le_rfl, hT.le⟩).mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
            ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
      rw [duhamelPowSucc_zero] at hlim
      exact hlim.congr' hev.symm
    · rcases hhi.eq_or_lt with rfl | hlt
      · rw [caputoDeriv_of_eq, hid_n μ hμ]
        congr 1; dsimp only [γ_tail]; push_cast; ring
      · rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
        have hcongr : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
              (iteratedDeriv n v_tail) μ =
            MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
              (duhamelPowSucc (γ_tail - (n : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g) μ :=
          MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦
            hid_n t ⟨ht.1, ht.2.trans hμ.2⟩
        rw [hcongr,
          riemannLiouvilleIntegral_duhamelPowSucc (sub_pos.mpr hlt) hre_n hσ hc «ω» hρ hx ζ hg
            (Ioo_subset_Ioc_self hμ)]
        congr 1; dsimp only [γ_tail]; push_cast; ring
  · have hn1 : n = 1 := by
      by_contra hne
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by omega
        exact_mod_cast this
      have hre : (n : ℝ) - 1 < γ_tail.re := by
        simp only [γ_tail, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        linarith
      exact hgt hre
    subst hn1
    have ha_lt1 : a < 1 := by
      rcases hhi.eq_or_lt with rfl | hlt
      · exfalso
        apply hgt
        simp only [γ_tail, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
          Nat.cast_one]
        linarith
      · simpa using hlt
    have hg1 : ContDiffOn ℝ 1 g (Icc 0 T) := by
      rcases hg_reg with ha_eq | hg_cd
      · exfalso; simp at ha_eq; linarith [ha_eq ▸ ha_lt1]
      · exact hg_cd
    let g' : ℝ → ℂ := iteratedDerivWithin 1 g (Icc 0 T)
    have hg'_cont : ContinuousOn g' (Icc 0 T) :=
      hg1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    have hg_ftc : ∀ t ∈ Icc 0 T, g t = g 0 + MeasureTheory.riemannLiouvilleIntegral 1 0 g' t := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
          (f := g) (f' := g') (a := 0) (b := t) (fa := g 0) (fb := g t) ht0
          (fun s hs ↦ by
            have hnhds : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
            have hd_at : DifferentiableAt ℝ g s :=
              ((hg1.contDiffWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableWithinAt
                one_ne_zero).differentiableAt hnhds
            have hder : deriv g s = g' s := by
              dsimp only [g']
              rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
            exact hder ▸ hd_at.hasDerivAt)
          ((hg'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht0.le)
          ((hg1.continuousOn 0 ⟨le_rfl, hT.le⟩).mono_left
            (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
              ⟨Iio T, isOpen_Iio, hT, fun s hs ↦ ⟨le_of_lt hs.2, le_of_lt hs.1⟩⟩)))
          ((hg1.continuousOn t ht).mono_left
            (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
              ⟨Ioi 0, isOpen_Ioi, ht0, fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩⟩)))
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        have hcongr : ∫ s in Ioo 0 t, ((t - s) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • g' s =
            ∫ s in Ioo 0 t, g' s :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le, hftc]
        ring
    have hv_split : EqOn v_tail
        (fun μ : ℝ ↦ g 0 * powCauchyPrabhakarSucc (γ_tail + 1) ((a : ℂ) + b) c «ω» ρ x ζ μ +
          MeasureTheory.riemannLiouvilleIntegral 1 0
            (duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g') μ) (Ioc 0 T) := by
      intro μ hμ
      obtain ⟨M_K, hM_K0, hM_K⟩ :=
        exists_norm_powCauchyPrabhakarSucc_le γ_tail hσ hc «ω» hρ hx ζ T
      obtain ⟨M_g', hM_g'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
      have hM_g'0 : 0 ≤ M_g' := (norm_nonneg (g' 0)).trans (hM_g' 0 ⟨le_rfl, hT.le⟩)
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) * g 0)
          volume 0 μ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
        have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ γ_tail.re) (Ioo 0 μ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := μ) hγ_tail).comp_sub_left μ |>.symm
        refine (hpow.const_mul (M_K * ‖g 0‖)).mono' ?_ ?_
        · exact ((continuousOn_powCauchyPrabhakarSucc_Ioi γ_tail hσ hc «ω» hρ hx ζ).comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2).mul continuousOn_const
            |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          calc ‖powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t)‖ * ‖g 0‖
              ≤ (M_K * (μ - t) ^ γ_tail.re) * ‖g 0‖ :=
                mul_le_mul_of_nonneg_right
                  (hM_K (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩) (norm_nonneg _)
            _ = (M_K * ‖g 0‖) * (μ - t) ^ γ_tail.re := by ring
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) *
            MeasureTheory.riemannLiouvilleIntegral 1 0 g' t) volume 0 μ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
        have hcont_i1 := continuousOn_riemannLiouvilleIntegral_Icc zero_lt_one hT hg'_cont
        obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_i1
        have hM1_0 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 ⟨le_rfl, hT.le⟩)
        have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ γ_tail.re) (Ioo 0 μ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := μ) hγ_tail).comp_sub_left μ |>.symm
        refine (hpow.const_mul (M_K * M1)).mono' ?_ ?_
        · exact (((continuousOn_powCauchyPrabhakarSucc_Ioi γ_tail hσ hc «ω» hρ hx ζ).comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2).mul
            (hcont_i1.mono fun t (ht : t ∈ Ioo 0 μ) ↦
              ⟨ht.1.le, ht.2.le.trans hμ.2⟩)).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          calc ‖powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t)‖ *
                  ‖MeasureTheory.riemannLiouvilleIntegral 1 0 g' t‖
              ≤ (M_K * (μ - t) ^ γ_tail.re) * M1 :=
                mul_le_mul (hM_K (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩)
                  (hM1 t ⟨ht.1.le, ht.2.le.trans hμ.2⟩) (norm_nonneg _)
                  (mul_nonneg hM_K0 (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
            _ = (M_K * M1) * (μ - t) ^ γ_tail.re := by ring
      dsimp only [v_tail]
      rw [duhamelPowSucc_def]
      have hcongr : ∫ t in (0 : ℝ)..μ,
            powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) * g t =
          ∫ t in (0 : ℝ)..μ,
            (powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) * g 0 +
              powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) *
                MeasureTheory.riemannLiouvilleIntegral 1 0 g' t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hμ.1.le] at ht
        rw [hg_ftc t ⟨ht.1, ht.2.trans hμ.2⟩, mul_add]
      rw [hcongr, intervalIntegral.integral_add hint1 hint2]
      congr 1
      · rw [intervalIntegral.integral_mul_const, mul_comm]
        congr 1
        have hrl := riemannLiouvilleIntegral_powCauchyPrabhakarSucc zero_lt_one hγ_tail hσ hc
          «ω» hρ hx ζ hμ.1
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
        have hcongr1 : ∫ x_1 in Ioo 0 μ,
              ((μ - x_1) ^ ((1 : ℝ) - 1) / Real.Gamma 1) •
                powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ x_1 =
            ∫ x_1 in Ioo 0 μ,
              powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ x_1 :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
        rw [hcongr1] at hrl
        simp only [Complex.ofReal_one] at hrl
        have hflip := intervalIntegral.integral_comp_sub_left (a := 0) (b := μ)
          (powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ) μ
        simp only [sub_self, sub_zero] at hflip
        rw [hflip, intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo, hrl]
      · rw [← duhamelPowSucc_rlIntegral_one hγ_tail hσ hc «ω» hρ hx ζ hg'_cont hμ,
          riemannLiouvilleIntegral_duhamelPowSucc zero_lt_one hγ_tail hσ hc «ω» hρ hx ζ hg'_cont
            hμ,
          Complex.ofReal_one]
    have hcont_g' := continuousOn_duhamelPowSucc_Icc hγ_tail hσ hc «ω» hρ hx ζ hT hg'_cont
    have hd_all : ∀ μ ∈ Ioo 0 T,
        HasDerivAt v_tail
          (g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ μ +
            duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g' μ) μ := by
      intro μ hμ
      have hd1 := (hasDerivAt_powCauchyPrabhakarSucc (γ_tail + 1) hσ hc «ω» hρ hx ζ hμ.1).const_mul
        (g 0)
      rw [add_sub_cancel_right] at hd1
      have hd2 := hasDerivAt_riemannLiouvilleIntegral_one hT hcont_g' hμ
      refine (hd1.add hd2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hv_split (Ioo_subset_Ioc_self hy)
    have hcd1 : ContDiffOn ℝ (1 : ℕ) v_tail (Ioo 0 T) := by
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun μ hμ ↦ (hd_all μ hμ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hcont_rhs : ContinuousOn
          (fun μ : ℝ ↦ g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ μ +
            duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g' μ) (Ioo 0 T) :=
        (continuousOn_const.mul
          ((continuousOn_powCauchyPrabhakarSucc_Ioi γ_tail hσ hc «ω» hρ hx ζ).mono
            Ioo_subset_Ioi_self)).add (hcont_g'.mono Ioo_subset_Icc_self)
      exact contDiffOn_zero.mpr (hcont_rhs.congr fun μ hμ ↦ (hd_all μ hμ).deriv)
    refine ⟨hcd1, ?_, ?_, fun μ hμ ↦ ?_⟩
    · have hint_rhs : IntegrableOn
          (fun μ : ℝ ↦ g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ μ +
            duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g' μ) (Ioo 0 T) :=
        ((integrableOn_powCauchyPrabhakarSucc_Ioo hγ_tail hσ hc «ω» hρ hx ζ hT).const_mul _).add
          (hcont_g'.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      refine hint_rhs.congr_fun (fun μ hμ ↦ ?_) measurableSet_Ioo
      rw [iteratedDeriv_one, (hd_all μ hμ).deriv]
    · intro r hr
      interval_cases r
      simp only [iteratedDeriv_zero]
      have hcont_v := continuousOn_duhamelPowSucc_Icc hγ_tail hσ hc «ω» hρ hx ζ hT hg
      have hlim : Tendsto v_tail (𝓝[>] 0) (𝓝 (v_tail 0)) :=
        (hcont_v 0 ⟨le_rfl, hT.le⟩).mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
            ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
      dsimp only [v_tail] at hlim ⊢
      rwa [duhamelPowSucc_zero] at hlim
    · have ha_lt1' : a < ((1 : ℕ) : ℝ) := by simpa using ha_lt1
      rw [caputoDeriv_of_lt ha_lt1', MeasureTheory.caputoDerivOrder_def]
      have hcongr : MeasureTheory.riemannLiouvilleIntegral (((1 : ℕ) : ℝ) - a) 0
            (iteratedDeriv 1 v_tail) μ =
          MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
            ((fun y : ℝ ↦ g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ y) +
              duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g') μ := by
        simp only [Nat.cast_one]
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        rw [iteratedDeriv_one, (hd_all t ⟨ht.1, ht.2.trans hμ.2⟩).deriv]
        rfl
      have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
      have hrl1 : MeasureTheory.RiemannLiouvilleIntegrable (1 - a) 0
          (fun y : ℝ ↦ g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ y) μ := by
        obtain ⟨M_K, _, hM_K⟩ :=
          exists_norm_powCauchyPrabhakarSucc_le γ_tail hσ hc «ω» hρ hx ζ T
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
        have hG : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos h1a_pos
        have hbeta : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((1 - a) - 1) * t ^ γ_tail.re)
            (Ioo 0 μ) := by
          have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
            (p := 0) (q := μ) (α := γ_tail.re) (β := (1 - a) - 1) hγ_tail (by linarith)
          refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp
            (hb0.congr fun t ht ↦ ?_)
          rw [uIoc_of_le hμ.1.le] at ht
          rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
        refine ((hbeta.div_const (Real.Gamma (1 - a))).const_mul (‖g 0‖ * M_K)).mono' ?_ ?_
        · have hker : ContinuousOn (fun t : ℝ ↦ (μ - t) ^ ((1 - a) - 1) / Real.Gamma (1 - a))
              (Ioo 0 μ) :=
            ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
              Or.inl (sub_pos.mpr ht.2).ne').div_const _
          exact (hker.smul (continuousOn_const.mul
            ((continuousOn_powCauchyPrabhakarSucc_Ioi γ_tail hσ hc «ω» hρ hx ζ).mono
              Ioo_subset_Ioi_self))).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_smul,
            Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le),
            norm_mul]
          have h1 := hM_K t ⟨ht.1, ht.2.le.trans hμ.2.le⟩
          calc ((μ - t) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
                  (‖g 0‖ * ‖powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ t‖)
              ≤ ((μ - t) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * (‖g 0‖ * (M_K * t ^ γ_tail.re)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
                  (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
            _ = (‖g 0‖ * M_K) * ((μ - t) ^ ((1 - a) - 1) * t ^ γ_tail.re / Real.Gamma (1 - a)) := by
                ring
      have hrl2 := riemannLiouvilleIntegrable_of_continuousOn_Icc h1a_pos hT hcont_g'
        (Ioo_subset_Ioc_self hμ)
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add hrl1 hrl2]
      have hpull : MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
            (fun y : ℝ ↦ g 0 * powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ y) μ =
          g 0 * MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
            (powCauchyPrabhakarSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ) μ := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hpull,
        riemannLiouvilleIntegral_powCauchyPrabhakarSucc h1a_pos hγ_tail hσ hc «ω» hρ hx ζ hμ.1,
        riemannLiouvilleIntegral_duhamelPowSucc h1a_pos hγ_tail hσ hc «ω» hρ hx ζ hg'_cont
          (Ioo_subset_Ioc_self hμ)]
      have hexp2 : γ_tail + ((1 - a : ℝ) : ℂ) = (a : ℂ) + b := by
        dsimp only [γ_tail]; push_cast; ring
      rw [hexp2]
      have hγ_ab : -1 < ((a : ℂ) + b - 1).re := by simp; linarith
      obtain ⟨M_K', hM_K'0, hM_K'⟩ :=
        exists_norm_powCauchyPrabhakarSucc_le ((a : ℂ) + b - 1) hσ hc «ω» hρ hx ζ T
      have hrl_k0 : g 0 * powCauchyPrabhakarSucc ((a : ℂ) + b) ((a : ℂ) + b) c «ω» ρ x ζ μ =
          ∫ t in (0 : ℝ)..μ,
            powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) * g 0 := by
        have h1 := riemannLiouvilleIntegral_powCauchyPrabhakarSucc zero_lt_one hγ_ab hσ hc
          «ω» hρ hx ζ hμ.1
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at h1
        have hcongr0 : ∫ t in Ioo 0 μ,
              ((μ - t) ^ ((1 : ℝ) - 1) / Real.Gamma 1) •
                powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ t =
            ∫ t in Ioo 0 μ,
              powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ t :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
        rw [hcongr0] at h1
        simp only [Complex.ofReal_one, sub_add_cancel] at h1
        have h2 : ∫ t in (0 : ℝ)..μ,
              powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) =
            powCauchyPrabhakarSucc ((a : ℂ) + b) ((a : ℂ) + b) c «ω» ρ x ζ μ := by
          have hflip := intervalIntegral.integral_comp_sub_left (a := 0) (b := μ)
            (powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ) μ
          simp only [sub_self, sub_zero] at hflip
          rw [hflip, intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo, h1]
        rw [intervalIntegral.integral_mul_const, h2, mul_comm]
      have hrl_k1 : duhamelPowSucc ((a : ℂ) + b) ((a : ℂ) + b) c «ω» ρ x ζ g' μ =
          ∫ t in (0 : ℝ)..μ,
            powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ (μ - t) *
              MeasureTheory.riemannLiouvilleIntegral 1 0 g' t := by
        have h1 := duhamelPowSucc_rlIntegral_one hγ_ab hσ hc «ω» hρ hx ζ hg'_cont
          (Ioo_subset_Ioc_self hμ)
        rwa [sub_add_cancel] at h1
      have hcont_i1 := continuousOn_riemannLiouvilleIntegral_Icc zero_lt_one hT hg'_cont
      obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_i1
      have hM1_0 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 ⟨le_rfl, hT.le⟩)
      have hint_a1 : IntervalIntegrable
          (fun t : ℝ ↦ powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ
            (μ - t) * g 0) volume 0 μ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
        have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((a : ℂ) + b - 1).re) (Ioo 0 μ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := μ) hγ_ab).comp_sub_left μ |>.symm
        refine (hpow.const_mul (M_K' * ‖g 0‖)).mono' ?_ ?_
        · exact ((continuousOn_powCauchyPrabhakarSucc_Ioi _ hσ hc «ω» hρ hx ζ).comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2).mul continuousOn_const
            |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          calc ‖powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ (μ - t)‖ *
                  ‖g 0‖
              ≤ (M_K' * (μ - t) ^ ((a : ℂ) + b - 1).re) * ‖g 0‖ :=
                mul_le_mul_of_nonneg_right
                  (hM_K' (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩) (norm_nonneg _)
            _ = (M_K' * ‖g 0‖) * (μ - t) ^ ((a : ℂ) + b - 1).re := by ring
      have hint_a2 : IntervalIntegrable
          (fun t : ℝ ↦ powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ
            (μ - t) * MeasureTheory.riemannLiouvilleIntegral 1 0 g' t) volume 0 μ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
        have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((a : ℂ) + b - 1).re) (Ioo 0 μ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := μ) hγ_ab).comp_sub_left μ |>.symm
        refine (hpow.const_mul (M_K' * M1)).mono' ?_ ?_
        · exact (((continuousOn_powCauchyPrabhakarSucc_Ioi _ hσ hc «ω» hρ hx ζ).comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2).mul
            (hcont_i1.mono fun t (ht : t ∈ Ioo 0 μ) ↦
              ⟨ht.1.le, ht.2.le.trans hμ.2.le⟩)).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          calc ‖powCauchyPrabhakarSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ (μ - t)‖ *
                  ‖MeasureTheory.riemannLiouvilleIntegral 1 0 g' t‖
              ≤ (M_K' * (μ - t) ^ ((a : ℂ) + b - 1).re) * M1 :=
                mul_le_mul (hM_K' (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩)
                  (hM1 t ⟨ht.1.le, ht.2.le.trans hμ.2.le⟩) (norm_nonneg _)
                  (mul_nonneg hM_K'0 (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
            _ = (M_K' * M1) * (μ - t) ^ ((a : ℂ) + b - 1).re := by ring
      rw [hrl_k0, hrl_k1, ← intervalIntegral.integral_add hint_a1 hint_a2, duhamelPowSucc_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hμ.1.le] at ht
      rw [hg_ftc t ⟨ht.1, ht.2.trans hμ.2.le⟩, mul_add]

/-- **Theorem 2.2 (Existence and Explicit Solution Verification, `(2.15)`–`(2.18)`, `(2.20)`)**:
for $n - 1 < a \le n$ ($n \ge 1$), $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, $\rho > 0$,
$x \ge 0$, and $g \in C([0, T])$ (with $g \in C^n([0, T])$ when $\delta \ne 0$ and $a < n$ so
that the $n$-th derivative in the Caputo definition `(1.6)` exists classically on $(0, T)$),
the closed-form series-integral function `caputoFELSolution n a b c ω ρ x ζ aCoeff δ g` (`(2.17)`)
is continuous on $[0, T]$, solves the Caputo generalized FEL integro-differential equation `(2.15)`
on $(0, T)$, and attains the initial derivatives $h^{(r)}(0^+) = a_r$ (`(2.16)`) for every
$r \in \{0, \dots, n - 1\}$. -/
theorem caputoFELSolution_solves {n : ℕ} {a T : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (aCoeff : ℕ → ℂ) («δ» : ℂ)
    {g : ℝ → ℂ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hg_reg : «δ» = 0 ∨ a = (n : ℝ) ∨ ContDiffOn ℝ n g (Icc 0 T)) :
    ContinuousOn (caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g) (Icc 0 T) ∧
      (∀ μ ∈ Ioo 0 T,
        caputoDeriv n a (caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g) μ =
          «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
            caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g (μ - t)) + «δ» * g μ) ∧
      (∀ r ∈ Finset.range n,
        Tendsto (iteratedDeriv r (caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g))
          (𝓝[>] 0) (𝓝 (aCoeff r))) := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let u_inh : ℝ → ℂ := fun μ ↦
    ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t
  have hγ_res : -1 < ((a : ℂ) - 1).re := by simp; linarith
  have hu_inh_cont : ContinuousOn u_inh (Icc 0 T) :=
    continuousOn_duhamelPow_Icc hγ_res hσ hc «ω» hρ hx ζ hT hg
  have hhom_cont : ContinuousOn
      (fun μ : ℝ ↦ ∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r μ) (Icc 0 T) :=
    continuousOn_finset_sum_set _ fun r _ ↦
      continuousOn_const.mul (continuousOn_caputoFELBasis_Icc hb hc ha «ω» hρ hx ζ r T)
  have hsol_cont : ContinuousOn (caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g) (Icc 0 T) :=
    hhom_cont.add (continuousOn_const.mul hu_inh_cont)
  have hbas_cd : ∀ r ∈ Finset.range n,
      ContDiffOn ℝ n (caputoFELBasis a b c «ω» ρ x ζ r) (Ioo 0 T) := fun r _ ↦
    (contDiffOn_caputoFELBasis_Ioi n hb hc ha «ω» hρ hx ζ r).mono Ioo_subset_Ioi_self
  have hbas_rl_int : ∀ r ∈ Finset.range n, a ≠ (n : ℝ) → ∀ μ ∈ Ioo 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
        (iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) μ := by
    intro r hr hne μ hμ
    rw [Finset.mem_range] at hr
    have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr (lt_of_le_of_ne hhi hne)
    let m : ℕ := n - r - 1
    have hrn_eq : (r : ℂ) - (n : ℂ) = -((m + 1 : ℕ) : ℂ) := by
      have hm : m + 1 = n - r := by omega
      rw [hm, Nat.cast_sub hr.le]; ring
    let γ₁ : ℂ := -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)
    have hγ₁ : -1 < γ₁.re := by
      dsimp only [γ₁]
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : m + 1 ≤ n := by omega
        exact_mod_cast this
      linarith
    obtain ⟨M₁, _, hM₁⟩ := exists_norm_powCauchyPrabhakarSucc_le γ₁ hσ hc «ω» hρ hx ζ T
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hG : 0 < Real.Gamma ((n : ℝ) - a) := Real.Gamma_pos_of_pos hna_pos
    have hbeta : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((n : ℝ) - a - 1) * t ^ γ₁.re) (Ioo 0 μ) := by
      have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := 0) (q := μ) (α := γ₁.re) (β := (n : ℝ) - a - 1) hγ₁ (by linarith)
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp (hb0.congr fun t ht ↦ ?_)
      rw [uIoc_of_le hμ.1.le] at ht
      rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
    refine ((hbeta.div_const (Real.Gamma ((n : ℝ) - a))).const_mul (‖«ω»‖ * M₁)).mono' ?_ ?_
    · have hker : ContinuousOn (fun t : ℝ ↦ (μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a))
          (Ioo 0 μ) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div_const _
      have hcd_w :=
        (contDiffOn_caputoFELBasis_Ioi n hb hc ha «ω» hρ hx ζ r).continuousOn_iteratedDerivWithin
          le_rfl (uniqueDiffOn_Ioi 0)
      have hid_c : ContinuousOn (iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) (Ioo 0 μ) :=
        (hcd_w.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
          ((contDiffOn_caputoFELBasis_Ioi n hb hc ha «ω» hρ hx ζ r).contDiffAt
            (isOpen_Ioi.mem_nhds ht)) ht).symm).mono
          (Ioo_subset_Ioi_self.trans' (Ioo_subset_Ioo_right hμ.2.le))
      exact (hker.smul hid_c).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)]
      have heq : iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r) t =
          «ω» * powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ t := by
        rw [show caputoFELBasis a b c «ω» ρ x ζ r =
          powCauchyPrabhakar (r : ℂ) ((a : ℂ) + b) c «ω» ρ x ζ from
        funext fun s ↦ caputoFELBasis_eq_powCauchyPrabhakar a b c «ω» ρ x ζ r s]
        rw [iteratedDeriv_powCauchyPrabhakar n (r : ℂ) hσ hc «ω» hρ hx ζ ht.1, hrn_eq]
        have hs := summable_powCauchyPrabhakar_term (γ := -((m + 1 : ℕ) : ℂ)) hσ hc «ω» hρ hx ζ ht.1
        rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add]
        have h0 : «ω» ^ 0 * (t : ℂ) ^ (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b) * (0 : ℕ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ)
              (-((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * (0 : ℕ)) c x 0
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) = 0 := by
          rw [Complex.cauchyConvPrabhakar_zero_order]
          have hpole : -((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * (0 : ℕ) = -(m : ℂ) := by
            push_cast; ring
          rw [hpole, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
        rw [h0, zero_add, powCauchyPrabhakarSucc_def,
          ← (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ ht.1).tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have he1 : -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
            γ₁ + ((a : ℂ) + b) * (k : ℂ) := by dsimp only [γ₁]; push_cast; ring
        have he2 : -((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
            γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ) := by dsimp only [γ₁]; push_cast; ring
        rw [pow_succ', he1, he2]; ring
      rw [heq, norm_mul]
      have h1 := hM₁ t ⟨ht.1, ht.2.le.trans hμ.2.le⟩
      calc ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) *
              (‖«ω»‖ * ‖powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ t‖)
          ≤ ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) * (‖«ω»‖ * (M₁ * t ^ γ₁.re)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
        _ = (‖«ω»‖ * M₁) *
              ((μ - t) ^ ((n : ℝ) - a - 1) * t ^ γ₁.re / Real.Gamma ((n : ℝ) - a)) := by
            ring
  obtain ⟨M_ker, hM_ker0, hM_ker⟩ := exists_norm_felKernel_le hc hρ hx ζ T
  have hvol_lin : ∀ μ ∈ Ioo 0 T,
      (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
        caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g (μ - t)) =
      (∑ r ∈ Finset.range n, aCoeff r *
        ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t)) +
        «δ» * ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * u_inh (μ - t) := by
    intro μ hμ
    have hint_c : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 T) →
        IntervalIntegrable (fun t : ℝ ↦ felKernel b c ρ x ζ t * f (μ - t)) volume 0 μ := by
      intro f hf
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
      have hM_f0 : 0 ≤ M_f := (norm_nonneg (f 0)).trans (hM_f 0 ⟨le_rfl, hT.le⟩)
      refine (((integrableOn_rpow_Ioo (by linarith : -1 < b.re - 1) hT).mono_set
        (Ioo_subset_Ioo_right hμ.2.le)).const_mul (M_ker * M_f)).mono' ?_ ?_
      · exact (((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono Ioo_subset_Ioi_self).mul
          (hf.comp (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦
              ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1, hμ.2]⟩)).aestronglyMeasurable
            measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul]
        calc ‖felKernel b c ρ x ζ t‖ * ‖f (μ - t)‖
            ≤ (M_ker * t ^ (b.re - 1)) * M_f :=
              mul_le_mul (hM_ker t ⟨ht.1, ht.2.le.trans hμ.2.le⟩)
                (hM_f (μ - t) ⟨by linarith [ht.2], by linarith [ht.1, hμ.2]⟩)
                (norm_nonneg _) (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _))
          _ = (M_ker * M_f) * t ^ (b.re - 1) := by ring
    simp_rw [caputoFELSolution_def]
    have hdist : ∀ t : ℝ, felKernel b c ρ x ζ t *
          ((∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r (μ - t)) +
            «δ» * u_inh (μ - t)) =
        (∑ r ∈ Finset.range n, aCoeff r *
          (felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t))) +
          «δ» * (felKernel b c ρ x ζ t * u_inh (μ - t)) := fun t ↦ by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ by ring
      · ring
    rw [intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hdist t]
    have hint_r : ∀ r ∈ Finset.range n,
        IntegrableOn (fun t : ℝ ↦ aCoeff r *
          (felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t))) (Ioo 0 μ) := by
      intro r _
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp
        (hint_c (continuousOn_caputoFELBasis_Icc hb hc ha «ω» hρ hx ζ r T))).const_mul (aCoeff r)
    have hint_u : IntegrableOn
        (fun t : ℝ ↦ «δ» * (felKernel b c ρ x ζ t * u_inh (μ - t))) (Ioo 0 μ) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp
        (hint_c hu_inh_cont)).const_mul «δ»
    have hsum_int_eq : ∀ s : Finset ℕ,
        (∀ r ∈ s, IntegrableOn (fun t : ℝ ↦ aCoeff r *
          (felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t))) (Ioo 0 μ)) →
        ∫ t in Ioo 0 μ, ∑ r ∈ s, aCoeff r *
          (felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t)) =
        ∑ r ∈ s, ∫ t in Ioo 0 μ, aCoeff r *
          (felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert r s hr ih =>
        intro hs
        simp only [Finset.sum_insert hr]
        rw [integral_add (hs r (Finset.mem_insert_self r s))
          (integrableOn_finset_sum_set s fun j hj ↦
            hs j (Finset.mem_insert_of_mem hj)),
          ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
    rw [integral_add (integrableOn_finset_sum_set (Finset.range n) hint_r) hint_u,
      hsum_int_eq (Finset.range n) hint_r]
    simp_rw [integral_const_mul, intervalIntegral.integral_of_le hμ.1.le,
      integral_Ioc_eq_integral_Ioo]
  rcases hg_reg with rfl | hg_reg'
  · have hsol_hom : caputoFELSolution n a b c «ω» ρ x ζ aCoeff 0 g =
        fun μ : ℝ ↦ ∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r μ := by
      ext μ; rw [caputoFELSolution_def]; simp
    refine ⟨hsol_cont, fun μ hμ ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hvol_lin μ hμ, hsol_hom,
        caputoDeriv_sum (Finset.range n) hμ
          (fun r hr ↦ contDiffOn_const.mul (hbas_cd r hr))
          (fun hne r hr ↦ by
            have h1 := hbas_rl_int r hr hne μ hμ
            have hmul : (fun t ↦ aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) =
                aCoeff r • caputoFELBasis a b c «ω» ρ x ζ r :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            have hd : iteratedDeriv n (fun t ↦ aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) =
                aCoeff r • iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r) := by
              rw [hmul]; ext t; exact iteratedDeriv_const_smul_field _ _
            have h2 : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
                (aCoeff r • iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) μ := by
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
              exact (h1.smul (aCoeff r)).congr
                (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)
            rwa [hd]),
        zero_mul, add_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [caputoDeriv_const_mul,
        caputoDeriv_caputoFELBasis_eq_conv hn hlo hhi hb hc «ω» hρ hx ζ hr hμ.1]
      ring
    · rw [Finset.mem_range] at hr
      have hev : iteratedDeriv r (caputoFELSolution n a b c «ω» ρ x ζ aCoeff 0 g) =ᶠ[𝓝[>] 0]
          fun μ : ℝ ↦ ∑ j ∈ Finset.range n,
            aCoeff j * iteratedDeriv r (caputoFELBasis a b c «ω» ρ x ζ j) μ := by
        filter_upwards [Ioo_mem_nhdsGT hT] with μ hμ
        rw [hsol_hom,
          iteratedDeriv_fun_sum fun j hj ↦
            contDiffAt_const.mul (((hbas_cd j hj).of_le (Nat.cast_le.mpr hr.le)).contDiffAt
              (isOpen_Ioo.mem_nhds hμ))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDeriv_const_mul_field]
      refine Tendsto.congr' hev.symm ?_
      have hsum_lim : Tendsto
          (fun μ : ℝ ↦ ∑ j ∈ Finset.range n,
            aCoeff j * iteratedDeriv r (caputoFELBasis a b c «ω» ρ x ζ j) μ)
          (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range n, aCoeff j * (if r = j then (1 : ℂ) else 0))) := by
        refine tendsto_finset_sum_nhdsGT _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact (tendsto_iteratedDeriv_caputoFELBasis_zero hn hlo hb hc «ω» hρ hx ζ hr hj).const_mul _
      have hdelta : ∑ j ∈ Finset.range n, aCoeff j * (if r = j then (1 : ℂ) else 0) = aCoeff r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          simp [Ne.symm hjr]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hr) hnot
      rwa [hdelta] at hsum_lim
  · let v_tail := duhamelPowSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
    obtain ⟨hIa_cd, hIa_int, hIa_init, hIa_cap⟩ :=
      caputo_riemannLiouvilleIntegral_props hn hlo hhi hT hg hg_reg'
    obtain ⟨hv_cd, hv_int, hv_init, hv_cap⟩ :=
      caputo_v_tail_props hn hlo hhi hb hc «ω» hρ hx ζ hT hg hg_reg'
    have hv_cd' : ContDiffOn ℝ n v_tail (Ioo 0 T) := hv_cd
    have hv_int' : IntegrableOn (iteratedDeriv n v_tail) (Ioo 0 T) := hv_int
    have hv_init' : ∀ r < n, Tendsto (iteratedDeriv r v_tail) (𝓝[>] 0) (𝓝 0) := hv_init
    have hv_cap' : ∀ μ ∈ Ioo 0 T,
        caputoDeriv n a v_tail μ =
          duhamelPowSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ g μ := hv_cap
    have hu_split : EqOn u_inh (MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail)
        (Ioo 0 T) := fun μ hμ ↦ by
      dsimp only [u_inh, v_tail]
      rw [felResolvent_duhamel_eq ha hb hc «ω» hρ hx ζ hg (Ioo_subset_Ioc_self hμ),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hu_cd : ContDiffOn ℝ n u_inh (Ioo 0 T) :=
      (hIa_cd.add (hv_cd'.const_smul «ω»)).congr fun y hy ↦ hu_split hy
    have hu_id : ∀ μ ∈ Ioo 0 T,
        iteratedDeriv n u_inh μ =
          iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ +
            «ω» * iteratedDeriv n v_tail μ := by
      intro μ hμ
      have hev : u_inh =ᶠ[𝓝 μ] MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail := by
        filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hu_split hy
      have hsmul : iteratedDeriv n («ω» • v_tail) μ = «ω» * iteratedDeriv n v_tail μ := by
        have hmul : («ω» • v_tail) = fun t ↦ «ω» * v_tail t := funext fun t ↦ smul_eq_mul «ω» _
        rw [hmul, iteratedDeriv_const_mul_field]
      rw [hev.iteratedDeriv_eq n,
        iteratedDeriv_add (f := MeasureTheory.riemannLiouvilleIntegral a 0 g) (g := «ω» • v_tail)
          (hIa_cd.contDiffAt (isOpen_Ioo.mem_nhds hμ))
          ((hv_cd'.const_smul «ω»).contDiffAt (isOpen_Ioo.mem_nhds hμ)),
        hsmul]
    have hu_id_lt : ∀ r < n, ∀ μ ∈ Ioo 0 T,
        iteratedDeriv r u_inh μ =
          iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ +
            «ω» * iteratedDeriv r v_tail μ := by
      intro r hr μ hμ
      have hev : u_inh =ᶠ[𝓝 μ] MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail := by
        filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hu_split hy
      have hsmul : iteratedDeriv r («ω» • v_tail) μ = «ω» * iteratedDeriv r v_tail μ := by
        have hmul : («ω» • v_tail) = fun t ↦ «ω» * v_tail t := funext fun t ↦ smul_eq_mul «ω» _
        rw [hmul, iteratedDeriv_const_mul_field]
      rw [hev.iteratedDeriv_eq r,
        iteratedDeriv_add (f := MeasureTheory.riemannLiouvilleIntegral a 0 g) (g := «ω» • v_tail)
          ((hIa_cd.of_le (Nat.cast_le.mpr hr.le)).contDiffAt
            (isOpen_Ioo.mem_nhds hμ))
          (((hv_cd'.const_smul «ω»).of_le (Nat.cast_le.mpr hr.le)).contDiffAt
            (isOpen_Ioo.mem_nhds hμ)),
        hsmul]
    have hu_rl_int : a ≠ (n : ℝ) → ∀ μ ∈ Ioo 0 T,
        MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n u_inh) μ := by
      intro hne μ hμ
      have hid_Ia : ContinuousOn
          (iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g)) (Ioo 0 T) := by
        have hw := hIa_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
        exact hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
          (hIa_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm
      have hid_v : ContinuousOn (iteratedDeriv n v_tail) (Ioo 0 T) := by
        have hw := hv_cd'.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
        exact hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
          (hv_cd'.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm
      have hid_u : ContinuousOn (iteratedDeriv n u_inh) (Ioo 0 T) :=
        (hid_Ia.add (continuousOn_const.mul hid_v)).congr fun t ht ↦ hu_id t ht
      have hu_nd_int : IntegrableOn (iteratedDeriv n u_inh) (Ioo 0 T) :=
        (hIa_int.add (hv_int'.const_mul «ω»)).congr_fun
          (fun t ht ↦ (hu_id t ht).symm) measurableSet_Ioo
      exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn (T := μ)
        (sub_pos.mpr (lt_of_le_of_ne hhi hne)) (hu_nd_int.mono_set (Ioo_subset_Ioo_right hμ.2.le))
        (hid_u.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hμ.2⟩) ⟨hμ.1, le_rfl⟩
    have hu_cap : ∀ μ ∈ Ioo 0 T,
        caputoDeriv n a u_inh μ =
          «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * u_inh (μ - t)) + g μ := by
      intro μ hμ
      have hwv_cd : ContDiffOn ℝ n («ω» • v_tail) (Ioo 0 T) := hv_cd'.const_smul «ω»
      rw [caputoDeriv_congr_Ioo hμ hu_split,
        caputoDeriv_add hμ hIa_cd hwv_cd
          (fun hne ↦ by
            have hid_Ia : ContinuousOn
                (iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g)) (Ioo 0 T) := by
              have hw := hIa_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
              exact hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
                (hIa_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm
            exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn (T := μ)
              (sub_pos.mpr (lt_of_le_of_ne hhi hne))
              (hIa_int.mono_set (Ioo_subset_Ioo_right hμ.2.le))
              (hid_Ia.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hμ.2⟩) ⟨hμ.1, le_rfl⟩)
          (fun hne ↦ by
            have hid_v : ContinuousOn (iteratedDeriv n v_tail) (Ioo 0 T) := by
              have hw := hv_cd'.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
              exact hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
                (hv_cd'.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm
            have h1 := riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn (T := μ)
              (sub_pos.mpr (lt_of_le_of_ne hhi hne))
              (hv_int'.mono_set (Ioo_subset_Ioo_right hμ.2.le))
              (hid_v.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hμ.2⟩) ⟨hμ.1, le_rfl⟩
            have hsm : iteratedDeriv n (fun y ↦ («ω» • v_tail) y) =
                «ω» • iteratedDeriv n v_tail := by
              ext t
              have hmul : (fun y ↦ («ω» • v_tail) y) = fun s ↦ «ω» * v_tail s :=
                funext fun s ↦ smul_eq_mul «ω» _
              rw [hmul, iteratedDeriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
            rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
            rw [hsm, MeasureTheory.riemannLiouvilleIntegrable_iff]
            exact (h1.smul «ω»).congr
              (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring))]
      have hsm_cap : caputoDeriv n a («ω» • v_tail) μ = «ω» * caputoDeriv n a v_tail μ := by
        have hmul : («ω» • v_tail) = fun t ↦ «ω» * v_tail t := funext fun t ↦ smul_eq_mul «ω» _
        rw [hmul, caputoDeriv_const_mul]
      rw [hsm_cap, hIa_cap μ hμ, hv_cap' μ hμ]
      dsimp only [u_inh]
      rw [felKernel_conv_felResolvent_duhamel ha hb hc «ω» hρ hx ζ hg (Ioo_subset_Ioc_self hμ)]
      ring
    refine ⟨hsol_cont, fun μ hμ ↦ ?_, fun r hr ↦ ?_⟩
    · have hsol_fun : caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g =
          (fun t ↦ ∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) +
            (fun t ↦ «δ» * u_inh t) := rfl
      rw [hvol_lin μ hμ, hsol_fun,
        caputoDeriv_add hμ
          (ContDiffOn.sum fun r hr ↦ contDiffOn_const.mul (hbas_cd r hr))
          (contDiffOn_const.mul hu_cd)
          (fun hne ↦ by
            have hsub : Ioo 0 μ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hμ.2.le
            rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
            have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ r ∈ Finset.range n,
                aCoeff r • (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                  iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r) t)) (Ioo 0 μ) := by
              refine integrableOn_finset_sum_set (Finset.range n) fun r hr ↦ ?_
              have h1 := hbas_rl_int r hr hne μ hμ
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
              exact h1.smul (aCoeff r)
            refine hsum_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
            have htT : t ∈ Ioo 0 T := hsub ht
            dsimp only
            rw [iteratedDeriv_fun_sum fun r hr ↦
              contDiffAt_const.mul ((hbas_cd r hr).contDiffAt (isOpen_Ioo.mem_nhds htT)),
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [iteratedDeriv_const_mul_field, Complex.real_smul, Complex.real_smul,
              smul_eq_mul]; ring)
          (fun hne ↦ by
            have h1 := hu_rl_int hne μ hμ
            have hmul : (fun t ↦ «δ» * u_inh t) = «δ» • u_inh :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            have hd : iteratedDeriv n (fun t ↦ «δ» * u_inh t) =
                «δ» • iteratedDeriv n u_inh := by
              rw [hmul]; ext t; exact iteratedDeriv_const_smul_field _ _
            have h2 : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
                («δ» • iteratedDeriv n u_inh) μ := by
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
              exact (h1.smul «δ»).congr
                (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)
            rwa [hd]),
        caputoDeriv_sum (Finset.range n) hμ
          (fun r hr ↦ contDiffOn_const.mul (hbas_cd r hr))
          (fun hne r hr ↦ by
            have h1 := hbas_rl_int r hr hne μ hμ
            have hmul : (fun t ↦ aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) =
                aCoeff r • caputoFELBasis a b c «ω» ρ x ζ r :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            have hd : iteratedDeriv n (fun t ↦ aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) =
                aCoeff r • iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r) := by
              rw [hmul]; ext t; exact iteratedDeriv_const_smul_field _ _
            have h2 : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
                (aCoeff r • iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) μ := by
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
              exact (h1.smul (aCoeff r)).congr
                (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)
            rwa [hd]),
        caputoDeriv_const_mul, hu_cap μ hμ, mul_add «ω», Finset.mul_sum]
      have hsum_eq : ∑ r ∈ Finset.range n,
            caputoDeriv n a (fun t ↦ aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r t) μ =
          ∑ r ∈ Finset.range n, aCoeff r * («ω» * ∫ t in (0 : ℝ)..μ,
            felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t)) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [caputoDeriv_const_mul,
          caputoDeriv_caputoFELBasis_eq_conv hn hlo hhi hb hc «ω» hρ hx ζ hr hμ.1]
      rw [hsum_eq]
      simp_rw [mul_left_comm (aCoeff _) «ω»]
      ring
    · rw [Finset.mem_range] at hr
      have hsol_fun : caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g =
          (fun t ↦ ∑ j ∈ Finset.range n, aCoeff j * caputoFELBasis a b c «ω» ρ x ζ j t) +
            (fun t ↦ «δ» * u_inh t) := rfl
      have hev : iteratedDeriv r (caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g) =ᶠ[𝓝[>] 0]
          fun μ : ℝ ↦ (∑ j ∈ Finset.range n,
              aCoeff j * iteratedDeriv r (caputoFELBasis a b c «ω» ρ x ζ j) μ) +
            «δ» * (iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ +
              «ω» * iteratedDeriv r v_tail μ) := by
        filter_upwards [Ioo_mem_nhdsGT hT] with μ hμ
        have hsum_cd : ContDiffAt ℝ r
            (fun t ↦ ∑ j ∈ Finset.range n, aCoeff j * caputoFELBasis a b c «ω» ρ x ζ j t) μ :=
          ContDiffAt.sum fun j hj ↦
            contDiffAt_const.mul (((hbas_cd j hj).of_le (Nat.cast_le.mpr hr.le)).contDiffAt
              (isOpen_Ioo.mem_nhds hμ))
        have hu_cd_r : ContDiffAt ℝ r (fun t ↦ «δ» * u_inh t) μ :=
          contDiffAt_const.mul ((hu_cd.of_le (Nat.cast_le.mpr hr.le)).contDiffAt
            (isOpen_Ioo.mem_nhds hμ))
        rw [hsol_fun, iteratedDeriv_add hsum_cd hu_cd_r,
          iteratedDeriv_fun_sum fun j hj ↦
            contDiffAt_const.mul (((hbas_cd j hj).of_le (Nat.cast_le.mpr hr.le)).contDiffAt
              (isOpen_Ioo.mem_nhds hμ)),
          iteratedDeriv_const_mul_field, hu_id_lt r hr μ hμ]
        refine congr_arg
          (· + «δ» * (iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ +
            «ω» * iteratedDeriv r v_tail μ))
          (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [iteratedDeriv_const_mul_field]
      refine Tendsto.congr' hev.symm ?_
      have hsum_lim : Tendsto
          (fun μ : ℝ ↦ ∑ j ∈ Finset.range n,
            aCoeff j * iteratedDeriv r (caputoFELBasis a b c «ω» ρ x ζ j) μ)
          (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range n, aCoeff j * (if r = j then (1 : ℂ) else 0))) := by
        refine tendsto_finset_sum_nhdsGT _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact (tendsto_iteratedDeriv_caputoFELBasis_zero hn hlo hb hc «ω» hρ hx ζ hr hj).const_mul _
      have hdelta : ∑ j ∈ Finset.range n, aCoeff j * (if r = j then (1 : ℂ) else 0) = aCoeff r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          simp [Ne.symm hjr]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hr) hnot
      rw [hdelta] at hsum_lim
      have hu_lim : Tendsto
          (fun μ : ℝ ↦ «δ» * (iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ +
            «ω» * iteratedDeriv r v_tail μ))
          (𝓝[>] 0) (𝓝 («δ» * (0 + «ω» * 0))) :=
        ((hIa_init r hr).add ((hv_init' r hr).const_mul «ω»)).const_mul «δ»
      simpa only [mul_zero, add_zero] using hsum_lim.add hu_lim

/-- **Theorem 2.2 (Existence and Uniqueness on $[0, T]$, `(2.15)`–`(2.18)`, `(2.20)`)**:
under the hypotheses of `caputoFELSolution_solves` (including `hg_reg` ensuring
$I_{0+}^a g \in C^n((0, T))$ when $n - 1 < a < n$ and $\delta \ne 0$; see
`README.md#formalization-notes` Item 3),
`caputoFELSolution n a b c ω ρ x ζ aCoeff δ g` is the unique function in
$C([0, T]) \cap C^n((0, T))$ (with $h^{(n)} \in L^1(0, T)$) solving `(2.15)` on $(0, T)$ with
repaired initial derivatives `(2.16)`. -/
theorem existsUnique_caputoFELSolution {n : ℕ} {a T : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (aCoeff : ℕ → ℂ) («δ» : ℂ)
    {g : ℝ → ℂ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hg_reg : «δ» = 0 ∨ a = (n : ℝ) ∨ ContDiffOn ℝ n g (Icc 0 T)) :
    ∃ h₀ : ℝ → ℂ,
      ContinuousOn h₀ (Icc 0 T) ∧
      ContDiffOn ℝ n h₀ (Ioo 0 T) ∧
      IntegrableOn (iteratedDeriv n h₀) (Ioo 0 T) ∧
      (∀ μ ∈ Ioo 0 T,
        caputoDeriv n a h₀ μ =
          «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * h₀ (μ - t)) + «δ» * g μ) ∧
      (∀ r ∈ Finset.range n, Tendsto (iteratedDeriv r h₀) (𝓝[>] 0) (𝓝 (aCoeff r))) ∧
      ∀ h : ℝ → ℂ,
        ContinuousOn h (Icc 0 T) →
        ContDiffOn ℝ n h (Ioo 0 T) →
        IntegrableOn (iteratedDeriv n h) (Ioo 0 T) →
        (∀ μ ∈ Ioo 0 T,
          caputoDeriv n a h μ =
            «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * h (μ - t)) + «δ» * g μ) →
        (∀ r ∈ Finset.range n, Tendsto (iteratedDeriv r h) (𝓝[>] 0) (𝓝 (aCoeff r))) →
        ∀ μ ∈ Icc 0 T, h μ = h₀ μ := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let h₀ := caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g
  obtain ⟨h₀_cont, h₀_eq, h₀_init⟩ :=
    caputoFELSolution_solves hn hlo hhi hb hc «ω» hρ hx ζ aCoeff «δ» hT hg hg_reg
  let u_inh : ℝ → ℂ := fun μ ↦
    ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t
  have hγ_res : -1 < ((a : ℂ) - 1).re := by simp; linarith
  have hu_inh_cont : ContinuousOn u_inh (Icc 0 T) :=
    continuousOn_duhamelPow_Icc hγ_res hσ hc «ω» hρ hx ζ hT hg
  have hbas_cd : ∀ r ∈ Finset.range n,
      ContDiffOn ℝ n (caputoFELBasis a b c «ω» ρ x ζ r) (Ioo 0 T) := fun r _ ↦
    (contDiffOn_caputoFELBasis_Ioi n hb hc ha «ω» hρ hx ζ r).mono Ioo_subset_Ioi_self
  have hbas_nd : ∀ r ∈ Finset.range n,
      IntegrableOn (iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) (Ioo 0 T) := by
    intro r hr
    rw [Finset.mem_range] at hr
    let m : ℕ := n - r - 1
    have hrn_eq : (r : ℂ) - (n : ℂ) = -((m + 1 : ℕ) : ℂ) := by
      have hm : m + 1 = n - r := by omega
      rw [hm, Nat.cast_sub hr.le]; ring
    let γ₁ : ℂ := -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)
    have hγ₁ : -1 < γ₁.re := by
      dsimp only [γ₁]
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : m + 1 ≤ n := by omega
        exact_mod_cast this
      linarith
    have hint_w : IntegrableOn
        (fun t : ℝ ↦ «ω» * powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ t) (Ioo 0 T) :=
      (integrableOn_powCauchyPrabhakarSucc_Ioo hγ₁ hσ hc «ω» hρ hx ζ hT).const_mul «ω»
    refine hint_w.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    rw [show caputoFELBasis a b c «ω» ρ x ζ r =
          powCauchyPrabhakar (r : ℂ) ((a : ℂ) + b) c «ω» ρ x ζ from
        funext fun s ↦ caputoFELBasis_eq_powCauchyPrabhakar a b c «ω» ρ x ζ r s]
    rw [iteratedDeriv_powCauchyPrabhakar n (r : ℂ) hσ hc «ω» hρ hx ζ ht.1, hrn_eq]
    have hs := summable_powCauchyPrabhakar_term (γ := -((m + 1 : ℕ) : ℂ)) hσ hc «ω» hρ hx ζ ht.1
    rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add]
    have h0 : «ω» ^ 0 * (t : ℂ) ^ (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b) * (0 : ℕ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ)
          (-((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * (0 : ℕ)) c x 0
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) = 0 := by
      rw [Complex.cauchyConvPrabhakar_zero_order]
      have hpole : -((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * (0 : ℕ) = -(m : ℂ) := by
        push_cast; ring
      rw [hpole, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
    dsimp only
    rw [h0, zero_add, powCauchyPrabhakarSucc_def,
      ← (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ ht.1).tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have he1 : -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
        γ₁ + ((a : ℂ) + b) * (k : ℂ) := by dsimp only [γ₁]; push_cast; ring
    have he2 : -((m + 1 : ℕ) : ℂ) + 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
        γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ) := by dsimp only [γ₁]; push_cast; ring
    rw [pow_succ', he1, he2]; ring
  have hinh_reg : ContDiffOn ℝ n (fun t : ℝ ↦ «δ» * u_inh t) (Ioo 0 T) ∧
      IntegrableOn (iteratedDeriv n (fun t : ℝ ↦ «δ» * u_inh t)) (Ioo 0 T) := by
    rcases hg_reg with rfl | hg_reg'
    · simp only [zero_mul]
      refine ⟨contDiffOn_const, ?_⟩
      exact integrableOn_zero.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
    · let v_tail := duhamelPowSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
      obtain ⟨hIa_cd, hIa_int, _, _⟩ :=
        caputo_riemannLiouvilleIntegral_props hn hlo hhi hT hg hg_reg'
      obtain ⟨hv_cd, hv_int, _, _⟩ :=
        caputo_v_tail_props hn hlo hhi hb hc «ω» hρ hx ζ hT hg hg_reg'
      have hv_cd' : ContDiffOn ℝ n v_tail (Ioo 0 T) := hv_cd
      have hv_int' : IntegrableOn (iteratedDeriv n v_tail) (Ioo 0 T) := hv_int
      have hu_split : EqOn u_inh (MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail)
          (Ioo 0 T) := fun μ hμ ↦ by
        dsimp only [u_inh, v_tail]
        rw [felResolvent_duhamel_eq ha hb hc «ω» hρ hx ζ hg (Ioo_subset_Ioc_self hμ),
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu_cd : ContDiffOn ℝ n u_inh (Ioo 0 T) :=
        (hIa_cd.add (hv_cd'.const_smul «ω»)).congr fun y hy ↦ hu_split hy
      refine ⟨contDiffOn_const.mul hu_cd, ?_⟩
      have hev_id : EqOn (iteratedDeriv n (fun t : ℝ ↦ «δ» * u_inh t))
          (fun t : ℝ ↦ «δ» * (iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g) t +
            «ω» * iteratedDeriv n v_tail t)) (Ioo 0 T) := by
        intro t ht
        have hev : (fun s : ℝ ↦ «δ» * u_inh s) =ᶠ[𝓝 t]
            fun s : ℝ ↦
              «δ» * (MeasureTheory.riemannLiouvilleIntegral a 0 g s + «ω» * v_tail s) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have h := hu_split hs
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
          rw [h]
        have hsm1 : iteratedDeriv n (fun s : ℝ ↦ «δ» *
              (MeasureTheory.riemannLiouvilleIntegral a 0 g s + «ω» * v_tail s)) t =
            «δ» * iteratedDeriv n
              (MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail) t := by
          rw [iteratedDeriv_const_mul_field]
          rfl
        have hsm2 : iteratedDeriv n («ω» • v_tail) t = «ω» * iteratedDeriv n v_tail t := by
          have hmul : («ω» • v_tail) = fun s ↦ «ω» * v_tail s := funext fun s ↦ smul_eq_mul «ω» _
          rw [hmul, iteratedDeriv_const_mul_field]
        rw [hev.iteratedDeriv_eq n, hsm1,
          iteratedDeriv_add
            (f := MeasureTheory.riemannLiouvilleIntegral a 0 g) (g := «ω» • v_tail)
            (hIa_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
            ((hv_cd'.const_smul «ω»).contDiffAt (isOpen_Ioo.mem_nhds ht)),
          hsm2]
      have hint_rhs : IntegrableOn (fun t : ℝ ↦ «δ» *
          (iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g) t +
            «ω» * iteratedDeriv n v_tail t)) (Ioo 0 T) :=
        (hIa_int.add (hv_int'.const_mul «ω»)).const_mul «δ»
      exact hint_rhs.congr_fun (fun t ht ↦ (hev_id ht).symm) measurableSet_Ioo
  have h₀_cd : ContDiffOn ℝ n h₀ (Ioo 0 T) :=
    (ContDiffOn.sum fun r hr ↦ contDiffOn_const.mul (hbas_cd r hr)).add hinh_reg.1
  have h₀_nd : IntegrableOn (iteratedDeriv n h₀) (Ioo 0 T) := by
    have hsum_nd : IntegrableOn (fun t : ℝ ↦ ∑ r ∈ Finset.range n,
        aCoeff r * iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r) t) (Ioo 0 T) :=
      integrableOn_finset_sum_set (Finset.range n) fun r hr ↦ (hbas_nd r hr).const_mul _
    refine (hsum_nd.add hinh_reg.2).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hsol_fun : h₀ =
        (fun s ↦ ∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r s) +
          (fun s ↦ «δ» * u_inh s) := rfl
    rw [hsol_fun,
      iteratedDeriv_add
        ((ContDiffOn.sum fun r hr ↦ contDiffOn_const.mul (hbas_cd r hr)).contDiffAt
          (isOpen_Ioo.mem_nhds ht))
        (hinh_reg.1.contDiffAt (isOpen_Ioo.mem_nhds ht)),
      iteratedDeriv_fun_sum fun r hr ↦
        contDiffAt_const.mul ((hbas_cd r hr).contDiffAt (isOpen_Ioo.mem_nhds ht))]
    simp only [Pi.add_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
  refine ⟨h₀, h₀_cont, h₀_cd, h₀_nd, h₀_eq, h₀_init,
    fun h hh_cont hh_cd hh_nd hh_eq hh_init μ hμ ↦ ?_⟩
  let u : ℝ → ℂ := h - h₀
  obtain ⟨M_ker, hM_ker0, hM_ker⟩ := exists_norm_felKernel_le hc hρ hx ζ T
  have hu_cont : ContinuousOn u (Icc 0 T) := hh_cont.sub h₀_cont
  have hu_cd : ContDiffOn ℝ n u (Ioo 0 T) := hh_cd.sub h₀_cd
  have hu_nd : IntegrableOn (iteratedDeriv n u) (Ioo 0 T) := by
    refine (hh_nd.sub h₀_nd).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [u, Pi.sub_apply]
    rw [iteratedDeriv_sub (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (h₀_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))]
  have hu_init : ∀ r ∈ Finset.range n, Tendsto (iteratedDeriv r u) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hev : iteratedDeriv r u =ᶠ[𝓝[>] 0]
        fun y : ℝ ↦ iteratedDeriv r h y - iteratedDeriv r h₀ y := by
      filter_upwards [Ioo_mem_nhdsGT hT] with y hy
      dsimp only [u]
      rw [iteratedDeriv_sub
        (((hh_cd.of_le (Nat.cast_le.mpr hr.le)).contDiffAt (isOpen_Ioo.mem_nhds hy)))
        (((h₀_cd.of_le (Nat.cast_le.mpr hr.le)).contDiffAt (isOpen_Ioo.mem_nhds hy)))]
    refine Tendsto.congr' hev.symm ?_
    simpa only [sub_self] using
      (hh_init r (Finset.mem_range.mpr hr)).sub (h₀_init r (Finset.mem_range.mpr hr))
  have hu_eq : ∀ y ∈ Ioo 0 T,
      caputoDeriv n a u y = ∫ t in (0 : ℝ)..y, («ω» * felKernel b c ρ x ζ t) * u (y - t) := by
    intro y hy
    dsimp only [u]
    rw [caputoDeriv_sub hy hh_cd h₀_cd
      (fun hne ↦ riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn (T := y)
        (sub_pos.mpr (lt_of_le_of_ne hhi hne)) (hh_nd.mono_set (Ioo_subset_Ioo_right hy.2.le))
        (by
          have hw := hh_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
          exact (hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
            (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm).mono
            (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hy.2⟩))
        ⟨hy.1, le_rfl⟩)
      (fun hne ↦ riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn (T := y)
        (sub_pos.mpr (lt_of_le_of_ne hhi hne)) (h₀_nd.mono_set (Ioo_subset_Ioo_right hy.2.le))
        (by
          have hw := h₀_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioo 0 T)
          exact (hw.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo 0 T)
            (h₀_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht).symm).mono
            (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hy.2⟩))
        ⟨hy.1, le_rfl⟩),
      hh_eq y hy, h₀_eq y hy]
    rcases eq_or_ne «ω» 0 with rfl | hω
    · simp [intervalIntegral.integral_zero]
    · have hint_conv : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 T) →
          IntervalIntegrable (fun t : ℝ ↦ felKernel b c ρ x ζ t * f (y - t)) volume 0 y := by
        intro f hf
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
        obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
        have hM_f0 : 0 ≤ M_f := (norm_nonneg (f 0)).trans (hM_f 0 ⟨le_rfl, hT.le⟩)
        refine (((integrableOn_rpow_Ioo (by linarith : -1 < b.re - 1) hT).mono_set
          (Ioo_subset_Ioo_right hy.2.le)).const_mul (M_ker * M_f)).mono' ?_ ?_
        · exact (((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono Ioo_subset_Ioi_self).mul
            (hf.comp (continuousOn_const.sub continuousOn_id)
              fun t (ht : t ∈ Ioo 0 y) ↦
                ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1, hy.2]⟩)).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          calc ‖felKernel b c ρ x ζ t‖ * ‖f (y - t)‖
              ≤ (M_ker * t ^ (b.re - 1)) * M_f :=
                mul_le_mul (hM_ker t ⟨ht.1, ht.2.le.trans hy.2.le⟩)
                  (hM_f (y - t) ⟨by linarith [ht.2], by linarith [ht.1, hy.2]⟩)
                  (norm_nonneg _) (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _))
            _ = (M_ker * M_f) * t ^ (b.re - 1) := by ring
      have hsub_int : ∫ t in (0 : ℝ)..y, («ω» * felKernel b c ρ x ζ t) * u (y - t) =
          «ω» * (∫ t in (0 : ℝ)..y, felKernel b c ρ x ζ t * h (y - t)) -
            «ω» * (∫ t in (0 : ℝ)..y, felKernel b c ρ x ζ t * h₀ (y - t)) := by
        have hrew : ∀ t : ℝ, («ω» * felKernel b c ρ x ζ t) * u (y - t) =
            «ω» * (felKernel b c ρ x ζ t * h (y - t) - felKernel b c ρ x ζ t * h₀ (y - t)) :=
          fun t ↦ by dsimp only [u]; simp only [Pi.sub_apply]; ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hint_conv hh_cont) (hint_conv h₀_cont), mul_sub]
      rw [hsub_int]
      ring
  have hK_meas : AEStronglyMeasurable (fun t : ℝ ↦ «ω» * felKernel b c ρ x ζ t)
      (volume.restrict (Ioo 0 T)) :=
    (continuousOn_const.mul ((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono
      Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo
  have hK_le : ∀ t ∈ Ioo 0 T, ‖«ω» * felKernel b c ρ x ζ t‖ ≤ (‖«ω»‖ * M_ker) * t ^ (b.re - 1) :=
    fun t ht ↦ by
      rw [norm_mul]
      calc ‖«ω»‖ * ‖felKernel b c ρ x ζ t‖
          ≤ ‖«ω»‖ * (M_ker * t ^ (b.re - 1)) :=
            mul_le_mul_of_nonneg_left (hM_ker t (Ioo_subset_Ioc_self ht)) (norm_nonneg _)
        _ = (‖«ω»‖ * M_ker) * t ^ (b.re - 1) := by ring
  have hu_ioc : ∀ y ∈ Ioc 0 T, u y = 0 :=
    eq_zero_of_caputoDeriv_eq_conv hn hlo hhi hT hb (by positivity) hK_meas hK_le
      (hu_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hu_cont.mono Ioc_subset_Icc_self)
      hu_cd hu_nd hu_init hu_eq
  rcases hμ.1.eq_or_lt with rfl | hμ0
  · have hlim0 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      (hu_cont 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
    have hlim_zero : Tendsto u (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hT] with y hy using (hu_ioc y (Ioo_subset_Ioc_self hy)).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim0 hlim_zero)
  · exact sub_eq_zero.mp (hu_ioc μ ⟨hμ0, hμ.2⟩)

end Papers.arxiv_2411_00014
