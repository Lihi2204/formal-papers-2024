module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.VarianceRatioIntermediateKernel

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Intermediate Regime Expectation Convergence

Formalizes expectation convergence for the pure renewal kernel and `scaledRenewalDoubleSum`
in the intermediate infinite-mean regime $1 - 2d < \alpha < 1$ (`arXiv:2409.09498`).

* `tendsto_integral_scaledRenewalDoubleSum`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

section ExpectationConvergence

lemma tendsto_integral_pureRenewalKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ) (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 < r) (hrα : r < α) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, pureRenewalKernel (fun i ω' ↦ (τ (i + 1) ω' : ℝ))
        (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) r n ω ∂P) atTop
      (𝓝 (Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹)) := by
  let μ : Measure ℝ := P.map fun ω ↦ (τ 0 ω : ℝ)
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_indep := shiftedRenewal_iIndepFun hτ_indep
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  have hΔ'_law := shiftedRenewal_hasLaw hτ_ident hτ_meas
  have hΔ'_nn : ∀ j ω, 0 ≤ Δ' j ω := fun _ _ ↦ Nat.cast_nonneg _
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let g_n (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∫ ω, ((renewalWalk Δ' (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
      renewalQuantile μ n) ^ (-r) ∂P
  have hg_n_int (n : ℕ) : IntegrableOn (g_n n) S volume :=
    integrableOn_prod_Icc_floor_mul n fun k k' ↦
      ∫ ω, ((renewalWalk Δ' (Int.natAbs ((k : ℤ) - k')) ω + 1) / renewalQuantile μ n) ^ (-r) ∂P
  have hW_eq {n : ℕ} (hn : 2 ≤ n) :
      ∫ ω, pureRenewalKernel Δ' (renewalQuantile μ) r n ω ∂P = ∫ p in S, g_n n p := by
    rw [integral_pureRenewalKernel_eq_prod hΔ'_meas hr0 (by omega) (hht.renewalQuantile_pos hn)]
    refine setIntegral_congr_fun hSm fun p _ ↦ ?_
    let fn : ℝ → ℝ := fun x ↦ ((x + 1) / renewalQuantile μ n) ^ (-r)
    have hfn : Measurable fn := ((measurable_id.add_const 1).div_const _).pow_const _
    simpa [Function.comp_apply, fn, g_n] using
      ((identDistrib_abs_shiftedWalk_sub hτ_indep hτ_ident hτ_meas
        ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊).comp hfn).integral_eq
  let K_c : ℝ := Real.Gamma (1 - α) ^ (-r / α) * (Real.Gamma (r / α) / (α * Real.Gamma r))
  have hKc_pos : 0 < K_c :=
    mul_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) _)
      (div_pos (Real.Gamma_pos_of_pos (div_pos hr0 hht.alpha_pos))
        (mul_pos hht.alpha_pos (Real.Gamma_pos_of_pos hr0)))
  let β : ℝ := r / α
  have hβ1 : β < 1 := (div_lt_one hht.alpha_pos).mpr hrα
  have hβ0 : 0 < β := div_pos hr0 hht.alpha_pos
  let g_lim (p : ℝ × ℝ) : ℝ := K_c * |p.1 - p.2| ^ (-β)
  have hg_lim_int : IntegrableOn g_lim S volume :=
    (integrableOn_prod_abs_sub_rpow_neg hβ1).const_mul K_c
  have hg_lim_eval : ∫ p in S, g_lim p = Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹ := by
    rw [show g_lim = fun p : ℝ × ℝ ↦ K_c * |p.1 - p.2| ^ (-β) from rfl,
      integral_const_mul, integral_prod_abs_sub_rpow_neg hβ1, nvmNormConst_def]
    dsimp only [K_c, β]
    have hΓr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
    have hΓrα : Real.Gamma (r / α) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hr0 hht.alpha_pos)).ne'
    have h1rα : 1 - r / α ≠ 0 := (sub_pos.mpr hβ1).ne'
    have h2rα : 2 - r / α ≠ 0 := by linarith
    have har1 : α - r ≠ 0 := (sub_pos.mpr hrα).ne'
    have har2 : 2 * α - r ≠ 0 := by linarith
    field_simp [hΓr, hΓrα, hht.alpha_pos.ne', h1rα, h2rα, har1, har2]
  rw [← hg_lim_eval, Metric.tendsto_atTop]; intro ε hε
  let r' : ℝ := (r + α) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'α : r' < α := by dsimp [r']; linarith
  obtain ⟨C₂, hC₂⟩ := lemma_technical_ii hΔ'_indep hΔ'_meas hΔ'_law hht hr'0 hr'α
  obtain ⟨C_pot, hC_pot, hpot⟩ := hht.exists_potter_bound_renewalQuantile zero_lt_one
  obtain ⟨C₁, hC₁⟩ := lemma_technical_i hΔ'_indep hΔ'_meas hΔ'_law hht hr0
  let β' : ℝ := (β + 1) / 2
  have hββ' : β < β' := by dsimp [β']; linarith
  have hβ'1 : β' < 1 := by dsimp [β']; linarith
  let I_β' : ℝ := ∫ p in S, |p.1 - p.2| ^ (-β')
  have hIβ'_nn : 0 ≤ I_β' := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hdecay1 : Tendsto (fun A : ℝ ↦ A ^ (r - r') * (max 0 C₂ + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul, show -(r' - r) = r - r' by ring] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hrr')).mul_const (max 0 C₂ + 1)
  have hdecay2 : Tendsto (fun A : ℝ ↦ A ^ (β - β') * (K_c * I_β' + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul, show -(β' - β) = β - β' by ring] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hββ')).mul_const (K_c * I_β' + 1)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (1 : ℝ)).and <|
      (hdecay1.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
        (hdecay2.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))
  obtain ⟨hA_gt1, hA_err1, hA_err2⟩ := hA₀ A₀ le_rfl
  have hA_pos : 0 < A₀ := zero_lt_one.trans hA_gt1
  let B_A : ℝ := A₀ ^ r + K_c * A₀ ^ β + 1
  have hBA_pos : 0 < B_A := by positivity
  let δ : ℝ := ε / (24 * B_A)
  have hδ_pos : 0 < δ := by positivity
  have hBA_δ : B_A * (2 * δ) = ε / 12 := by dsimp [δ]; field_simp [hBA_pos.ne']; ring
  let D_δ : Set (ℝ × ℝ) := {p ∈ S | |p.1 - p.2| < δ}
  let S_δ : Set (ℝ × ℝ) := {p ∈ S | δ ≤ |p.1 - p.2|}
  have hDδ_sub : D_δ ⊆ S := fun _ hp ↦ hp.1
  have hSδ_sub : S_δ ⊆ S := fun _ hp ↦ hp.1
  have hDδ_m : MeasurableSet D_δ := hSm.inter
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd))
      continuous_const).measurableSet
  have hSδ_m : MeasurableSet S_δ := hSm.inter (isClosed_le continuous_const
    (continuous_abs.comp (continuous_fst.sub continuous_snd))).measurableSet
  have hpart_S : D_δ ∪ S_δ = S ∧ Disjoint D_δ S_δ :=
    ⟨by ext p; exact ⟨fun h ↦ h.elim And.left And.left,
        fun hp ↦ (lt_or_ge |p.1 - p.2| δ).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2⟩
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hDδ_fin := (measure_mono hDδ_sub).trans_lt hS_fin
  have hSδ_fin := (measure_mono hSδ_sub).trans_lt hS_fin
  have hvol_Dδ : volume.real D_δ ≤ 2 * δ := volume_real_diag_strip_le hδ_pos
  have hDδ_gn {n : ℕ} (hn : 2 ≤ n) : 0 ≤ ∫ p in D_δ, g_n n p ∧ ∫ p in D_δ, g_n n p ≤ ε / 4 := by
    have hbn_pos := hht.renewalQuantile_pos hn
    refine ⟨setIntegral_nonneg hDδ_m fun p _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg
      (div_nonneg (add_nonneg (renewalWalk_nonneg hΔ'_nn _ ω) zero_le_one) hbn_pos.le) _, ?_⟩
    let h_r' (p : ℝ × ℝ) : ℝ :=
      ∫ ω, ((renewalWalk Δ' (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
        renewalQuantile μ n) ^ (-r') ∂P
    have hhr'_int : IntegrableOn h_r' S volume :=
      integrableOn_prod_Icc_floor_mul n fun k k' ↦
        ∫ ω, ((renewalWalk Δ' (Int.natAbs ((k : ℤ) - k')) ω + 1) / renewalQuantile μ n) ^ (-r') ∂P
    have hpt (p : ℝ × ℝ) : g_n n p ≤ A₀ ^ r + A₀ ^ (r - r') * h_r' p := by
      let kk : ℕ := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
      have hq (q : ℝ) (hq0 : 0 < q) := integrable_rpow_neg_walk_add_one (P := P)
        (measurable_renewalWalk hΔ'_meas kk) (renewalWalk_nonneg hΔ'_nn kk) hbn_pos hq0
      calc g_n n p
          ≤ ∫ ω, (A₀ ^ r + A₀ ^ (r - r') *
              ((renewalWalk Δ' kk ω + 1) / renewalQuantile μ n) ^ (-r')) ∂P :=
            integral_mono (hq r hr0) ((integrable_const _).add ((hq r' hr'0).const_mul _))
              fun ω ↦ rpow_neg_le_add_rpow_neg hr0 hrr' hA_pos
                (div_pos (by linarith [renewalWalk_nonneg hΔ'_nn kk ω]) hbn_pos)
        _ = A₀ ^ r + A₀ ^ (r - r') * h_r' p := by
            rw [integral_add (integrable_const _) ((hq r' hr'0).const_mul _), integral_const,
              probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hhr'_nn : ∀ p : ℝ × ℝ, 0 ≤ h_r' p := fun p ↦ integral_nonneg fun ω ↦
      Real.rpow_nonneg (div_nonneg (add_nonneg (renewalWalk_nonneg hΔ'_nn _ ω) zero_le_one)
        hbn_pos.le) _
    have hstep1 : ∫ p in D_δ, g_n n p ≤
        A₀ ^ r * volume.real D_δ + A₀ ^ (r - r') * ∫ p in S, h_r' p := by
      calc ∫ p in D_δ, g_n n p
          ≤ ∫ p in D_δ, (A₀ ^ r + A₀ ^ (r - r') * h_r' p) :=
            setIntegral_mono_on ((hg_n_int n).mono_set hDδ_sub)
              ((integrableOn_const (hs := hDδ_fin.ne)).add
                ((hhr'_int.mono_set hDδ_sub).const_mul _)) hDδ_m fun p _ ↦ hpt p
        _ = A₀ ^ r * volume.real D_δ + A₀ ^ (r - r') * ∫ p in D_δ, h_r' p := by
            rw [integral_add (integrableOn_const (hs := hDδ_fin.ne))
              ((hhr'_int.mono_set hDδ_sub).const_mul _), setIntegral_const, smul_eq_mul,
              mul_comm (volume.real D_δ), integral_const_mul]
        _ ≤ A₀ ^ r * volume.real D_δ + A₀ ^ (r - r') * ∫ p in S, h_r' p := by
            have hle_S : A₀ ^ (r - r') * ∫ p in D_δ, h_r' p ≤ A₀ ^ (r - r') * ∫ p in S, h_r' p :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hhr'_int (ae_of_all _ hhr'_nn) (Eventually.of_forall hDδ_sub))
                (Real.rpow_nonneg hA_pos.le _)
            linarith [hle_S]
    have h1 : A₀ ^ r * volume.real D_δ ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_left hvol_Dδ (Real.rpow_nonneg hA_pos.le _)).trans <|
        (mul_le_mul_of_nonneg_right (by dsimp [B_A]; linarith [show 0 ≤ K_c * A₀ ^ β by positivity])
          (by positivity)).trans_eq hBA_δ
    have h2 : A₀ ^ (r - r') * ∫ p in S, h_r' p < ε / 6 :=
      (mul_le_mul_of_nonneg_left (((hC₂ n (by omega)).trans (le_max_right 0 C₂)).trans
        (by linarith)) (Real.rpow_nonneg hA_pos.le _)).trans_lt hA_err1
    linarith
  have hDδ_glim : 0 ≤ ∫ p in D_δ, g_lim p ∧ ∫ p in D_δ, g_lim p ≤ ε / 4 := by
    refine ⟨setIntegral_nonneg hDδ_m fun p _ ↦
      mul_nonneg hKc_pos.le (Real.rpow_nonneg (abs_nonneg _) _), ?_⟩
    have hker_β' : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β')) S volume :=
      integrableOn_prod_abs_sub_rpow_neg hβ'1
    have hae_ne : ∀ᵐ p ∂(volume.restrict D_δ), p.1 ≠ p.2 := by
      rw [ae_iff, show {a : ℝ × ℝ | ¬a.1 ≠ a.2} = {p : ℝ × ℝ | p.1 = p.2} by ext; simp,
        Measure.restrict_apply
          (measurableSet_eq_fun continuous_fst.measurable continuous_snd.measurable)]
      exact measure_mono_null inter_subset_left volume_diag_zero
    have hae_le : g_lim ≤ᵐ[volume.restrict D_δ]
        fun p ↦ K_c * A₀ ^ β + A₀ ^ (β - β') * (K_c * |p.1 - p.2| ^ (-β')) :=
      hae_ne.mono fun p hp ↦ by
        have hm := mul_le_mul_of_nonneg_left
          (rpow_neg_le_add_rpow_neg hβ0 hββ' hA_pos (abs_pos.mpr (sub_ne_zero.mpr hp))) hKc_pos.le
        dsimp only [g_lim]; linarith
    have hstep1 : ∫ p in D_δ, g_lim p ≤
        (K_c * A₀ ^ β) * volume.real D_δ + A₀ ^ (β - β') * (K_c * I_β') := by
      calc ∫ p in D_δ, g_lim p
          ≤ ∫ p in D_δ, (K_c * A₀ ^ β + A₀ ^ (β - β') * (K_c * |p.1 - p.2| ^ (-β'))) :=
            integral_mono_ae (hg_lim_int.mono_set hDδ_sub)
              ((integrableOn_const (hs := hDδ_fin.ne)).add
                (((hker_β'.mono_set hDδ_sub).const_mul K_c).const_mul _)) hae_le
        _ = (K_c * A₀ ^ β) * volume.real D_δ +
              A₀ ^ (β - β') * (K_c * ∫ p in D_δ, |p.1 - p.2| ^ (-β')) := by
            rw [integral_add (integrableOn_const (hs := hDδ_fin.ne))
              (((hker_β'.mono_set hDδ_sub).const_mul K_c).const_mul _),
              setIntegral_const, smul_eq_mul, mul_comm (volume.real D_δ),
              integral_const_mul, integral_const_mul]
        _ ≤ (K_c * A₀ ^ β) * volume.real D_δ + A₀ ^ (β - β') * (K_c * I_β') := by
            have hle_S : A₀ ^ (β - β') * (K_c * ∫ p in D_δ, |p.1 - p.2| ^ (-β')) ≤
                A₀ ^ (β - β') * (K_c * I_β') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hker_β'
                  (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                  (Eventually.of_forall hDδ_sub)) hKc_pos.le) (Real.rpow_nonneg hA_pos.le _)
            linarith [hle_S]
    have h1 : (K_c * A₀ ^ β) * volume.real D_δ ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_left hvol_Dδ (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right (by dsimp [B_A]; linarith [show 0 ≤ A₀ ^ r by positivity])
          (by positivity)).trans_eq hBA_δ
    have h2 : A₀ ^ (β - β') * (K_c * I_β') < ε / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith : K_c * I_β' ≤ K_c * I_β' + 1)
        (Real.rpow_nonneg hA_pos.le _)).trans_lt hA_err2
    linarith
  let N_δ : ℕ := max 2 (⌈4 / δ⌉₊ + 1)
  let M_δ : ℝ := (C_pot * (2 / δ) ^ (1 / α + 1)) ^ r * max 0 C₁
  have hSδ_bd : ∀ᶠ n : ℕ in atTop, ∀ᵐ p ∂(volume.restrict S_δ), ‖g_n n p‖ ≤ M_δ := by
    filter_upwards [eventually_ge_atTop N_δ] with n hn
    refine (ae_restrict_iff' hSδ_m).mpr (ae_of_all _ fun p hp ↦ ?_)
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hbn_pos := hht.renewalQuantile_pos hn2
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg
      (div_nonneg (add_nonneg (renewalWalk_nonneg hΔ'_nn _ ω) zero_le_one) hbn_pos.le) _)]
    exact integral_rpow_neg_shifted_le hΔ'_meas hΔ'_nn hht hr0 hC_pot hpot hC₁ hδ_pos hp.1 hp.2 hn2
      (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (le_max_right 2 _).trans hn))
  have hSδ_lim : Tendsto (fun n : ℕ ↦ ∫ p in S_δ, g_n n p) atTop (𝓝 (∫ p in S_δ, g_lim p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_δ)
      (Eventually.of_forall fun n ↦ ((hg_n_int n).mono_set hSδ_sub).aestronglyMeasurable)
      hSδ_bd (integrableOn_const (hs := hSδ_fin.ne)) ?_
    refine (ae_restrict_iff' hSδ_m).mpr (ae_of_all _ fun p hp ↦ ?_)
    have hne : p.1 ≠ p.2 := fun heq ↦ by
      have h0 : |p.1 - p.2| = 0 := by rw [heq, sub_self, abs_zero]
      linarith [hp.2]
    have hpt := tendsto_pointwise_pureKernel_expectation hΔ'_indep hΔ'_meas hΔ'_law hΔ'_nn hht hα1
      hr0 hrα hp.1 hne
    simpa only [g_n, g_lim, K_c, β, neg_div] using hpt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hSδ_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  refine ⟨max N_δ N₁, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans ((le_max_left N_δ N₁).trans hn)
  have hsplit_gn : ∫ p in S, g_n n p = (∫ p in D_δ, g_n n p) + ∫ p in S_δ, g_n n p := by
    rw [← hpart_S.1]
    exact setIntegral_union hpart_S.2 hSδ_m ((hg_n_int n).mono_set hDδ_sub)
      ((hg_n_int n).mono_set hSδ_sub)
  have hsplit_glim : ∫ p in S, g_lim p = (∫ p in D_δ, g_lim p) + ∫ p in S_δ, g_lim p := by
    rw [← hpart_S.1]
    exact setIntegral_union hpart_S.2 hSδ_m (hg_lim_int.mono_set hDδ_sub)
      (hg_lim_int.mono_set hSδ_sub)
  have hmid : |(∫ p in S_δ, g_n n p) - ∫ p in S_δ, g_lim p| < ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_right N_δ N₁).trans hn)
  rw [hW_eq hn2, Real.dist_eq, hsplit_gn, hsplit_glim]
  have htri := abs_add_le ((∫ p in D_δ, g_n n p) - ∫ p in D_δ, g_lim p)
    ((∫ p in S_δ, g_n n p) - ∫ p in S_δ, g_lim p)
  rw [show (∫ p in D_δ, g_n n p) - (∫ p in D_δ, g_lim p) +
      ((∫ p in S_δ, g_n n p) - ∫ p in S_δ, g_lim p) =
      (∫ p in D_δ, g_n n p) + (∫ p in S_δ, g_n n p) -
        ((∫ p in D_δ, g_lim p) + ∫ p in S_δ, g_lim p) by ring] at htri
  have htri2 := abs_sub (∫ p in D_δ, g_n n p) (∫ p in D_δ, g_lim p)
  rw [abs_of_nonneg (hDδ_gn hn2).1, abs_of_nonneg hDδ_glim.1] at htri2
  linarith [(hDδ_gn hn2).2, hDδ_glim.2, hmid]

private lemma tendsto_and_bdd_discCovSlowFactor {σ_X : ℤ → ℝ} {d C_tilde : ℝ}
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde)) :
    Tendsto (discCovSlowFactor σ_X d) atTop (𝓝 C_tilde) ∧
      ∃ B_u ≥ 0, ∀ m : ℕ, |discCovSlowFactor σ_X d m - C_tilde| ≤ B_u := by
  have hshift : Tendsto (fun n : ℕ ↦ σ_X ((n - 1 : ℕ) : ℤ) / ((n - 1 : ℕ) : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde) :=
    (hasymp.comp (tendsto_sub_atTop_nat 1)).congr' (Eventually.of_forall fun _ ↦ rfl)
  have hrat : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ (2 * d - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (2 * d - 1) (Or.inl one_ne_zero)).tendsto.comp h1
  have h_lim : Tendsto (discCovSlowFactor σ_X d) atTop (𝓝 C_tilde) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (σ_X ((n - 1 : ℕ) : ℤ) / ((n - 1 : ℕ) : ℝ) ^ (2 * d - 1)) *
          (1 - (n : ℝ)⁻¹) ^ (2 * d - 1)) atTop (𝓝 C_tilde) := by simpa using hshift.mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have h1n : 0 < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn); linarith
    have heq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (1 - (n : ℝ)⁻¹) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn0.ne']
    simp only [discCovSlowFactor_apply, show n ≠ 0 by omega, ↓reduceIte]
    rw [heq, Real.mul_rpow hn0.le h1n.le]
    have hnp : (n : ℝ) ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have h1np : (1 - (n : ℝ)⁻¹) ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos h1n _).ne'
    have hmul_one : (n : ℝ) ^ (2 * d - 1) * (n : ℝ) ^ (1 - 2 * d) = 1 := by
      rw [← Real.rpow_add hn0, show (2 * d - 1) + (1 - 2 * d) = 0 by ring, Real.rpow_zero]
    field_simp [hnp, h1np]
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos_num : 0 < (((n : ℝ) - 1) / (n : ℝ)) ^ (2 * d - 1) :=
      Real.rpow_pos_of_pos (div_pos (by linarith) hn0) _
    rw [mul_div_cancel_right₀ _ hpos_num.ne', mul_assoc, hmul_one, mul_one]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_lim.eventually (Metric.ball_mem_nhds C_tilde one_pos))
  let B_fin : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
    (fun m ↦ |discCovSlowFactor σ_X d m - C_tilde|)
  let B_u : ℝ := max 1 B_fin
  refine ⟨h_lim, B_u, by positivity, fun m ↦ ?_⟩
  rcases le_or_gt m N₀ with hm | hm
  · exact (Finset.le_sup' (fun j ↦ |discCovSlowFactor σ_X d j - C_tilde|)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right 1 B_fin)
  · rw [← Real.dist_eq]; exact (hN₀ m hm.le).le.trans (le_max_left 1 B_fin)

lemma integrable_scaledRenewalDoubleSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ_X : ℤ → ℝ} (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h)
    {d C_tilde : ℝ} (hd1 : d < 1 / 2)
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    {b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hb : 0 < b n) :
    Integrable (scaledRenewalDoubleSum σ_X τ b d n) P := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  have hint_W := integrable_pureRenewalKernel (P := P) hΔ'_meas hr0 hn hb
  obtain ⟨_, B_u, _, hBu⟩ := tendsto_and_bdd_discCovSlowFactor hasymp
  refine (hint_W.const_mul (B_u + |C_tilde|)).mono'
    (measurable_scaledRenewalDoubleSum σ_X hτ_meas b d n).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, scaledRenewalDoubleSum_eq_unitSquare_integral hσ_symm τ d hn hb ω]
  let g1 (k k' : ℕ) : ℝ :=
    discCovSlowFactor σ_X d (⌊|renewalWalk Δ' k ω - renewalWalk Δ' k' ω|⌋₊ + 1) *
      ((|renewalWalk Δ' k ω - renewalWalk Δ' k' ω| + 1) / b n) ^ (2 * d - 1)
  change |∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g1 ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊| ≤ _
  rw [integral_prod_Icc_floor_mul hn g1, pureRenewalKernel_eq_sum Δ' b r hn ω,
    abs_mul, abs_of_nonneg (by positivity), ← mul_assoc, mul_comm (B_u + |C_tilde|), mul_assoc,
    Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)) (by positivity)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ ↦ ?_)
  dsimp only [g1]
  rw [show 2 * d - 1 = -r by dsimp [r]; ring, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hb.le) _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg (by positivity) hb.le) _)
  linarith [hBu (⌊|renewalWalk Δ' k ω - renewalWalk Δ' k' ω|⌋₊ + 1),
    abs_sub_abs_le_abs_sub (discCovSlowFactor σ_X d
      (⌊|renewalWalk Δ' k ω - renewalWalk Δ' k' ω|⌋₊ + 1)) C_tilde]

lemma tendsto_integral_abs_scaledRenewalDoubleSum_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ_X : ℤ → ℝ} (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h)
    {d C_tilde : ℝ} (hd1 : d < 1 / 2)
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |scaledRenewalDoubleSum σ_X τ (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) d n ω -
        C_tilde * pureRenewalKernel (fun i ω' ↦ (τ (i + 1) ω' : ℝ))
          (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) (1 - 2 * d) n ω| ∂P)
      atTop (𝓝 0) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let μ : Measure ℝ := P.map fun ω ↦ (τ 0 ω : ℝ)
  let b : ℕ → ℝ := renewalQuantile μ
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  obtain ⟨hu_lim, B_u, hBu_nn, hBu⟩ := tendsto_and_bdd_discCovSlowFactor hasymp
  have hW_int_lim := tendsto_integral_pureRenewalKernel hτ_indep hτ_ident hτ_meas hht hα1 hr0 hrα
  let L_W : ℝ := Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹
  have hLW_pos : 0 < L_W :=
    mul_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) _)
      (inv_pos.mpr (nvmNormConst_pos hr0 hrα))
  obtain ⟨N_W, hN_W⟩ :=
    eventually_atTop.mp (hW_int_lim.eventually (Metric.ball_mem_nhds L_W one_pos))
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (4 * (L_W + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨M_lag, hM_lag⟩ := eventually_atTop.mp
    (hu_lim.eventually (Metric.ball_mem_nhds C_tilde hη_pos))
  let M₁ : ℕ := max 1 M_lag
  have hrem_lim : Tendsto
      (fun n : ℕ ↦ ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hht.tendsto_renewalQuantile_rpow_div_nat_zero hr0 hrα).const_mul
        (((2 * M₁ + 1 : ℕ) : ℝ) * B_u)
  obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp
    (hrem_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨max 2 (max N_W N_r), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hbn_pos : 0 < b n := hht.renewalQuantile_pos hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpt_bd (ω : Ω) :
      |scaledRenewalDoubleSum σ_X τ b d n ω - C_tilde * pureRenewalKernel Δ' b r n ω| ≤
        η * pureRenewalKernel Δ' b r n ω +
          ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ)) := by
    let m_lag (k k' : ℕ) : ℕ :=
      Int.natAbs ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))
    have hm_real (k k' : ℕ) : (m_lag k k' : ℝ) = |renewalWalk Δ' k ω - renewalWalk Δ' k' ω| :=
      natAbs_shiftedRenewalTime_sub_eq τ k k' ω
    have hX_sum : scaledRenewalDoubleSum σ_X τ b d n ω =
        ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          discCovSlowFactor σ_X d (m_lag k k' + 1) * (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) := by
      rw [scaledRenewalDoubleSum_eq_unitSquare_integral hσ_symm τ d (by omega) hbn_pos ω]
      let g1 (k k' : ℕ) : ℝ :=
        discCovSlowFactor σ_X d (⌊|renewalWalk Δ' k ω - renewalWalk Δ' k' ω|⌋₊ + 1) *
          ((|renewalWalk Δ' k ω - renewalWalk Δ' k' ω| + 1) / b n) ^ (2 * d - 1)
      change ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g1 ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊ = _
      rw [integral_prod_Icc_floor_mul (by omega) g1]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
      dsimp only [g1]
      rw [← hm_real k k', Nat.floor_natCast, show 2 * d - 1 = -r by dsimp [r]; ring]
    have hW_sum : pureRenewalKernel Δ' b r n ω =
        ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) := by
      rw [pureRenewalKernel_eq_sum Δ' b r (by omega) ω]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← hm_real k k']
    have hdiff_sum : scaledRenewalDoubleSum σ_X τ b d n ω -
          C_tilde * pureRenewalKernel Δ' b r n ω =
        ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          (discCovSlowFactor σ_X d (m_lag k k' + 1) - C_tilde) *
            (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) := by
      rw [hX_sum, hW_sum, mul_left_comm C_tilde, ← mul_sub]
      congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_; ring
    rw [hdiff_sum, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hn_pos))]
    have htri1 : |∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          (discCovSlowFactor σ_X d (m_lag k k' + 1) - C_tilde) *
            (((m_lag k k' : ℝ) + 1) / b n) ^ (-r)| ≤
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          |discCovSlowFactor σ_X d (m_lag k k' + 1) - C_tilde| *
            (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ ↦ by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hbn_pos.le) _)]))
    have hterm_bd (k k' : ℕ) :
        |discCovSlowFactor σ_X d (m_lag k k' + 1) - C_tilde| *
            (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) ≤
          η * (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) +
            if Int.natAbs ((k : ℤ) - k') < M₁ then B_u * b n ^ r else 0 := by
      by_cases hlt : Int.natAbs ((k : ℤ) - k') < M₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        have hrpow_le : (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) ≤ b n ^ r := by
          have hm_nn : (0 : ℝ) ≤ m_lag k k' := Nat.cast_nonneg _
          have hge : 1 / b n ≤ ((m_lag k k' : ℝ) + 1) / b n :=
            div_le_div_of_nonneg_right (by linarith) hbn_pos.le
          calc (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) ≤ (1 / b n) ^ (-r) :=
                Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbn_pos) hge (neg_nonpos.mpr hr0.le)
            _ = b n ^ r := by
                rw [one_div, Real.inv_rpow hbn_pos.le, ← Real.rpow_neg hbn_pos.le, neg_neg]
        linarith [mul_le_mul (hBu (m_lag k k' + 1)) hrpow_le
          (Real.rpow_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg (m_lag k k')) zero_le_one)
            hbn_pos.le) _) hBu_nn,
          mul_nonneg hη_pos.le (Real.rpow_nonneg (div_nonneg
            (add_nonneg (Nat.cast_nonneg (m_lag k k')) zero_le_one) hbn_pos.le) (-r))]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, add_zero]; push Not at hlt
        have hlag_ge : Int.natAbs ((k : ℤ) - k') ≤ m_lag k k' := by
          have hgap {u v : ℕ} (huv : u ≤ v) :
              v - u ≤ linearRenewalTime τ (v + 1) ω - linearRenewalTime τ (u + 1) ω := by
            rw [linearRenewalTime_sub_eq_sum τ (Nat.succ_le_succ huv) ω]
            simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico (u + 1) (v + 1))
              (f := fun _ ↦ 1) (g := fun i ↦ τ i ω) fun i _ ↦ hτ_pos i ω
          rcases le_total k' k with hkk | hkk
          · have hmono := linearRenewalTime_mono τ (Nat.succ_le_succ hkk) ω
            have hnat : m_lag k k' =
                linearRenewalTime τ (k + 1) ω - linearRenewalTime τ (k' + 1) ω := by
              dsimp only [m_lag]; rw [← Int.ofNat_sub hmono, Int.natAbs_natCast]
            rw [hnat]; exact (show Int.natAbs ((k : ℤ) - k') = k - k' by omega).symm ▸ hgap hkk
          · have hmono := linearRenewalTime_mono τ (Nat.succ_le_succ hkk) ω
            have hnat : m_lag k k' =
                linearRenewalTime τ (k' + 1) ω - linearRenewalTime τ (k + 1) ω := by
              dsimp only [m_lag]
              rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub hmono, Int.natAbs_natCast]
            rw [hnat]; exact (show Int.natAbs ((k : ℤ) - k') = k' - k by omega).symm ▸ hgap hkk
        have hu_lt := hM_lag (m_lag k k' + 1)
          ((le_max_right 1 M_lag).trans (hlt.trans (hlag_ge.trans (Nat.le_succ _))))
        rw [Real.dist_eq] at hu_lt
        exact mul_le_mul_of_nonneg_right hu_lt.le
          (Real.rpow_nonneg (div_nonneg (by positivity) hbn_pos.le) _)
    have hcard_row (k : ℕ) :
        ∑ k' ∈ Finset.range n,
            (if Int.natAbs ((k : ℤ) - k') < M₁ then B_u * b n ^ r else 0) ≤
          ((2 * M₁ + 1 : ℕ) : ℝ) * (B_u * b n ^ r) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hBu_nn (Real.rpow_nonneg hbn_pos.le _))
      have hsub_Ico : (Finset.range n).filter (fun k' : ℕ ↦ Int.natAbs ((k : ℤ) - k') < M₁) ⊆
          Finset.Ico (k - M₁) (k + M₁ + 1) := fun k' hk' ↦ by
        rw [Finset.mem_filter] at hk'; rw [Finset.mem_Ico]; omega
      exact_mod_cast (Finset.card_le_card hsub_Ico).trans
        (by rw [Nat.card_Ico]; omega : (Finset.Ico (k - M₁) (k + M₁ + 1)).card ≤ 2 * M₁ + 1)
    have hsum_rows :
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
            (if Int.natAbs ((k : ℤ) - k') < M₁ then B_u * b n ^ r else 0) ≤
          (n : ℝ) * (((2 * M₁ + 1 : ℕ) : ℝ) * (B_u * b n ^ r)) := by
      have h1 := Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ hcard_row k
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hlast : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (((2 * M₁ + 1 : ℕ) : ℝ) * (B_u * b n ^ r))) =
        ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    calc ((n : ℝ) ^ 2)⁻¹ * |∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
            (discCovSlowFactor σ_X d (m_lag k k' + 1) - C_tilde) *
              (((m_lag k k' : ℝ) + 1) / b n) ^ (-r)|
        ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
            (η * (((m_lag k k' : ℝ) + 1) / b n) ^ (-r) +
              if Int.natAbs ((k : ℤ) - k') < M₁ then B_u * b n ^ r else 0) :=
          mul_le_mul_of_nonneg_left
            (htri1.trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦ hterm_bd k k'))
            (by positivity)
      _ = η * pureRenewalKernel Δ' b r n ω +
            ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
              (if Int.natAbs ((k : ℤ) - k') < M₁ then B_u * b n ^ r else 0) := by
          simp_rw [Finset.sum_add_distrib]
          rw [mul_add, hW_sum, mul_left_comm η]
          congr 2; simp_rw [Finset.mul_sum]
      _ ≤ η * pureRenewalKernel Δ' b r n ω +
            ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (((2 * M₁ + 1 : ℕ) : ℝ) * (B_u * b n ^ r))) := by
          linarith [mul_le_mul_of_nonneg_left hsum_rows (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
      _ = η * pureRenewalKernel Δ' b r n ω +
            ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ)) := by rw [hlast]
  have hint_X :=
    integrable_scaledRenewalDoubleSum (P := P) hσ_symm hd1 hasymp hτ_meas (by omega) hbn_pos
  have hint_W := integrable_pureRenewalKernel (P := P) hΔ'_meas hr0 (by omega) hbn_pos
  have hint_le : ∫ ω,
        |scaledRenewalDoubleSum σ_X τ b d n ω - C_tilde * pureRenewalKernel Δ' b r n ω| ∂P ≤
      η * (∫ ω, pureRenewalKernel Δ' b r n ω ∂P) +
        ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ)) := by
    calc ∫ ω, |scaledRenewalDoubleSum σ_X τ b d n ω - C_tilde * pureRenewalKernel Δ' b r n ω| ∂P
        ≤ ∫ ω, (η * pureRenewalKernel Δ' b r n ω +
            ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ))) ∂P :=
          integral_mono (hint_X.sub (hint_W.const_mul C_tilde)).abs
            ((hint_W.const_mul η).add (integrable_const _)) hpt_bd
      _ = η * (∫ ω, pureRenewalKernel Δ' b r n ω ∂P) +
            ((2 * M₁ + 1 : ℕ) : ℝ) * B_u * (b n ^ r / (n : ℝ)) := by
          rw [integral_add (hint_W.const_mul η) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hW_lt : ∫ ω, pureRenewalKernel Δ' b r n ω ∂P < L_W + 1 := by
    have hb_W := hN_W n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rw [Real.dist_eq, abs_lt] at hb_W; linarith
  have h1 : η * (∫ ω, pureRenewalKernel Δ' b r n ω ∂P) < ε / 4 := by
    have hm := mul_lt_mul_of_pos_left hW_lt hη_pos
    have heq : η * (L_W + 1) = ε / 4 := by dsimp [η]; field_simp [(by positivity : L_W + 1 ≠ 0)]
    linarith
  have h2 := hN_r n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact (hint_le.trans_lt (by linarith [h1, h2])).trans_eq rfl

/-- **Expectation convergence in the intermediate heavy-tail regime** (`subsampling.tex:704-714`):
for $0 < d < 1 / 2$ and $1 - 2d < \alpha < 1$, the expectation of `scaledRenewalDoubleSum`
converges to $\tilde{C}_d \Gamma(1 - \alpha)^{(2d - 1) / \alpha} C_{\alpha, 1 - 2d}^{-1}$. -/
theorem tendsto_integral_scaledRenewalDoubleSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ_X : ℤ → ℝ} (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h)
    {d C_tilde : ℝ} (_hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, scaledRenewalDoubleSum σ_X τ (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) d n ω ∂P)
      atTop (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (nvmNormConst α (1 - 2 * d))⁻¹)) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let b : ℕ → ℝ := renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  have hL1 := tendsto_integral_abs_scaledRenewalDoubleSum_sub hσ_symm hd1 hasymp hτ_pos hτ_indep
    hτ_ident hτ_meas hht hrα hα1
  have hW_lim := (tendsto_integral_pureRenewalKernel hτ_indep hτ_ident hτ_meas hht hα1 hr0
    hrα).const_mul C_tilde
  rw [show C_tilde * (Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹) =
      C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) * (nvmNormConst α (1 - 2 * d))⁻¹ by
    dsimp [r]; rw [show -(1 - 2 * d) / α = (2 * d - 1) / α by ring, mul_assoc]] at hW_lim
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (∫ ω, scaledRenewalDoubleSum σ_X τ b d n ω ∂P) -
        C_tilde * ∫ ω, pureRenewalKernel Δ' b r n ω ∂P) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hbn_pos := hht.renewalQuantile_pos hn2
    have hint_W := integrable_pureRenewalKernel (P := P) hΔ'_meas hr0 (by omega) hbn_pos
    have hint_X := integrable_scaledRenewalDoubleSum (P := P) hσ_symm hd1 hasymp hτ_meas
      (by omega) hbn_pos
    rw [sub_zero, Real.norm_eq_abs, ← integral_const_mul,
      ← integral_sub hint_X (hint_W.const_mul _)]
    exact abs_integral_le_integral_abs
  simpa only [b, Δ', r, zero_add, sub_add_cancel] using hdiff_zero.add hW_lim

end ExpectationConvergence

end Papers.arxiv_2409_09498

end
