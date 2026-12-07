module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09586.Defs

import Papers.arxiv_2408_09586.FractionalCostHelpers
import Papers.arxiv_2408_09586.FractionalHsLp
import Papers.arxiv_2408_09586.StateExistence

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fractional `H^s(Ω)` Coercivity of Admissible Pairs (`arXiv:2408.09586v2`)

Internal coercivity helper supporting Corollary 4.3 (`exists_minimizer_fractionalKernel` in
`Papers/arxiv_2408_09586/Existence.lean`): shows that any sequence
`(u_k, g_k) ∈ NonlocalAdmissiblePairs` with uniformly bounded `[u_k]_{H^s(Ω)}` is bounded in
`XZeroSpace Ω (fractionalKernel n s)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

section FractionalCoercivity

variable {n : ℕ}

lemma hsSeminorm_smul_eq (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    hsSeminorm Ω s (c • f) = |c| * hsSeminorm Ω s f := by
  have hcf : (c • f) ∈ HsSpace Ω s := (HsSpace Ω s).smul_mem c hf
  have heq : hsDomainLp hn s hcf = c • hsDomainLp hn s hf := Lp.ext (by
    filter_upwards [coeFn_hsDomainLp hn s hcf, coeFn_hsDomainLp hn s hf,
      Lp.coeFn_smul c (hsDomainLp hn s hf)] with z h1 h2 h3
    rw [h3, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [← norm_hsDomainLp hn s hcf, ← norm_hsDomainLp hn s hf, heq, norm_smul, Real.norm_eq_abs]

lemma hs_bounded_of_hsSeminorm_bounded
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hK : IsAdmissibleKernel n s (fractionalKernel n s))
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {p_seq : ℕ → XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s) ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hp_mem : ∀ k, p_seq k ∈
      NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C)
    {M₀ : ℝ} (hM₀ : ∀ k, hsSeminorm (Ω : Set (EuclideanSpace ℝ (Fin n))) s
      ((p_seq k).1.val : _ → ℝ) ≤ M₀) :
    ∃ R_u : ℝ, ∀ k : ℕ, ‖(p_seq k).1‖ ≤ R_u := by
  let E := EuclideanSpace ℝ (Fin n)
  let μm := volume.restrict (Ω : Set E)
  have hn0 : 0 < n := by omega
  by_cases hΩ_ne : (Ω : Set E).Nonempty
  · by_contra h_unbdd; push Not at h_unbdd
    have h_l2_unbdd : ∀ R₂ : ℝ, ∃ k : ℕ,
        R₂ < (eLpNorm ((p_seq k).1.val : _ → ℝ) 2 μm).toReal := fun R₂ ↦ by
      by_contra hle; push Not at hle
      obtain ⟨R_u, hRu⟩ := hs_bounded_of_l2_and_hsSeminorm_bounded hn hs0 hs1 hΩ hp_mem hle hM₀
      obtain ⟨k, hk⟩ := h_unbdd R_u; linarith [hRu k]
    choose ψ hψ using fun k : ℕ ↦ h_l2_unbdd (max (k : ℝ) 1)
    let u_seq : ℕ → XZeroSpace (Ω : Set E) (fractionalKernel n s) := fun k ↦ (p_seq (ψ k)).1
    let g_seq : ℕ → E → ℝ → ℝ := fun k ↦ (p_seq (ψ k)).2
    let t_seq : ℕ → ℝ := fun k ↦ (eLpNorm ((u_seq k).val : _ → ℝ) 2 μm).toReal
    let w_seq : ℕ → E → ℝ := fun k ↦ (t_seq k)⁻¹ • ((u_seq k).val : _ → ℝ)
    have ht_pos : ∀ k, 1 ≤ t_seq k := fun k ↦ (le_max_right (k : ℝ) 1).trans (hψ k).le
    have ht_lim : Tendsto t_seq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (le_max_left (k : ℝ) 1).trans (hψ k).le)
        tendsto_natCast_atTop_atTop
    have hu_hs : ∀ k, ((u_seq k).val : _ → ℝ) ∈ HsSpace (Ω : Set E) s := fun k ↦
      ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set E)).choose_spec.2
        (u_seq k).val (XZeroSpace.memXSpace_val hn0 hK (u_seq k))).1
    have hw_hs : ∀ k, w_seq k ∈ HsSpace (Ω : Set E) s := fun k ↦
      (HsSpace (Ω : Set E) s).smul_mem (t_seq k)⁻¹ (hu_hs k)
    have ht_l2 : ∀ k, eLpNorm (w_seq k) 2 μm = 1 := fun k ↦ by
      have ht0 : 0 < t_seq k := by linarith [ht_pos k]
      have hne_top : eLpNorm ((u_seq k).val : _ → ℝ) 2 μm ≠ ⊤ :=
        ((Lp.memLp (u_seq k).val).restrict (Ω : Set E)).eLpNorm_lt_top.ne
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr ht0.le),
        ← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_inv_of_pos ht0]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top
    have hw_semi : ∀ k, hsSeminorm (Ω : Set E) s (w_seq k) ≤ max M₀ 0 / t_seq k := fun k ↦ by
      have ht0 : 0 < t_seq k := by linarith [ht_pos k]
      rw [hsSeminorm_smul_eq hn0 s _ (hu_hs k), abs_of_pos (inv_pos.mpr ht0), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((hM₀ (ψ k)).trans (le_max_left M₀ 0)) ht0.le
    have hw_norm : ∀ k, hsNorm (Ω : Set E) s (w_seq k) ≤ 1 + max M₀ 0 := fun k ↦ by
      rw [hsNorm_def, ht_l2 k, ENNReal.toReal_one]
      have h1 : max M₀ 0 / t_seq k ≤ max M₀ 0 := div_le_self (le_max_right M₀ 0) (ht_pos k)
      linarith [hw_semi k]
    have hs2 : 2 * s < (n : ℝ) := by have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; linarith
    have hq2_mem : (2 : ℝ) ∈ Set.Ico 1 (sobolevCritFrac n s) := by
      refine ⟨by norm_num, ?_⟩
      rw [sobolevCritFrac_def, lt_div_iff₀ (by linarith)]
      have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; nlinarith
    obtain ⟨w_lim, φ, hφ_mono, hw_conv⟩ :=
      hsSpace_compactEmbedding_lp hn0 hs0 hs1 hs2 hΩ hw_hs hw_norm hq2_mem
    have hw_conv' : Tendsto (fun j ↦ eLpNorm (w_seq (φ j) - w_lim) 2 μm) atTop (𝓝 0) := by
      simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using hw_conv
    have hw_meas : TendstoInMeasure μm (fun j ↦ w_seq (φ j)) atTop w_lim :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hw_conv'
    obtain ⟨φ₂, hφ₂_mono, hw_ae⟩ := hw_meas.exists_seq_tendsto_ae
    have hw_aem : AEMeasurable w_lim μm := aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m ↦
        ((Lp.stronglyMeasurable (u_seq (φ (φ₂ m))).val).measurable.const_smul _).aemeasurable)
      hw_ae
    let w_lim' : E → ℝ := hw_aem.mk w_lim
    have hw_lim'_meas : Measurable w_lim' := hw_aem.measurable_mk
    have hw_lim'_ae : w_lim =ᵐ[μm] w_lim' := hw_aem.ae_eq_mk
    let μ₂ : Measure (E × E) := μm.prod μm
    have hfin : IsFiniteMeasure μm :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
    let Φ : ℕ → E × E → ℝ≥0∞ := fun m z ↦
      ‖w_seq (φ (φ₂ m)) z.1 - w_seq (φ (φ₂ m)) z.2‖ₑ ^ (2 : ℝ) /
        ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s)
    have hΦ_meas : ∀ m, Measurable (Φ m) := fun m ↦
      (((((Lp.stronglyMeasurable (u_seq (φ (φ₂ m))).val).measurable.const_smul _).comp
        measurable_fst).sub (((Lp.stronglyMeasurable _).measurable.const_smul _).comp
        measurable_snd)).eNorm.pow_const 2).div
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const ((n : ℝ) + 2 * s))
    have h_fatou : ∫⁻ z, liminf (fun m ↦ Φ m z) atTop ∂μ₂ ≤
        liminf (fun m ↦ ∫⁻ z, Φ m z ∂μ₂) atTop :=
      lintegral_liminf_le' (fun m ↦ (hΦ_meas m).aemeasurable)
    have h_rhs_le : ∀ m, ∫⁻ z, Φ m z ∂μ₂ ≤
        ENNReal.ofReal ((max M₀ 0 / t_seq (φ (φ₂ m))) ^ 2) := fun m ↦ by
      rw [lintegral_prod _ (hΦ_meas m).aemeasurable]
      have hg_eq : ∫⁻ x, ∫⁻ y, Φ m (x, y) ∂μm ∂μm =
          TauCeti.gagliardoEnergy 2 s (Ω : Set E) (w_seq (φ (φ₂ m))) := by
        rw [TauCeti.gagliardoEnergy_def, finrank_euclideanSpace_fin]
      rw [hg_eq]
      have hne_top : TauCeti.gagliardoEnergy 2 s (Ω : Set E) (w_seq (φ (φ₂ m))) ≠ ⊤ :=
        ((TauCeti.memWsp_def 2 s (Ω : Set E) _).mp (mem_hsSpace_iff.mp (hw_hs (φ (φ₂ m))))).2
      have h_sq_eq : TauCeti.gagliardoEnergy 2 s (Ω : Set E) (w_seq (φ (φ₂ m))) =
          ENNReal.ofReal (hsSeminorm (Ω : Set E) s (w_seq (φ (φ₂ m))) ^ 2) := by
        rw [hsSeminorm_def, TauCeti.gagliardoSeminorm_def, ← Real.rpow_natCast,
          ← Real.rpow_mul ENNReal.toReal_nonneg,
          show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num,
          Real.rpow_one, ENNReal.ofReal_toReal hne_top]
      rw [h_sq_eq]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ (hw_semi _) 2)
      rw [hsSeminorm_def]; exact TauCeti.gagliardoSeminorm_nonneg 2 s _ _
    have h_rhs_lim : Tendsto (fun m ↦ ENNReal.ofReal ((max M₀ 0 / t_seq (φ (φ₂ m))) ^ 2))
        atTop (𝓝 0) := by
      have ht_sub : Tendsto (fun m ↦ t_seq (φ (φ₂ m))) atTop atTop :=
        ht_lim.comp (hφ_mono.comp hφ₂_mono).tendsto_atTop
      simpa [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (((tendsto_const_nhds.div_atTop ht_sub).pow 2))
    have h_lim_zero : Tendsto (fun m ↦ ∫⁻ z, Φ m z ∂μ₂) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
        (fun _ ↦ by positivity) h_rhs_le
    have h_liminf_eq0 : ∫⁻ z, liminf (fun m ↦ Φ m z) atTop ∂μ₂ = 0 :=
      le_antisymm (h_fatou.trans_eq h_lim_zero.liminf_eq) (by positivity)
    have h_diag : ∀ᵐ z ∂μ₂, z.1 ≠ z.2 := by
      dsimp only [μ₂, μm]; rw [Measure.prod_restrict]
      exact ae_restrict_of_ae (ae_fst_ne_snd_hs hn0)
    have h_lim_pt : ∀ᵐ z ∂μ₂, liminf (fun m ↦ Φ m z) atTop =
        ‖w_lim' z.1 - w_lim' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s) := by
      filter_upwards [h_diag, Measure.quasiMeasurePreserving_fst.ae hw_ae,
        Measure.quasiMeasurePreserving_snd.ae hw_ae,
        Measure.quasiMeasurePreserving_fst.ae hw_lim'_ae,
        Measure.quasiMeasurePreserving_snd.ae hw_lim'_ae] with z hne hz1 hz2 h1' h2'
      rw [h1'] at hz1; rw [h2'] at hz2
      have hnum : Tendsto (fun m ↦ ‖w_seq (φ (φ₂ m)) z.1 - w_seq (φ (φ₂ m)) z.2‖ₑ ^ (2 : ℝ))
          atTop (𝓝 (‖w_lim' z.1 - w_lim' z.2‖ₑ ^ (2 : ℝ))) := by
        have hbase : Tendsto (fun m ↦ ‖w_seq (φ (φ₂ m)) z.1 - w_seq (φ (φ₂ m)) z.2‖ₑ)
            atTop (𝓝 ‖w_lim' z.1 - w_lim' z.2‖ₑ) :=
          continuous_eNorm.continuousAt.tendsto.comp (hz1.sub hz2)
        simp_rw [ENNReal.rpow_two, sq]
        exact ENNReal.Tendsto.mul hbase (Or.inr eNorm_lt_top.ne) hbase (Or.inr eNorm_lt_top.ne)
      have hD_ne0 : ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s) ≠ 0 :=
        (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hne)) eNorm_lt_top.ne).ne'
      have h_tend : Tendsto (fun m ↦ Φ m z) atTop
          (𝓝 (‖w_lim' z.1 - w_lim' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s))) := by
        dsimp only [Φ]
        simp_rw [div_eq_mul_inv]
        exact ENNReal.Tendsto.mul_const hnum (Or.inr (ENNReal.inv_ne_top.mpr hD_ne0))
      exact h_tend.liminf_eq
    have h_quot_zero : ∫⁻ z,
        ‖w_lim' z.1 - w_lim' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s) ∂μ₂ = 0 := by
      rwa [← lintegral_congr_ae h_lim_pt]
    have h_quot_meas : Measurable (fun z : E × E ↦
        ‖w_lim' z.1 - w_lim' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s)) :=
      (((hw_lim'_meas.comp measurable_fst).sub
        (hw_lim'_meas.comp measurable_snd)).eNorm.pow_const 2).div
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const ((n : ℝ) + 2 * s))
    have h_ae_eq : ∀ᵐ z ∂μ₂, w_lim' z.1 = w_lim' z.2 := by
      filter_upwards [(lintegral_eq_zero_iff h_quot_meas).mp h_quot_zero, h_diag] with z hz hne
      have hD_ne_top : ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_lt_top.ne
      dsimp only [Pi.zero_apply] at hz
      rw [ENNReal.div_eq_zero_iff] at hz
      rcases hz with hz | htop
      · rw [ENNReal.rpow_two, pow_eq_zero_iff (by norm_num), eNorm_eq_zero, sub_eq_zero] at hz
        exact hz
      · exact absurd htop hD_ne_top
    have hm_pos : μm Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]; exact (Ω.isOpen.measure_pos volume hΩ_ne).ne'
    have : NeZero μm := ⟨fun h0 ↦ hm_pos (by simp [h0])⟩
    obtain ⟨y₀, hy₀⟩ := (Measure.ae_ae_of_ae_prod h_ae_eq).exists
    let c_lim : ℝ := w_lim' y₀
    have hw_const_ae : w_lim =ᵐ[μm] fun _ ↦ c_lim :=
      hw_lim'_ae.trans (hy₀.mono fun _ h ↦ h.symm)
    have hw_l2_const : Tendsto (fun j ↦ eLpNorm ((fun x ↦ (t_seq (φ j))⁻¹ * (u_seq (φ j)).val x) -
        fun _ ↦ c_lim) 2 μm) atTop (𝓝 0) := by
      refine hw_conv'.congr fun j ↦ eLpNorm_congr_ae ?_
      filter_upwards [hw_const_ae] with x hx
      simp [w_seq, hx]
    have hc_ne : c_lim ≠ 0 := by
      intro hc0
      have h1 : Tendsto (fun j ↦ eLpNorm (w_seq (φ j)) 2 μm) atTop (𝓝 0) := by
        refine hw_l2_const.congr fun j ↦ congrArg (eLpNorm · 2 μm) (funext fun x ↦ ?_)
        simp [w_seq, hc0]
      have h01 : (1 : ℝ≥0∞) = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun j ↦ (ht_l2 (φ j)).symm) h1
      exact one_ne_zero h01
    have hcore0 := (hp_mem 0).1.2.2.2.1
    have hqs : q < sobolevCritFrac n s := (hp_mem 0).1.1
    have hω₀ : 0 < ω₀ := (hp_mem 0).1.2.1
    have hc₀ : 0 < c₀ := (hp_mem 0).1.2.2.1
    obtain ⟨ha₁, ha₂, hμ, _, hq2, _, _, _, _, _⟩ := hcore0
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hcont' : ∀ j, ContinuousOn (fun p : E × ℝ ↦ -(g_seq (φ j) p.1 (-p.2)))
          ((Ω : Set E) ×ˢ Set.univ) := fun j ↦
        ((hp_mem (ψ (φ j))).1.2.2.2.1.2.2.2.2.2.2.1.comp
          (continuousOn_fst.prodMk continuousOn_snd.neg)
          (fun p (hp : p ∈ (Ω : Set E) ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩)).neg
      have hgrowth' : ∀ j, ∀ x ∈ (Ω : Set E), ∀ t : ℝ,
          |-(g_seq (φ j) x (-t))| ≤ a₁ + a₂ * |t| ^ (q - 1) := fun j x hx t ↦ by
        rw [abs_neg]; simpa [abs_neg] using
          (hp_mem (ψ (φ j))).1.2.2.2.1.2.2.2.2.2.2.2.2.1 x hx (-t)
      have har' : ∀ j, ∀ x ∈ (Ω : Set E), ∀ t : ℝ, ω₀ ≤ |t| →
          c₀ ≤ μ * antiderivG (fun x t ↦ -(g_seq (φ j) x (-t))) x t ∧
            μ * antiderivG (fun x t ↦ -(g_seq (φ j) x (-t))) x t ≤
              t * -(g_seq (φ j) x (-t)) := fun j x hx t ht ↦ by
        have h_anti : antiderivG (fun x t ↦ -(g_seq (φ j) x (-t))) x t =
            antiderivG (g_seq (φ j)) x (-t) := by
          simp only [antiderivG_def, intervalIntegral.integral_neg,
            intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm 0 (-t)]
          ring
        rw [h_anti, show t * -(g_seq (φ j) x (-t)) = (-t) * g_seq (φ j) x (-t) by ring]
        exact (hp_mem (ψ (φ j))).1.2.2.2.2.2 x hx (-t) (by rwa [abs_neg])
      have hweak' : ∀ j (v : XZeroSpace (Ω : Set E) (fractionalKernel n s)),
          nonlocalEnergyFrechet (fun x t ↦ -(g_seq (φ j) x (-t))) (-(u_seq (φ j))) v = 0 := by
        intro j v
        have h0 := (hp_mem (ψ (φ j))).2 v
        rw [nonlocalEnergyFrechet_def] at h0 ⊢
        have hint_eq :
            ∫ x in (Ω : Set E), -(g_seq (φ j) x (-((-(u_seq (φ j))).val x))) * v.val x =
            -∫ x in (Ω : Set E), g_seq (φ j) x ((u_seq (φ j)).val x) * v.val x := by
          rw [← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (u_seq (φ j)).val)] with x hx
          have hx' : (-(u_seq (φ j))).val x = -(u_seq (φ j)).val x := hx
          rw [hx', neg_neg]; ring
        rw [inner_neg_left, hint_eq]
        linarith
      have hhs_bd' : ∀ j,
          hsSeminorm (Ω : Set E) s ((-(u_seq (φ j))).val : _ → ℝ) ≤ max M₀ 0 := fun j ↦ by
        have hsm : hsSeminorm (Ω : Set E) s ((-(u_seq (φ j))).val : _ → ℝ) =
            hsSeminorm (Ω : Set E) s ((u_seq (φ j)).val : _ → ℝ) := by
          have hneg_hs := ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set E)).choose_spec.2
            (-(u_seq (φ j))).val (XZeroSpace.memXSpace_val hn0 hK (-(u_seq (φ j))))).1
          have heq : hsDomainLp hn0 s hneg_hs = -hsDomainLp hn0 s (hu_hs (φ j)) :=
            Lp.ext (by
              filter_upwards [coeFn_hsDomainLp hn0 s hneg_hs,
                coeFn_hsDomainLp hn0 s (hu_hs (φ j)),
                Lp.coeFn_neg (hsDomainLp hn0 s (hu_hs (φ j))),
                ae_restrict_of_ae
                  (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_neg (u_seq (φ j)).val)),
                ae_restrict_of_ae
                  (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_neg (u_seq (φ j)).val))]
                with z h1 h2 h3 hz1 hz2
              rw [h3, Pi.neg_apply, h1, h2]
              have hz1' : (-(u_seq (φ j))).val z.1 = -(u_seq (φ j)).val z.1 := hz1
              have hz2' : (-(u_seq (φ j))).val z.2 = -(u_seq (φ j)).val z.2 := hz2
              rw [hz1', hz2']; ring)
          rw [← norm_hsDomainLp hn0 s hneg_hs, ← norm_hsDomainLp hn0 s (hu_hs (φ j)),
            heq, norm_neg]
        exact hsm ▸ (hM₀ (ψ (φ j))).trans (le_max_left M₀ 0)
      have ht_l2' : ∀ j,
          eLpNorm ((t_seq (φ j))⁻¹ • ((-(u_seq (φ j))).val : _ → ℝ)) 2 μm = 1 := fun j ↦ by
        have heq : ((t_seq (φ j))⁻¹ • ((-(u_seq (φ j))).val : _ → ℝ)) =ᵐ[μm]
            -(w_seq (φ j)) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (u_seq (φ j)).val)] with x hx
          have hx' : ((-(u_seq (φ j))).val : E → ℝ) x = -((u_seq (φ j)).val : E → ℝ) x := hx
          simp only [w_seq, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hx']; ring
        rw [eLpNorm_congr_ae heq, eLpNorm_neg]
        exact ht_l2 (φ j)
      have hw_l2' : Tendsto (fun j ↦
          eLpNorm ((fun x ↦ (t_seq (φ j))⁻¹ * (-(u_seq (φ j))).val x) - fun _ ↦ -c_lim) 2 μm)
          atTop (𝓝 0) := by
        refine hw_l2_const.congr fun j ↦ ?_
        rw [← eLpNorm_neg]
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (u_seq (φ j)).val)] with x hx
        have hx' : ((-(u_seq (φ j))).val : E → ℝ) x = -((u_seq (φ j)).val : E → ℝ) x := hx
        simp only [Pi.neg_apply, Pi.sub_apply, hx']; ring
      exact absurd_of_pos_const_limit hn hs0 hs1 hΩ hΩ_ne ha₁ ha₂ hμ hq2 hqs hω₀ hc₀
        hcont' hgrowth' har' hweak' hhs_bd' (fun j ↦ ht_pos (φ j))
        (ht_lim.comp hφ_mono.tendsto_atTop) ht_l2' (neg_pos.mpr hc_neg) hw_l2'
    · exact absurd_of_pos_const_limit hn hs0 hs1 hΩ hΩ_ne ha₁ ha₂ hμ hq2 hqs hω₀ hc₀
        (fun j ↦ (hp_mem (ψ (φ j))).1.2.2.2.1.2.2.2.2.2.2.1)
        (fun j ↦ (hp_mem (ψ (φ j))).1.2.2.2.1.2.2.2.2.2.2.2.2.1)
        (fun j ↦ (hp_mem (ψ (φ j))).1.2.2.2.2.2)
        (fun j v ↦ (hp_mem (ψ (φ j))).2 v)
        (fun j ↦ (hM₀ (ψ (φ j))).trans (le_max_left M₀ 0))
        (fun j ↦ ht_pos (φ j)) (ht_lim.comp hφ_mono.tendsto_atTop) (fun j ↦ ht_l2 (φ j))
        hc_pos hw_l2_const
  · have hΩ_empty : (Ω : Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
    have hμ0 : μm = 0 := Measure.restrict_eq_zero.mpr (by rw [hΩ_empty, measure_empty])
    have hR₂ : ∀ k, (eLpNorm ((p_seq k).1.val : _ → ℝ) 2 μm).toReal ≤ 0 := fun k ↦ by
      rw [hμ0]; simp
    exact hs_bounded_of_l2_and_hsSeminorm_bounded hn hs0 hs1 hΩ hp_mem hR₂ hM₀

end FractionalCoercivity

end Papers.arxiv_2408_09586

end
