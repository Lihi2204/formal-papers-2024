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

import Papers.arxiv_2408_09586.StateExistence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional `H^s(Ω)` `L^2(Ω × Ω)` Hilbert Representation (`arXiv:2408.09586v2`)

Internal helpers providing the `L^2(Ω × Ω)` isometric representation `hsDomainLp` and continuous
linear map `xZeroToHsDomainLpCLM` for `[u]_{H^s(Ω)}`, supporting Corollary 4.3
(`exists_minimizer_fractionalKernel` in `Papers/arxiv_2408_09586/Existence.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

section HsDomainLp

variable {n : ℕ}

lemma quasiMeasurePreserving_sub_prod_hs :
    QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 - z.2)
      (volume.prod volume) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun z ↦ (z.1, z.1 - z.2), invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun z ↦ by ext <;> simp, right_inv := fun z ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    refine ⟨e.measurable, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply e.measurable hS, Measure.prod_apply (e.measurable hS),
      Measure.prod_apply hS]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (e ⁻¹' S) = (fun y ↦ x + -y) ⁻¹' (Prod.mk x ⁻¹' S) := by
      ext y; simp [e, sub_eq_add_neg]
    rw [hpre]
    exact ((measurePreserving_add_left volume x).comp
      (Measure.measurePreserving_neg volume)).measure_preimage
        (measurable_prodMk_left hS).nullMeasurableSet
  exact Measure.quasiMeasurePreserving_snd.comp he_mp.quasiMeasurePreserving

lemma ae_fst_ne_snd_hs (hn : 0 < n) :
    ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume), z.1 ≠ z.2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  rw [ae_iff]; push Not
  change (volume.prod volume) (diagonal E) = 0
  rw [Measure.prod_apply isClosed_diagonal.measurableSet]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [diagonal, eq_comm]
  dsimp only; rw [hpre]; exact measure_singleton x

lemma memLp_hsDomain_of_memHsSpace (hn : 0 < n) (s : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)) 2
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hf_wsp := (TauCeti.memWsp_def 2 s Ω f).mp (mem_hsSpace_iff.mp hf)
  have hfm : AEMeasurable f (volume.restrict Ω) := hf_wsp.1.aestronglyMeasurable.aemeasurable
  have hfst : QuasiMeasurePreserving Prod.fst ((volume.restrict Ω).prod (volume.restrict Ω))
      (volume.restrict Ω) := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd ((volume.restrict Ω).prod (volume.restrict Ω))
      (volume.restrict Ω) := Measure.quasiMeasurePreserving_snd
  have hdiff_aem : AEStronglyMeasurable (fun z : E × E ↦ f z.1 - f z.2)
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) := by
    rw [← Measure.prod_restrict]
    exact ((hfm.comp_quasiMeasurePreserving hfst).sub
      (hfm.comp_quasiMeasurePreserving hsnd)).aestronglyMeasurable
  have hden_meas : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _
  have haesm : AEStronglyMeasurable
      (fun z : E × E ↦ (f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s))
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) :=
    (hdiff_aem.aemeasurable.div hden_meas.aemeasurable).aestronglyMeasurable
  have hdiag : ∀ᵐ z ∂((volume.prod volume).restrict (Ω ×ˢ Ω)), z.1 ≠ z.2 :=
    ae_restrict_of_ae (ae_fst_ne_snd_hs hn)
  have hcongr : ∫⁻ z in Ω ×ˢ Ω,
      ‖(f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
      TauCeti.gagliardoEnergy 2 s Ω f := by
    rw [TauCeti.gagliardoEnergy_def, hfin]
    have hprod_aem : AEMeasurable (fun z : E × E ↦
        ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s))
        ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      have h1 : AEMeasurable (fun z : E × E ↦ ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ))
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        ((hfm.comp_quasiMeasurePreserving hfst).sub
          (hfm.comp_quasiMeasurePreserving hsnd)).aestronglyMeasurable.eNorm.pow_const 2
      have h2 : AEMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s))
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const
          ((n : ℝ) + 2 * s)).aemeasurable
      exact h1.div h2
    rw [← lintegral_prod _ hprod_aem, Measure.prod_restrict]
    refine lintegral_congr_ae ?_
    filter_upwards [hdiag] with z hne
    have hnorm_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpow_pos : 0 < ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := Real.rpow_pos_of_pos hnorm_pos _
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hpow_pos,
      ENNReal.ofReal_div_of_pos hpow_pos, ENNReal.div_rpow_of_nonneg _ _ zero_le_two,
      ← Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg hpow_pos.le zero_le_two,
      ← Real.rpow_mul hnorm_pos.le,
      show ((n : ℝ) / 2 + s) * 2 = (n : ℝ) + 2 * s by ring,
      ← ENNReal.ofReal_rpow_of_pos hnorm_pos, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
    ENNReal.toReal_ofNat, hcongr]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf_wsp.2

/-- Isometric `L^2(Ω × Ω)` representative `(f(x) - f(y)) / ‖x - y‖^{n/2 + s}` of `f ∈ H^s(Ω)`. -/
@[expose] def hsDomainLp (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    Lp ℝ 2 ((volume.prod volume).restrict (Ω ×ˢ Ω)) :=
  (memLp_hsDomain_of_memHsSpace hn s hf).toLp _

/-- Unfolding lemma for `hsDomainLp`. -/
lemma hsDomainLp_def (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    hsDomainLp hn s hf = (memLp_hsDomain_of_memHsSpace hn s hf).toLp _ := rfl

lemma coeFn_hsDomainLp (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    (hsDomainLp hn s hf : _ → ℝ) =ᵐ[(volume.prod volume).restrict (Ω ×ˢ Ω)]
      fun z ↦ (f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) :=
  (memLp_hsDomain_of_memHsSpace hn s hf).coeFn_toLp

lemma norm_hsDomainLp_sq (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    ‖hsDomainLp hn s hf‖ ^ 2 = hsSeminorm Ω s f ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hdiag : ∀ᵐ z ∂((volume.prod volume).restrict (Ω ×ˢ Ω)), z.1 ≠ z.2 :=
    ae_restrict_of_ae (ae_fst_ne_snd_hs hn)
  have hLp_eq : ‖hsDomainLp hn s hf‖ ^ 2 = (TauCeti.gagliardoEnergy 2 s Ω f).toReal := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat,
      ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    congr 1
    rw [TauCeti.gagliardoEnergy_def, hfin]
    have hf_wsp := (TauCeti.memWsp_def 2 s Ω f).mp (mem_hsSpace_iff.mp hf)
    have hfm : AEMeasurable f (volume.restrict Ω) := hf_wsp.1.aestronglyMeasurable.aemeasurable
    have hprod_aem : AEMeasurable (fun z : E × E ↦
        ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s))
        ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      have h1 : AEMeasurable (fun z : E × E ↦ ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ))
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        ((hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
          (hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).aestronglyMeasurable
          |>.eNorm.pow_const 2
      have h2 : AEMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + 2 * s))
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const
          ((n : ℝ) + 2 * s)).aemeasurable
      exact h1.div h2
    rw [← lintegral_prod _ hprod_aem, Measure.prod_restrict]
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_hsDomain_of_memHsSpace hn s hf).coeFn_toLp, hdiag] with z hzd hne
    have hnorm_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpow_pos : 0 < ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := Real.rpow_pos_of_pos hnorm_pos _
    dsimp only [hsDomainLp]
    rw [hzd, ← ENNReal.rpow_two ‖(f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)‖ₑ,
      Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hpow_pos,
      ENNReal.ofReal_div_of_pos hpow_pos, ENNReal.div_rpow_of_nonneg _ _ zero_le_two,
      ← Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg hpow_pos.le zero_le_two,
      ← Real.rpow_mul hnorm_pos.le,
      show ((n : ℝ) / 2 + s) * 2 = (n : ℝ) + 2 * s by ring,
      ← ENNReal.ofReal_rpow_of_pos hnorm_pos, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  rw [hLp_eq, hsSeminorm_def, TauCeti.gagliardoSeminorm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

lemma norm_hsDomainLp (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ HsSpace Ω s) :
    ‖hsDomainLp hn s hf‖ = hsSeminorm Ω s f := by
  have hsq := norm_hsDomainLp_sq hn s hf
  have hnn1 : 0 ≤ ‖hsDomainLp hn s hf‖ := norm_nonneg _
  have hnn2 : 0 ≤ hsSeminorm Ω s f := TauCeti.gagliardoSeminorm_nonneg 2 s Ω f
  nlinarith

lemma hsSeminorm_sub_le (hn : 0 < n) (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ HsSpace Ω s) (hg : g ∈ HsSpace Ω s) :
    hsSeminorm Ω s (fun x ↦ f x - g x) ≤ hsSeminorm Ω s f + hsSeminorm Ω s g := by
  have hsub : (fun x ↦ f x - g x) ∈ HsSpace Ω s :=
    @Submodule.sub_mem _ _ _ _ _ (HsSpace Ω s) f g hf hg
  have heq : hsDomainLp hn s hsub = hsDomainLp hn s hf - hsDomainLp hn s hg :=
    Lp.ext (by
      filter_upwards [(memLp_hsDomain_of_memHsSpace hn s hsub).coeFn_toLp,
        (memLp_hsDomain_of_memHsSpace hn s hf).coeFn_toLp,
        (memLp_hsDomain_of_memHsSpace hn s hg).coeFn_toLp,
        Lp.coeFn_sub (hsDomainLp hn s hf) (hsDomainLp hn s hg)] with z h1 h2 h3 h4
      rw [h4, Pi.sub_apply]
      have h1' : hsDomainLp hn s hsub z =
          ((f z.1 - g z.1) - (f z.2 - g z.2)) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h1
      have h2' : hsDomainLp hn s hf z =
          (f z.1 - f z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h2
      have h3' : hsDomainLp hn s hg z =
          (g z.1 - g z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h3
      rw [h1', h2', h3']; ring)
  rw [← norm_hsDomainLp hn s hsub, ← norm_hsDomainLp hn s hf,
    ← norm_hsDomainLp hn s hg, heq]
  exact norm_sub_le _ _

private lemma hsSeminorm_le_norm_xZero (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    hsSeminorm (Ω : Set (EuclideanSpace ℝ (Fin n))) s (u.val : _ → ℝ) ≤ ‖u‖ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  have hK : IsAdmissibleKernel n s (fractionalKernel n s) :=
    isAdmissibleKernel_fractionalKernel hn hs0 hs1
  have hu_hs : (u.val : _ → ℝ) ∈ HsSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) s :=
    ((xSpace_continuousEmbedding_hsSpace hn hK (Ω : Set _)).choose_spec.2
      u.val (XZeroSpace.memXSpace_val hn hK u)).1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), x ≠ y := fun x ↦ by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; push Not
    have heq : {y : EuclideanSpace ℝ (Fin n) | x = y} = {x} := by ext y; simp [eq_comm]
    rw [heq]; exact measure_singleton x
  have hfm_vol : AEMeasurable (u.val : _ → ℝ) volume :=
    (Lp.aestronglyMeasurable u.val).aemeasurable
  have hprod_aem : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (fractionalKernel n s (z.1 - z.2)) * ‖u.val z.1 - u.val z.2‖ₑ ^ (2 : ℝ))
      ((volume.restrict (Ω : Set _)).prod (volume.restrict (Ω : Set _))) := by
    rw [Measure.prod_restrict]
    have hKm : AEMeasurable (fractionalKernel n s) volume :=
      (continuous_norm.measurable.pow_const (-((n : ℝ) + 2 * s))).aemeasurable
    refine ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hKm.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod_hs)).mul ?_).mono_measure
      Measure.restrict_le_self
    exact (((hfm_vol.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hfm_vol.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).eNorm).pow_const
      (2 : ℝ)
  have hgag_le : TauCeti.gagliardoEnergy 2 s (Ω : Set _) (u.val : _ → ℝ) ≤
      kernelGagliardoEnergy (fractionalKernel n s) (Ω : Set _) (u.val : _ → ℝ) := by
    rw [TauCeti.gagliardoEnergy_def, hfin]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫⁻ y in (Ω : Set _),
          ‖u.val x - u.val y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ≤
        ∫⁻ y in (Ω : Set _),
          ENNReal.ofReal (fractionalKernel n s (x - y)) *
            ‖u.val x - u.val y‖ₑ ^ (2 : ℝ) ∂volume := fun x ↦ by
      refine lintegral_mono_ae ?_
      filter_upwards [hdiag x] with y hxy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hk_eq : ENNReal.ofReal (fractionalKernel n s (x - y)) =
          (‖x - y‖ₑ ^ ((n : ℝ) + 2 * s))⁻¹ := by
        rw [fractionalKernel_def, Real.rpow_neg (norm_nonneg _),
          ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _),
          ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hne),
          ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
      rw [div_eq_mul_inv, mul_comm, hk_eq]
    calc ∫⁻ x in (Ω : Set _), ∫⁻ y in (Ω : Set _),
            ‖u.val x - u.val y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume
        ≤ ∫⁻ x in (Ω : Set _), ∫⁻ y in (Ω : Set _),
            ENNReal.ofReal (fractionalKernel n s (x - y)) *
              ‖u.val x - u.val y‖ₑ ^ (2 : ℝ) ∂volume ∂volume := lintegral_mono hinner
      _ = ∫⁻ z in (Ω : Set _) ×ˢ (Ω : Set _),
            ENNReal.ofReal (fractionalKernel n s (z.1 - z.2)) *
              ‖u.val z.1 - u.val z.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
          rw [← Measure.prod_restrict, lintegral_prod _ hprod_aem]
      _ ≤ kernelGagliardoEnergy (fractionalKernel n s) (Ω : Set _) (u.val : _ → ℝ) :=
          lintegral_mono_set fun z hz ↦ Or.inl ⟨hz.1, trivial⟩
  have hle_x : hsSeminorm (Ω : Set _) s (u.val : _ → ℝ) ≤
      xSeminorm (fractionalKernel n s) (Ω : Set _) (u.val : _ → ℝ) := by
    rw [hsSeminorm_def, TauCeti.gagliardoSeminorm_def, xSeminorm_def]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (XZeroSpace.memXSpace_val hn hK u).2.2 hgag_le) (by norm_num)
  have hle_norm : xSeminorm (fractionalKernel n s) (Ω : Set _) (u.val : _ → ℝ) ≤ ‖u‖ := by
    have hae_eq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (fractionalKernel n s (z.1 - z.2)) *
            ‖u.val z.1 - u.val z.2‖ₑ ^ (2 : ℝ)) =ᵐ[volume.prod volume]
        fun z ↦ ‖u.diff z‖ₑ ^ (2 : ℝ) := by
      filter_upwards [u.diff_ae, ae_fst_ne_snd_hs hn] with z hzd hne
      have hsqrt : ‖Real.sqrt (fractionalKernel n s (z.1 - z.2))‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (fractionalKernel n s (z.1 - z.2)) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          Real.sq_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]
      rw [hzd, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hsqrt]
    have hker_le : kernelGagliardoEnergy (fractionalKernel n s) (Ω : Set _) (u.val : _ → ℝ) ≤
        ∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
      rw [kernelGagliardoEnergy_def, ← lintegral_congr_ae hae_eq]
      exact setLIntegral_le_lintegral _ _
    have hdiff_lt : ∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ⊤ := by
      have he := (Lp.memLp u.diff).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat] at he
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he
    have hnorm_eq : ‖u‖ =
        (∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)).toReal ^ (1 / (2 : ℝ)) := by
      rw [XZeroSpace.norm_eq_norm_diff, Lp.norm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat, ENNReal.toReal_rpow]
    rw [xSeminorm_def, hnorm_eq]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hdiff_lt.ne hker_le) (by norm_num)
  exact hle_x.trans hle_norm

/-- Restricting `u ∈ XZeroSpace Ω (fractionalKernel n s)` to `Ω` lies in `H^s(Ω)`. -/
lemma xZero_memHsSpace {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hn : 0 < n) (hs0 : 0 < s) (hs1 : s < 1)
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    (u.val : _ → ℝ) ∈ HsSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) s :=
  ((xSpace_continuousEmbedding_hsSpace hn
    (isAdmissibleKernel_fractionalKernel hn hs0 hs1) (Ω : Set _)).choose_spec.2
    u.val (XZeroSpace.memXSpace_val hn (isAdmissibleKernel_fractionalKernel hn hs0 hs1) u)).1

private lemma hsDomainLp_xZero_add {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hn : 0 < n) (hs0 : 0 < s) (hs1 : s < 1)
    (u v : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 (u + v)) =
      hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u) +
        hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 v) := by
  refine Lp.ext ?_
  filter_upwards
    [(memLp_hsDomain_of_memHsSpace hn s (xZero_memHsSpace hn hs0 hs1 (u + v))).coeFn_toLp,
     (memLp_hsDomain_of_memHsSpace hn s (xZero_memHsSpace hn hs0 hs1 u)).coeFn_toLp,
     (memLp_hsDomain_of_memHsSpace hn s (xZero_memHsSpace hn hs0 hs1 v)).coeFn_toLp,
     Lp.coeFn_add (hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u))
       (hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 v)),
     ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u.val v.val)),
     ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u.val v.val))]
    with z h1 h2 h3 h4 hz1 hz2
  rw [h4, Pi.add_apply]
  have h1' : hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 (u + v)) z =
      ((u + v).val z.1 - (u + v).val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h1
  have h2' : hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u) z =
      (u.val z.1 - u.val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h2
  have h3' : hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 v) z =
      (v.val z.1 - v.val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h3
  have hz1' : (u + v).val z.1 = u.val z.1 + v.val z.1 := hz1
  have hz2' : (u + v).val z.2 = u.val z.2 + v.val z.2 := hz2
  rw [h1', h2', h3', hz1', hz2']; ring

private lemma hsDomainLp_xZero_smul {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hn : 0 < n) (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ)
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 (c • u)) =
      c • hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u) := by
  refine Lp.ext ?_
  filter_upwards
    [(memLp_hsDomain_of_memHsSpace hn s (xZero_memHsSpace hn hs0 hs1 (c • u))).coeFn_toLp,
     (memLp_hsDomain_of_memHsSpace hn s (xZero_memHsSpace hn hs0 hs1 u)).coeFn_toLp,
     Lp.coeFn_smul c (hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u)),
     ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u.val)),
     ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c u.val))]
    with z h1 h2 h3 hz1 hz2
  rw [h3, Pi.smul_apply, smul_eq_mul]
  have h1' : hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 (c • u)) z =
      ((c • u).val z.1 - (c • u).val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h1
  have h2' : hsDomainLp hn s (xZero_memHsSpace hn hs0 hs1 u) z =
      (u.val z.1 - u.val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h2
  have hz1' : (c • u).val z.1 = c * u.val z.1 := hz1
  have hz2' : (c • u).val z.2 = c * u.val z.2 := hz2
  rw [h1', h2', hz1', hz2']; ring

/-- Continuous linear map embedding `XZeroSpace Ω (fractionalKernel n s)` into `L^2(Ω × Ω)` via
the fractional difference quotient `(u(x) - u(y)) / ‖x - y‖^{n/2 + s}`. -/
def xZeroToHsDomainLpCLM {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    (hs0 : 0 < s) (hs1 : s < 1) :
    XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s) →L[ℝ]
      Lp ℝ 2 ((volume.prod volume).restrict
        ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ hsDomainLp h.out.1 s
        (xZero_memHsSpace h.out.1 hs0 hs1 u)
      map_add' := hsDomainLp_xZero_add h.out.1 hs0 hs1
      map_smul' := hsDomainLp_xZero_smul h.out.1 hs0 hs1 }
    1
    fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk,
        norm_hsDomainLp h.out.1 s (xZero_memHsSpace h.out.1 hs0 hs1 u)]
      exact hsSeminorm_le_norm_xZero h.out.1 hs0 hs1 u

/-- Applying `xZeroToHsDomainLpCLM` yields the `L^2(Ω × Ω)` representative `hsDomainLp`. -/
lemma xZeroToHsDomainLpCLM_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    (hs0 : 0 < s) (hs1 : s < 1)
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    xZeroToHsDomainLpCLM hs0 hs1 u =
      hsDomainLp h.out.1 s (xZero_memHsSpace h.out.1 hs0 hs1 u) := by
  unfold xZeroToHsDomainLpCLM
  exact LinearMap.mkContinuous_apply _ _ _ u

lemma norm_sub_hsDomainLp_eq_hsSeminorm {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    (hs0 : 0 < s) (hs1 : s < 1)
    {u_des : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_des : u_des ∈ HsSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) s)
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    ‖xZeroToHsDomainLpCLM hs0 hs1 u - hsDomainLp h.out.1 s hu_des‖ =
      hsSeminorm (Ω : Set (EuclideanSpace ℝ (Fin n))) s (fun x ↦ u.val x - u_des x) := by
  have hn : 0 < n := h.out.1
  have hK : IsAdmissibleKernel n s (fractionalKernel n s) :=
    isAdmissibleKernel_fractionalKernel hn hs0 hs1
  have hu_hs : (u.val : _ → ℝ) ∈ HsSpace (Ω : Set _) s :=
    ((xSpace_continuousEmbedding_hsSpace hn hK (Ω : Set _)).choose_spec.2
      u.val (XZeroSpace.memXSpace_val hn hK u)).1
  have hmem_diff : (fun x ↦ u.val x - u_des x) ∈ HsSpace (Ω : Set _) s :=
    @Submodule.sub_mem _ _ _ _ _ (HsSpace (Ω : Set _) s) (u.val : _ → ℝ) u_des hu_hs hu_des
  have heq_Lp : xZeroToHsDomainLpCLM hs0 hs1 u - hsDomainLp hn s hu_des =
      hsDomainLp hn s hmem_diff := Lp.ext (by
    dsimp only [xZeroToHsDomainLpCLM, hsDomainLp, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards
      [(memLp_hsDomain_of_memHsSpace hn s hu_hs).coeFn_toLp,
       (memLp_hsDomain_of_memHsSpace hn s hu_des).coeFn_toLp,
       (memLp_hsDomain_of_memHsSpace hn s hmem_diff).coeFn_toLp,
       Lp.coeFn_sub (hsDomainLp hn s hu_hs) (hsDomainLp hn s hu_des)]
      with z h1 h2 h3 h4
    change (hsDomainLp hn s hu_hs - hsDomainLp hn s hu_des) z =
      hsDomainLp hn s hmem_diff z
    rw [h4, Pi.sub_apply]
    have h1' : hsDomainLp hn s hu_hs z =
        (u.val z.1 - u.val z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h1
    have h2' : hsDomainLp hn s hu_des z =
        (u_des z.1 - u_des z.2) / ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h2
    have h3' : hsDomainLp hn s hmem_diff z =
        ((u.val z.1 - u_des z.1) - (u.val z.2 - u_des z.2)) /
          ‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s) := h3
    rw [h1', h2', h3']; ring)
  rw [heq_Lp, norm_hsDomainLp hn s hmem_diff]

end HsDomainLp

end Papers.arxiv_2408_09586

end
