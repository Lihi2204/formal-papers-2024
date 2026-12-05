module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen, Helge Holden, "The
   Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308,
   https://arxiv.org/abs/2402.07308. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen and Helge Holden,
"The Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308 (v1),
https://arxiv.org/abs/2402.07308 (published in Pure and Applied Functional Analysis, Vol. 9,
No. 5, pp. 1133-1144, 2024). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2402_07308/README.md.
-/

public import Papers.arxiv_2402_07308.AubinLions

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 1 Overview and Dubinskiĭ–Barrett–Süli Compactness Theorem

This module completes the formalization of Section 1 of Harald Hanche-Olsen and Helge Holden,
*"The Aubin–Lions–Dubinskiĭ theorems on compactness in Bochner spaces"* (`arXiv:2402.07308v1`),
re-exporting the Aubin–Lions, Aubin–Lions–Dubinskiĭ, and Chen–Jüngel–Liu theorems from
`Papers.arxiv_2402_07308.AubinLions` and proving the **Dubinskiĭ–Barrett–Süli compactness
theorem**: for `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)`, any family bounded in `Lᵖ(0, T; M)`
whose weak time derivatives are bounded in `L^{p₁}(0, T; A₁)` is totally bounded in `Lᵖ(0, T; A₀)`.

## Main declarations

* `Papers.arxiv_2402_07308.dubinskii_barrett_suli_compactness`: Dubinskiĭ–Barrett–Süli
  compactness theorem for weak time derivatives with `p, p₁ ∈ [1, ∞]` and `(p, p₁) ≠ (∞, 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.07308v1`), Section 1, lines 236–250
(`\begin{theorem*}[Dubinskiĭ / Barrett–Süli]`).

## Formalization Notes

Line 239 of `main.tex` (`arXiv:2402.07308v1`) prints
`$p, p_1 \in [0,\infty]$ with $(p,p_1) \ne (\infty,1)$` in the Dubinskiĭ–Barrett–Süli theorem;
as established in Barrett and Süli (2012, Theorem 2.1), the sharp exponent range is
`p, p_1 ∈ [1, ∞]` with `(p, p_1) ≠ (∞, 1)` (see `README.md#formalization-notes` and
`ErrataCounterexample.lean` for a counterexample at `p = 1`, `p₁ = 1/2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07308

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section DubinskiiBarrettSuli

private lemma primitive_increment_ae {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (J : A₀ →L[ℝ] A₁) {T : ℝ} {p p₁ : ℝ≥0∞} [Fact (1 ≤ p₁)]
    (f : Lp A₀ p (volume.restrict (Set.Ioo 0 T)))
    (y₀ : A₁) (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T)))
    (hg_prim : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      J (f t) = y₀ + ∫ s in Set.Ioo 0 t, (g : ℝ → A₁) s)
    {h : ℝ} (hh : 0 < h) (_hhT : h < T) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)),
      J (f (t + h)) - J (f t) = ∫ s in Set.Ioc t (t + h), (g : ℝ → A₁) s := by
  have hmaps : MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
    fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩
  have hsub : Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  have hae_tr : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)),
      J (f (t + h)) = y₀ + ∫ s in Set.Ioo 0 (t + h), (g : ℝ → A₁) s :=
    (hmp.quasiMeasurePreserving.tendsto_ae.eventually hg_prim).filter_mono
      (ae_mono (Measure.restrict_mono hmaps.subset_preimage le_rfl))
  have hae_id : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)),
      J (f t) = y₀ + ∫ s in Set.Ioo 0 t, (g : ℝ → A₁) s :=
    hg_prim.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_tr, hae_id] with t ht htr hid
  rw [htr, hid, add_sub_add_left_eq_sub]
  have ht_pos : 0 < t := ht.1
  have hth_lt : t + h < T := lt_sub_iff_add_lt.mp ht.2
  have hsub_all : Set.Ioc 0 (t + h) ⊆ Set.Ioo 0 T :=
    fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hth_lt⟩
  have hint_all : IntegrableOn (g : ℝ → A₁) (Set.Ioc 0 (t + h)) volume :=
    ((Lp.memLp g).integrable (Fact.out : 1 ≤ p₁)).mono_measure
      (Measure.restrict_mono hsub_all le_rfl)
  have hunion : Set.Ioc 0 t ∪ Set.Ioc t (t + h) = Set.Ioc 0 (t + h) :=
    Set.Ioc_union_Ioc_eq_Ioc ht_pos.le (by linarith)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc, ← hunion,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      (hint_all.mono_set (Set.Ioc_subset_Ioc_left ht_pos.le)),
    add_sub_cancel_left]

private lemma subinterval_holder_bound {A₁ : Type*} [NormedAddCommGroup A₁]
    {T R : ℝ} {p₁ : ℝ≥0∞} [Fact (1 ≤ p₁)]
    (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T))) (hg_norm : ‖g‖ ≤ R)
    {I : Set ℝ} (hIT : I ⊆ Set.Ioo 0 T) :
    ∫ s in I, ‖(g : ℝ → A₁) s‖ ≤ (volume.real I) ^ (1 - p₁.toReal⁻¹) * max R 0 := by
  have hgI : MemLp (g : ℝ → A₁) p₁ (volume.restrict I) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono hIT le_rfl)
  have hvolI_ne_top : volume I ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hIT)
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hvolI_ne_top
  have hexp_nn : 0 ≤ 1 - p₁.toReal⁻¹ := by
    by_cases hp₁_top : p₁ = ∞
    · simp [hp₁_top]
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
        simpa using ENNReal.toReal_mono hp₁_top (Fact.out : 1 ≤ p₁)))
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p₁) hgI.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one, one_div] at h1
  have hint_eq : ENNReal.ofReal (∫ s in I, ‖(g : ℝ → A₁) s‖) =
      eLpNorm (g : ℝ → A₁) 1 (volume.restrict I) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hgI.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hgI.integrable (Fact.out : 1 ≤ p₁)).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
  rw [← hint_eq] at h1
  have hfin : eLpNorm (g : ℝ → A₁) p₁ (volume.restrict I) * volume I ^ (1 - p₁.toReal⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top hgI.eLpNorm_ne_top (ENNReal.rpow_lt_top_of_nonneg hexp_nn hvolI_ne_top).ne
  have h1_real := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at h1_real
  have heLp_le : (eLpNorm (g : ℝ → A₁) p₁ (volume.restrict I)).toReal ≤ max R 0 := by
    calc (eLpNorm (g : ℝ → A₁) p₁ (volume.restrict I)).toReal
        ≤ (eLpNorm (g : ℝ → A₁) p₁ (volume.restrict (Set.Ioo 0 T))).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
            (eLpNorm_mono_measure _ (Measure.restrict_mono hIT le_rfl))
      _ = ‖g‖ := (Lp.norm_def g).symm
      _ ≤ max R 0 := hg_norm.trans (le_max_left R 0)
  exact h1_real.trans (mul_le_mul_of_nonneg_left heLp_le (Real.rpow_nonneg ENNReal.toReal_nonneg _))

private lemma sliding_integral_eq_add {A₁ : Type*} [NormedAddCommGroup A₁]
    (g : ℝ → A₁) (h t : ℝ) :
    (∫ s in Set.Ioc t (t + h), ‖g s‖) = ∫ u in Set.Ioc 0 h, ‖g (t + u)‖ := by
  have himg : (fun u ↦ t + u) '' Set.Ioc 0 h = Set.Ioc t (t + h) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioc]
    exact ⟨by rintro ⟨u, ⟨hu0, huh⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun hs ↦ ⟨s - t, ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel t s⟩⟩
  have hderiv : ∀ u ∈ Set.Ioc 0 h, HasDerivWithinAt (fun x ↦ t + x) 1 (Set.Ioc 0 h) u :=
    fun u _ ↦ ((hasDerivAt_id u).const_add t).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv
    (add_right_injective t).injOn]
  simp

private lemma aestronglyMeasurable_add_prod_Ioo {A₁ : Type*} [NormedAddCommGroup A₁]
    {T h : ℝ} {p₁ : ℝ≥0∞} (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (g : ℝ → A₁) (q.1 + q.2))
      ((volume.restrict (Set.Ioo 0 (T - h))).prod (volume.restrict (Set.Ioc 0 h))) := by
  by_cases hh : 0 < h
  · have hqmp_add : QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.1 + q.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_add_prod (volume : Measure ℝ)
          (volume : Measure ℝ)).quasiMeasurePreserving
    have hmaps : MapsTo (fun q : ℝ × ℝ ↦ q.1 + q.2)
        ((Set.Ioo 0 (T - h)) ×ˢ (Set.Ioc 0 h)) (Set.Ioo 0 T) := fun q hq ↦
      ⟨add_pos hq.1.1 hq.2.1, by linarith [hq.1.2, hq.2.2]⟩
    rw [Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (hqmp_add.restrict hmaps)
  · rw [Set.Ioc_eq_empty hh]
    simp

private lemma aestronglyMeasurable_sliding_integral {A₁ : Type*} [NormedAddCommGroup A₁]
    {T h : ℝ} {p₁ : ℝ≥0∞} (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t ↦ ∫ s in Set.Ioc t (t + h), ‖(g : ℝ → A₁) s‖)
      (volume.restrict (Set.Ioo 0 (T - h))) := by
  have hcongr : (fun t ↦ ∫ s in Set.Ioc t (t + h), ‖(g : ℝ → A₁) s‖) =
      fun t ↦ ∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖ :=
    funext (sliding_integral_eq_add (g : ℝ → A₁) h)
  rw [hcongr]
  exact AEStronglyMeasurable.integral_prod_right'
    (f := fun q : ℝ × ℝ ↦ ‖(g : ℝ → A₁) (q.1 + q.2)‖)
    (aestronglyMeasurable_add_prod_Ioo g).norm

private lemma tonelli_sliding_integral_bound {A₁ : Type*} [NormedAddCommGroup A₁]
    {T M₀ h : ℝ} (hM₀ : 0 ≤ M₀) (hh : 0 < h) (_hhT : h < T)
    {p₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T)))
    (htot : ∫ s in Set.Ioo 0 T, ‖(g : ℝ → A₁) s‖ ≤ M₀) :
    ∫ t in Set.Ioo 0 (T - h), ∫ s in Set.Ioc t (t + h), ‖(g : ℝ → A₁) s‖ ≤ h * M₀ := by
  let ν1 : Measure ℝ := volume.restrict (Set.Ioo 0 (T - h))
  let ν2 : Measure ℝ := volume.restrict (Set.Ioc 0 h)
  have : IsFiniteMeasure ν1 :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure ν2 :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hg_int_T : Integrable (g : ℝ → A₁) (volume.restrict (Set.Ioo 0 T)) :=
    (Lp.memLp g).integrable (Fact.out : 1 ≤ p₁)
  have haemeas_add : AEMeasurable
      (fun q : ℝ × ℝ ↦ (‖(g : ℝ → A₁) (q.1 + q.2)‖ₑ : ℝ≥0∞)) (ν1.prod ν2) :=
    (aestronglyMeasurable_add_prod_Ioo g).eNorm
  have hinner_eq : ∀ t ∈ Set.Ioo 0 (T - h),
      ENNReal.ofReal (∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖) =
        ∫⁻ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖ₑ := fun t ht ↦ by
    have hint_u : IntegrableOn (fun u ↦ (g : ℝ → A₁) (t + u)) (Set.Ioc 0 h) volume := by
      have hmp_t := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage_emb
        (measurableEmbedding_addLeft t) (Set.Ioo 0 T)
      have hsub_u : Set.Ioc 0 h ⊆ (fun u ↦ t + u) ⁻¹' Set.Ioo 0 T :=
        fun u hu ↦ ⟨add_pos ht.1 hu.1, by linarith [hu.2, ht.2]⟩
      exact (hmp_t.integrable_comp_of_integrable hg_int_T).mono_measure
        (Measure.restrict_mono hsub_u le_rfl)
    rw [ofReal_integral_eq_lintegral_ofReal hint_u.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
  have hinner_u : ∀ u ∈ Set.Ioc 0 h,
      ∫⁻ t in Set.Ioo 0 (T - h), ‖(g : ℝ → A₁) (t + u)‖ₑ ≤ ENNReal.ofReal M₀ := by
    intro u hu
    have hmp_u := (measurePreserving_add_right (volume : Measure ℝ) u).restrict_preimage_emb
      (measurableEmbedding_addRight u) (Set.Ioo 0 T)
    have hsub_pre : Set.Ioo 0 (T - h) ⊆ (fun t ↦ t + u) ⁻¹' Set.Ioo 0 T :=
      fun t ht ↦ ⟨add_pos ht.1 hu.1, by linarith [ht.2, hu.2]⟩
    calc ∫⁻ t in Set.Ioo 0 (T - h), ‖(g : ℝ → A₁) (t + u)‖ₑ
        ≤ ∫⁻ t in (fun t ↦ t + u) ⁻¹' Set.Ioo 0 T, ‖(g : ℝ → A₁) (t + u)‖ₑ :=
          lintegral_mono_set hsub_pre
      _ = ∫⁻ s in Set.Ioo 0 T, ‖(g : ℝ → A₁) s‖ₑ := by
          simpa using hmp_u.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight u)
            (fun s ↦ ‖(g : ℝ → A₁) s‖ₑ) Set.univ
      _ = ENNReal.ofReal (∫ s in Set.Ioo 0 T, ‖(g : ℝ → A₁) s‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_int_T.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun _ ↦ by
            rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
      _ ≤ ENNReal.ofReal M₀ := ENNReal.ofReal_le_ofReal htot
  have hlint_tot :
      ∫⁻ t in Set.Ioo 0 (T - h), ∫⁻ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖ₑ ≤
        ENNReal.ofReal (h * M₀) := by
    rw [lintegral_lintegral_swap haemeas_add]
    calc ∫⁻ u in Set.Ioc 0 h, ∫⁻ t in Set.Ioo 0 (T - h), ‖(g : ℝ → A₁) (t + u)‖ₑ
        ≤ ∫⁻ _ in Set.Ioc 0 h, ENNReal.ofReal M₀ :=
          setLIntegral_mono' measurableSet_Ioc fun u hu ↦ hinner_u u hu
      _ = ENNReal.ofReal M₀ * volume (Set.Ioc 0 h) := setLIntegral_const _ _
      _ = ENNReal.ofReal (h * M₀) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hM₀, mul_comm]
  have hlhs_enn :
      ENNReal.ofReal (∫ t in Set.Ioo 0 (T - h),
        ∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖) ≤
        ∫⁻ t in Set.Ioo 0 (T - h), ∫⁻ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖ₑ := by
    have hmeas_outer : AEStronglyMeasurable
        (fun t ↦ ∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖) ν1 :=
      AEStronglyMeasurable.integral_prod_right'
        (f := fun q : ℝ × ℝ ↦ ‖(g : ℝ → A₁) (q.1 + q.2)‖)
        (aestronglyMeasurable_add_prod_Ioo g).norm
    have hint_outer : IntegrableOn
        (fun t ↦ ∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖) (Set.Ioo 0 (T - h)) volume := by
      refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        hmeas_outer M₀ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.mp ht
      have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Ioo 0 T :=
        fun _ hs ↦ ⟨lt_trans ht1 hs.1, lt_of_le_of_lt hs.2 (lt_sub_iff_add_lt.mp ht2)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        ← sliding_integral_eq_add (g : ℝ → A₁) h t]
      exact (setIntegral_mono_set hg_int_T.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        hsub_Ioc.eventuallySubset).trans htot
    rw [ofReal_integral_eq_lintegral_ofReal hint_outer
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hinner_eq t ht).le
  have hcongr_shift :
      (∫ t in Set.Ioo 0 (T - h), ∫ s in Set.Ioc t (t + h), ‖(g : ℝ → A₁) s‖) =
        ∫ t in Set.Ioo 0 (T - h), ∫ u in Set.Ioc 0 h, ‖(g : ℝ → A₁) (t + u)‖ :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ sliding_integral_eq_add (g : ℝ → A₁) h t
  rw [hcongr_shift]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh.le hM₀)).mp (hlhs_enn.trans hlint_tot)

/-- **Dubinskiĭ–Barrett–Süli compactness theorem on `(0, T)`.** Let `A₀` be a Banach space and
`A₁` be a normed space with an injective continuous linear embedding `J : A₀ →L[ℝ] A₁`, `M` be a
compactly gauged cone in `A₀`, `T > 0`, and `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)`. Any family
`U ⊆ Lᵖ(0, T; A₀)` taking values in `M` with uniformly bounded `Lᵖ(0, T; M)` gauge norm whose
elements admit weak time derivatives in `L^{p₁}(0, T; A₁)` (`J (f t) = y₀ + ∫₀ᵗ g(s) ds` a.e. on
`(0, T)`) with uniformly bounded `L^{p₁}(0, T; A₁)` norm is totally bounded in `Lᵖ(0, T; A₀)`. -/
theorem dubinskii_barrett_suli_compactness {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [CompleteSpace A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (J : A₀ →L[ℝ] A₁) (hJ_inj : Function.Injective J)
    {M : GaugedCone A₀} (hM : M.IsCompactlyGauged)
    {T : ℝ} (hT : 0 < T)
    {p p₁ : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p₁)] (hp_pair : ¬ (p = ∞ ∧ p₁ = 1))
    {U : Set (Lp A₀ p (volume.restrict (Set.Ioo 0 T)))}
    (hUM : ∀ f ∈ U, MemLpCone M (f : ℝ → A₀) p (volume.restrict (Set.Ioo 0 T)))
    (hbdd : ∃ R : ℝ, ∀ f ∈ U,
      lpGaugeNorm M (f : ℝ → A₀) p (volume.restrict (Set.Ioo 0 T)) ≤ R ∧
      ∃ (y₀ : A₁) (g : Lp A₁ p₁ (volume.restrict (Set.Ioo 0 T))),
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          J (f t) = y₀ + ∫ s in Set.Ioo 0 t, (g : ℝ → A₁) s) ∧
        ‖g‖ ≤ R) :
    TotallyBounded U := by
  classical
  have hcompat : ∀ (wB : ℕ → A₀) (wY : ℕ → A₁) (w : A₀),
      (∀ n, J.toLinearMap (wB n) = (LinearMap.id : A₁ →ₗ[ℝ] A₁) (wY n)) →
      Tendsto wY atTop (𝓝 0) → Tendsto wB atTop (𝓝 w) → w = 0 := by
    intro wB wY w heq hwY hwB
    have hjw : Tendsto (fun n ↦ J (wB n)) atTop (𝓝 (J w)) := (J.continuous.tendsto w).comp hwB
    have hjw0 : Tendsto (fun n ↦ J (wB n)) atTop (𝓝 0) := by
      simpa only [show (fun n ↦ J (wB n)) = wY from funext heq] using hwY
    exact hJ_inj ((tendsto_nhds_unique hjw hjw0).trans (map_zero J).symm)
  obtain ⟨R, hR⟩ := hbdd
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  choose y₀ g hg_prim hg_norm using fun f : U ↦ (hR f.1 f.2).2
  by_cases hp_top : p = ∞
  · subst hp_top
    have hp₁_ne_one : p₁ ≠ 1 := fun h1 ↦ hp_pair ⟨rfl, h1⟩
    have hp₁_gt_one : (1 : ℝ≥0∞) < p₁ := lt_of_le_of_ne Fact.out (Ne.symm hp₁_ne_one)
    have hexp_pos : 0 < 1 - p₁.toReal⁻¹ := by
      by_cases hp₁_top : p₁ = ∞
      · simp [hp₁_top]
      · have hr1 : 1 < p₁.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁_gt_one
        linarith [inv_lt_one_of_one_lt₀ hr1]
    refine totallyBounded_interval_cjl_top J.toLinearMap (LinearMap.id : A₁ →ₗ[ℝ] A₁)
      hM hcompat hUM
      (fun f hf ↦ ⟨J.compLp f, (J.coeFn_compLp f).mono fun _ hx ↦ hx.symm⟩)
      ⟨R, fun f hf ↦ (hR f hf).1⟩ ?_
    rw [isIntervalLpEquicontinuous_def]
    intro ε hε
    set δ : ℝ := min (T / 2) ((ε / (2 * (R' + 1))) ^ (1 - p₁.toReal⁻¹)⁻¹)
    refine ⟨δ, lt_min (half_pos hT) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
    rintro h hh hlt gY ⟨f, hf, hfg⟩
    let fU : U := ⟨f, hf⟩
    have hhT : h < T := hlt.trans_le ((min_le_left _ _).trans (half_le_self hT.le))
    have hlt_pow : h < (ε / (2 * (R' + 1))) ^ (1 - p₁.toReal⁻¹)⁻¹ :=
      hlt.trans_le (min_le_right _ _)
    have hpow_lt : h ^ (1 - p₁.toReal⁻¹) * R' < ε := by
      have h1 : h ^ (1 - p₁.toReal⁻¹) < ε / (2 * (R' + 1)) := by
        calc h ^ (1 - p₁.toReal⁻¹)
            < ((ε / (2 * (R' + 1))) ^ (1 - p₁.toReal⁻¹)⁻¹) ^ (1 - p₁.toReal⁻¹) :=
              Real.rpow_lt_rpow hh.le hlt_pow hexp_pos
          _ = ε / (2 * (R' + 1)) := Real.rpow_inv_rpow (by positivity) hexp_pos.ne'
      calc h ^ (1 - p₁.toReal⁻¹) * R'
          ≤ h ^ (1 - p₁.toReal⁻¹) * (R' + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hh.le _)
        _ < (ε / (2 * (R' + 1))) * (R' + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < R' + 1).ne']
        _ < ε := half_lt_self hε
    have hmaps : MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
      fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩
    have hsub : Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩
    have hmono_id : volume.restrict (Set.Ioo 0 (T - h)) ≤ volume.restrict (Set.Ioo 0 T) :=
      Measure.restrict_mono hsub le_rfl
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
      (measurableEmbedding_addRight h) (Set.Ioo 0 T)
    have hae_tr : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)), J (f (t + h)) = gY (t + h) :=
      (hmp.quasiMeasurePreserving.tendsto_ae.eventually hfg).filter_mono
        (ae_mono (Measure.restrict_mono hmaps.subset_preimage le_rfl))
    have hae_id : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)), J (f t) = gY t :=
      hfg.filter_mono (ae_mono hmono_id)
    have hmeasY : AEStronglyMeasurable (fun t ↦ gY (t + h) - gY t)
        (volume.restrict (Set.Ioo 0 (T - h))) :=
      (((Lp.memLp gY).comp_add_right_restrict_of_mapsTo hmaps).sub
        ((Lp.memLp gY).mono_measure hmono_id)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeasY]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hpow_lt)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_tr, hae_id,
      primitive_increment_ae J f (y₀ fU) (g fU) (hg_prim fU) hh hhT] with
      t ht htr hid hdiff
    obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.mp ht
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Ioo 0 T :=
      fun _ hs ↦ ⟨lt_trans ht1 hs.1, lt_of_le_of_lt hs.2 (lt_sub_iff_add_lt.mp ht2)⟩
    have hvol_Ioc : volume.real (Set.Ioc t (t + h)) = h := by
      rw [Measure.real, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hh.le]
    calc ‖gY (t + h) - gY t‖
        = ‖J (f (t + h)) - J (f t)‖ := by rw [htr, hid]
      _ = ‖∫ s in Set.Ioc t (t + h), (g fU : ℝ → A₁) s‖ := by rw [hdiff]
      _ ≤ ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ := norm_integral_le_integral_norm _
      _ ≤ (volume.real (Set.Ioc t (t + h))) ^ (1 - p₁.toReal⁻¹) * R' :=
          subinterval_holder_bound (g fU) (hg_norm fU) hsub_Ioc
      _ = h ^ (1 - p₁.toReal⁻¹) * R' := by rw [hvol_Ioc]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    set M₀ : ℝ := T ^ (1 - p₁.toReal⁻¹) * R'
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (Real.rpow_nonneg hT.le _) hR'_nn
    refine totallyBounded_interval_cjl_of_lt_top hp_top
      J.toLinearMap (LinearMap.id : A₁ →ₗ[ℝ] A₁) hM hcompat hUM
      (fun f hf ↦ ⟨J.compLp f, (J.coeFn_compLp f).mono fun _ hx ↦ hx.symm⟩)
      ⟨R, fun f hf ↦ (hR f hf).1⟩ ?_
    rw [isIntervalLpEquicontinuous_iff_integral hp_top]
    intro ε hε
    set δ : ℝ := min (T / 2) (ε / ((M₀ + 1) ^ p.toReal + 1))
    refine ⟨δ, lt_min (half_pos hT) (by positivity), ?_⟩
    rintro h hh hlt gY ⟨f, hf, hfg⟩
    let fU : U := ⟨f, hf⟩
    have hhT : h < T := hlt.trans_le ((min_le_left _ _).trans (half_le_self hT.le))
    have hmaps : MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
      fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩
    have hsub : Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩
    have hmono_id : volume.restrict (Set.Ioo 0 (T - h)) ≤ volume.restrict (Set.Ioo 0 T) :=
      Measure.restrict_mono hsub le_rfl
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
      (measurableEmbedding_addRight h) (Set.Ioo 0 T)
    have hae_tr : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)), J (f (t + h)) = gY (t + h) :=
      (hmp.quasiMeasurePreserving.tendsto_ae.eventually hfg).filter_mono
        (ae_mono (Measure.restrict_mono hmaps.subset_preimage le_rfl))
    have hae_id : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)), J (f t) = gY t :=
      hfg.filter_mono (ae_mono hmono_id)
    have hvol_T : volume.real (Set.Ioo (0 : ℝ) T) = T := by
      rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
    have htot_g : ∫ s in Set.Ioo 0 T, ‖(g fU : ℝ → A₁) s‖ ≤ M₀ := by
      simpa only [hvol_T, M₀] using subinterval_holder_bound (g fU) (hg_norm fU) Subset.rfl
    have hae_bound : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)),
        ‖gY (t + h) - gY t‖ ^ p.toReal ≤
          M₀ ^ (p.toReal - 1) * ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_tr, hae_id,
        primitive_increment_ae J f (y₀ fU) (g fU) (hg_prim fU) hh hhT] with
        t ht htr hid hdiff
      obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.mp ht
      have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Ioo 0 T :=
        fun _ hs ↦ ⟨lt_trans ht1 hs.1, lt_of_le_of_lt hs.2 (lt_sub_iff_add_lt.mp ht2)⟩
      have hI_le_M₀ : ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ ≤ M₀ :=
        (setIntegral_mono_set
          (((Lp.memLp (g fU)).integrable (Fact.out : 1 ≤ p₁)).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _) hsub_Ioc.eventuallySubset).trans htot_g
      have hnorm_le : ‖gY (t + h) - gY t‖ ≤
          ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ := by
        rw [← htr, ← hid, hdiff]; exact norm_integral_le_integral_norm _
      have hint_nn : 0 ≤ ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      calc ‖gY (t + h) - gY t‖ ^ p.toReal
          ≤ (∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr0.le
        _ = (∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖) ^ ((p.toReal - 1) + 1) := by ring_nf
        _ = (∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖) ^ (p.toReal - 1) *
              (∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖) :=
            Real.rpow_add_one' hint_nn (by linarith)
        _ ≤ M₀ ^ (p.toReal - 1) * ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hint_nn hI_le_M₀ (sub_nonneg.mpr hr1)) hint_nn
    have hmem_tr : MemLp (fun t ↦ gY (t + h)) p (volume.restrict (Set.Ioo 0 (T - h))) :=
      (Lp.memLp gY).comp_add_right_restrict_of_mapsTo hmaps
    have hmem_id : MemLp (fun t ↦ gY t) p (volume.restrict (Set.Ioo 0 (T - h))) :=
      (Lp.memLp gY).mono_measure hmono_id
    have hint_diff_lhs : Integrable
        (fun t ↦ ‖gY (t + h) - gY t‖ ^ p.toReal)
        (volume.restrict (Set.Ioo 0 (T - h))) :=
      (hmem_tr.sub hmem_id).integrable_norm_rpow hp0 hp_top
    have hint_diff_rhs : Integrable
        (fun t ↦ M₀ ^ (p.toReal - 1) * ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖)
        (volume.restrict (Set.Ioo 0 (T - h))) := by
      refine (IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (aestronglyMeasurable_sliding_integral (g fU)) M₀ ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.mp ht
      have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Ioo 0 T :=
        fun _ hs ↦ ⟨lt_trans ht1 hs.1, lt_of_le_of_lt hs.2 (lt_sub_iff_add_lt.mp ht2)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (setIntegral_mono_set (((Lp.memLp (g fU)).integrable (Fact.out : 1 ≤ p₁)).norm)
        (ae_of_all _ fun _ ↦ norm_nonneg _) hsub_Ioc.eventuallySubset).trans htot_g
    calc ∫ t in Set.Ioo 0 (T - h), ‖gY (t + h) - gY t‖ ^ p.toReal
        ≤ ∫ t in Set.Ioo 0 (T - h),
            M₀ ^ (p.toReal - 1) * ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ :=
          integral_mono_ae hint_diff_lhs hint_diff_rhs hae_bound
      _ = M₀ ^ (p.toReal - 1) *
            ∫ t in Set.Ioo 0 (T - h), ∫ s in Set.Ioc t (t + h), ‖(g fU : ℝ → A₁) s‖ :=
          integral_const_mul _ _
      _ ≤ M₀ ^ (p.toReal - 1) * (h * M₀) :=
          mul_le_mul_of_nonneg_left
            (tonelli_sliding_integral_bound hM₀_nn hh hhT (g fU) htot_g)
            (Real.rpow_nonneg hM₀_nn _)
      _ = h * (M₀ ^ (p.toReal - 1) * M₀) := by ring
      _ = h * M₀ ^ p.toReal := by
          have hpow1 : M₀ ^ (p.toReal - 1) * M₀ = M₀ ^ p.toReal := by
            conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
            rw [Real.rpow_add_one' hM₀_nn (by linarith)]
          rw [hpow1]
      _ ≤ h * (M₀ + 1) ^ p.toReal :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hM₀_nn (by linarith) hr0.le) hh.le
      _ < δ * ((M₀ + 1) ^ p.toReal + 1) := by
          have hpos1 : 0 < (M₀ + 1) ^ p.toReal := Real.rpow_pos_of_pos (by positivity) _
          nlinarith
      _ ≤ ε := by
          dsimp only [δ]
          calc min (T / 2) (ε / ((M₀ + 1) ^ p.toReal + 1)) * ((M₀ + 1) ^ p.toReal + 1)
              ≤ (ε / ((M₀ + 1) ^ p.toReal + 1)) * ((M₀ + 1) ^ p.toReal + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)

end DubinskiiBarrettSuli

end Papers.arxiv_2402_07308
