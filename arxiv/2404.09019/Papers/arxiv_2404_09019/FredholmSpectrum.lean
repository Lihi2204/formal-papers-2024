module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import Papers.arxiv_2404_09019.LinearSolvability

import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization

/-!
# Fredholm Property and Essential Spectrum of $L_{a,b}$ (`arXiv:2404.09019`)

This module formalizes the closed-graph property, spectrum, empty point spectrum, Fredholm
essential spectrum (`LinearPMap.essentialSpectrum`), Fredholm index $0$ property
(`LinearPMap.IsFredholm`, `LinearPMap.IsFredholmShift`, `LinearPMap.index`,
`LinearPMap.fredholmIndex`), and $b = 0$ non-Fredholm contrast from Section 1 of Chen and
Vougalter (`arXiv:2404.09019`):

1. **Spectrum, closedness, and Fredholm index $0$ for $b \ne 0$**: absence of eigenvalues
   (`pointSpectrum_complexDriftLogLaplacian`), exact identification of both the spectrum and the
   Fredholm essential spectrum of `complexDriftLogLaplacian a b` with the nonzero symbol curve
   $\{\lambda_{a,b}(p) \mid p \ne 0\}$, closedness of the genuine real operator
   `driftLogLaplacian a b`, and the Fredholm property of index $0$ for both the complex and real
   realizations when $b \ne 0$.
2. **Failure of the Fredholm property without transport ($b = 0$)**: for the driftless Fourier
   multiplier `complexDriftLogLaplacian a 0` with symbol $\ln(|p|/e^a)$, $0 = \lambda_{a,0}(e^a)$
   lies in `LinearPMap.essentialSpectrum`, so the operator fails to satisfy the Fredholm property.

## Main declarations

* `Papers.arxiv_2404_09019.pointSpectrum_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.spectrum_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.essentialSpectrum_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.isClosed_driftLogLaplacian`.
* `Papers.arxiv_2404_09019.isFredholmShift_zero_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.isFredholm_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.fredholmIndex_zero_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.index_complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.isFredholm_driftLogLaplacian`,
  `Papers.arxiv_2404_09019.index_driftLogLaplacian`.
* `Papers.arxiv_2404_09019.zero_mem_essentialSpectrum_complexDriftLogLaplacian_zero`,
  `Papers.arxiv_2404_09019.not_isFredholmShift_zero_complexDriftLogLaplacian_zero`,
  `Papers.arxiv_2404_09019.not_isFredholm_complexDriftLogLaplacian_zero`.

## Source correspondence

* `main.tex`:
  * Section 1 Fredholm discussion and `\label{lab}`, `\label{lbab}` (Eqs. 1.4–1.6,
    lines 234–256, and Section 4 lines 701–704):
    `pointSpectrum_complexDriftLogLaplacian`, `spectrum_complexDriftLogLaplacian`,
    `essentialSpectrum_complexDriftLogLaplacian`, `isClosed_driftLogLaplacian`,
    `isFredholmShift_zero_complexDriftLogLaplacian`, `isFredholm_complexDriftLogLaplacian`,
    `fredholmIndex_zero_complexDriftLogLaplacian`, `index_complexDriftLogLaplacian`,
    `isFredholm_driftLogLaplacian`, `index_driftLogLaplacian`,
    `zero_mem_essentialSpectrum_complexDriftLogLaplacian_zero`,
    `not_isFredholmShift_zero_complexDriftLogLaplacian_zero`,
    `not_isFredholm_complexDriftLogLaplacian_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap PDE
open scoped ENNReal FourierTransform InnerProductSpace LinearPMap ComplexConjugate Topology

/-! ### 1. Closedness of the Nonzero Symbol Curve and Resolvent Estimates -/

private theorem norm_l2_le_of_ae_norm_le {U F : Lp ℂ 2 (volume : Measure ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ᵐ p ∂(volume : Measure ℝ), ‖(U : ℝ → ℂ) p‖ ≤ c * ‖(F : ℝ → ℂ) p‖) :
    ‖U‖ ≤ c * ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F)) ?_
  calc eLpNorm (U : ℝ → ℂ) 2 volume
      ≤ eLpNorm (fun p : ℝ ↦ (c : ℂ) * (F : ℝ → ℂ) p) 2 volume := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [h] with p hp
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] using hp
    _ = ENNReal.ofReal c * eLpNorm (F : ℝ → ℂ) 2 volume := by
        have hsm : (fun p : ℝ ↦ (c : ℂ) * (F : ℝ → ℂ) p) = (c : ℂ) • (F : ℝ → ℂ) := rfl
        rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg hc, ENNReal.ofReal_eq_coe_nnreal hc]

private theorem isClosed_image_driftLogSymbol (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsClosed ((driftLogSymbol a b) '' ({0}ᶜ)) := by
  rw [← closure_subset_iff_isClosed]; intro z hz
  have hz_im : z.im ≠ 0 := fun him0 ↦ by
    set δ : ℝ := Real.exp (z.re - 1 + a)
    set ε : ℝ := min 1 (|b| * δ)
    obtain ⟨_, ⟨p, hp, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hz ε
      (lt_min zero_lt_one (mul_pos (abs_pos.mpr hb) (Real.exp_pos _)))
    have him_lt : |b| * |p| < |b| * δ := calc
      |b| * |p| = |(driftLogSymbol a b p - z).im| := by simp [him0, abs_mul]
      _ ≤ ‖driftLogSymbol a b p - z‖ := Complex.abs_im_le_norm _
      _ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hw_dist
      _ ≤ |b| * δ := min_le_right _ _
    have hdiv_lt : |p| / Real.exp a < Real.exp (z.re - 1) := by
      rw [div_lt_iff₀ (Real.exp_pos a), ← Real.exp_add]
      exact lt_of_mul_lt_mul_left him_lt (abs_nonneg b)
    have hlog_lt : Real.log (|p| / Real.exp a) < z.re - 1 := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (div_pos (abs_pos.mpr hp) (Real.exp_pos a)) hdiv_lt
    have hre_lt : |Real.log (|p| / Real.exp a) - z.re| < 1 := calc
      |Real.log (|p| / Real.exp a) - z.re| = |(driftLogSymbol a b p - z).re| := by simp
      _ ≤ ‖driftLogSymbol a b p - z‖ := Complex.abs_re_le_norm _
      _ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hw_dist
      _ ≤ 1 := min_le_left _ _
    linarith [(abs_lt.mp hre_lt).1]
  set p₀ : ℝ := -z.im / b
  have hp₀ : p₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz_im) hb
  let G : ℂ → ℂ := fun w ↦ driftLogSymbol a b (-w.im / b)
  have hG_cont : ContinuousAt G z :=
    ContinuousAt.comp (f := fun w : ℂ ↦ -w.im / b)
      ((continuousOn_driftLogSymbol a b).continuousAt (isOpen_compl_singleton.mem_nhds hp₀))
      ((Complex.continuous_im.neg.div_const b).continuousAt)
  refine ⟨p₀, hp₀, by_contra fun hne ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hzG, hzV, hdisj⟩ := t2_separation hne
  obtain ⟨w, hw_inter, ⟨p, _, rfl⟩⟩ := (mem_closure_iff_nhds.mp hz) _
    (Filter.inter_mem (hG_cont.preimage_mem_nhds (hU.mem_nhds hzG)) (hV.mem_nhds hzV))
  have hGw : G (driftLogSymbol a b p) = driftLogSymbol a b p := by
    simp only [G, driftLogSymbol_im, neg_neg, mul_div_cancel_left₀ p hb]
  rw [Set.mem_inter_iff, Set.mem_preimage, hGw] at hw_inter
  exact Set.disjoint_left.mp hdisj hw_inter.1 hw_inter.2

private theorem mem_resolventSet_l2MultOp_of_ae_lower_bound {m : ℝ → ℂ}
    (hm : Measurable m) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ᵐ p ∂(volume : Measure ℝ), c ≤ ‖z - m p‖) :
    z ∈ (MeasureTheory.l2MultOp (volume : Measure ℝ) m).resolventSet := by
  have hmem_top : MemLp (fun p : ℝ ↦ (z - m p)⁻¹) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound (measurable_const.sub hm).inv.aestronglyMeasurable c⁻¹
      (hbd.mono fun _ hp ↦ (norm_inv _).trans_le (inv_anti₀ hc hp))
  let R : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL (volume : Measure ℝ) ∞ 2 2 (hmem_top.toLp _)
  have hR_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
      (R g : ℝ → ℂ) =ᵐ[volume] fun p ↦ (z - m p)⁻¹ * g p := by
    filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) (hmem_top.toLp _) g,
      hmem_top.coeFn_toLp] with p h1 h2
    rw [show R g = (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 (hmem_top.toLp _) g from rfl, h1, h2,
      lsmul_apply, smul_eq_mul]
  have hne : ∀ᵐ p ∂(volume : Measure ℝ), z - m p ≠ 0 :=
    hbd.mono fun _ hp ↦ norm_pos_iff.mp (hc.trans_le hp)
  have hmem_dom (g : Lp ℂ 2 (volume : Measure ℝ)) :
      R g ∈ (MeasureTheory.l2MultOp (volume : Measure ℝ) m).domain := by
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    refine (Lp.memLp (z • R g - g)).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (z • R g) g, Lp.coeFn_smul z (R g), hR_ae g, hne]
      with p hsub hsmul hinv hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hinv]
    linear_combination (by rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul] :
      (z - m p) * ((z - m p)⁻¹ * g p) = g p)
  refine LinearPMap.mem_resolventSet_iff.mpr ⟨R, hmem_dom, fun g ↦ Lp.ext ?_, fun g ↦ Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_sub (z • R g) (l2MultOp volume m ⟨R g, hmem_dom g⟩),
      Lp.coeFn_smul z (R g), l2MultOp_apply_ae volume m ⟨R g, hmem_dom g⟩, hR_ae g, hne]
      with p hsub hsmul hM hinv hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, hinv, ← sub_mul,
      ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  · filter_upwards [hR_ae (z • (g : Lp ℂ 2 volume) - l2MultOp volume m g),
      Lp.coeFn_sub (z • (g : Lp ℂ 2 volume)) (l2MultOp volume m g),
      Lp.coeFn_smul z (g : Lp ℂ 2 volume), l2MultOp_apply_ae volume m g, hne]
      with p hinv hsub hsmul hM hnz
    rw [hinv, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, ← sub_mul,
      ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

private theorem measure_levelSet_driftLogSymbol_eq_zero (a b : ℝ) (z : ℂ) :
    (volume : Measure ℝ) {p : ℝ | driftLogSymbol a b p = z} = 0 := by
  have hsub : {p : ℝ | driftLogSymbol a b p = z} ⊆
      ({0} : Set ℝ) ∪ ({Real.exp (z.re + a)} ∪ {-Real.exp (z.re + a)}) := fun p hp ↦ by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · right
      have hexp := congrArg Real.exp
        (by simpa only [driftLogSymbol_re] using congrArg Complex.re hp :
          Real.log (|p| / Real.exp a) = z.re)
      rw [Real.exp_log (div_pos (abs_pos.mpr hp0) (Real.exp_pos a))] at hexp
      exact eq_or_eq_neg_of_abs_eq
        (by rw [Real.exp_add, ← hexp, div_mul_cancel₀ _ (Real.exp_ne_zero a)])
  exact measure_mono_null hsub
    (measure_union_null (by simp) (measure_union_null (by simp) (by simp)))

private theorem notMem_resolventSet_l2MultOp_driftLogSymbol (a b : ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    driftLogSymbol a b p₀ ∉ (l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)).resolventSet := by
  intro hres
  set z := driftLogSymbol a b p₀
  set M := l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)
  obtain ⟨_, _, c, hc, hlower⟩ :=
    LinearPMap.mem_resolventSet_iff_isClosed_denseRange_norm_le.mp hres
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_driftLogSymbol a b).continuousAt (isOpen_compl_singleton.mem_nhds hp₀))
    (c / 2) (half_pos hc)
  set B : Set ℝ := Metric.ball p₀ (min δ (|p₀| / 2))
  have hr : 0 < min δ (|p₀| / 2) := lt_min hδ (half_pos (abs_pos.mpr hp₀))
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : (volume : Measure ℝ) B ≠ ∞ := by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  let x : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hB_meas hB_fin (1 : ℂ)
  have hx_pos : 0 < ‖x‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne') hB_fin) _
  have hB_bd (p : ℝ) (hp : p ∈ B) : ‖z - driftLogSymbol a b p‖ ≤ c / 2 :=
    (by simpa [dist_eq_norm, norm_sub_rev] using
      hδ_ball ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _)) :
      ‖z - driftLogSymbol a b p‖ < c / 2).le
  have hx_dom : x ∈ M.domain := by
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    refine (Lp.memLp x).of_le_mul (c := ‖z‖ + c / 2)
      ((measurable_driftLogSymbol a b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB_meas) (hμs := hB_fin) (c := (1 : ℂ))]
      with p hxp
    by_cases hp : p ∈ B
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((by ring_nf : ‖driftLogSymbol a b p‖ =
        ‖z - (z - driftLogSymbol a b p)‖) ▸ (norm_sub_le _ _).trans
          (add_le_add_right (hB_bd p hp) _)) (norm_nonneg _)
    · rw [hxp, indicator_of_notMem hp, mul_zero, norm_zero]; positivity
  have hupper : ‖z • x - M ⟨x, hx_dom⟩‖ ≤ (c / 2) * ‖x‖ := by
    refine norm_l2_le_of_ae_norm_le (half_pos hc).le ?_
    filter_upwards [Lp.coeFn_sub (z • x) (M ⟨x, hx_dom⟩), Lp.coeFn_smul z x,
      l2MultOp_apply_ae volume (driftLogSymbol a b) ⟨x, hx_dom⟩,
      indicatorConstLp_coeFn (p := 2) (hs := hB_meas) (hμs := hB_fin) (c := (1 : ℂ))]
      with p hsub hsmul hM hxp
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, ← sub_mul, norm_mul]
    by_cases hp : p ∈ B
    · exact mul_le_mul_of_nonneg_right (hB_bd p hp) (norm_nonneg _)
    · rw [hxp, indicator_of_notMem hp, norm_zero, mul_zero, mul_zero]
  nlinarith [(hlower ⟨x, hx_dom⟩).trans hupper]

/-! ### 2. Spectrum, Essential Spectrum, and Fredholm Property for $b \ne 0$ -/

/-- The point spectrum of `complexDriftLogLaplacian a b` is empty for all $a, b \in \mathbb{R}$. -/
theorem pointSpectrum_complexDriftLogLaplacian (a b : ℝ) :
    (complexDriftLogLaplacian a b).pointSpectrum = ∅ := by
  rw [complexDriftLogLaplacian_def,
    LinearPMap.pointSpectrum_eq_of_conj
      (Lp.bochnerPlancherelEquivReal ℂ).symm.toContinuousLinearEquiv
      (LinearPMap.unitaryConj_domain_eq_map _ _)
      (fun x ↦ LinearPMap.unitaryConj_apply_map _ _ x),
    Set.eq_empty_iff_forall_notMem]
  intro z hz
  rw [LinearPMap.mem_pointSpectrum_iff] at hz
  obtain ⟨x, hx0, hMx⟩ := hz
  have hne : ∀ᵐ p ∂(volume : Measure ℝ), driftLogSymbol a b p - z ≠ 0 := by
    have h0 : ∀ᵐ p ∂(volume : Measure ℝ), driftLogSymbol a b p ≠ z := by
      rw [ae_iff]; simp_rw [not_not]; exact measure_levelSet_driftLogSymbol_eq_zero a b z
    exact h0.mono fun _ hp hsub ↦ hp (sub_eq_zero.mp hsub)
  have hsub0 : l2MultOp volume (driftLogSymbol a b) x - z • (x : Lp ℂ 2 volume) = 0 :=
    sub_eq_zero.mpr hMx
  refine hx0 (Lp.ext ?_)
  filter_upwards [Lp.ext_iff.mp hsub0,
    Lp.coeFn_sub (l2MultOp volume (driftLogSymbol a b) x) (z • (x : Lp ℂ 2 volume)),
    l2MultOp_apply_ae volume (driftLogSymbol a b) x,
    Lp.coeFn_smul z (x : Lp ℂ 2 volume),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hne] with p heq hsub hM hsm hz0 hnz
  rw [hsub, Pi.sub_apply, hM, hsm, Pi.smul_apply, smul_eq_mul, ← sub_mul, hz0,
    Pi.zero_apply] at heq
  rw [hz0, Pi.zero_apply]; exact (mul_eq_zero.mp heq).resolve_left hnz

/-- For $b \ne 0$, the spectrum of `complexDriftLogLaplacian a b` equals the nonzero symbol curve
$\{\lambda_{a,b}(p) \mid p \ne 0\}$. -/
theorem spectrum_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).spectrum = (driftLogSymbol a b) '' ({0}ᶜ) := by
  rw [complexDriftLogLaplacian_def,
    LinearPMap.spectrum_eq_of_conj
      (Lp.bochnerPlancherelEquivReal ℂ).symm.toContinuousLinearEquiv
      (LinearPMap.unitaryConj_domain_eq_map _ _)
      (fun x ↦ LinearPMap.unitaryConj_apply_map _ _ x)]
  ext z; rw [LinearPMap.mem_spectrum_iff]
  refine ⟨fun hnot_res ↦ ?_,
    fun ⟨p₀, hp₀, h⟩ ↦ h ▸ notMem_resolventSet_l2MultOp_driftLogSymbol a b hp₀⟩
  by_contra hz_not_mem
  have hnot_cl : z ∉ closure ((driftLogSymbol a b) '' ({0}ᶜ)) := by
    rwa [(isClosed_image_driftLogSymbol a hb).closure_eq]
  rw [Metric.mem_closure_iff] at hnot_cl; push Not at hnot_cl
  obtain ⟨c, hc, hball⟩ := hnot_cl
  have hp_ne : ∀ᵐ p : ℝ ∂(volume : Measure ℝ), p ≠ 0 := by rw [ae_iff]; simp
  exact hnot_res <| mem_resolventSet_l2MultOp_of_ae_lower_bound
    (measurable_driftLogSymbol a b) hc <| hp_ne.mono fun p hp ↦ by
      simpa only [dist_eq_norm, norm_sub_rev] using hball (driftLogSymbol a b p) ⟨p, hp, rfl⟩

/-- For $b \ne 0$, the Fredholm essential spectrum `LinearPMap.essentialSpectrum` of
`complexDriftLogLaplacian a b` equals $\{\lambda_{a,b}(p) \mid p \ne 0\}$. -/
theorem essentialSpectrum_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).essentialSpectrum = (driftLogSymbol a b) '' ({0}ᶜ) := by
  rw [complexDriftLogLaplacian_def, LinearPMap.essentialSpectrum_unitaryConj]
  have hspec : (l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)).spectrum =
      (driftLogSymbol a b) '' ({0}ᶜ) := by
    rw [← LinearPMap.spectrum_eq_of_conj
      (Lp.bochnerPlancherelEquivReal ℂ).symm.toContinuousLinearEquiv
      (LinearPMap.unitaryConj_domain_eq_map _ _)
      (fun x ↦ LinearPMap.unitaryConj_apply_map _ _ x),
      ← complexDriftLogLaplacian_def, spectrum_complexDriftLogLaplacian hb]
  ext z
  rw [mem_essentialSpectrum_l2MultOp_iff_mem_spectrum (volume : Measure ℝ)
    (measurable_driftLogSymbol a b).aemeasurable
    (measure_levelSet_driftLogSymbol_eq_zero a b z), hspec]

private theorem zero_mem_resolventSet_complexDriftLogLaplacian (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (0 : ℂ) ∈ (complexDriftLogLaplacian a b).resolventSet := by
  by_contra hnot
  rcases (spectrum_complexDriftLogLaplacian hb ▸
    (LinearPMap.mem_spectrum_iff _ _).mpr hnot) with ⟨p, hp, h0⟩
  have hpos : 0 < ‖driftLogSymbol a b p‖ :=
    (driftLogLowerBound_pos (a := a) hb).trans_le (driftLogLowerBound_le (a := a) (b := b) hp)
  simp [h0] at hpos

/-- For $b \ne 0$, the genuine real operator `driftLogLaplacian a b` is closed on
$L^2(\mathbb{R}, \mathbb{R})$. -/
theorem isClosed_driftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (driftLogLaplacian a b).IsClosed := by
  let emb : Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ) →
      Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ) :=
    Prod.map (Lp.ofRealL2CLM volume) (Lp.ofRealL2CLM volume)
  have hpre : (((driftLogLaplacian a b).graph :
        Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ))) :
        Set (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ))) =
      emb ⁻¹' (((complexDriftLogLaplacian a b).graph :
        Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) :
        Set (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, emb, Prod.map_apply]
    constructor
    · rintro ⟨u', rfl, rfl⟩
      exact ⟨⟨Lp.ofRealL2CLM volume (u' : Lp ℝ 2 (volume : Measure ℝ)),
        (mem_driftLogLaplacian_domain_iff_complex hb _).mp u'.property⟩, rfl,
        (ofRealL2CLM_driftLogLaplacian hb u').symm⟩
    · rintro ⟨w', hw'1, hw'2⟩
      have hu : u ∈ (driftLogLaplacian a b).domain :=
        (mem_driftLogLaplacian_domain_iff_complex hb u).mpr (hw'1 ▸ w'.property)
      refine ⟨⟨u, hu⟩, rfl, Lp.ofRealL2CLM_injective ?_⟩
      rw [ofRealL2CLM_driftLogLaplacian hb ⟨u, hu⟩,
        show (⟨Lp.ofRealL2CLM volume u, _⟩ : (complexDriftLogLaplacian a b).domain) = w' from
          Subtype.ext hw'1.symm, hw'2]
  change IsClosed (((driftLogLaplacian a b).graph :
      Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ))) :
      Set (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)))
  rw [hpre]
  exact (LinearPMap.isClosed_of_mem_resolventSet
    (zero_mem_resolventSet_complexDriftLogLaplacian a hb)).preimage
    ((Lp.ofRealL2CLM (volume : Measure ℝ)).continuous.prodMap
      (Lp.ofRealL2CLM (volume : Measure ℝ)).continuous)

private theorem bijective_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    Function.Bijective (complexDriftLogLaplacian a b).toFun := by
  have hbij0 := LinearPMap.smul_sub_bijective (zero_mem_resolventSet_complexDriftLogLaplacian a hb)
  have hcomp : ⇑(complexDriftLogLaplacian a b).toFun =
      Neg.neg ∘ fun x : (complexDriftLogLaplacian a b).domain ↦
        (0 : ℂ) • (x : Lp ℂ 2 (volume : Measure ℝ)) - complexDriftLogLaplacian a b x :=
    funext fun x ↦ by
      change complexDriftLogLaplacian a b x = -((0 : ℂ) • (x : Lp ℂ 2 volume) - _)
      rw [zero_smul, zero_sub, neg_neg]
  rw [hcomp]
  exact (Function.Involutive.bijective neg_neg).comp hbij0

/-- For $b \ne 0$, `complexDriftLogLaplacian a b` satisfies `LinearPMap.IsFredholm` on
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem isFredholm_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).IsFredholm :=
  LinearPMap.isFredholm_of_bijective (bijective_complexDriftLogLaplacian hb)

/-- For $b \ne 0$, `complexDriftLogLaplacian a b` satisfies `LinearPMap.IsFredholmShift · 0`. -/
theorem isFredholmShift_zero_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).IsFredholmShift 0 :=
  (LinearPMap.isFredholmShift_zero_iff _).mpr (isFredholm_complexDriftLogLaplacian hb)

/-- For $b \ne 0$, `complexDriftLogLaplacian a b` has unshifted Fredholm index $0$. -/
theorem index_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).index = 0 :=
  LinearPMap.index_eq_zero_of_bijective (bijective_complexDriftLogLaplacian hb)

/-- For $b \ne 0$, `(complexDriftLogLaplacian a b).fredholmIndex 0 = 0`. -/
theorem fredholmIndex_zero_complexDriftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (complexDriftLogLaplacian a b).fredholmIndex 0 = 0 := by
  rw [LinearPMap.fredholmIndex_zero, index_complexDriftLogLaplacian hb]

/-- For $b \ne 0$, the genuine real operator `driftLogLaplacian a b` satisfies
`LinearPMap.IsFredholm` on $L^2(\mathbb{R}, \mathbb{R})$. -/
theorem isFredholm_driftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (driftLogLaplacian a b).IsFredholm :=
  LinearPMap.isFredholm_of_bijective (bijective_driftLogLaplacian hb)

/-- For $b \ne 0$, the genuine real operator `driftLogLaplacian a b` has Fredholm index $0$. -/
theorem index_driftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    (driftLogLaplacian a b).index = 0 :=
  LinearPMap.index_eq_zero_of_bijective (bijective_driftLogLaplacian hb)

/-! ### 3. Contrast Without Transport ($b = 0$) -/

/-- Without the transport term ($b = 0$), the origin belongs to `LinearPMap.essentialSpectrum` of
the driftless Fourier multiplier `complexDriftLogLaplacian a 0`. -/
theorem zero_mem_essentialSpectrum_complexDriftLogLaplacian_zero (a : ℝ) :
    (0 : ℂ) ∈ (complexDriftLogLaplacian a 0).essentialSpectrum := by
  have hsym0 : driftLogSymbol a 0 (Real.exp a) = 0 := by
    rw [driftLogSymbol_def, abs_of_pos (Real.exp_pos a), div_self (Real.exp_ne_zero a),
      Real.log_one]; simp
  rw [complexDriftLogLaplacian_def, LinearPMap.essentialSpectrum_unitaryConj,
    mem_essentialSpectrum_l2MultOp_iff_mem_spectrum (volume : Measure ℝ)
      (measurable_driftLogSymbol a 0).aemeasurable
      (measure_levelSet_driftLogSymbol_eq_zero a 0 0),
    LinearPMap.mem_spectrum_iff, ← hsym0]
  exact notMem_resolventSet_l2MultOp_driftLogSymbol a 0 (Real.exp_ne_zero a)

/-- Contrast without transport ($b = 0$): `complexDriftLogLaplacian a 0` is not a Fredholm shift at
$z = 0$. -/
theorem not_isFredholmShift_zero_complexDriftLogLaplacian_zero (a : ℝ) :
    ¬ (complexDriftLogLaplacian a 0).IsFredholmShift 0 := by
  rw [← LinearPMap.mem_essentialSpectrum_iff]
  exact zero_mem_essentialSpectrum_complexDriftLogLaplacian_zero a

/-- Contrast without transport ($b = 0$): the driftless logarithmic Schrödinger operator
`complexDriftLogLaplacian a 0` with symbol $\ln(|p|/e^a)$ fails to satisfy `LinearPMap.IsFredholm`
on $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem not_isFredholm_complexDriftLogLaplacian_zero (a : ℝ) :
    ¬ (complexDriftLogLaplacian a 0).IsFredholm := by
  rw [← LinearPMap.isFredholmShift_zero_iff]
  exact not_isFredholmShift_zero_complexDriftLogLaplacian_zero a

end Papers.arxiv_2404_09019

end
