module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2408_10068.Defs
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Characterization of the Support of Deformed Marčenko–Pastur Distributions

Complete characterization of the topological support of the deformed Marčenko–Pastur limiting
spectral measure `limitingMeasure γ A B` (`arXiv:2408.10068`), proved under standard Lean axioms.

## Main declarations & source correspondence

* `draft.tex:543-551`: `tendsto_stieltjesM_of_notMem_support`, `underlineM_of_notMem_support`,
  `hasDerivAt_re_underlineM_of_notMem_support`,
  `strictMonoOn_re_underlineM_of_subset_compl_support`.
* `\label{lemma:existence_extension_calA}` (`draft.tex:570-610`):
  `re_underlineM_mem_extDomainA_of_notMem_support`,
  `shifted_real_notMem_support_of_notMem_support`, `lemma_existence_extension_calA`.
* `\label{eq:extension_main_eq_to_real_line}`, `\label{eq:system_h_m_x}` (`draft.tex:616-640`):
  `IsRealMasterSolution`, `setOf_isRealMasterSolution_eq_image_supportDomainH`.
* `\label{thm:increasing_outside_necessary_sufficient}`, `\label{algo:determination_support_F}`
  (`draft.tex:648-765`): `existsUnique_mem_supportDomainH_of_notMem_support`,
  `deriv_xMap_pos_of_notMem_support`, `notMem_support_and_underlineM_eq_of_deriv_xMap_pos`,
  `support_compl_characterization`, `exists_local_inverse_realStieltjesB_and_deriv_x_wrt_m`,
  `determinedSupport`, `support_limitingMeasure_eq_determinedSupport`.
* `draft.tex:837-856`: `auxP`, `auxQ`, `analyticOnNhd_xMap`, `hasDerivAt_xMap`,
  `iteratedDeriv_two_xMap`, `iteratedDeriv_three_xMap`,
  `iteratedDeriv_three_xMap_neg_of_deriv_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology ComplexConjugate

/-! ### Internal analytical helpers on support complements, local inverses, and `extDomainA` -/

private theorem mem_ball_ofReal_Ioo {a η t : ℝ} (ht : t ∈ Set.Ioo (a - η) (a + η)) :
    (t : ℂ) ∈ Metric.ball (a : ℂ) η := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem ball_ofReal_subset_compl_image_support {μ : Measure ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∉ μ.support) :
    ∃ δ > 0, Metric.ball (x₀ : ℂ) δ ⊆ (algebraMap ℝ ℂ '' μ.support)ᶜ ∧
      ∀ τ ∈ μ.support, ∀ w ∈ Metric.ball (x₀ : ℂ) (δ / 2), δ / 2 ≤ ‖(τ : ℂ) - w‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl x₀ hx₀
  refine ⟨δ, hδ, fun z hz ⟨r, hr, hrz⟩ ↦ ?_, fun τ hτ w hw ↦ ?_⟩
  · have h1 : (r : ℂ) = z := by simpa [Complex.coe_algebraMap] using hrz
    exact hball (by
      simpa [Metric.mem_ball, Real.dist_eq, Complex.dist_eq, ← h1, ← Complex.ofReal_sub] using hz)
      hr
  · have hτx : δ ≤ |τ - x₀| := not_lt.mp fun hlt ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq]) hτ
    have htri := norm_add_le ((τ : ℂ) - w) (w - (x₀ : ℂ))
    have hnorm : ‖(τ : ℂ) - (x₀ : ℂ)‖ = |τ - x₀| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [sub_add_sub_cancel, hnorm] at htri
    linarith [Metric.mem_ball.mp hw, dist_eq_norm w (x₀ : ℂ)]

private theorem analyticAt_resolventTransform_of_notMem_support {μ : Measure ℝ}
    [IsFiniteMeasure μ] {x₀ : ℝ} (hx₀ : x₀ ∉ μ.support) :
    AnalyticAt ℂ (resolventTransform μ) (x₀ : ℂ) := by
  obtain ⟨δ, hδ, hsub, _⟩ := ball_ofReal_subset_compl_image_support hx₀
  exact DifferentiableOn.analyticAt (fun z hz ↦
    (MeasureTheory.hasDerivAt_resolventTransform z
      (hsub hz)).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds (x₀ : ℂ) hδ)

private theorem integral_inv_sq_pos_of_notMem_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : x₀ ∉ μ.support) : 0 < ∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂μ := by
  obtain ⟨δ, hδ, _, hdist⟩ := ball_ofReal_subset_compl_image_support hx₀
  have hmeas := (((measurable_id.sub_const x₀).pow_const 2).inv).aestronglyMeasurable (μ := μ)
  have hint : Integrable (fun τ : ℝ ↦ ((τ - x₀) ^ 2)⁻¹) μ := by
    refine Integrable.mono' (integrable_const (((δ / 2) ^ 2)⁻¹)) hmeas ?_
    filter_upwards [Measure.support_mem_ae] with τ hτ
    have hle : δ / 2 ≤ |τ - x₀| := by
      simpa [← Complex.ofReal_sub] using hdist τ hτ (x₀ : ℂ) (Metric.mem_ball_self (half_pos hδ))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) hle 2).trans_eq (sq_abs _))
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hint]
  have hsub : μ.support ⊆ Function.support (fun τ : ℝ ↦ ((τ - x₀) ^ 2)⁻¹) := fun τ hτ ↦
    Function.mem_support.mpr (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hτ))))
  have hadd := measure_add_measure_compl (μ := μ) (s := μ.support)
    Measure.isClosed_support.measurableSet
  rw [Measure.measure_compl_support, add_zero, measure_univ] at hadd
  exact (show (0 : ENNReal) < μ μ.support by rw [hadd]; exact zero_lt_one).trans_le
    (measure_mono hsub)

private theorem notMem_support_of_tendsto_im_resolventTransform_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {t₀ η : ℝ} (hη : 0 < η)
    (hlim : ∀ t ∈ Set.Ioo (t₀ - η) (t₀ + η),
      Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 0)) :
    t₀ ∉ μ.support := by
  have hderiv : ∀ t ∈ Set.Ioo (t₀ - η) (t₀ + η), HasDerivAt (cdf μ) 0 t := fun t ht ↦ by
    simpa using hasDerivAt_cdf_of_tendsto_im_stieltjes (hlim t ht)
  have heq : cdf μ (t₀ + η / 2) = cdf μ (t₀ - η / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hIic := (Set.Iic_union_Ioc_eq_Iic (a := t₀ - η / 2) (b := t₀ + η / 2) (by linarith)).symm
  have hreal : μ.real (Set.Ioc (t₀ - η / 2) (t₀ + η / 2)) = 0 := by
    rw [cdf_eq_real, cdf_eq_real, hIic,
      measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc] at heq; linarith
  exact Measure.notMem_support_iff_exists.mpr ⟨Set.Ioo (t₀ - η / 2) (t₀ + η / 2),
    Ioo_mem_nhds (by linarith) (by linarith),
    le_antisymm ((measure_mono Set.Ioo_subset_Ioc_self).trans_eq
      ((measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hreal)) bot_le⟩

private theorem probMeasure_eq_dirac_of_support_subset_singleton {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a : ℝ} (hsub : μ.support ⊆ {a}) : μ = Measure.dirac a := by
  ext s hs; rw [Measure.dirac_apply' a hs]
  have hzero : ∀ {t : Set ℝ}, a ∉ t → μ t = 0 := fun hat ↦
    measure_mono_null (show _ ⊆ μ.supportᶜ from
      fun _ hx hsupp ↦ hat ((Set.mem_singleton_iff.mp (hsub hsupp)) ▸ hx))
      Measure.measure_compl_support
  by_cases ha : a ∈ s
  · have hsum := measure_add_measure_compl (μ := μ) hs
    rw [hzero (t := sᶜ) (fun h ↦ h ha), add_zero, measure_univ] at hsum; simp [ha, hsum]
  · simp [ha, hzero ha]

private theorem real_symm_analytic_local_inv {f : ℂ → ℂ} {x₀ y₀ c r₀ : ℝ} (hc : 0 < c)
    (hr₀ : 0 < r₀) (hf₀ : f (x₀ : ℂ) = (y₀ : ℂ)) (hf_an : AnalyticAt ℂ f (x₀ : ℂ))
    (hf_d : HasDerivAt f (c : ℂ) (x₀ : ℂ)) (hf_conj : ∀ z : ℂ, f (conj z) = conj (f z)) :
    ∃ δ > 0, ∃ g : ℂ → ℂ, g (y₀ : ℂ) = (x₀ : ℂ) ∧
      ∀ w ∈ Metric.ball (y₀ : ℂ) δ, ContinuousAt g w ∧ g w ∈ Metric.ball (x₀ : ℂ) r₀ ∧
        f (g w) = w ∧ (0 < w.im → 0 < (g w).im) ∧ (w.im = 0 → (g w).im = 0) := by
  obtain ⟨r₁, hr₁, hr₁_an⟩ := Metric.mem_nhds_iff.mp hf_an.eventually_analyticAt
  obtain ⟨r₂, hr₂, hr₂_d⟩ := Metric.tendsto_nhds_nhds.mp hf_an.deriv.continuousAt.tendsto (c / 2)
    (half_pos hc)
  set r : ℝ := min r₀ (min r₁ r₂); have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have him_ctrl : ∀ z ∈ Metric.ball (x₀ : ℂ) r, |(f z).im - c * z.im| ≤ c / 2 * |z.im| := by
    intro z hz
    let φ : ℂ → ℂ := fun w ↦ f w - (c : ℂ) * w
    have hdiff : ∀ w ∈ Metric.ball (x₀ : ℂ) r, DifferentiableAt ℂ φ w := fun w hw ↦
      (hr₁_an (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
        hw)).differentiableAt.sub ((differentiableAt_id).const_mul (c : ℂ))
    have hbd : ∀ w ∈ Metric.ball (x₀ : ℂ) r, ‖deriv φ w‖ ≤ c / 2 := fun w hw ↦ by
      have hdw := hr₁_an (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)
      have heq : deriv φ w = deriv f w - (c : ℂ) :=
        ((hdw.differentiableAt.hasDerivAt).sub
          (((hasDerivAt_id w).const_mul (c : ℂ)).congr_deriv (mul_one (c : ℂ)))).deriv
      rw [heq]
      have hlt := hr₂_d (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
      rw [hf_d.deriv, Complex.dist_eq] at hlt; exact hlt.le
    have hconj_ball : conj z ∈ Metric.ball (x₀ : ℂ) r := by
      rwa [Metric.mem_ball, dist_eq_norm, ← Complex.conj_ofReal x₀, ← map_sub, Complex.norm_conj,
        ← dist_eq_norm, ← Metric.mem_ball]
    have hmv := (convex_ball (x₀ : ℂ) r).norm_image_sub_le_of_norm_deriv_le hdiff hbd hconj_ball hz
    have hsub1 : φ z - φ (conj z) = (((2 * (φ z).im : ℝ) : ℂ) * I) := by
      have hφc : φ (conj z) = conj (φ z) := by
        dsimp [φ]; rw [hf_conj, map_sub, map_mul, Complex.conj_ofReal]
      rw [hφc]; apply Complex.ext <;> simp [two_mul]
    have hsub2 : z - conj z = (((2 * z.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hsub1, hsub2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_I, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos] at hmv
    have himφ : (φ z).im = (f z).im - c * z.im := by simp [φ]
    rw [← himφ]; linarith
  have hf_strict : HasStrictDerivAt f (c : ℂ) (x₀ : ℂ) := hf_d.deriv ▸ hf_an.hasStrictDerivAt
  let L : ℂ ≃L[ℂ] ℂ :=
    ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hfF : HasStrictFDerivAt f (L : ℂ →L[ℂ] ℂ) (x₀ : ℂ) :=
    hf_strict.hasStrictFDerivAt.congr_fderiv (by ext; simp [L, mul_comm])
  let e := hfF.toOpenPartialHomeomorph f
  have hcoe : (e : ℂ → ℂ) = f := hfF.toOpenPartialHomeomorph_coe
  have hy_tgt : (y₀ : ℂ) ∈ e.target := hf₀ ▸ hfF.image_mem_toOpenPartialHomeomorph_target
  have hsymm_pt : e.symm (y₀ : ℂ) = (x₀ : ℂ) := by
    have := e.left_inv hfF.mem_toOpenPartialHomeomorph_source; rwa [hcoe, hf₀] at this
  have hpre : e.symm ⁻¹' Metric.ball (x₀ : ℂ) r ∈ 𝓝 (y₀ : ℂ) :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy_tgt)).preimage_mem_nhds
      (hsymm_pt.symm ▸ Metric.ball_mem_nhds (x₀ : ℂ) hr)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_target.mem_nhds hy_tgt) hpre)
  refine ⟨δ, hδ, e.symm, hsymm_pt, fun w hw ↦ ?_⟩
  obtain ⟨hw_tgt, hw_ball⟩ := hball hw
  have hfw : f (e.symm w) = w := hcoe ▸ e.right_inv hw_tgt
  have hctrl := him_ctrl (e.symm w) hw_ball; rw [hfw] at hctrl
  refine ⟨e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw_tgt),
    Metric.ball_subset_ball (min_le_left _ _) hw_ball, hfw, fun hw_im ↦ ?_, fun hw_im ↦ ?_⟩
  · by_contra hle; push Not at hle
    have := abs_le.mp hctrl; rw [abs_of_nonpos hle] at this; linarith
  · have hle : c * |(e.symm w).im| ≤ c / 2 * |(e.symm w).im| := by
      simpa [hw_im, abs_mul, abs_of_pos hc] using hctrl
    exact abs_eq_zero.mp (by nlinarith [abs_nonneg (e.symm w).im])

private theorem exists_ball_bound_of_mem_extDomainA {A : Measure ℝ} {m₀ : ℝ}
    (hm₀ : m₀ ∈ extDomainA A) :
    ∃ r > 0, ∃ M > 0, ∀ w ∈ Metric.ball (m₀ : ℂ) r, ∀ u ∈ A.support,
      ‖(u : ℂ) / (1 + (u : ℂ) * w)‖ ≤ M ∧ 1 + (u : ℂ) * w ≠ 0 := by
  rcases mem_extDomainA_iff.mp hm₀ with ⟨rfl, hcomp⟩ | ⟨hne, hnotMem⟩
  · obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall 0
    set R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨1 / (2 * R), by positivity, 2 * R, by positivity, fun w hw u hu ↦ ?_⟩
    have huR : |u| ≤ R :=
      ((by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hu) :
        |u| ≤ R₀)).trans (le_max_left _ _)
    rw [Complex.ofReal_zero, Metric.mem_ball, dist_zero_right] at hw
    have hmul : ‖(u : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul huR hw.le (norm_nonneg _) hR.le).trans_eq (by field_simp [hR.ne'])
    have htri := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    exact ⟨by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]; nlinarith,
      norm_pos_iff.mp (by linarith)⟩
  have hm₀_pos : 0 < |m₀| := abs_pos.mpr hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl (-m₀⁻¹) hnotMem
  refine ⟨min (|m₀| / 4) (|m₀| ^ 2 * δ / 4), lt_min (by positivity) (by positivity),
    max (4 / |m₀|) (4 / (|m₀| ^ 2 * δ)),
    lt_of_lt_of_le (div_pos (by positivity) hm₀_pos) (le_max_left _ _), fun w hw u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_norm : 3 * |m₀| / 4 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (m₀ : ℂ) ((m₀ : ℂ) - w)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    linarith [hw.trans_le (min_le_left _ _)]
  by_cases hu_big : 2 / |m₀| ≤ |u|
  · have hu_pos : 0 < |u| := lt_of_lt_of_le (by positivity) hu_big
    have h := norm_sub_norm_le ((u : ℂ) * w) (-1 : ℂ)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at h
    have h1 : 1 ≤ |u| * (|m₀| / 2) := by linarith [(div_le_iff₀ hm₀_pos).mp hu_big]
    have hden : |u| * (|m₀| / 4) ≤ ‖1 + (u : ℂ) * w‖ := by
      linarith [mul_le_mul_of_nonneg_left hw_norm hu_pos.le]
    refine ⟨(?_ : ‖(u : ℂ) / (1 + (u : ℂ) * w)‖ ≤ 4 / |m₀|).trans (le_max_left _ _),
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden)⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
    exact (by field_simp [hm₀_pos.ne'] : |u| = 4 / |m₀| * (|u| * (|m₀| / 4))).trans_le
      (mul_le_mul_of_nonneg_left hden (by positivity))
  · push Not at hu_big
    have hu_dist : δ ≤ |u + m₀⁻¹| := not_lt.mp fun hlt ↦
      hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]) hu
    have hbase : |m₀| * δ ≤ ‖1 + (u : ℂ) * (m₀ : ℂ)‖ := by
      rw [show (1 : ℂ) + (u : ℂ) * (m₀ : ℂ) = ((m₀ * (u + m₀⁻¹) : ℝ) : ℂ) by
        push_cast; field_simp [hne]; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hu_dist hm₀_pos.le
    have hpert : ‖(u : ℂ) * (w - (m₀ : ℂ))‖ ≤ |m₀| * δ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hu_big.le (hw.le.trans (min_le_right _ _)) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hm₀_pos.ne']; ring)
    have htri := norm_sub_norm_le (1 + (u : ℂ) * (m₀ : ℂ)) (-((u : ℂ) * (w - (m₀ : ℂ))))
    rw [show 1 + (u : ℂ) * (m₀ : ℂ) - -((u : ℂ) * (w - (m₀ : ℂ))) = 1 + (u : ℂ) * w by ring,
      norm_neg] at htri
    have hden : |m₀| * δ / 2 ≤ ‖1 + (u : ℂ) * w‖ := by linarith
    refine ⟨(?_ : ‖(u : ℂ) / (1 + (u : ℂ) * w)‖ ≤ 4 / (|m₀| ^ 2 * δ)).trans (le_max_right _ _),
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden)⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    exact hu_big.le.trans ((by field_simp [hm₀_pos.ne', hδ.ne']; ring :
      2 / |m₀| = 4 / (|m₀| ^ 2 * δ) * (|m₀| * δ / 2)).trans_le
      (mul_le_mul_of_nonneg_left hden (by positivity)))

private theorem analyticAt_integral_pow_of_deriv_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : ℝ → ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) (c : ℂ)
    (hmeas : ∀ w, AEStronglyMeasurable (fun x ↦ g x w) μ)
    (hbd : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z₀ r, ‖g x w‖ ≤ M)
    (hder : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z₀ r, HasDerivAt (g x) (c * g x w ^ 2) w)
    {k : ℕ} (hk : 1 ≤ k) :
    AnalyticAt ℂ (fun w ↦ ∫ x, g x w ^ k ∂μ) z₀ ∧
      HasDerivAt (fun w ↦ ∫ x, g x w ^ k ∂μ) (c * (k : ℂ) * ∫ x, g x z₀ ^ (k + 1) ∂μ) z₀ := by
  have hderiv_ball : ∀ w₀ ∈ Metric.ball z₀ r,
      HasDerivAt (fun w ↦ ∫ x, g x w ^ k ∂μ) (c * (k : ℂ) * ∫ x, g x w₀ ^ (k + 1) ∂μ) w₀ :=
    fun w₀ hw₀ ↦ by
      have hint : Integrable (fun x ↦ g x w₀ ^ k) μ :=
        Integrable.mono' (integrable_const (|M| ^ k)) ((hmeas w₀).pow k) (by
          filter_upwards [hbd] with x hx
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hx w₀ hw₀).trans (le_abs_self M)) k)
      have hbound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z₀ r,
          ‖c * (k : ℂ) * g x w ^ (k + 1)‖ ≤ ‖c‖ * (k : ℝ) * |M| ^ (k + 1) := by
        filter_upwards [hbd] with x hx w hw
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ((hx w hw).trans (le_abs_self M)) (k + 1))
          (by positivity)
      have hpt : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z₀ r,
          HasDerivAt (fun w ↦ g x w ^ k) (c * (k : ℂ) * g x w ^ (k + 1)) w := by
        filter_upwards [hder] with x hx w hw
        refine ((hx w hw).fun_pow k).congr_deriv ?_
        have hk1 : g x w ^ (k + 1) = g x w ^ (k - 1) * g x w ^ 2 := by
          rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
        rw [hk1]; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hw₀)
        (Eventually.of_forall fun w ↦ (hmeas w).pow k) hint
        (((hmeas w₀).pow (k + 1)).const_mul _) hbound (integrable_const _) hpt).2.congr_deriv
        (integral_const_mul _ _)
  exact ⟨DifferentiableOn.analyticAt
      (fun w hw ↦ (hderiv_ball w hw).differentiableAt.differentiableWithinAt)
      (Metric.ball_mem_nhds z₀ hr),
    hderiv_ball z₀ (Metric.mem_ball_self hr)⟩

private noncomputable def complexAuxP (A : Measure ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, (u : ℂ) ^ k / (1 + (u : ℂ) * w) ^ k ∂A

private theorem analyticAt_complexAuxP {A : Measure ℝ} [IsFiniteMeasure A] {m₀ : ℝ}
    (hm₀ : m₀ ∈ extDomainA A) {k : ℕ} (hk : 1 ≤ k) :
    AnalyticAt ℂ (complexAuxP A k) (m₀ : ℂ) ∧
      HasDerivAt (complexAuxP A k) (-(k : ℂ) * complexAuxP A (k + 1) (m₀ : ℂ)) (m₀ : ℂ) := by
  obtain ⟨r, hr, M, _, hbd⟩ := exists_ball_bound_of_mem_extDomainA hm₀
  have hmain := analyticAt_integral_pow_of_deriv_sq (μ := A)
    (g := fun u w ↦ (u : ℂ) / (1 + (u : ℂ) * w)) hr (-1 : ℂ)
    (fun w ↦ (Complex.measurable_ofReal.div
      (measurable_const.add (Complex.measurable_ofReal.mul_const w))).aestronglyMeasurable)
    (by filter_upwards [Measure.support_mem_ae] with u hu w hw; exact (hbd w hw u hu).1)
    (by filter_upwards [Measure.support_mem_ae] with u hu w hw
        have hne := (hbd w hw u hu).2
        refine ((hasDerivAt_const w (u : ℂ)).div
          (by simpa using ((hasDerivAt_id w).const_mul (u : ℂ)).const_add 1) hne).congr_deriv ?_
        field_simp [hne]; ring) hk
  have heq : (fun w ↦ ∫ u : ℝ, ((u : ℂ) / (1 + (u : ℂ) * w)) ^ k ∂A) = complexAuxP A k := by
    ext w; dsimp [complexAuxP]; exact integral_congr_ae (ae_of_all _ fun _ ↦ div_pow ..)
  have heq' : -(1 : ℂ) * (k : ℂ) * ∫ u : ℝ, ((u : ℂ) / (1 + (u : ℂ) * (m₀ : ℂ))) ^ (k + 1) ∂A =
      -(k : ℂ) * complexAuxP A (k + 1) (m₀ : ℂ) := by
    dsimp [complexAuxP]; simp_rw [← div_pow]; ring
  rw [heq] at hmain; exact ⟨hmain.1, heq' ▸ hmain.2⟩

private theorem complexAuxP_ofReal (A : Measure ℝ) (k : ℕ) (m : ℝ) :
    complexAuxP A k (m : ℂ) = ((∫ u : ℝ, u ^ k / (1 + u * m) ^ k ∂A : ℝ) : ℂ) :=
  (integral_congr_ae (ae_of_all _ fun u ↦ by
    change _ = ((u ^ k / (1 + u * m) ^ k : ℝ) : ℂ); push_cast; rfl)).trans _root_.integral_ofReal

private theorem complexAuxP_conj (A : Measure ℝ) (k : ℕ) (w : ℂ) :
    complexAuxP A k (conj w) = conj (complexAuxP A k w) := by
  dsimp [complexAuxP]; rw [← integral_conj (μ := A)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  rw [map_div₀, map_pow, map_pow, map_add, map_one, map_mul, Complex.conj_ofReal]

private noncomputable def complexAuxQ (B : Measure ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∫ τ : ℝ, (((τ : ℂ) - w) ^ k)⁻¹ ∂B

private theorem analyticAt_complexAuxQ {B : Measure ℝ} [IsFiniteMeasure B] {h₀ : ℝ}
    (hh₀ : h₀ ∉ B.support) {k : ℕ} (hk : 1 ≤ k) :
    AnalyticAt ℂ (complexAuxQ B k) (h₀ : ℂ) ∧
      HasDerivAt (complexAuxQ B k) ((k : ℂ) * complexAuxQ B (k + 1) (h₀ : ℂ)) (h₀ : ℂ) := by
  obtain ⟨δ, hδ, _, hdist⟩ := ball_ofReal_subset_compl_image_support hh₀
  set r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hmain := analyticAt_integral_pow_of_deriv_sq (μ := B) (g := fun τ w ↦ ((τ : ℂ) - w)⁻¹)
    hr (1 : ℂ) (fun w ↦ (Complex.measurable_ofReal.sub_const w).inv.aestronglyMeasurable)
    (by filter_upwards [Measure.support_mem_ae] with τ hτ w hw
        rw [norm_inv]; exact inv_anti₀ hr (hdist τ hτ w hw))
    (by filter_upwards [Measure.support_mem_ae] with τ hτ w hw
        have hne : (τ : ℂ) - w ≠ 0 := fun h0 ↦ by
          have := hdist τ hτ w hw; rw [h0, norm_zero] at this; linarith
        refine (((HasDerivAt.const_sub (τ : ℂ) (hasDerivAt_id w)).inv hne)).congr_deriv ?_
        change -((-1) : ℂ) / ((τ : ℂ) - w) ^ 2 = _; field_simp [hne]) hk
  have heq : (fun w ↦ ∫ τ : ℝ, (((τ : ℂ) - w)⁻¹) ^ k ∂B) = complexAuxQ B k := by
    ext w; dsimp [complexAuxQ]; exact integral_congr_ae (ae_of_all _ fun _ ↦ inv_pow ..)
  have heq' : (1 : ℂ) * (k : ℂ) * ∫ τ : ℝ, (((τ : ℂ) - (h₀ : ℂ))⁻¹) ^ (k + 1) ∂B =
      (k : ℂ) * complexAuxQ B (k + 1) (h₀ : ℂ) := by
    dsimp [complexAuxQ]; simp_rw [← inv_pow]; ring
  rw [heq] at hmain; exact ⟨hmain.1, heq' ▸ hmain.2⟩

private theorem complexAuxQ_ofReal (B : Measure ℝ) (k : ℕ) (h : ℝ) :
    complexAuxQ B k (h : ℂ) = ((∫ τ : ℝ, ((τ - h) ^ k)⁻¹ ∂B : ℝ) : ℂ) :=
  (integral_congr_ae (ae_of_all _ fun τ ↦ by
    change _ = ((((τ - h) ^ k)⁻¹ : ℝ) : ℂ); push_cast; rfl)).trans _root_.integral_ofReal

private theorem hasDerivAt_re_of_complex {f_C : ℂ → ℂ} {f_R : ℝ → ℝ} {d : ℝ} {x₀ : ℝ}
    (hC : HasDerivAt f_C (d : ℂ) (x₀ : ℂ)) (heq : ∀ x : ℝ, (f_C (x : ℂ)).re = f_R x) :
    HasDerivAt f_R d x₀ :=
  funext heq ▸ (by simpa using ((Complex.reCLM.hasFDerivAt.comp (x₀ : ℂ)
    (hC.hasFDerivAt.restrictScalars ℝ)).comp x₀ Complex.ofRealCLM.hasFDerivAt).hasDerivAt :
    HasDerivAt ((Complex.reCLM ∘ f_C) ∘ Complex.ofReal) d x₀)

/-! ### Stieltjes transform outside the support of `limitingMeasure` -/

private theorem stieltjesM_ofReal_eq_of_notMem_support (γ : ℝ) (A B : Measure ℝ) (x : ℝ) :
    stieltjesM γ A B (x : ℂ) = ((∫ τ : ℝ, (τ - x)⁻¹ ∂limitingMeasure γ A B : ℝ) : ℂ) := by
  rw [stieltjesM_apply, resolventTransform_apply]
  exact (integral_congr_ae (ae_of_all _ fun τ ↦ by
    change resolvent (R := ℝ) (x : ℂ) τ = (((τ - x)⁻¹ : ℝ) : ℂ)
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap])).trans _root_.integral_ofReal

private theorem hasDerivAt_stieltjesM_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    HasDerivAt (stieltjesM γ A B)
      (((∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B : ℝ) : ℂ)) (x₀ : ℂ) := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ
  have hnotMem : (x₀ : ℂ) ∉ algebraMap ℝ ℂ '' (limitingMeasure γ A B).support := by
    rintro ⟨r, hr, hrz⟩
    exact hx₀ (Complex.ofReal_inj.mp (by simpa [Complex.coe_algebraMap] using hrz) ▸ hr)
  rw [stieltjesM_def]
  refine (MeasureTheory.hasDerivAt_resolventTransform (x₀ : ℂ) hnotMem).congr_deriv ?_
  exact (integral_congr_ae (ae_of_all _ fun τ ↦ by
    change resolvent (R := ℝ) (x₀ : ℂ) τ ^ 2 = ((((τ - x₀) ^ 2)⁻¹ : ℝ) : ℂ)
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow])).trans
    _root_.integral_ofReal

/-- Outside `(limitingMeasure γ A B).support`, `stieltjesM γ A B` converges along the open upper
half-plane to the real integral `∫ (τ - x₀)⁻¹ dF(τ)`. -/
theorem tendsto_stieltjesM_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ))
      (𝓝 ((∫ τ : ℝ, (τ - x₀)⁻¹ ∂limitingMeasure γ A B : ℝ) : ℂ)) := by
  rw [← stieltjesM_ofReal_eq_of_notMem_support γ A B x₀]
  exact (hasDerivAt_stieltjesM_of_notMem_support hγ hx₀).continuousAt.continuousWithinAt

/-- Outside `(limitingMeasure γ A B).support`, `underlineM γ A B x₀` is real and equals
`∫ (τ - x₀)⁻¹ dF(τ)`. -/
theorem underlineM_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    underlineM γ A B x₀ = ((∫ τ : ℝ, (τ - x₀)⁻¹ ∂limitingMeasure γ A B : ℝ) : ℂ) ∧
      (underlineM γ A B x₀).im = 0 :=
  have heq := underlineM_eq_of_tendsto (tendsto_stieltjesM_of_notMem_support hγ hx₀)
  ⟨heq, by simp [heq]⟩

/-- Outside `(limitingMeasure γ A B).support`, the real part of `underlineM γ A B` has strictly
positive derivative `∫ ((τ - x₀) ^ 2)⁻¹ dF(τ) > 0` at `x₀`. -/
theorem hasDerivAt_re_underlineM_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    HasDerivAt (fun x : ℝ ↦ (underlineM γ A B x).re)
      (∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B) x₀ ∧
      0 < ∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ
  have hev : (fun x : ℝ ↦ (stieltjesM γ A B (x : ℂ)).re) =ᶠ[𝓝 x₀]
      fun x : ℝ ↦ (underlineM γ A B x).re := by
    filter_upwards [Measure.isClosed_support.isOpen_compl.mem_nhds hx₀] with x hx
    rw [(underlineM_of_notMem_support hγ hx).1, stieltjesM_ofReal_eq_of_notMem_support]
  exact ⟨(hasDerivAt_re_of_complex (hasDerivAt_stieltjesM_of_notMem_support hγ hx₀)
    fun _ ↦ rfl).congr_of_eventuallyEq hev.symm, integral_inv_sq_pos_of_notMem_support hx₀⟩

/-- On any open interval `Set.Ioo a b` disjoint from `(limitingMeasure γ A B).support`,
`x ↦ (underlineM γ A B x).re` is strictly increasing. -/
theorem strictMonoOn_re_underlineM_of_subset_compl_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {a b : ℝ}
    (hsub : Set.Ioo a b ⊆ (limitingMeasure γ A B).supportᶜ) :
    StrictMonoOn (fun x : ℝ ↦ (underlineM γ A B x).re) (Set.Ioo a b) :=
  strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (fun x hx ↦ (hasDerivAt_re_underlineM_of_notMem_support hγ
      (hsub hx)).1.continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [interior_Ioo] at hx
    have hd := hasDerivAt_re_underlineM_of_notMem_support hγ (hsub hx)
    exact hd.1.deriv ▸ hd.2

/-! ### Boundary extension to `extDomainA A` and avoidance of `B.support` -/

private theorem im_resolventTransform_neg_inv_le {A : Measure ℝ} [IsProbabilityMeasure A]
    {m₀ : ℝ} (hm₀ : m₀ ≠ 0) {m : ℂ} (hm_im : 0 < m.im) (hm_cl : ‖m - (m₀ : ℂ)‖ ≤ |m₀| / 2) :
    (resolventTransform A (-m⁻¹)).im ≤
      m.im * (16 + 4 * m₀ ^ 2 * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A) := by
  have hm_ne : m ≠ 0 := fun h ↦ by simp [h] at hm_im
  have hm_norm : ‖m‖ ≤ 3 * |m₀| / 2 := by
    have htri := norm_add_le (m₀ : ℂ) (m - (m₀ : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
  have hm₀_pos : 0 < |m₀| := abs_pos.mpr hm₀
  have h1u_ne : ∀ u : ℝ, 1 + (u : ℂ) * m ≠ 0 := fun u h0 ↦ by
    rcases eq_or_ne u 0 with rfl | hu; · simp at h0
    · exact mul_ne_zero hu hm_im.ne' (by simpa using congrArg Complex.im h0)
  have hker : ∀ u : ℝ, (-m⁻¹).im / ((u - (-m⁻¹).re) ^ 2 + (-m⁻¹).im ^ 2) =
      m.im * (‖1 + (u : ℂ) * m‖ ^ 2)⁻¹ := fun u ↦ by
    have hns : (u - (-m⁻¹).re) ^ 2 + (-m⁻¹).im ^ 2 = ‖(u : ℂ) - (-m⁻¹)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hdiff : (u : ℂ) - (-m⁻¹) = (1 + (u : ℂ) * m) / m := by field_simp [hm_ne]; ring
    have him_inv : (-m⁻¹).im = m.im / ‖m‖ ^ 2 := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]
    rw [hns, hdiff, norm_div, div_pow, him_inv]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_ne)]
  have hpt : ∀ u : ℝ, (‖1 + (u : ℂ) * m‖ ^ 2)⁻¹ ≤
      16 + 4 * m₀ ^ 2 * (u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) := fun u ↦ by
    have hnn : 0 ≤ 4 * m₀ ^ 2 * (u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) := by positivity
    by_cases hu : |u| ≤ (2 * |m₀|)⁻¹
    · have hmul : ‖(u : ℂ) * m‖ ≤ 3 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hu hm_norm (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hm₀_pos.ne']; ring)
      have htri := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * m))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / 16)
        (by nlinarith : 1 / 16 ≤ ‖1 + (u : ℂ) * m‖ ^ 2)
      norm_num at hinv; linarith
    · push Not at hu
      have h1 : 1 ≤ 2 * |m₀| * |u| := mul_comm |u| (2 * |m₀|) ▸
        ((inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 2 * |m₀|)).mp hu).le
      have hsq1 : 1 ≤ 4 * m₀ ^ 2 * u ^ 2 := (by nlinarith : (1 : ℝ) ≤ (2 * |m₀| * |u|) ^ 2).trans_eq
        (by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring)
      have hdiv := div_le_div_of_nonneg_right hsq1 (sq_nonneg ‖1 + (u : ℂ) * m‖)
      rw [one_div, mul_div_assoc] at hdiv; linarith
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) A := by
    refine Integrable.of_bound (((continuous_pow 2).div ((continuous_norm.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).pow 2)
      fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (h1u_ne u)))).aestronglyMeasurable
      ((m.im⁻¹) ^ 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (h1u_ne u)) 2)]
    have him_le : |u| * m.im ≤ ‖1 + (u : ℂ) * m‖ :=
      (by simp [abs_mul, abs_of_pos hm_im] : |(1 + (u : ℂ) * m).im| = |u| * m.im) ▸
        Complex.abs_im_le_norm _
    have hsq_le : u ^ 2 * m.im ^ 2 ≤ ‖1 + (u : ℂ) * m‖ ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) him_le 2
    exact (by field_simp [hm_im.ne'] : u ^ 2 = (m.im⁻¹) ^ 2 * (u ^ 2 * m.im ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have hint_rhs : Integrable (fun u : ℝ ↦ 16 + 4 * m₀ ^ 2 * (u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2)) A :=
    (integrable_const 16).add (hint_sq.const_mul (4 * m₀ ^ 2))
  have hint_lhs : Integrable (fun u : ℝ ↦ (‖1 + (u : ℂ) * m‖ ^ 2)⁻¹) A :=
    Integrable.mono' hint_rhs
      (((continuous_norm.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).pow 2).inv₀
        fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (h1u_ne u))).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt u)
  rw [MeasureTheory.im_resolventTransform, integral_congr_ae (ae_of_all _ hker), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((integral_mono hint_lhs hint_rhs hpt).trans_eq ?_) hm_im.le
  rw [integral_add (f := fun _ ↦ (16 : ℝ)) (integrable_const 16) (hint_sq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

private theorem neg_inv_re_underlineM_notMem_support_of_ne_zero {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) (hm₀ : (underlineM γ A B x₀).re ≠ 0) :
    -((underlineM γ A B x₀).re)⁻¹ ∉ A.support := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ.le
  set m₀ : ℝ := (underlineM γ A B x₀).re; have hm₀_pos : 0 < |m₀| := abs_pos.mpr hm₀
  obtain ⟨δ_F, hδ_F, hsub_F, _⟩ := ball_ofReal_subset_compl_image_support hx₀
  have han_m : AnalyticAt ℂ (stieltjesM γ A B) (x₀ : ℂ) := by
    rw [stieltjesM_def]; exact analyticAt_resolventTransform_of_notMem_support hx₀
  have hm_pt : stieltjesM γ A B (x₀ : ℂ) = (m₀ : ℂ) := by
    rw [stieltjesM_ofReal_eq_of_notMem_support]
    exact congrArg Complex.ofReal
      (by dsimp [m₀]; rw [(underlineM_of_notMem_support hγ.le hx₀).1]; simp)
  obtain ⟨r₁, hr₁, hball_m⟩ := Metric.tendsto_nhds_nhds.mp han_m.continuousAt.tendsto (|m₀| / 2)
    (half_pos hm₀_pos)
  set c₀ : ℝ := |m₀| / 2
  have hm_close : ∀ z ∈ Metric.ball (x₀ : ℂ) (min δ_F r₁),
      ‖stieltjesM γ A B z - (m₀ : ℂ)‖ ≤ |m₀| / 2 ∧ c₀ ≤ ‖stieltjesM γ A B z‖ := fun z hz ↦ by
    have hlt := hball_m (Metric.ball_subset_ball (min_le_right _ _) hz)
    rw [hm_pt, dist_eq_norm] at hlt
    have htri := norm_sub_norm_le (m₀ : ℂ) ((m₀ : ℂ) - stieltjesM γ A B z)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at htri
    exact ⟨hlt.le, by linarith [show c₀ = |m₀| / 2 from rfl]⟩
  have hd_f : HasDerivAt (fun z : ℂ ↦ -(stieltjesM γ A B z)⁻¹)
      ((((∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B) / m₀ ^ 2 : ℝ) : ℂ)) (x₀ : ℂ) :=
    (((hasDerivAt_stieltjesM_of_notMem_support hγ.le hx₀).inv
      (hm_pt ▸ Complex.ofReal_ne_zero.mpr hm₀)).neg).congr_deriv (by rw [hm_pt]; push_cast; ring)
  obtain ⟨δ, hδ, g, _, hg⟩ := real_symm_analytic_local_inv (f := fun z ↦ -(stieltjesM γ A B z)⁻¹)
    (y₀ := -m₀⁻¹)
    (div_pos (hasDerivAt_re_underlineM_of_notMem_support hγ.le hx₀).2 (sq_pos_of_ne_zero hm₀))
    (lt_min hδ_F hr₁) (by simp [hm_pt])
    (han_m.inv (hm_pt ▸ Complex.ofReal_ne_zero.mpr hm₀)).neg hd_f
    fun w ↦ by simp [stieltjesM_conj]
  refine notMem_support_of_tendsto_im_resolventTransform_zero hδ fun t ht ↦ ?_
  have ht_ball : (t : ℂ) ∈ Metric.ball ((-m₀⁻¹ : ℝ) : ℂ) δ := mem_ball_ofReal_Ioo ht
  obtain ⟨hcont_gt, hgt_ball, _, _, hg_real⟩ := hg (t : ℂ) ht_ball
  have hm_gt_im : (stieltjesM γ A B (g (t : ℂ))).im = 0 := by
    have hgr : g (t : ℂ) = ((g (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hg_real rfl])
    rw [hgr, stieltjesM_ofReal_eq_of_notMem_support, Complex.ofReal_im]
  have hcont_m_gt : ContinuousAt (stieltjesM γ A B) (g (t : ℂ)) := by
    rw [stieltjesM_def]
    exact (MeasureTheory.hasDerivAt_resolventTransform (g (t : ℂ))
      (hsub_F (Metric.ball_subset_ball (min_le_left _ _) hgt_ball))).continuousAt
  set C_bd : ℝ := 16 + 4 * m₀ ^ 2 / (γ * c₀ ^ 2)
  have hlim_upper : Tendsto (fun ζ : ℂ ↦ (stieltjesM γ A B (g ζ)).im * C_bd)
      (𝓝[{ζ : ℂ | 0 < ζ.im}] (t : ℂ)) (𝓝 0) := by
    simpa [hm_gt_im] using ((Complex.continuous_im.continuousAt.comp
      (hcont_m_gt.comp hcont_gt)).tendsto.mono_left nhdsWithin_le_nhds).mul_const C_bd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (by filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact (MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero A) hζ).le) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball),
    self_mem_nhdsWithin] with ζ hζ_ball hζ_im
  obtain ⟨_, hgz_ball, hfgz, hgz_im_imp, _⟩ := hg ζ hζ_ball
  have hgz_im : 0 < (g ζ).im := hgz_im_imp hζ_im
  obtain ⟨hm_cl, hm_lb⟩ := hm_close (g ζ) hgz_ball
  have hm_im : 0 < (stieltjesM γ A B (g ζ)).im := im_stieltjesM_pos hγ.le hgz_im
  have hc₀ : 0 < c₀ := half_pos hm₀_pos
  have hα_ge : c₀ ^ 2 ≤ alphaDiag γ A B (g ζ) := by
    have hsq := pow_le_pow_left₀ hc₀.le
      (hm_lb.trans (norm_stieltjesM_le_sqrt_alphaDiag hγ.le hgz_im)) 2
    rwa [Real.sq_sqrt (alphaDiag_pos hγ.le hgz_im).le] at hsq
  have hβ_le : betaDiag γ A B (g ζ) ≤ 1 / c₀ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hc₀ 2), mul_comm]
    exact (mul_le_mul_of_nonneg_right hα_ge (betaDiag_nonneg hγ.le)).trans
      (alphaDiag_mul_betaDiag_lt_one hγ.le hgz_im).le
  have hint_le : (∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B (g ζ)‖ ^ 2 ∂A) ≤
      1 / (γ * c₀ ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ (pow_pos hc₀ 2)),
      show (∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B (g ζ)‖ ^ 2 ∂A) * (γ * c₀ ^ 2) =
        betaDiag γ A B (g ζ) * c₀ ^ 2 by rw [betaDiag_apply]; ring]
    exact (mul_le_mul_of_nonneg_right hβ_le (sq_nonneg c₀)).trans_eq (by field_simp [hc₀.ne'])
  calc (resolventTransform A ζ).im
      = (resolventTransform A (-(stieltjesM γ A B (g ζ))⁻¹)).im :=
          congrArg (fun z ↦ (resolventTransform A z).im) hfgz.symm
    _ ≤ (stieltjesM γ A B (g ζ)).im *
          (16 + 4 * m₀ ^ 2 * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B (g ζ)‖ ^ 2 ∂A) :=
        im_resolventTransform_neg_inv_le hm₀ hm_im hm_cl
    _ ≤ (stieltjesM γ A B (g ζ)).im * C_bd := by
        refine mul_le_mul_of_nonneg_left ?_ hm_im.le
        have := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 4 * m₀ ^ 2)
        dsimp [C_bd]
        linarith [show 4 * m₀ ^ 2 * (1 / (γ * c₀ ^ 2)) = 4 * m₀ ^ 2 / (γ * c₀ ^ 2) by ring]

/-- Outside `(limitingMeasure γ A B).support`, the real boundary Stieltjes value
`(underlineM γ A B x₀).re` belongs to `extDomainA A`. -/
theorem re_underlineM_mem_extDomainA_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    (underlineM γ A B x₀).re ∈ extDomainA A := by
  by_cases hm₀ : (underlineM γ A B x₀).re = 0
  · refine mem_extDomainA_iff.mpr (Or.inl ⟨hm₀, ?_⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl x₀ hx₀
    have hIoo : Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ (limitingMeasure γ A B).supportᶜ := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
        by linarith [hx.2]⟩)
    let m : ℝ → ℝ := fun x ↦ (underlineM γ A B x).re
    have hmono := strictMonoOn_re_underlineM_of_subset_compl_support (A := A) (B := B) hγ.le hIoo
    have hcont : ContinuousOn m (Set.Ioo (x₀ - ε) (x₀ + ε)) := fun x hx ↦
      (hasDerivAt_re_underlineM_of_notMem_support hγ.le
        (hIoo hx)).1.continuousAt.continuousWithinAt
    let x₁ : ℝ := x₀ - ε / 2; let x₂ : ℝ := x₀ + ε / 2
    have hm₁ : m x₁ < 0 := hm₀ ▸ hmono ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
      ⟨by linarith, by linarith⟩ (by dsimp [x₁]; linarith)
    have hm₂ : 0 < m x₂ := hm₀ ▸ hmono ⟨by linarith, by linarith⟩
      ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩ (by dsimp [x₂]; linarith)
    refine (isCompact_Icc (a := -(m x₂)⁻¹) (b := -(m x₁)⁻¹)).of_isClosed_subset
      Measure.isClosed_support fun y hy ↦ ⟨?_, ?_⟩
    · by_contra hy_lt; push Not at hy_lt
      have hy_neg : y < 0 := hy_lt.trans (neg_neg_of_pos (inv_pos.mpr hm₂))
      have hinv : -y⁻¹ < m x₂ := by
        have hmul : y * m x₂ < -1 := by
          simpa [inv_mul_cancel₀ hm₂.ne'] using mul_lt_mul_of_pos_right hy_lt hm₂
        exact (show -y⁻¹ = 1 / (-y) by ring).trans_lt ((div_lt_iff₀ (neg_pos.mpr hy_neg)).mpr
          (by linarith))
      have hsub : Set.Icc x₀ x₂ ⊆ Set.Ioo (x₀ - ε) (x₀ + ε) := fun t ht ↦
        ⟨by linarith [ht.1], by have := ht.2; dsimp [x₂] at this; linarith⟩
      obtain ⟨x, hx_Icc, hmx⟩ := intermediate_value_Icc (by dsimp [x₂]; linarith : x₀ ≤ x₂)
        (hcont.mono hsub) ⟨hm₀.trans_le (neg_pos.mpr (inv_lt_zero.mpr hy_neg)).le, hinv.le⟩
      exact neg_inv_re_underlineM_notMem_support_of_ne_zero hγ (hIoo (hsub hx_Icc))
        (by dsimp [m] at hmx ⊢; rw [hmx]; exact neg_ne_zero.mpr (inv_ne_zero hy_neg.ne))
        (by change -(m x)⁻¹ ∈ _; rw [hmx]; field_simp [hy_neg.ne']; exact hy)
    · by_contra hy_gt; push Not at hy_gt
      have hy_pos : 0 < y := (neg_pos.mpr (inv_lt_zero.mpr hm₁)).trans hy_gt
      have hinv : m x₁ < -y⁻¹ := by
        have hmul : 1 < y * (-m x₁) := by
          simpa [inv_mul_cancel₀ hm₁.ne] using mul_lt_mul_of_pos_right hy_gt (neg_pos.mpr hm₁)
        linarith [show -y⁻¹ = -(1 / y) by ring,
          (div_lt_iff₀ hy_pos).mpr (by linarith : 1 < (-m x₁) * y)]
      have hsub : Set.Icc x₁ x₀ ⊆ Set.Ioo (x₀ - ε) (x₀ + ε) := fun t ht ↦
        ⟨by have := ht.1; dsimp [x₁] at this; linarith, by linarith [ht.2]⟩
      obtain ⟨x, hx_Icc, hmx⟩ := intermediate_value_Icc (by dsimp [x₁]; linarith : x₁ ≤ x₀)
        (hcont.mono hsub) ⟨hinv.le, (neg_neg_of_pos (inv_pos.mpr hy_pos)).le.trans_eq hm₀.symm⟩
      exact neg_inv_re_underlineM_notMem_support_of_ne_zero hγ (hIoo (hsub hx_Icc))
        (by dsimp [m] at hmx ⊢; rw [hmx]; exact neg_ne_zero.mpr (inv_ne_zero hy_pos.ne'))
        (by change -(m x)⁻¹ ∈ _; rw [hmx]; field_simp [hy_pos.ne']; exact hy)
  · exact mem_extDomainA_iff.mpr
      (Or.inr ⟨hm₀, neg_inv_re_underlineM_notMem_support_of_ne_zero hγ hx₀ hm₀⟩)

private theorem shifted_real_notMem_support_and_eq_realStieltjesB {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    {x₀ : ℝ} (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    x₀ - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x₀).re) ∂A ∉ B.support ∧
      (underlineM γ A B x₀).re =
        realStieltjesB B (x₀ - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x₀).re) ∂A) := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ.le
  set m₀ : ℝ := (underlineM γ A B x₀).re
  set h₀ : ℝ := x₀ - γ * ∫ u : ℝ, u / (1 + u * m₀) ∂A
  have hm₀_mem : m₀ ∈ extDomainA A := re_underlineM_mem_extDomainA_of_notMem_support hγ hx₀
  have hm_pt : stieltjesM γ A B (x₀ : ℂ) = (m₀ : ℂ) := by
    rw [stieltjesM_ofReal_eq_of_notMem_support]
    exact congrArg Complex.ofReal
      (by dsimp [m₀]; rw [(underlineM_of_notMem_support hγ.le hx₀).1]; simp)
  have hm_an : AnalyticAt ℂ (stieltjesM γ A B) (x₀ : ℂ) := by
    rw [stieltjesM_def]; exact analyticAt_resolventTransform_of_notMem_support hx₀
  obtain ⟨han_P1, hd_P1⟩ := analyticAt_complexAuxP (A := A) hm₀_mem (k := 1) le_rfl
  obtain ⟨δ_F, hδ_F, hsub_F, _⟩ := ball_ofReal_subset_compl_image_support hx₀
  let H : ℂ → ℂ := fun z ↦ z - (γ : ℂ) * complexAuxP A 1 (stieltjesM γ A B z)
  have hH_pt : H (x₀ : ℂ) = (h₀ : ℂ) := by
    dsimp [H]; rw [hm_pt, complexAuxP_ofReal]; simp [h₀, pow_one]
  have hd_m := hasDerivAt_stieltjesM_of_notMem_support (A := A) (B := B) hγ.le hx₀
  have hd_P1' : HasDerivAt (complexAuxP A 1)
      (-((∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A : ℝ) : ℂ)) (stieltjesM γ A B (x₀ : ℂ)) := by
    rw [hm_pt]; simpa [complexAuxP_ofReal] using hd_P1
  set H' : ℝ := 1 + γ * (∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A) *
      (∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B)
  have hH'_pos : 0 < H' := by
    have hiA : 0 ≤ ∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A :=
      integral_nonneg fun u ↦ div_nonneg (sq_nonneg u) (sq_nonneg _)
    have hiF := (hasDerivAt_re_underlineM_of_notMem_support hγ.le hx₀).2
    dsimp [H']; nlinarith [mul_nonneg (mul_nonneg hγ.le hiA) hiF.le]
  have hd_H : HasDerivAt H (H' : ℂ) (x₀ : ℂ) :=
    ((hasDerivAt_id (x₀ : ℂ)).sub ((hd_P1'.comp (x₀ : ℂ) hd_m).const_mul (γ : ℂ))).congr_deriv
      (by dsimp [H']; push_cast; ring)
  have han_H : AnalyticAt ℂ H (x₀ : ℂ) :=
    analyticAt_id.sub (analyticAt_const.mul ((hm_pt ▸ han_P1).comp hm_an))
  have hH_eq_sh : ∀ z : ℂ, H z = shiftedArg γ A B z := fun z ↦ by
    dsimp [H]; rw [shiftedArg_apply]; congr 2; dsimp [complexAuxP]; simp
  obtain ⟨η, hη, g, _, hg⟩ := real_symm_analytic_local_inv (f := H) hH'_pos hδ_F hH_pt han_H hd_H
    fun z ↦ by dsimp [H]; rw [map_sub, map_mul, Complex.conj_ofReal, stieltjesM_conj,
      complexAuxP_conj]
  have hh₀_notMem : h₀ ∉ B.support := by
    refine notMem_support_of_tendsto_im_resolventTransform_zero hη fun t ht ↦ ?_
    have ht_ball : (t : ℂ) ∈ Metric.ball (h₀ : ℂ) η := mem_ball_ofReal_Ioo ht
    obtain ⟨hcont_gt, hgt_ball, _, _, hg_real⟩ := hg (t : ℂ) ht_ball
    have hcont_m_gt : ContinuousAt (stieltjesM γ A B) (g (t : ℂ)) := by
      rw [stieltjesM_def]
      exact (MeasureTheory.hasDerivAt_resolventTransform _ (hsub_F hgt_ball)).continuousAt
    have him_gt : (stieltjesM γ A B (g (t : ℂ))).im = 0 := by
      have hgr : g (t : ℂ) = ((g (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hg_real rfl])
      rw [hgr, stieltjesM_ofReal_eq_of_notMem_support, Complex.ofReal_im]
    have hlim : Tendsto (fun w : ℂ ↦ (stieltjesM γ A B (g w)).im)
        (𝓝[{w : ℂ | 0 < w.im}] (t : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ ↦ (stieltjesM γ A B (g w)).im) (t : ℂ) :=
        Complex.continuous_im.continuousAt.comp (hcont_m_gt.comp hcont_gt)
      rw [← him_gt]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball),
      self_mem_nhdsWithin] with w hw_ball hw_im
    obtain ⟨_, _, hHgw, hgw_im, _⟩ := hg w hw_ball
    have hm_eq := stieltjesM_master_eq (γ := γ) (A := A) (B := B) hγ.le (hgw_im hw_im)
    rw [← hH_eq_sh (g w), hHgw] at hm_eq
    exact congrArg Complex.im hm_eq
  refine ⟨hh₀_notMem, ?_⟩
  have hlim_seq : Tendsto (fun z : ℂ ↦ stieltjesM γ A B z) (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ))
      (𝓝 (m₀ : ℂ)) := by
    have h := tendsto_stieltjesM_of_notMem_support hγ.le hx₀
    rwa [← (underlineM_of_notMem_support hγ.le hx₀).1, show underlineM γ A B x₀ = (m₀ : ℂ) from
      Complex.ext rfl (underlineM_of_notMem_support hγ.le hx₀).2] at h
  have hB_lim : Tendsto (fun z : ℂ ↦ resolventTransform B (H z))
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 (realStieltjesB B h₀ : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ resolventTransform B (H z)) (x₀ : ℂ) :=
      (analyticAt_resolventTransform_of_notMem_support hh₀_notMem).continuousAt.comp_of_eq
        han_H.continuousAt hH_pt
    rw [ofReal_realStieltjesB_eq_resolventTransform, ← hH_pt]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun z : ℂ ↦ stieltjesM γ A B z) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)]
      fun z : ℂ ↦ resolventTransform B (H z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hH_eq_sh z, stieltjesM_master_eq hγ.le hz]
  have hnb := nhdsWithin_im_pos_neBot x₀
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique hlim_seq (hB_lim.congr' hev_eq.symm))

/-- Second part of Lemma 4.1: for `0 < γ` and
`x₀ ∉ (limitingMeasure γ A B).support`, the shifted real point lies outside `B.support`. -/
theorem shifted_real_notMem_support_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    x₀ - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x₀).re) ∂A ∉ B.support :=
  (shifted_real_notMem_support_and_eq_realStieltjesB hγ hx₀).1

/-- Lemma 4.1: outside `(limitingMeasure γ A B).support`,
`(underlineM γ A B x₀).re ∈ extDomainA A` and the shifted real argument lies outside `B.support`. -/
theorem lemma_existence_extension_calA {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    (underlineM γ A B x₀).re ∈ extDomainA A ∧
      x₀ - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x₀).re) ∂A ∉ B.support :=
  ⟨re_underlineM_mem_extDomainA_of_notMem_support hγ hx₀,
    shifted_real_notMem_support_of_notMem_support hγ hx₀⟩

/-! ### Real master equation system and higher derivatives of `xMap` -/

/-- Real master equation system characterizing real pairs `(x, m)` extending the master
equation to the real line. -/
def IsRealMasterSolution (γ : ℝ) (A B : Measure ℝ) (x m : ℝ) : Prop :=
  m ∈ extDomainA A ∧ x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A ∉ B.support ∧
    m = realStieltjesB B (x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A)

/-- Unapplied function identity for `IsRealMasterSolution`. -/
theorem isRealMasterSolution_def (γ : ℝ) (A B : Measure ℝ) : IsRealMasterSolution γ A B =
    fun x m ↦ m ∈ extDomainA A ∧ x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A ∉ B.support ∧
      m = realStieltjesB B (x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A) := by rfl

/-- Expanded equivalence for `IsRealMasterSolution`. -/
@[simp, grind =] theorem isRealMasterSolution_iff {γ : ℝ} {A B : Measure ℝ} {x m : ℝ} :
    IsRealMasterSolution γ A B x m ↔ m ∈ extDomainA A ∧
      x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A ∉ B.support ∧
      m = realStieltjesB B (x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A) := Iff.rfl

/-- Any point `x₀ ∉ (limitingMeasure γ A B).support` produces a real master solution
`(x₀, (underlineM γ A B x₀).re)`. -/
theorem isRealMasterSolution_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    IsRealMasterSolution γ A B x₀ (underlineM γ A B x₀).re :=
  ⟨re_underlineM_mem_extDomainA_of_notMem_support hγ hx₀,
    shifted_real_notMem_support_and_eq_realStieltjesB hγ hx₀⟩

/-- Exact set equality between real master solutions `(x, m)` and the graph
`(xMap γ A B h, realStieltjesB B h)` over `h ∈ supportDomainH A B`. -/
theorem setOf_isRealMasterSolution_eq_image_supportDomainH (γ : ℝ) (A B : Measure ℝ) :
    {p : ℝ × ℝ | IsRealMasterSolution γ A B p.1 p.2} =
      (fun h ↦ (xMap γ A B h, realStieltjesB B h)) '' supportDomainH A B := by
  ext ⟨x, m⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, isRealMasterSolution_iff,
    mem_supportDomainH_iff, Prod.ext_iff, xMap_apply]
  constructor
  · rintro ⟨hmA, hhB, heq⟩
    refine ⟨x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A, ⟨hhB, heq ▸ hmA⟩, ?_, heq.symm⟩
    rw [← heq]; ring
  · rintro ⟨h, ⟨hhB, hmA⟩, hx, hm⟩
    have hshift : x - γ * ∫ u : ℝ, u / (1 + u * m) ∂A = h := by rw [← hx, ← hm]; ring
    exact ⟨hm ▸ hmA, hshift ▸ hhB, hshift ▸ hm.symm⟩

/-- Auxiliary moment integral `P_k(h) = γ ∫ u^k / (1 + u m_B(h))^k dA(u)`. -/
noncomputable def auxP (γ : ℝ) (A B : Measure ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  γ * ∫ u : ℝ, u ^ k / (1 + u * realStieltjesB B h) ^ k ∂A

/-- Unapplied function identity for `auxP`. -/
theorem auxP_def (γ : ℝ) (A B : Measure ℝ) (k : ℕ) :
    auxP γ A B k = fun h : ℝ ↦ γ * ∫ u : ℝ, u ^ k / (1 + u * realStieltjesB B h) ^ k ∂A := by rfl

/-- Evaluation formula for `auxP`. -/
theorem auxP_apply (γ : ℝ) (A B : Measure ℝ) (k : ℕ) (h : ℝ) :
    auxP γ A B k h = γ * ∫ u : ℝ, u ^ k / (1 + u * realStieltjesB B h) ^ k ∂A := by rfl

/-- Auxiliary Stieltjes moment integral `Q_k(h) = ∫ ((τ - h)^k)⁻¹ dB(τ)`. -/
noncomputable def auxQ (B : Measure ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∫ τ : ℝ, ((τ - h) ^ k)⁻¹ ∂B

/-- Unapplied function identity for `auxQ`. -/
theorem auxQ_def (B : Measure ℝ) (k : ℕ) :
    auxQ B k = fun h : ℝ ↦ ∫ τ : ℝ, ((τ - h) ^ k)⁻¹ ∂B := by rfl

/-- Evaluation formula for `auxQ`. -/
theorem auxQ_apply (B : Measure ℝ) (k : ℕ) (h : ℝ) :
    auxQ B k h = ∫ τ : ℝ, ((τ - h) ^ k)⁻¹ ∂B := by rfl

/-- `xMap γ A B` is real-analytic on `supportDomainH A B`. -/
theorem analyticOnNhd_xMap (γ : ℝ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    AnalyticOnNhd ℝ (xMap γ A B) (supportDomainH A B) := by
  intro h₀ hh₀
  obtain ⟨hh₀_B, hm₀_A⟩ := mem_supportDomainH_iff.mp hh₀
  have han_B : AnalyticAt ℝ (realStieltjesB B) h₀ := by
    have heq : (fun h : ℝ ↦ (resolventTransform B (h : ℂ)).re) = realStieltjesB B := by
      ext h; rw [← ofReal_realStieltjesB_eq_resolventTransform]; simp
    exact heq ▸ (analyticAt_resolventTransform_of_notMem_support hh₀_B).re_ofReal
  obtain ⟨han_P1, _⟩ := analyticAt_complexAuxP (A := A) hm₀_A (k := 1) le_rfl
  have han_P1_re : AnalyticAt ℝ (fun m : ℝ ↦ ∫ u : ℝ, u / (1 + u * m) ∂A)
      (realStieltjesB B h₀) := by
    have heq : (fun m : ℝ ↦ (complexAuxP A 1 (m : ℂ)).re) =
        fun m : ℝ ↦ ∫ u : ℝ, u / (1 + u * m) ∂A := by
      ext m; rw [complexAuxP_ofReal]; simp [pow_one]
    exact heq ▸ han_P1.re_ofReal
  exact (analyticAt_id.add ((analyticAt_const (v := γ)).mul (han_P1_re.comp han_B))).congr
    (Eventually.of_forall fun t ↦ by simp [xMap_apply])

/-- On `B.supportᶜ`, `auxQ B k` has derivative `k * auxQ B (k + 1) h` for `1 ≤ k`. -/
theorem hasDerivAt_auxQ {B : Measure ℝ} [IsFiniteMeasure B] {k : ℕ} (hk : 1 ≤ k) {h : ℝ}
    (hh : h ∉ B.support) : HasDerivAt (auxQ B k) ((k : ℝ) * auxQ B (k + 1) h) h := by
  have han_Q := (analyticAt_complexAuxQ (B := B) hh hk).2
  refine hasDerivAt_re_of_complex (f_C := complexAuxQ B k) ?_
    fun x ↦ by rw [complexAuxQ_ofReal]; simp [auxQ_apply]
  simpa [complexAuxQ_ofReal, ← auxQ_apply] using han_Q

/-- On `supportDomainH A B`, `auxP γ A B k` has derivative `-k * auxP γ A B (k + 1) h * auxQ B 2 h`
for `1 ≤ k`. -/
theorem hasDerivAt_auxP (γ : ℝ) {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ∈ supportDomainH A B) :
    HasDerivAt (auxP γ A B k) (-(k : ℝ) * auxP γ A B (k + 1) h * auxQ B 2 h) h := by
  obtain ⟨hh_B, hm_A⟩ := mem_supportDomainH_iff.mp hh
  have hd_P := (analyticAt_complexAuxP (A := A) hm_A hk).2
  have hd_P_re : HasDerivAt (fun m : ℝ ↦ ∫ u : ℝ, u ^ k / (1 + u * m) ^ k ∂A)
      (-(k : ℝ) * ∫ u : ℝ, u ^ (k + 1) / (1 + u * realStieltjesB B h) ^ (k + 1) ∂A)
      (realStieltjesB B h) :=
    hasDerivAt_re_of_complex (by simpa [complexAuxP_ofReal] using hd_P)
      (fun m ↦ by rw [complexAuxP_ofReal]; simp)
  have hd_B : HasDerivAt (realStieltjesB B) (auxQ B 2 h) h := by
    rw [auxQ_apply]; exact hasDerivAt_realStieltjesB hh_B
  refine ((hd_P_re.comp h hd_B).const_mul γ).congr_deriv ?_
  rw [auxP_apply]; ring

/-- On `supportDomainH A B`, `xMap γ A B` has derivative `xMapDerivExpr γ A B h`. -/
theorem hasDerivAt_xMap {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h : ℝ} (hh : h ∈ supportDomainH A B) :
    HasDerivAt (xMap γ A B) (xMapDerivExpr γ A B h) h := by
  have heq : xMap γ A B = fun t : ℝ ↦ t + auxP γ A B 1 t := by
    ext t; simp [xMap_apply, auxP_apply, pow_one]
  rw [heq]
  refine ((hasDerivAt_id h).add (hasDerivAt_auxP γ le_rfl hh)).congr_deriv ?_
  rw [xMapDerivExpr_apply, auxP_apply, auxQ_apply]; simp; ring

/-- On `supportDomainH A B`, `deriv (xMap γ A B) h = xMapDerivExpr γ A B h`. -/
theorem deriv_xMap {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h : ℝ} (hh : h ∈ supportDomainH A B) :
    deriv (xMap γ A B) h = xMapDerivExpr γ A B h :=
  (hasDerivAt_xMap hh).deriv

/-- Second derivative formula `x''(h) = 2 P₃(h) Q₂(h)² - 2 P₂(h) Q₃(h)` on `supportDomainH A B`. -/
theorem iteratedDeriv_two_xMap {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h : ℝ} (hh : h ∈ supportDomainH A B) :
    iteratedDeriv 2 (xMap γ A B) h =
      2 * auxP γ A B 3 h * auxQ B 2 h ^ 2 - 2 * auxP γ A B 2 h * auxQ B 3 h := by
  have hev : deriv (xMap γ A B) =ᶠ[𝓝 h] fun t ↦ 1 - auxP γ A B 2 t * auxQ B 2 t := by
    filter_upwards [(isOpen_supportDomainH A B).mem_nhds hh] with t ht
    rw [deriv_xMap ht, xMapDerivExpr_apply, auxP_apply, auxQ_apply]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hh_B := (mem_supportDomainH_iff.mp hh).1
  have hd_prod := (hasDerivAt_auxP γ (k := 2) (by decide) hh).mul
    (hasDerivAt_auxQ (k := 2) (by decide) hh_B)
  exact ((hasDerivAt_const h (1 : ℝ)).sub hd_prod).deriv.trans (by push_cast; ring)

/-- Third derivative formula `x'''(h) = -6 P₄ Q₂³ + 12 P₃ Q₂ Q₃ - 6 P₂ Q₄` on `supportDomainH`. -/
theorem iteratedDeriv_three_xMap {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h : ℝ} (hh : h ∈ supportDomainH A B) :
    iteratedDeriv 3 (xMap γ A B) h =
      -6 * auxP γ A B 4 h * auxQ B 2 h ^ 3 +
        12 * auxP γ A B 3 h * auxQ B 2 h * auxQ B 3 h -
        6 * auxP γ A B 2 h * auxQ B 4 h := by
  have hev : iteratedDeriv 2 (xMap γ A B) =ᶠ[𝓝 h] fun t ↦
      2 * auxP γ A B 3 t * auxQ B 2 t ^ 2 - 2 * auxP γ A B 2 t * auxQ B 3 t := by
    filter_upwards [(isOpen_supportDomainH A B).mem_nhds hh] with t ht
    exact iteratedDeriv_two_xMap ht
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hh_B := (mem_supportDomainH_iff.mp hh).1
  have hd1 := (((hasDerivAt_auxP γ (k := 3) (by decide) hh).const_mul 2).mul
    ((hasDerivAt_auxQ (k := 2) (by decide) hh_B).fun_pow 2))
  have hd2 := (((hasDerivAt_auxP γ (k := 2) (by decide) hh).const_mul 2).mul
    (hasDerivAt_auxQ (k := 3) (by decide) hh_B))
  exact (hd1.sub hd2).deriv.trans (by push_cast; ring)

private theorem memLp_two_of_support_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hm : AEStronglyMeasurable f μ) (M : ℝ)
    (hbd : ∀ x ∈ μ.support, |f x| ≤ M) : MemLp f 2 μ :=
  (memLp_top_of_bound hm M (by
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [Real.norm_eq_abs]; exact hbd x hx)).mono_exponent (by norm_num)

private theorem memLp_two_inv_sub_pow {B : Measure ℝ} [IsFiniteMeasure B] {h₀ : ℝ}
    (hh₀ : h₀ ∉ B.support) (k : ℕ) : MemLp (fun τ : ℝ ↦ (τ - h₀)⁻¹ ^ k) 2 B := by
  obtain ⟨δ, hδ, _, hdist⟩ := ball_ofReal_subset_compl_image_support hh₀
  refine memLp_two_of_support_bound
    ((((measurable_id.sub_const h₀).inv).pow_const k).aestronglyMeasurable) ((δ / 2)⁻¹ ^ k)
    fun τ hτ ↦ ?_
  have hle : δ / 2 ≤ |τ - h₀| := by
    simpa [← Complex.ofReal_sub] using hdist τ hτ (h₀ : ℂ) (Metric.mem_ball_self (half_pos hδ))
  rw [abs_pow, abs_inv]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (half_pos hδ) hle) k

private theorem memLp_two_auxP_pow {A : Measure ℝ} [IsFiniteMeasure A] {m₀ : ℝ}
    (hm₀ : m₀ ∈ extDomainA A) (k : ℕ) : MemLp (fun u : ℝ ↦ (u / (1 + u * m₀)) ^ k) 2 A := by
  obtain ⟨r, hr, M, _, hbd⟩ := exists_ball_bound_of_mem_extDomainA hm₀
  refine memLp_two_of_support_bound
    ((((measurable_id.div (measurable_const.add (measurable_id.mul_const _)))).pow_const
      k).aestronglyMeasurable) (M ^ k) fun u hu ↦ ?_
  have h0 := (hbd (m₀ : ℂ) (Metric.mem_ball_self hr) u hu).1
  have hnorm : ‖(u : ℂ) / (1 + (u : ℂ) * (m₀ : ℂ))‖ = |u / (1 + u * m₀)| := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs]
  rw [abs_pow, ← hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) h0 k

/-- At a degenerate critical point `x'(h₀) = 0, x''(h₀) = 0` inside `supportDomainH A B` with
`B` non-Dirac, the third derivative satisfies `x'''(h₀) < 0`. -/
theorem iteratedDeriv_three_xMap_neg_of_deriv_eq_zero {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b) {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B)
    (hd1 : deriv (xMap γ A B) h₀ = 0) (hd2 : iteratedDeriv 2 (xMap γ A B) h₀ = 0) :
    iteratedDeriv 3 (xMap γ A B) h₀ < 0 := by
  obtain ⟨hh₀_B, hm₀_A⟩ := mem_supportDomainH_iff.mp hh₀
  have hQ₂_pos : 0 < auxQ B 2 h₀ := integral_inv_sq_pos_of_notMem_support hh₀_B
  rw [deriv_xMap hh₀, xMapDerivExpr_apply, ← auxP_apply γ A B 2 h₀, ← auxQ_apply B 2 h₀] at hd1
  have hPQ1 : auxP γ A B 2 h₀ * auxQ B 2 h₀ = 1 := by linarith
  have hP₂_pos : 0 < auxP γ A B 2 h₀ := by nlinarith
  have hPQ2 : auxP γ A B 3 h₀ * auxQ B 2 h₀ ^ 2 = auxP γ A B 2 h₀ * auxQ B 3 h₀ := by
    rw [iteratedDeriv_two_xMap hh₀] at hd2; linarith
  have hdecomp : auxP γ A B 2 h₀ ^ 2 * auxQ B 2 h₀ ^ 2 * iteratedDeriv 3 (xMap γ A B) h₀ =
      6 * auxP γ A B 2 h₀ ^ 2 * (auxQ B 3 h₀ ^ 2 - auxQ B 4 h₀ * auxQ B 2 h₀) +
        6 * auxQ B 2 h₀ ^ 4 * (auxP γ A B 3 h₀ ^ 2 - auxP γ A B 4 h₀ * auxP γ A B 2 h₀) := by
    rw [iteratedDeriv_three_xMap hh₀]
    set P2 := auxP γ A B 2 h₀; set P3 := auxP γ A B 3 h₀; set P4 := auxP γ A B 4 h₀
    set Q2 := auxQ B 2 h₀; set Q3 := auxQ B 3 h₀; set Q4 := auxQ B 4 h₀
    have hmul : P2 * Q2 = 1 := hPQ1
    have hsq : P2 ^ 2 * Q2 ^ 2 = 1 := by calc P2 ^ 2 * Q2 ^ 2 = (P2 * Q2) ^ 2 := by ring
      _ = 1 := by rw [hmul, one_pow]
    calc P2 ^ 2 * Q2 ^ 2 * (-6 * P4 * Q2 ^ 3 + 12 * P3 * Q2 * Q3 - 6 * P2 * Q4)
        = -6 * (P2 ^ 2 * Q2 ^ 2) * Q2 ^ 3 * P4 + 6 * (P2 * Q2) * P2 * (P3 * Q2 ^ 2) * Q3 +
            6 * Q2 ^ 2 * P3 * (P2 * Q3) * (P2 * Q2) - 6 * P2 ^ 2 * (P2 * Q2) * Q2 * Q4 := by ring
      _ = -6 * 1 * Q2 ^ 3 * P4 + 6 * 1 * P2 * (P2 * Q3) * Q3 +
            6 * Q2 ^ 2 * P3 * (P3 * Q2 ^ 2) * 1 - 6 * P2 ^ 2 * 1 * Q2 * Q4 := by
          rw [hsq, hmul, hPQ2]
      _ = 6 * P2 ^ 2 * (Q3 ^ 2 - Q4 * Q2) + 6 * Q2 ^ 4 * P3 ^ 2 -
            6 * (P2 * Q2) * Q2 ^ 3 * P4 := by rw [hmul]; ring
      _ = 6 * P2 ^ 2 * (Q3 ^ 2 - Q4 * Q2) + 6 * Q2 ^ 4 * (P3 ^ 2 - P4 * P2) := by ring
  have hQ_strict : auxQ B 3 h₀ ^ 2 < auxQ B 4 h₀ * auxQ B 2 h₀ := by
    have hf := memLp_two_inv_sub_pow hh₀_B 2; have hg := memLp_two_inv_sub_pow hh₀_B 1
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
    have hL : ∫ τ : ℝ, (τ - h₀)⁻¹ ^ 2 * (τ - h₀)⁻¹ ^ 1 ∂B = auxQ B 3 h₀ := by
      rw [auxQ_apply]
      exact integral_congr_ae (ae_of_all _ fun τ ↦ by
        dsimp only; rw [pow_one, ← pow_succ, inv_pow])
    have hR1 : ∫ τ : ℝ, ((τ - h₀)⁻¹ ^ 2) ^ 2 ∂B = auxQ B 4 h₀ := by
      rw [auxQ_apply]
      exact integral_congr_ae (ae_of_all _ fun τ ↦ by dsimp only; rw [← pow_mul, inv_pow])
    have hR2 : ∫ τ : ℝ, ((τ - h₀)⁻¹ ^ 1) ^ 2 ∂B = auxQ B 2 h₀ := by
      rw [auxQ_apply]
      exact integral_congr_ae (ae_of_all _ fun τ ↦ by dsimp only; rw [pow_one, inv_pow])
    rw [hL, hR1, hR2] at hcs
    refine lt_of_le_of_ne hcs fun heq ↦ ?_
    let c : ℝ := auxQ B 3 h₀ / auxQ B 2 h₀
    have h1 := hf.integrable_sq; have h2 := hg.integrable_sq
    have hfg : Integrable (fun τ : ℝ ↦ (τ - h₀)⁻¹ ^ 2 * (τ - h₀)⁻¹ ^ 1) B := hf.integrable_mul hg
    have h12 : Integrable (fun τ ↦ ((τ - h₀)⁻¹ ^ 2) ^ 2 -
        2 * c * ((τ - h₀)⁻¹ ^ 2 * (τ - h₀)⁻¹ ^ 1)) B :=
      (h1.sub (hfg.const_mul (2 * c))).congr (ae_of_all _ fun _ ↦ rfl)
    have hint_sq : Integrable (fun τ : ℝ ↦ ((τ - h₀)⁻¹ ^ 2 - c * (τ - h₀)⁻¹ ^ 1) ^ 2) B :=
      (h12.add (h2.const_mul (c ^ 2))).congr (ae_of_all _ fun _ ↦ by rw [Pi.add_apply]; ring)
    have hzero : ∫ τ : ℝ, ((τ - h₀)⁻¹ ^ 2 - c * (τ - h₀)⁻¹ ^ 1) ^ 2 ∂B = 0 := by
      calc _ = ∫ τ, (((τ - h₀)⁻¹ ^ 2) ^ 2 - 2 * c * ((τ - h₀)⁻¹ ^ 2 * (τ - h₀)⁻¹ ^ 1)) +
              c ^ 2 * ((τ - h₀)⁻¹ ^ 1) ^ 2 ∂B :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
        _ = (∫ τ, ((τ - h₀)⁻¹ ^ 2) ^ 2 ∂B) - 2 * c * (∫ τ, (τ - h₀)⁻¹ ^ 2 * (τ - h₀)⁻¹ ^ 1 ∂B) +
              c ^ 2 * (∫ τ, ((τ - h₀)⁻¹ ^ 1) ^ 2 ∂B) := by
            rw [integral_add h12 (h2.const_mul _), integral_sub h1 (hfg.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = 0 := by rw [hL, hR1, hR2]; dsimp [c]; field_simp [hQ₂_pos.ne']; nlinarith [heq]
    have hc := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq).mp hzero
    have hc_ne : c ≠ 0 := by
      intro hc0
      refine hB_nd h₀ (probMeasure_eq_dirac_of_support_subset_singleton
        (Measure.support_subset_of_isClosed isClosed_singleton ?_))
      filter_upwards [hc] with t ht
      exact sub_eq_zero.mp (inv_eq_zero.mp (sq_eq_zero_iff.mp
        (by simpa [hc0] using sq_eq_zero_iff.mp ht)))
    have hsub_sing : B.support ⊆ {h₀ + c⁻¹} := fun τ hτ ↦ by
      have hae_sub : ∀ᵐ t ∂B, t ∈ ({h₀, h₀ + c⁻¹} : Set ℝ) := by
        filter_upwards [hc] with t ht
        rcases eq_or_ne t h₀ with rfl | hth
        · exact Or.inl rfl
        · have hne : (t - h₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hth)
          have h1 : (t - h₀)⁻¹ = c := sub_eq_zero.mp ((mul_eq_zero.mp (by
            have : (t - h₀)⁻¹ ^ 2 - c * (t - h₀)⁻¹ ^ 1 = 0 := sq_eq_zero_iff.mp ht
            linear_combination this)).resolve_left hne)
          exact Or.inr (by
            rw [Set.mem_singleton_iff]
            have := congrArg Inv.inv h1; simp at this; linarith)
      rcases Measure.support_subset_of_isClosed (isClosed_singleton.union isClosed_singleton)
        hae_sub hτ with rfl | hτ'
      · exact absurd hτ hh₀_B
      · exact hτ'
    exact hB_nd (h₀ + c⁻¹) (probMeasure_eq_dirac_of_support_subset_singleton hsub_sing)
  have hP_le : auxP γ A B 3 h₀ ^ 2 ≤ auxP γ A B 4 h₀ * auxP γ A B 2 h₀ := by
    have h1 := mul_le_mul_of_nonneg_left (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_two_auxP_pow hm₀_A 2) (memLp_two_auxP_pow hm₀_A 1)) (sq_nonneg γ)
    have hL : ∫ u : ℝ, (u / (1 + u * realStieltjesB B h₀)) ^ 2 *
        (u / (1 + u * realStieltjesB B h₀)) ^ 1 ∂A =
        ∫ u : ℝ, u ^ 3 / (1 + u * realStieltjesB B h₀) ^ 3 ∂A :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [pow_one, div_pow, div_mul_div_comm, ← pow_succ, ← pow_succ])
    have hR1 : ∫ u : ℝ, ((u / (1 + u * realStieltjesB B h₀)) ^ 2) ^ 2 ∂A =
        ∫ u : ℝ, u ^ 4 / (1 + u * realStieltjesB B h₀) ^ 4 ∂A :=
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [← pow_mul, div_pow])
    have hR2 : ∫ u : ℝ, ((u / (1 + u * realStieltjesB B h₀)) ^ 1) ^ 2 ∂A =
        ∫ u : ℝ, u ^ 2 / (1 + u * realStieltjesB B h₀) ^ 2 ∂A :=
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [pow_one, div_pow])
    rw [hL, hR1, hR2] at h1
    simpa [auxP_apply, mul_pow, mul_assoc] using h1.trans_eq (by ring)
  have hlhs_neg : auxP γ A B 2 h₀ ^ 2 * auxQ B 2 h₀ ^ 2 * iteratedDeriv 3 (xMap γ A B) h₀ < 0 := by
    rw [hdecomp]
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 6 * auxP γ A B 2 h₀ ^ 2)
      (sub_neg.mpr hQ_strict)
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 6 * auxQ B 2 h₀ ^ 4)
      (sub_nonpos.mpr hP_le)
    linarith
  have hpos_coef : 0 < auxP γ A B 2 h₀ ^ 2 * auxQ B 2 h₀ ^ 2 := by positivity
  exact (mul_neg_iff.mp hlhs_neg).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hpos_coef.not_gt

/-! ### Theorem 4.1, Remark 4.1, and Algorithm 4.1 -/

/-- Forward existence & uniqueness part of Theorem 4.1. -/
theorem existsUnique_mem_supportDomainH_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) :
    ∃! h₀, h₀ ∈ supportDomainH A B ∧
      (xMap γ A B h₀, realStieltjesB B h₀) = (x₀, (underlineM γ A B x₀).re) := by
  have hsol := isRealMasterSolution_of_notMem_support hγ hx₀
  set h₀ : ℝ := x₀ - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x₀).re) ∂A
  refine ⟨h₀, ⟨mem_supportDomainH_iff.mpr ⟨hsol.2.1, hsol.2.2 ▸ hsol.1⟩, ?_⟩, fun h₁ ⟨_, hh₁⟩ ↦ ?_⟩
  · have hm : realStieltjesB B h₀ = (underlineM γ A B x₀).re := hsol.2.2.symm
    exact Prod.ext (by rw [xMap_apply, hm]; dsimp [h₀]; ring) hm
  · obtain ⟨hx₁, hm₁⟩ := (Prod.mk.injEq ..).mp hh₁
    dsimp [h₀]; nth_rw 1 [← hx₁]; rw [xMap_apply, hm₁]; ring

/-- Forward derivative positivity part of Theorem 4.1. -/
theorem deriv_xMap_pos_of_notMem_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ (limitingMeasure γ A B).support) {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B)
    (hxm : (xMap γ A B h₀, realStieltjesB B h₀) = (x₀, (underlineM γ A B x₀).re)) :
    0 < deriv (xMap γ A B) h₀ := by
  obtain ⟨hx₀_eq, hm₀_eq⟩ := Prod.mk.injEq .. |>.mp hxm
  have hderiv_m := hasDerivAt_re_underlineM_of_notMem_support hγ.le hx₀
  have hQ_pos : 0 < auxQ B 2 h₀ :=
    integral_inv_sq_pos_of_notMem_support (mem_supportDomainH_iff.mp hh₀).1
  obtain ⟨_, hd_P1⟩ := analyticAt_complexAuxP (A := A) (mem_supportDomainH_iff.mp hh₀).2
    (k := 1) le_rfl
  set m₀ : ℝ := (underlineM γ A B x₀).re
  have hd_P1_re : HasDerivAt (fun m : ℝ ↦ ∫ u : ℝ, u / (1 + u * m) ∂A)
      (-∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A) m₀ := by
    have hd' : HasDerivAt (complexAuxP A 1)
        ((-∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A : ℝ) : ℂ) (m₀ : ℂ) := by
      rw [hm₀_eq] at hd_P1; simpa [complexAuxP_ofReal] using hd_P1
    exact hasDerivAt_re_of_complex hd' fun m ↦ by rw [complexAuxP_ofReal]; simp [pow_one]
  have hd_comp' := (hd_P1_re.comp x₀ hderiv_m.1).const_mul γ
  have hd_comp : HasDerivAt (fun x : ℝ ↦ γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x).re) ∂A)
      (γ * ((-∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A) *
        ∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B)) x₀ := hd_comp'
  have hd_h : HasDerivAt (fun x : ℝ ↦ x - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x).re) ∂A)
      (1 + γ * (∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A) *
        ∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B) x₀ :=
    ((hasDerivAt_id' x₀).fun_sub hd_comp).congr_deriv (by ring)
  have hev_m : (fun x : ℝ ↦ (underlineM γ A B x).re) =ᶠ[𝓝 x₀] fun x : ℝ ↦
      realStieltjesB B (x - γ * ∫ u : ℝ, u / (1 + u * (underlineM γ A B x).re) ∂A) := by
    filter_upwards [Measure.isClosed_support.isOpen_compl.mem_nhds hx₀] with x hx
    exact (shifted_real_notMem_support_and_eq_realStieltjesB hγ hx).2
  have hh₀_eq : x₀ - γ * ∫ u : ℝ, u / (1 + u * m₀) ∂A = h₀ := by
    rw [← hx₀_eq, xMap_apply, hm₀_eq]; ring
  have hd_B : HasDerivAt (realStieltjesB B) (auxQ B 2 h₀)
      (x₀ - γ * ∫ u : ℝ, u / (1 + u * m₀) ∂A) := by
    rw [hh₀_eq, auxQ_apply]; exact hasDerivAt_realStieltjesB (mem_supportDomainH_iff.mp hh₀).1
  have hd_eq := hderiv_m.1.unique ((hd_B.comp x₀ hd_h).congr_of_eventuallyEq hev_m)
  rw [deriv_xMap hh₀, xMapDerivExpr_apply, hm₀_eq, ← auxQ_apply B 2 h₀]
  have hmul : (1 - γ * (∫ u : ℝ, u ^ 2 / (1 + u * m₀) ^ 2 ∂A) * auxQ B 2 h₀) *
      (∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂limitingMeasure γ A B) = auxQ B 2 h₀ := by linarith
  nlinarith [hQ_pos, hderiv_m.2]

/-- Converse direction of Theorem 4.1:
if `h₀ ∈ supportDomainH A B` and `0 < deriv (xMap γ A B) h₀`, then `xMap γ A B h₀` lies outside
`(limitingMeasure γ A B).support` and `underlineM` there equals `(realStieltjesB B h₀ : ℂ)`. -/
theorem notMem_support_and_underlineM_eq_of_deriv_xMap_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {h₀ : ℝ}
    (hh₀ : h₀ ∈ supportDomainH A B) (hpos : 0 < deriv (xMap γ A B) h₀) :
    xMap γ A B h₀ ∉ (limitingMeasure γ A B).support ∧
      underlineM γ A B (xMap γ A B h₀) = (realStieltjesB B h₀ : ℂ) := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ
  obtain ⟨hh₀_B, hm₀_A⟩ := mem_supportDomainH_iff.mp hh₀
  set x₀ : ℝ := xMap γ A B h₀
  obtain ⟨δ_B, hδ_B, hsub_B, _⟩ := ball_ofReal_subset_compl_image_support hh₀_B
  have han_B : AnalyticAt ℂ (resolventTransform B) (h₀ : ℂ) :=
    analyticAt_resolventTransform_of_notMem_support hh₀_B
  obtain ⟨han_P1, hd_P1⟩ := analyticAt_complexAuxP (A := A) hm₀_A (k := 1) le_rfl
  let Z : ℂ → ℂ := fun w ↦ w + (γ : ℂ) * complexAuxP A 1 (resolventTransform B w)
  have hm₀_eq : resolventTransform B (h₀ : ℂ) = (realStieltjesB B h₀ : ℂ) :=
    (ofReal_realStieltjesB_eq_resolventTransform B h₀).symm
  have hZ0 : Z (h₀ : ℂ) = (x₀ : ℂ) := by
    dsimp [Z]; rw [hm₀_eq, complexAuxP_ofReal]; simp [x₀, xMap_apply, pow_one]
  have hd_B : HasDerivAt (resolventTransform B) ((auxQ B 2 h₀ : ℝ) : ℂ) (h₀ : ℂ) := by
    refine (MeasureTheory.hasDerivAt_resolventTransform (h₀ : ℂ)
      (hsub_B (Metric.mem_ball_self hδ_B))).congr_deriv ?_
    rw [auxQ_apply]
    exact (integral_congr_ae (ae_of_all _ fun τ ↦ by
      simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow])).trans
      _root_.integral_ofReal
  have hd_P1' : HasDerivAt (complexAuxP A 1)
      (-((∫ u : ℝ, u ^ 2 / (1 + u * realStieltjesB B h₀) ^ 2 ∂A : ℝ) : ℂ))
      (resolventTransform B (h₀ : ℂ)) := by
    rw [hm₀_eq]; simpa [complexAuxP_ofReal] using hd_P1
  have hd_Z : HasDerivAt Z ((deriv (xMap γ A B) h₀ : ℝ) : ℂ) (h₀ : ℂ) := by
    refine ((hasDerivAt_id (h₀ : ℂ)).add
      ((hd_P1'.comp (h₀ : ℂ) hd_B).const_mul (γ : ℂ))).congr_deriv ?_
    rw [deriv_xMap hh₀, xMapDerivExpr_apply, auxQ_apply]; push_cast; ring
  have han_Z : AnalyticAt ℂ Z (h₀ : ℂ) :=
    analyticAt_id.add (analyticAt_const.mul ((hm₀_eq ▸ han_P1).comp han_B))
  obtain ⟨δ, hδ, Zinv, hZinv₀, hZinv⟩ := real_symm_analytic_local_inv (f := Z) hpos hδ_B hZ0 han_Z
    hd_Z fun w ↦ by
      dsimp [Z]; rw [map_add, map_mul, Complex.conj_ofReal,
        MeasureTheory.Measure.resolventTransform_conj, complexAuxP_conj]
  have hm_eq_ball : ∀ z ∈ Metric.ball (x₀ : ℂ) δ, 0 < z.im →
      stieltjesM γ A B z = resolventTransform B (Zinv z) := fun z hz hz_im ↦ by
    obtain ⟨_, _, hZz, hz_im', _⟩ := hZinv z hz
    have hm_im := MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero B)
      (hz_im' hz_im)
    symm; refine eq_stieltjesM_of_fixedPoint hγ hz_im hm_im ?_
    have hZz' : z = Zinv z + (γ : ℂ) * complexAuxP A 1 (resolventTransform B (Zinv z)) := hZz.symm
    have hsub : z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * resolventTransform B (Zinv z)) ∂A =
        Zinv z := by
      dsimp [complexAuxP] at hZz'; simp only [pow_one] at hZz'; linear_combination hZz'
    rw [hsub]
  have hx₀_not : x₀ ∉ (limitingMeasure γ A B).support := by
    refine notMem_support_of_tendsto_im_resolventTransform_zero hδ fun t ht ↦ ?_
    have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := mem_ball_ofReal_Ioo ht
    obtain ⟨hcont_t, hgt_ball, _, _, hgt_real⟩ := hZinv (t : ℂ) ht_ball
    have hcont_B : ContinuousAt (resolventTransform B) (Zinv (t : ℂ)) :=
      (MeasureTheory.hasDerivAt_resolventTransform _ (hsub_B hgt_ball)).continuousAt
    have him_t : (resolventTransform B (Zinv (t : ℂ))).im = 0 := by
      have hzr : Zinv (t : ℂ) = ((Zinv (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hgt_real rfl])
      rw [hzr, ← ofReal_realStieltjesB_eq_resolventTransform, Complex.ofReal_im]
    have hlim : Tendsto (fun z : ℂ ↦ (resolventTransform B (Zinv z)).im)
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ (resolventTransform B (Zinv z)).im) (t : ℂ) :=
        Complex.continuous_im.continuousAt.comp (hcont_B.comp hcont_t)
      rw [← him_t]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball),
      self_mem_nhdsWithin] with z hz hz_im
    rw [stieltjesM_def] at hm_eq_ball; exact congrArg Complex.im (hm_eq_ball z hz hz_im).symm
  refine ⟨hx₀_not, ?_⟩
  have hlim_Z : Tendsto (fun z : ℂ ↦ resolventTransform B (Zinv z))
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 (realStieltjesB B h₀ : ℂ)) := by
    obtain ⟨hcont_x, _, _, _⟩ := hZinv (x₀ : ℂ) (Metric.mem_ball_self hδ)
    have hcont_Bx := han_B.continuousAt; rw [← hZinv₀] at hcont_Bx
    rw [ofReal_realStieltjesB_eq_resolventTransform, ← hZinv₀]
    exact ((hcont_Bx.comp hcont_x).tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun z : ℂ ↦ resolventTransform B (Zinv z))
        (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 (resolventTransform B (Zinv (x₀ : ℂ)))))
  refine underlineM_eq_of_tendsto (hlim_Z.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x₀ : ℂ) hδ),
    self_mem_nhdsWithin] with z hz hz_im
  exact (hm_eq_ball z hz hz_im).symm

/-- Complete equivalence characterizing `(limitingMeasure γ A B).supportᶜ` by `0 < deriv xMap`
on `supportDomainH A B`. -/
theorem support_compl_characterization {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (x₀ : ℝ) :
    x₀ ∉ (limitingMeasure γ A B).support ↔
      ∃ h₀ ∈ supportDomainH A B, xMap γ A B h₀ = x₀ ∧ 0 < deriv (xMap γ A B) h₀ := by
  constructor
  · intro hx₀
    obtain ⟨h₀, ⟨hh₀, hxm⟩, _⟩ := existsUnique_mem_supportDomainH_of_notMem_support hγ hx₀
    exact ⟨h₀, hh₀, (Prod.mk.injEq ..).mp hxm |>.1,
      deriv_xMap_pos_of_notMem_support hγ hx₀ hh₀ hxm⟩
  · rintro ⟨h₀, hh₀, rfl, hpos⟩
    exact (notMem_support_and_underlineM_eq_of_deriv_xMap_pos hγ.le hh₀ hpos).1

/-! ### Local Stieltjes-inverse equivalence and practical support determination -/

/-- Local inverse of `realStieltjesB B` near `h₀ ∈ supportDomainH A B` and positivity equivalence
between `deriv (xMap γ A B ∘ g) (realStieltjesB B h₀)` and `deriv (xMap γ A B) h₀`. -/
theorem exists_local_inverse_realStieltjesB_and_deriv_x_wrt_m (γ : ℝ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {h₀ : ℝ}
    (hh₀ : h₀ ∈ supportDomainH A B) :
    ∃ g : ℝ → ℝ,
      (∀ᶠ h in 𝓝 h₀, g (realStieltjesB B h) = h) ∧
      (∀ᶠ m in 𝓝 (realStieltjesB B h₀), realStieltjesB B (g m) = m) ∧
      g (realStieltjesB B h₀) = h₀ ∧ 0 < deriv g (realStieltjesB B h₀) ∧
      deriv (xMap γ A B ∘ g) (realStieltjesB B h₀) =
        deriv (xMap γ A B) h₀ * deriv g (realStieltjesB B h₀) ∧
      (0 < deriv (xMap γ A B ∘ g) (realStieltjesB B h₀) ↔ 0 < deriv (xMap γ A B) h₀) := by
  have hh₀_B := (mem_supportDomainH_iff.mp hh₀).1
  have han_B : AnalyticAt ℝ (realStieltjesB B) h₀ := by
    have heq : (fun h : ℝ ↦ (resolventTransform B (h : ℂ)).re) = realStieltjesB B := by
      ext h; rw [← ofReal_realStieltjesB_eq_resolventTransform]; simp
    exact heq ▸ (analyticAt_resolventTransform_of_notMem_support hh₀_B).re_ofReal
  have hd_B : HasDerivAt (realStieltjesB B) (auxQ B 2 h₀) h₀ := by
    rw [auxQ_apply]; exact hasDerivAt_realStieltjesB hh₀_B
  have hQ₂_pos : 0 < auxQ B 2 h₀ := integral_inv_sq_pos_of_notMem_support hh₀_B
  have hstrict : HasStrictDerivAt (realStieltjesB B) (auxQ B 2 h₀) h₀ :=
    hd_B.deriv ▸ han_B.hasStrictDerivAt
  let g := hstrict.localInverse (realStieltjesB B) (auxQ B 2 h₀) h₀ hQ₂_pos.ne'
  have hleft : ∀ᶠ h in 𝓝 h₀, g (realStieltjesB B h) = h :=
    hstrict.eventually_left_inverse hQ₂_pos.ne'
  have hdg : HasDerivAt g (auxQ B 2 h₀)⁻¹ (realStieltjesB B h₀) :=
    (hstrict.to_localInverse hQ₂_pos.ne').hasDerivAt
  have hdg_pos : 0 < deriv g (realStieltjesB B h₀) := hdg.deriv ▸ inv_pos.mpr hQ₂_pos
  have hd_comp : HasDerivAt (xMap γ A B ∘ g)
      (deriv (xMap γ A B) h₀ * deriv g (realStieltjesB B h₀)) (realStieltjesB B h₀) := by
    rw [hdg.deriv]
    exact HasDerivAt.comp (realStieltjesB B h₀)
      (by rw [hleft.self_of_nhds, deriv_xMap hh₀]; exact hasDerivAt_xMap hh₀) hdg
  exact ⟨g, hleft, hstrict.eventually_right_inverse hQ₂_pos.ne', hleft.self_of_nhds, hdg_pos,
    hd_comp.deriv, by rw [hd_comp.deriv]; exact mul_pos_iff_of_pos_right hdg_pos⟩

/-- Support set returned by the `xMap` positivity procedure: the complement of the image of
`{h ∈ supportDomainH A B | 0 < deriv (xMap γ A B) h}` under `xMap γ A B`. -/
noncomputable def determinedSupport (γ : ℝ) (A B : Measure ℝ) : Set ℝ :=
  (xMap γ A B '' {h ∈ supportDomainH A B | 0 < deriv (xMap γ A B) h})ᶜ

/-- Explicit set definition of `determinedSupport`. -/
theorem determinedSupport_def (γ : ℝ) (A B : Measure ℝ) :
    determinedSupport γ A B =
      (xMap γ A B '' {h ∈ supportDomainH A B | 0 < deriv (xMap γ A B) h})ᶜ := by rfl

/-- Membership characterization for `determinedSupport`. -/
theorem mem_determinedSupport_iff {γ : ℝ} {A B : Measure ℝ} {x : ℝ} :
    x ∈ determinedSupport γ A B ↔
      ∀ h ∈ supportDomainH A B, 0 < deriv (xMap γ A B) h → xMap γ A B h ≠ x := by
  simp [determinedSupport_def]

/-- Exact equality `(limitingMeasure γ A B).support = determinedSupport γ A B` for `0 < γ`. -/
theorem support_limitingMeasure_eq_determinedSupport {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) :
    (limitingMeasure γ A B).support = determinedSupport γ A B := by
  ext x
  rw [← not_iff_not, support_compl_characterization hγ x, determinedSupport_def, Set.mem_compl_iff,
    not_not]
  simp only [Set.mem_image, Set.mem_ofPred_eq]; tauto

/-- If `supportDomainH A B = ∅`, then `(limitingMeasure γ A B).support = Set.univ`. -/
theorem support_limitingMeasure_eq_univ_of_supportDomainH_eq_empty {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    (hempty : supportDomainH A B = ∅) :
    (limitingMeasure γ A B).support = Set.univ := by
  rw [support_limitingMeasure_eq_determinedSupport hγ, determinedSupport_def, hempty]; simp

/-- If `B.support = Set.univ`, then `(limitingMeasure γ A B).support = Set.univ`. -/
theorem support_limitingMeasure_eq_univ_of_support_eq_univ {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hB : B.support = Set.univ) :
    (limitingMeasure γ A B).support = Set.univ :=
  support_limitingMeasure_eq_univ_of_supportDomainH_eq_empty hγ
    (Set.eq_empty_iff_forall_notMem.mpr fun _ hh ↦ (mem_supportDomainH_iff.mp hh).1 (hB ▸ trivial))

end Papers.arxiv_2408_10068
