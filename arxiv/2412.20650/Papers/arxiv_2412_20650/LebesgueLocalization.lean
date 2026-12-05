module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardRiccatiSubinterval

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.OneDim
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Lebesgue Differentiation and Local Uniqueness for Forward Mean-Field States

Lebesgue differentiation, time-measure set-integral inequalities, and causal subinterval
uniqueness of `IsForwardStateSol` supporting Corollary 3.2 (`lines 509–535`) of Wencan Wang and
Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward stochastic differential
equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.ae_ge_of_forall_Ioc_average_ge`,
  `Papers.arxiv_2412_20650.isUniformlyPosDefOnIcc_of_forall_Ioc_average_ge`,
  `Papers.arxiv_2412_20650.setIntegral_timeMeasure_Ioc_coe`,
  `Papers.arxiv_2412_20650.norm_sq_setIntegral_Ioc_le`.
- `Papers.arxiv_2412_20650.IsForwardStateSol.mono_le`,
  `Papers.arxiv_2412_20650.IsForwardStateSol.ae_eq_on_Icc_of_eq_left`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Lebesgue Differentiation, Integral Transfer & Cauchy–Schwarz -/

section LebesgueDiffAndCauchySchwarz

/-- Transfers a `volume.restrict (Icc t₀ t₁)`-a.e. lower bound from uniform small-subinterval
`Ioc a b` averages via the 1D Vitali differentiation theorem. -/
theorem ae_ge_of_forall_Ioc_average_ge {t₀ t₁ δ₀ α₀ : ℝ} (hδ₀ : 0 < δ₀) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc t₀ t₁))
    (havg : ∀ a b : ℝ, t₀ < a → a < b → b ≤ t₁ → b - a ≤ δ₀ →
      α₀ * (b - a) ≤ ∫ s in Ioc a b, f s) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), α₀ ≤ f t := by
  by_cases ht : t₀ < t₁
  · let f₀ : ℝ → ℝ := (Icc t₀ t₁).indicator f
    have hf₀_int : Integrable f₀ := (integrable_indicator_iff measurableSet_Icc).mpr hf
    have hvit := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
      hf₀_int.locallyIntegrable
    have hne₀ : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    have hne₁ : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hvit,
      ae_restrict_of_ae hne₀, ae_restrict_of_ae hne₁] with t ht_mem ht_lim ht0 ht1
    have ht₀' : t₀ < t := lt_of_le_of_ne ht_mem.1 ht0.symm
    have ht₁' : t < t₁ := lt_of_le_of_ne ht_mem.2 ht1
    have hf₀_eq : f₀ t = f t := indicator_of_mem ht_mem f
    have ht_left : Tendsto (fun a ↦ ⨍ y in Icc a t, f₀ y) (𝓝[<] t) (𝓝 (f t)) := by
      simpa only [hf₀_eq, Function.comp_def] using
        ht_lim.comp (Real.tendsto_Icc_vitaliFamily_left t)
    have hev : ∀ᶠ a in 𝓝[<] t, α₀ ≤ ⨍ y in Icc a t, f₀ y := by
      have hm : max t₀ (t - δ₀) < t := max_lt ht₀' (by linarith)
      have hmem : Ioo (max t₀ (t - δ₀)) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hm
      refine Filter.mem_of_superset hmem fun a ha ↦ ?_
      change α₀ ≤ ⨍ y in Icc a t, f₀ y
      have ha_t₀ : t₀ < a := (le_max_left _ _).trans_lt ha.1
      have ha_δ : t - a ≤ δ₀ := by linarith [(le_max_right t₀ (t - δ₀)).trans_lt ha.1]
      have hat : a < t := ha.2
      have hsub : Icc a t ⊆ Icc t₀ t₁ := Icc_subset_Icc ha_t₀.le ht₁'.le
      have hint_eq : ∫ y in Icc a t, f₀ y = ∫ y in Ioc a t, f y := by
        rw [setIntegral_congr_fun measurableSet_Icc fun y hy ↦ indicator_of_mem (hsub hy) f]
        exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      have hvol : volume.real (Icc a t) = t - a := by
        rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      rw [setAverage_eq, smul_eq_mul, hvol, hint_eq, inv_mul_eq_div, le_div_iff₀ (by linarith)]
      exact havg a t ha_t₀ hat ht₁'.le ha_δ
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_left hev
  · have hsub : Icc t₀ t₁ ⊆ {t₀} := fun t hm ↦ by
      have : t₁ ≤ t₀ := le_of_not_gt ht
      have : t = t₀ := le_antisymm (hm.2.trans this) hm.1
      simp [this]
    have h0 : volume.restrict (Icc t₀ t₁) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null hsub (measure_singleton t₀))
    rw [h0]; simp

/-- Lifts uniform small-interval matrix coercivity bounds on `Ioc a b ⊆ Icc t₀ t₁` to
`IsUniformlyPosDefOnIcc t₀ t₁ S` via countable rational approximation. -/
theorem isUniformlyPosDefOnIcc_of_forall_Ioc_average_ge {k : ℕ} {T : ℝ≥0} {t₀ t₁ δ₀ α₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ T) (hδ₀ : 0 < δ₀) (hα₀ : 0 < α₀)
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hS_symm : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), (S t).IsSymm)
    (hS_mem : MemDetLinfty T S)
    (havg : ∀ a b : ℝ, t₀ < a → a < b → b ≤ t₁ → b - a ≤ δ₀ →
      ∀ x : EuclideanSpace ℝ (Fin k),
        α₀ * ‖x‖ ^ 2 * (b - a) ≤ ∫ s in Ioc a b, ⟪matVecMul (S s) x, x⟫_ℝ) :
    IsUniformlyPosDefOnIcc t₀ t₁ S := by
  refine ⟨hS_symm, α₀, hα₀, ?_⟩
  let q2eu : (Fin k → ℚ) → EuclideanSpace ℝ (Fin k) := fun q ↦ WithLp.toLp 2 (fun i ↦ (q i : ℝ))
  obtain ⟨CS, hCS0, hCS⟩ := hS_mem.exists_ae_norm_le
  have hS_aem : AEStronglyMeasurable S (volume.restrict (Icc t₀ t₁)) := by
    by_cases ht : t₀ ≤ t₁
    · exact hS_mem.2.aestronglyMeasurable.mono_set (Icc_subset_Icc ht₀ ht₁)
    · rw [Icc_eq_empty ht, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure S
  have hCS_sub : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖S t‖ ≤ CS := by
    by_cases ht : t₀ ≤ t₁
    · exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₀ ht₁) hCS
    · rw [Icc_eq_empty ht, Measure.restrict_empty]; simp
  have hq : ∀ q : Fin k → ℚ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      α₀ * ‖q2eu q‖ ^ 2 ≤ ⟪matVecMul (S t) (q2eu q), q2eu q⟫_ℝ := fun q ↦ by
    have hf_aem : AEStronglyMeasurable (fun s ↦ ⟪matVecMul (S s) (q2eu q), q2eu q⟫_ℝ)
        (volume.restrict (Icc t₀ t₁)) :=
      ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
        continuous_const).comp_aestronglyMeasurable hS_aem
    have hf_int : IntegrableOn (fun s ↦ ⟪matVecMul (S s) (q2eu q), q2eu q⟫_ℝ) (Icc t₀ t₁) := by
      refine (integrableOn_const (C := CS * ‖q2eu q‖ ^ 2)
        (hs := measure_Icc_lt_top.ne)).mono' hf_aem ?_
      filter_upwards [hCS_sub] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
    exact ae_ge_of_forall_Ioc_average_ge hδ₀ hf_int fun a b ha hab hbT hba ↦
      havg a b ha hab hbT hba (q2eu q)
  filter_upwards [ae_all_iff.mpr hq] with t ht_all x
  have hx_seq : ∀ m : ℕ, ∃ q : Fin k → ℚ, ∀ i : Fin k,
      |(q i : ℝ) - x.ofLp i| < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hq_i (i : Fin k) : ∃ r : ℚ, |(r : ℝ) - x.ofLp i| < 1 / ((m : ℝ) + 1) := by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x.ofLp i - 1 / ((m : ℝ) + 1) <
        x.ofLp i + 1 / ((m : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨fun i ↦ (hq_i i).choose, fun i ↦ (hq_i i).choose_spec⟩
  choose qs hqs using hx_seq
  have hqs_tend : Tendsto (fun m ↦ q2eu (qs m)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ Real.sqrt k * (1 / ((m : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      calc ∑ i : Fin k, ((qs m i : ℝ) - x.ofLp i) ^ 2
          ≤ ∑ _ : Fin k, (1 / ((m : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |(qs m i : ℝ) - x.ofLp i| ≤ 1 / ((m : ℝ) + 1) := (hqs m i).le
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (k : ℝ) * (1 / ((m : ℝ) + 1)) ^ 2 := by simp
    · simpa using (tendsto_const_nhds (x := Real.sqrt k)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
  have h_lhs : Tendsto (fun m ↦ α₀ * ‖q2eu (qs m)‖ ^ 2) atTop (𝓝 (α₀ * ‖x‖ ^ 2)) :=
    (tendsto_const_nhds.mul ((continuous_norm.pow 2).tendsto x)).comp hqs_tend
  have h_rhs : Tendsto (fun m ↦ ⟪matVecMul (S t) (q2eu (qs m)), q2eu (qs m)⟫_ℝ) atTop
      (𝓝 ⟪matVecMul (S t) x, x⟫_ℝ) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ ⟪matVecMul (S t) y, y⟫_ℝ) :=
      (continuous_matVecMul.comp (continuous_const.prodMk continuous_id)).inner continuous_id
    exact (hcont.tendsto x).comp hqs_tend
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (.of_forall fun m ↦ ht_all (qs m))

/-- Transfers an integral over `Ioc a b` wrt `timeMeasure T` to a Lebesgue set integral on
`Ioc (a : ℝ) (b : ℝ)` when `b ≤ T`. -/
theorem setIntegral_timeMeasure_Ioc_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a b : ℝ≥0} (hbT : b ≤ T) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) T))) :
    ∫ t in Ioc a b, f (t : ℝ) ∂(timeMeasure T) = ∫ s in Ioc (a : ℝ) (b : ℝ), f s := by
  have hIoc_sub : Ioc (a : ℝ) (b : ℝ) ⊆ Ioc (0 : ℝ) T :=
    Ioc_subset_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hbT)
  have hIoc_Icc : Ioc (0 : ℝ) T ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self
  have hmeas : AEStronglyMeasurable f (Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)) := by
    rw [map_coe_timeMeasure T]
    exact hf.mono_measure (Measure.restrict_mono hIoc_Icc le_rfl)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext t; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [← hpre, ← setIntegral_map measurableSet_Ioc hmeas NNReal.continuous_coe.aemeasurable,
    map_coe_timeMeasure T, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hIoc_sub]

/-- Extracts coordinate `MemLp 2` from a `EuclideanSpace` `MemLp 2` map. -/
theorem memLp_coord {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (i : Fin d) :
    MemLp (fun x ↦ (f x).ofLp i) 2 μ :=
  hf.of_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

/-- Matrix-vector multiplication preserves `MemLp 2`. -/
theorem memLp_matVecMul {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ matVecMul M (f x)) 2 μ :=
  hf.of_le_mul (c := ‖M‖)
    (continuous_matVecMul.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hf.aestronglyMeasurable))
    (.of_forall fun x ↦ norm_matVecMul_le M (f x))

private lemma timeMeasure_Ioc_eq {T a b : ℝ≥0} (hbT : b ≤ T) :
    (timeMeasure T) (Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext t; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_timeMeasure T, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hbT)), Real.volume_Ioc]

/-- Integral of a constant scaled by `((b : ℝ) - a)⁻¹` over `Ioc a b` under `timeMeasure T`. -/
theorem integral_indicator_Ioc_timeMeasure {T a b : ℝ≥0} (hab : a < b) (hbT : b ≤ T)
    (c : ℝ) :
    ∫ t : ℝ≥0, (if t ∈ Ioc a b then ((b : ℝ) - a)⁻¹ * c else 0) ∂(timeMeasure T) = c := by
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have h_ind : (fun t ↦ if t ∈ Ioc a b then ((b : ℝ) - a)⁻¹ * c else 0) =
      (Ioc a b).indicator (fun _ ↦ ((b : ℝ) - a)⁻¹ * c) := by
    funext t; simp [Set.indicator_apply]
  rw [h_ind, integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply .univ, univ_inter, timeMeasure_Ioc_eq hbT,
    ENNReal.toReal_ofReal hba.le, ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]

/-- Scalar Cauchy–Schwarz inequality on `(timeMeasure T).restrict (Ioc a b)`. -/
theorem sq_setIntegral_Ioc_real_le_of_integrable {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {h : ℝ≥0 → ℝ} (hh : IntegrableOn h (Ioc a b) (timeMeasure T))
    (hh2 : IntegrableOn (fun t ↦ h t ^ 2) (Ioc a b) (timeMeasure T)) :
    (∫ t in Ioc a b, h t ∂(timeMeasure T)) ^ 2 ≤
      ((b : ℝ) - a) * ∫ t in Ioc a b, h t ^ 2 ∂(timeMeasure T) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hm_eq := timeMeasure_Ioc_eq (T := T) (a := a) (b := b) hbT
    have hm_lt : (timeMeasure T) (Ioc a b) < ⊤ := hm_eq ▸ ENNReal.ofReal_lt_top
    have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    have hL : (timeMeasure T).real (Ioc a b) = (b : ℝ) - a := by
      rw [Measure.real_def, hm_eq, ENNReal.toReal_ofReal hba.le]
    rw [← hL]
    let I : ℝ := ∫ r in Ioc a b, h r ∂(timeMeasure T)
    let L : ℝ := (timeMeasure T).real (Ioc a b)
    have hfin : IsFiniteMeasure ((timeMeasure T).restrict (Ioc a b)) := by
      refine ⟨?_⟩; rw [Measure.restrict_apply .univ, univ_inter]; exact hm_lt
    have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ I ^ 2) (Ioc a b) (timeMeasure T) := integrableOn_const
    have h2 : IntegrableOn (fun t ↦ 2 * I * L * h t) (Ioc a b) (timeMeasure T) :=
      hh.const_mul (2 * I * L)
    have h3 : IntegrableOn (fun t ↦ L ^ 2 * h t ^ 2) (Ioc a b) (timeMeasure T) :=
      hh2.const_mul (L ^ 2)
    have h12 : IntegrableOn (fun t ↦ I ^ 2 - 2 * I * L * h t) (Ioc a b) (timeMeasure T) :=
      h1.sub h2
    have hexp : 0 ≤ ∫ t in Ioc a b, (I - L * h t) ^ 2 ∂(timeMeasure T) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun t ↦ (I - L * h t) ^ 2) =
        fun t ↦ (I ^ 2 - 2 * I * L * h t) + L ^ 2 * h t ^ 2 := by
      funext t; ring
    rw [hid, integral_add h12 h3, integral_sub h1 h2, integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply .univ, univ_inter, ← Measure.real_def,
      integral_const_mul, integral_const_mul] at hexp
    change 0 ≤ L * I ^ 2 - 2 * I * L * I + L ^ 2 * ∫ t in Ioc a b, h t ^ 2 ∂(timeMeasure T)
      at hexp
    have hmul : 0 ≤ L * (L * ∫ t in Ioc a b, h t ^ 2 ∂(timeMeasure T) - I ^ 2) := by linarith
    have hsub := nonneg_of_mul_nonneg_right hmul (by dsimp only [L]; linarith)
    linarith

/-- Cauchy–Schwarz inequality for set integrals on `(timeMeasure T).restrict (Ioc a b)`. -/
theorem norm_sq_setIntegral_Ioc_le {d : ℕ} {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (timeMeasure T)) :
    ‖∫ t in Ioc a b, g t ∂(timeMeasure T)‖ ^ 2 ≤
      ((b : ℝ) - a) * ∫ t in Ioc a b, ‖g t‖ ^ 2 ∂(timeMeasure T) := by
  let μ := timeMeasure T
  let s : Set ℝ≥0 := Ioc a b
  have hg_int : IntegrableOn g s μ := (hg.integrable one_le_two).integrableOn
  have hsq_int (i : Fin d) : IntegrableOn (fun t ↦ ((g t).ofLp i) ^ 2) s μ := by
    have h_lp := memLp_coord hg i
    simpa only [Real.norm_eq_abs, sq_abs] using h_lp.norm.integrable_sq.integrableOn
  rw [EuclideanSpace.real_norm_sq_eq]
  have hproj (i : Fin d) : (∫ t in s, g t ∂μ).ofLp i = ∫ t in s, (g t).ofLp i ∂μ :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  calc ∑ i : Fin d, ((∫ t in s, g t ∂μ).ofLp i) ^ 2
      = ∑ i : Fin d, (∫ t in s, (g t).ofLp i ∂μ) ^ 2 := by simp_rw [hproj]
    _ ≤ ∑ i : Fin d, ((b : ℝ) - a) * ∫ t in s, ((g t).ofLp i) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ ↦
          sq_setIntegral_Ioc_real_le_of_integrable hab hbT
            ((memLp_coord hg i).integrable one_le_two).integrableOn (hsq_int i)
    _ = ((b : ℝ) - a) * ∑ i : Fin d, ∫ t in s, ((g t).ofLp i) ^ 2 ∂μ := by rw [← Finset.mul_sum]
    _ = ((b : ℝ) - a) * ∫ t in s, ‖g t‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hsq_int i]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        exact (EuclideanSpace.real_norm_sq_eq (g t)).symm

end LebesgueDiffAndCauchySchwarz

/-! ### 2. Subinterval Restriction and Local Uniqueness of `IsForwardStateSol` -/

section SubintervalForwardState

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m d : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma brownianItoProcess_stop_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (S : ℝ≥0) {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (h : IsBrownianItoProcess hW X₀ b σ X) :
    IsBrownianItoProcess hW X₀ (fun t ω ↦ if t ≤ S then b t ω else 0)
      (fun t ω ↦ if t ≤ S then σ t ω else 0) (fun t ω ↦ X (min t S) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine isBrownianItoProcess_iff.mpr ⟨h.stronglyMeasurable_init, h.memLp_init,
    h.brownianIntegrable_drift.ite_le_const S, h.brownianIntegrable_diffusion.ite_le_const S,
    fun t ↦ (h.stronglyAdapted (min t S)).mono (ℱ.mono (min_le_left t S)),
    h.ae_continuous.mono fun _ hω ↦ hω.comp (continuous_id.min continuous_const), fun t ↦ ?_⟩
  filter_upwards [h.ae_eq_decomp (min t S),
    (hW.itoIntegral_indicator_Iic_indist hc h.brownianIntegrable_diffusion S).ae_eq_eval t]
    with ω hXω hIω
  have hb_ae : (fun s ↦ if s ≤ S then b s ω else 0) =ᵐ[timeMeasure t]
      (Iic (min t S)).indicator (fun s ↦ b s ω) :=
    (ae_timeMeasure_mem_Ioc t).mono fun s hs ↦ by
      by_cases hsS : s ≤ S
      · simp [hsS, hs.2]
      · simp [hsS, show ¬ s ≤ min t S from fun hm ↦ hsS (hm.trans (min_le_right _ _))]
  have hb_eq : ∫ s, (if s ≤ S then b s ω else 0) ∂(timeMeasure t) =
      ∫ s, b s ω ∂(timeMeasure (min t S)) := by
    rw [integral_congr_ae hb_ae, integral_indicator measurableSet_Iic,
      timeMeasure_restrict_Iic_of_le (min_le_left t S)]
  have hIω' : hW.itoIntegral (fun t ω ↦ if t ≤ S then σ t ω else 0) t ω =
      hW.itoIntegral σ (min t S) ω := hIω
  rw [hXω, hb_eq, hIω']

/-- Restricts progressive measurability from `[0, T]` to `[0, a]` (`a ≤ T`). -/
theorem isProgMeasurableOn_mono_le {E : Type*} [NormedAddCommGroup E] {a T : ℝ≥0}
    (haT : a ≤ T) {v : ℝ≥0 → Ω → E} (hv : IsProgMeasurableOn ℱ T v) :
    IsProgMeasurableOn ℱ a v := fun t ht ↦ hv t (ht.trans haT)

/-- Restricts `MemProgressiveL2` from `[0, T]` to `[0, a]` (`a ≤ T`). -/
theorem memProgressiveL2_mono_le {E : Type*} [NormedAddCommGroup E] [SFinite P] {a T : ℝ≥0}
    (haT : a ≤ T) {v : ℝ≥0 → Ω → E} (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P a v :=
  ⟨isProgMeasurableOn_mono_le haT hv.1,
    hv.2.mono_measure (by
      rw [← timeMeasure_restrict_Iic_of_le haT]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl)⟩

/-- Restricts `MemContinuousL2` from `[0, T]` to `[0, a]` (`a ≤ T`). -/
theorem memContinuousL2_mono_le {E : Type*} [NormedAddCommGroup E]
    {a T : ℝ≥0} (haT : a ≤ T) {X : ℝ≥0 → Ω → E} (hX : MemContinuousL2 ℱ P T X) :
    MemContinuousL2 ℱ P a X := by
  refine ⟨isProgMeasurableOn_mono_le haT hX.1,
    hX.2.1.mono fun _ hc ↦ hc.mono (Icc_subset_Icc_right haT), ?_⟩
  let Sa : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 a)
  let ST : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  have haesm : AEStronglyMeasurable Sa P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) a)
    have : Countable D := hDc.to_subtype
    refine (Measurable.iSup fun q : D ↦
      ((hX.1.stronglyMeasurable_eval (q.1.2.2.trans haT)).mono (ℱ.le _)).norm.measurable)
        |>.aestronglyMeasurable.congr (hX.2.1.mono fun ω hcX ↦ ?_)
    dsimp only [Sa]; rw [Set.image_eq_range, sSup_range]
    exact hDd.ciSup' (continuousOn_iff_continuous_domRestrict.mp
      (hcX.mono (Icc_subset_Icc_right haT)).norm)
  refine hX.2.2.of_le haesm (hX.2.1.mono fun ω hcX ↦ ?_)
  have hbddT : BddAbove ((fun t ↦ ‖X t ω‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove
  have hne : ((fun t ↦ ‖X t ω‖) '' Icc 0 a).Nonempty := ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hle : Sa ω ≤ ST ω := csSup_le_csSup hbddT hne (image_mono (Icc_subset_Icc_right haT))
  have hnn : 0 ≤ Sa ω := (norm_nonneg (X 0 ω)).trans (le_csSup
    (isCompact_Icc.image_of_continuousOn (hcX.mono (Icc_subset_Icc_right haT)).norm).bddAbove
    ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]; exact hle

/-- Continuity of `expectedProcess P X` on `Icc 0 T` for `MemContinuousL2` processes. -/
theorem continuousOn_expectedProcess [IsProbabilityMeasure P] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : MemContinuousL2 ℱ P T X) :
    ContinuousOn (expectedProcess P X) (Icc 0 T) := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_seqContinuous.mpr fun u t₀ hu ↦ ?_)
  simpa only [Function.comp_def, Set.domRestrict_apply, expectedProcess_apply] using
    tendsto_integral_of_dominated_convergence S
      (fun k ↦ ((hX.1.stronglyMeasurable_eval (u k).2.2).mono (ℱ.le _)).aestronglyMeasurable)
      (hX.2.2.integrable one_le_two)
      (fun k ↦ hX.2.1.mono fun ω hcX ↦
        le_csSup (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove ⟨u k, (u k).2, rfl⟩)
      (hX.2.1.mono fun ω hcX ↦ (hcX t₀ t₀.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtype_val.tendsto t₀).comp hu) (.of_forall fun k ↦ (u k).2)))

/-- Restricts an `IsForwardStateSol` on `[0, T]` to any subhorizon `[0, a]` with `a ≤ T`. -/
theorem IsForwardStateSol.mono_le {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a T : ℝ≥0} (haT : a ≤ T)
    {c : MeanFieldCoeffs n m} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hsol : IsForwardStateSol hW T c ξ u v X) : IsForwardStateSol hW a c ξ u v X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm_prod : (timeMeasure a).prod P ≤ (timeMeasure T).prod P := prod_timeMeasure_mono P haT
  refine ⟨memContinuousL2_mono_le haT hsol.1, hsol.2.memAtTimeL2_init,
    memProgressiveL2_mono_le haT hsol.2.memProgressiveL2_drift,
    memProgressiveL2_mono_le haT hsol.2.memProgressiveL2_diffusion,
    isProgMeasurableOn_mono_le haT hsol.2.isProgMeasurableOn,
    hsol.2.ae_continuousOn.mono fun _ hcX ↦ hcX.mono (Icc_subset_Icc_right haT), fun i ↦ ?_⟩
  obtain ⟨bᵢ, σᵢ, hbᵢ, hσᵢ, hi⟩ := hsol.2.2.2.2.2.2 i
  have hae_a : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure a).prod P), p.1 ≤ a := ae_prod_le_of_timeMeasure P a
  have hb_ae : Function.uncurry (fun t ω ↦ if t ≤ a then bᵢ t ω else 0) =ᵐ[(timeMeasure a).prod P]
      Function.uncurry (fun t ω ↦ (meanFieldSDEDrift P c.A c.AHat
        (forwardStateInhomog P c u v) X t ω).ofLp i) := by
    filter_upwards [hae_a, hbᵢ.filter_mono (ae_mono hm_prod)] with p hp hbp
    dsimp only [Function.uncurry] at hbp ⊢
    simp only [hp, ↓reduceIte]; exact hbp
  have hσ_ae : Function.uncurry (fun t ω ↦ if t ≤ a then σᵢ t ω else 0) =ᵐ[(timeMeasure a).prod P]
      Function.uncurry (fun t ω ↦ (meanFieldSDEDiff P 0 0 v X t ω).ofLp i) := by
    filter_upwards [hae_a, hσᵢ.filter_mono (ae_mono hm_prod)] with p hp hσp
    dsimp only [Function.uncurry] at hσp ⊢
    simp only [hp, ↓reduceIte]; exact hσp
  have hi_stop := brownianItoProcess_stop_const hW hc a hi
  have hX_stop : (fun t ω ↦ (X (min (min t a) T) ω).ofLp i) = fun t ω ↦ (X (min t a) ω).ofLp i := by
    funext t ω; rw [min_eq_left ((min_le_right t a).trans haT)]
  exact ⟨_, _, hb_ae, hσ_ae, hX_stop ▸ hi_stop⟩

private lemma memDetLinfty_mono_le' {E : Type*} [NormedAddCommGroup E] {a T : ℝ≥0} (haT : a ≤ T)
    {M : ℝ → E} (hM : MemDetLinfty T M) : MemDetLinfty a M := by
  have hincl : Continuous (fun r : Icc (0 : ℝ) a ↦ (⟨r.1, ⟨r.2.1,
      r.2.2.trans (NNReal.coe_le_coe.mpr haT)⟩⟩ : Icc (0 : ℝ) T)) :=
    continuous_subtype_val.subtype_mk _
  exact ⟨hM.1.comp_measurable hincl.measurable,
    hM.2.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr haT))
      le_rfl)⟩

/-- Local causal uniqueness on `[0, a]` (`a ≤ T`) when two controls `(u₁, v₁)` and `(u₂, v₂)` agree
for all `t ≤ a`. -/
theorem IsForwardStateSol.ae_eq_on_Icc_of_eq_left {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a T : ℝ≥0} (haT : a ≤ T)
    {c : MeanFieldCoeffs n m} (hc_bd : IsBoundedCoeffs T c)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hv₁ : MemProgressiveL2 ℱ P T v₁)
    (hsol₁ : IsForwardStateSol hW T c ξ u₁ v₁ X₁)
    (hsol₂ : IsForwardStateSol hW T c ξ u₂ v₂ X₂)
    (heq : ∀ t ≤ a, ∀ ω, u₁ t ω = u₂ t ω ∧ v₁ t ω = v₂ t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 a, X₁ t ω = X₂ t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1a := hsol₁.mono_le hc haT
  have h2a := hsol₂.mono_le hc haT
  have hc_a : IsBoundedCoeffs a c :=
    ⟨memDetLinfty_mono_le' haT hc_bd.1, memDetLinfty_mono_le' haT hc_bd.2.1,
     memDetLinfty_mono_le' haT hc_bd.2.2.1, memDetLinfty_mono_le' haT hc_bd.2.2.2.1,
     memDetLinfty_mono_le' haT hc_bd.2.2.2.2.1, memDetLinfty_mono_le' haT hc_bd.2.2.2.2.2⟩
  have hae_a := ae_prod_le_of_timeMeasure P a
  have hEu (t : ℝ≥0) (ht : t ≤ a) : expectedProcess P u₁ t = expectedProcess P u₂ t := by
    simp only [expectedProcess_apply]; congr 1; funext ω; exact (heq t ht ω).1
  have hEv (t : ℝ≥0) (ht : t ≤ a) : expectedProcess P v₁ t = expectedProcess P v₂ t := by
    simp only [expectedProcess_apply]; congr 1; funext ω; exact (heq t ht ω).2
  have hdrift_mp : MemProgressiveL2 ℱ P a
      (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u₁ v₁) X₂) := by
    have h1 := ((h2a.1.memProgressiveL2.matVecMul hc_a.1).add
      (h2a.1.memProgressiveL2.expectedProcess.matVecMul hc_a.2.1)).add
      (memProgressiveL2_forwardStateInhomog hc_a (memProgressiveL2_mono_le haT hu₁)
        (memProgressiveL2_mono_le haT hv₁))
    have heq_d : meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u₁ v₁) X₂ =
        ((fun (t : ℝ≥0) ω ↦ matVecMul (c.A (t : ℝ)) (X₂ t ω)) +
          fun (t : ℝ≥0) ω ↦ matVecMul (c.AHat (t : ℝ)) (expectedProcess P X₂ t)) +
          forwardStateInhomog P c u₁ v₁ := by
      funext t ω; exact meanFieldSDEDrift_apply P c.A c.AHat (forwardStateInhomog P c u₁ v₁) X₂ t ω
    simpa only [heq_d] using h1
  have hdiff_mp : MemProgressiveL2 ℱ P a (meanFieldSDEDiff P 0 0 v₁ X₂) := by
    have h1 := ((h2a.1.memProgressiveL2.matVecMul (memDetLinfty_zero a)).add
      (h2a.1.memProgressiveL2.expectedProcess.matVecMul (memDetLinfty_zero a))).add
      (memProgressiveL2_mono_le haT hv₁)
    have heq_df : meanFieldSDEDiff P 0 0 v₁ X₂ =
        ((fun (t : ℝ≥0) ω ↦ matVecMul ((0 : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)) (X₂ t ω)) +
          fun (t : ℝ≥0) ω ↦
            matVecMul ((0 : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)) (expectedProcess P X₂ t)) +
          v₁ := by
      funext t ω; exact meanFieldSDEDiff_apply P 0 0 v₁ X₂ t ω
    simpa only [heq_df] using h1
  have h2a' : IsForwardStateSol hW a c ξ u₁ v₁ X₂ := by
    refine ⟨h2a.1, h2a.2.congr h2a.2.memAtTimeL2_init .rfl hdrift_mp ?_ hdiff_mp ?_
      h2a.1.1 h2a.1.2.1 fun _ _ ↦ .rfl⟩
    · filter_upwards [hae_a] with p hp
      dsimp only [Function.uncurry]
      rw [meanFieldSDEDrift_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
        forwardStateInhomog_apply, (heq p.1 hp p.2).1, (heq p.1 hp p.2).2, hEu p.1 hp, hEv p.1 hp]
    · filter_upwards [hae_a] with p hp
      dsimp only [Function.uncurry]
      rw [meanFieldSDEDiff_apply, meanFieldSDEDiff_apply, (heq p.1 hp p.2).2]
  exact h1a.ae_eq_on_Icc hc hc_a h2a'

end SubintervalForwardState

end Papers.arxiv_2412_20650

end
