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

public import Papers.arxiv_2408_10068.Defs
public import Papers.arxiv_2408_10068.SupportCharacterization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Analytical Properties of the Support Parametrization

Monotonicity, interval sign-persistence of `deriv (xMap γ A B)`, asymptotic behavior as
`h → ±∞`, and limiting behavior near isolated atoms of `B` for `arXiv:2408.10068`, proved under
standard Lean axioms.

## Main declarations & source correspondence

* `\label{prop:x_h_increasing}` (`draft.tex:768-781`): `xMap_lt_xMap_of_deriv_pos`.
* `\label{prop:no_decreasing_in_middle}` (`draft.tex:782-788`): `deriv_xMap_pos_on_Icc`.
* `\label{prop:x_as_h_approach_infty}` (`draft.tex:789-797`):
  `exists_Iio_union_Ioi_subset_supportDomainH_and_tendsto`.
* `\label{prop:when_h_approaches_discontinuous_point_of_B}` (`draft.tex:798-808`):
  `tendsto_xMap_and_deriv_of_isolated_support`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory Set
open scoped Topology

/-! ### Internal integrability, support-atom, and calculus helpers -/

private theorem memLp_two_of_support_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f μ) (M : ℝ) (hbd : ∀ x ∈ μ.support, |f x| ≤ M) : MemLp f 2 μ :=
  (memLp_top_of_bound (f := f) hm M (Filter.Eventually.mono Measure.support_mem_ae fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hbd x hx)).mono_exponent (by norm_num)

private theorem memLp_inv_sub_two {B : Measure ℝ} [IsFiniteMeasure B] {h : ℝ}
    (hh : h ∉ B.support) : MemLp (fun τ : ℝ ↦ (τ - h)⁻¹) 2 B := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl h hh
  exact memLp_two_of_support_bound ((measurable_id.sub_const h).inv).aestronglyMeasurable δ⁻¹
    fun τ hτ ↦ by
      rw [abs_inv]; exact inv_anti₀ hδ (not_lt.mp fun hlt ↦
        hball (by rwa [Metric.mem_ball, Real.dist_eq]) hτ)

private theorem one_add_mul_ne_zero_of_mem_extDomainA {A : Measure ℝ} {m : ℝ}
    (hm : m ∈ extDomainA A) {u : ℝ} (hu : u ∈ A.support) : 1 + u * m ≠ 0 := by
  rcases mem_extDomainA_iff.mp hm with ⟨rfl, _⟩ | ⟨hm0, hnot⟩
  · simp
  · exact fun h0 ↦ hnot ((show u = -m⁻¹ by field_simp [hm0]; linarith) ▸ hu)

private theorem abs_div_one_add_le_of_mul_ge_two {u m : ℝ} (hm : m ≠ 0) (h : 2 ≤ |u| * |m|) :
    |u / (1 + u * m)| ≤ 2 / |m| := by
  have hm_pos : 0 < |m| := abs_pos.mpr hm
  have htri := abs_sub_abs_le_abs_sub (u * m) (-1 : ℝ)
  rw [sub_neg_eq_add, add_comm, abs_neg, abs_one, abs_mul] at htri
  rw [abs_div, div_le_iff₀ (by linarith)]
  exact (by field_simp [hm_pos.ne'] : |u| = (2 / |m|) * (|u| * |m| / 2)).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem memLp_div_one_add_two {A : Measure ℝ} [IsFiniteMeasure A] {m : ℝ}
    (hm : m ∈ extDomainA A) : MemLp (fun u : ℝ ↦ u / (1 + u * m)) 2 A := by
  have ⟨M, hM⟩ : ∃ M : ℝ, ∀ u ∈ A.support, |u / (1 + u * m)| ≤ M := by
    rcases mem_extDomainA_iff.mp hm with ⟨rfl, hcomp⟩ | ⟨hm0, hnot⟩
    · obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
      exact ⟨R, fun u hu ↦ by
        rw [mul_zero, add_zero, div_one]
        simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hu)⟩
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl (-m⁻¹) hnot
      have hm_pos : 0 < |m| := abs_pos.mpr hm0
      refine ⟨max (2 / |m|) (2 / (m ^ 2 * δ)), fun u hu ↦ ?_⟩
      by_cases hbig : 2 / |m| ≤ |u|
      · exact (abs_div_one_add_le_of_mul_ge_two hm0
          ((div_le_iff₀ hm_pos).mp hbig)).trans (le_max_left _ _)
      · push Not at hbig
        have hdist : δ ≤ |u + m⁻¹| := not_lt.mp fun hlt ↦
          hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]) hu
        have hden : |m| * δ ≤ |1 + u * m| := by
          rw [show 1 + u * m = m * (u + m⁻¹) by field_simp [hm0]; ring, abs_mul]
          exact mul_le_mul_of_nonneg_left hdist hm_pos.le
        refine le_trans ?_ (le_max_right _ _)
        rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (mul_pos hm_pos hδ) hden)]
        exact hbig.le.trans ((by rw [← sq_abs m]; field_simp [hm_pos.ne', hδ.ne'] :
          2 / |m| = (2 / (m ^ 2 * δ)) * (|m| * δ)).trans_le
          (mul_le_mul_of_nonneg_left hden (by positivity)))
  exact memLp_two_of_support_bound
    (measurable_id.div (measurable_const.add (measurable_id.mul_const m))).aestronglyMeasurable
    M hM

private theorem abs_setIntegral_le_of_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ x ∂(μ.restrict s), |f x| ≤ C) :
    |∫ x in s, f x ∂μ| ≤ C := by
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ.restrict s) (f := f)
    (C := C) (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)
  have hle : (μ.restrict s).real Set.univ ≤ 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  rw [Real.norm_eq_abs] at hnorm; exact hnorm.trans (mul_le_of_le_one_right hC hle)

private theorem abs_integral_le_of_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ x ∂μ, |f x| ≤ C) : |∫ x : ℝ, f x ∂μ| ≤ C := by
  simpa using abs_setIntegral_le_of_ae_le (μ := μ) (s := Set.univ) hC (by simpa using hae)

private theorem isolated_support_atom_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p a b : ℝ} (hp : p ∈ μ.support) (hap : a < p) (hpb : p < b)
    (hcompl : Set.Ioo a p ∪ Set.Ioo p b ⊆ μ.supportᶜ) :
    0 < μ.real {p} ∧ ∀ᵐ τ ∂(μ.restrict {p}ᶜ), min (p - a) (b - p) ≤ |τ - p| := by
  have hIoo_pos : 0 < μ (Set.Ioo a b) := by_contra fun hle ↦
    (Measure.notMem_support_iff_exists.mpr ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds ⟨hap, hpb⟩,
      le_antisymm (not_lt.mp hle) bot_le⟩) hp
  have hdiff_null : μ (Set.Ioo a b \ {p}) = 0 := measure_mono_null (fun τ hτ ↦
    (lt_trichotomy τ p).elim (fun h ↦ hcompl (Or.inl ⟨hτ.1.1, h⟩))
      fun h ↦ h.elim (fun heq ↦ absurd heq hτ.2) (fun h ↦ hcompl (Or.inr ⟨h, hτ.1.2⟩)))
    Measure.measure_compl_support
  have hsing_pos : 0 < μ {p} := hIoo_pos.trans_le (by
    simpa [hdiff_null] using (measure_mono (μ := μ) fun τ (hτ : τ ∈ Set.Ioo a b) ↦
      if hτp : τ = p then Or.inl hτp else Or.inr ⟨hτ, hτp⟩).trans
        (measure_union_le {p} (Set.Ioo a b \ {p})))
  refine ⟨ENNReal.toReal_pos hsing_pos.ne' (measure_ne_top μ {p}), ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_singleton p).compl,
    ae_restrict_of_ae (Measure.support_mem_ae : ∀ᵐ τ ∂μ, τ ∈ μ.support)] with τ hτ_ne hτ_supp
  rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
  · have := not_lt.mp fun ha ↦ hcompl (Or.inl ⟨ha, hlt⟩) hτ_supp
    rw [abs_of_neg (sub_neg.mpr hlt)]; exact (min_le_left _ _).trans (by linarith)
  · have := not_lt.mp fun hb ↦ hcompl (Or.inr ⟨hgt, hb⟩) hτ_supp
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)]; exact (min_le_right _ _).trans (by linarith)

private theorem tendsto_sub_nhdsNE (h₀ : ℝ) : Tendsto (fun h : ℝ ↦ h₀ - h) (𝓝[≠] h₀) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := h₀)).sub
    ((continuousAt_id (x := h₀)).tendsto.mono_left nhdsWithin_le_nhds)

/-! ### Proposition 4.1: Strict monotonicity of `xMap` on increasing points -/

private theorem one_sub_deriv_xMap_eq {γ : ℝ} {A B : Measure ℝ}
    [IsFiniteMeasure A] [IsFiniteMeasure B] {h : ℝ} (hh : h ∈ supportDomainH A B) :
    γ * (∫ u : ℝ, (u / (1 + u * realStieltjesB B h)) ^ 2 ∂A) * (∫ τ : ℝ, (τ - h)⁻¹ ^ 2 ∂B) =
      1 - deriv (xMap γ A B) h := by
  rw [deriv_xMap hh, xMapDerivExpr_apply]; simp only [div_pow, inv_pow]; ring

/-- **Proposition 4.1**: If `h₁ < h₂` lie in
`supportDomainH A B` with `0 < deriv (xMap γ A B) h₁` and `0 < deriv (xMap γ A B) h₂`, then
`xMap γ A B h₁ < xMap γ A B h₂`. -/
theorem xMap_lt_xMap_of_deriv_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ∈ supportDomainH A B) (hh₂ : h₂ ∈ supportDomainH A B)
    (h₁₂ : h₁ < h₂) (hd₁ : 0 < deriv (xMap γ A B) h₁) (hd₂ : 0 < deriv (xMap γ A B) h₂) :
    xMap γ A B h₁ < xMap γ A B h₂ := by
  let m₁ := realStieltjesB B h₁; let m₂ := realStieltjesB B h₂
  let f₁ : ℝ → ℝ := fun u ↦ u / (1 + u * m₁); let f₂ : ℝ → ℝ := fun u ↦ u / (1 + u * m₂)
  let g₁ : ℝ → ℝ := fun τ ↦ (τ - h₁)⁻¹; let g₂ : ℝ → ℝ := fun τ ↦ (τ - h₂)⁻¹
  have hf₁ := memLp_div_one_add_two (mem_supportDomainH_iff.mp hh₁).2
  have hf₂ := memLp_div_one_add_two (mem_supportDomainH_iff.mp hh₂).2
  have hg₁ := memLp_inv_sub_two (mem_supportDomainH_iff.mp hh₁).1
  have hg₂ := memLp_inv_sub_two (mem_supportDomainH_iff.mp hh₂).1
  have hm_diff : m₁ - m₂ = (h₁ - h₂) * ∫ τ : ℝ, g₁ τ * g₂ τ ∂B := by
    rw [show m₁ = ∫ τ : ℝ, g₁ τ ∂B from realStieltjesB_apply B h₁,
      show m₂ = ∫ τ : ℝ, g₂ τ ∂B from realStieltjesB_apply B h₂,
      ← integral_sub (hg₁.integrable one_le_two) (hg₂.integrable one_le_two), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.mono Measure.support_mem_ae fun τ hτ ↦ ?_)
    have hne₁ : τ - h₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_supportDomainH_iff.mp hh₁).1 (h ▸ hτ)
    have hne₂ : τ - h₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_supportDomainH_iff.mp hh₂).1 (h ▸ hτ)
    dsimp only [g₁, g₂]; field_simp [hne₁, hne₂]; ring
  have hA_diff : (∫ u : ℝ, f₁ u ∂A) - ∫ u : ℝ, f₂ u ∂A =
      -(m₁ - m₂) * ∫ u : ℝ, f₁ u * f₂ u ∂A := by
    rw [← integral_sub (hf₁.integrable one_le_two) (hf₂.integrable one_le_two),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.mono Measure.support_mem_ae fun u hu ↦ ?_)
    have hne₁ := one_add_mul_ne_zero_of_mem_extDomainA (mem_supportDomainH_iff.mp hh₁).2 hu
    have hne₂ := one_add_mul_ne_zero_of_mem_extDomainA (mem_supportDomainH_iff.mp hh₂).2 hu
    dsimp only [f₁, f₂]; rw [div_sub_div _ _ hne₁ hne₂, div_mul_div_comm, ← mul_div_assoc]
    congr 1; ring
  have hx_diff : xMap γ A B h₁ - xMap γ A B h₂ =
      (h₁ - h₂) * (1 - γ * (∫ u : ℝ, f₁ u * f₂ u ∂A) * ∫ τ : ℝ, g₁ τ * g₂ τ ∂B) := by
    rw [xMap_apply, xMap_apply, show (h₁ + γ * ∫ u : ℝ, f₁ u ∂A) - (h₂ + γ * ∫ u : ℝ, f₂ u ∂A) =
      (h₁ - h₂) + γ * ((∫ u : ℝ, f₁ u ∂A) - ∫ u : ℝ, f₂ u ∂A) by ring, hA_diff, hm_diff]; ring
  have hP1 := one_sub_deriv_xMap_eq (γ := γ) hh₁; have hP2 := one_sub_deriv_xMap_eq (γ := γ) hh₂
  let a₁ := 1 - deriv (xMap γ A B) h₁; let a₂ := 1 - deriv (xMap γ A B) h₂
  let c := γ * (∫ u : ℝ, f₁ u * f₂ u ∂A) * ∫ τ : ℝ, g₁ τ * g₂ τ ∂B
  have hnn : ∀ {h : ℝ}, h ∈ supportDomainH A B → 0 ≤ 1 - deriv (xMap γ A B) h := fun hh ↦
    (one_sub_deriv_xMap_eq (γ := γ) hh) ▸ mul_nonneg (mul_nonneg hγ (integral_nonneg
      fun _ ↦ sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have ha₁_nn : 0 ≤ a₁ := hnn hh₁; have ha₂_nn : 0 ≤ a₂ := hnn hh₂
  have hc_sq : c ^ 2 ≤ a₁ * a₂ := by
    rw [show c ^ 2 = γ ^ 2 * ((∫ u : ℝ, f₁ u * f₂ u ∂A) ^ 2 * (∫ τ : ℝ, g₁ τ * g₂ τ ∂B) ^ 2) by
        dsimp [c]; ring,
      show a₁ * a₂ = γ ^ 2 * (((∫ u : ℝ, f₁ u ^ 2 ∂A) * ∫ u : ℝ, f₂ u ^ 2 ∂A) *
        ((∫ τ : ℝ, g₁ τ ^ 2 ∂B) * ∫ τ : ℝ, g₂ τ ^ 2 ∂B)) by dsimp [a₁, a₂]; rw [← hP1, ← hP2]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁ hf₂)
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg₁ hg₂) (sq_nonneg _)
      (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (sq_nonneg γ)
  have hc_lt : c < 1 := by nlinarith [show a₁ * a₂ < 1 by nlinarith]
  linarith [hx_diff ▸ mul_neg_of_neg_of_pos (sub_neg.mpr h₁₂) (sub_pos.mpr hc_lt)]

/-! ### Proposition 4.2: Positivity of `deriv xMap` on intervals -/

private theorem exists_deriv_pos_near_first_max {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (hf_diff : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ f t)
    (hdu : 0 < deriv f u) (hdv : deriv f v < 0) : ∃ a ∈ Set.Ioo u v, 0 < deriv f a ∧ f v < f a := by
  obtain ⟨p, hp_mem, hp_max⟩ := isCompact_Icc.exists_isMaxOn ⟨u, le_rfl, huv.le⟩ hf_cont
  let M₀ : ℝ := f p
  have ⟨q₁, hq₁, hq₁_gt⟩ : ∃ t ∈ Set.Ioo u v, f u < f t := by
    have hlim := (hf_diff u ⟨le_rfl, huv.le⟩).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono u (s := Set.Ioi u) fun _ hx ↦ ne_of_gt hx)
    obtain ⟨t, ht, hp⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT huv) (hlim.eventually (lt_mem_nhds hdu))).exists
    rw [slope_def_field] at hp
    exact ⟨t, ht, sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hp)⟩
  have ⟨q₂, hq₂, hq₂_gt⟩ : ∃ t ∈ Set.Ioo u v, f v < f t := by
    have hlim := (hf_diff v ⟨huv.le, le_rfl⟩).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono v (s := Set.Iio v) fun _ hx ↦ ne_of_lt hx)
    obtain ⟨t, ht, hn⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT huv) (hlim.eventually (gt_mem_nhds hdv))).exists
    rw [slope_def_field] at hn
    have hs : 0 < (f t - f v) / (t - v) * (t - v) := mul_pos_of_neg_of_neg hn (sub_neg.mpr ht.2)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht.2.ne)] at hs; exact ⟨t, ht, sub_pos.mp hs⟩
  have hM₀_gt₁ : f u < M₀ := hq₁_gt.trans_le (hp_max ⟨hq₁.1.le, hq₁.2.le⟩)
  have hM₀_gt₂ : f v < M₀ := hq₂_gt.trans_le (hp_max ⟨hq₂.1.le, hq₂.2.le⟩)
  let S : Set ℝ := Set.Icc u v ∩ f ⁻¹' {M₀}; let t_L : ℝ := sInf S
  have htL_mem : t_L ∈ S := (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨p, hp_mem, rfl⟩ ⟨u, fun _ (ht : _ ∈ S) ↦ ht.1.1⟩
  have htL_val : f t_L = M₀ := htL_mem.2
  have htL_gt : u < t_L := lt_of_le_of_ne htL_mem.1.1 fun h ↦ by linarith [h ▸ htL_val]
  have htL_lt : t_L < v := lt_of_le_of_ne htL_mem.1.2 fun h ↦ by linarith [h ▸ htL_val]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (Icc_mem_nhds htL_gt htL_lt)) (M₀ - f v) (sub_pos.mpr hM₀_gt₂)
  let d := min ((t_L - u) / 2) (δ / 2); let t₀ := t_L - d
  have ht₀_lt : t₀ < t_L := sub_lt_self t_L (lt_min (by linarith) (half_pos hδ))
  have ht₀_mem : t₀ ∈ Set.Icc u v :=
    ⟨by dsimp [t₀, d]; linarith [min_le_left ((t_L - u) / 2) (δ / 2)], ht₀_lt.le.trans htL_lt.le⟩
  have hft₀_lt : f t₀ < M₀ := lt_of_le_of_ne (hp_max ht₀_mem) fun heq ↦
    absurd (csInf_le ⟨u, fun _ (ht : _ ∈ S) ↦ ht.1.1⟩ ⟨ht₀_mem, heq⟩) (not_le.mpr ht₀_lt)
  have hIcc_sub : Set.Icc t₀ t_L ⊆ Set.Icc u v := Set.Icc_subset_Icc ht₀_mem.1 htL_lt.le
  obtain ⟨a, ha_Ioo, hda⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht₀_lt
    (hf_cont.mono hIcc_sub) fun s hs ↦ (hf_diff s (hIcc_sub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
  have h1 := @hball a (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_Ioo.2)]
    dsimp [t₀, d] at ha_Ioo; linarith [ha_Ioo.1, min_le_right ((t_L - u) / 2) (δ / 2)])
  rw [Real.dist_eq, htL_val, abs_lt] at h1
  exact ⟨a, ⟨ht₀_mem.1.trans_lt ha_Ioo.1, ha_Ioo.2.trans htL_lt⟩,
    by rw [hda]; exact div_pos (by linarith) (sub_pos.mpr ht₀_lt), by linarith [h1.1]⟩

private theorem deriv_xMap_pos_on_Icc_neg_case {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ)
    {h₁ h₂ c : ℝ} (hIcc : Set.Icc h₁ h₂ ⊆ supportDomainH A B) (hc : c ∈ Set.Ioo h₁ h₂)
    (hd₁ : 0 < deriv (xMap γ A B) h₁) (hd₂ : 0 < deriv (xMap γ A B) h₂)
    (hdc : deriv (xMap γ A B) c < 0) : False := by
  let x : ℝ → ℝ := xMap γ A B; have hx_an := analyticOnNhd_xMap (A := A) (B := B) γ
  have hx_diff : ∀ t ∈ Set.Icc h₁ h₂, DifferentiableAt ℝ x t := fun t ht ↦
    (hx_an t (hIcc ht)).differentiableAt
  have hIccL : Set.Icc h₁ c ⊆ Set.Icc h₁ h₂ := Set.Icc_subset_Icc_right hc.2.le
  obtain ⟨a, ha, hda, hxa⟩ := exists_deriv_pos_near_first_max hc.1
    (hx_an.continuousOn.mono (hIccL.trans hIcc)) (fun t ht ↦ hx_diff t (hIccL ht)) hd₁ hdc
  let y : ℝ → ℝ := fun t ↦ -x (-t)
  have hy_hd : ∀ t ∈ Set.Icc (-h₂) (-c), HasDerivAt y (deriv x (-t)) t := fun t ht ↦
    (((hx_diff (-t) ⟨by linarith [hc.1, ht.2], by linarith [ht.1]⟩).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg).congr_deriv (by ring)
  obtain ⟨b', hb', hdb', hyb'⟩ := exists_deriv_pos_near_first_max (neg_lt_neg hc.2)
    (fun t ht ↦ (hy_hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hy_hd t ht).differentiableAt)
    (by rw [(hy_hd (-h₂) ⟨le_rfl, (neg_lt_neg hc.2).le⟩).deriv, neg_neg]; exact hd₂)
    (by rw [(hy_hd (-c) ⟨(neg_lt_neg hc.2).le, le_rfl⟩).deriv, neg_neg]; exact hdc)
  rw [(hy_hd b' ⟨hb'.1.le, hb'.2.le⟩).deriv] at hdb'
  dsimp only [y] at hyb'; simp only [neg_neg] at hyb'
  linarith [xMap_lt_xMap_of_deriv_pos hγ (hIcc (hIccL ⟨ha.1.le, ha.2.le⟩))
    (hIcc ⟨by linarith [hc.1, hb'.2], by linarith [hb'.1]⟩) (by linarith [ha.2, hb'.2]) hda hdb']

private theorem deriv_xMap_pos_on_Icc_zero_case {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    {h₁ h₂ h : ℝ} (hIcc : Set.Icc h₁ h₂ ⊆ supportDomainH A B) (hh : h ∈ Set.Ioo h₁ h₂)
    (hd₁ : 0 < deriv (xMap γ A B) h₁) (hnn : ∀ t ∈ Set.Ioo h₁ h₂, 0 ≤ deriv (xMap γ A B) t)
    (hdh : deriv (xMap γ A B) h = 0) : False := by
  let x := xMap γ A B; have hx_an := analyticOnNhd_xMap (A := A) (B := B) γ
  let U := connectedComponentIn (supportDomainH A B) h
  have hU_sub : Set.Icc h₁ h₂ ⊆ U :=
    isPreconnected_Icc.subset_connectedComponentIn ⟨hh.1.le, hh.2.le⟩ hIcc
  have hd_an : AnalyticOnNhd ℝ (deriv x) U := (hx_an.mono (connectedComponentIn_subset _ _)).deriv
  have hd_ne_ev : ∀ᶠ t in 𝓝[≠] h, deriv x t ≠ 0 := by
    refine ((hd_an h (hU_sub ⟨hh.1.le, hh.2.le⟩)).eventually_eq_zero_or_eventually_ne_zero)
      |>.resolve_left fun hev ↦ ?_
    have hz : deriv x h₁ = 0 := by
      simpa using hd_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_connectedComponentIn (hU_sub ⟨hh.1.le, hh.2.le⟩) hev
        (hU_sub ⟨le_rfl, hh.1.le.trans hh.2.le⟩)
    linarith
  obtain ⟨δ₀, hδ₀, hne_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hd_ne_ev)
  let δ := min δ₀ (min (h - h₁) (h₂ - h))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr hh.1) (sub_pos.mpr hh.2))
  have hδ_le : δ ≤ δ₀ ∧ δ ≤ h - h₁ ∧ δ ≤ h₂ - h :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hpos_near : ∀ t ∈ Set.Ioo (h - δ) (h + δ), t ≠ h → 0 < deriv x t := fun t ht hne ↦
    lt_of_le_of_ne (hnn t ⟨by linarith [ht.1, hδ_le.2.1], by linarith [ht.2, hδ_le.2.2]⟩)
      (Ne.symm (@hne_ball t (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, hδ_le.1], by linarith [ht.2, hδ_le.1]⟩) hne))
  let a₁ := h - δ / 2; let b₁ := h + δ / 2
  have ha₁_lt : a₁ < h := by dsimp [a₁]; linarith
  have hb₁_gt : h < b₁ := by dsimp [b₁]; linarith
  have hIcc_a₁h : Set.Icc a₁ h ⊆ supportDomainH A B := fun t ht ↦
    hIcc ⟨by dsimp [a₁] at ht; linarith [ht.1, hδ_le.2.1], ht.2.trans hh.2.le⟩
  have hIcc_hb₁ : Set.Icc h b₁ ⊆ supportDomainH A B := fun t ht ↦
    hIcc ⟨hh.1.le.trans ht.1, by dsimp [b₁] at ht; linarith [ht.2, hδ_le.2.2]⟩
  have hposL : ∀ t ∈ Set.Ioo a₁ h, 0 < deriv x t := fun t ht ↦
    hpos_near t ⟨by dsimp [a₁] at ht; linarith [ht.1], by linarith [ht.2]⟩ ht.2.ne
  have hposR : ∀ t ∈ Set.Ioo h b₁, 0 < deriv x t := fun t ht ↦
    hpos_near t ⟨by linarith [ht.1], by dsimp [b₁] at ht; linarith [ht.2]⟩ ht.1.ne'
  have hmonoL : StrictMonoOn x (Set.Icc a₁ h) := strictMonoOn_of_deriv_pos (convex_Icc a₁ h)
    (hx_an.continuousOn.mono hIcc_a₁h) (by simpa only [interior_Icc] using hposL)
  have hmonoR : StrictMonoOn x (Set.Icc h b₁) := strictMonoOn_of_deriv_pos (convex_Icc h b₁)
    (hx_an.continuousOn.mono hIcc_hb₁) (by simpa only [interior_Icc] using hposR)
  let x₀ := x h; let y₁ := x a₁; let y₂ := x b₁
  have hy₁_lt : y₁ < x₀ := hmonoL ⟨le_rfl, ha₁_lt.le⟩ ⟨ha₁_lt.le, le_rfl⟩ ha₁_lt
  have hy₂_gt : x₀ < y₂ := hmonoR ⟨le_rfl, hb₁_gt.le⟩ ⟨hb₁_gt.le, le_rfl⟩ hb₁_gt
  let F := limitingMeasure γ A B
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ.le
  have hcompl : ∀ {u v : ℝ}, u < v → Set.Icc u v ⊆ supportDomainH A B →
      (∀ t ∈ Set.Ioo u v, 0 < deriv x t) → Set.Ioo (x u) (x v) ⊆ F.supportᶜ :=
    fun huv hsub hpos y hy ↦ by
      obtain ⟨t, ht, hxt⟩ := intermediate_value_Ioo huv.le (hx_an.continuousOn.mono hsub) hy
      exact hxt ▸ (notMem_support_and_underlineM_eq_of_deriv_xMap_pos hγ.le
        (hsub ⟨ht.1.le, ht.2.le⟩) (hpos t ht)).1
  have hx₀_notMem : x₀ ∉ F.support := by
    intro hx₀_supp
    obtain ⟨hFx₀, hF_dist⟩ := isolated_support_atom_bounds hx₀_supp hy₁_lt hy₂_gt
      (Set.union_subset (hcompl ha₁_lt hIcc_a₁h hposL) (hcompl hb₁_gt hIcc_hb₁ hposR))
    let η' := min (x₀ - y₁) (y₂ - x₀); let M_bd := |realStieltjesB B h| + 1 + 2 / η'
    have hη' : 0 < η' := lt_min (sub_pos.mpr hy₁_lt) (sub_pos.mpr hy₂_gt)
    have hrad : 0 < min (η' / 2) (F.real {x₀} / (M_bd + 1)) := lt_min (half_pos hη') (by positivity)
    obtain ⟨t, ht_Ioo, hxt_ball, hmB_ball⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ha₁_lt)
      (Filter.Eventually.and
        (((hx_an h (hIcc ⟨hh.1.le, hh.2.le⟩)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds x₀ hrad))
        (((hasDerivAt_realStieltjesB (mem_supportDomainH_iff.mp (hIcc
          ⟨hh.1.le, hh.2.le⟩)).1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Metric.ball_mem_nhds (realStieltjesB B h) zero_lt_one)))).exists
    have hxt_lt : x t < x₀ := hmonoL ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ⟨ha₁_lt.le, le_rfl⟩ ht_Ioo.2
    have hxt_close : x₀ - x t < min (η' / 2) (F.real {x₀} / (M_bd + 1)) := by
      simpa [x, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxt_lt)] using hxt_ball
    rw [Real.dist_eq] at hmB_ball
    have hres := notMem_support_and_underlineM_eq_of_deriv_xMap_pos hγ.le
      (hIcc_a₁h ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) (hposL t ht_Ioo)
    have hm_eq : realStieltjesB B t = ∫ τ : ℝ, (τ - x t)⁻¹ ∂F := by
      simpa [(underlineM_of_notMem_support hγ.le hres.1).1] using (congrArg Complex.re hres.2).symm
    have hsplit : ∫ τ : ℝ, (τ - x t)⁻¹ ∂F =
        F.real {x₀} * (x₀ - x t)⁻¹ + ∫ τ in ({x₀}ᶜ : Set ℝ), (τ - x t)⁻¹ ∂F := by
      rw [← integral_add_compl (measurableSet_singleton x₀)
        ((memLp_inv_sub_two hres.1).integrable one_le_two), integral_singleton, smul_eq_mul]
    have hcompl_bd : |∫ τ in ({x₀}ᶜ : Set ℝ), (τ - x t)⁻¹ ∂F| ≤ 2 / η' := by
      refine abs_setIntegral_le_of_ae_le (by positivity) (hF_dist.mono fun τ hτ ↦ ?_)
      have htri := abs_sub_abs_le_abs_sub (τ - x₀) (x t - x₀)
      rw [show (τ - x₀) - (x t - x₀) = τ - x t by ring, abs_sub_comm (x t) x₀,
        abs_of_pos (sub_pos.mpr hxt_lt)] at htri
      rw [abs_inv]; exact (inv_anti₀ (half_pos hη') (by
        linarith [hxt_close.trans_le (min_le_left _ _)])).trans_eq (by ring)
    have hsing_big : M_bd + 1 < F.real {x₀} * (x₀ - x t)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (sub_pos.mpr hxt_lt)]
      linarith [(lt_div_iff₀ (by positivity : 0 < M_bd + 1)).mp
        (hxt_close.trans_le (min_le_right _ _))]
    dsimp only [M_bd] at hsing_big
    linarith [abs_lt.mp hmB_ball, (abs_le.mp hcompl_bd).1, le_abs_self (realStieltjesB B h),
      hsplit, hm_eq]
  obtain ⟨h₀, ⟨hh₀_H, hxm₀⟩, _⟩ := existsUnique_mem_supportDomainH_of_notMem_support hγ hx₀_notMem
  have hdh₀ := deriv_xMap_pos_of_notMem_support hγ hx₀_notMem hh₀_H hxm₀
  have hx₀_eq : x h₀ = x₀ := (Prod.mk.injEq ..).mp hxm₀ |>.1
  rcases lt_trichotomy h₀ h with hlt | rfl | hgt
  · obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt ha₁_lt hlt)
    have ht_Ioo : t ∈ Set.Ioo a₁ h := ⟨lt_of_le_of_lt (le_max_left _ _) ht1, ht2⟩
    have := xMap_lt_xMap_of_deriv_pos hγ.le hh₀_H (hIcc_a₁h ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩)
      (lt_of_le_of_lt (le_max_right _ _) ht1) hdh₀ (hposL t ht_Ioo)
    have hxt_lt := hmonoL ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ⟨ha₁_lt.le, le_rfl⟩ ht_Ioo.2
    dsimp [x, x₀] at hx₀_eq hxt_lt; linarith
  · linarith
  · obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hb₁_gt hgt)
    have ht_Ioo : t ∈ Set.Ioo h b₁ := ⟨ht1, lt_of_lt_of_le ht2 (min_le_left _ _)⟩
    have := xMap_lt_xMap_of_deriv_pos hγ.le (hIcc_hb₁ ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) hh₀_H
      (lt_of_lt_of_le ht2 (min_le_right _ _)) (hposR t ht_Ioo) hdh₀
    have hxt_gt := hmonoR ⟨le_rfl, hb₁_gt.le⟩ ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ht_Ioo.1
    dsimp [x, x₀] at hx₀_eq hxt_gt; linarith

/-- **Proposition 4.2**: If
`Set.Icc h₁ h₂ ⊆ supportDomainH A B` and `0 < deriv (xMap γ A B) h₁` and
`0 < deriv (xMap γ A B) h₂`, then `0 < deriv (xMap γ A B) h` for every `h ∈ Set.Icc h₁ h₂`. -/
theorem deriv_xMap_pos_on_Icc {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ)
    {h₁ h₂ : ℝ} (hIcc : Set.Icc h₁ h₂ ⊆ supportDomainH A B)
    (hd₁ : 0 < deriv (xMap γ A B) h₁) (hd₂ : 0 < deriv (xMap γ A B) h₂) :
    ∀ h ∈ Set.Icc h₁ h₂, 0 < deriv (xMap γ A B) h := by
  intro h hh
  by_cases hγ0 : γ = 0
  · subst hγ0; simp [show xMap 0 A B = id by ext t; simp [xMap_apply]]
  by_contra hle; push Not at hle
  have hh₁_lt : h₁ < h := lt_of_le_of_ne hh.1 fun heq ↦ by linarith [heq ▸ hd₁]
  have hh₂_lt : h < h₂ := lt_of_le_of_ne hh.2 fun heq ↦ by linarith [heq ▸ hd₂]
  by_cases hneg : ∃ c ∈ Set.Ioo h₁ h₂, deriv (xMap γ A B) c < 0
  · exact let ⟨c, hc, hdc⟩ := hneg; deriv_xMap_pos_on_Icc_neg_case hγ hIcc hc hd₁ hd₂ hdc
  · push Not at hneg
    exact deriv_xMap_pos_on_Icc_zero_case (lt_of_le_of_ne hγ (Ne.symm hγ0)) hIcc ⟨hh₁_lt, hh₂_lt⟩
      hd₁ hneg (le_antisymm hle (hneg h ⟨hh₁_lt, hh₂_lt⟩))

/-! ### Proposition 4.3: Asymptotic behavior of `xMap` as `h → ±∞` -/

private theorem tendsto_realStieltjesB_asymptotics {B : Measure ℝ} [IsProbabilityMeasure B]
    (hB : IsCompact B.support) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : Tendsto abs l atTop) :
    Tendsto (fun h : ℝ ↦ h * realStieltjesB B h) l (𝓝 (-1)) ∧
      Tendsto (fun h : ℝ ↦ h ^ 2 * ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B) l (𝓝 1) := by
  obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall 0; let R_B := max R 1
  have hae_supp : ∀ᵐ τ ∂B, |τ| ≤ R_B := Filter.Eventually.mono Measure.support_mem_ae fun τ hτ ↦
    (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hτ) : |τ| ≤ R).trans
      (le_max_left _ _)
  have h_large : ∀ᶠ h : ℝ in l, 2 * R_B ≤ |h| := hl.eventually (eventually_ge_atTop (2 * R_B))
  have hinv0 : Tendsto (fun h : ℝ ↦ h⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Function.comp_def, Real.norm_eq_abs, abs_inv] using tendsto_inv_atTop_zero.comp hl)
  have hker_pt : ∀ τ : ℝ, Tendsto (fun h : ℝ ↦ h / (τ - h)) l (𝓝 (-1)) := fun τ ↦ by
    have hlim : Tendsto (fun h : ℝ ↦ (τ * h⁻¹ - 1)⁻¹) l (𝓝 ((τ * 0 - 1)⁻¹)) :=
      ((tendsto_const_nhds.mul hinv0).sub tendsto_const_nhds).inv₀ (by norm_num)
    rw [mul_zero, zero_sub, inv_neg, inv_one] at hlim
    refine hlim.congr' (hl.eventually (eventually_ge_atTop (|τ| + 1)) |>.mono fun h hh ↦ ?_)
    have hh_ne : h ≠ 0 := abs_pos.mp (by linarith [abs_nonneg τ])
    field_simp [hh_ne, (fun h0 ↦ by rw [sub_eq_zero.mp h0] at hh; linarith : τ - h ≠ 0)]
  have hker_bd : ∀ᶠ h : ℝ in l, ∀ᵐ τ ∂B, ‖h / (τ - h)‖ ≤ 2 := by
    filter_upwards [h_large] with h hh; filter_upwards [hae_supp] with τ hτ
    have hh_pos : 0 < |h| := by dsimp [R_B] at hh; linarith [le_max_right R 1]
    have htri := abs_sub_abs_le_abs_sub h τ; rw [abs_sub_comm] at htri
    have hden_lb : |h| / 2 ≤ |τ - h| := by dsimp [R_B] at hh; linarith [le_max_right R 1]
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (lt_of_lt_of_le (half_pos hh_pos) hden_lb)]; linarith
  have h1 : Tendsto (fun h : ℝ ↦ ∫ τ : ℝ, h / (τ - h) ∂B) l (𝓝 (∫ _ : ℝ, (-1 : ℝ) ∂B)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ)) (h_large.mono fun h _ ↦
      (measurable_const.div (measurable_id.sub_const h)).aestronglyMeasurable)
      hker_bd (integrable_const 2) (ae_of_all _ hker_pt)
  have h2 : Tendsto (fun h : ℝ ↦ ∫ τ : ℝ, (h / (τ - h)) ^ 2 ∂B) l (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂B)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (4 : ℝ)) (h_large.mono fun h _ ↦
      ((measurable_const.div (measurable_id.sub_const h)).pow_const 2).aestronglyMeasurable)
      (hker_bd.mono fun h hh ↦ hh.mono fun τ hτ ↦ by
        rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hτ 2).trans_eq (by norm_num))
      (integrable_const 4) (ae_of_all _ fun τ ↦ by simpa using (hker_pt τ).pow 2)
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1 h2
  refine ⟨h1.congr fun h ↦ ?_, h2.congr fun h ↦ ?_⟩
  · rw [realStieltjesB_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [div_eq_mul_inv])
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [div_pow, div_eq_mul_inv])

private theorem eventually_mem_supportDomainH_and_tendsto_xMap {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA : IsCompact A.support)
    (hB : IsCompact B.support) {l : Filter ℝ} [l.IsCountablyGenerated] (hl : Tendsto abs l atTop) :
    (∀ᶠ h : ℝ in l, h ∈ supportDomainH A B) ∧
      Tendsto (fun h : ℝ ↦ xMap γ A B h / h) l (𝓝 1) ∧ Tendsto (deriv (xMap γ A B)) l (𝓝 1) := by
  obtain ⟨R₁, hR₁⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hB.isBounded.subset_closedBall 0
  let R_A := max R₁ 1; let R_B := max R₂ 1
  have hR_A : 0 < R_A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hae_A : ∀ᵐ u ∂A, |u| ≤ R_A := Filter.Eventually.mono Measure.support_mem_ae fun u hu ↦
    (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₁ hu) : |u| ≤ R₁).trans
      (le_max_left _ _)
  obtain ⟨hm_lim, hQ_lim⟩ := tendsto_realStieltjesB_asymptotics hB hl
  have hev_m : ∀ᶠ h : ℝ in l, |h * realStieltjesB B h + 1| ≤ 1 / 2 :=
    (hm_lim.eventually (Metric.ball_mem_nhds (-1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun h hh ↦ by rw [Real.dist_eq, sub_neg_eq_add] at hh; exact hh.le
  have hev_big : ∀ᶠ h : ℝ in l, max (2 * R_B) (4 * R_A) ≤ |h| :=
    hl.eventually (eventually_ge_atTop _)
  have hev_dom_bd : ∀ᶠ h : ℝ in l, h ∈ supportDomainH A B ∧
      |∫ u : ℝ, u / (h + u * (h * realStieltjesB B h)) ∂A| ≤ 2 * R_A / |h| ∧
      |∫ u : ℝ, u ^ 2 / (h + u * (h * realStieltjesB B h)) ^ 2 ∂A| ≤ (2 * R_A / |h|) ^ 2 := by
    filter_upwards [hev_big, hev_m] with h hbig hm_cl
    have hhm := abs_le.mp hm_cl
    have hhm_abs : |h * realStieltjesB B h| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hR_big : 4 * R_A ≤ |h| := (le_max_right (2 * R_B) (4 * R_A)).trans hbig
    have hh_pos : 0 < |h| := by linarith
    have hh_notB : h ∉ B.support := fun hmem ↦ by
      have hle : |h| ≤ R₂ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₂ hmem)
      dsimp [R_B] at hbig; linarith [le_max_left R₂ 1, le_max_left (2 * max R₂ 1) (4 * R_A)]
    have hm_ne : realStieltjesB B h ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hhm; linarith
    have hinv_notA : -(realStieltjesB B h)⁻¹ ∉ A.support := fun hmem ↦ by
      have hle : |-(realStieltjesB B h)⁻¹| ≤ R₁ := by
        simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₁ hmem)
      rw [abs_neg, abs_inv] at hle
      have h1 : 1 ≤ |realStieltjesB B h| * R_A :=
        (inv_le_iff_one_le_mul₀' (abs_pos.mpr hm_ne)).mp (hle.trans (le_max_left _ _))
      have h2 := hhm_abs; rw [abs_mul] at h2; nlinarith
    have hae1 : ∀ᵐ u ∂A, |u / (h + u * (h * realStieltjesB B h))| ≤ 2 * R_A / |h| := by
      filter_upwards [hae_A] with u hu
      have hmul : |u * (h * realStieltjesB B h)| ≤ |h| / 2 := by
        rw [abs_mul]; exact (mul_le_mul hu hhm_abs (abs_nonneg _) hR_A.le).trans (by linarith)
      have htri := abs_sub_abs_le_abs_sub h (-(u * (h * realStieltjesB B h)))
      rw [sub_neg_eq_add, abs_neg] at htri
      have hden_lb : |h| / 2 ≤ |h + u * (h * realStieltjesB B h)| := by linarith
      rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (half_pos hh_pos) hden_lb)]
      exact (hu.trans_eq (by field_simp [hh_pos.ne'] : R_A = (2 * R_A / |h|) * (|h| / 2))).trans
        (mul_le_mul_of_nonneg_left hden_lb (by positivity))
    exact ⟨mem_supportDomainH_iff.mpr ⟨hh_notB, mem_extDomainA_iff.mpr (Or.inr ⟨hm_ne, hinv_notA⟩)⟩,
      abs_integral_le_of_ae_le (by positivity) hae1,
      abs_integral_le_of_ae_le (by positivity) (hae1.mono fun u hu ↦ by
        rw [abs_div, abs_pow, abs_pow, ← div_pow, ← abs_div]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)⟩
  have hinv_zero : Tendsto (fun h : ℝ ↦ 2 * R_A / |h|) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hl).const_mul (2 * R_A)
  have hA1_lim : Tendsto (fun h : ℝ ↦ ∫ u : ℝ, u / (h + u * (h * realStieltjesB B h)) ∂A) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (hev_dom_bd.mono fun _ hh ↦ by simpa [Real.norm_eq_abs] using hh.2.1)
      hinv_zero)
  have hA2_lim :
      Tendsto (fun h : ℝ ↦ ∫ u : ℝ, u ^ 2 / (h + u * (h * realStieltjesB B h)) ^ 2 ∂A) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (hev_dom_bd.mono fun _ hh ↦ by simpa [Real.norm_eq_abs] using hh.2.2)
      (by simpa using hinv_zero.pow 2))
  have hx_lim : Tendsto (fun h : ℝ ↦ xMap γ A B h / h) l (𝓝 1) := by
    have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hA1_lim.const_mul γ)
    rw [mul_zero, add_zero] at hlim; refine hlim.congr' (hev_big.mono fun h hbig ↦ ?_)
    have hh_ne : h ≠ 0 := abs_pos.mp (by linarith [le_max_right (2 * R_B) (4 * R_A)])
    dsimp only; rw [xMap_apply, add_div, div_self hh_ne, mul_div_assoc, ← integral_div]
    congr 2
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [div_div]; congr 1; ring)
  have hd_lim : Tendsto (deriv (xMap γ A B)) l (𝓝 1) := by
    have hlim : Tendsto (fun h : ℝ ↦
        1 - γ * (∫ u : ℝ, u ^ 2 / (h + u * (h * realStieltjesB B h)) ^ 2 ∂A) *
          (h ^ 2 * ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B)) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((hA2_lim.const_mul γ).mul hQ_lim)
    refine hlim.congr' (hev_dom_bd.mp (hev_big.mono fun h hbig hh_bd ↦ ?_))
    have hh_ne : h ≠ 0 := abs_pos.mp (by linarith [le_max_right (2 * R_B) (4 * R_A)])
    rw [deriv_xMap hh_bd.1, xMapDerivExpr_apply, show (∫ u : ℝ,
        u ^ 2 / (1 + u * realStieltjesB B h) ^ 2 ∂A) =
        h ^ 2 * ∫ u : ℝ, u ^ 2 / (h + u * (h * realStieltjesB B h)) ^ 2 ∂A from by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
      rw [show h + u * (h * realStieltjesB B h) = h * (1 + u * realStieltjesB B h) by ring,
        mul_pow]; field_simp [hh_ne]]
    ring
  exact ⟨hev_dom_bd.mono fun _ hh ↦ hh.1, hx_lim, hd_lim⟩

/-- **Proposition 4.3**: When `A.support` and
`B.support` are compact, `supportDomainH A B` contains `Set.Iio h₁ ∪ Set.Ioi h₂` for suitable
`h₁, h₂ : ℝ`, and as `h → ±∞`, `xMap γ A B h / h → 1` and `deriv (xMap γ A B) h → 1`. -/
theorem exists_Iio_union_Ioi_subset_supportDomainH_and_tendsto {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hA : IsCompact A.support) (hB : IsCompact B.support) :
    (∃ h₁ h₂ : ℝ, Set.Iio h₁ ∪ Set.Ioi h₂ ⊆ supportDomainH A B) ∧
      Tendsto (fun h : ℝ ↦ xMap γ A B h / h) atTop (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ xMap γ A B h / h) atBot (𝓝 1) ∧
      Tendsto (deriv (xMap γ A B)) atTop (𝓝 1) ∧ Tendsto (deriv (xMap γ A B)) atBot (𝓝 1) := by
  have h_abs_bot : Tendsto (abs : ℝ → ℝ) atBot atTop := tendsto_atTop.mpr fun b ↦
    (eventually_le_atBot (-b)).mono fun x hx ↦ by linarith [neg_le_abs x]
  obtain ⟨hbot_dom, hx_bot, hd_bot⟩ :=
    eventually_mem_supportDomainH_and_tendsto_xMap (γ := γ) hA hB h_abs_bot
  obtain ⟨htop_dom, hx_top, hd_top⟩ :=
    eventually_mem_supportDomainH_and_tendsto_xMap (γ := γ) hA hB tendsto_abs_atTop_atTop
  obtain ⟨h₁, hh₁⟩ := eventually_atBot.mp hbot_dom; obtain ⟨h₂, hh₂⟩ := eventually_atTop.mp htop_dom
  exact ⟨⟨h₁, h₂, fun h hh ↦ hh.elim (fun hlt ↦ hh₁ h hlt.le) (fun hgt ↦ hh₂ h hgt.le)⟩,
    hx_top, hx_bot, hd_top, hd_bot⟩

/-! ### Proposition 4.4: Limits of `xMap` and `deriv xMap` near isolated atoms of `B` -/

private theorem isolated_support_atom_pos_and_split {A B : Measure ℝ} [IsProbabilityMeasure B]
    {h₀ ε : ℝ} (hh₀ : h₀ ∈ B.support) (hε : 0 < ε)
    (hsub : Set.Ioo (h₀ - ε) h₀ ∪ Set.Ioo h₀ (h₀ + ε) ⊆ supportDomainH A B) :
    0 < B.real {h₀} ∧
      Tendsto (fun h : ℝ ↦ (h₀ - h) * realStieltjesB B h) (𝓝[≠] h₀) (𝓝 (B.real {h₀})) ∧
      Tendsto (fun h : ℝ ↦ (h₀ - h) ^ 2 * ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B) (𝓝[≠] h₀)
        (𝓝 (B.real {h₀})) := by
  obtain ⟨hB_pos, hB_dist⟩ := isolated_support_atom_bounds hh₀ (by linarith) (by linarith)
    fun τ hτ ↦ (mem_supportDomainH_iff.mp (hsub hτ)).1
  rw [show min (h₀ - (h₀ - ε)) (h₀ + ε - h₀) = ε by simp] at hB_dist
  have hsplit_bd : ∀ᶠ h : ℝ in 𝓝[≠] h₀,
      (h₀ - h) * realStieltjesB B h =
        B.real {h₀} + (h₀ - h) * ∫ τ in ({h₀}ᶜ : Set ℝ), (τ - h)⁻¹ ∂B ∧
      (h₀ - h) ^ 2 * ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B =
        B.real {h₀} + (h₀ - h) ^ 2 * ∫ τ in ({h₀}ᶜ : Set ℝ), ((τ - h) ^ 2)⁻¹ ∂B ∧
      |∫ τ in ({h₀}ᶜ : Set ℝ), (τ - h)⁻¹ ∂B| ≤ 2 / ε ∧
      |∫ τ in ({h₀}ᶜ : Set ℝ), ((τ - h) ^ 2)⁻¹ ∂B| ≤ (2 / ε) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds h₀ (half_pos hε)),
      self_mem_nhdsWithin] with h hh_ball hh_ne
    rw [Metric.mem_ball, Real.dist_eq] at hh_ball
    have hh_notB : h ∉ B.support := (mem_supportDomainH_iff.mp (hsub
      ((lt_or_gt_of_ne hh_ne).elim (fun hlt ↦ Or.inl ⟨by linarith [(abs_lt.mp hh_ball).1], hlt⟩)
        (fun hgt ↦ Or.inr ⟨hgt, by linarith [(abs_lt.mp hh_ball).2]⟩)))).1
    have hne_sub : h₀ - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh_ne)
    have hae_dist : ∀ᵐ τ ∂(B.restrict {h₀}ᶜ), ε / 2 ≤ |τ - h| := hB_dist.mono fun τ hτ ↦ by
      have htri := abs_sub_abs_le_abs_sub (τ - h₀) (h - h₀)
      rw [show (τ - h₀) - (h - h₀) = τ - h by ring] at htri; linarith
    refine ⟨?_, ?_, abs_setIntegral_le_of_ae_le (by positivity) (hae_dist.mono fun τ hτ ↦ by
      rw [abs_inv]; exact (inv_anti₀ (half_pos hε) hτ).trans_eq (by ring)),
      abs_setIntegral_le_of_ae_le (by positivity) (hae_dist.mono fun τ hτ ↦ by
        rw [abs_inv, abs_pow]; exact (inv_anti₀ (pow_pos (half_pos hε) 2)
          (pow_le_pow_left₀ (half_pos hε).le hτ 2)).trans_eq (by field_simp))⟩
    · rw [realStieltjesB_apply, ← integral_add_compl (measurableSet_singleton h₀)
        ((memLp_inv_sub_two hh_notB).integrable one_le_two), integral_singleton, smul_eq_mul,
        mul_add, mul_left_comm, mul_inv_cancel₀ hne_sub, mul_one]
    · rw [← integral_add_compl (measurableSet_singleton h₀)
        (by simpa only [inv_pow] using (memLp_inv_sub_two hh_notB).integrable_sq),
        integral_singleton, smul_eq_mul, mul_add, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero 2 hne_sub), mul_one]
  have hzero_err : ∀ (k : ℕ) (hk : k ≠ 0) (M : ℝ) (f : ℝ → ℝ), (∀ᶠ h : ℝ in 𝓝[≠] h₀, |f h| ≤ M) →
      Tendsto (fun h : ℝ ↦ B.real {h₀} + (h₀ - h) ^ k * f h) (𝓝[≠] h₀) (𝓝 (B.real {h₀})) :=
    fun k hk M f hf ↦ by
      simpa using (tendsto_const_nhds (x := B.real {h₀})).add
        (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
          norm_nonneg _) (hf.mono fun h hh ↦ show ‖_‖ ≤ |h₀ - h| ^ k * M by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left hh (pow_nonneg (abs_nonneg _) k))
          (by simpa [zero_pow hk] using (((tendsto_sub_nhdsNE h₀).abs.pow k).mul_const M))))
  refine ⟨hB_pos,
    (hzero_err 1 one_ne_zero (2 / ε) _ (hsplit_bd.mono fun _ hh ↦ hh.2.2.1)).congr'
      (hsplit_bd.mono fun _ hh ↦ by simpa using hh.1.symm),
    (hzero_err 2 (by decide) ((2 / ε) ^ 2) _ (hsplit_bd.mono fun _ hh ↦ hh.2.2.2)).congr'
      (hsplit_bd.mono fun _ hh ↦ hh.2.1.symm)⟩

private theorem isolated_support_A_zero_gap {A B : Measure ℝ} [IsProbabilityMeasure B]
    {h₀ ε : ℝ} (hε : 0 < ε)
    (hsub : Set.Ioo (h₀ - ε) h₀ ∪ Set.Ioo h₀ (h₀ + ε) ⊆ supportDomainH A B)
    (hB_pos : 0 < B.real {h₀})
    (hlim_m : Tendsto (fun h : ℝ ↦ (h₀ - h) * realStieltjesB B h) (𝓝[≠] h₀) (𝓝 (B.real {h₀}))) :
    ∃ δ > 0, ∀ u ∈ A.support, u ≠ 0 → δ ≤ |u| := by
  have hev_pos := hlim_m.eventually (Ici_mem_nhds (half_lt_self hB_pos))
  have hinv0 : Tendsto (fun h : ℝ ↦ -(realStieltjesB B h)⁻¹) (𝓝[≠] h₀) (𝓝 0) := by
    have hlim_inv : Tendsto (fun h : ℝ ↦ -((h₀ - h) / ((h₀ - h) * realStieltjesB B h)))
        (𝓝[≠] h₀) (𝓝 0) := by
      simpa using ((tendsto_sub_nhdsNE h₀).div hlim_m hB_pos.ne').neg
    exact hlim_inv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun h hh ↦ by
      have hne : h₀ - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh); field_simp [hne])
  obtain ⟨uR, huR, hokR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hev_pos.filter_mono (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).and
      (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_add_of_pos_right h₀ hε))
        (Ioo_mem_nhdsGT (lt_add_of_pos_right h₀ (half_pos hB_pos)))))
  obtain ⟨uL, huL, hokL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((hev_pos.filter_mono (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).and
      (Filter.Eventually.and (Ioo_mem_nhdsLT (sub_lt_self h₀ hε))
        (Ioo_mem_nhdsLT (sub_lt_self h₀ (half_pos hB_pos)))))
  have hneg_R : ∀ h ∈ Set.Ioo h₀ uR, realStieltjesB B h ≤ -1 := fun h hh ↦ by
    nlinarith [(hokR hh).1, (hokR hh).2.2.2, show h₀ - h < 0 from sub_neg.mpr hh.1]
  have hpos_L : ∀ h ∈ Set.Ioo uL h₀, 1 ≤ realStieltjesB B h := fun h hh ↦ by
    nlinarith [(hokL hh).1, (hokL hh).2.2.1, show 0 < h₀ - h from sub_pos.mpr hh.2]
  let h_R := (h₀ + uR) / 2; let δ₁ := -(realStieltjesB B h_R)⁻¹
  let h_L := (uL + h₀) / 2; let δ₂ := (realStieltjesB B h_L)⁻¹
  rw [Set.mem_Ioi] at huR; rw [Set.mem_Iio] at huL
  have hhR_mem : h_R ∈ Set.Ioo h₀ uR := ⟨by dsimp [h_R]; linarith, by dsimp [h_R]; linarith⟩
  have hhL_mem : h_L ∈ Set.Ioo uL h₀ := ⟨by dsimp [h_L]; linarith, by dsimp [h_L]; linarith⟩
  refine ⟨min δ₁ δ₂, lt_min (neg_pos.mpr (inv_lt_zero.mpr (by linarith [hneg_R h_R hhR_mem])))
    (inv_pos.mpr (by linarith [hpos_L h_L hhL_mem])), fun u hu hu0 ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hcontra : ∀ {a b : ℝ}, a ≤ b →
      (∀ t ∈ Set.Icc a b, t ∈ supportDomainH A B ∧ realStieltjesB B t ≠ 0) →
      -(realStieltjesB B a)⁻¹ ≤ u ∧ u ≤ -(realStieltjesB B b)⁻¹ → False := fun hab hdom hbtw ↦ by
    obtain ⟨h, hh_Icc, hh_eq⟩ := intermediate_value_Icc hab (((continuousOn_realStieltjesB B).mono
      fun t ht ↦ (mem_supportDomainH_iff.mp (hdom t ht).1).1).inv₀
        (fun t ht ↦ (hdom t ht).2)).neg hbtw
    exact (mem_extDomainA_iff.mp (mem_supportDomainH_iff.mp (hdom h hh_Icc).1).2).elim
      (fun hm ↦ (hdom h hh_Icc).2 hm.1) fun hn ↦ hn.2 (by dsimp at hh_eq; exact hh_eq.symm ▸ hu)
  rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
  · obtain ⟨h_b, hh_b, hh_b_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hhL_mem.2)
      ((hinv0.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).eventually
        (lt_mem_nhds hu_neg))).exists
    exact hcontra hh_b.1.le (fun t ht ↦
      have hm : t ∈ Set.Ioo uL h₀ := ⟨hhL_mem.1.trans_le ht.1, ht.2.trans_lt hh_b.2⟩
      ⟨hsub (Or.inl (hokL hm).2.1), by linarith [hpos_L t hm]⟩)
      ⟨by change -δ₂ ≤ u; linarith [min_le_right δ₁ δ₂, neg_le_abs u, abs_of_neg hu_neg],
        hh_b_lt.le⟩
  · obtain ⟨h_a, hh_a, hh_a_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hhR_mem.1)
      ((hinv0.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).eventually
        (gt_mem_nhds hu_pos))).exists
    exact hcontra hh_a.2.le (fun t ht ↦
      have hm : t ∈ Set.Ioo h₀ uR := ⟨hh_a.1.trans_le ht.1, ht.2.trans_lt hhR_mem.2⟩
      ⟨hsub (Or.inr (hokR hm).2.1), by linarith [hneg_R t hm]⟩)
      ⟨hh_a_lt.le, by change u ≤ δ₁; linarith [min_le_left δ₁ δ₂, abs_of_pos hu_pos]⟩

/-- **Proposition 4.4**: If `h₀` is
an isolated point of `B.support` with
`Set.Ioo (h₀ - ε) h₀ ∪ Set.Ioo h₀ (h₀ + ε) ⊆ supportDomainH A B` for some `ε > 0`, then along
`𝓝[supportDomainH A B] h₀`, `xMap γ A B h → h₀` and
`deriv (xMap γ A B) h → 1 - γ * (B.real {h₀})⁻¹ * (1 - A.real {0})`. -/
theorem tendsto_xMap_and_deriv_of_isolated_support {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    {h₀ ε : ℝ} (hh₀ : h₀ ∈ B.support) (hε : 0 < ε)
    (hsub : Set.Ioo (h₀ - ε) h₀ ∪ Set.Ioo h₀ (h₀ + ε) ⊆ supportDomainH A B) :
    Tendsto (xMap γ A B) (𝓝[supportDomainH A B] h₀) (𝓝 h₀) ∧
      Tendsto (deriv (xMap γ A B)) (𝓝[supportDomainH A B] h₀)
        (𝓝 (1 - γ * (B.real {h₀})⁻¹ * (1 - A.real {0}))) := by
  obtain ⟨hB_pos, hlim_m, hlim_Q⟩ := isolated_support_atom_pos_and_split hh₀ hε hsub
  obtain ⟨δ, hδ, hA_gap⟩ := isolated_support_A_zero_gap hε hsub hB_pos hlim_m
  have hae_gap : ∀ᵐ u ∂A, u = 0 ∨ δ ≤ |u| := Filter.Eventually.mono Measure.support_mem_ae
    fun u hu ↦ if hu0 : u = 0 then Or.inl hu0 else Or.inr (hA_gap u hu hu0)
  have hlim_abs : Tendsto (fun h : ℝ ↦ |realStieltjesB B h|) (𝓝[≠] h₀) atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_; let M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hlim_m.eventually (Ici_mem_nhds (half_lt_self hB_pos)),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds h₀ (div_pos (half_pos hB_pos) hM')),
      self_mem_nhdsWithin] with h hh1 hh2 hne
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, lt_div_iff₀ hM', mul_comm _ M'] at hh2
    have hprod : B.real {h₀} / 2 ≤ |h₀ - h| * |realStieltjesB B h| :=
      hh1.trans (by rw [← abs_mul]; exact le_abs_self _)
    exact (le_max_left M 1).trans (le_of_mul_le_mul_left (by linarith)
      (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))
  have hA1_lim : Tendsto (fun h : ℝ ↦ ∫ u : ℝ, u / (1 + u * realStieltjesB B h) ∂A)
      (𝓝[≠] h₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hlim_abs).const_mul 2))
    filter_upwards [hlim_abs.eventually (eventually_ge_atTop (2 / δ))] with h hm_big
    rw [Real.norm_eq_abs]
    refine abs_integral_le_of_ae_le (by positivity) (hae_gap.mono fun u hu ↦ ?_)
    rcases hu with rfl | hu_gap
    · simp
    · exact abs_div_one_add_le_of_mul_ge_two (abs_pos.mp (by linarith [div_pos zero_lt_two hδ]))
        ((by field_simp [hδ.ne'] : (2 : ℝ) = δ * (2 / δ)).trans_le
          (mul_le_mul hu_gap hm_big (by positivity) (abs_nonneg u)))
  have hsub_compl : supportDomainH A B ⊆ ({h₀}ᶜ : Set ℝ) := fun h hh h_eq ↦
    (mem_supportDomainH_iff.mp hh).1 (h_eq ▸ hh₀)
  have hnhd_le : 𝓝[supportDomainH A B] h₀ ≤ 𝓝[≠] h₀ := nhdsWithin_mono h₀ hsub_compl
  have hx_tendsto : Tendsto (xMap γ A B) (𝓝[supportDomainH A B] h₀) (𝓝 h₀) := by
    have hlim : Tendsto (fun h : ℝ ↦ h + γ * ∫ u : ℝ, u / (1 + u * realStieltjesB B h) ∂A)
        (𝓝[≠] h₀) (𝓝 h₀) := by
      simpa using ((continuousAt_id (x := h₀)).tendsto.mono_left nhdsWithin_le_nhds).add
        (hA1_lim.const_mul γ)
    exact (hlim.congr fun h ↦ (xMap_apply γ A B h).symm).mono_left hnhd_le
  let g : ℝ → ℝ → ℝ := fun h u ↦ u ^ 2 / ((h₀ - h) + u * ((h₀ - h) * realStieltjesB B h)) ^ 2
  let g_lim : ℝ → ℝ := ({0}ᶜ : Set ℝ).indicator fun _ ↦ (B.real {h₀})⁻¹ ^ 2
  have hg_lim_int : ∫ u : ℝ, g_lim u ∂A = (1 - A.real {0}) * (B.real {h₀})⁻¹ ^ 2 := by
    dsimp [g_lim]
    rw [integral_indicator_const _ (measurableSet_singleton (0 : ℝ)).compl, smul_eq_mul,
      measureReal_compl (measurableSet_singleton (0 : ℝ)), probReal_univ]
  have hg_bd : ∀ᶠ h : ℝ in 𝓝[≠] h₀, ∀ᵐ u ∂A, ‖g h u‖ ≤ (4 / B.real {h₀}) ^ 2 := by
    filter_upwards [hlim_m.eventually (Ici_mem_nhds (half_lt_self hB_pos)), nhdsWithin_le_nhds
      (Metric.ball_mem_nhds h₀ (by positivity : 0 < δ * B.real {h₀} / 4))] with h hm_ge hh_le
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hh_le; filter_upwards [hae_gap] with u hu
    rcases hu with rfl | hu_gap
    · rw [show g h 0 = 0 by simp [g], norm_zero]; positivity
    · have htri := abs_sub_abs_le_abs_sub (u * ((h₀ - h) * realStieltjesB B h)) (-(h₀ - h))
      rw [sub_neg_eq_add, add_comm (u * _), abs_neg, abs_mul] at htri
      have hmul := mul_le_mul_of_nonneg_left (hm_ge.trans (le_abs_self _)) (abs_nonneg u)
      have h_uh : |h₀ - h| ≤ |u| * (B.real {h₀} / 4) :=
        hh_le.le.trans (by nlinarith [hu_gap, hB_pos])
      have hden_lb : |u| * (B.real {h₀} / 4) ≤
          |(h₀ - h) + u * ((h₀ - h) * realStieltjesB B h)| := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, div_le_iff₀ (sq_pos_of_pos
        (lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hδ hu_gap) (by positivity)) hden_lb))]
      exact ((by field_simp [hB_pos.ne'] :
        |u| ^ 2 = (4 / B.real {h₀}) ^ 2 * (|u| * (B.real {h₀} / 4)) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hden_lb 2) (by positivity))
  have hg_pt : ∀ u : ℝ, Tendsto (fun h : ℝ ↦ g h u) (𝓝[≠] h₀) (𝓝 (g_lim u)) := fun u ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp [g, g_lim]
    · rw [show g_lim u = u ^ 2 / (u * B.real {h₀}) ^ 2 by
        have hmem : u ∈ ({0}ᶜ : Set ℝ) := hu0; simp [g_lim, hmem, mul_pow]; field_simp [hu0]]
      have hden_lim : Tendsto (fun h : ℝ ↦ (h₀ - h) + u * ((h₀ - h) * realStieltjesB B h))
          (𝓝[≠] h₀) (𝓝 (u * B.real {h₀})) := by
        simpa using (tendsto_sub_nhdsNE h₀).add (hlim_m.const_mul u)
      exact (tendsto_const_nhds (x := u ^ 2)).div (hden_lim.pow 2)
        (pow_ne_zero 2 (mul_ne_zero hu0 hB_pos.ne'))
  have hA2_lim : Tendsto (fun h : ℝ ↦ ∫ u : ℝ, g h u ∂A) (𝓝[≠] h₀)
      (𝓝 ((1 - A.real {0}) * (B.real {h₀})⁻¹ ^ 2)) := hg_lim_int ▸
    tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (4 / B.real {h₀}) ^ 2)
      (Eventually.of_forall fun h ↦ ((measurable_id.pow_const 2).div
        ((measurable_const.add (measurable_id.mul_const _)).pow_const 2)).aestronglyMeasurable)
      hg_bd (integrable_const _) (ae_of_all _ hg_pt)
  have hd_tendsto : Tendsto (deriv (xMap γ A B)) (𝓝[supportDomainH A B] h₀)
      (𝓝 (1 - γ * (B.real {h₀})⁻¹ * (1 - A.real {0}))) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hA2_lim.const_mul γ).mul hlim_Q)
    rw [show 1 - γ * ((1 - A.real {0}) * (B.real {h₀})⁻¹ ^ 2) * B.real {h₀} =
        1 - γ * (B.real {h₀})⁻¹ * (1 - A.real {0}) by field_simp [hB_pos.ne']] at hlim
    refine (hlim.mono_left hnhd_le).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun h hh ↦ ?_)
    have hne : h₀ - h ≠ 0 := sub_ne_zero.mpr (Ne.symm (hsub_compl hh))
    rw [deriv_xMap hh, xMapDerivExpr_apply, show (∫ u : ℝ,
        u ^ 2 / (1 + u * realStieltjesB B h) ^ 2 ∂A) =
        (h₀ - h) ^ 2 * ∫ u : ℝ, g h u ∂A from by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [g]
      rw [show (h₀ - h) + u * ((h₀ - h) * realStieltjesB B h) =
          (h₀ - h) * (1 + u * realStieltjesB B h) by ring, mul_pow]; field_simp [hne]]
    ring
  exact ⟨hx_tendsto, hd_tendsto⟩

end Papers.arxiv_2408_10068
