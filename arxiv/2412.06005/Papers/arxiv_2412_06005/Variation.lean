module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06005.Convexification
public import Papers.arxiv_2412_06005.GaussImage

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational Lemmas and the Wulff Log Functional for Pseudo-Cones

Formalizes Section `\label{sec4}` of `arXiv:2412.06005v4` (`L406–517`) under standard Lean axioms:

- Pointwise and spherical-Lebesgue a.e. radial differentiation of cone Wulff shapes
  (`Lemma \ref{L4.1}` and dual `Lemma \ref{L4.2}`).
- Nonsingular copolar-radial bridge (`singularRadialDirs_copolar_subset`), pointwise, spherical
  a.e., and $\lambda$-a.e. support differentiation (`Lemma \ref{L4.3}` `(a)`), and uniform
  logarithmic Lipschitz bound (`Lemma \ref{L4.3}` `(b)`).
- Integral variational formulas `\eqref{4.5}` and `\eqref{4.6}` (`Lemma \ref{L4.4}`).
- Wulff log functional `wulffLogFunctional` (`Definition \ref{D4.1}`), homogeneity, nonnegativity,
  uniform-convergence continuity, and first variation (`Lemma \ref{L4.6}`).

## Source correspondence & errata

`main.tex` (`arXiv:2412.06005v4`): Section `\label{sec4}`
(`L406–517`). Errata: None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private analytic and geometric helpers -/

private lemma sphere_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    u.1 ≠ 0 := fun h0 ↦ by have hnorm := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at hnorm

private lemma eq_mul_exp_of_log {X : Type*} {ω : Set X} {f₀ g : X → ℝ}
    (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u) {δ : ℝ} {f : ℝ → X → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) {u : X} (hu : u ∈ ω) :
    f t u = f₀ u * Real.exp (t * g u) := by
  calc f t u = Real.exp (Real.log (f t u)) := (Real.exp_log (hf_log t ht u hu).1).symm
    _ = Real.exp (Real.log (f₀ u) + t * g u) := by rw [(hf_log t ht u hu).2]
    _ = Real.exp (Real.log (f₀ u)) * Real.exp (t * g u) := Real.exp_add _ _
    _ = f₀ u * Real.exp (t * g u) := by rw [Real.exp_log (hf₀_pos u hu)]

private lemma continuousOn_of_log_pert {X : Type*} [TopologicalSpace X] {ω : Set X}
    {f₀ g : X → ℝ} (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    (hg_cont : ContinuousOn g ω) {δ : ℝ} {f : ℝ → X → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) : ContinuousOn (f t) ω :=
  (hf₀_cont.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul hg_cont))).congr fun _ hu ↦ eq_mul_exp_of_log hf₀_pos hf_log ht hu

private lemma apply_zero_of_log_pert {X : Type*} {ω : Set X} {f₀ g : X → ℝ}
    (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → X → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {u : X} (hu : u ∈ ω) : f 0 u = f₀ u := by
  simpa using eq_mul_exp_of_log hf₀_pos hf_log ⟨(neg_lt_zero.mpr hδ).le, hδ.le⟩ hu

private lemma coneWulffShape_congr_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ} (h : ∀ u ∈ ω, f₁ u = f₂ u) :
    coneWulffShape C ω f₁ = coneWulffShape C ω f₂ := by
  ext y; simp only [mem_coneWulffShape]
  exact and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ by rw [h u hu]

private lemma convexification_congr_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {η : Set (Metric.sphere (0 : E) 1)}
    {f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ} (h : ∀ v ∈ η, f₁ v = f₂ v) :
    convexification C η f₁ = convexification C η f₂ := by
  ext y; simp only [mem_convexification]
  exact forall_congr' fun K ↦ forall_congr' fun _ ↦
    ⟨fun h1 h2 ↦ h1 fun v hv ↦ h v hv ▸ h2 v hv, fun h2 h1 ↦ h2 fun v hv ↦ h v hv ▸ h1 v hv⟩

private lemma abs_le_max_abs {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private lemma measurable_indicator_of_continuousOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : IsClosed s) {g : X → ℝ} (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  classical
  have hemb : MeasurableEmbedding (Subtype.val : s → X) :=
    MeasurableEmbedding.subtype_coe hs.measurableSet
  have hg_sub : Measurable (s.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  intro t ht
  by_cases h0 : (0 : ℝ) ∈ t
  · have hpre : (s.indicator g) ⁻¹' t = sᶜ ∪ Subtype.val '' ((s.domRestrict g) ⁻¹' t) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact hs.measurableSet.compl.union (hemb.measurableSet_image.mpr (ht.preimage hg_sub))
  · have hpre : (s.indicator g) ⁻¹' t = Subtype.val '' ((s.domRestrict g) ⁻¹' t) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]; exact hemb.measurableSet_image.mpr (ht.preimage hg_sub)

private lemma hasDerivAt_neg_log_sInf_div_of_unique_min {X : Type*} [TopologicalSpace X] {ω : Set X}
    (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω) {a f₀ g : X → ℝ} (ha_cont : ContinuousOn a ω)
    (ha_pos : ∀ u ∈ ω, 0 < a u) (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    (hg_cont : ContinuousOn g ω) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → X → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {u₀ : X} (hu₀_mem : u₀ ∈ ω) (hu₀_min : ∀ u ∈ ω, u ≠ u₀ → a u₀ / f₀ u₀ < a u / f₀ u) :
    HasDerivAt (fun t ↦ -Real.log (sInf ((fun u ↦ a u / f t u) '' ω))) (g u₀) 0 := by
  classical
  let M_inv : ℝ → ℝ := fun t ↦ sInf ((fun u ↦ a u / f t u) '' ω)
  have hquot_cont : ∀ t ∈ Set.Icc (-δ) δ, ContinuousOn (fun u ↦ a u / f t u) ω := fun t ht ↦
    ha_cont.div (continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log ht)
      fun u hu ↦ (hf_log t ht u hu).1.ne'
  have hex_min : ∀ t : ℝ, ∃ u : X, t ∈ Set.Icc (-δ) δ →
      u ∈ ω ∧ IsMinOn (fun w ↦ a w / f t w) ω u := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-δ) δ
    · obtain ⟨u, hu, hmin⟩ := hω_cpt.exists_isMinOn hω_ne (hquot_cont t ht)
      exact ⟨u, fun _ ↦ ⟨hu, hmin⟩⟩
    · exact ⟨u₀, fun h ↦ absurd h ht⟩
  let u_min : ℝ → X := fun t ↦ (hex_min t).choose
  have hu_mem : ∀ t ∈ Set.Icc (-δ) δ, u_min t ∈ ω := fun t ht ↦ ((hex_min t).choose_spec ht).1
  have hu_isMin : ∀ t ∈ Set.Icc (-δ) δ, IsMinOn (fun w ↦ a w / f t w) ω (u_min t) :=
    fun t ht ↦ ((hex_min t).choose_spec ht).2
  have hM_eq : ∀ t ∈ Set.Icc (-δ) δ, M_inv t = a (u_min t) / f t (u_min t) := fun t ht ↦
    IsLeast.csInf_eq ⟨⟨u_min t, hu_mem t ht, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hu_isMin t ht hw⟩
  have hM_pos : ∀ t ∈ Set.Icc (-δ) δ, 0 < M_inv t := fun t ht ↦ by
    rw [hM_eq t ht]; exact div_pos (ha_pos _ (hu_mem t ht)) (hf_log t ht _ (hu_mem t ht)).1
  have ht0 : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨(neg_lt_zero.mpr hδ).le, hδ.le⟩
  have hM0_le : M_inv 0 ≤ a u₀ / f₀ u₀ := by
    rw [hM_eq 0 ht0]
    exact (hu_isMin 0 ht0 hu₀_mem).trans_eq
      (by dsimp only; rw [apply_zero_of_log_pert hf₀_pos hδ hf_log hu₀_mem])
  have hM0_ge : a u₀ / f₀ u₀ ≤ M_inv 0 := by
    rw [hM_eq 0 ht0, apply_zero_of_log_pert hf₀_pos hδ hf_log (hu_mem 0 ht0)]
    rcases eq_or_ne (u_min 0) u₀ with heq | hne
    · rw [heq]
    · exact (hu₀_min _ (hu_mem 0 ht0) hne).le
  have hM0_eq : M_inv 0 = a u₀ / f₀ u₀ := le_antisymm hM0_le hM0_ge
  have hbound : ∀ t ∈ Set.Icc (-δ) δ,
      t * g u₀ ≤ -Real.log (M_inv t) - -Real.log (M_inv 0) ∧
        -Real.log (M_inv t) - -Real.log (M_inv 0) ≤ t * g (u_min t) := fun t ht ↦ by
    have hle1 : M_inv t ≤ a u₀ / f t u₀ := (hM_eq t ht).symm ▸ hu_isMin t ht hu₀_mem
    have hlog1 := Real.log_le_log (hM_pos t ht) hle1
    rw [Real.log_div (ha_pos u₀ hu₀_mem).ne' (hf_log t ht u₀ hu₀_mem).1.ne',
      (hf_log t ht u₀ hu₀_mem).2,
      show Real.log (a u₀) - (Real.log (f₀ u₀) + t * g u₀) =
        Real.log (a u₀ / f₀ u₀) - t * g u₀ by
          rw [Real.log_div (ha_pos u₀ hu₀_mem).ne' (hf₀_pos u₀ hu₀_mem).ne']; ring,
      ← hM0_eq] at hlog1
    have hle_ut : M_inv 0 ≤ a (u_min t) / f₀ (u_min t) := by
      rw [hM0_eq]; rcases eq_or_ne (u_min t) u₀ with heq | hne
      · rw [heq]
      · exact (hu₀_min (u_min t) (hu_mem t ht) hne).le
    have hlog2 := Real.log_le_log (hM_pos 0 ht0) hle_ut
    rw [Real.log_div (ha_pos _ (hu_mem t ht)).ne' (hf₀_pos _ (hu_mem t ht)).ne',
      show Real.log (f₀ (u_min t)) = Real.log (f t (u_min t)) - t * g (u_min t) by
        linarith [(hf_log t ht (u_min t) (hu_mem t ht)).2],
      show Real.log (a (u_min t)) - (Real.log (f t (u_min t)) - t * g (u_min t)) =
        Real.log (a (u_min t) / f t (u_min t)) + t * g (u_min t) by
          rw [Real.log_div (ha_pos _ (hu_mem t ht)).ne'
            (hf_log t ht _ (hu_mem t ht)).1.ne']; ring,
      ← hM_eq t ht] at hlog2
    exact ⟨by linarith, by linarith⟩
  have hIcc_nhds : Set.Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hu_tend : Tendsto u_min (𝓝 0) (𝓝 u₀) := by
    rw [(nhds_basis_opens u₀).tendsto_right_iff]
    intro U ⟨hu₀U, hU_open⟩
    by_cases hdiff_ne : (ω \ U).Nonempty
    · obtain ⟨u₁, hu₁_mem, hu₁_min⟩ := (hω_cpt.diff hU_open).exists_isMinOn hdiff_ne
        ((ha_cont.div hf₀_cont fun u hu ↦ (hf₀_pos u hu).ne').mono Set.sdiff_subset)
      set m₀ : ℝ := a u₀ / f₀ u₀; set m₁ : ℝ := a u₁ / f₀ u₁
      have hm₀_pos : 0 < m₀ := div_pos (ha_pos u₀ hu₀_mem) (hf₀_pos u₀ hu₀_mem)
      have hm_lt : m₀ < m₁ := hu₀_min u₁ hu₁_mem.1 fun h ↦ hu₁_mem.2 (h ▸ hu₀U)
      obtain ⟨w_max, _, hg_max⟩ := hω_cpt.exists_isMaxOn hω_ne hg_cont.abs
      set Mg : ℝ := |g w_max|
      have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (2 * |t| * Mg) * m₀) (𝓝 0) (𝓝 m₀) := by
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (2 * |t| * Mg) * m₀) := by fun_prop
        simpa using hcont.tendsto 0
      filter_upwards [hIcc_nhds, hlim_exp.eventually (gt_mem_nhds hm_lt)] with t ht hgap
      by_contra hnotU
      have hlow_t : m₁ * Real.exp (-|t| * Mg) ≤ a (u_min t) / f t (u_min t) := by
        rw [eq_mul_exp_of_log hf₀_pos hf_log ht (hu_mem t ht),
          show a (u_min t) / (f₀ (u_min t) * Real.exp (t * g (u_min t))) =
            (a (u_min t) / f₀ (u_min t)) * Real.exp (-(t * g (u_min t))) by
              rw [Real.exp_neg]; ring]
        have hm₁_le : m₁ ≤ a (u_min t) / f₀ (u_min t) := hu₁_min ⟨hu_mem t ht, hnotU⟩
        have h_abs : t * g (u_min t) ≤ |t| * Mg := (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_max (hu_mem t ht)) (abs_nonneg t)
        exact (mul_le_mul_of_nonneg_right hm₁_le (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (div_pos (ha_pos _ (hu_mem t ht)) (hf₀_pos _ (hu_mem t ht))).le)
      have hhigh_t : a u₀ / f t u₀ ≤ m₀ * Real.exp (|t| * Mg) := by
        rw [eq_mul_exp_of_log hf₀_pos hf_log ht hu₀_mem,
          show a u₀ / (f₀ u₀ * Real.exp (t * g u₀)) = m₀ * Real.exp (-(t * g u₀)) by
            dsimp [m₀]; rw [Real.exp_neg]; ring]
        have h_abs : -(t * g u₀) ≤ |t| * Mg := (neg_le_abs _).trans <| by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_max hu₀_mem) (abs_nonneg t)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_abs) hm₀_pos.le
      have hstrict : m₀ * Real.exp (|t| * Mg) < m₁ * Real.exp (-|t| * Mg) := by
        have hmul := mul_lt_mul_of_pos_right hgap (Real.exp_pos (-|t| * Mg))
        rwa [mul_assoc, mul_comm m₀ _, ← mul_assoc, ← Real.exp_add,
          show 2 * |t| * Mg + -|t| * Mg = |t| * Mg by ring, mul_comm _ m₀] at hmul
      have hle_min : a (u_min t) / f t (u_min t) ≤ a u₀ / f t u₀ := hu_isMin t ht hu₀_mem
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hdiff_ne
      filter_upwards [hIcc_nhds] with t ht; exact hdiff_ne (hu_mem t ht)
  have hg_tend : Tendsto (fun t ↦ g (u_min t)) (𝓝 0) (𝓝 (g u₀)) :=
    (hg_cont u₀ hu₀_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      u_min hu_tend (by filter_upwards [hIcc_nhds] with t ht; exact hu_mem t ht))
  have hsl_pos : Tendsto (slope (fun t ↦ -Real.log (M_inv t)) 0) (𝓝[>] 0) (𝓝 (g u₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hg_tend.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hIcc_nhds, self_mem_nhdsWithin] with t ht hgt
      rw [slope_def_field, sub_zero]; exact (le_div_iff₀ hgt).mpr (by linarith [(hbound t ht).1])
    · filter_upwards [nhdsWithin_le_nhds hIcc_nhds, self_mem_nhdsWithin] with t ht hgt
      rw [slope_def_field, sub_zero]; exact (div_le_iff₀ hgt).mpr (by linarith [(hbound t ht).2])
  have hsl_neg : Tendsto (slope (fun t ↦ -Real.log (M_inv t)) 0) (𝓝[<] 0) (𝓝 (g u₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hg_tend.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hIcc_nhds, self_mem_nhdsWithin] with t ht hlt
      rw [slope_def_field, sub_zero]
      exact (le_div_iff_of_neg hlt).mpr (by linarith [(hbound t ht).2])
    · filter_upwards [nhdsWithin_le_nhds hIcc_nhds, self_mem_nhdsWithin] with t ht hlt
      rw [slope_def_field, sub_zero]
      exact (div_le_iff_of_neg hlt).mpr (by linarith [(hbound t ht).1])
  rw [hasDerivAt_iff_tendsto_slope, ← Set.Iio_union_Ioi, nhdsWithin_union]
  exact hsl_neg.sup hsl_pos

/-! ### Section 1: Lemmas `L4.1` and `L4.2` (differentiation of Wulff radial functions) -/

section WulffRadialVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ray_set_coneWulffShape_eq {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h : Metric.sphere (0 : E) 1 → ℝ} (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    {r : ℝ | 0 < r ∧ r • v.1 ∈ coneWulffShape C ω h} =
      {r : ℝ | r • v.1 ∈ coneWulffShape C ω h} := by
  ext r; simp only [mem_ofPred_eq]; refine ⟨fun h ↦ h.2, fun hr ↦ ⟨?_, hr⟩⟩
  obtain ⟨u₀, hu₀⟩ := hω_ne
  have h1 : r * ⟪v.1, u₀.1⟫ ≤ -h u₀ := by
    have hmem := (mem_coneWulffShape.mp hr).2 u₀ hu₀; rwa [real_inner_smul_left] at hmem
  have hvu : ⟪v.1, u₀.1⟫ < 0 := by
    rw [real_inner_comm]
    exact (interior_polarCone_iff C u₀.1).mp (hω_sub hu₀) v.1 (interior_subset hv)
      (sphere_ne_zero v)
  nlinarith [hh_pos u₀ hu₀]

/-- At every `v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)`,
`radialGaussMapPC (coneWulffShape C ω f₀) v` lies in `ω` and is the unique minimizer of
`u ↦ |⟪v.1, u.1⟫| / f₀ u` on `ω`. -/
theorem radialGaussMapPC_coneWulffShape_mem_and_unique_min {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)) :
    let u₀ := radialGaussMapPC (coneWulffShape C ω f₀) v
    u₀ ∈ ω ∧ ∀ u ∈ ω, u ≠ u₀ → |⟪v.1, u₀.1⟫| / f₀ u₀ < |⟪v.1, u.1⟫| / f₀ u := by
  let K₀ := coneWulffShape C ω f₀
  have hK₀ : IsCPseudoCone C K₀ := isCPseudoCone_coneWulffShape
    ⟨v.1, interior_subset hv.1, sphere_ne_zero v⟩ hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos
  have hleast := isLeast_div_of_coneWulffShape hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos
    (interior_subset hv.1) (sphere_ne_zero v)
  rw [← ray_set_coneWulffShape_eq hω_ne hω_sub hf₀_pos hv.1, ← pseudoRadialFun_def] at hleast
  have heq_of_att : ∀ u ∈ ω,
      |⟪v.1, u.1⟫| / f₀ u = (pseudoRadialFun K₀ v.1)⁻¹ → u = radialGaussMapPC K₀ v := by
    intro u hu hatt
    have hsup_ge := le_absPseudoSupportFun_coneWulffShape hK₀.nonempty hu
      (interior_subset (hω_sub hu))
    have hrpos := (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone
      (omegaCone_subset_omegaConeSet hK₀ hv.1)).1
    have hmul_le := inv_pseudoRadialFun_mul_absPseudoSupportFun_le hK₀ hv.1
      (subset_closure (hω_sub hu))
    have hmul_eq : (pseudoRadialFun K₀ v.1)⁻¹ * f₀ u = |⟪v.1, u.1⟫| := by
      rw [← hatt]; field_simp [(hf₀_pos u hu).ne']
    have heq_mul : (pseudoRadialFun K₀ v.1)⁻¹ * absPseudoSupportFun K₀ u.1 = |⟪v.1, u.1⟫| :=
      le_antisymm hmul_le
        (hmul_eq ▸ mul_le_mul_of_nonneg_left hsup_ge (inv_nonneg.mpr hrpos.le))
    have hnor : IsPseudoOuterNormal K₀ (pseudoRadialMap K₀ v) u.1 := by
      rw [pseudoRadialMap_def]
      exact (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hK₀ hv.1
        (subset_closure (hω_sub hu))).mp heq_mul
    have : Nontrivial E := ⟨⟨v.1, 0, sphere_ne_zero v⟩⟩
    exact eq_sphericalImageMap_of_isPseudoOuterNormal
      ⟨pseudoRadialMap_mem_frontier hK₀.isPseudoCone (omegaCone_subset_omegaConeSet hK₀ hv.1),
        hv.2⟩ hnor
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := hleast.1
  have hu₁_rad := heq_of_att u₁ hu₁ hu₁_eq
  refine ⟨hu₁_rad ▸ hu₁, fun u hu hne ↦ ?_⟩
  have hle : (pseudoRadialFun K₀ v.1)⁻¹ ≤ |⟪v.1, u.1⟫| / f₀ u := hleast.2 ⟨u, hu, rfl⟩
  rw [show |⟪v.1, (radialGaussMapPC K₀ v).1⟫| / f₀ (radialGaussMapPC K₀ v) =
    (pseudoRadialFun K₀ v.1)⁻¹ from hu₁_rad ▸ hu₁_eq]
  exact lt_of_le_of_ne hle fun heq ↦ hne (heq_of_att u hu heq.symm)

/-- Pointwise derivative form of **Lemma 4.1 (`\ref{L4.1}`)**: for every
`v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)`,
`t ↦ Real.log (pseudoRadialFun (coneWulffShape C ω (f t)) v.1)` has derivative
`g (radialGaussMapPC (coneWulffShape C ω f₀) v)` at `0`. -/
theorem hasDerivAt_log_pseudoRadialFun_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    (hg_cont : ContinuousOn g ω) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)) :
    HasDerivAt (fun t ↦ Real.log (pseudoRadialFun (coneWulffShape C ω (f t)) v.1))
      (g (radialGaussMapPC (coneWulffShape C ω f₀) v)) 0 := by
  obtain ⟨hu₀_mem, hu₀_min⟩ :=
    radialGaussMapPC_coneWulffShape_mem_and_unique_min hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos hv
  have ha_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫|) ω :=
    (continuous_const.inner continuous_subtype_val).abs.continuousOn
  have ha_pos : ∀ u ∈ ω, 0 < |⟪v.1, u.1⟫| := fun u hu ↦ by
    have hlt := (interior_polarCone_iff C u.1).mp (hω_sub hu) v.1
      (interior_subset hv.1) (sphere_ne_zero v)
    rw [real_inner_comm] at hlt; exact abs_pos.mpr hlt.ne
  refine (hasDerivAt_neg_log_sInf_div_of_unique_min hω_ne hω_cpt ha_cont ha_pos hf₀_cont hf₀_pos
    hg_cont hδ hf_log hu₀_mem hu₀_min).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  rw [pseudoRadialFun_def,
    ray_set_coneWulffShape_eq hω_ne hω_sub (fun u hu ↦ (hf_log t ht u hu).1) hv.1,
    sInf_coneWulffShape_ray_eq_inv hω_ne hω_cpt hω_sub
      (continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log ht)
      (fun u hu ↦ (hf_log t ht u hu).1) (interior_subset hv.1) (sphere_ne_zero v),
    Real.log_inv]

/-- Pointwise limit form of **Lemma 4.1 (`\ref{L4.1}`)** on
`omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)`. -/
theorem tendsto_log_pseudoRadialFun_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    (hg_cont : ContinuousOn g ω) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u)
    {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω f₀)) :
    Tendsto (fun t ↦ (Real.log (pseudoRadialFun (coneWulffShape C ω (f t)) v.1) -
        Real.log (pseudoRadialFun (coneWulffShape C ω f₀) v.1)) / t)
      (𝓝[≠] 0) (𝓝 (g (radialGaussMapPC (coneWulffShape C ω f₀) v))) := by
  have hderiv := hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_log_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos
      hg_cont hδ hf_log hv)
  have heq0 : coneWulffShape C ω (f 0) = coneWulffShape C ω f₀ :=
    coneWulffShape_congr_on fun u hu ↦ apply_zero_of_log_pert hf₀_pos hδ hf_log hu
  exact hderiv.congr fun t ↦ by rw [slope_def_field, sub_zero, heq0]

/-- **Lemma 4.1 (`\ref{L4.1}`)**: for spherical Lebesgue almost every `v ∈ omegaCone C`,
`(log ρ_{[f_t]}(v) - log ρ_{[f_0]}(v)) / t → g(α_{[f_0]}(v))` as `t → 0`. -/
theorem ae_toSphere_tendsto_log_pseudoRadialFun_coneWulffShape [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ ω) (hf₀_pos : ∀ u ∈ ω, 0 < f₀ u)
    (hg_cont : ContinuousOn g ω) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ ω,
      0 < f t u ∧ Real.log (f t u) = Real.log (f₀ u) + t * g u) :
    ∀ᵐ v ∂(volume : Measure E).toSphere, v ∈ omegaCone C →
      Tendsto (fun t ↦ (Real.log (pseudoRadialFun (coneWulffShape C ω (f t)) v.1) -
          Real.log (pseudoRadialFun (coneWulffShape C ω f₀) v.1)) / t)
        (𝓝[≠] 0) (𝓝 (g (radialGaussMapPC (coneWulffShape C ω f₀) v))) := by
  by_cases hne : (omegaCone C).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hK₀ := isCPseudoCone_coneWulffShape
      ⟨v₀.1, interior_subset hv₀, sphere_ne_zero v₀⟩ hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos
    have hae : ∀ᵐ v ∂(volume : Measure E).toSphere,
        v ∉ singularRadialDirs (coneWulffShape C ω f₀) :=
      ae_iff.mpr (measure_mono_null (fun v hv ↦ by simpa using hv)
        (toSphere_singularRadialDirs_eq_zero hK₀))
    filter_upwards [hae] with v hv hv_om
    exact tendsto_log_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hf₀_cont hf₀_pos
      hg_cont hδ hf_log ⟨hv_om, hv⟩
  · exact Eventually.of_forall fun v hv_om ↦ False.elim (hne ⟨v, hv_om⟩)

/-- At every `u ∈ omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)`,
`radialGaussMapPC (coneWulffShape (polarCone C) η f₀) u ∈ η`. -/
theorem radialGaussMapPC_dualConeWulffShape_mem {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)) :
    radialGaussMapPC (coneWulffShape (polarCone C) η f₀) u ∈ η := by
  have hη_dual : η ⊆ omegaDualCone (polarCone C) := by
    rwa [omegaDualCone_eq_omegaCone_polarCone, polarCone_polarCone]
  exact (radialGaussMapPC_coneWulffShape_mem_and_unique_min hη_ne hη_cpt hη_dual hf₀_cont
    hf₀_pos hu).1

/-- Pointwise derivative form of **Lemma 4.2 (`\ref{L4.2}`)** on
`omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)`. -/
theorem hasDerivAt_log_pseudoRadialFun_dualConeWulffShape {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)) :
    HasDerivAt
      (fun t ↦ Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η (f t)) u.1))
      (g (radialGaussMapPC (coneWulffShape (polarCone C) η f₀) u)) 0 := by
  have hη_dual : η ⊆ omegaDualCone (polarCone C) := by
    rwa [omegaDualCone_eq_omegaCone_polarCone, polarCone_polarCone]
  exact hasDerivAt_log_pseudoRadialFun_coneWulffShape hη_ne hη_cpt hη_dual hf₀_cont hf₀_pos
    hg_cont hδ hf_log hu

/-- Pointwise limit form of **Lemma 4.2 (`\ref{L4.2}`)** on
`omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)`. -/
theorem tendsto_log_pseudoRadialFun_dualConeWulffShape {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularRadialDirs (coneWulffShape (polarCone C) η f₀)) :
    Tendsto (fun t ↦ (Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η (f t)) u.1) -
        Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η f₀) u.1)) / t)
      (𝓝[≠] 0) (𝓝 (g (radialGaussMapPC (coneWulffShape (polarCone C) η f₀) u))) := by
  have hη_dual : η ⊆ omegaDualCone (polarCone C) := by
    rwa [omegaDualCone_eq_omegaCone_polarCone, polarCone_polarCone]
  exact tendsto_log_pseudoRadialFun_coneWulffShape hη_ne hη_cpt hη_dual hf₀_cont hf₀_pos
    hg_cont hδ hf_log hu

/-- **Lemma 4.2 (`\ref{L4.2}`)**: dual formulation of Lemma 4.1 for `polarCone C`-Wulff shapes
over `η ⊆ omegaCone C`, holding spherical Lebesgue almost everywhere on `omegaDualCone C`. -/
theorem ae_toSphere_tendsto_log_pseudoRadialFun_dualConeWulffShape [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v) :
    ∀ᵐ u ∂(volume : Measure E).toSphere, u ∈ omegaDualCone C →
      Tendsto (fun t ↦ (Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η (f t)) u.1) -
          Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η f₀) u.1)) / t)
        (𝓝[≠] 0) (𝓝 (g (radialGaussMapPC (coneWulffShape (polarCone C) η f₀) u))) := by
  have hη_dual : η ⊆ omegaDualCone (polarCone C) := by
    rwa [omegaDualCone_eq_omegaCone_polarCone, polarCone_polarCone]
  exact ae_toSphere_tendsto_log_pseudoRadialFun_coneWulffShape hη_ne hη_cpt hη_dual hf₀_cont
    hf₀_pos hg_cont hδ hf_log

end WulffRadialVariation

/-! ### Section 2: Lemma `L4.3` (support-function differentiation and uniform Lipschitz bound) -/

section ConvexificationVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Regularity bridge between `singularDualDirections C K` and `singularRadialDirs (copolar K)`:
every nonsingular dual direction `u ∈ omegaDualCone C \ singularDualDirections C K` is also a
nonsingular radial direction of `copolar K`. -/
theorem singularRadialDirs_copolar_subset {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K) :
    omegaDualCone C \ singularDualDirections C K ⊆
      omegaDualCone C \ singularRadialDirs (copolar K) := by
  rintro u ⟨hu_om, hu_ns⟩
  refine ⟨hu_om, fun hsing ↦ ?_⟩
  have hKcop := isCPseudoCone_copolar hsal hK
  have hu_dom : u ∈ omegaCone (polarCone C) := hu_om
  let ystar : E := pseudoRadialMap (copolar K) u
  have hrpos := (exists_smul_eq_pseudoRadialFun hKcop.isPseudoCone
    (omegaCone_subset_omegaConeSet hKcop hu_dom)).1
  have heq_u : ‖ystar‖⁻¹ • ystar = u.1 := by
    change ‖pseudoRadialMap (copolar K) u‖⁻¹ • (pseudoRadialFun (copolar K) u.1 • u.1) = u.1
    rw [norm_pseudoRadialMap (copolar K) u, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
  have hrev_of_nor : ∀ w : Metric.sphere (0 : E) 1,
      IsPseudoOuterNormal (copolar K) ystar w.1 →
      ∃ c : ℝ, 0 < c ∧ c⁻¹ • w.1 ∈ revSphericalImage K {u} := fun w hw_nor ↦ by
    have hw_cone : w.1 ∈ (C : Set E) := by
      have hw_pol := hw_nor.mem_polarCone hKcop; rwa [polarCone_polarCone] at hw_pol
    have hinner_neg : ⟪ystar, w.1⟫ < 0 := by
      change ⟪pseudoRadialFun (copolar K) u.1 • u.1, w.1⟫ < 0
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hrpos
        ((interior_polarCone_iff C u.1).mp hu_om w.1 hw_cone (sphere_ne_zero w))
    let c : ℝ := -⟪ystar, w.1⟫; have hc_pos : 0 < c := neg_pos.mpr hinner_neg
    have hcp_star : IsCrucialPair (copolar K) ystar (c⁻¹ • w.1) := by
      refine ⟨hw_nor.mem_frontier, fun z hz ↦ ?_, ?_⟩
      · rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, ← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc_pos).le
          (by rw [← inner_sub_left]; exact hw_nor.inner_sub_le hz)
      · have hys : ⟪ystar, w.1⟫ = -c := by dsimp [c]; ring
        rw [real_inner_smul_right, hys]; field_simp [hc_pos.ne']
    have hnor_K : IsPseudoOuterNormal K (c⁻¹ • w.1) u.1 := by
      have hnor0 := ((isCrucialPair_copolar_iff hsal hK).mp hcp_star).isPseudoOuterNormal
      rwa [heq_u] at hnor0
    exact ⟨c, hc_pos, (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
      (Set.singleton_subset_iff.mpr (subset_closure hu_om))).mpr ⟨u, rfl, hnor_K⟩⟩
  have huniq : ∀ w₁ w₂ : Metric.sphere (0 : E) 1,
      IsPseudoOuterNormal (copolar K) ystar w₁.1 →
      IsPseudoOuterNormal (copolar K) ystar w₂.1 → w₁ = w₂ := fun w₁ w₂ hw₁ hw₂ ↦ by
    obtain ⟨c₁, hc₁, hmem₁⟩ := hrev_of_nor w₁ hw₁; obtain ⟨c₂, hc₂, hmem₂⟩ := hrev_of_nor w₂ hw₂
    have hsub : Set.Subsingleton (revSphericalImage K {u}) := by
      by_contra hnot; exact hu_ns ⟨hu_om, hnot⟩
    have hpt := hsub hmem₁ hmem₂
    have hnorms : c₁⁻¹ = c₂⁻¹ := by
      simpa only [norm_smul, norm_eq_of_mem_sphere w₁, norm_eq_of_mem_sphere w₂, mul_one,
        Real.norm_of_nonneg (inv_pos.mpr hc₁).le, Real.norm_of_nonneg (inv_pos.mpr hc₂).le]
        using congrArg norm hpt
    rw [hnorms] at hpt
    exact Subtype.ext (smul_right_injective E (inv_pos.mpr hc₂).ne' hpt)
  exact hsing.2 ⟨radialGaussMapPC (copolar K) u, isPseudoOuterNormal_radialGaussMapPC hKcop hu_dom,
    fun w hw ↦ huniq w _ hw (isPseudoOuterNormal_radialGaussMapPC hKcop hu_dom)⟩

/-- At every `u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)`,
`revRadialGaussMapPC (convexification C η f₀) u ∈ η`. -/
theorem revRadialGaussMapPC_convexification_mem {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)) :
    revRadialGaussMapPC (convexification C η f₀) u ∈ η := by
  obtain ⟨v₀, hv₀⟩ := hη_ne; have hint : (interior (C : Set E)).Nonempty := ⟨v₀.1, hη_sub hv₀⟩
  have hK₀ := isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos
  have hcop₀ := copolar_convexification_eq_coneWulffShape_inv hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
    hf₀_cont hf₀_pos
  have hu' := singularRadialDirs_copolar_subset hsal hK₀ hu; rw [hcop₀] at hu'
  have hmem := radialGaussMapPC_dualConeWulffShape_mem ⟨v₀, hv₀⟩ hη_cpt hη_sub
    (hf₀_cont.inv₀ fun v hv ↦ (hf₀_pos v hv).ne') (fun v hv ↦ inv_pos.mpr (hf₀_pos v hv)) hu'
  change radialGaussMapPC (coneWulffShape (polarCone C) η fun v ↦ (f₀ v)⁻¹) u ∈ η at hmem
  rwa [← hcop₀, ← revRadialGaussMapPC_eq_radialGaussMapPC_copolar hsal hint hK₀ hu] at hmem

/-- Pointwise derivative form of **Lemma 4.3(a) (`\ref{L4.3}`, `\eqref{4.4}`)** at every
`u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)`. -/
theorem hasDerivAt_log_absPseudoSupportFun_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)) :
    HasDerivAt
      (fun t ↦ Real.log (absPseudoSupportFun (convexification C η (f t)) u.1))
      (g (revRadialGaussMapPC (convexification C η f₀) u)) 0 := by
  obtain ⟨v₀, hv₀⟩ := hη_ne; have hint : (interior (C : Set E)).Nonempty := ⟨v₀.1, hη_sub hv₀⟩
  have hK₀ := isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos
  have hu_cop := singularRadialDirs_copolar_subset hsal hK₀ hu
  have hcop₀ := copolar_convexification_eq_coneWulffShape_inv hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
    hf₀_cont hf₀_pos
  rw [hcop₀] at hu_cop
  have hf_inv_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < (f t v)⁻¹ ∧ Real.log ((f t v)⁻¹) = Real.log ((f₀ v)⁻¹) + t * (-g v) := fun t ht v hv ↦
    ⟨inv_pos.mpr (hf_log t ht v hv).1,
      by rw [Real.log_inv, Real.log_inv, (hf_log t ht v hv).2]; ring⟩
  have hderiv := (hasDerivAt_log_pseudoRadialFun_dualConeWulffShape ⟨v₀, hv₀⟩ hη_cpt hη_sub
    (hf₀_cont.inv₀ fun v hv ↦ (hf₀_pos v hv).ne') (fun v hv ↦ inv_pos.mpr (hf₀_pos v hv))
    hg_cont.neg hδ hf_inv_log hu_cop).neg
  change HasDerivAt
    (fun t ↦ -Real.log (pseudoRadialFun (coneWulffShape (polarCone C) η fun v ↦ (f t v)⁻¹) u.1))
    (-(-g (radialGaussMapPC (coneWulffShape (polarCone C) η fun v ↦ (f₀ v)⁻¹) u))) 0 at hderiv
  rw [neg_neg, ← hcop₀, ← revRadialGaussMapPC_eq_radialGaussMapPC_copolar hsal hint hK₀ hu]
    at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  have hft_cont := continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log ht
  have hft_pos : ∀ v ∈ η, 0 < f t v := fun v hv ↦ (hf_log t ht v hv).1
  have hKt := isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hft_cont hft_pos
  rw [← copolar_convexification_eq_coneWulffShape_inv hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
    hft_cont hft_pos, pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hKt hu.1,
    Real.log_inv, neg_neg]

/-- Pointwise limit form of **Lemma 4.3(a) (`\ref{L4.3}`, `\eqref{4.4}`)** at every
`u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)`. -/
theorem tendsto_log_absPseudoSupportFun_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C (convexification C η f₀)) :
    Tendsto (fun t ↦ (Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) -
        Real.log (absPseudoSupportFun (convexification C η f₀) u.1)) / t)
      (𝓝[≠] 0) (𝓝 (g (revRadialGaussMapPC (convexification C η f₀) u))) := by
  have hderiv := hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_log_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos
      hg_cont hδ hf_log hu)
  have heq0 : convexification C η (f 0) = convexification C η f₀ :=
    convexification_congr_on fun v hv ↦ apply_zero_of_log_pert hf₀_pos hδ hf_log hv
  exact hderiv.congr fun t ↦ by rw [slope_def_field, sub_zero, heq0]

/-- **Lemma 4.3(a) (`\ref{L4.3}`, `\eqref{4.4}`, spherical Lebesgue form)**:
for spherical Lebesgue almost every `u ∈ omegaDualCone C`,
`(log \overline{h}_{⟨f_t⟩}(u) - log \overline{h}_{⟨f_0⟩}(u)) / t → g(α^*_{⟨f_0⟩}(u))`. -/
theorem ae_toSphere_tendsto_log_absPseudoSupportFun_convexification
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v) :
    ∀ᵐ u ∂(volume : Measure E).toSphere, u ∈ omegaDualCone C →
      Tendsto (fun t ↦ (Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) -
          Real.log (absPseudoSupportFun (convexification C η f₀) u.1)) / t)
        (𝓝[≠] 0) (𝓝 (g (revRadialGaussMapPC (convexification C η f₀) u))) := by
  have hK₀ := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos
  have hae : ∀ᵐ u ∂(volume : Measure E).toSphere,
      u ∉ singularDualDirections C (convexification C η f₀) :=
    ae_iff.mpr (measure_mono_null (fun u hu ↦ by simpa using hu)
      (toSphere_singularDualDirections_eq_zero hK₀))
  filter_upwards [hae] with u hu hu_om
  exact tendsto_log_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos
    hg_cont hδ hf_log ⟨hu_om, hu⟩

/-- **Lemma 4.3(a) (`\ref{L4.3}`, `\eqref{4.4}`, admissible-measure form)**:
for any admissible Gauss dual measure `lam`, `lam`-almost everywhere
`(log \overline{h}_{⟨f_t⟩}(u) - log \overline{h}_{⟨f_0⟩}(u)) / t → g(α^*_{⟨f_0⟩}(u))`. -/
theorem ae_tendsto_log_absPseudoSupportFun_convexification_of_isGaussDualMeasure
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v) :
    ∀ᵐ u ∂lam, Tendsto (fun t ↦ (Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) -
        Real.log (absPseudoSupportFun (convexification C η f₀) u.1)) / t)
      (𝓝[≠] 0) (𝓝 (g (revRadialGaussMapPC (convexification C η f₀) u))) := by
  obtain ⟨v₀, hv₀⟩ := hη_ne
  have hK₀ := isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos
  filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal
    ⟨v₀.1, hη_sub hv₀⟩ hK₀] with u hu
  exact tendsto_log_absPseudoSupportFun_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
    hf₀_cont hf₀_pos hg_cont hδ hf_log hu

/-- **Lemma 4.3(b) (`\ref{L4.3}`)**: uniform logarithmic Lipschitz bound over
`closure (omegaDualCone C)` with explicit constant `M = sSup (|g| '' η)`, proved from `\eqref{4.2}`.
-/
theorem abs_log_absPseudoSupportFun_convexification_sub_le {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v)
    {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    |Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) -
        Real.log (absPseudoSupportFun (convexification C η f₀) u.1)| ≤
      sSup ((fun v : Metric.sphere (0 : E) 1 ↦ |g v|) '' η) * |t| := by
  set M : ℝ := sSup ((fun v : Metric.sphere (0 : E) 1 ↦ |g v|) '' η)
  obtain ⟨v_max, hv_max, hg_max⟩ := hη_cpt.exists_isMaxOn hη_ne hg_cont.abs
  have hM_eq : M = |g v_max| := IsGreatest.csSup_eq ⟨⟨v_max, hv_max, rfl⟩,
    by rintro _ ⟨v, hv, rfl⟩; exact hg_max hv⟩
  have hft_cont := continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log ht
  have hft_pos : ∀ v ∈ η, 0 < f t v := fun v hv ↦ (hf_log t ht v hv).1
  have hleast_0 :=
    isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos hu
  have hleast_t :=
    isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hft_cont hft_pos hu
  obtain ⟨m₀, _, hm₀, _, hm₀_le⟩ :=
    exists_pos_le_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos
  obtain ⟨mt, _, hmt, _, hmt_le⟩ :=
    exists_pos_le_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hft_cont hft_pos
  have hpos_0 : 0 < absPseudoSupportFun (convexification C η f₀) u.1 :=
    lt_of_lt_of_le hm₀ (hm₀_le u hu).1
  have hpos_t : 0 < absPseudoSupportFun (convexification C η (f t)) u.1 :=
    lt_of_lt_of_le hmt (hmt_le u hu).1
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := hleast_0.1; obtain ⟨v₁, hv₁, hv₁_eq⟩ := hleast_t.1
  dsimp only at hv₀_eq hv₁_eq
  have hexp_hi : ∀ v ∈ η, f t v ≤ Real.exp (M * |t|) * f₀ v := fun v hv ↦ by
    rw [eq_mul_exp_of_log hf₀_pos hf_log ht hv, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf₀_pos v hv).le
    have hmax_v : |g v| ≤ M := (hg_max hv : |g v| ≤ |g v_max|).trans_eq hM_eq.symm
    calc t * g v ≤ |t * g v| := le_abs_self _
      _ = |g v| * |t| := by rw [abs_mul, mul_comm]
      _ ≤ M * |t| := mul_le_mul_of_nonneg_right hmax_v (abs_nonneg t)
  have hexp_lo : ∀ v ∈ η, Real.exp (-M * |t|) * f₀ v ≤ f t v := fun v hv ↦ by
    rw [eq_mul_exp_of_log hf₀_pos hf_log ht hv, mul_comm (f₀ v) _]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf₀_pos v hv).le
    have hmax_v : |g v| ≤ M := (hg_max hv : |g v| ≤ |g v_max|).trans_eq hM_eq.symm
    have h1 : -(t * g v) ≤ |g v| * |t| := (neg_le_abs _).trans (by rw [abs_mul, mul_comm])
    linarith [mul_le_mul_of_nonneg_right hmax_v (abs_nonneg t)]
  have hup : absPseudoSupportFun (convexification C η (f t)) u.1 ≤
      Real.exp (M * |t|) * absPseudoSupportFun (convexification C η f₀) u.1 :=
    (hleast_t.2 ⟨v₀, hv₀, rfl⟩).trans
      ((mul_le_mul_of_nonneg_left (hexp_hi v₀ hv₀) (abs_nonneg _)).trans_eq
        (by rw [← hv₀_eq]; ring))
  have hlo1 : Real.exp (-M * |t|) * (|⟪u.1, v₁.1⟫| * f₀ v₁) ≤ |⟪u.1, v₁.1⟫| * f t v₁ := by
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp_lo v₁ hv₁) (abs_nonneg _)
  have hlo : Real.exp (-M * |t|) * absPseudoSupportFun (convexification C η f₀) u.1 ≤
      absPseudoSupportFun (convexification C η (f t)) u.1 :=
    (mul_le_mul_of_nonneg_left (hleast_0.2 ⟨v₁, hv₁, rfl⟩) (Real.exp_pos _).le).trans
      (hlo1.trans_eq hv₁_eq)
  have hlog_hi := Real.log_le_log hpos_t hup
  have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) hpos_0) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' hpos_0.ne', Real.log_exp] at hlog_hi hlog_lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ConvexificationVariation

/-! ### Section 3: Integrability, Lemma `L4.4`, Definition `D4.1`, and Lemma `L4.6` -/

section FunctionalAndFirstVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma integrableOn_log_of_continuousOn_pos [MeasurableSpace E] [BorelSpace E]
    {mu : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu]
    {η : Set (Metric.sphere (0 : E) 1)} (hη_cpt : IsCompact η) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f η) (hf_pos : ∀ v ∈ η, 0 < f v) :
    IntegrableOn (fun v ↦ Real.log (f v)) η mu :=
  (hf_cont.log fun v hv ↦ (hf_pos v hv).ne').integrableOn_compact hη_cpt

private lemma abs_absPseudoSupportFun_convexification_sub_le {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ}
    (hf₁_c : ContinuousOn f₁ η) (hf₁_p : ∀ v ∈ η, 0 < f₁ v)
    (hf₂_c : ContinuousOn f₂ η) (hf₂_p : ∀ v ∈ η, 0 < f₂ v) {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : ∀ v ∈ η, |f₁ v - f₂ v| ≤ ε) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    |absPseudoSupportFun (convexification C η f₁) u.1 -
      absPseudoSupportFun (convexification C η f₂) u.1| ≤ ε := by
  have hl₁ := isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₁_c hf₁_p hu
  have hl₂ := isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₂_c hf₂_p hu
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := hl₁.1; obtain ⟨v₂, hv₂, hv₂_eq⟩ := hl₂.1
  dsimp only at hv₁_eq hv₂_eq
  have hcs : ∀ v : Metric.sphere (0 : E) 1, |⟪u.1, v.1⟫| ≤ 1 := fun v ↦ by
    have h := abs_real_inner_le_norm u.1 v.1
    rwa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one] at h
  have h12 : absPseudoSupportFun (convexification C η f₁) u.1 ≤
      absPseudoSupportFun (convexification C η f₂) u.1 + ε := by
    have hf12 : f₁ v₂ ≤ f₂ v₂ + ε := by linarith [(abs_le.mp (hbd v₂ hv₂)).2]
    calc absPseudoSupportFun (convexification C η f₁) u.1
        ≤ |⟪u.1, v₂.1⟫| * f₁ v₂ := hl₁.2 ⟨v₂, hv₂, rfl⟩
      _ ≤ |⟪u.1, v₂.1⟫| * (f₂ v₂ + ε) := mul_le_mul_of_nonneg_left hf12 (abs_nonneg _)
      _ = absPseudoSupportFun (convexification C η f₂) u.1 + |⟪u.1, v₂.1⟫| * ε := by
        rw [mul_add, hv₂_eq]
      _ ≤ absPseudoSupportFun (convexification C η f₂) u.1 + ε := by
        gcongr; exact (mul_le_mul_of_nonneg_right (hcs v₂) hε).trans_eq (one_mul _)
  have h21 : absPseudoSupportFun (convexification C η f₂) u.1 ≤
      absPseudoSupportFun (convexification C η f₁) u.1 + ε := by
    have hf21 : f₂ v₁ ≤ f₁ v₁ + ε := by linarith [(abs_le.mp (hbd v₁ hv₁)).1]
    calc absPseudoSupportFun (convexification C η f₂) u.1
        ≤ |⟪u.1, v₁.1⟫| * f₂ v₁ := hl₂.2 ⟨v₁, hv₁, rfl⟩
      _ ≤ |⟪u.1, v₁.1⟫| * (f₁ v₁ + ε) := mul_le_mul_of_nonneg_left hf21 (abs_nonneg _)
      _ = absPseudoSupportFun (convexification C η f₁) u.1 + |⟪u.1, v₁.1⟫| * ε := by
        rw [mul_add, hv₁_eq]
      _ ≤ absPseudoSupportFun (convexification C η f₁) u.1 + ε := by
        gcongr; exact (mul_le_mul_of_nonneg_right (hcs v₁) hε).trans_eq (one_mul _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `u ↦ Real.log (absPseudoSupportFun (convexification C η f) u.1)` is `IntegrableOn`
`closure (omegaDualCone C)` wrt any finite Borel measure `lam`. -/
theorem integrableOn_log_absPseudoSupportFun_convexification [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (lam : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure lam]
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f η) (hf_pos : ∀ v ∈ η, 0 < f v) :
    IntegrableOn
      (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun (convexification C η f) u.1))
      (closure (omegaDualCone C)) lam := by
  obtain ⟨m, _, hm, _, hm_le⟩ :=
    exists_pos_le_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
  exact ((continuousOn_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf_cont
    hf_pos).log fun u hu ↦ (lt_of_lt_of_le hm (hm_le u hu).1).ne').integrableOn_compact
    isClosed_closure.isCompact

/-- For an admissible Gauss dual measure `lam`, `u ↦ Real.log (absPseudoSupportFun ⟨f⟩ u.1)` is
`Integrable` on the unit sphere wrt `lam`. -/
theorem integrable_log_absPseudoSupportFun_convexification_of_isGaussDualMeasure
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f η) (hf_pos : ∀ v ∈ η, 0 < f v) :
    Integrable
      (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun (convexification C η f) u.1))
      lam := by
  have := hlam.isFiniteMeasure
  have hres : lam.restrict (closure (omegaDualCone C)) = lam :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hlam.measure_compl_closure)
  rw [← hres]
  exact integrableOn_log_absPseudoSupportFun_convexification hsal lam
    hη_ne hη_cpt hη_sub hf_cont hf_pos

/-- An admissible Gauss dual measure gives positive measure to `omegaDualCone C` in dimension
`n ≥ 2`. -/
theorem IsGaussDualMeasure.measure_omegaDualCone_pos [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    0 < lam (omegaDualCone C) := by
  rw [hlam.measure_omegaDualCone_eq_univ hdim hsal hint]; exact hlam.measure_univ_pos

/-- General form of **Lemma 4.4 (`\ref{L4.4}`, `\eqref{4.6}`)** for positive continuous `f₀`. -/
theorem hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f₀ g : Metric.sphere (0 : E) 1 → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v) :
    HasDerivAt (fun t ↦ ∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) ∂lam)
      (∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η f₀))) 0 := by
  have := hlam.isFiniteMeasure; obtain ⟨v₀, hv₀⟩ := hη_ne
  have hint : (interior (C : Set E)).Nonempty := ⟨v₀.1, hη_sub hv₀⟩
  let K₀ := convexification C η f₀
  have hK₀_def := isCDefinedBy_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos
  have hK₀_int := isInternalCPseudoCone_of_isCDefinedBy hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hK₀_def
  set M : ℝ := sSup ((fun v : Metric.sphere (0 : E) 1 ↦ |g v|) '' η)
  have heq0 : convexification C η (f 0) = K₀ :=
    convexification_congr_on fun v hv ↦ apply_zero_of_log_pert hf₀_pos hδ hf_log hv
  have hlim_int : ∫ u in omegaDualCone C, g (revRadialGaussMapPC K₀ u) ∂lam =
      ∫ v in η, g v ∂(gaussImageMeasure C lam K₀) := by
    have hlam_dual : lam.restrict (omegaDualCone C) = lam :=
      Measure.restrict_eq_self_of_ae_mem
        (ae_iff.mpr (hlam.measure_compl_omegaDualCone hdim hsal hint))
    have hae_mem : ∀ᵐ u ∂lam, revRadialGaussMapPC K₀ u ∈ η := by
      filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint
        hK₀_int.isCPseudoCone] with u hu
      exact revRadialGaussMapPC_convexification_mem hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos hu
    have hae_ind : (fun u ↦ g (revRadialGaussMapPC K₀ u)) =ᵐ[lam]
        fun u ↦ η.indicator g (revRadialGaussMapPC K₀ u) := by
      filter_upwards [hae_mem] with u hu; exact (Set.indicator_of_mem hu g).symm
    have hg_meas := measurable_indicator_of_continuousOn hη_cpt.isClosed hg_cont
    have hae_gauss : ∀ᵐ v ∂(gaussImageMeasure C lam K₀), v ∈ η := ae_iff.mpr
      (gaussImageMeasure_compl_eq_zero_of_isCDefinedBy hdim hsal hlam ⟨v₀, hv₀⟩
        hη_cpt hη_sub hK₀_def)
    have hg_gauss_ind : (η.indicator g) =ᵐ[gaussImageMeasure C lam K₀] g := by
      filter_upwards [hae_gauss] with v hv; exact Set.indicator_of_mem hv g
    have hgauss_η : (gaussImageMeasure C lam K₀).restrict η = gaussImageMeasure C lam K₀ :=
      Measure.restrict_eq_self_of_ae_mem hae_gauss
    rw [hlam_dual, integral_congr_ae hae_ind,
      ← integral_gaussImageMeasure_of_isInternal hdim hsal hint hlam hK₀_int hg_meas,
      integral_congr_ae hg_gauss_ind, hgauss_η]
  rw [hasDerivAt_iff_tendsto_slope, Filter.tendsto_iff_seq_tendsto]
  intro tseq htseq
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((htseq.eventually eventually_mem_nhdsWithin).and
    ((htseq.mono_right nhdsWithin_le_nhds).eventually (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ)))
  rw [← Filter.tendsto_add_atTop_iff_nat N, ← hlim_int]
  let F : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun n u ↦
    (Real.log (absPseudoSupportFun (convexification C η (f (tseq (n + N)))) u.1) -
      Real.log (absPseudoSupportFun K₀ u.1)) / tseq (n + N)
  have hslope_eq : (fun n ↦ slope (fun t ↦ ∫ u in omegaDualCone C,
      Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) ∂lam) 0 (tseq (n + N))) =
      fun n ↦ ∫ u in omegaDualCone C, F n u ∂lam := by
    ext n; have hn := hN (n + N) (Nat.le_add_left N n)
    have hft_cont := continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log hn.2
    have hft_pos : ∀ v ∈ η, 0 < f (tseq (n + N)) v := fun v hv ↦ (hf_log _ hn.2 v hv).1
    have hint_t := (integrableOn_log_absPseudoSupportFun_convexification hsal lam ⟨v₀, hv₀⟩
      hη_cpt hη_sub hft_cont hft_pos).mono_set subset_closure
    have hint_0 := (integrableOn_log_absPseudoSupportFun_convexification hsal lam ⟨v₀, hv₀⟩
      hη_cpt hη_sub hf₀_cont hf₀_pos).mono_set subset_closure
    rw [slope_def_field, sub_zero, heq0, ← integral_sub hint_t hint_0, div_eq_inv_mul,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp [F]; ring)
  dsimp only [Function.comp_def]; rw [hslope_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ (integrable_const M) ?_ ?_
  · intro n; have hn := hN (n + N) (Nat.le_add_left N n)
    have hft_cont := continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log hn.2
    have hft_pos : ∀ v ∈ η, 0 < f (tseq (n + N)) v := fun v hv ↦ (hf_log _ hn.2 v hv).1
    obtain ⟨mt, _, hmt, _, hmt_le⟩ :=
      exists_pos_le_absPseudoSupportFun_convexification hsal ⟨v₀, hv₀⟩
        hη_cpt hη_sub hft_cont hft_pos
    obtain ⟨m₀, _, hm₀, _, hm₀_le⟩ :=
      exists_pos_le_absPseudoSupportFun_convexification hsal ⟨v₀, hv₀⟩
        hη_cpt hη_sub hf₀_cont hf₀_pos
    have hct : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦
        Real.log (absPseudoSupportFun (convexification C η (f (tseq (n + N)))) u.1))
        (omegaDualCone C) :=
      ((continuousOn_absPseudoSupportFun_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hft_cont
        hft_pos).mono subset_closure).log fun u hu ↦
          (lt_of_lt_of_le hmt (hmt_le u (subset_closure hu)).1).ne'
    have hc0 : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦
        Real.log (absPseudoSupportFun K₀ u.1)) (omegaDualCone C) :=
      ((continuousOn_absPseudoSupportFun_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont
        hf₀_pos).mono subset_closure).log fun u hu ↦
          (lt_of_lt_of_le hm₀ (hm₀_le u (subset_closure hu)).1).ne'
    exact ((hct.sub hc0).div_const _).aestronglyMeasurable (isOpen_omegaDualCone C).measurableSet
  · intro n; have hn := hN (n + N) (Nat.le_add_left N n)
    refine (ae_restrict_mem (isOpen_omegaDualCone C).measurableSet).mono fun u hu ↦ ?_
    have hbd := abs_log_absPseudoSupportFun_convexification_sub_le hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
      hf₀_cont hf₀_pos hg_cont hf_log hn.2 (subset_closure hu)
    rw [Real.norm_eq_abs, abs_div]
    calc |Real.log (absPseudoSupportFun (convexification C η (f (tseq (n + N)))) u.1) -
            Real.log (absPseudoSupportFun K₀ u.1)| / |tseq (n + N)|
        ≤ (M * |tseq (n + N)|) / |tseq (n + N)| := div_le_div_of_nonneg_right hbd (abs_nonneg _)
      _ = M := by field_simp [abs_ne_zero.mpr hn.1]
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_tendsto_log_absPseudoSupportFun_convexification_of_isGaussDualMeasure
      hdim hsal hlam ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos hg_cont hδ hf_log] with u hu
    exact hu.comp (htseq.comp (tendsto_add_atTop_nat N))

private lemma pseudoRadialFun_continuousOn_and_pos {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)} (hη_sub : η ⊆ omegaCone C) :
    ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1) η ∧
      ∀ v ∈ η, 0 < pseudoRadialFun K v.1 :=
  ⟨(continuousOn_pseudoRadialFun_omegaCone hK).mono hη_sub, fun _ hv ↦
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK (hη_sub hv))).1⟩

/-- **Lemma 4.4 (`\ref{L4.4}`, `\eqref{4.6}`)** (set-integral form over `omegaDualCone C`):
for `IsCPseudoCone C K` and `log (f t v) = log (pseudoRadialFun K v.1) + t * g v` on `[-δ, δ] × η`,
`t ↦ ∫ u in omegaDualCone C, Real.log (absPseudoSupportFun ⟨f t⟩ u.1) ∂lam` has derivative
`∫ v in η, g v ∂(gaussImageMeasure C lam ⟨f 0⟩)` at `0`. -/
theorem hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification_of_isCPseudoCone
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (pseudoRadialFun K v.1) + t * g v) :
    HasDerivAt (fun t ↦ ∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) ∂lam)
      (∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η (f 0)))) 0 := by
  obtain ⟨hf₀_cont, hf₀_pos⟩ := pseudoRadialFun_continuousOn_and_pos hK hη_sub
  rw [convexification_congr_on fun v hv ↦ apply_zero_of_log_pert hf₀_pos hδ hf_log hv]
  exact hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification hdim hsal hlam
    hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos hg_cont hδ hf_log

/-- **Lemma 4.4 (`\ref{L4.4}`, `\eqref{4.6}`, full-sphere integral form)**:
same first variation written as an integral over `Metric.sphere (0 : E) 1` wrt `lam`. -/
theorem hasDerivAt_integral_log_absPseudoSupportFun_convexification_of_isCPseudoCone
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (pseudoRadialFun K v.1) + t * g v) :
    HasDerivAt (fun t ↦ ∫ u, Real.log (absPseudoSupportFun (convexification C η (f t)) u.1) ∂lam)
      (∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η (f 0)))) 0 := by
  obtain ⟨v₀, hv₀⟩ := hη_ne
  have hlam_dual : lam.restrict (omegaDualCone C) = lam :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (hlam.measure_compl_omegaDualCone hdim hsal ⟨v₀.1, hη_sub hv₀⟩))
  simpa only [hlam_dual] using
    hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification_of_isCPseudoCone
      hdim hsal hlam hK ⟨v₀, hv₀⟩ hη_cpt hη_sub hg_cont hδ hf_log

/-- **Lemma 4.4 (`\ref{L4.4}`, `\eqref{4.5}`)**: set-integral form over `omegaDualCone C` for
the radial function of `copolar (convexification C η (f t))`. -/
theorem hasDerivAt_setIntegral_log_pseudoRadialFun_copolar_convexification
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (pseudoRadialFun K v.1) + t * g v) :
    HasDerivAt (fun t ↦ ∫ u in omegaDualCone C,
        Real.log (pseudoRadialFun (copolar (convexification C η (f t))) u.1) ∂lam)
      (-∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η (f 0)))) 0 := by
  have hderiv := (hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification_of_isCPseudoCone
    hdim hsal hlam hK hη_ne hη_cpt hη_sub hg_cont hδ hf_log).neg
  obtain ⟨hf₀_cont, hf₀_pos⟩ := pseudoRadialFun_continuousOn_and_pos hK hη_sub
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  have hKt := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub
    (continuousOn_of_log_pert hf₀_cont hf₀_pos hg_cont hf_log ht)
    fun v hv ↦ (hf_log t ht v hv).1
  rw [Pi.neg_apply, ← integral_neg]
  refine setIntegral_congr_fun (isOpen_omegaDualCone C).measurableSet fun u hu ↦ ?_
  rw [pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hKt hu, Real.log_inv]

/-- **Lemma 4.4 (`\ref{L4.4}`, `\eqref{4.5}`, full-sphere integral form)**. -/
theorem hasDerivAt_integral_log_pseudoRadialFun_copolar_convexification
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (pseudoRadialFun K v.1) + t * g v) :
    HasDerivAt
      (fun t ↦ ∫ u, Real.log (pseudoRadialFun (copolar (convexification C η (f t))) u.1) ∂lam)
      (-∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η (f 0)))) 0 := by
  obtain ⟨v₀, hv₀⟩ := hη_ne
  have hlam_dual : lam.restrict (omegaDualCone C) = lam :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (hlam.measure_compl_omegaDualCone hdim hsal ⟨v₀.1, hη_sub hv₀⟩))
  simpa only [hlam_dual] using
    hasDerivAt_setIntegral_log_pseudoRadialFun_copolar_convexification
      hdim hsal hlam hK ⟨v₀, hv₀⟩ hη_cpt hη_sub hg_cont hδ hf_log

/-- **Definition 4.1 (`\ref{D4.1}`)**: the **Wulff log functional** $\Phi_{\mu,\lambda,\eta}(f)$
for a finite Borel measure `mu` on `η`, an admissible dual measure `lam` on `Ω_{C°}`, and a
positive continuous function `f` on `η`. -/
noncomputable def wulffLogFunctional [MeasurableSpace E] (C : ProperCone ℝ E)
    (mu lam : Measure (Metric.sphere (0 : E) 1)) (η : Set (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) : ℝ :=
  (mu.real η)⁻¹ * ∫ v in η, Real.log (f v) ∂mu -
    (lam.real (omegaDualCone C))⁻¹ *
      ∫ u in omegaDualCone C, Real.log (absPseudoSupportFun (convexification C η f) u.1) ∂lam

/-- Definitional unfolding of `wulffLogFunctional`. -/
theorem wulffLogFunctional_def [MeasurableSpace E] (C : ProperCone ℝ E)
    (mu lam : Measure (Metric.sphere (0 : E) 1)) (η : Set (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    wulffLogFunctional C mu lam η f =
      (mu.real η)⁻¹ * ∫ v in η, Real.log (f v) ∂mu -
        (lam.real (omegaDualCone C))⁻¹ *
          ∫ u in omegaDualCone C,
            Real.log (absPseudoSupportFun (convexification C η f) u.1) ∂lam := by
  rfl

/-- Positive homogeneity of degree zero for `wulffLogFunctional`:
$\Phi_{\mu,\lambda,\eta}(a f) = \Phi_{\mu,\lambda,\eta}(f)$ for every $a > 0$. -/
theorem wulffLogFunctional_smul_pos [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {mu lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu] [IsFiniteMeasure lam]
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) (hmu_pos : 0 < mu η) (hlam_pos : 0 < lam (omegaDualCone C))
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η) (hf_pos : ∀ v ∈ η, 0 < f v)
    {a : ℝ} (ha : 0 < a) :
    wulffLogFunctional C mu lam η (a • f) = wulffLogFunctional C mu lam η f := by
  have hmu_real : 0 < mu.real η := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hmu_pos.ne' (measure_ne_top mu η)
  have hlam_real : 0 < lam.real (omegaDualCone C) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hlam_pos.ne' (measure_ne_top lam (omegaDualCone C))
  have hint_f := integrableOn_log_of_continuousOn_pos (mu := mu) hη_cpt hf_cont hf_pos
  have hterm1 : (mu.real η)⁻¹ * ∫ v in η, Real.log ((a • f) v) ∂mu =
      Real.log a + (mu.real η)⁻¹ * ∫ v in η, Real.log (f v) ∂mu := by
    have heq : ∫ v in η, Real.log ((a • f) v) ∂mu =
        ∫ v in η, (Real.log a + Real.log (f v)) ∂mu :=
      setIntegral_congr_fun hη_cpt.isClosed.measurableSet fun v hv ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Real.log_mul ha.ne' (hf_pos v hv).ne']
    rw [heq, integral_add (integrableOn_const (hs := measure_ne_top mu η)) hint_f,
      setIntegral_const, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmu_real.ne', one_mul]
  have hint_h := (integrableOn_log_absPseudoSupportFun_convexification hsal lam hη_ne hη_cpt hη_sub
    hf_cont hf_pos).mono_set subset_closure
  have hK := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
  have hterm2 : (lam.real (omegaDualCone C))⁻¹ * ∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η (a • f)) u.1) ∂lam =
      Real.log a + (lam.real (omegaDualCone C))⁻¹ * ∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η f) u.1) ∂lam := by
    have heq : ∫ u in omegaDualCone C,
          Real.log (absPseudoSupportFun (convexification C η (a • f)) u.1) ∂lam =
        ∫ u in omegaDualCone C,
          (Real.log a + Real.log (absPseudoSupportFun (convexification C η f) u.1)) ∂lam :=
      setIntegral_congr_fun (isOpen_omegaDualCone C).measurableSet fun u hu ↦ by
        rw [convexification_smul_pos C η f ha, absPseudoSupportFun_set_smul _ ha u.1,
          Real.log_mul ha.ne' (absPseudoSupportFun_pos hK hu).ne']
    rw [heq, integral_add (integrableOn_const (hs := measure_ne_top lam (omegaDualCone C))) hint_h,
      setIntegral_const, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hlam_real.ne', one_mul]
  rw [wulffLogFunctional_def, wulffLogFunctional_def, hterm1, hterm2]; ring

/-- Nonnegativity of `wulffLogFunctional`: `0 ≤ wulffLogFunctional C mu lam η f`. -/
theorem wulffLogFunctional_nonneg [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {mu lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu] [IsFiniteMeasure lam]
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) (hmu_pos : 0 < mu η) (hlam_pos : 0 < lam (omegaDualCone C))
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η) (hf_pos : ∀ v ∈ η, 0 < f v) :
    0 ≤ wulffLogFunctional C mu lam η f := by
  have hmu_real : 0 < mu.real η := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hmu_pos.ne' (measure_ne_top mu η)
  have hlam_real : 0 < lam.real (omegaDualCone C) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hlam_pos.ne' (measure_ne_top lam (omegaDualCone C))
  obtain ⟨v_min, hv_min, hf_min⟩ := hη_cpt.exists_isMinOn hη_ne hf_cont
  have hf_min_pos : 0 < f v_min := hf_pos v_min hv_min
  have hint_f := integrableOn_log_of_continuousOn_pos (mu := mu) hη_cpt hf_cont hf_pos
  have hle1 : Real.log (f v_min) ≤ (mu.real η)⁻¹ * ∫ v in η, Real.log (f v) ∂mu := by
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top mu η)) hint_f
      hη_cpt.isClosed.measurableSet fun v hv ↦ Real.log_le_log hf_min_pos (hf_min hv)
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact ((le_mul_inv_iff₀ hmu_real).mpr (by linarith)).trans_eq (mul_comm _ _)
  have hint_h := (integrableOn_log_absPseudoSupportFun_convexification hsal lam hη_ne hη_cpt hη_sub
    hf_cont hf_pos).mono_set subset_closure
  have hK := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
  have hle2 : (lam.real (omegaDualCone C))⁻¹ * ∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η f) u.1) ∂lam ≤ Real.log (f v_min) := by
    have hmono := setIntegral_mono_on hint_h
      (integrableOn_const (hs := measure_ne_top lam (omegaDualCone C)) :
        IntegrableOn (fun _ ↦ Real.log (f v_min)) (omegaDualCone C) lam)
      (isOpen_omegaDualCone C).measurableSet fun u hu ↦ by
        have hleast := isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub
          hf_cont hf_pos (subset_closure hu)
        have hcs : |⟪u.1, v_min.1⟫| ≤ 1 := by
          have h := abs_real_inner_le_norm u.1 v_min.1
          rwa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v_min, mul_one] at h
        exact Real.log_le_log (absPseudoSupportFun_pos hK hu)
          ((hleast.2 ⟨v_min, hv_min, rfl⟩).trans
            ((mul_le_mul_of_nonneg_right hcs hf_min_pos.le).trans_eq (one_mul _)))
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact (inv_mul_le_iff₀ hlam_real).mpr hmono
  rw [wulffLogFunctional_def]; linarith

/-- Continuity of `wulffLogFunctional` under uniform convergence on compact `η ⊆ omegaCone C`. -/
theorem tendsto_wulffLogFunctional_of_tendstoUniformlyOn [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {mu lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu] [IsFiniteMeasure lam]
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C)
    {fseq : ℕ → Metric.sphere (0 : E) 1 → ℝ} {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hfseq_cont : ∀ j, ContinuousOn (fseq j) η) (hfseq_pos : ∀ j, ∀ v ∈ η, 0 < fseq j v)
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ v ∈ η, 0 < f₀ v)
    (hunif : TendstoUniformlyOn fseq f₀ atTop η) :
    Tendsto (fun j ↦ wulffLogFunctional C mu lam η (fseq j)) atTop
      (𝓝 (wulffLogFunctional C mu lam η f₀)) := by
  obtain ⟨v_min, hv_min, hf₀_min⟩ := hη_cpt.exists_isMinOn hη_ne hf₀_cont
  obtain ⟨v_max, _, hf₀_max⟩ := hη_cpt.exists_isMaxOn hη_ne hf₀_cont
  set m₀ : ℝ := f₀ v_min; set M₀ : ℝ := f₀ v_max; have hm₀_pos : 0 < m₀ := hf₀_pos v_min hv_min
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (m₀ / 2) (half_pos hm₀_pos))
  set B₁ : ℝ := max |Real.log (m₀ / 2)| |Real.log (M₀ + m₀ / 2)|
  have hlim1 : Tendsto (fun j ↦ ∫ v in η, Real.log (fseq j v) ∂mu) atTop
      (𝓝 (∫ v in η, Real.log (f₀ v) ∂mu)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N₁]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₁)
      (fun n ↦ ((hfseq_cont (n + N₁)).log fun v hv ↦
        (hfseq_pos _ v hv).ne').aestronglyMeasurable hη_cpt.isClosed.measurableSet)
      (integrable_const B₁) ?_ ?_
    · intro n; refine (ae_restrict_mem hη_cpt.isClosed.measurableSet).mono fun v hv ↦ ?_
      have hd : |f₀ v - fseq (n + N₁) v| < m₀ / 2 := by
        simpa [Real.dist_eq] using hN₁ (n + N₁) (Nat.le_add_left N₁ n) v hv
      have hmin_v : m₀ ≤ f₀ v := hf₀_min hv; have hmax_v : f₀ v ≤ M₀ := hf₀_max hv
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs (Real.log_le_log (half_pos hm₀_pos) (by linarith [(abs_lt.mp hd).2]))
        (Real.log_le_log (hfseq_pos _ v hv) (by linarith [(abs_lt.mp hd).1]))
    · refine (ae_restrict_mem hη_cpt.isClosed.measurableSet).mono fun v hv ↦ ?_
      exact (Real.continuousAt_log (hf₀_pos v hv).ne').tendsto.comp
        ((hunif.tendsto_at hv).comp (tendsto_add_atTop_nat N₁))
  obtain ⟨m_h, M_h, hm_h, _, hmh_le⟩ :=
    exists_pos_le_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos
  set δ_h : ℝ := min (m_h / 2) 1; have hδ_h : 0 < δ_h := lt_min (half_pos hm_h) zero_lt_one
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) δ_h hδ_h)
  set B₂ : ℝ := max |Real.log (m_h / 2)| |Real.log (M_h + 1)|
  have hlim2 : Tendsto (fun j ↦ ∫ u in omegaDualCone C,
      Real.log (absPseudoSupportFun (convexification C η (fseq j)) u.1) ∂lam) atTop
      (𝓝 (∫ u in omegaDualCone C,
        Real.log (absPseudoSupportFun (convexification C η f₀) u.1) ∂lam)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N₂]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₂) ?_ (integrable_const B₂) ?_ ?_
    · intro n
      obtain ⟨mn, _, hmn, _, hmn_le⟩ := exists_pos_le_absPseudoSupportFun_convexification hsal
        hη_ne hη_cpt hη_sub (hfseq_cont (n + N₂)) (hfseq_pos (n + N₂))
      exact (((continuousOn_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub
        (hfseq_cont (n + N₂)) (hfseq_pos (n + N₂))).mono subset_closure).log fun u hu ↦
          (lt_of_lt_of_le hmn (hmn_le u (subset_closure hu)).1).ne').aestronglyMeasurable
        (isOpen_omegaDualCone C).measurableSet
    · intro n; refine (ae_restrict_mem (isOpen_omegaDualCone C).measurableSet).mono fun u hu ↦ ?_
      have hbd : ∀ v ∈ η, |fseq (n + N₂) v - f₀ v| ≤ δ_h := fun v hv ↦ by
        simpa [Real.dist_eq, abs_sub_comm] using (hN₂ (n + N₂) (Nat.le_add_left N₂ n) v hv).le
      have hsup_d := abs_absPseudoSupportFun_convexification_sub_le hsal hη_ne hη_cpt hη_sub
        (hfseq_cont (n + N₂)) (hfseq_pos (n + N₂)) hf₀_cont hf₀_pos hδ_h.le hbd
        (subset_closure hu)
      have hpos_n := absPseudoSupportFun_pos (isCPseudoCone_convexification hsal hη_ne hη_cpt
        hη_sub (hfseq_cont (n + N₂)) (hfseq_pos (n + N₂))) hu
      have hm0 := (hmh_le u (subset_closure hu)).1; have hM0 := (hmh_le u (subset_closure hu)).2
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs
        (Real.log_le_log (half_pos hm_h)
          (by linarith [(abs_le.mp hsup_d).1, min_le_left (m_h / 2) (1 : ℝ)]))
        (Real.log_le_log hpos_n
          (by linarith [(abs_le.mp hsup_d).2, min_le_right (m_h / 2) (1 : ℝ)]))
    · refine (ae_restrict_mem (isOpen_omegaDualCone C).measurableSet).mono fun u hu ↦ ?_
      have hpos₀ := absPseudoSupportFun_pos
        (isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos) hu
      have htend_abs : Tendsto (fun j ↦ absPseudoSupportFun (convexification C η (fseq j)) u.1)
          atTop (𝓝 (absPseudoSupportFun (convexification C η f₀) u.1)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨Nε, hNε⟩ := eventually_atTop.mp
          ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
        refine ⟨Nε, fun j hj ↦ ?_⟩; rw [Real.dist_eq]
        have hbd : ∀ v ∈ η, |fseq j v - f₀ v| ≤ ε / 2 := fun v hv ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using (hNε j hj v hv).le
        exact (abs_absPseudoSupportFun_convexification_sub_le hsal hη_ne hη_cpt hη_sub
          (hfseq_cont j) (hfseq_pos j) hf₀_cont hf₀_pos (half_pos hε).le hbd
          (subset_closure hu)).trans_lt (half_lt_self hε)
      exact (Real.continuousAt_log hpos₀.ne').tendsto.comp
        (htend_abs.comp (tendsto_add_atTop_nat N₂))
  simpa only [wulffLogFunctional_def] using
    (tendsto_const_nhds.mul hlim1).sub (tendsto_const_nhds.mul hlim2)

/-- General first-variation formula (**Lemma 4.6 (`\ref{L4.6}`)**) for positive continuous `f₀`. -/
theorem hasDerivAt_wulffLogFunctional_of_continuousOn [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {mu lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu]
    (hlam : IsGaussDualMeasure C lam) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C)
    {f₀ g : Metric.sphere (0 : E) 1 → ℝ} (hf₀_cont : ContinuousOn f₀ η)
    (hf₀_pos : ∀ v ∈ η, 0 < f₀ v) (hg_cont : ContinuousOn g η) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v) :
    HasDerivAt (fun t ↦ wulffLogFunctional C mu lam η (f t))
      ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu -
        (lam.real (omegaDualCone C))⁻¹ *
          ∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η f₀))) 0 := by
  have := hlam.isFiniteMeasure
  have hint_f₀ := integrableOn_log_of_continuousOn_pos (mu := mu) hη_cpt hf₀_cont hf₀_pos
  have hint_g : IntegrableOn g η mu := hg_cont.integrableOn_compact hη_cpt
  have hderiv1 : HasDerivAt (fun t ↦ (mu.real η)⁻¹ * ∫ v in η, Real.log (f t v) ∂mu)
      ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu) 0 := by
    have haff : HasDerivAt (fun t ↦ (mu.real η)⁻¹ * ∫ v in η, Real.log (f₀ v) ∂mu +
        t * ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu)) ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu)).const_add
        ((mu.real η)⁻¹ * ∫ v in η, Real.log (f₀ v) ∂mu)
    refine haff.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have heq : ∫ v in η, Real.log (f t v) ∂mu = ∫ v in η, (Real.log (f₀ v) + t * g v) ∂mu :=
      setIntegral_congr_fun hη_cpt.isClosed.measurableSet fun v hv ↦ (hf_log t ht v hv).2
    rw [heq, integral_add hint_f₀ (hint_g.const_mul t), integral_const_mul]; ring
  have hderiv2 := (hasDerivAt_setIntegral_log_absPseudoSupportFun_convexification hdim hsal hlam
    hη_ne hη_cpt hη_sub hf₀_cont hf₀_pos hg_cont hδ hf_log).const_mul
    (lam.real (omegaDualCone C))⁻¹
  exact hderiv1.fun_sub hderiv2

/-- **Lemma 4.6 (`\ref{L4.6}`)**: first-variation formula for `wulffLogFunctional` along
`log (f t v) = log (pseudoRadialFun K v.1) + t * g v` on `[-δ, δ] × η`. -/
theorem hasDerivAt_wulffLogFunctional [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {mu lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu]
    (hlam : IsGaussDualMeasure C lam) {K : Set E} (hK : IsCPseudoCone C K)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g η)
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hf_log : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (pseudoRadialFun K v.1) + t * g v) :
    HasDerivAt (fun t ↦ wulffLogFunctional C mu lam η (f t))
      ((mu.real η)⁻¹ * ∫ v in η, g v ∂mu -
        (lam.real (omegaDualCone C))⁻¹ *
          ∫ v in η, g v ∂(gaussImageMeasure C lam (convexification C η (f 0)))) 0 := by
  obtain ⟨hf₀_cont, hf₀_pos⟩ := pseudoRadialFun_continuousOn_and_pos hK hη_sub
  rw [convexification_congr_on fun v hv ↦ apply_zero_of_log_pert hf₀_pos hδ hf_log hv]
  exact hasDerivAt_wulffLogFunctional_of_continuousOn hdim hsal hlam hη_ne hη_cpt hη_sub
    hf₀_cont hf₀_pos hg_cont hδ hf_log

end FunctionalAndFirstVariation

end Papers.arxiv_2412_06005
