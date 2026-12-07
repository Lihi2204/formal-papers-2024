module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.PrototypesAndSolutions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Admissible $W^{1,\infty}$ Paths and Singular Kinetic Action Functional

Admissible $W^{1, \infty}$ ball $\mathcal{K}$, weak derivative `pathWeakDeriv`, oscillatory
estimate `\label{estvp}`, and singular kinetic functional $\Psi$ (properness, convexity, lower
semicontinuity) for Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v2` (`main.tex`, Section 3 and Section 4). All
declarations are proved under standard Lean axioms.

## Source correspondence

- Admissible ball $\mathcal{K}$ and kinetic functional $\Psi$ (`main.tex` lines 493–505):
  `IsAdmissiblePath`, `admissibleSet`, `pathWeakDeriv`, `isClosed_admissibleSet`,
  `psiFunctional`, `isProper_psiFunctional`, `convexOn_psiFunctional`,
  `lowerSemicontinuous_psiFunctional`; oscillatory estimate `\label{estvp}` (`main.tex` line 682):
  `oscPart_norm_le_of_mem_admissibleSet`.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Admissible $W^{1, \infty}$ Ball $\mathcal{K}$ and Weak Derivative -/

/-- Admissibility predicate $v \in \mathcal{K} := \{v \in W^{1, \infty}([0, T]; \mathbb{R}^N) :
\|v'\|_{L^\infty} \le a\}$. -/
def IsAdmissiblePath {N : ℕ} (T a : ℝ) (v : PathSpace T N) : Prop :=
  ∃ dv : ℝ → VecN N, IntervalIntegrable dv volume 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) ∧
    ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s

theorem isAdmissiblePath_def {N : ℕ} (T a : ℝ) (v : PathSpace T N) :
    IsAdmissiblePath T a v = (∃ dv : ℝ → VecN N, IntervalIntegrable dv volume 0 T ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) ∧
      ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s) := by
  unfold IsAdmissiblePath; rfl

/-- Admissible closed convex ball $\mathcal{K} \subseteq C([0, T]; \mathbb{R}^N)$. -/
def admissibleSet {N : ℕ} (T a : ℝ) : Set (PathSpace T N) := {v | IsAdmissiblePath T a v}

theorem admissibleSet_def {N : ℕ} (T a : ℝ) :
    admissibleSet (N := N) T a = {v : PathSpace T N | IsAdmissiblePath T a v} := by
  unfold admissibleSet; rfl

@[simp, grind =] theorem mem_admissibleSet_iff {N : ℕ} {T a : ℝ} {v : PathSpace T N} :
    v ∈ admissibleSet T a ↔ IsAdmissiblePath T a v := by unfold admissibleSet; exact Iff.rfl

/-- Canonical weak derivative $v'$ selected on `admissibleSet T a` (and $0$ outside). -/
noncomputable def pathWeakDeriv {N : ℕ} (T a : ℝ) (v : PathSpace T N) : ℝ → VecN N := by
  classical
  exact if hv : ∃ dv : ℝ → VecN N, IntervalIntegrable dv volume 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) ∧
    ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s
  then hv.choose else 0

theorem pathWeakDeriv_def {N : ℕ} (T a : ℝ) (v : PathSpace T N) :
    pathWeakDeriv T a v = @dite _ (∃ dv : ℝ → VecN N, IntervalIntegrable dv volume 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) ∧
        ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s)
        (Classical.propDecidable _) (fun hv ↦ hv.choose) (fun _ ↦ 0) := by
  unfold pathWeakDeriv; rfl

theorem intervalIntegrable_pathWeakDeriv {N : ℕ} (T a : ℝ) (v : PathSpace T N) :
    IntervalIntegrable (pathWeakDeriv T a v) volume 0 T := by
  classical
  rw [pathWeakDeriv_def]; split_ifs with hv
  · exact hv.choose_spec.1
  · exact intervalIntegrable_const

theorem norm_pathWeakDeriv_ae_le {N : ℕ} {T a : ℝ} (ha : 0 ≤ a) (v : PathSpace T N) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖pathWeakDeriv T a v t‖ ≤ a := by
  classical
  rw [pathWeakDeriv_def]; split_ifs with hv
  · exact hv.choose_spec.2.1
  · exact Filter.Eventually.of_forall fun _ ↦ by simpa using ha

theorem extIcc_sub_eq_integral_pathWeakDeriv {N : ℕ} {T a : ℝ} {v : PathSpace T N}
    (hv : v ∈ admissibleSet T a) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, pathWeakDeriv T a v s := by
  classical
  have hv' := isAdmissiblePath_def T a v ▸ mem_admissibleSet_iff.mp hv
  rw [pathWeakDeriv_def]; split_ifs; exact hv'.choose_spec.2.2 t ht
private lemma ae_hasDerivAt_integral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      t ∈ Set.Ioo 0 T ∧ HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t := by
  rcases eq_or_lt_of_le hT with rfl | _
  · simp
  · rw [ae_restrict_iff' measurableSet_Ioc]
    have hnotT : ∀ᵐ t ∂volume, t ∉ ({T} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simp [measure_singleton T])
    filter_upwards [hf.ae_hasDerivAt_integral, hnotT] with t hft ht_ne ht_mem
    exact ⟨⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩,
      hft (Set.uIcc_of_le hT ▸ ⟨ht_mem.1.le, ht_mem.2⟩) 0
        (Set.uIcc_of_le hT ▸ Set.left_mem_Icc.mpr hT)⟩
private lemma ae_eq_of_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (heq : ∀ t ∈ Set.Icc 0 T, (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..t, g s) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), f t = g t := by
  filter_upwards [ae_hasDerivAt_integral_Ioo hT hf, ae_hasDerivAt_integral_Ioo hT hg] with
    t ⟨ht, hft⟩ ⟨_, hgt⟩
  have hev : (fun x ↦ ∫ s in (0 : ℝ)..x, f s) =ᶠ[𝓝 t] fun x ↦ ∫ s in (0 : ℝ)..x, g s :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun x hx ↦ heq x hx
  exact (hft.congr_of_eventuallyEq hev.symm).unique hgt

theorem pathWeakDeriv_ae_eq {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {v : PathSpace T N}
    {dv : ℝ → VecN N} (hdv_int : IntervalIntegrable dv volume 0 T)
    (hdv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a)
    (hdv_ftc : ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), pathWeakDeriv T a v t = dv t := by
  have hv : v ∈ admissibleSet T a := mem_admissibleSet_iff.mpr ⟨dv, hdv_int, hdv_ae, hdv_ftc⟩
  exact ae_eq_of_integral_eq hT (intervalIntegrable_pathWeakDeriv T a v) hdv_int fun t ht ↦ by
    rw [← extIcc_sub_eq_integral_pathWeakDeriv hv ht, hdv_ftc t ht]

theorem zero_mem_admissibleSet {N : ℕ} {T a : ℝ} (ha : 0 ≤ a) :
    (0 : PathSpace T N) ∈ admissibleSet T a :=
  mem_admissibleSet_iff.mpr ⟨fun _ ↦ 0, intervalIntegrable_const,
    Filter.Eventually.of_forall fun _ ↦ by simpa using ha, fun _ _ ↦ by simp⟩
private lemma convex_comb_admissible_witness {N : ℕ} {T a : ℝ}
    {u v : PathSpace T N} {du dv : ℝ → VecN N}
    (hdu_int : IntervalIntegrable du volume 0 T) (hdv_int : IntervalIntegrable dv volume 0 T)
    (hdu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖du t‖ ≤ a)
    (hdv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a)
    (hdu_ftc : ∀ t ∈ Set.Icc 0 T, extIcc T u t - extIcc T u 0 = ∫ s in (0 : ℝ)..t, du s)
    (hdv_ftc : ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    let dw : ℝ → VecN N := fun t ↦ α • du t + β • dv t
    IntervalIntegrable dw volume 0 T ∧ (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dw t‖ ≤ a) ∧
      (∀ t ∈ Set.Icc 0 T,
        extIcc T (α • u + β • v) t - extIcc T (α • u + β • v) 0 = ∫ s in (0 : ℝ)..t, dw s) := by
  refine ⟨(hdu_int.smul α).add (hdv_int.smul β), ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hdu_ae, hdv_ae] with t h1 h2
    calc ‖α • du t + β • dv t‖ ≤ α * ‖du t‖ + β * ‖dv t‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
      _ ≤ α * a + β * a :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
      _ = a := by rw [← add_mul, hαβ, one_mul]
  · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
      exact Set.Icc_subset_Icc_right ht.2
    rw [intervalIntegral.integral_add (f := fun r ↦ α • du r) (g := fun r ↦ β • dv r)
      ((hdu_int.mono_set hsub).smul α) ((hdv_int.mono_set hsub).smul β),
      intervalIntegral.integral_smul, intervalIntegral.integral_smul, ← hdu_ftc t ht,
      ← hdv_ftc t ht]
    simp only [extIcc_add, extIcc_smul]; match_scalars <;> ring

theorem convex_admissibleSet {N : ℕ} (T a : ℝ) : Convex ℝ (admissibleSet (N := N) T a) := by
  intro u hu v hv α β hα hβ hαβ
  obtain ⟨du, hdu_int, hdu_ae, hdu_ftc⟩ := mem_admissibleSet_iff.mp hu
  obtain ⟨dv, hdv_int, hdv_ae, hdv_ftc⟩ := mem_admissibleSet_iff.mp hv
  obtain ⟨h1, h2, h3⟩ :=
    convex_comb_admissible_witness hdu_int hdv_int hdu_ae hdv_ae hdu_ftc hdv_ftc hα hβ hαβ
  exact mem_admissibleSet_iff.mpr ⟨_, h1, h2, h3⟩

theorem IsC1Path.mem_admissibleSet {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {u : PathSpace T N}
    (hu : IsC1Path T u) (hderiv : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ ≤ a) :
    u ∈ admissibleSet T a := by
  refine mem_admissibleSet_iff.mpr ⟨pathDeriv T u, hu.2.intervalIntegrable_of_Icc hT,
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ hderiv t ⟨ht.1.le, ht.2⟩), fun t ht ↦ ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (continuous_extIcc hT u).continuousOn
    (fun s hs ↦ hu.hasDerivAt_of_mem_Ioo ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hu.2.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm

theorem norm_sub_le_of_mem_admissibleSet {N : ℕ} {T a : ℝ} {v : PathSpace T N}
    (hv : v ∈ admissibleSet T a) {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T v t - extIcc T v s‖ ≤ a * |t - s| := by
  obtain ⟨dv, hdv_int, hdv_ae, hdv_ftc⟩ := mem_admissibleSet_iff.mp hv
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hsub0s : Set.uIcc 0 s ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hs.2
  have hsubst : Set.uIcc s t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc hs ht
  have heq_int : extIcc T v t - extIcc T v s = ∫ r in s..t, dv r := by
    have hdiff : extIcc T v t - extIcc T v s =
        (extIcc T v t - extIcc T v 0) - (extIcc T v s - extIcc T v 0) := by abel
    rw [hdiff, hdv_ftc t ht, hdv_ftc s hs,
      ← intervalIntegral.integral_add_adjacent_intervals (hdv_int.mono_set hsub0s)
        (hdv_int.mono_set hsubst), add_sub_cancel_left]
  rw [heq_int]
  have huIoc : Set.uIoc s t ⊆ Set.Ioc 0 T := fun r hr ↦ by
    rcases Set.mem_uIoc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_le_of_lt hs.1 h1, h2.trans ht.2⟩
    · exact ⟨lt_of_le_of_lt ht.1 h1, h2.trans hs.2⟩
  rw [ae_restrict_iff' measurableSet_Ioc] at hdv_ae
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := a)
    (hdv_ae.mono fun r hr hmem ↦ hr (huIoc hmem))

theorem endpointTrace_mem_closedStrip_of_mem_admissibleSet {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {v : PathSpace T N} (hv : v ∈ admissibleSet T a) :
    endpointTrace hT v ∈ closedStrip N (T * a) := by
  rw [mem_closedStrip_iff, fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, norm_sub_rev]
  have h := norm_sub_le_of_mem_admissibleSet hv (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  rwa [extIcc_of_mem hT v (Set.right_mem_Icc.mpr hT),
    extIcc_of_mem hT v (Set.left_mem_Icc.mpr hT), sub_zero, abs_of_nonneg hT, mul_comm] at h
private lemma nonneg_of_mem_admissibleSet {N : ℕ} {T a : ℝ} (hT : 0 < T) {v : PathSpace T N}
    (hv : v ∈ admissibleSet T a) : 0 ≤ a := by
  obtain ⟨dv, _, hdv_ae, _⟩ := mem_admissibleSet_iff.mp hv
  have hne : (volume.restrict (Set.Ioc 0 T)) ≠ 0 := by
    simp [Measure.restrict_eq_zero, not_le.mpr hT]
  have : (ae (volume.restrict (Set.Ioc 0 T))).NeBot := MeasureTheory.ae_neBot.mpr hne
  obtain ⟨t, ht⟩ := hdv_ae.exists; exact (norm_nonneg (dv t)).trans ht

/-- Oscillatory uniform estimate (`\label{estvp}`): $\|\tilde{v}(t)\| \le T \sqrt{N} a$ for all
$v \in \mathcal{K}$ and $t \in [0, T]$ ($T > 0$). -/
theorem oscPart_norm_le_of_mem_admissibleSet {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {v : PathSpace T N} (hv : v ∈ admissibleSet T a) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T (oscPart T v) t‖ ≤ T * Real.sqrt N * a := by
  have ha : 0 ≤ a := nonneg_of_mem_admissibleSet hT hv
  obtain ⟨dv, hdv_int, hdv_ae, hdv_ftc⟩ := mem_admissibleSet_iff.mp hv
  have hosc_adm : oscPart T v ∈ admissibleSet T a :=
    mem_admissibleSet_iff.mpr ⟨dv, hdv_int, hdv_ae, fun s hs ↦ by
      have h0 : extIcc T (oscPart T v) s - extIcc T (oscPart T v) 0 =
          extIcc T v s - extIcc T v 0 := by
        simp only [oscPart_def, extIcc_sub, extIcc_const hT.le]; abel
      rw [h0, hdv_ftc s hs]⟩
  have hcoord : ∀ i : Fin N, |(extIcc T (oscPart T v) t).ofLp i| ≤ a * T := fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ (extIcc T (oscPart T v) s).ofLp i
    have hg_cont : Continuous g :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp (continuous_extIcc hT.le _)
    have hg_int : (∫ s in (0 : ℝ)..T, g s) = 0 := by
      let proj : VecN N →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcomm := proj.intervalIntegral_comp_comm (μ := volume)
        ((continuous_extIcc hT.le (oscPart T v)).intervalIntegrable 0 T)
      have hmean := meanVal_oscPart hT v; rw [meanVal_def, smul_eq_zero] at hmean
      rcases hmean with hT0 | hint0
      · exact False.elim (inv_ne_zero hT.ne' hT0)
      · have h0 : proj (∫ s in (0 : ℝ)..T, extIcc T (oscPart T v) s) = 0 := by rw [hint0, map_zero]
        simpa [g, proj] using hcomm.trans h0
    have hex_zero : ∃ ξ ∈ Set.Icc 0 T, g ξ = 0 := by
      by_cases hpos : ∀ s ∈ Set.Icc 0 T, 0 < g s
      · obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
          hg_cont.continuousOn
        have hint_ge : T * g s₀ ≤ ∫ s in (0 : ℝ)..T, g s := by
          simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hT.le
            (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable 0 T) hmin
        linarith [mul_pos hT (hpos s₀ hs₀)]
      · push Not at hpos; obtain ⟨s₁, hs₁, hle1⟩ := hpos
        by_cases hneg : ∀ s ∈ Set.Icc 0 T, g s < 0
        · obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le)
            hg_cont.continuousOn
          have hint_le : (∫ s in (0 : ℝ)..T, g s) ≤ T * g s₀ := by
            simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hT.le
              (hg_cont.intervalIntegrable 0 T) (intervalIntegrable_const (μ := volume)) hmax
          linarith [mul_neg_of_pos_of_neg hT (hneg s₀ hs₀)]
        · push Not at hneg; obtain ⟨s₂, hs₂, hge2⟩ := hneg
          obtain ⟨ξ, hξ_u, hξ_eq⟩ := intermediate_value_uIcc hg_cont.continuousOn
            (Set.Icc_subset_uIcc ⟨hle1, hge2⟩)
          exact ⟨ξ, Set.uIcc_subset_Icc hs₁ hs₂ hξ_u, hξ_eq⟩
    obtain ⟨ξ, hξ, hξ0⟩ := hex_zero
    have hdiff_eq : |(extIcc T (oscPart T v) t).ofLp i| =
        |(extIcc T (oscPart T v) t - extIcc T (oscPart T v) ξ).ofLp i| := by
      change |g t| = |g t - g ξ|; rw [hξ0, sub_zero]
    have habs_st : |t - ξ| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hξ.2], by linarith [ht.2, hξ.1]⟩
    calc |(extIcc T (oscPart T v) t).ofLp i|
        = |(extIcc T (oscPart T v) t - extIcc T (oscPart T v) ξ).ofLp i| := hdiff_eq
      _ ≤ ‖extIcc T (oscPart T v) t - extIcc T (oscPart T v) ξ‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (p := 2) (extIcc T (oscPart T v) t - extIcc T (oscPart T v) ξ) i
      _ ≤ a * |t - ξ| := norm_sub_le_of_mem_admissibleSet hosc_adm hξ ht
      _ ≤ a * T := mul_le_mul_of_nonneg_left habs_st ha
  have hsq : ‖extIcc T (oscPart T v) t‖ ^ 2 ≤ (T * Real.sqrt N * a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖(extIcc T (oscPart T v) t).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin N, (a * T) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq'
            (by linarith [abs_nonneg ((extIcc T (oscPart T v) t).ofLp i), hcoord i]) (hcoord i)
      _ = (Real.sqrt N) ^ 2 * (a * T) ^ 2 := by simp [Real.sq_sqrt (Nat.cast_nonneg N)]
      _ = (T * Real.sqrt N * a) ^ 2 := by ring
  nlinarith [norm_nonneg (extIcc T (oscPart T v) t), show 0 ≤ T * Real.sqrt N * a by positivity]
private lemma mem_admissibleSet_of_lipschitzOn_Icc {N : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    {v : PathSpace T N}
    (hlip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖extIcc T v t - extIcc T v s‖ ≤ a * |t - s|) :
    v ∈ admissibleSet T a := by
  let K : ℝ≥0 := Real.toNNReal a; have hK_coe : (K : ℝ) = a := Real.coe_toNNReal a ha
  have hlip_all : LipschitzWith K (extIcc T v) := by
    refine LipschitzWith.of_dist_le' fun s t ↦ ?_; rw [dist_eq_norm, Real.dist_eq]
    have hproj_one : ∀ x y : ℝ,
        (Set.projIcc 0 T hT.le x : ℝ) - (Set.projIcc 0 T hT.le y : ℝ) ≤ |x - y| := fun x y ↦ by
      have hy0 := (Set.projIcc 0 T hT.le y).2.1; have hxT := (Set.projIcc 0 T hT.le x).2.2
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [Set.projIcc_of_le_left hT.le hx0]; dsimp only; linarith [abs_nonneg (x - y)]
      · rcases le_or_gt y T with hyT | hyT
        · have hx_le : (Set.projIcc 0 T hT.le x : ℝ) ≤ x := by
            rcases le_or_gt x T with h | h
            · rw [Set.projIcc_of_mem hT.le ⟨hx0.le, h⟩]
            · rw [Set.projIcc_of_right_le hT.le h.le]; exact h.le
          have hy_ge : y ≤ (Set.projIcc 0 T hT.le y : ℝ) := by
            rcases le_or_gt y 0 with h | h
            · rw [Set.projIcc_of_le_left hT.le h]; exact h
            · rw [Set.projIcc_of_mem hT.le ⟨h.le, hyT⟩]
          cases abs_cases (x - y) <;> linarith
        · rw [Set.projIcc_of_right_le hT.le hyT.le]; dsimp only; linarith [abs_nonneg (x - y)]
    have heq_s : extIcc T v s = extIcc T v (Set.projIcc 0 T hT.le s : ℝ) := by
      simp [extIcc_def, hT.le]
    have heq_t : extIcc T v t = extIcc T v (Set.projIcc 0 T hT.le t : ℝ) := by
      simp [extIcc_def, hT.le]
    rw [heq_s, heq_t]
    exact (hlip _ (Set.projIcc 0 T hT.le t).2 _ (Set.projIcc 0 T hT.le s).2).trans
      (mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨hproj_one s t, by rw [abs_sub_comm]; exact hproj_one t s⟩) ha)
  have hac : AbsolutelyContinuousOnInterval (extIcc T v) 0 T :=
    (hlip_all.lipschitzOnWith (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
  refine mem_admissibleSet_iff.mpr ⟨deriv (extIcc T v),
    hac.intervalIntegrable_deriv_of_finiteDimensional, ?_, fun t ht ↦
      ((hlip_all.lipschitzOnWith (s := Set.uIcc 0 t)).absolutelyContinuousOnInterval
        ).integral_deriv_eq_sub_of_finiteDimensional.symm⟩
  rw [ae_restrict_iff' measurableSet_Ioc]; refine Filter.Eventually.of_forall fun t _ ↦ ?_
  by_cases hdiff : DifferentiableAt ℝ (extIcc T v) t
  · let seq : ℕ → ℝ := fun n ↦ t + 1 / ((n : ℝ) + 1)
    have hlim0 : Tendsto seq atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim0; have hseq : Tendsto seq atTop (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
      ⟨hlim0, Filter.Eventually.of_forall fun n ↦ ne_of_gt (lt_add_of_pos_right t (by positivity))⟩
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hseq).norm
      (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp [Function.comp]; rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    have hpos_st : 0 < seq n - t := by dsimp [seq]; ring_nf; positivity
    rw [abs_of_pos hpos_st]
    calc (seq n - t)⁻¹ * ‖extIcc T v (seq n) - extIcc T v t‖
        ≤ (seq n - t)⁻¹ * (a * |seq n - t|) := mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm, hK_coe] using hlip_all.dist_le_mul (seq n) t)
          (inv_nonneg.mpr hpos_st.le)
      _ = a := by rw [abs_of_pos hpos_st]; field_simp [hpos_st.ne']
  · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; exact ha

theorem isClosed_admissibleSet {N : ℕ} (T a : ℝ) : IsClosed (admissibleSet (N := N) T a) := by
  rcases lt_trichotomy T 0 with hT_neg | rfl | hT_pos
  · refine IsSeqClosed.isClosed fun u v hu _ ↦ ?_
    have hv_eq : v = u 0 := by ext t; exact False.elim (not_le_of_gt hT_neg (t.2.1.trans t.2.2))
    rw [hv_eq]; exact hu 0
  · have huniv : admissibleSet (N := N) (0 : ℝ) a = Set.univ := by
      ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_admissibleSet_iff.mpr
        ⟨fun _ ↦ 0, intervalIntegrable_const, by simp, fun t ht ↦ ?_⟩⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
    rw [huniv]; exact isClosed_univ
  · by_cases ha : a < 0
    · have hempty : admissibleSet (N := N) T a = ∅ := by
        ext v; exact ⟨fun hv ↦ False.elim (not_le_of_gt ha (nonneg_of_mem_admissibleSet hT_pos hv)),
          fun h ↦ False.elim h⟩
      rw [hempty]; exact isClosed_empty
    · push Not at ha
      refine IsSeqClosed.isClosed fun u v hu hlim ↦
        mem_admissibleSet_of_lipschitzOn_Icc hT_pos ha fun s hs t ht ↦ ?_
      have hs_t : Tendsto (fun n ↦ extIcc T (u n) s) atTop (𝓝 (extIcc T v s)) := by
        have h := (continuous_eval_const ⟨s, hs⟩).continuousAt.tendsto.comp hlim
        simpa [Function.comp_def, extIcc_of_mem hT_pos.le _ hs] using h
      have ht_t : Tendsto (fun n ↦ extIcc T (u n) t) atTop (𝓝 (extIcc T v t)) := by
        have h := (continuous_eval_const ⟨t, ht⟩).continuousAt.tendsto.comp hlim
        simpa [Function.comp_def, extIcc_of_mem hT_pos.le _ ht] using h
      exact le_of_tendsto (ht_t.sub hs_t).norm (Filter.Eventually.of_forall fun n ↦
        norm_sub_le_of_mem_admissibleSet (hu n) hs ht)

/-! ### 2. Singular Kinetic Functional $\Psi : C([0, T]; \mathbb{R}^N) \to (-\infty, +\infty]$ -/

/-- Singular kinetic action functional $\Psi(v) = \int_0^T [\Phi(v') - \Phi(0)]$ for $v \in
\mathcal{K}$ and $+\infty$ otherwise. -/
noncomputable def psiFunctional {N : ℕ} (T a : ℝ) (Φ : VecN N → ℝ) (v : PathSpace T N) : EReal := by
  classical
  exact if v ∈ admissibleSet T a then
    ((∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ 0) : ℝ) : EReal) else ⊤

theorem psiFunctional_def {N : ℕ} (T a : ℝ) (Φ : VecN N → ℝ) (v : PathSpace T N) :
    psiFunctional T a Φ v = @ite _ (v ∈ admissibleSet T a) (Classical.propDecidable _)
        ((∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ 0) : ℝ) : EReal) ⊤ := by
  unfold psiFunctional; rfl

theorem psiFunctional_of_mem {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {v : PathSpace T N}
    (hv : v ∈ admissibleSet T a) : psiFunctional T a Φ v =
      ((∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ 0) : ℝ) : EReal) := by
  classical
  rw [psiFunctional_def]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)

theorem psiFunctional_of_not_mem {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {v : PathSpace T N}
    (hv : v ∉ admissibleSet T a) : psiFunctional T a Φ v = ⊤ := by
  classical
  rw [psiFunctional_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hv h)

@[simp] theorem psiFunctional_ne_bot {N : ℕ} (T a : ℝ) (Φ : VecN N → ℝ) (v : PathSpace T N) :
    psiFunctional T a Φ v ≠ ⊥ := by rw [psiFunctional_def]; split_ifs <;> simp

@[simp] theorem effectiveDomain_psiFunctional {N : ℕ} (T a : ℝ) (Φ : VecN N → ℝ) :
    {v : PathSpace T N | psiFunctional T a Φ v ≠ ⊤} = admissibleSet T a := by
  ext v; simp only [Set.mem_ofPred_eq, psiFunctional_def]; split_ifs with hv <;> simp [hv]

theorem psiFunctional_eq_of_mem {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {Φ : VecN N → ℝ}
    {v : PathSpace T N} {dv : ℝ → VecN N} (hdv_int : IntervalIntegrable dv volume 0 T)
    (hdv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a)
    (hdv_ftc : ∀ t ∈ Set.Icc 0 T, extIcc T v t - extIcc T v 0 = ∫ s in (0 : ℝ)..t, dv s) :
    psiFunctional T a Φ v = ((∫ t in (0 : ℝ)..T, (Φ (dv t) - Φ 0) : ℝ) : EReal) := by
  rw [psiFunctional_of_mem (mem_admissibleSet_iff.mpr ⟨dv, hdv_int, hdv_ae, hdv_ftc⟩)]
  congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hT]
  have hae := pathWeakDeriv_ae_eq hT hdv_int hdv_ae hdv_ftc
  rw [ae_restrict_iff' measurableSet_Ioc] at hae
  filter_upwards [hae] with t ht ht_mem; rw [ht ht_mem]

@[simp] theorem psiFunctional_zero {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (Φ : VecN N → ℝ) : psiFunctional T a Φ 0 = 0 := by
  rw [psiFunctional_eq_of_mem hT (dv := fun _ ↦ 0) intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ ↦ by simpa using ha) (fun _ _ ↦ by simp)]; simp
private lemma exists_continuous_retract_closedBall {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∃ ρ : VecN N → VecN N,
      Continuous ρ ∧ (∀ y, ρ y ∈ Metric.closedBall 0 r) ∧ (∀ y, ‖y‖ ≤ r → ρ y = y) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp, fun y hy ↦ ?_⟩
    exact norm_eq_zero.mp (le_antisymm hy (norm_nonneg y)) ▸ rfl
  · refine ⟨fun y ↦ (r / max r ‖y‖) • y, ?_, ?_, ?_⟩
    · exact (continuous_const.div (continuous_const.max continuous_norm)
        fun y ↦ (lt_of_lt_of_le hr_pos (le_max_left _ _)).ne').smul continuous_id
    · intro y; have hm_pos : 0 < max r ‖y‖ := lt_of_lt_of_le hr_pos (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hm_pos.le)]
      calc (r / max r ‖y‖) * ‖y‖ ≤ (r / max r ‖y‖) * max r ‖y‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr_pos.le hm_pos.le)
        _ = r := div_mul_cancel₀ _ hm_pos.ne'
    · intro y hy; dsimp only; rw [max_eq_left hy, div_self hr_pos.ne', one_smul]
private lemma intervalIntegrable_potential_sub {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {Φ : VecN N → ℝ} (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    {dv : ℝ → VecN N} (hdv_int : IntervalIntegrable dv volume 0 T)
    (hdv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) :
    IntervalIntegrable (fun t ↦ Φ (dv t) - Φ 0) volume 0 T := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact IntervalIntegrable.refl
  · by_cases ha : a < 0
    · have hne : (volume.restrict (Set.Ioc 0 T)) ≠ 0 := by
        simp [Measure.restrict_eq_zero, not_le.mpr hT_pos]
      have : (ae (volume.restrict (Set.Ioc 0 T))).NeBot := MeasureTheory.ae_neBot.mpr hne
      obtain ⟨t, ht⟩ := hdv_ae.exists
      exact False.elim (not_le_of_gt ha ((norm_nonneg (dv t)).trans ht))
    · push Not at ha
      obtain ⟨ρ, hρ_cont, hρ_mem, hρ_id⟩ := exists_continuous_retract_closedBall (N := N) ha
      let g : VecN N → ℝ := fun y ↦ Φ (ρ y) - Φ 0
      have hg_cont : Continuous g := (hΦ_cont.comp_continuous hρ_cont hρ_mem).sub continuous_const
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : VecN N) a).exists_bound_of_continuousOn
        hg_cont.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hae_eq : (fun t ↦ Φ (dv t) - Φ 0) =ᵐ[volume.restrict (Set.Ioc 0 T)] (g ∘ dv) := by
        filter_upwards [hdv_ae] with t ht; dsimp [g]; rw [hρ_id (dv t) ht]
      refine (Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
        (hg_cont.comp_aestronglyMeasurable hdv_int.1.aestronglyMeasurable) ?_).congr hae_eq.symm
      filter_upwards [hdv_ae] with t ht
      exact hM (dv t) (by rwa [Metric.mem_closedBall, dist_zero_right])
private lemma intervalIntegral_mono_ae_Ioc {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), f t ≤ g t) :
    (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in (0 : ℝ)..T, g t := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact MeasureTheory.integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hg) hae

theorem psiFunctional_nonneg {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (v : PathSpace T N) :
    0 ≤ psiFunctional T a Φ v := by
  rw [psiFunctional_def]; split_ifs with hv
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hle := intervalIntegral_mono_ae_Ioc hT
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (intervalIntegrable_potential_sub hT hΦ.2.2.2.2.1 (intervalIntegrable_pathWeakDeriv T a v)
        (norm_pathWeakDeriv_ae_le hΦ.1.le v)) (by
          filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le v] with t ht
          have hmem : pathWeakDeriv T a v t ∈ Metric.closedBall 0 a := by
            rwa [Metric.mem_closedBall, dist_zero_right]
          linarith [phi_zero_le hΦ hmem])
    simpa using hle
  · exact le_top

theorem psiFunctional_bddBelow {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    {Φ : VecN N → ℝ} (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a)) :
    BddBelow (Set.range (psiFunctional T a Φ)) := by
  obtain ⟨x₀, _, hm⟩ := (isCompact_closedBall (0 : VecN N) a).exists_isMinOn
    ⟨(0 : VecN N), Metric.mem_closedBall_self ha⟩ hΦ_cont
  refine ⟨((T * (Φ x₀ - Φ 0) : ℝ) : EReal), ?_⟩; rintro _ ⟨v, rfl⟩
  rw [psiFunctional_def]; split_ifs with hv
  · rw [EReal.coe_le_coe_iff]
    have hle := intervalIntegral_mono_ae_Ioc hT
      (intervalIntegrable_const (μ := volume) (c := Φ x₀ - Φ 0))
      (intervalIntegrable_potential_sub hT hΦ_cont (intervalIntegrable_pathWeakDeriv T a v)
        (norm_pathWeakDeriv_ae_le ha v)) (by
          filter_upwards [norm_pathWeakDeriv_ae_le ha v] with t ht
          have hmem : pathWeakDeriv T a v t ∈ Metric.closedBall 0 a := by
            rwa [Metric.mem_closedBall, dist_zero_right]
          have hmin : Φ x₀ ≤ Φ (pathWeakDeriv T a v t) := hm hmem
          linarith)
    have hconst : (∫ _ in (0 : ℝ)..T, (Φ x₀ - Φ 0)) = T * (Φ x₀ - Φ 0) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  · exact le_top

theorem isProper_psiFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (Φ : VecN N → ℝ) :
    TauCeti.IsProper (psiFunctional T a Φ) :=
  TauCeti.isProper_iff.mpr ⟨psiFunctional_ne_bot T a Φ, 0, by simp [psiFunctional_zero hT ha]⟩

theorem convex_epigraph_psiFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {Φ : VecN N → ℝ}
    (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    (hΦ_conv : ConvexOn ℝ (Metric.closedBall 0 a) Φ) :
    Convex ℝ {p : PathSpace T N × ℝ | psiFunctional T a Φ p.1 ≤ p.2} := by
  rintro ⟨u, r₁⟩ hr₁ ⟨v, r₂⟩ hr₂ α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq, psiFunctional_def] at hr₁ hr₂
  split_ifs at hr₁ hr₂ with hu hv
  · simp only [EReal.coe_le_coe_iff] at hr₁ hr₂
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp only [intervalIntegral.integral_same] at hr₁ hr₂
      have hcomb := convex_admissibleSet 0 a hu hv hα hβ hαβ
      change psiFunctional 0 a Φ (α • u + β • v) ≤ ((α * r₁ + β * r₂ : ℝ) : EReal)
      rw [psiFunctional_of_mem hcomb, intervalIntegral.integral_same, EReal.coe_zero]
      exact EReal.coe_nonneg.mpr (by nlinarith)
    · have ha : 0 ≤ a := nonneg_of_mem_admissibleSet hT_pos hu
      let du := pathWeakDeriv T a u; let dv := pathWeakDeriv T a v
      have hdu_int := intervalIntegrable_pathWeakDeriv T a u
      have hdv_int := intervalIntegrable_pathWeakDeriv T a v
      have hdu_ae := norm_pathWeakDeriv_ae_le ha u; have hdv_ae := norm_pathWeakDeriv_ae_le ha v
      obtain ⟨hdw_int, hdw_ae, hdw_ftc⟩ := convex_comb_admissible_witness hdu_int hdv_int
        hdu_ae hdv_ae (fun _ ht ↦ extIcc_sub_eq_integral_pathWeakDeriv hu ht)
        (fun _ ht ↦ extIcc_sub_eq_integral_pathWeakDeriv hv ht) hα hβ hαβ
      change psiFunctional T a Φ (α • u + β • v) ≤ ((α * r₁ + β * r₂ : ℝ) : EReal)
      rw [psiFunctional_eq_of_mem hT_pos.le hdw_int hdw_ae hdw_ftc, EReal.coe_le_coe_iff]
      have hint_w := intervalIntegrable_potential_sub hT_pos.le hΦ_cont hdw_int hdw_ae
      have hint_u := intervalIntegrable_potential_sub hT_pos.le hΦ_cont hdu_int hdu_ae
      have hint_v := intervalIntegrable_potential_sub hT_pos.le hΦ_cont hdv_int hdv_ae
      have hmono := intervalIntegral_mono_ae_Ioc hT_pos.le hint_w
        ((hint_u.const_mul α).add (hint_v.const_mul β)) (by
          filter_upwards [hdu_ae, hdv_ae] with t h1 h2
          have hconv_t := hΦ_conv.2 (by simpa using h1 : du t ∈ Metric.closedBall 0 a)
            (by simpa using h2 : dv t ∈ Metric.closedBall 0 a) hα hβ hαβ
          simp only [smul_eq_mul] at hconv_t
          have h0 : Φ 0 = α * Φ 0 + β * Φ 0 := by rw [← add_mul, hαβ, one_mul]
          linarith)
      rw [intervalIntegral.integral_add (f := fun s ↦ α * (Φ (du s) - Φ 0))
        (g := fun s ↦ β * (Φ (dv s) - Φ 0)) (hint_u.const_mul α) (hint_v.const_mul β),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      nlinarith
  · simp at hr₂
  · simp at hr₁
  · simp at hr₁

theorem convexOn_psiFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {Φ : VecN N → ℝ}
    (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    (hΦ_conv : ConvexOn ℝ (Metric.closedBall 0 a) Φ) :
    ConvexOn ℝ (admissibleSet T a) (fun v ↦ (psiFunctional T a Φ v).toReal) := by
  simpa only [effectiveDomain_psiFunctional] using
    TauCeti.convexOn_toReal (convex_epigraph_psiFunctional hT hΦ_cont hΦ_conv)
      (psiFunctional_ne_bot T a Φ)
private lemma integral_inner_eq_sum {N : ℕ} {T : ℝ} {f g : ℝ → VecN N} (hint : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (f t).ofLp i * (g t).ofLp i) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ⟪f t, g t⟫_ℝ) =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..T, (f t).ofLp i * (g t).ofLp i := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    mul_comm ((g _).ofLp _)]
  suffices h : ∀ s : Finset (Fin N), (∫ t in (0 : ℝ)..T, ∑ i ∈ s, (f t).ofLp i * (g t).ofLp i) =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..T, (f t).ofLp i * (g t).ofLp i from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ t, (f x).ofLp i * (g x).ofLp i) volume 0 T := by
      clear ih hc; induction t using Finset.induction_on with
      | empty => simp
      | @insert d u hd ih2 =>
        simp only [Finset.sum_insert hd]; exact (hint d).add ih2
    simp only [Finset.sum_insert hc]; rw [intervalIntegral.integral_add (hint c) hsum, ih]
private lemma ac_of_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {u du : ℝ → E} (hdu : IntervalIntegrable du volume 0 T)
    (hprim : ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, du s) :
    AbsolutelyContinuousOnInterval u 0 T := by
  refine ((hdu.absolutelyContinuousOnInterval_intervalIntegral'
    (Set.uIcc_of_le hT ▸ Set.left_mem_Icc.mpr hT)).add
    (((LipschitzWith.const (u 0)).lipschitzOnWith
      (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval)).congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht; simp [hprim t ht, add_comm]

/-- Integration by parts $\int_0^T \langle w(t), v'(t)\rangle\,dt = \langle w(T), v(T)\rangle -
\langle w(0), v(0)\rangle - \int_0^T \langle w'(t), v(t)\rangle\,dt$. -/
private lemma integral_inner_pathWeakDeriv_eq {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {w v : PathSpace T N} (hw : IsC1Path T w) (hv : v ∈ admissibleSet T a) :
    (∫ t in (0 : ℝ)..T, ⟪extIcc T w t, pathWeakDeriv T a v t⟫_ℝ) =
      ⟪endRight hT w, endRight hT v⟫_ℝ - ⟪endLeft hT w, endLeft hT v⟫_ℝ -
        ∫ t in (0 : ℝ)..T, ⟪pathDeriv T w t, extIcc T v t⟫_ℝ := by
  let dv := pathWeakDeriv T a v; have hdv_int := intervalIntegrable_pathWeakDeriv T a v
  have hprim : ∀ t ∈ Set.Icc 0 T,
      extIcc T v t = extIcc T v 0 + ∫ s in (0 : ℝ)..t, dv s := fun t ht ↦ by
    have h := extIcc_sub_eq_integral_pathWeakDeriv hv ht; rw [← h]; abel
  have hac_v : AbsolutelyContinuousOnInterval (extIcc T v) 0 T :=
    ac_of_eq_add_integral hT hdv_int hprim
  have hae_v : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt (extIcc T v) (dv t) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
    filter_upwards [ae_hasDerivAt_integral_Ioo hT hdv_int] with t ⟨ht_ioo, hft⟩
    exact (hft.const_add (extIcc T v 0)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2) fun x hx ↦ by
        dsimp [dv] at hprim; simp [hprim x hx]).symm
  have hac_w : AbsolutelyContinuousOnInterval (extIcc T w) 0 T :=
    ac_of_eq_add_integral hT (hw.2.intervalIntegrable_of_Icc hT) fun t ht ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (continuous_extIcc hT w).continuousOn
        (fun s hs ↦ hw.hasDerivAt_of_mem_Ioo ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hw.2.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      rw [hftc]; abel
  have hae_w : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt (extIcc T w) (pathDeriv T w t) t := by
    rcases eq_or_lt_of_le hT with rfl | _
    · simp
    · have hnotT : ∀ᵐ t ∂volume, t ∉ ({T} : Set ℝ) :=
        compl_mem_ae_iff.mpr (by simp [measure_singleton T])
      filter_upwards [hnotT] with t ht_ne ht_mem; rw [Set.uIoc_of_le hT] at ht_mem
      exact hw.hasDerivAt_of_mem_Ioo ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩
  have hcoord : ∀ i : Fin N, (∫ t in (0 : ℝ)..T, (extIcc T w t).ofLp i * (dv t).ofLp i) =
        (extIcc T w T).ofLp i * (extIcc T v T).ofLp i -
          (extIcc T w 0).ofLp i * (extIcc T v 0).ofLp i -
          ∫ t in (0 : ℝ)..T, (pathDeriv T w t).ofLp i * (extIcc T v t).ofLp i := fun i ↦ by
    let proj : VecN N →L[ℝ] ℝ := EuclideanSpace.proj i
    have hw_ac := proj.lipschitzWith.comp_absolutelyContinuousOnInterval hac_w
    have hv_ac := proj.lipschitzWith.comp_absolutelyContinuousOnInterval hac_v
    exact hw_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac
      (hae_w.mono fun t ht hmem ↦ by
        simpa [proj] using (proj.hasFDerivAt.comp_hasDerivAt t (ht hmem)))
      (hae_v.mono fun t ht hmem ↦ by
        simpa [proj] using (proj.hasFDerivAt.comp_hasDerivAt t (ht hmem)))
  have hi_cont : ∀ i : Fin N, Continuous (fun y : VecN N ↦ y.ofLp i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i
  have hint_lhs : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (extIcc T w t).ofLp i * (dv t).ofLp i) volume 0 T := fun i ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hi_cont i).comp (continuous_extIcc hT w)).continuousOn
    have hdv_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdv_int
    refine (hdv_i.norm.const_mul (max Mw 0)).mono'
      ((((hi_cont i).comp (continuous_extIcc hT w)).aestronglyMeasurable).mul
        ((hi_cont i).comp_aestronglyMeasurable hdv_i.aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMw t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p := 2) (dv t) i))
      (abs_nonneg _) (le_max_right _ _)
  have hint_rhs : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (pathDeriv T w t).ofLp i * (extIcc T v t).ofLp i) volume 0 T :=
    fun i ↦ (((hi_cont i).comp_continuousOn hw.2).mul
      ((hi_cont i).comp (continuous_extIcc hT v)).continuousOn).intervalIntegrable_of_Icc hT
  rw [integral_inner_eq_sum hint_lhs, integral_inner_eq_sum hint_rhs]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    endRight_def, endLeft_def, ← extIcc_of_mem hT _ (Set.right_mem_Icc.mpr hT),
    ← extIcc_of_mem hT _ (Set.left_mem_Icc.mpr hT), mul_comm ((extIcc T v _).ofLp _),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by linarith [hcoord i]
private lemma isC1Path_of_hasDerivAt_continuous {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f f' : ℝ → VecN N} (hf' : Continuous f') (hd : ∀ t, HasDerivAt f (f' t) t) :
    ∃ w : PathSpace T N, IsC1Path T w ∧ (∀ t, extIcc T w t = f (Set.projIcc 0 T hT.le t)) ∧
      (∀ t ∈ Set.Icc 0 T, pathDeriv T w t = f' t) := by
  let w : PathSpace T N := ⟨fun t : Set.Icc (0 : ℝ) T ↦ f t,
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).comp continuous_subtype_val⟩
  have hw_ext : ∀ t, extIcc T w t = f (Set.projIcc 0 T hT.le t) := fun t ↦ by
    simp [extIcc_def, hT.le, w]
  have hdw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (extIcc T w) (f' t) (Set.Icc 0 T) t :=
    fun t ht ↦ (hd t).hasDerivWithinAt.congr
      (fun x hx ↦ by rw [hw_ext, Set.projIcc_of_mem hT.le hx])
      (by rw [hw_ext, Set.projIcc_of_mem hT.le ht])
  have hw_deriv : ∀ t ∈ Set.Icc 0 T, pathDeriv T w t = f' t :=
    fun t ht ↦ (hdw t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  exact ⟨w, isC1Path_iff.mpr ⟨fun t ht ↦ (hdw t ht).differentiableWithinAt,
    hf'.continuousOn.congr hw_deriv⟩, hw_ext, hw_deriv⟩
private lemma hasDerivAt_steklov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {δ : ℝ} (t : ℝ) :
    HasDerivAt (fun x ↦ δ⁻¹ • ∫ s in x..(x + δ), f s) (δ⁻¹ • (f (t + δ) - f t)) t := by
  have hd1 := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 (t + δ)) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd2 := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine (((hd1.scomp t ((hasDerivAt_id' t).add_const δ)).congr_deriv (one_smul _ _)).sub
    hd2).const_smul δ⁻¹ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  change δ⁻¹ • ∫ s in x..(x + δ), f s =
    δ⁻¹ • ((∫ s in (0 : ℝ)..(x + δ), f s) - ∫ s in (0 : ℝ)..x, f s)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x (x + δ)), add_sub_cancel_left]
private lemma exists_isC1Path_steklov {N : ℕ} {T : ℝ} (hT : 0 < T)
    {g : ℝ → VecN N} (hg_int : IntervalIntegrable g volume 0 T)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ t, ‖g t‖ ≤ M) :
    ∃ w : ℕ → PathSpace T N, (∀ n, IsC1Path T (w n)) ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖extIcc T (w n) t - g t‖) atTop (𝓝 0) := by
  let g₀ : ℝ → VecN N := Set.indicator (Set.Ioc 0 T) g; have hg₀_int : Integrable g₀ volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hg_int).integrable_indicator
      measurableSet_Ioc
  have hg₀_bdd : ∀ t, ‖g₀ t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ Set.Ioc 0 T <;> simp [g₀, ht, hg_bdd, hM]
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ one_div_pos.mpr (by positivity)
  let w₁ : ℕ → ℝ → VecN N := fun n t ↦ (δ n)⁻¹ • ∫ s in t..(t + δ n), g₀ s
  have hw₁_lip : ∀ n, LipschitzWith (Real.toNNReal (2 * M / δ n)) (w₁ n) := fun n ↦ by
    refine LipschitzWith.of_dist_le' fun s t ↦ ?_; rw [dist_eq_norm, Real.dist_eq]
    dsimp [w₁]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos n).le)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg₀_int.intervalIntegrable (a := s) (b := t))
      (hg₀_int.intervalIntegrable (a := t) (b := t + δ n))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg₀_int.intervalIntegrable (a := s) (b := s + δ n))
      (hg₀_int.intervalIntegrable (a := s + δ n) (b := t + δ n))
    have heq : (∫ r in s..(s + δ n), g₀ r) - (∫ r in t..(t + δ n), g₀ r) =
        (∫ r in s..t, g₀ r) - (∫ r in (s + δ n)..(t + δ n), g₀ r) :=
      sub_eq_sub_iff_add_eq_add.mpr (h2.trans h1.symm)
    have hnorm : ∀ a b, ‖∫ r in a..b, g₀ r‖ ≤ M * |a - b| := fun a b ↦ by
      simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (C := M) (a := a) (b := b) (Filter.Eventually.of_forall fun r _ ↦ hg₀_bdd r)
    rw [heq]
    have hnorm2 : ‖∫ r in (s + δ n)..(t + δ n), g₀ r‖ ≤ M * |s - t| := by
      simpa [add_sub_add_right_eq_sub] using hnorm (s + δ n) (t + δ n)
    have hsum := (norm_sub_le _ _).trans (add_le_add (hnorm s t) hnorm2)
    calc (δ n)⁻¹ * ‖(∫ r in s..t, g₀ r) - (∫ r in (s + δ n)..(t + δ n), g₀ r)‖
        ≤ (δ n)⁻¹ * (M * |s - t| + M * |s - t|) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (hδ_pos n).le)
      _ = 2 * M / δ n * |s - t| := by ring
  have hw₁_bdd : ∀ n t, ‖w₁ n t‖ ≤ M := fun n t ↦ by
    dsimp [w₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos n).le)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C := M) (a := t) (b := t + δ n) (Filter.Eventually.of_forall fun r _ ↦ hg₀_bdd r)
    rw [add_sub_cancel_left, abs_of_pos (hδ_pos n)] at h
    calc (δ n)⁻¹ * ‖∫ r in t..(t + δ n), g₀ r‖
        ≤ (δ n)⁻¹ * (M * δ n) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hδ_pos n).le)
      _ = M := by field_simp [(hδ_pos n).ne']
  let L : ℕ → ℝ := fun n ↦ 2 * M / δ n + 1; let η : ℕ → ℝ := fun n ↦ δ n / L n
  have hη_pos : ∀ n, 0 < η n := fun n ↦ div_pos (hδ_pos n) (by dsimp [L]; positivity)
  have hη_mod : ∀ n s t, |s - t| ≤ η n → ‖w₁ n s - w₁ n t‖ ≤ δ n := fun n s t hst ↦ by
    have hL : 0 < L n := by dsimp [L]; positivity
    have hdist : ‖w₁ n s - w₁ n t‖ ≤ (2 * M / δ n) * |s - t| := by
      have h := (hw₁_lip n).dist_le_mul s t
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h; exact h
    calc ‖w₁ n s - w₁ n t‖ ≤ (2 * M / δ n) * |s - t| := hdist
      _ ≤ L n * (δ n / L n) := mul_le_mul (by dsimp [L]; linarith) hst (abs_nonneg _) hL.le
      _ = δ n := mul_div_cancel₀ _ hL.ne'
  let w₂ : ℕ → ℝ → VecN N := fun n t ↦ (η n)⁻¹ • ∫ s in t..(t + η n), w₁ n s
  have hw_ex : ∀ n, ∃ wn : PathSpace T N, IsC1Path T wn ∧
      (∀ t, extIcc T wn t = w₂ n (Set.projIcc 0 T hT.le t)) ∧
      (∀ t ∈ Set.Icc 0 T, pathDeriv T wn t = (η n)⁻¹ • (w₁ n (t + η n) - w₁ n t)) := fun n ↦
    isC1Path_of_hasDerivAt_continuous hT
      ((((hw₁_lip n).continuous.comp (continuous_id.add continuous_const)).sub
        (hw₁_lip n).continuous).const_smul (η n)⁻¹)
      fun t ↦ hasDerivAt_steklov (hw₁_lip n).continuous t
  let w : ℕ → PathSpace T N := fun n ↦ (hw_ex n).choose
  have hw_c1 : ∀ n, IsC1Path T (w n) := fun n ↦ (hw_ex n).choose_spec.1
  have hw_ext : ∀ n t, extIcc T (w n) t = w₂ n (Set.projIcc 0 T hT.le t) :=
    fun n t ↦ (hw_ex n).choose_spec.2.1 t
  have hl1_w1 : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖w₁ n t - g₀ t‖) atTop (𝓝 0) := by
    have hae_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        Tendsto (fun n ↦ ‖w₁ n t - g₀ t‖) atTop (𝓝 0) := by
      filter_upwards [ae_hasDerivAt_integral_Ioo hT.le
        (hg₀_int.intervalIntegrable (a := 0) (b := T))] with t ⟨_, hft⟩
      have hlim0 : Tendsto (fun n ↦ t + δ n) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hlim0
      have hseq : Tendsto (fun n ↦ t + δ n) atTop (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
        ⟨hlim0, Filter.Eventually.of_forall fun n heq ↦ by
          have := Set.mem_singleton_iff.mp heq; linarith [hδ_pos n]⟩
      have hlim : Tendsto (fun n ↦ slope (fun x ↦ ∫ s in (0 : ℝ)..x, g₀ s) t (t + δ n))
          atTop (𝓝 (g₀ t)) := (hasDerivAt_iff_tendsto_slope.mp hft).comp hseq
      have heq : (fun n ↦ slope (fun x ↦ ∫ s in (0 : ℝ)..x, g₀ s) t (t + δ n)) =
          fun n ↦ w₁ n t := funext fun n ↦ by
        dsimp [w₁]; rw [slope_def_module, add_sub_cancel_left,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg₀_int.intervalIntegrable (a := 0) (b := t))
            (hg₀_int.intervalIntegrable (a := t) (b := t + δ n)), add_sub_cancel_left]
      rw [heq] at hlim; simpa [tendsto_iff_norm_sub_tendsto_zero] using hlim
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      (fun n ↦ (((hw₁_lip n).continuous.aestronglyMeasurable.sub hg₀_int.1).norm).restrict
        (s := Set.Ioc 0 T))
      (integrableOn_const (s := Set.Ioc 0 T) (by simp))
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖w₁ n t - g₀ t‖ ≤ ‖w₁ n t‖ + ‖g₀ t‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hw₁_bdd n t) (hg₀_bdd t)
          _ = 2 * M := by ring) hae_lim
    simpa only [intervalIntegral.integral_of_le hT.le, integral_zero, Pi.sub_apply] using hdom
  have hl1_w2 : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖extIcc T (w n) t - g t‖) atTop (𝓝 0) := by
    have hle_sum : ∀ n, (∫ t in (0 : ℝ)..T, ‖extIcc T (w n) t - g t‖) ≤
        (∫ t in (0 : ℝ)..T, ‖w₁ n t - g₀ t‖) + T * δ n := fun n ↦ by
      have hint_n := (((hw₁_lip n).continuous.intervalIntegrable 0 T).sub
        hg₀_int.intervalIntegrable).norm
      have hmono := intervalIntegral_mono_ae_Ioc hT.le
        (((continuous_extIcc hT.le (w n)).intervalIntegrable 0 T).sub hg_int).norm
        (hint_n.add (intervalIntegrable_const (μ := volume)))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ by
          have hdiff_w : ‖w₂ n t - w₁ n t‖ ≤ δ n := by
            dsimp [w₂]
            have hconst : w₁ n t = (η n)⁻¹ • ∫ _ in t..(t + η n), w₁ n t := by
              rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
                inv_mul_cancel₀ (hη_pos n).ne', one_smul]
            rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub
              ((hw₁_lip n).continuous.intervalIntegrable _ _)
              (intervalIntegrable_const (μ := volume)), norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (hη_pos n).le)]
            have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := δ n)
              (a := t) (b := t + η n) (Filter.Eventually.of_forall fun r hr ↦ by
                rw [Set.uIoc_of_le (by linarith [hη_pos n])] at hr
                exact hη_mod n r t (abs_le.mpr ⟨by linarith [hr.1, hη_pos n], by linarith [hr.2]⟩))
            rw [add_sub_cancel_left, abs_of_pos (hη_pos n)] at h
            calc (η n)⁻¹ * ‖∫ r in t..(t + η n), (w₁ n r - w₁ n t)‖
                ≤ (η n)⁻¹ * (δ n * η n) :=
                  mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hη_pos n).le)
              _ = δ n := by field_simp [(hη_pos n).ne']
          have hg_eq : g t = g₀ t := by simp [g₀, ht]
          have hw_eq : extIcc T (w n) t = w₂ n t := by
            rw [hw_ext, Set.projIcc_of_mem hT.le ⟨ht.1.le, ht.2⟩]
          rw [hg_eq, hw_eq]
          calc ‖w₂ n t - g₀ t‖
              ≤ ‖w₂ n t - w₁ n t‖ + ‖w₁ n t - g₀ t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖w₁ n t - g₀ t‖ + δ n := by linarith))
      rw [intervalIntegral.integral_add hint_n (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      linarith
    have hlim_rhs : Tendsto (fun n ↦ (∫ t in (0 : ℝ)..T, ‖w₁ n t - g₀ t‖) + T * δ n)
        atTop (𝓝 0) := by
      simpa [δ] using hl1_w1.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _) hle_sum
  exact ⟨w, hw_c1, hl1_w2⟩
private lemma exists_parabolic_bump_unit {α β : ℝ} (hab : α < β) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧
      (∀ t, t ∉ Set.Ioo α β → ψ t = 0) ∧ (∫ t in α..β, ψ t) = 1 := by
  let c : ℝ := 6 / (β - α) ^ 3
  have hc_pos : 0 < c := div_pos (by norm_num) (pow_pos (sub_pos.mpr hab) 3)
  let ψ : ℝ → ℝ := fun t ↦ c * max 0 ((t - α) * (β - t))
  refine ⟨ψ, by unfold ψ; fun_prop, fun t ↦ mul_nonneg hc_pos.le (le_max_left _ _),
    fun t ht ↦ ?_, ?_⟩
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    have hnp : (t - α) * (β - t) ≤ 0 := by
      rcases ht with hle | hge
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hle) (sub_nonneg.mpr (hle.trans hab.le))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hab.le.trans hge)) (sub_nonpos.mpr hge)
    simp [ψ, max_eq_left hnp]
  · have heq : Set.EqOn ψ (fun t ↦ c * ((t - α) * (β - t))) (Set.uIcc α β) := fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht
      simp [ψ, max_eq_right (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]
    rw [intervalIntegral.integral_congr heq]
    let P : ℝ → ℝ := fun t ↦
      c * ((β / 2) * (t * t) - (α * β) * t - (t * t * t) / 3 + (α / 2) * (t * t))
    have hP_deriv : ∀ t ∈ Set.uIcc α β, HasDerivAt P (c * ((t - α) * (β - t))) t := fun t _ ↦ by
      have hd2 : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hd3 : HasDerivAt (fun x : ℝ ↦ x * x * x) ((1 * t + t * 1) * t + (t * t) * 1) t :=
        hd2.mul (hasDerivAt_id t)
      refine ((((hd2.const_mul (β / 2)).sub ((hasDerivAt_id t).const_mul (α * β))).sub
        (hd3.div_const 3)).add (hd2.const_mul (α / 2))).const_mul c |>.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
      ((continuous_const.mul ((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id))).intervalIntegrable α β)]
    dsimp [P, c]; field_simp [(sub_pos.mpr hab).ne']; ring
private lemma intervalIntegral_eq_zero_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo a b, f t = 0) : (∫ t in a..b, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b → f t = 0 := by
    have hnotb : ∀ᵐ t ∂volume, t ∉ ({b} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simp [measure_singleton b])
    filter_upwards [hnotb] with t htb ht
    exact hf t ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using htb)⟩
  rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr hae), integral_zero]
private lemma intervalIntegral_eq_subinterval {f : ℝ → ℝ} (hf : Continuous f) (T a b : ℝ)
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (hsupp : ∀ t ∉ Set.Ioo a b, f t = 0) :
    (∫ t in (0 : ℝ)..T, f t) = ∫ t in a..b, f t := by
  have hsp : (∫ t in (0 : ℝ)..T, f t) =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..T, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b T),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)]
  have ha := intervalIntegral_eq_zero_of_eqOn_Ioo ha0 fun r hr ↦ hsupp r (by simp [hr.2.le])
  have hb := intervalIntegral_eq_zero_of_eqOn_Ioo hbT fun r hr ↦ hsupp r (by simp [hr.1.le])
  linarith
private lemma exists_bump_pairing_gt {N : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    {v : PathSpace T N} {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 T) (ht₀ : t₀ ∈ Set.Icc 0 T)
    (hst : s₀ < t₀) (hgap : a * (t₀ - s₀) < ‖extIcc T v t₀ - extIcc T v s₀‖) :
    ∃ (w : PathSpace T N), IsC1Path T w ∧ endLeft hT.le w = 0 ∧ endRight hT.le w = 0 ∧
      a * (∫ t in (0 : ℝ)..T, ‖extIcc T w t‖) <
        -∫ t in (0 : ℝ)..T, ⟪pathDeriv T w t, extIcc T v t⟫_ℝ := by
  let Δ := extIcc T v t₀ - extIcc T v s₀
  have hΔ_pos : 0 < ‖Δ‖ := lt_of_le_of_lt (mul_nonneg ha (sub_nonneg.mpr hst.le)) hgap
  let η : VecN N := ‖Δ‖⁻¹ • Δ
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le),
      inv_mul_cancel₀ hΔ_pos.ne']
  have hη_inner : ⟪η, Δ⟫_ℝ = ‖Δ‖ := by
    dsimp [η]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hΔ_pos.ne', one_mul]
  let φ : ℝ → ℝ := fun t ↦ ⟪η, extIcc T v t⟫_ℝ
  have hφ_cont : Continuous φ := continuous_const.inner (continuous_extIcc hT.le v)
  have hφ_diff : a * (t₀ - s₀) < φ t₀ - φ s₀ := by
    have hsub : φ t₀ - φ s₀ = ⟪η, Δ⟫_ℝ := by dsimp [φ, Δ]; rw [inner_sub_right]
    rw [hsub, hη_inner]; exact hgap
  let ε : ℝ := (φ t₀ - φ s₀ - a * (t₀ - s₀)) / 3; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := s₀)) ε hε_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t₀)) ε hε_pos
  let δ : ℝ := min ((t₀ - s₀) / 3) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_le_third : δ ≤ (t₀ - s₀) / 3 := min_le_left _ _; have hδ_lt_δ₁ : δ < δ₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
  have hδ_lt_δ₂ : δ < δ₂ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
  obtain ⟨ψ₁, hψ₁_cont, hψ₁_nonneg, hψ₁_supp, hψ₁_int⟩ :=
    exists_parabolic_bump_unit (by linarith : s₀ < s₀ + δ)
  obtain ⟨ψ₂, hψ₂_cont, hψ₂_nonneg, hψ₂_supp, hψ₂_int⟩ :=
    exists_parabolic_bump_unit (by linarith : t₀ - δ < t₀)
  let ρ' : ℝ → ℝ := fun t ↦ ψ₁ t - ψ₂ t; have hρ'_cont : Continuous ρ' := hψ₁_cont.sub hψ₂_cont
  let ρ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ρ' s
  have hρ_deriv : ∀ t, HasDerivAt ρ (ρ' t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hρ'_cont.intervalIntegrable 0 t)
      (hρ'_cont.stronglyMeasurableAtFilter _ _) hρ'_cont.continuousAt
  have hρ_zero_left : ∀ t ≤ s₀, ρ t = 0 := fun t ht ↦ by
    have hzero : ∀ u v : ℝ, u ≤ v → v ≤ s₀ → (∫ r in u..v, ρ' r) = 0 := fun u v huv hvs ↦
      intervalIntegral_eq_zero_of_eqOn_Ioo huv fun r hr ↦ by
        have hrs : r ≤ s₀ := hr.2.le.trans hvs
        simp [ρ', hψ₁_supp r (fun h ↦ not_lt_of_ge hrs h.1),
          hψ₂_supp r (fun h ↦ not_lt_of_ge (hrs.trans (by linarith)) h.1)]
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hzero 0 t ht0 ht
    · dsimp [ρ]; rw [intervalIntegral.integral_symm, hzero t 0 ht0.le hs₀.1, neg_zero]
  have hρ_zero_right : ∀ t ≥ t₀, ρ t = 0 := fun t ht ↦ by
    simp only [ρ, ρ']
    rw [intervalIntegral.integral_sub (hψ₁_cont.intervalIntegrable 0 t)
      (hψ₂_cont.intervalIntegrable 0 t),
      intervalIntegral_eq_subinterval hψ₁_cont t s₀ (s₀ + δ) hs₀.1 (by linarith) hψ₁_supp,
      intervalIntegral_eq_subinterval hψ₂_cont t (t₀ - δ) t₀ (by linarith [hs₀.1]) ht hψ₂_supp,
      hψ₁_int, hψ₂_int, sub_self]
  have hρ_le_one : ∀ t ∈ Set.Icc s₀ t₀, ρ t ≤ 1 := fun t ht ↦ by
    have hsplit : ρ t = (∫ s in (0 : ℝ)..s₀, ρ' s) + ∫ s in s₀..t, ρ' s := by
      dsimp [ρ]; exact (intervalIntegral.integral_add_adjacent_intervals
        (hρ'_cont.intervalIntegrable 0 s₀) (hρ'_cont.intervalIntegrable s₀ t)).symm
    have hz0 : (∫ s in (0 : ℝ)..s₀, ρ' s) = 0 := hρ_zero_left s₀ le_rfl
    rw [hsplit, hz0, zero_add]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hρ'_cont.intervalIntegrable s₀ t) (hψ₁_cont.intervalIntegrable s₀ t) fun r _ ↦ by
        change ψ₁ r - ψ₂ r ≤ ψ₁ r; linarith [hψ₂_nonneg r]
    have h2 : (∫ s in s₀..t, ψ₁ s) ≤ ∫ s in s₀..t₀, ψ₁ s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ₁_cont.intervalIntegrable s₀ t) (hψ₁_cont.intervalIntegrable t t₀)]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (μ := volume) ht.2 fun r _ ↦ hψ₁_nonneg r)
    have h3 : (∫ s in s₀..t₀, ψ₁ s) = 1 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ₁_cont.intervalIntegrable s₀ (s₀ + δ)) (hψ₁_cont.intervalIntegrable (s₀ + δ) t₀),
        hψ₁_int, intervalIntegral_eq_zero_of_eqOn_Ioo (by linarith) fun r hr ↦
          hψ₁_supp r (by simp [hr.1.le]), add_zero]
    linarith
  have hρ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ ρ t := fun t ht ↦ by
    rcases le_or_gt t (t₀ - δ) with ht_left | ht_right
    · dsimp [ρ]; refine intervalIntegral.integral_nonneg (μ := volume) ht.1 fun r hr ↦ ?_
      have hψ₂0 : ψ₂ r = 0 := hψ₂_supp r (fun h ↦ not_lt_of_ge (hr.2.trans ht_left) h.1)
      change 0 ≤ ψ₁ r - ψ₂ r; rw [hψ₂0, sub_zero]; exact hψ₁_nonneg r
    · rcases le_or_gt t₀ t with hge | ht_lt
      · rw [hρ_zero_right t hge]
      · have hsub : ρ t₀ = ρ t + ∫ s in t..t₀, ρ' s := by
          dsimp [ρ]; exact (intervalIntegral.integral_add_adjacent_intervals
            (hρ'_cont.intervalIntegrable 0 t) (hρ'_cont.intervalIntegrable t t₀)).symm
        have hle_zero : (∫ s in t..t₀, ρ' s) ≤ 0 := by
          have h1 := intervalIntegral.integral_mono_on (μ := volume) ht_lt.le
            (hρ'_cont.intervalIntegrable t t₀)
            ((continuous_neg.comp hψ₂_cont).intervalIntegrable t t₀) fun r hr ↦ by
              have hψ₁0 : ψ₁ r = 0 :=
                hψ₁_supp r (fun h ↦ not_lt_of_ge (by linarith [hr.1, hδ_le_third]) h.2)
              change ψ₁ r - ψ₂ r ≤ -ψ₂ r; rw [hψ₁0, zero_sub]
          dsimp only [Function.comp_def] at h1
          rw [intervalIntegral.integral_neg] at h1
          linarith [intervalIntegral.integral_nonneg (μ := volume) ht_lt.le fun r _ ↦ hψ₂_nonneg r]
        rw [hρ_zero_right t₀ le_rfl] at hsub; linarith
  obtain ⟨w, hw_c1, hw_ext, hw_deriv_eq⟩ := isC1Path_of_hasDerivAt_continuous hT
    (hρ'_cont.smul continuous_const) fun t ↦ (hρ_deriv t).smul_const η
  have hnorm_int : (∫ t in (0 : ℝ)..T, ‖extIcc T w t‖) ≤ t₀ - s₀ := by
    have heq : Set.EqOn (fun t ↦ ‖extIcc T w t‖) ρ (Set.uIcc 0 T) := fun t ht ↦ by
      dsimp only; rw [Set.uIcc_of_le hT.le] at ht
      rw [hw_ext, Set.projIcc_of_mem hT.le ht, norm_smul, hη_norm, mul_one,
        Real.norm_of_nonneg (hρ_nonneg t ht)]
    rw [intervalIntegral.integral_congr heq]
    have hi := (continuous_iff_continuousAt.mpr fun t ↦
      (hρ_deriv t).continuousAt).intervalIntegrable (μ := volume)
    have hsp : (∫ t in (0 : ℝ)..T, ρ t) =
        (∫ t in (0 : ℝ)..s₀, ρ t) + (∫ t in s₀..t₀, ρ t) + (∫ t in t₀..T, ρ t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t₀) (hi t₀ T),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s₀) (hi s₀ t₀)]
    have hz1 := intervalIntegral_eq_zero_of_eqOn_Ioo hs₀.1 fun r hr ↦ hρ_zero_left r hr.2.le
    have hz3 := intervalIntegral_eq_zero_of_eqOn_Ioo ht₀.2 fun r hr ↦ hρ_zero_right r hr.1.le
    have hmid : (∫ t in s₀..t₀, ρ t) ≤ t₀ - s₀ := by
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hst.le
        (hi s₀ t₀) (intervalIntegrable_const (μ := volume)) hρ_le_one
    linarith
  have hpair_eq : (-∫ t in (0 : ℝ)..T, ⟪pathDeriv T w t, extIcc T v t⟫_ℝ) =
      (∫ t in (t₀ - δ)..t₀, ψ₂ t * φ t) - ∫ t in s₀..(s₀ + δ), ψ₁ t * φ t := by
    have heq : Set.EqOn (fun t ↦ ⟪pathDeriv T w t, extIcc T v t⟫_ℝ)
        (fun t ↦ ψ₁ t * φ t - ψ₂ t * φ t) (Set.uIcc 0 T) := fun t ht ↦ by
      dsimp only; rw [Set.uIcc_of_le hT.le] at ht
      rw [hw_deriv_eq t ht]; change ⟪ρ' t • η, extIcc T v t⟫_ℝ = _
      rw [real_inner_smul_left]; dsimp [ρ', φ]; ring
    have hsub_int : (∫ t in (0 : ℝ)..T, (ψ₁ t * φ t - ψ₂ t * φ t)) =
        (∫ t in (0 : ℝ)..T, ψ₁ t * φ t) - ∫ t in (0 : ℝ)..T, ψ₂ t * φ t :=
      intervalIntegral.integral_sub ((hψ₁_cont.mul hφ_cont).intervalIntegrable 0 T)
        ((hψ₂_cont.mul hφ_cont).intervalIntegrable 0 T)
    rw [intervalIntegral.integral_congr heq, hsub_int,
      intervalIntegral_eq_subinterval (f := fun t ↦ ψ₁ t * φ t) (hψ₁_cont.mul hφ_cont) T s₀
        (s₀ + δ) hs₀.1 (by linarith [ht₀.2]) (fun r hr ↦ by simp [hψ₁_supp r hr]),
      intervalIntegral_eq_subinterval (f := fun t ↦ ψ₂ t * φ t) (hψ₂_cont.mul hφ_cont) T
        (t₀ - δ) t₀ (by linarith [hs₀.1]) ht₀.2 (fun r hr ↦ by simp [hψ₂_supp r hr])]
    ring
  have hint_upper : (∫ t in s₀..(s₀ + δ), ψ₁ t * φ t) ≤ φ s₀ + ε := by
    have hle := intervalIntegral.integral_mono_on (f := fun r ↦ ψ₁ r * φ r)
      (g := fun r ↦ ψ₁ r * (φ s₀ + ε)) (by linarith)
      ((hψ₁_cont.mul hφ_cont).intervalIntegrable (μ := volume) s₀ (s₀ + δ))
      ((hψ₁_cont.mul continuous_const).intervalIntegrable (μ := volume) s₀ (s₀ + δ)) fun r hr ↦ by
        have hlt := hδ₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2])
        rw [Real.dist_eq, abs_lt] at hlt
        exact mul_le_mul_of_nonneg_left (by linarith) (hψ₁_nonneg r)
    rw [intervalIntegral.integral_mul_const, hψ₁_int, one_mul] at hle; exact hle
  have hint_lower : φ t₀ - ε ≤ ∫ t in (t₀ - δ)..t₀, ψ₂ t * φ t := by
    have hle := intervalIntegral.integral_mono_on (f := fun r ↦ ψ₂ r * (φ t₀ - ε))
      (g := fun r ↦ ψ₂ r * φ r) (by linarith)
      ((hψ₂_cont.mul continuous_const).intervalIntegrable (μ := volume) (t₀ - δ) t₀)
      ((hψ₂_cont.mul hφ_cont).intervalIntegrable (μ := volume) (t₀ - δ) t₀) fun r hr ↦ by
        have hlt := hδ₂ (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith [hr.1])
        rw [Real.dist_eq, abs_lt] at hlt
        exact mul_le_mul_of_nonneg_left (by linarith) (hψ₂_nonneg r)
    rw [intervalIntegral.integral_mul_const, hψ₂_int, one_mul] at hle; exact hle
  have hw0 : endLeft hT.le w = 0 := by
    rw [endLeft_def, ← extIcc_of_mem hT.le w (Set.left_mem_Icc.mpr hT.le), hw_ext,
      Set.projIcc_of_mem hT.le (Set.left_mem_Icc.mpr hT.le), hρ_zero_left 0 hs₀.1, zero_smul]
  have hwT : endRight hT.le w = 0 := by
    rw [endRight_def, ← extIcc_of_mem hT.le w (Set.right_mem_Icc.mpr hT.le), hw_ext,
      Set.projIcc_of_mem hT.le (Set.right_mem_Icc.mpr hT.le), hρ_zero_right T ht₀.2, zero_smul]
  refine ⟨w, hw_c1, hw0, hwT, ?_⟩
  have ha_mul : a * (∫ t in (0 : ℝ)..T, ‖extIcc T w t‖) ≤ a * (t₀ - s₀) :=
    mul_le_mul_of_nonneg_left hnorm_int ha
  dsimp [ε] at hint_upper hint_lower; linarith
private lemma intervalIntegrable_inner_continuousOn {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → VecN N} (hf : IntervalIntegrable f volume 0 T)
    {g : ℝ → VecN N} (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ⟪g t, f t⟫_ℝ) volume 0 T := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hf ⊢
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪g t, f t⟫_ℝ) (volume.restrict (Set.Ioc 0 T)) :=
    continuous_inner.comp_aestronglyMeasurable₂
      ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) hf.aestronglyMeasurable
  refine (hf.norm.const_mul (max M 0)).mono' hmeas
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _)) (norm_nonneg _))
private lemma continuous_integral_inner_extIcc {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → VecN N} (hg : ContinuousOn g (Set.Icc 0 T)) :
    Continuous (fun v : PathSpace T N ↦ ∫ t in (0 : ℝ)..T, ⟪g t, extIcc T v t⟫_ℝ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let C : ℝ := max M 0 * T + 1; have hC : 0 < C := by positivity
  rw [Metric.continuous_iff]; intro v₀ ε hε; refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢; have hsub : (∫ t in (0 : ℝ)..T, ⟪g t, extIcc T v t⟫_ℝ) -
      (∫ t in (0 : ℝ)..T, ⟪g t, extIcc T v₀ t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪g t, extIcc T (v - v₀) t⟫_ℝ := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_inner_continuousOn hT
        ((continuous_extIcc hT v).intervalIntegrable 0 T) hg)
      (intervalIntegrable_inner_continuousOn hT
        ((continuous_extIcc hT v₀).intervalIntegrable 0 T) hg)]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [extIcc_sub, inner_sub_right]
  rw [hsub]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := max M 0 * ‖v - v₀‖)
    (a := 0) (b := T) (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hT] at ht; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
        (norm_extIcc_le_norm hT (v - v₀) t) (norm_nonneg _) (le_max_right _ _)))
  rw [sub_zero, abs_of_nonneg hT] at hb
  calc ‖∫ t in (0 : ℝ)..T, ⟪g t, extIcc T (v - v₀) t⟫_ℝ‖
      ≤ max M 0 * ‖v - v₀‖ * T := hb
    _ < C * (ε / C) := by
      have h1 : max M 0 * ‖v - v₀‖ * T ≤ C * ‖v - v₀‖ := by
        dsimp [C]; nlinarith [norm_nonneg (v - v₀)]
      exact h1.trans_lt (mul_lt_mul_of_pos_left hv hC)
    _ = ε := mul_div_cancel₀ _ hC.ne'
private lemma ereal_coe_le_of_forall_sub {S : EReal} {I : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((I - ε : ℝ) : EReal) ≤ S) : (I : EReal) ≤ S := by
  rcases eq_top_or_lt_top S with rfl | hlt
  · exact le_top
  · have hbot : S ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe _) (hb ▸ h 1 zero_lt_one)
    have hS : (S.toReal : EReal) = S := EReal.coe_toReal hlt.ne hbot
    by_contra hlt_coe; push Not at hlt_coe; rw [← hS, EReal.coe_lt_coe_iff] at hlt_coe
    have h1 := h ((I - S.toReal) / 2) (half_pos (sub_pos.mpr hlt_coe))
    rw [← hS, EReal.coe_le_coe_iff] at h1; simp only [EReal.toReal_coe] at h1; linarith
private lemma ereal_eq_top_of_forall {S : EReal} (h : ∀ R : ℝ, (R : EReal) ≤ S) : S = ⊤ := by
  rcases eq_top_or_lt_top S with rfl | hlt
  · rfl
  · have hbot : S ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe _) (hb ▸ h 0)
    have hS : (S.toReal : EReal) = S := EReal.coe_toReal hlt.ne hbot
    have h1 : ((S.toReal + 1 : ℝ) : EReal) ≤ (S.toReal : EReal) := hS.symm ▸ h (S.toReal + 1)
    rw [EReal.coe_le_coe_iff] at h1; linarith
private lemma intervalIntegrable_of_bdd_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖f t‖ ≤ C) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_const (by simp) (C := max C 0)).mono' hm
    (hb.mono fun _ ht ↦ ht.trans (le_max_left _ _))

/-- Lower semicontinuity of $\Psi$ on $C([0, T]; \mathbb{R}^N)$ under $(H_\Phi)$ (`[BeJeMaCV,
Lemma 1]` / `[BrMa, Lemma 4.1]`). -/
theorem lowerSemicontinuous_psiFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) :
    LowerSemicontinuous (psiFunctional T a Φ) := by
  classical
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hconst : psiFunctional (0 : ℝ) a Φ = fun _ ↦ (0 : EReal) := funext fun v ↦ by
      have hv : v ∈ admissibleSet (0 : ℝ) a := mem_admissibleSet_iff.mpr
        ⟨fun _ ↦ 0, intervalIntegrable_const, by simp, fun t ht ↦ by
          have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp⟩
      rw [psiFunctional_of_mem hv]; simp
    rw [hconst]; exact lowerSemicontinuous_const
  · let Test := {w : PathSpace T N // IsC1Path T w}
    let L : Test → PathSpace T N → EReal := fun w v ↦
      ((⟪endRight hT w.1, endRight hT v⟫_ℝ - ⟪endLeft hT w.1, endLeft hT v⟫_ℝ -
        (∫ t in (0 : ℝ)..T, ⟪pathDeriv T w.1 t, extIcc T v t⟫_ℝ) -
        ∫ t in (0 : ℝ)..T, (phiConj hΦ (extIcc T w.1 t) + Φ 0) : ℝ) : EReal)
    have hL_lsc : ∀ w : Test, LowerSemicontinuous (L w) := fun w ↦ by
      refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
      have h1 : Continuous (fun v : PathSpace T N ↦ ⟪endRight hT w.1, endRight hT v⟫_ℝ) :=
        continuous_const.inner
          ((WithLp.continuous_snd 2 (VecN N) (VecN N)).comp (continuous_endpointTrace hT))
      have h2 : Continuous (fun v : PathSpace T N ↦ ⟪endLeft hT w.1, endLeft hT v⟫_ℝ) :=
        continuous_const.inner
          ((WithLp.continuous_fst 2 (VecN N) (VecN N)).comp (continuous_endpointTrace hT))
      exact ((h1.sub h2).sub (continuous_integral_inner_extIcc hT w.2.2)).sub continuous_const
    have hconj_cont : Continuous (phiConj hΦ) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hasGradientAt_phiConj hΦ z).continuousAt
    have hconj_int : ∀ u : PathSpace T N,
        IntervalIntegrable (fun t ↦ phiConj hΦ (extIcc T u t) + Φ 0) volume 0 T := fun u ↦
      ((hconj_cont.comp (continuous_extIcc hT u)).add continuous_const).intervalIntegrable 0 T
    have hϕ_cont : ContinuousOn ϕ (Metric.ball 0 a) := continuousOn_iff_continuous_domRestrict.mpr
      ((phiHomeomorph hΦ).continuous.congr fun y ↦ phiHomeomorph_apply hΦ y)
    have ha_pos : 0 < a := hΦ.1
    have hsup_eq : psiFunctional T a Φ = fun v ↦ ⨆ w : Test, L w v := by
      funext v; refine le_antisymm ?_ (iSup_le fun w ↦ ?_)
      · by_cases hv : v ∈ admissibleSet T a
        · rw [psiFunctional_of_mem hv]
          set I := ∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ 0)
          refine ereal_coe_le_of_forall_sub fun ε hε ↦ ?_
          let dv₀ := pathWeakDeriv T a v; have hdv₀_int := intervalIntegrable_pathWeakDeriv T a v
          have hdv₀_ae := norm_pathWeakDeriv_ae_le hΦ.1.le v
          let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
          have hr_pos : ∀ k, 0 < r k := fun k ↦ by
            dsimp [r]; rw [sub_pos, div_lt_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hr_lt1 : ∀ k, r k < 1 := fun k ↦ by
            dsimp [r]; linarith [one_div_pos.mpr (show 0 < (k : ℝ) + 2 by positivity)]
          have hr_lim : Tendsto r atTop (𝓝 1) := by
            have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
                fun k ↦ by dsimp; push_cast; ring
            simpa [r] using tendsto_const_nhds.sub h1
          have hrk_le : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖r k • dv₀ t‖ ≤ a := fun k ↦ by
            filter_upwards [hdv₀_ae] with t ht
            rw [norm_smul, Real.norm_of_nonneg (hr_pos k).le]
            exact (mul_le_mul (hr_lt1 k).le ht (norm_nonneg _) zero_le_one).trans_eq (one_mul a)
          obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : VecN N) a).exists_bound_of_continuousOn
            (hΦ.2.2.2.2.1.sub (continuousOn_const (c := Φ 0)))
          have hdom_lim : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, (Φ (r k • dv₀ t) - Φ 0)) atTop
              (𝓝 I) := by
            have hae_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
                Tendsto (fun k ↦ Φ (r k • dv₀ t) - Φ 0) atTop (𝓝 (Φ (dv₀ t) - Φ 0)) := by
              filter_upwards [hdv₀_ae] with t ht
              have hten : Tendsto (fun k ↦ r k • dv₀ t) atTop (𝓝[Metric.closedBall 0 a] dv₀ t) :=
                tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr_lim.smul_const (dv₀ t),
                  Filter.Eventually.of_forall fun k ↦ by
                    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                      Real.norm_of_nonneg (hr_pos k).le]
                    exact (mul_le_mul (hr_lt1 k).le ht (norm_nonneg _) zero_le_one).trans_eq
                      (one_mul a)⟩
              exact ((hΦ.2.2.2.2.1.continuousWithinAt
                (by rwa [Metric.mem_closedBall, dist_zero_right])).tendsto.comp hten).sub
                tendsto_const_nhds
            have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
              (fun _ ↦ max B₀ 0) (fun k ↦ (intervalIntegrable_potential_sub hT hΦ.2.2.2.2.1
                (hdv₀_int.smul (r k)) (hrk_le k)).1.aestronglyMeasurable)
              (integrableOn_const (by simp)) (fun k ↦ by
                filter_upwards [hrk_le k] with t ht
                exact (hB₀ (r k • dv₀ t)
                  (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left B₀ 0))
              hae_lim
            simpa only [intervalIntegral.integral_of_le hT, I, dv₀, Pi.smul_apply] using hdom
          obtain ⟨k, hk_all⟩ := Metric.tendsto_atTop.mp hdom_lim (ε / 2) (half_pos hε)
          have hk := hk_all k le_rfl; rw [Real.dist_eq, abs_lt] at hk
          obtain ⟨ρ_k, hρk_cont, hρk_mem, hρk_id⟩ := exists_continuous_retract_closedBall
            (N := N) (mul_nonneg (hr_pos k).le hΦ.1.le)
          have hϕρ_cont : Continuous (fun y ↦ ϕ (ρ_k y)) :=
            hϕ_cont.comp_continuous hρk_cont fun y ↦ by
              rw [Metric.mem_ball, dist_zero_right]
              exact (by simpa using hρk_mem y : ‖ρ_k y‖ ≤ r k * a).trans_lt
                (mul_lt_of_lt_one_left hΦ.1 (hr_lt1 k))
          obtain ⟨M₀, hM₀⟩ :=
            (isCompact_closedBall (0 : VecN N) (r k * a)).exists_bound_of_continuousOn
              (hϕ_cont.mono (Metric.closedBall_subset_ball (mul_lt_of_lt_one_left hΦ.1 (hr_lt1 k))))
          let g_k : ℝ → VecN N := fun t ↦ ϕ (ρ_k (r k • dv₀ t))
          have hg_bdd : ∀ t, ‖g_k t‖ ≤ max M₀ 0 := fun t ↦
            (hM₀ _ (hρk_mem _)).trans (le_max_left _ _)
          have hg_meas : AEStronglyMeasurable g_k (volume.restrict (Set.Ioc 0 T)) :=
            hϕρ_cont.comp_aestronglyMeasurable (hdv₀_int.smul (r k)).1.aestronglyMeasurable
          have hg_int : IntervalIntegrable g_k volume 0 T :=
            intervalIntegrable_of_bdd_aestronglyMeasurable hT hg_meas
              (Filter.Eventually.of_forall hg_bdd)
          obtain ⟨w_n, hw_c1, hw_l1⟩ :=
            exists_isC1Path_steklov hT_pos hg_int (le_max_right _ _) hg_bdd
          obtain ⟨n, hn_all⟩ :=
            Metric.tendsto_atTop.mp hw_l1 (ε / (4 * a)) (div_pos hε (by positivity))
          have hn := hn_all n le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)] at hn
          refine le_trans ?_ (le_iSup (fun w : Test ↦ L w v) ⟨w_n n, hw_c1 n⟩)
          rw [EReal.coe_le_coe_iff]
          let f_n : ℝ → ℝ := fun t ↦
            ⟪extIcc T (w_n n) t, dv₀ t⟫_ℝ - (phiConj hΦ (extIcc T (w_n n) t) + Φ 0)
          let f_g : ℝ → ℝ := fun t ↦ ⟪g_k t, dv₀ t⟫_ℝ - (phiConj hΦ (g_k t) + Φ 0)
          have hfn1 : IntervalIntegrable (fun t ↦ ⟪extIcc T (w_n n) t, dv₀ t⟫_ℝ) volume 0 T :=
            intervalIntegrable_inner_continuousOn hT hdv₀_int
              (continuous_extIcc hT (w_n n)).continuousOn
          have hf_n_int : IntervalIntegrable f_n volume 0 T := hfn1.sub (hconj_int (w_n n))
          have hf_g_int : IntervalIntegrable f_g volume 0 T := by
            have hdv_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdv₀_int
            have h1 : IntervalIntegrable (fun t ↦ ⟪g_k t, dv₀ t⟫_ℝ) volume 0 T := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
              refine (hdv_i.norm.const_mul (max M₀ 0)).mono'
                (continuous_inner.comp_aestronglyMeasurable₂ hg_meas hdv_i.aestronglyMeasurable)
                (Filter.Eventually.of_forall fun t ↦ ?_)
              rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hg_bdd t) (norm_nonneg _))
            obtain ⟨Bc, hBc⟩ :=
              (isCompact_closedBall (0 : VecN N) (max M₀ 0)).exists_bound_of_continuousOn
                (hconj_cont.add continuous_const).continuousOn
            exact h1.sub (intervalIntegrable_of_bdd_aestronglyMeasurable hT
              ((hconj_cont.add continuous_const).comp_aestronglyMeasurable hg_meas)
              (Filter.Eventually.of_forall fun t ↦ hBc (g_k t)
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hg_bdd t)))
          have hconj_lip : ∀ z₁ z₂ : VecN N, ‖phiConj hΦ z₁ - phiConj hΦ z₂‖ ≤ a * ‖z₁ - z₂‖ :=
            fun z₁ z₂ ↦ Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun z _ ↦ (hasGradientAt_iff_hasFDerivAt.mp
                (hasGradientAt_phiConj hΦ z)).hasFDerivWithinAt)
              (fun z _ ↦ by rw [LinearIsometryEquiv.norm_map]; exact (norm_phiInv_lt hΦ z).le)
              convex_univ (Set.mem_univ _) (Set.mem_univ _)
          have hfn_fg : (∫ t in (0 : ℝ)..T, f_g t) - (∫ t in (0 : ℝ)..T, f_n t) < ε / 2 := by
            have hle := intervalIntegral_mono_ae_Ioc hT (hf_g_int.sub hf_n_int)
              ((((continuous_extIcc hT (w_n n)).intervalIntegrable 0 T).sub hg_int).norm.const_mul
                (2 * a)) (by
                filter_upwards [hdv₀_ae] with t ht
                have hdiff : f_g t - f_n t = ⟪g_k t - extIcc T (w_n n) t, dv₀ t⟫_ℝ +
                    (phiConj hΦ (extIcc T (w_n n) t) - phiConj hΦ (g_k t)) := by
                  dsimp [f_g, f_n]; rw [inner_sub_left]; ring
                rw [hdiff]; have hi1 : ⟪g_k t - extIcc T (w_n n) t, dv₀ t⟫_ℝ ≤
                    a * ‖extIcc T (w_n n) t - g_k t‖ := (real_inner_le_norm _ _).trans
                  ((mul_le_mul (by rw [norm_sub_rev]) ht (norm_nonneg _) (norm_nonneg _)).trans_eq
                    (mul_comm _ _))
                have hi2 : phiConj hΦ (extIcc T (w_n n) t) - phiConj hΦ (g_k t) ≤
                    a * ‖extIcc T (w_n n) t - g_k t‖ :=
                  (Real.norm_eq_abs _ ▸ le_abs_self _).trans (hconj_lip _ _)
                linarith)
            rw [intervalIntegral.integral_sub hf_g_int hf_n_int,
              intervalIntegral.integral_const_mul] at hle
            have hmul := mul_lt_mul_of_pos_left hn (by positivity : 0 < 2 * a)
            have heq_eps : 2 * a * (ε / (4 * a)) = ε / 2 := by field_simp [ha_pos.ne']; ring
            linarith
          have hfg_ge : (∫ t in (0 : ℝ)..T, (Φ (r k • dv₀ t) - Φ 0)) ≤
              ∫ t in (0 : ℝ)..T, f_g t := by
            refine intervalIntegral_mono_ae_Ioc hT
              (intervalIntegrable_potential_sub hT hΦ.2.2.2.2.1 (hdv₀_int.smul (r k)) (hrk_le k))
              hf_g_int ?_
            filter_upwards [hdv₀_ae] with t ht
            have hle_ra : ‖r k • dv₀ t‖ ≤ r k * a := by
              rw [norm_smul, Real.norm_of_nonneg (hr_pos k).le]
              exact mul_le_mul_of_nonneg_left ht (hr_pos k).le
            have hy_ball : r k • dv₀ t ∈ Metric.ball 0 a := by
              rw [Metric.mem_ball, dist_zero_right]
              exact hle_ra.trans_lt (mul_lt_of_lt_one_left hΦ.1 (hr_lt1 k))
            have hgk_eq : g_k t = ϕ (r k • dv₀ t) := by dsimp [g_k]; rw [hρk_id _ hle_ra]
            have hsub_ge := phi_sub_ge_inner hΦ hy_ball (Metric.mem_closedBall_self hΦ.1.le)
            rw [zero_sub, inner_neg_right, real_inner_smul_right] at hsub_ge
            have hphi0_le := phi_zero_le hΦ (Metric.ball_subset_closedBall hy_ball)
            have hinner_nn : 0 ≤ ⟪ϕ (r k • dv₀ t), dv₀ t⟫_ℝ :=
              nonneg_of_mul_nonneg_right (by linarith) (hr_pos k)
            change Φ (r k • dv₀ t) - Φ 0 ≤ ⟪g_k t, dv₀ t⟫_ℝ - (phiConj hΦ (g_k t) + Φ 0)
            rw [hgk_eq, phiConj_apply, phiInv_apply hΦ hy_ball, real_inner_smul_right]
            nlinarith [hr_lt1 k]
          have hL_eq : (⟪endRight hT (w_n n), endRight hT v⟫_ℝ -
              ⟪endLeft hT (w_n n), endLeft hT v⟫_ℝ -
              (∫ t in (0 : ℝ)..T, ⟪pathDeriv T (w_n n) t, extIcc T v t⟫_ℝ) -
              ∫ t in (0 : ℝ)..T, (phiConj hΦ (extIcc T (w_n n) t) + Φ 0)) =
              ∫ t in (0 : ℝ)..T, f_n t := by
            rw [← integral_inner_pathWeakDeriv_eq hT (hw_c1 n) hv]
            exact (intervalIntegral.integral_sub hfn1 (hconj_int (w_n n))).symm
          rw [hL_eq]; linarith [hk.1]
        · rw [psiFunctional_of_not_mem hv, top_le_iff]
          refine ereal_eq_top_of_forall fun R ↦ ?_
          have hex_gap : ∃ s₀ ∈ Set.Icc 0 T, ∃ t₀ ∈ Set.Icc 0 T,
              s₀ < t₀ ∧ a * (t₀ - s₀) < ‖extIcc T v t₀ - extIcc T v s₀‖ := by
            by_contra hall; push Not at hall
            refine hv (mem_admissibleSet_of_lipschitzOn_Icc hT_pos hΦ.1.le fun s hs t ht ↦ ?_)
            rcases lt_trichotomy s t with hst | rfl | hts
            · simpa [abs_of_pos (sub_pos.mpr hst)] using hall s hs t ht hst
            · simp
            · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hts), neg_sub]; exact hall t ht s hs hts
          obtain ⟨s₀, hs₀, t₀, ht₀, hst, hgap⟩ := hex_gap
          obtain ⟨w₀, hw₀_c1, hw₀_l, hw₀_r, hw₀_gt⟩ :=
            exists_bump_pairing_gt hT_pos hΦ.1.le hs₀ ht₀ hst hgap
          obtain ⟨xΦ, _, hmΦ⟩ := (isCompact_closedBall (0 : VecN N) a).exists_isMinOn
            ⟨(0 : VecN N), Metric.mem_closedBall_self hΦ.1.le⟩ hΦ.2.2.2.2.1
          let δ₀ : ℝ := (-∫ t in (0 : ℝ)..T, ⟪pathDeriv T w₀ t, extIcc T v t⟫_ℝ) -
            a * (∫ t in (0 : ℝ)..T, ‖extIcc T w₀ t‖)
          have hδ₀ : 0 < δ₀ := sub_pos.mpr hw₀_gt
          let c : ℝ := max 1 ((R + T * (-Φ xΦ + Φ 0) + 1) / δ₀)
          have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          refine le_trans ?_ (le_iSup (fun w : Test ↦ L w v) ⟨c • w₀, hw₀_c1.smul hT_pos c⟩)
          rw [EReal.coe_le_coe_iff]
          have hpair_c : (-∫ t in (0 : ℝ)..T, ⟪pathDeriv T (c • w₀) t, extIcc T v t⟫_ℝ) =
              c * (-∫ t in (0 : ℝ)..T, ⟪pathDeriv T w₀ t, extIcc T v t⟫_ℝ) := by
            have heq : Set.EqOn (fun t ↦ ⟪pathDeriv T (c • w₀) t, extIcc T v t⟫_ℝ)
                (fun t ↦ c * ⟪pathDeriv T w₀ t, extIcc T v t⟫_ℝ) (Set.uIcc 0 T) := fun t ht ↦ by
              dsimp only; rw [Set.uIcc_of_le hT] at ht
              rw [hw₀_c1.pathDeriv_smul hT_pos c ht, real_inner_smul_left]
            rw [intervalIntegral.integral_congr heq]
            change (-∫ t in (0 : ℝ)..T, c • ⟪pathDeriv T w₀ t, extIcc T v t⟫_ℝ) = _
            rw [intervalIntegral.integral_smul, smul_eq_mul]; ring
          have hconj_ub : (∫ t in (0 : ℝ)..T, (phiConj hΦ (extIcc T (c • w₀) t) + Φ 0)) ≤
              c * (a * (∫ t in (0 : ℝ)..T, ‖extIcc T w₀ t‖)) + T * (-Φ xΦ + Φ 0) := by
            have hint2 : IntervalIntegrable
                (fun t ↦ c * a * ‖extIcc T w₀ t‖ + (-Φ xΦ + Φ 0)) volume 0 T :=
              (((continuous_extIcc hT w₀).norm.const_mul (c * a)).add
                continuous_const).intervalIntegrable 0 T
            have hle := intervalIntegral_mono_ae_Ioc hT (hconj_int (c • w₀)) hint2
              (Filter.Eventually.of_forall fun t ↦ by
                rw [phiConj_apply, extIcc_smul, real_inner_smul_left]
                have hi :=
                  (real_inner_le_norm (extIcc T w₀ t) (phiInv hΦ (c • extIcc T w₀ t))).trans
                  (mul_le_mul_of_nonneg_left
                    (norm_phiInv_lt hΦ (c • extIcc T w₀ t)).le (norm_nonneg _))
                have hm : Φ xΦ ≤ Φ (phiInv hΦ (c • extIcc T w₀ t)) :=
                  hmΦ (phiInv_mem_closedBall hΦ (c • extIcc T w₀ t))
                nlinarith [hc_pos])
            have heq2 : (∫ t in (0 : ℝ)..T, (c * a * ‖extIcc T w₀ t‖ + (-Φ xΦ + Φ 0))) =
                c * (a * (∫ t in (0 : ℝ)..T, ‖extIcc T w₀ t‖)) + T * (-Φ xΦ + Φ 0) := by
              rw [intervalIntegral.integral_add
                (((continuous_extIcc hT w₀).norm.const_mul (c * a)).intervalIntegrable 0 T)
                (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const_mul]
              simp [smul_eq_mul]; ring
            linarith
          have hc_mul : R + T * (-Φ xΦ + Φ 0) + 1 ≤ c * δ₀ :=
            (div_le_iff₀ hδ₀).mp (le_max_right _ _)
          dsimp [δ₀] at hc_mul
          simp only [endRight_smul, endLeft_smul, hw₀_r, hw₀_l, smul_zero, inner_zero_left,
            sub_zero]
          linarith
      · rw [psiFunctional_def]; split_ifs with hv
        · rw [EReal.coe_le_coe_iff, ← integral_inner_pathWeakDeriv_eq hT w.2 hv]
          have hint_w := intervalIntegrable_inner_continuousOn hT
            (intervalIntegrable_pathWeakDeriv T a v) (continuous_extIcc hT w.1).continuousOn
          rw [← intervalIntegral.integral_sub hint_w (hconj_int w.1)]
          refine intervalIntegral_mono_ae_Ioc hT (hint_w.sub (hconj_int w.1))
            (intervalIntegrable_potential_sub hT hΦ.2.2.2.2.1
              (intervalIntegrable_pathWeakDeriv T a v) (norm_pathWeakDeriv_ae_le hΦ.1.le v)) ?_
          filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le v] with t ht
          have hfy := le_phiConj hΦ (extIcc T w.1 t) (by simpa using ht); linarith
        · exact le_top
    rw [hsup_eq]; exact lowerSemicontinuous_iSup hL_lsc

end Papers.arxiv_2406_09090
