module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.TravellingWaveProfile

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Verification, Interface Kinks, and Main Travelling-Wave Theorems

Distributional travelling-wave verification across `ℝ`, interface pressure-kink derivation, and
main existence and global uniqueness theorems under standard Lean axioms for multi-phenotype
segregated travelling fronts.

## Main declarations

- `isTravellingWaveODESolution_travellingWave`, `isWeakTWSolution_travellingWave`,
  `hasPressureKinks_travellingWavePressure`.
- `IsSegregatedTravellingWave`: complete predicate for segregated travelling-wave solutions of
  the heterogeneous cell-growth system.
- `segregated_travelling_wave_exists`, `segregated_travelling_wave_unique`: main existence,
  interface kink structure, and global uniqueness theorems for segregated travelling fronts.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3: `\label{th:theo1}`,
  Steps 1–8 of the proof of `\label{th:theo1}`, Remark 3, and Remark 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped intervalIntegral BigOperators

namespace Papers.arxiv_2412_08535

section WeakAndKinkVerification

variable {I : ℕ} {ω μ M : Fin I → ℝ} {α₁ pbar : ℝ} {G : ℝ → ℝ}

/-- Off the finite interface set `range z`, `(n, p)` satisfies `IsTravellingWaveODESolution`
pointwise on `ℝ \ range z`. -/
theorem isTravellingWaveODESolution_travellingWave (hI : 2 ≤ I)
    {α : Fin I → ℝ} (hα0 : α ⟨0, by omega⟩ = α₁) (hα_zero : ∀ i : Fin I, 0 < i.val → α i = 0)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    IsTravellingWaveODESolution ω μ α G (travellingWaveSpeed hI ω μ M α₁ pbar G)
      (univ \ range (travellingWaveInterfaces hI ω μ M α₁ pbar G))
      (travellingWaveDensity hI ω μ M α₁ pbar G)
      (travellingWavePressure hI ω μ M α₁ pbar G) := by
  set c := travellingWaveSpeed hI ω μ M α₁ pbar G
  set z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  set p := travellingWavePressure hI ω μ M α₁ pbar G
  set n := travellingWaveDensity hI ω μ M α₁ pbar G
  set i0 : Fin I := ⟨0, by omega⟩
  have hz_mono := travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hseg := isSegregatedDensity_travellingWaveDensity hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hcl := isClassicalTWOnOpen_travellingWave hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar
  rw [isTravellingWaveODESolution_iff]
  intro ζ ⟨_, hnot_range⟩
  have hne : ∀ k : Fin I, ζ ≠ z k := fun k hk ↦ hnot_range ⟨k, hk.symm⟩
  refine ⟨travellingWavePressure_eq_cellularPressure hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar ζ, ?_⟩
  rcases lt_or_gt_of_ne (hne ⟨I - 1, by omega⟩) with hlt_last | hgt_last
  · have hmem_u : ζ ∈ ⋃ k : Fin I, segHalfOpenInterval z k := by
      rw [iUnion_segHalfOpenInterval (by omega : 0 < I) hz_mono]; exact hlt_last.le
    obtain ⟨k, hk_half⟩ := Set.mem_iUnion.mp hmem_u
    have hk_open : ζ ∈ segOpenInterval z k := by
      rw [segHalfOpenInterval_def] at hk_half; rw [segOpenInterval_def]
      split_ifs at hk_half ⊢
      · exact ⟨hk_half.1, lt_of_le_of_ne hk_half.2 (hne k)⟩
      · exact lt_of_le_of_ne hk_half (hne k)
    have hdp_k : DifferentiableAt ℝ p ζ := by
      by_cases hk0 : k.val = 0
      · have hkeq : k = i0 := Fin.ext hk0
        rw [hkeq, segOpenInterval_zero (by omega : 0 < I)] at hk_open
        exact (hcl.1 ζ hk_open).2.1
      · exact (hcl.2 k (Nat.pos_of_ne_zero hk0) ζ hk_open).2.1
    refine ⟨hdp_k, fun i ↦ ?_⟩
    by_cases hik : i = k
    · subst hik
      by_cases hi0 : i.val = 0
      · have hieq : i = i0 := Fin.ext hi0
        rw [hieq] at hk_open ⊢
        rw [segOpenInterval_zero (by omega : 0 < I)] at hk_open
        obtain ⟨hdn, _, hdfl, hode⟩ := hcl.1 ζ hk_open
        exact ⟨hdn, hdfl, by simpa [i0, hα0] using hode⟩
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        obtain ⟨hdn, _, hdfl, hode⟩ := hcl.2 i hipos ζ hk_open
        exact ⟨hdn, hdfl, by rw [hode, hα_zero i hipos]; ring⟩
    · have hout : (segOpenInterval z k) ∈ 𝓝 ζ := (isOpen_segOpenInterval z k).mem_nhds hk_open
      have hni_ev : n i =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hout fun y hy ↦
          hseg.2.1 i y (not_mem_closure_segOpenInterval_of_mem_ne hz_mono (Ne.symm hik) hy)
      have hfl_ev : (fun y ↦ n i y * deriv p y) =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
        hni_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, zero_mul]
      have hd1 : HasDerivAt (n i) 0 ζ := (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq hni_ev
      have hd2 : HasDerivAt (fun y ↦ n i y * deriv p y) 0 ζ :=
        (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq hfl_ev
      exact ⟨hd1.differentiableAt, hd2.differentiableAt, by
        rw [hd1.deriv, hd2.deriv, hni_ev.self_of_nhds]; ring⟩
  · have hp_ev : p =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt_last) fun y hy ↦
        travellingWavePressure_eq_zero_of_ge hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar hy.le
    have hdp : HasDerivAt p 0 ζ := (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq hp_ev
    refine ⟨hdp.differentiableAt, fun i ↦ ?_⟩
    have hni_ev : n i =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt_last) fun y hy ↦
        hseg.eq_zero_of_gt_last (by omega : 0 < I) hz_mono hy i
    have hfl_ev : (fun y ↦ n i y * deriv p y) =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
      hni_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, zero_mul]
    have hd1 : HasDerivAt (n i) 0 ζ := (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq hni_ev
    have hd2 : HasDerivAt (fun y ↦ n i y * deriv p y) 0 ζ :=
      (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq hfl_ev
    exact ⟨hd1.differentiableAt, hd2.differentiableAt, by
      rw [hd1.deriv, hd2.deriv, hni_ev.self_of_nhds]; ring⟩

/-- Global distributional (weak) satisfaction of the travelling-wave ODEs across all of `ℝ`. -/
theorem isWeakTWSolution_travellingWave (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    IsWeakTWSolution hI (travellingWaveSpeed hI ω μ M α₁ pbar G) μ (fun q ↦ α₁ * G q)
      (travellingWaveDensity hI ω μ M α₁ pbar G)
      (travellingWavePressure hI ω μ M α₁ pbar G) := by
  set c := travellingWaveSpeed hI ω μ M α₁ pbar G
  set z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  set p := travellingWavePressure hI ω μ M α₁ pbar G
  set n := travellingWaveDensity hI ω μ M α₁ pbar G
  set i0 : Fin I := ⟨0, by omega⟩
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ i0) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ i0) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hdef0 : shootingDefect α₁ (μ i0) pbar G c (interfacePressure ω μ M c i0) = 0 := by
    simpa [coupledShootingDefect_def] using
      (travellingWaveSpeed_spec hI hα₁ (hμ i0) hpbar
        (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar).2
  have hp_cont := continuous_travellingWavePressure hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hcl := isClassicalTWOnOpen_travellingWave hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar
  intro φ hφ_c1 hφ_cs
  refine ⟨?_, fun i hi ↦ ?_⟩
  · let F0 : ℝ → ℝ := fun ζ ↦
      if ζ < 0 then (1 / ω i0) * (c * p ζ - μ i0 * rearFlux α₁ (μ i0) pbar G c (p ζ)) else 0
    have hF0_eq_neg : ∀ ζ < 0, F0 ζ = c * n i0 ζ + μ i0 * n i0 ζ * deriv p ζ := fun ζ hζ ↦ by
      have hp_ev : p =ᶠ[𝓝 ζ] rearPressure α₁ (μ i0) pbar G c (interfacePressure ω μ M c i0) :=
        Filter.eventually_of_mem (Iio_mem_nhds hζ) fun y hy ↦
          travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hy.le
      have hdp_eq : deriv p ζ = -rearFlux α₁ (μ i0) pbar G c (p ζ) / p ζ := by
        rw [hp_ev.deriv_eq, (hasDerivAt_rearPressure hα₁ (hμ i0) hpbar hc
          hG_diff hG_deriv hG_pbar hp₀ hζ).deriv, ← hp_ev.self_of_nhds]
      have hn0_eq : n i0 ζ = p ζ / ω i0 := by
        have hm : ζ ∈ segHalfOpenInterval z i0 := by
          rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
          rw [travellingWaveInterfaces_zero]; exact hζ.le
        dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_mem hm]
      have hpζ_ne : p ζ ≠ 0 := (travellingWavePressure_pos_of_lt hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar (hζ.trans (travellingWaveInterfaces_pos hI hα₁ hpbar hω hμ hM
          hG_diff hG_deriv hG_pbar (by simp; omega)))).ne'
      dsimp [F0]; rw [ite_eq_left hζ, hn0_eq, hdp_eq]; field_simp [(hω i0).ne', hpζ_ne]; ring
    have hF0_cont : Continuous F0 := by
      have hp_map_Ioc : MapsTo p (Iic 0) (Ioc 0 pbar) := fun ζ hζ ↦ by
        rw [show p ζ = _ from travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hζ]
        have hm := rearPressure_mem_Ico hα₁ (hμ i0) hpbar hc hG_diff hG_deriv hG_pbar hp₀ hζ
        exact ⟨hp₀.1.trans_le hm.1, hm.2.le⟩
      have hexpr_cont : ContinuousOn
          (fun ζ ↦ (1 / ω i0) * (c * p ζ - μ i0 * rearFlux α₁ (μ i0) pbar G c (p ζ))) (Iic 0) :=
        continuousOn_const.mul ((continuousOn_const.mul hp_cont.continuousOn).sub
          (continuousOn_const.mul ((continuousOn_rearFlux hα₁ (hμ i0) hpbar hc
            hG_diff hG_deriv hG_pbar).comp hp_cont.continuousOn hp_map_Ioc)))
      have hexpr_zero :
          (1 / ω i0) * (c * p 0 - μ i0 * rearFlux α₁ (μ i0) pbar G c (p 0)) = 0 := by
        have hp0_val : p 0 = interfacePressure ω μ M c i0 := by
          dsimp [p]; rw [travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G le_rfl,
            rearPressure_zero]
        rw [hp0_val]; rw [shootingDefect_def] at hdef0
        have hrf0 : rearFlux α₁ (μ i0) pbar G c (interfacePressure ω μ M c i0) =
            (c / μ i0) * interfacePressure ω μ M c i0 := by linarith
        rw [hrf0]; field_simp [(hμ i0).ne']; ring
      have hL : ContinuousOn F0 (Iic 0) := hexpr_cont.congr fun ζ hζ ↦ by
        rcases eq_or_lt_of_le hζ with rfl | hlt
        · simp only [F0, lt_irrefl, ↓reduceIte]; exact hexpr_zero.symm
        · simp only [F0, hlt, ↓reduceIte]
      have hR : ContinuousOn F0 (Ici 0) := (continuousOn_const (c := (0 : ℝ))).congr fun ζ hζ ↦ by
        simp only [F0, not_lt.mpr hζ, ↓reduceIte]
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact (hL x hx.le).continuousAt (Iic_mem_nhds hx)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hL 0 le_rfl, hR 0 le_rfl⟩
      · exact (hR x hx.le).continuousAt (Ici_mem_nhds hx)
    have hLHS_ae : (fun ζ ↦ (c * n i0 ζ + μ i0 * n i0 ζ * deriv p ζ) * deriv φ ζ) =ᵐ[volume]
        fun ζ ↦ F0 ζ * deriv φ ζ := by
      have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [h0] with ζ (hζ : ζ ≠ 0)
      rcases lt_or_gt_of_ne hζ with hlt | hgt
      · rw [hF0_eq_neg ζ hlt]
      · have hn0_z : n i0 ζ = 0 := by
          have hnm : ζ ∉ segHalfOpenInterval z i0 := by
            rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
            rw [travellingWaveInterfaces_zero]; exact not_le.mpr hgt
          dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_notMem hnm]
        simp [F0, not_lt.mpr hgt.le, hn0_z]
    have hdφ_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv_one
    have hdφ_cs : HasCompactSupport (deriv φ) := hφ_cs.deriv
    have hInt1_F0 : Integrable (fun ζ ↦ F0 ζ * deriv φ ζ) volume :=
      (hF0_cont.mul hdφ_cont).integrable_of_hasCompactSupport hdφ_cs.mul_left
    have hInt1 : Integrable (fun ζ ↦ (c * n i0 ζ + μ i0 * n i0 ζ * deriv p ζ) * deriv φ ζ)
        volume := hInt1_F0.congr hLHS_ae.symm
    let g0 : ℝ → ℝ := fun ζ ↦ α₁ * G (p ζ) * (p ζ / ω i0) * φ ζ
    have hg0_cont : Continuous g0 := by
      have hGp_cont : Continuous (fun ζ ↦ G (p ζ)) :=
        hG_diff.continuousOn.comp_continuous hp_cont fun ζ ↦
          (travellingWavePressure_mem_Ico hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar ζ).1
      exact ((continuous_const.mul hGp_cont).mul (hp_cont.div_const _)).mul hφ_c1.continuous
    have hg0_int : Integrable g0 volume :=
      hg0_cont.integrable_of_hasCompactSupport hφ_cs.mul_left
    have hRHS_eq_ind : (fun ζ ↦ α₁ * G (p ζ) * n i0 ζ * φ ζ) = Set.indicator (Iic 0) g0 := by
      ext ζ; by_cases hζ : ζ ≤ 0
      · have hm : ζ ∈ segHalfOpenInterval z i0 := by
          rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
          rw [travellingWaveInterfaces_zero]; exact hζ
        rw [Set.indicator_of_mem hζ]; dsimp [n, g0]; rw [travellingWaveDensity_def,
          Set.indicator_of_mem hm]
      · have hnm : ζ ∉ segHalfOpenInterval z i0 := by
          rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
          rw [travellingWaveInterfaces_zero]; exact hζ
        rw [Set.indicator_of_notMem hζ]; dsimp [n]; rw [travellingWaveDensity_def,
          Set.indicator_of_notMem hnm]; ring
    have hInt2 : Integrable (fun ζ ↦ α₁ * G (p ζ) * n i0 ζ * φ ζ) volume := by
      rw [hRHS_eq_ind]; exact hg0_int.indicator measurableSet_Iic
    refine ⟨hInt1, hInt2, ?_⟩
    obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      hφ_cs.isCompact.isBounded
    let A : ℝ := -(max R 0 + 1)
    have hA_neg : A < 0 := by dsimp [A]; linarith [le_max_right R 0]
    have hφ_out : ∀ ζ < -max R 0, φ ζ = 0 := fun ζ hζ ↦ by
      by_contra hne
      have hm := hR_sub (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_neg (by linarith [le_max_right R 0])] at hm
      linarith [le_max_left R 0]
    have hdφ_out : ∀ ζ < -max R 0, deriv φ ζ = 0 := fun ζ hζ ↦ by
      have hev : φ =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hζ) hφ_out
      rw [hev.deriv_eq, deriv_const]
    have hφ_A : φ A = 0 := hφ_out A (by dsimp [A]; linarith)
    have hLHS_set : ∫ ζ, F0 ζ * deriv φ ζ = ∫ ζ in Ioc A 0, F0 ζ * deriv φ ζ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      by_cases hm : ζ ∈ Ioc A 0
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]
        rcases le_or_gt ζ A with hle | hgt
        · dsimp only; rw [hdφ_out ζ (by dsimp [A] at hle; linarith), mul_zero]
        · have hpos : 0 < ζ := lt_of_not_ge fun hle0 ↦ hm ⟨hgt, hle0⟩
          simp [F0, not_lt.mpr hpos.le]
    have hRHS_set : ∫ ζ, α₁ * G (p ζ) * n i0 ζ * φ ζ = ∫ ζ in Ioc A 0, g0 ζ := by
      rw [hRHS_eq_ind, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      by_cases hm : ζ ∈ Ioc A 0
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm.2]
      · rw [Set.indicator_of_notMem hm]
        rcases le_or_gt ζ A with hle | hgt
        · by_cases h0 : ζ ≤ 0
          · rw [Set.indicator_of_mem h0]; dsimp [g0]
            rw [hφ_out ζ (by dsimp [A] at hle; linarith), mul_zero]
          · rw [Set.indicator_of_notMem h0]
        · have hpos : 0 < ζ := lt_of_not_ge fun hle0 ↦ hm ⟨hgt, hle0⟩
          rw [Set.indicator_of_notMem (not_le.mpr hpos)]
    rw [MeasureTheory.integral_congr_ae hLHS_ae, hLHS_set, hRHS_set,
      ← intervalIntegral.integral_of_le hA_neg.le, ← intervalIntegral.integral_of_le hA_neg.le]
    have hH_deriv : ∀ ζ ∈ Ioo A 0,
        HasDerivAt (fun y ↦ F0 y * φ y) (-g0 ζ + F0 ζ * deriv φ ζ) ζ := fun ζ hζ ↦ by
      obtain ⟨hdn, _, hdfl, hode⟩ := hcl.1 ζ (by
        rw [travellingWaveInterfaces_zero]; exact hζ.2)
      have hF_ev : F0 =ᶠ[𝓝 ζ]
          (fun y ↦ c * n i0 y) + (fun y ↦ μ i0 * (n i0 y * deriv p y)) :=
        Filter.eventually_of_mem (Iio_mem_nhds hζ.2) fun y hy ↦ by
          dsimp only [Pi.add_apply]; rw [hF0_eq_neg y hy]; ring
      have hdF : HasDerivAt F0 (-(α₁ * G (p ζ) * n i0 ζ)) ζ :=
        (((hdn.hasDerivAt.const_mul c).add
          (hdfl.hasDerivAt.const_mul (μ i0))).congr_of_eventuallyEq hF_ev).congr_deriv
          (by dsimp only at hode; linarith)
      have hdφ_at : HasDerivAt φ (deriv φ ζ) ζ :=
        ((hφ_c1.differentiable (by simp)).differentiableAt).hasDerivAt
      have hn0_eq : n i0 ζ = p ζ / ω i0 := by
        have hm : ζ ∈ segHalfOpenInterval z i0 := by
          rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
          rw [travellingWaveInterfaces_zero]; exact hζ.2.le
        dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_mem hm]
      exact (hdF.mul hdφ_at).congr_deriv (by dsimp [g0]; rw [hn0_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA_neg.le
      (hF0_cont.mul hφ_c1.continuous).continuousOn hH_deriv
      ((hg0_cont.neg.add (hF0_cont.mul hdφ_cont)).intervalIntegrable A 0)
    have hF0_zero : F0 0 = 0 := by simp [F0]
    dsimp only [Pi.mul_apply] at hftc
    rw [hF0_zero, zero_mul, hφ_A, mul_zero, sub_self,
      intervalIntegral.integral_add
        ((show Continuous (fun y ↦ -g0 y) from hg0_cont.neg).intervalIntegrable A 0)
        ((show Continuous (fun y ↦ F0 y * deriv φ y) from
          hF0_cont.mul hdφ_cont).intervalIntegrable A 0),
      intervalIntegral.integral_neg] at hftc
    linarith
  · set a := z ⟨i.val - 1, by omega⟩
    set b := z i
    have hprev_nn : 0 ≤ a := by
      dsimp [a, z]; rw [← travellingWaveInterfaces_zero hI ω μ M α₁ pbar G]
      exact (travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar).monotone (by change 0 ≤ i.val - 1; omega)
    have hae : (fun ζ ↦ (c * n i ζ + μ i * n i ζ * deriv p ζ) * deriv φ ζ) =ᵐ[volume] 0 := by
      have hexcl : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
      filter_upwards [hexcl] with ζ hζ
      have hneb : ζ ≠ b := fun h ↦ hζ (Set.mem_insert_iff.mpr (Or.inr h))
      by_cases hm : ζ ∈ segHalfOpenInterval z i
      · rw [segHalfOpenInterval_pos z hi] at hm
        have hoo : ζ ∈ Ioo a b := ⟨hm.1, lt_of_le_of_ne hm.2 hneb⟩
        have hooF : ζ ∈ Ioo (interfacePos ω μ M c ⟨i.val - 1, by omega⟩)
            (interfacePos ω μ M c i) := by simpa [a, b, z, travellingWaveInterfaces_def] using hoo
        have hdp_eq : deriv p ζ = -c / μ i :=
          ((hasDerivAt_rightPressure_on_Ioo hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hi
            hooF).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hoo.1 hoo.2)
              fun u hu ↦ travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G
                (hprev_nn.trans hu.1.le))).deriv
        rw [hdp_eq]; have hμi : μ i ≠ 0 := (hμ i).ne'; change _ = (0 : ℝ); field_simp [hμi]; ring
      · dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_notMem hm]; simp
    exact ⟨(integrable_zero ℝ ℝ volume).congr hae.symm, MeasureTheory.integral_eq_zero_of_ae hae⟩

/-- Interface kink condition `HasPressureKinks` for `travellingWavePressure`. -/
theorem hasPressureKinks_travellingWavePressure (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    HasPressureKinks (travellingWaveSpeed hI ω μ M α₁ pbar G) μ
      (travellingWaveInterfaces hI ω μ M α₁ pbar G)
      (travellingWavePressure hI ω μ M α₁ pbar G) := by
  set p := travellingWavePressure hI ω μ M α₁ pbar G
  have hp_cont := continuous_travellingWavePressure hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar
  have hGp_cont : ContinuousOn (fun ζ ↦ α₁ * G (p ζ)) (Icc (-1 : ℝ) 0) :=
    continuousOn_const.mul (hG_diff.continuousOn.comp hp_cont.continuousOn fun ζ _ ↦
      (travellingWavePressure_mem_Ico hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar ζ).1)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn hGp_cont
  exact hasPressureKinks_of_weakTW hI
    (travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
      (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar)
    hω hμ (travellingWaveInterfaces_zero hI ω μ M α₁ pbar G)
    (travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar)
    hp_cont
    (fun ζ ↦ by
      dsimp [p]
      rw [travellingWavePressure_eq_cellularPressure hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar ζ, cellularPressure_def])
    (isSegregatedDensity_travellingWaveDensity hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar)
    (fun i hi ↦ integral_travellingWaveDensity hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar hi)
    (isClassicalTWOnOpen_travellingWave hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar)
    (isWeakTWSolution_travellingWave hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar)
    ⟨B, fun ζ hζ ↦ by simpa [Real.norm_eq_abs] using hB ζ hζ⟩

end WeakAndKinkVerification

/-! ### Main Segregated Travelling-Wave Predicate, Existence, and Uniqueness -/

/-- Complete solution predicate for segregated travelling waves `(c, z, n, p)` of the
heterogeneous cell-growth continuum system with interface positions `0 = z_0 < z_1 < ... < z_{I-1}`,
prescribed positive masses `M_i` (`i > 0`), constitutive pressure `p = ∑ ω_i n_i`, far-field
homeostatic limit `p(-∞) = pbar`, positivity and strict monotonicity of `p` on `(-∞, z_{I-1})`,
classical satisfaction on each open support interval, and global distributional satisfaction on `ℝ`.
-/
@[expose] def IsSegregatedTravellingWave {I : ℕ} (hI : 2 ≤ I) (ω μ α : Fin I → ℝ) (G : ℝ → ℝ)
    (pbar : ℝ) (M : Fin I → ℝ) (c : ℝ) (z : Fin I → ℝ)
    (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  0 < c ∧
  z ⟨0, by omega⟩ = 0 ∧ StrictMono z ∧
  IsSegregatedDensity z n ∧
  (∀ (i : Fin I), 0 < i.val → ∫ ζ in z ⟨i.val - 1, by omega⟩..z i, n i ζ = M i) ∧
  (∀ ζ : ℝ, p ζ = cellularPressure ω (fun i ↦ n i ζ)) ∧
  Continuous p ∧ Tendsto p atBot (𝓝 pbar) ∧
  (∀ ζ < z ⟨I - 1, by omega⟩, 0 < p ζ) ∧ StrictAntiOn p (Iio (z ⟨I - 1, by omega⟩)) ∧
  IsClassicalTWOnOpen hI c μ (fun q ↦ α ⟨0, by omega⟩ * G q) z n p ∧
  IsWeakTWSolution hI c μ (fun q ↦ α ⟨0, by omega⟩ * G q) n p

@[simp, grind =]
theorem isSegregatedTravellingWave_iff {I : ℕ} (hI : 2 ≤ I) (ω μ α : Fin I → ℝ) (G : ℝ → ℝ)
    (pbar : ℝ) (M : Fin I → ℝ) (c : ℝ) (z : Fin I → ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) :
    IsSegregatedTravellingWave hI ω μ α G pbar M c z n p ↔
      0 < c ∧
      z ⟨0, by omega⟩ = 0 ∧ StrictMono z ∧
      IsSegregatedDensity z n ∧
      (∀ (i : Fin I), 0 < i.val → ∫ ζ in z ⟨i.val - 1, by omega⟩..z i, n i ζ = M i) ∧
      (∀ ζ : ℝ, p ζ = cellularPressure ω (fun i ↦ n i ζ)) ∧
      Continuous p ∧ Tendsto p atBot (𝓝 pbar) ∧
      (∀ ζ < z ⟨I - 1, by omega⟩, 0 < p ζ) ∧ StrictAntiOn p (Iio (z ⟨I - 1, by omega⟩)) ∧
      IsClassicalTWOnOpen hI c μ (fun q ↦ α ⟨0, by omega⟩ * G q) z n p ∧
      IsWeakTWSolution hI c μ (fun q ↦ α ⟨0, by omega⟩ * G q) n p := by rfl

/-- **Main Existence and Kink-Structure Theorem for Segregated Travelling Waves**: under the
standing growth, proliferation-rate, weight, and strictly increasing mobility assumptions, for any
positive cell masses `M_i > 0` (`0 < i.val`) there exist strictly increasing interface positions
`0 = z_0 < z_1 < ... < z_{I - 1}`, wave speed `c > 0`, segregated density components `n`, and
cellular pressure `p` solving the travelling-wave problem both classically on `ℝ \ range z` (and
on each open support interval) and distributionally across `ℝ`, satisfying the origin-pressure
formula and exhibiting genuine non-differentiable flux-preserving kinks with strictly smaller
right-hand slope magnitude at every interior interface `z_0, ..., z_{I - 2}`. -/
theorem segregated_travelling_wave_exists {I : ℕ} (hI : 2 ≤ I)
    {ω μ α M : Fin I → ℝ} {pbar : ℝ} {G : ℝ → ℝ}
    (hω : ∀ i : Fin I, 0 < ω i)
    (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0)
    (hα0 : 0 < α ⟨0, by omega⟩)
    (hα_zero : ∀ i : Fin I, 0 < i.val → α i = 0)
    (hμ0 : 0 < μ ⟨0, by omega⟩)
    (hμ_mono : StrictMono μ)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i) :
    ∃ (z : Fin I → ℝ) (c : ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ),
      (∀ i : Fin I, 0 < i.val → 0 < z i) ∧
      IsSegregatedTravellingWave hI ω μ α G pbar M c z n p ∧
      IsTravellingWaveODESolution ω μ α G c (univ \ range z) n p ∧
      p 0 = √(2 * c * ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ 0 < j.val), (ω j / μ j) * M j) ∧
      HasPressureKinks c μ z p ∧
      (∀ (i : Fin I) (hi : i.val + 1 < I),
        -μ ⟨i.val + 1, hi⟩ * derivWithin p (Ioi (z i)) (z i) = c ∧
        -μ i * derivWithin p (Iio (z i)) (z i) = c ∧
        ¬ DifferentiableAt ℝ p (z i) ∧
        |derivWithin p (Ioi (z i)) (z i)| < |derivWithin p (Iio (z i)) (z i)|) := by
  have hμ : ∀ i : Fin I, 0 < μ i := fun i ↦
    lt_of_lt_of_le hμ0 (hμ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
  let α₁ := α ⟨0, by omega⟩
  let c := travellingWaveSpeed hI ω μ M α₁ pbar G
  let z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  let n := travellingWaveDensity hI ω μ M α₁ pbar G
  let p := travellingWavePressure hI ω μ M α₁ pbar G
  have hc_pos := travellingWaveSpeed_pos hI hα0 hμ0 hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hkinks := hasPressureKinks_travellingWavePressure hI hα0 hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  refine ⟨z, c, n, p,
    fun i hi ↦ travellingWaveInterfaces_pos hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar hi,
    ⟨hc_pos, travellingWaveInterfaces_zero hI ω μ M α₁ pbar G,
     travellingWaveInterfaces_strictMono hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     isSegregatedDensity_travellingWaveDensity hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     fun i hi ↦ integral_travellingWaveDensity hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar hi,
     travellingWavePressure_eq_cellularPressure hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     continuous_travellingWavePressure hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     tendsto_travellingWavePressure_atBot hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     fun _ hζ ↦ travellingWavePressure_pos_of_lt hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar hζ,
     (strictAntiOn_travellingWavePressure hI hα0 hpbar hω hμ hM
       hG_diff hG_deriv hG_pbar).mono Iio_subset_Iic_self,
     isClassicalTWOnOpen_travellingWave hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar,
     isWeakTWSolution_travellingWave hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar⟩,
    isTravellingWaveODESolution_travellingWave hI rfl hα_zero hα0 hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar,
    (travellingWavePressure_zero hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar).2,
    hkinks,
    fun i hi ↦ ?_⟩
  have hμlt : μ i < μ ⟨i.val + 1, hi⟩ := hμ_mono (by change i.val < i.val + 1; omega)
  exact ⟨hkinks.neg_mul_derivWithin_Ioi hi (hμ ⟨i.val + 1, hi⟩).ne',
    hkinks.neg_mul_derivWithin_Iio hi (hμ i).ne',
    hkinks.not_differentiableAt hi hc_pos (hμ i) hμlt,
    hkinks.abs_derivWithin_Ioi_lt hi hc_pos (hμ i) hμlt⟩

/-- **Global Uniqueness of Segregated Travelling Waves**: any segregated travelling-wave solution
`(c, z, n, p)` has wave speed `c = travellingWaveSpeed ...`, interface positions
`z = travellingWaveInterfaces ...`, pressure `p = travellingWavePressure ...` everywhere on `ℝ`,
and density `n i` equal to `travellingWaveDensity ... i` on `segOpenInterval z i` and at every
point outside `range z`. -/
theorem segregated_travelling_wave_unique {I : ℕ} (hI : 2 ≤ I)
    {ω μ α M : Fin I → ℝ} {pbar : ℝ} {G : ℝ → ℝ}
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0)
    (hα0 : 0 < α ⟨0, by omega⟩)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    {c : ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hsol : IsSegregatedTravellingWave hI ω μ α G pbar M c z n p) :
    let α₁ := α ⟨0, by omega⟩
    c = travellingWaveSpeed hI ω μ M α₁ pbar G ∧
    z = travellingWaveInterfaces hI ω μ M α₁ pbar G ∧
    p = travellingWavePressure hI ω μ M α₁ pbar G ∧
    (∀ i : Fin I, EqOn (n i) (travellingWaveDensity hI ω μ M α₁ pbar G i)
      (segOpenInterval z i)) ∧
    (∀ ζ ∉ range z, ∀ i : Fin I, n i ζ = travellingWaveDensity hI ω μ M α₁ pbar G i ζ) := by
  intro α₁
  obtain ⟨hc, hz0, hz, hn, hmass, hp_cell, hp_cont, hp_bot, hp_pos_lt, hp_anti, hcl, hweak⟩ := hsol
  have hp_eq : ∀ ζ : ℝ, p ζ = ∑ i : Fin I, ω i * n i ζ := fun ζ ↦ by
    rw [hp_cell ζ, cellularPressure_def]
  have hz_last_pos : 0 < z ⟨I - 1, by omega⟩ := by
    rw [← hz0]; exact hz (by change 0 < I - 1; omega)
  have hp_nn_Icc : ∀ ζ ∈ Icc (-1 : ℝ) 0, 0 ≤ p ζ := fun ζ hζ ↦
    (hp_pos_lt ζ (hζ.2.trans_lt hz_last_pos)).le
  have hGp_cont : ContinuousOn (fun ζ ↦ α₁ * G (p ζ)) (Icc (-1 : ℝ) 0) :=
    continuousOn_const.mul (hG_diff.continuousOn.comp hp_cont.continuousOn hp_nn_Icc)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn hGp_cont
  have hkinks := hasPressureKinks_of_weakTW hI hc hω hμ hz0 hz hp_cont hp_eq hn hmass hcl hweak
    ⟨B, fun ζ hζ ↦ by simpa [Real.norm_eq_abs] using hB ζ hζ⟩
  obtain ⟨hboth, hright⟩ := eq_interfacePressure_and_interfacePos hI hc
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hz0 hz hp_cont hp_eq hn hmass hcl hweak
  have hrear : IsRearTWProfile α₁ (μ ⟨0, by omega⟩) pbar G c p := by
    refine ⟨hp_cont.continuousOn, hp_pos_lt 0 hz_last_pos,
      hp_anti.mono fun y (hy : y ≤ 0) ↦ hy.trans_lt hz_last_pos, hp_bot, fun ζ hζ ↦ ?_, ?_⟩
    · have hζ0 : ζ < z ⟨0, by omega⟩ := hz0.symm ▸ hζ
      obtain ⟨hdn, hdp, hdfl, _⟩ := hcl.1 ζ hζ0
      have hpp_ev : (fun y ↦ p y * deriv p y) =ᶠ[𝓝 ζ]
          fun y ↦ ω ⟨0, by omega⟩ * (n ⟨0, by omega⟩ y * deriv p y) :=
        Filter.eventually_of_mem (Iio_mem_nhds hζ0) fun y hy ↦ by
          dsimp only
          rw [hn.pressure_eq_mul_on_segOpenInterval hz hp_eq
            (by rw [segOpenInterval_zero (by omega : 0 < I)]; exact hy), mul_assoc]
      exact ⟨hdp, ((hdfl.hasDerivAt.const_mul _).congr_of_eventuallyEq hpp_ev).differentiableAt,
        hcl.pressure_ode_zero hz hn hp_eq hζ0⟩
    · have hk0 := (hkinks ⟨0, by omega⟩ (by dsimp; omega)).1
      rwa [hz0] at hk0
  obtain ⟨hp0_mem, hdef_zero, hleft⟩ := eq_rearPressure_of_isRearTWProfile
    hα0 (hμ ⟨0, by omega⟩) hpbar hc hG_diff hG_deriv hG_pbar hrear
  have hp0_eq : p 0 = interfacePressure ω μ M c ⟨0, by omega⟩ := by
    rw [← hz0]; exact (hboth ⟨0, by omega⟩).1
  have hc_lt_crit : c < criticalWaveSpeed hI ω μ M pbar := by
    have hlt_pbar : interfacePressure ω μ M c ⟨0, by omega⟩ < pbar := hp0_eq ▸ hp0_mem.2
    rw [← interfacePressure_zero_criticalWaveSpeed hI hpbar.le
      (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM] at hlt_pbar
    by_contra hnot; push Not at hnot
    exact not_le_of_gt hlt_pbar ((interfacePressure_zero_strictMonoOn hI
      (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM).monotoneOn
      (criticalWaveSpeed_pos hI hpbar (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM).le hc.le hnot)
  have hc_eq : c = travellingWaveSpeed hI ω μ M α₁ pbar G :=
    eq_travellingWaveSpeed_of_coupledShootingDefect_zero hI hα0 (hμ ⟨0, by omega⟩) hpbar
      (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
      ⟨hc, hc_lt_crit⟩ (by rw [coupledShootingDefect_def, ← hp0_eq]; exact hdef_zero)
  have hz_eq : z = travellingWaveInterfaces hI ω μ M α₁ pbar G := by
    ext i; rw [(hboth i).2, hc_eq, travellingWaveInterfaces_def]
  have hp_eq_tw : p = travellingWavePressure hI ω μ M α₁ pbar G := by
    ext ζ; rcases le_or_gt ζ 0 with hle | hgt
    · rw [hleft hle, hp0_eq, hc_eq, travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hle]
    · rw [hright ζ hgt.le, hc_eq, travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G hgt.le]
  have hn_open : ∀ i : Fin I, EqOn (n i) (travellingWaveDensity hI ω μ M α₁ pbar G i)
      (segOpenInterval z i) := fun i ζ hζ ↦ by
    have h1 := hn.pressure_eq_mul_on_segOpenInterval hz hp_eq hζ
    have hn_val : n i ζ = p ζ / ω i := by rw [h1, mul_div_cancel_left₀ _ (hω i).ne']
    have hhalf : ζ ∈ segHalfOpenInterval (travellingWaveInterfaces hI ω μ M α₁ pbar G) i := by
      rw [← hz_eq]; rw [segOpenInterval_def] at hζ; rw [segHalfOpenInterval_def]
      split_ifs at hζ ⊢ <;> [exact Ioo_subset_Ioc_self hζ; exact Iio_subset_Iic_self hζ]
    rw [hn_val, hp_eq_tw, travellingWaveDensity_def, Set.indicator_of_mem hhalf]
  refine ⟨hc_eq, hz_eq, hp_eq_tw, hn_open, fun ζ hnot i ↦ ?_⟩
  by_cases hmem : ζ ∈ segOpenInterval z i
  · exact hn_open i hmem
  · have hnot_cl : ζ ∉ closure (segOpenInterval z i) := by
      rw [closure_segOpenInterval hz]; rw [segOpenInterval_def] at hmem
      split_ifs with hipos
      · simp only [hipos, dite_true] at hmem; intro hcl
        have h1 : ζ ≠ z ⟨i.val - 1, by omega⟩ := fun h ↦ hnot ⟨_, h.symm⟩
        have h2 : ζ ≠ z i := fun h ↦ hnot ⟨i, h.symm⟩
        exact hmem ⟨lt_of_le_of_ne hcl.1 h1.symm, lt_of_le_of_ne hcl.2 h2⟩
      · simp only [hipos, dite_false] at hmem; intro hcl
        exact hmem (lt_of_le_of_ne hcl fun h ↦ hnot ⟨i, h.symm⟩)
    have hnot_half : ζ ∉ segHalfOpenInterval (travellingWaveInterfaces hI ω μ M α₁ pbar G) i := by
      rw [← hz_eq]; intro hhalf; apply hnot_cl
      rw [segHalfOpenInterval_def] at hhalf; rw [closure_segOpenInterval hz]
      split_ifs at hhalf ⊢ <;> [exact Ioc_subset_Icc_self hhalf; exact hhalf]
    rw [hn.2.1 i ζ hnot_cl, travellingWaveDensity_def, Set.indicator_of_notMem hnot_half]

end Papers.arxiv_2412_08535
