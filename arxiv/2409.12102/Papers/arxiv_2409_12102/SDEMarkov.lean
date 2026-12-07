module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12102.SDEPicardIteration
public import Papers.arxiv_2409_12102.SDEShift

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Markov Property and Diffusion-Process Conclusion for General Nonlinear SDEs (Theorem 2.5)

This module proves that under the hypotheses of Theorem 2.5 (`arXiv:2409.12102v1`, §2.4,
`ch2-preliminaries.tex:175-179, 232-240`) together with joint independence of future Brownian
increments (`multiBrownianFutureSigma W s` independent of `ℱ s`), every strong `L²` solution
`X` of $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ is a **Markov process** (and hence a
**diffusion process**, having almost surely continuous sample paths) both with respect to the
ambient filtration `ℱ` and with respect to its own natural filtration `Filtration.natural X`.

## Main declarations

- **Canonical Wiener space future-increment independence**:
  `indep_multiBrownianFutureSigma_multiWiener`.
- **Markov & diffusion-process theorems**: `isMarkovProcess_of_isSDESolution`,
  `isDiffusionProcess_of_isSDESolution`, `isDiffusionProcess_natural_of_isSDESolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 3. Canonical Wiener Space Future-Increment Independence -/

section MultiWienerFuture

/-- On `MultiWienerSpace (Fin M)` with `multiWienerFiltration (Fin M)`, the joint post-`s`
Brownian increments `multiBrownianFutureSigma (multiWienerCoord (κ := Fin M)) s` are independent
of `multiWienerFiltration (Fin M) s` for every `s : ℝ≥0`. -/
theorem indep_multiBrownianFutureSigma_multiWiener (M : ℕ) (s : ℝ≥0) :
    Indep (multiBrownianFutureSigma (multiWienerCoord (κ := Fin M)) s)
      (multiWienerFiltration (Fin M) s) (multiWienerMeasure (Fin M)) := by
  let m₁ : Fin M → MeasurableSpace SingleWienerSpace := fun _ ↦
    MeasurableSpace.comap
      (fun w : SingleWienerSpace ↦ fun u : ℝ≥0 ↦
        gluedWienerProcess (s + u) w - gluedWienerProcess s w)
      inferInstance
  let m₂ : Fin M → MeasurableSpace SingleWienerSpace := fun _ ↦ singleWienerFiltration s
  have hm₁ : ∀ k, m₁ k ≤ (inferInstance : MeasurableSpace SingleWienerSpace) := fun _ ↦
    (measurable_pi_iff.mpr fun u ↦
      (measurable_gluedWienerProcess (s + u)).sub (measurable_gluedWienerProcess s)).comap_le
  have hm₂ : ∀ k, m₂ k ≤ (inferInstance : MeasurableSpace SingleWienerSpace) := fun _ ↦
    singleWienerFiltration.le s
  have hind : ∀ k, Indep (m₁ k) (m₂ k) stdWienerInfinitePi := fun _ ↦
    isFilteredPreBrownianReal_singleGluedWiener.indep_shift s
  have hmain := indep_iSup_comap_multiWienerMeasure m₁ m₂ hm₁ hm₂ hind
  have hle : multiBrownianFutureSigma (multiWienerCoord (κ := Fin M)) s ≤
      ⨆ k : Fin M, (m₁ k).comap (fun ω : MultiWienerSpace (Fin M) ↦ ω k) := by
    refine iSup_le fun k ↦ iSup_le fun u ↦ ?_
    refine le_iSup_of_le k ?_
    have hcomp : Measurable[m₁ k]
        (fun w (u : ℝ≥0) ↦ gluedWienerProcess (s + u) w - gluedWienerProcess s w) :=
      measurable_iff_comap_le.mpr le_rfl
    have hcomp_u : Measurable[(m₁ k).comap (fun ω : MultiWienerSpace (Fin M) ↦ ω k)]
        (fun ω ↦ gluedWienerProcess (s + u) (ω k) - gluedWienerProcess s (ω k)) :=
      ((measurable_pi_apply u).comp hcomp).comp (measurable_iff_comap_le.mpr le_rfl)
    exact hcomp_u.comap_le
  exact indep_of_indep_of_le_left hmain hle

end MultiWienerFuture

/-! ### 4. Markov Property and Diffusion-Process Conclusion for General Nonlinear SDEs -/

section MarkovProperty

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}

private def shiftedBrownianFiltration
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (s : ℝ≥0) :
    Filtration ℝ≥0 mΩ where
  seq u := ⨆ m : Fin M, ⨆ r : ℝ≥0, ⨆ (_ : r ≤ u),
    MeasurableSpace.comap (fun ω ↦ W m (s + r) ω - W m s ω) inferInstance
  mono' u v huv := iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun hru ↦
    le_iSup_of_le (hru.trans huv) le_rfl
  le' u := iSup₂_le fun m r ↦ iSup_le fun _ ↦ by
    have hsub : Measurable (fun ω ↦ W m (s + r) ω - W m s ω) :=
      (((hW m).adapted (s + r)).mono (ℱ.le _) le_rfl).sub
        (((hW m).adapted s).mono (ℱ.le _) le_rfl)
    exact hsub.comap_le

private lemma shiftedBrownianFiltration_le_shiftedFiltration
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (s u : ℝ≥0) :
    shiftedBrownianFiltration hW s u ≤ shiftedFiltration ℱ s u :=
  iSup₂_le fun m r ↦ iSup_le fun hru ↦ by
    have hm1 : Measurable[ℱ (s + u)] (fun ω ↦ W m (s + r) ω) :=
      ((hW m).adapted (s + r)).mono (ℱ.mono (by gcongr : s + r ≤ s + u)) le_rfl
    have hm2 : Measurable[ℱ (s + u)] (fun ω ↦ W m s ω) :=
      ((hW m).adapted s).mono (ℱ.mono le_self_add) le_rfl
    have hsub : Measurable[ℱ (s + u)] (fun ω ↦ W m (s + r) ω - W m s ω) := hm1.sub hm2
    simpa only [shiftedFiltration_apply] using hsub.comap_le

private lemma shiftedBrownianFiltration_le_future
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (s u : ℝ≥0) :
    shiftedBrownianFiltration hW s u ≤ multiBrownianFutureSigma W s :=
  iSup₂_le fun m r ↦ iSup_le fun _ ↦ le_iSup_of_le m (le_iSup_of_le r le_rfl)

private lemma isFilteredPreBrownianReal_shiftedBrownianFiltration
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (s : ℝ≥0) (m : Fin M) :
    IsFilteredPreBrownianReal (shiftedBrownianFiltration hW s)
      (fun u ω ↦ W m (s + u) ω - W m s ω) P := by
  refine ⟨((hW m).shift s).toIsPreBrownianReal, fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · have hm : Measurable[shiftedBrownianFiltration hW s u]
        (fun ω ↦ W m (s + u) ω - W m s ω) :=
      measurable_iff_comap_le.mpr
        (le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le (le_rfl : u ≤ u) le_rfl)))
    exact hm
  · exact indep_of_indep_of_le_right (((hW m).shift s).indep_sub huv)
      (shiftedBrownianFiltration_le_shiftedFiltration hW s u)

private lemma hasSDELinearGrowth_shift {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C : ℝ}
    (hgrowth : HasSDELinearGrowth b σ C) (s : ℝ≥0) :
    HasSDELinearGrowth (fun u y ↦ b (s + u) y) (fun u y ↦ σ (s + u) y) C :=
  hasSDELinearGrowth_iff.mpr fun u y ↦ (hasSDELinearGrowth_iff.mp hgrowth) (s + u) y

private lemma hasSDELipschitz_shift {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {D : ℝ}
    (hlip : HasSDELipschitz b σ D) (s : ℝ≥0) :
    HasSDELipschitz (fun u y ↦ b (s + u) y) (fun u y ↦ σ (s + u) y) D :=
  hasSDELipschitz_iff.mpr fun u y z ↦ (hasSDELipschitz_iff.mp hlip) (s + u) y z

private lemma stronglyMeasurable_sdePicardLimit_future [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (s : ℝ≥0) (y : Fin N → ℝ) (t : ℝ≥0) :
    StronglyMeasurable[multiBrownianFutureSigma W s]
      (fun ω ↦ sdePicardLimit (shiftedBrownianFiltration hW s)
        (fun m u ω ↦ W m (s + u) ω - W m s ω) P
        (isFilteredPreBrownianReal_shiftedBrownianFiltration hW s)
        (fun u z ↦ b (s + u) z) (fun u z ↦ σ (s + u) z) (fun _ ↦ y) t ω) := by
  let ℱs := shiftedBrownianFiltration hW s
  let Ws : Fin M → ℝ≥0 → Ω → ℝ := fun m u ω ↦ W m (s + u) ω - W m s ω
  let hWs := isFilteredPreBrownianReal_shiftedBrownianFiltration hW s
  let bs : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) := fun u z ↦ b (s + u) z
  let σs : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ := fun u z ↦ σ (s + u) z
  have hWs_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun u ↦ Ws m u ω) := fun m ↦ by
    filter_upwards [hW_cont m] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  have hbs_meas : Measurable (Function.uncurry bs) :=
    hb_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hσs_meas : Measurable (Function.uncurry σs) :=
    hσ_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  let _ : MeasurableSpace Ω := multiBrownianFutureSigma W s
  have hcoord (i : Fin N) : StronglyMeasurable[multiBrownianFutureSigma W s]
      (fun ω ↦ sdePicardLimit ℱs Ws P hWs bs σs (fun _ ↦ y) t ω i) := by
    simp_rw [sdePicardLimit_def]
    refine StronglyMeasurable.limUnder fun k ↦ ?_
    have hreg := (sdePicardIter_reg (hW := hWs) hWs_cont hbs_meas hσs_meas
      (hasSDELinearGrowth_shift hgrowth s) (X₀ := fun _ ↦ y)
      (fun _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩) k).1 i
    exact (hreg.stronglyAdapted t).mono (shiftedBrownianFiltration_le_future hW s t)
  exact (measurable_pi_iff.mpr fun i ↦ (hcoord i).measurable).stronglyMeasurable

private lemma isSDESolution_sdePicardLimit_shifted [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C D : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (s : ℝ≥0) (y : Fin N → ℝ) :
    IsSDESolution (shiftedFiltration ℱ s)
      (fun m u ω ↦ W m (s + u) ω - W m s ω) P (fun m ↦ (hW m).shift s)
      (fun u z ↦ b (s + u) z) (fun u z ↦ σ (s + u) z) (fun _ ↦ y)
      (sdePicardLimit (shiftedBrownianFiltration hW s)
        (fun m u ω ↦ W m (s + u) ω - W m s ω) P
        (isFilteredPreBrownianReal_shiftedBrownianFiltration hW s)
        (fun u z ↦ b (s + u) z) (fun u z ↦ σ (s + u) z) (fun _ ↦ y)) := by
  let ℱs := shiftedBrownianFiltration hW s
  let Ws : Fin M → ℝ≥0 → Ω → ℝ := fun m u ω ↦ W m (s + u) ω - W m s ω
  let hWs := isFilteredPreBrownianReal_shiftedBrownianFiltration hW s
  let bs : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) := fun u z ↦ b (s + u) z
  let σs : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ := fun u z ↦ σ (s + u) z
  have hWs_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun u ↦ Ws m u ω) := fun m ↦ by
    filter_upwards [hW_cont m] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  have hbs_meas : Measurable (Function.uncurry bs) :=
    hb_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hσs_meas : Measurable (Function.uncurry σs) :=
    hσ_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hsol_s := isSDESolution_sdePicardLimit (hW := hWs) hWs_cont hbs_meas hσs_meas
    (hasSDELinearGrowth_shift hgrowth s) (hasSDELipschitz_shift hlip s)
    (X₀ := fun _ ↦ y) (fun _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩)
  set Y := sdePicardLimit ℱs Ws P hWs bs σs (fun _ ↦ y)
  have hle : ∀ u : ℝ≥0, ℱs u ≤ shiftedFiltration ℱ s u :=
    shiftedBrownianFiltration_le_shiftedFiltration hW s
  have hpred_le : ℱs.predictable ≤ (shiftedFiltration ℱ s).predictable := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := (shiftedFiltration ℱ s).predictable
    refine MeasurableSpace.generateFrom_le fun t ht ↦ ?_
    rcases ht with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨A, hle 0 _ hA, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨i, A, hle i _ hA, rfl⟩
  refine isSDESolution_iff.mpr fun i ↦ ?_
  have hYi := hsol_s.isMultiItoProcess i
  have hdiff_int (m : Fin M) :=
    itoIntegral_mono_filtration_indist hle (hWs m) ((hW m).shift s) (hWs_cont m)
      (hYi.brownianIntegrable_diff m)
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
    hYi.isStronglyPredictable_X.mono hpred_le, hYi.ae_continuous_X, hYi.memLp_X,
    ⟨hYi.brownianIntegrable_drift.isStronglyPredictable.mono hpred_le,
      hYi.brownianIntegrable_drift.memLp⟩,
    fun m ↦ (hdiff_int m).1, fun u ↦ ?_⟩
  filter_upwards [hYi.ae_eq u,
    ae_all_iff.mpr fun m : Fin M ↦ (hdiff_int m).2.ae_eq_eval u] with ω hω hito
  rw [hω]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ hito m

private lemma dist_le_vecEuclidNorm {N : ℕ} (y z : Fin N → ℝ) :
    dist y z ≤ vecEuclidNorm (y - z) := by
  rw [dist_pi_le_iff (vecEuclidNorm_nonneg _)]
  intro i
  rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs, vecEuclidNorm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ (y j - z j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma measurable_vecEuclidNorm {N : ℕ} : Measurable (vecEuclidNorm (N := N)) := by
  have hfun : (vecEuclidNorm (N := N)) = fun y ↦ Real.sqrt (∑ i : Fin N, (y i) ^ 2) := by
    ext y; exact vecEuclidNorm_def y
  rw [hfun]
  fun_prop

private lemma sq_setIntegral_le_integral_sq_mul_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} {g : Ω → ℝ}
    (hg : IntegrableOn g E P) (hg2 : IntegrableOn (fun ω ↦ g ω ^ 2) E P) :
    (∫ ω in E, g ω ∂P) ^ 2 ≤ (∫ ω in E, g ω ^ 2 ∂P) * P.real E := by
  let p : ℝ := P.real E
  let I : ℝ := ∫ ω in E, g ω ∂P
  let J : ℝ := ∫ ω in E, g ω ^ 2 ∂P
  by_cases hp0 : p = 0
  · have hp0' : (P E).toReal = 0 := hp0
    have hPE0 : P E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P E)).mp hp0').resolve_right (measure_ne_top P E)
    have hI0 : I = 0 := by simp [I, Measure.restrict_eq_zero.mpr hPE0]
    rw [show (∫ ω in E, g ω ∂P) = I from rfl, hI0, show P.real E = p from rfl, hp0]
    norm_num
  · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have h1 : IntegrableOn (fun ω ↦ p ^ 2 * g ω ^ 2) E P := hg2.const_mul _
    have h2 : IntegrableOn (fun ω ↦ 2 * p * I * g ω) E P := hg.const_mul _
    have h3 : IntegrableOn (fun _ω : Ω ↦ I ^ 2) E P :=
      integrableOn_const (measure_ne_top P _)
    have hsq_nn : 0 ≤ ∫ ω in E, (p * g ω - I) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand :
        (fun ω ↦ (p * g ω - I) ^ 2) =
          fun ω ↦ (p ^ 2 * g ω ^ 2 - 2 * p * I * g ω) + I ^ 2 := by
      ext ω; ring
    have hint_eq :
        ∫ ω in E, (p * g ω - I) ^ 2 ∂P =
          p ^ 2 * J - 2 * p * I ^ 2 + I ^ 2 * p := by
      have hsub12 : IntegrableOn (fun ω ↦ p ^ 2 * g ω ^ 2 - 2 * p * I * g ω) E P := h1.sub h2
      rw [hexpand,
        integral_add (f := fun ω ↦ p ^ 2 * g ω ^ 2 - 2 * p * I * g ω) (g := fun _ ↦ I ^ 2)
          hsub12 h3,
        integral_sub (f := fun ω ↦ p ^ 2 * g ω ^ 2) (g := fun ω ↦ 2 * p * I * g ω) h1 h2,
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      dsimp only [I, J, p]
      ring
    have hprod_nn : 0 ≤ p * (p * J - I ^ 2) := by linarith
    have hsub_nn : 0 ≤ p * J - I ^ 2 := nonneg_of_mul_nonneg_right hprod_nn hp_pos
    nlinarith

private lemma isMarkovProcess_lipschitz_of_isSDESolution [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hW_indep : ∀ s : ℝ≥0, Indep (multiBrownianFutureSigma W s) (ℱ s) P)
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ} {C D : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X)
    (s t : ℝ≥0) {f : (Fin N → ℝ) → ℝ} {L_f B_f : ℝ}
    (hL_nn : 0 ≤ L_f)
    (hf_lip : ∀ y z : Fin N → ℝ, |f y - f z| ≤ L_f * dist y z)
    (hf_bdd : ∀ y : Fin N → ℝ, |f y| ≤ B_f) :
    P[fun ω ↦ f (X (s + t) ω) | ℱ s] =ᵐ[P]
      P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] := by
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (L_f + 1), by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    calc |f z - f y| ≤ L_f * dist z y := hf_lip z y
      _ ≤ L_f * (ε / (L_f + 1)) := mul_le_mul_of_nonneg_left hz.le hL_nn
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        linarith
  have hf_meas : Measurable f := hf_cont.measurable
  let Ysol (y : Fin N → ℝ) : ℝ≥0 → Ω → Fin N → ℝ :=
    sdePicardLimit (shiftedBrownianFiltration hW s)
      (fun m u ω ↦ W m (s + u) ω - W m s ω) P
      (isFilteredPreBrownianReal_shiftedBrownianFiltration hW s)
      (fun u z ↦ b (s + u) z) (fun u z ↦ σ (s + u) z) (fun _ ↦ y)
  let Φ (y : Fin N → ℝ) : ℝ := ∫ ω, f (Ysol y t ω) ∂P
  let K : ℝ := 3 * ((t : ℝ) + (M : ℝ)) * D ^ 2
  let C_est : ℝ := Real.sqrt (3 * Real.exp (K * (t : ℝ)))
  have hY_future (y : Fin N → ℝ) :
      StronglyMeasurable[multiBrownianFutureSigma W s] (fun ω ↦ Ysol y t ω) :=
    stronglyMeasurable_sdePicardLimit_future hW hW_cont hb_meas hσ_meas hgrowth s y t
  have hY_meas (y : Fin N → ℝ) : Measurable (fun ω ↦ Ysol y t ω) :=
    (hY_future y).measurable.mono (multiBrownianFutureSigma_le hW s) le_rfl
  have hfY_int (y : Fin N → ℝ) : Integrable (fun ω ↦ f (Ysol y t ω)) P :=
    Integrable.of_bound (hf_meas.comp (hY_meas y)).aestronglyMeasurable B_f
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  have hΦ_lip (y₁ y₂ : Fin N → ℝ) : |Φ y₁ - Φ y₂| ≤ L_f * C_est * vecEuclidNorm (y₁ - y₂) := by
    have hdiff_int : Integrable (fun ω ↦ f (Ysol y₁ t ω) - f (Ysol y₂ t ω)) P :=
      (hfY_int y₁).sub (hfY_int y₂)
    have hsol1 :=
      isSDESolution_sdePicardLimit_shifted hW hW_cont hb_meas hσ_meas hgrowth hlip s y₁
    have hsol2 :=
      isSDESolution_sdePicardLimit_shifted hW hW_cont hb_meas hσ_meas hgrowth hlip s y₂
    have hdiff_sq_int : Integrable (fun ω ↦ vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ^ 2) P := by
      simp_rw [sq_vecEuclidNorm]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((hsol1.memLp i t).sub (hsol2.memLp i t)).integrable_sq
    have hL2 : ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ^ 2 ∂P ≤
        3 * vecEuclidNorm (y₁ - y₂) ^ 2 * Real.exp (K * (t : ℝ)) := by
      have hstab := sde_L2_sub_le_on_event
        (hW := fun m ↦ (hW m).shift s)
        (fun m ↦ by
          filter_upwards [hW_cont m] with ω hω
          exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const)
        (hasSDELipschitz_shift hlip s) hsol1 hsol2
        (MeasurableSet.univ : MeasurableSet[(shiftedFiltration ℱ s) 0] Set.univ) t
      simp only [sq_vecEuclidNorm, Pi.sub_apply]
      have hsum_eq :
          ∫ ω, ∑ i : Fin N, (Ysol y₁ t ω i - Ysol y₂ t ω i) ^ 2 ∂P =
            ∑ i : Fin N, ∫ ω, (Ysol y₁ t ω i - Ysol y₂ t ω i) ^ 2 ∂P :=
        integral_finsetSum Finset.univ fun i _ ↦
          by simpa only [Pi.sub_apply] using ((hsol1.memLp i t).sub (hsol2.memLp i t)).integrable_sq
      dsimp only [Ysol] at hsum_eq ⊢
      rw [hsum_eq]
      simpa only [Measure.restrict_univ, integral_const, probReal_univ, smul_eq_mul, mul_one,
        one_mul, K] using hstab
    have hnorm_int : Integrable (fun ω ↦ vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω)) P := by
      refine MemLp.integrable one_le_two ?_
      exact (memLp_two_iff_integrable_sq
        (measurable_vecEuclidNorm.comp ((hY_meas y₁).sub (hY_meas y₂))).aestronglyMeasurable).mpr
        hdiff_sq_int
    have hjensen : (∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P) ^ 2 ≤
        ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ^ 2 ∂P := by
      have h := sq_setIntegral_le_integral_sq_mul_real (E := Set.univ)
        hnorm_int.integrableOn hdiff_sq_int.integrableOn
      simpa only [Measure.restrict_univ, probReal_univ, mul_one] using h
    have hsqrt_le : ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P ≤
        C_est * vecEuclidNorm (y₁ - y₂) := by
      have hnonneg : 0 ≤ ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P :=
        integral_nonneg fun _ ↦ vecEuclidNorm_nonneg _
      have hsq : (∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P) ^ 2 ≤
          (C_est * vecEuclidNorm (y₁ - y₂)) ^ 2 := by
        calc (∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P) ^ 2
            ≤ ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ^ 2 ∂P := hjensen
          _ ≤ 3 * vecEuclidNorm (y₁ - y₂) ^ 2 * Real.exp (K * (t : ℝ)) := hL2
          _ = (C_est * vecEuclidNorm (y₁ - y₂)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (vecEuclidNorm_nonneg _))
    calc |Φ y₁ - Φ y₂|
        = |∫ ω, (f (Ysol y₁ t ω) - f (Ysol y₂ t ω)) ∂P| := by
          rw [integral_sub (hfY_int y₁) (hfY_int y₂)]
      _ ≤ ∫ ω, |f (Ysol y₁ t ω) - f (Ysol y₂ t ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, L_f * vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P := by
          refine integral_mono_ae hdiff_int.abs (hnorm_int.const_mul L_f) (.of_forall fun ω ↦ ?_)
          exact (hf_lip _ _).trans (mul_le_mul_of_nonneg_left (dist_le_vecEuclidNorm _ _) hL_nn)
      _ = L_f * ∫ ω, vecEuclidNorm (Ysol y₁ t ω - Ysol y₂ t ω) ∂P := integral_const_mul _ _
      _ ≤ L_f * (C_est * vecEuclidNorm (y₁ - y₂)) := mul_le_mul_of_nonneg_left hsqrt_le hL_nn
      _ = L_f * C_est * vecEuclidNorm (y₁ - y₂) := by ring
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / ((L_f * C_est + 1) * (Real.sqrt N + 1)), by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have hvec : vecEuclidNorm (z - y) ≤ Real.sqrt N * dist z y := by
      rw [vecEuclidNorm_def]
      have hsum : ∑ i : Fin N, (z i - y i) ^ 2 ≤ (N : ℝ) * dist z y ^ 2 := by
        calc ∑ i : Fin N, (z i - y i) ^ 2
            ≤ ∑ _i : Fin N, dist z y ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs (z i - y i), ← Real.dist_eq]
              exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist z y i) 2
          _ = (N : ℝ) * dist z y ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin N, (z i - y i) ^ 2)
          ≤ Real.sqrt ((N : ℝ) * dist z y ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt N * dist z y := by
            rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq dist_nonneg]
    calc |Φ z - Φ y| ≤ L_f * C_est * vecEuclidNorm (z - y) := hΦ_lip z y
      _ ≤ (L_f * C_est) * (Real.sqrt N * dist z y) :=
          mul_le_mul_of_nonneg_left hvec (mul_nonneg hL_nn (Real.sqrt_nonneg _))
      _ < (L_f * C_est + 1) * (Real.sqrt N + 1) *
            (ε / ((L_f * C_est + 1) * (Real.sqrt N + 1))) := by
          have h1 : L_f * C_est * Real.sqrt N < (L_f * C_est + 1) * (Real.sqrt N + 1) := by
            nlinarith [mul_nonneg hL_nn (Real.sqrt_nonneg (3 * Real.exp (K * (t : ℝ)))),
              Real.sqrt_nonneg (N : ℝ)]
          calc L_f * C_est * (Real.sqrt N * dist z y)
              = (L_f * C_est * Real.sqrt N) * dist z y := by ring
            _ ≤ (L_f * C_est + 1) * (Real.sqrt N + 1) * dist z y :=
                mul_le_mul_of_nonneg_right h1.le dist_nonneg
            _ < (L_f * C_est + 1) * (Real.sqrt N + 1) *
                  (ε / ((L_f * C_est + 1) * (Real.sqrt N + 1))) :=
                mul_lt_mul_of_pos_left hz (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hΦ_bdd (y : Fin N → ℝ) : |Φ y| ≤ B_f := by
    calc |∫ ω, f (Ysol y t ω) ∂P|
        ≤ ∫ ω, |f (Ysol y t ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, B_f ∂P :=
          integral_mono_ae (hfY_int y).abs (integrable_const B_f) (.of_forall fun ω ↦ hf_bdd _)
      _ = B_f := by simp
  have hXs_sm : StronglyMeasurable[ℱ s] (X s) := hX.stronglyMeasurable_eval s
  have hXs_mΩ : Measurable (X s) := hXs_sm.measurable.mono (ℱ.le s) le_rfl
  have hXst_mΩ : Measurable (X (s + t)) :=
    (hX.stronglyMeasurable_eval (s + t)).measurable.mono (ℱ.le (s + t)) le_rfl
  have hfXst_int : Integrable (fun ω ↦ f (X (s + t) ω)) P :=
    Integrable.of_bound (hf_meas.comp hXst_mΩ).aestronglyMeasurable B_f
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  have hΦXs_sm : StronglyMeasurable[MeasurableSpace.comap (X s) inferInstance]
      (fun ω ↦ Φ (X s ω)) := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (X s) inferInstance
    exact (hΦ_cont.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hΦXs_int : Integrable (fun ω ↦ Φ (X s ω)) P :=
    Integrable.of_bound (hΦ_cont.measurable.comp hXs_mΩ).aestronglyMeasurable B_f
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd _)
  have hset_eq : ∀ E : Set Ω, MeasurableSet[ℱ s] E →
      ∫ ω in E, Φ (X s ω) ∂P = ∫ ω in E, f (X (s + t) ω) ∂P := by
    intro E hE_Fs
    have hE_mΩ : MeasurableSet E := ℱ.le s _ hE_Fs
    let gridPt (k : ℕ) (q : Fin N → ℤ) (i : Fin N) : ℝ := (q i : ℝ) / (2 : ℝ) ^ k
    let A (k : ℕ) (q : Fin N → ℤ) : Set Ω :=
      {ω | ∀ i : Fin N, ⌊(2 : ℝ) ^ k * X s ω i⌋ = q i}
    have hA_Fs (k : ℕ) (q : Fin N → ℤ) : MeasurableSet[ℱ s] (A k q) := by
      have : A k q = ⋂ i : Fin N, {ω | ⌊(2 : ℝ) ^ k * X s ω i⌋ = q i} := by
        ext ω; simp [A]
      rw [this]
      refine MeasurableSet.iInter fun i ↦ ?_
      have heqi : {ω | ⌊(2 : ℝ) ^ k * X s ω i⌋ = q i} =
          ((fun ω ↦ (2 : ℝ) ^ k * X s ω i) ⁻¹' Set.Ici (q i : ℝ)) ∩
          ((fun ω ↦ (2 : ℝ) ^ k * X s ω i) ⁻¹' Set.Iio ((q i : ℝ) + 1)) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
          Set.mem_Iio, Int.floor_eq_iff]
      rw [heqi]
      have hm_i : Measurable[ℱ s] (fun ω ↦ (2 : ℝ) ^ k * X s ω i) :=
        measurable_const.mul ((measurable_pi_apply i).comp hXs_sm.measurable)
      exact (hm_i measurableSet_Ici).inter (hm_i measurableSet_Iio)
    have hA_disj (k : ℕ) : Pairwise (Function.onFun Disjoint (A k)) := by
      intro q₁ q₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      apply hne; ext i; exact (h1 i).symm.trans (h2 i)
    have hA_union (k : ℕ) : (⋃ q : Fin N → ℤ, A k q) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun i ↦ ⌊(2 : ℝ) ^ k * X s ω i⌋, fun _ ↦ rfl⟩
    have h_approx (k : ℕ) :
        |∫ ω in E, f (X (s + t) ω) ∂P - ∫ ω in E, Φ (X s ω) ∂P| ≤
          2 * L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
            ((1 / 2 : ℝ) ^ k) := by
      let EA (q : Fin N → ℤ) : Set Ω := E ∩ A k q
      have hEA_Fs (q : Fin N → ℤ) : MeasurableSet[ℱ s] (EA q) := hE_Fs.inter (hA_Fs k q)
      have hEA_mΩ (q : Fin N → ℤ) : MeasurableSet (EA q) := ℱ.le s _ (hEA_Fs q)
      have hEA_disj : Pairwise (Function.onFun Disjoint EA) := fun q₁ q₂ hne ↦
        (hA_disj k hne).mono Set.inter_subset_right Set.inter_subset_right
      have hEA_union : (⋃ q : Fin N → ℤ, EA q) = E := by
        rw [← Set.inter_iUnion, hA_union k, Set.inter_univ]
      have h_int_Xst : HasSum (fun q : Fin N → ℤ ↦ ∫ ω in EA q, f (X (s + t) ω) ∂P)
          (∫ ω in E, f (X (s + t) ω) ∂P) := by
        have h := hasSum_integral_iUnion hEA_mΩ hEA_disj hfXst_int.integrableOn
        rwa [hEA_union] at h
      have h_int_Φ : HasSum (fun q : Fin N → ℤ ↦ ∫ ω in EA q, Φ (X s ω) ∂P)
          (∫ ω in E, Φ (X s ω) ∂P) := by
        have h := hasSum_integral_iUnion hEA_mΩ hEA_disj hΦXs_int.integrableOn
        rwa [hEA_union] at h
      have h_P_sum : HasSum (fun q : Fin N → ℤ ↦ P.real (EA q)) (P.real E) := by
        have h_const_int :
            IntegrableOn (fun _ : Ω ↦ (1 : ℝ)) (⋃ q : Fin N → ℤ, EA q) P := by
          rw [hEA_union]
          exact integrableOn_const (measure_ne_top P E)
        have h := hasSum_integral_iUnion hEA_mΩ hEA_disj h_const_int
        simpa only [hEA_union, setIntegral_const, smul_eq_mul, mul_one] using h
      have h_indep (q : Fin N → ℤ) :
          ∫ ω in EA q, f (Ysol (gridPt k q) t ω) ∂P =
            P.real (EA q) * Φ (gridPt k q) := by
        rw [← integral_indicator (hEA_mΩ q)]
        have hind_fun : IndepFun ((EA q).indicator (fun _ ↦ (1 : ℝ)))
            (fun ω ↦ f (Ysol (gridPt k q) t ω)) P := by
          have hm1_ind : Measurable[ℱ s] ((EA q).indicator (fun _ ↦ (1 : ℝ))) :=
            measurable_const.indicator (hEA_Fs q)
          have hm2_ind : Measurable[multiBrownianFutureSigma W s]
              (fun ω ↦ f (Ysol (gridPt k q) t ω)) :=
            hf_meas.comp (hY_future (gridPt k q)).measurable
          exact indep_of_indep_of_le_left
            (indep_of_indep_of_le_right (hW_indep s).symm hm2_ind.comap_le) hm1_ind.comap_le
        have hmul_eq : (fun ω ↦ (EA q).indicator (fun _ ↦ (1 : ℝ)) ω *
              f (Ysol (gridPt k q) t ω)) =
            (EA q).indicator (fun ω ↦ f (Ysol (gridPt k q) t ω)) := by
          ext ω; by_cases hω : ω ∈ EA q <;> simp [hω]
        rw [← hmul_eq]
        have hm1 : AEStronglyMeasurable ((EA q).indicator (fun _ ↦ (1 : ℝ))) P :=
          ((measurable_const).indicator (hEA_mΩ q)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω ↦ f (Ysol (gridPt k q) t ω)) P :=
          (hf_meas.comp (hY_meas (gridPt k q))).aestronglyMeasurable
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind_fun hm1 hm2,
          show ((EA q).indicator (fun _ ↦ (1 : ℝ))) = (EA q).indicator (1 : Ω → ℝ) from rfl,
          integral_indicator_one (hEA_mΩ q)]
      have h_term1 (q : Fin N → ℤ) :
          |∫ ω in EA q, f (X (s + t) ω) ∂P - P.real (EA q) * Φ (gridPt k q)| ≤
            L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
              ((1 / 2 : ℝ) ^ k) * P.real (EA q) := by
        rw [← h_indep q, ← integral_sub hfXst_int.integrableOn (hfY_int (gridPt k q)).integrableOn]
        have hL2_q : ∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ^ 2 ∂P ≤
            3 * ((N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q)) *
              Real.exp (K * (t : ℝ)) := by
          have hstab := sde_L2_sub_le_on_event
            (hW := fun m ↦ (hW m).shift s)
            (fun m ↦ by
              filter_upwards [hW_cont m] with ω hω
              exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const)
            (hasSDELipschitz_shift hlip s)
            (isSDESolution_shift hW_cont hX s)
            (isSDESolution_sdePicardLimit_shifted hW hW_cont hb_meas hσ_meas hgrowth hlip s
              (gridPt k q))
            (by
              change MeasurableSet[(shiftedFiltration ℱ s) 0] (EA q)
              rw [shiftedFiltration_apply, add_zero]
              exact hEA_Fs q) t
          have h0_bound :
              ∑ i : Fin N, ∫ ω in EA q, (X s ω i - gridPt k q i) ^ 2 ∂P ≤
                (N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q) := by
            have hpt (ω : Ω) (hω : ω ∈ EA q) (i : Fin N) :
                (X s ω i - gridPt k q i) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
              have hfl : ⌊(2 : ℝ) ^ k * X s ω i⌋ = q i := hω.2 i
              have hlo : (q i : ℝ) ≤ (2 : ℝ) ^ k * X s ω i := by
                rw [← hfl]; exact Int.floor_le _
              have hhi : (2 : ℝ) ^ k * X s ω i < (q i : ℝ) + 1 := by
                rw [← hfl]; exact Int.lt_floor_add_one _
              have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              have habs : |X s ω i - gridPt k q i| ≤ (1 / 2 : ℝ) ^ k := by
                have hlo' : (q i : ℝ) / (2 : ℝ) ^ k ≤ X s ω i := (div_le_iff₀' h2k_pos).mpr hlo
                have hhi' : X s ω i ≤ ((q i : ℝ) + 1) / (2 : ℝ) ^ k :=
                  (le_div_iff₀' h2k_pos).mpr hhi.le
                have hdiv : ((q i : ℝ) + 1) / (2 : ℝ) ^ k =
                    (q i : ℝ) / (2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
                  rw [add_div, one_div_pow]
                rw [abs_le]
                dsimp only [gridPt]
                constructor <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            have hcoord (i : Fin N) :
                ∫ ω in EA q, (X s ω i - gridPt k q i) ^ 2 ∂P ≤
                  ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q) := by
              calc ∫ ω in EA q, (X s ω i - gridPt k q i) ^ 2 ∂P
                  ≤ ∫ _ω in EA q, ((1 / 2 : ℝ) ^ k) ^ 2 ∂P := by
                    refine setIntegral_mono_on ?_ (integrableOn_const (measure_ne_top P _))
                      (hEA_mΩ q) fun ω hω ↦ hpt ω hω i
                    exact (((hX.memLp i s).sub (memLp_const _)).integrable_sq).integrableOn
                _ = ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q) := by
                    rw [setIntegral_const, smul_eq_mul, mul_comm]
            calc ∑ i : Fin N, ∫ ω in EA q, (X s ω i - gridPt k q i) ^ 2 ∂P
                ≤ ∑ _i : Fin N, ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q) :=
                  Finset.sum_le_sum fun i _ ↦ hcoord i
              _ = (N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q) := by simp [mul_assoc]
          have h_sum_eq :
              ∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ^ 2 ∂P =
                ∑ i : Fin N, ∫ ω in EA q, (X (s + t) ω i - Ysol (gridPt k q) t ω i) ^ 2 ∂P := by
            simp_rw [sq_vecEuclidNorm]
            refine integral_finsetSum Finset.univ fun i _ ↦ ?_
            have hsol_q := isSDESolution_sdePicardLimit_shifted hW hW_cont hb_meas hσ_meas
              hgrowth hlip s (gridPt k q)
            exact (((hX.memLp i (s + t)).sub (hsol_q.memLp i t)).integrable_sq).integrableOn
          rw [h_sum_eq]
          exact hstab.trans (by
            have hexp_nn : 0 ≤ Real.exp (3 * ((t : ℝ) + (M : ℝ)) * D ^ 2 * (t : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0_bound (by norm_num))
              hexp_nn)
        have hdiff_int_q :
            IntegrableOn (fun ω ↦ f (X (s + t) ω) - f (Ysol (gridPt k q) t ω)) (EA q) P :=
          hfXst_int.integrableOn.sub (hfY_int (gridPt k q)).integrableOn
        have hnorm_sq_q :
            IntegrableOn (fun ω ↦ vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ^ 2)
              (EA q) P := by
          simp_rw [sq_vecEuclidNorm]
          refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).integrableOn
          have hsol_q := isSDESolution_sdePicardLimit_shifted hW hW_cont hb_meas hσ_meas
            hgrowth hlip s (gridPt k q)
          exact ((hX.memLp i (s + t)).sub (hsol_q.memLp i t)).integrable_sq
        have hnorm_q :
            IntegrableOn (fun ω ↦ vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω))
              (EA q) P := by
          refine MemLp.integrable one_le_two ?_
          exact (memLp_two_iff_integrable_sq
            (measurable_vecEuclidNorm.comp
              (hXst_mΩ.sub (hY_meas (gridPt k q)))).aestronglyMeasurable).mpr hnorm_sq_q
        have hcs_q :
            (∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P) ^ 2 ≤
              (∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ^ 2 ∂P) *
                P.real (EA q) :=
          sq_setIntegral_le_integral_sq_mul_real hnorm_q hnorm_sq_q
        have hcs_sqrt :
            ∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P ≤
              Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                ((1 / 2 : ℝ) ^ k) * P.real (EA q) := by
          have hsq :
              (∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P) ^ 2 ≤
                (Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                  ((1 / 2 : ℝ) ^ k) * P.real (EA q)) ^ 2 := by
            calc (∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P) ^ 2
                ≤ (∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ^ 2 ∂P) *
                    P.real (EA q) := hcs_q
              _ ≤ (3 * ((N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (EA q)) *
                    Real.exp (K * (t : ℝ))) * P.real (EA q) :=
                  mul_le_mul_of_nonneg_right hL2_q measureReal_nonneg
              _ = (Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                    ((1 / 2 : ℝ) ^ k) * P.real (EA q)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          exact le_of_sq_le_sq hsq (mul_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) measureReal_nonneg)
        calc |∫ ω in EA q, (f (X (s + t) ω) - f (Ysol (gridPt k q) t ω)) ∂P|
            ≤ ∫ ω in EA q, |f (X (s + t) ω) - f (Ysol (gridPt k q) t ω)| ∂P :=
              abs_integral_le_integral_abs
          _ ≤ ∫ ω in EA q, L_f * vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P := by
              refine integral_mono_ae hdiff_int_q.abs (hnorm_q.const_mul L_f)
                (.of_forall fun ω ↦ ?_)
              exact (hf_lip _ _).trans (mul_le_mul_of_nonneg_left (dist_le_vecEuclidNorm _ _) hL_nn)
          _ = L_f * ∫ ω in EA q, vecEuclidNorm (X (s + t) ω - Ysol (gridPt k q) t ω) ∂P :=
              integral_const_mul _ _
          _ ≤ L_f * (Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                ((1 / 2 : ℝ) ^ k) * P.real (EA q)) :=
              mul_le_mul_of_nonneg_left hcs_sqrt hL_nn
          _ = L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                ((1 / 2 : ℝ) ^ k) * P.real (EA q) := by ring
      have h_term2 (q : Fin N → ℤ) :
          |∫ ω in EA q, Φ (X s ω) ∂P - P.real (EA q) * Φ (gridPt k q)| ≤
            L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
              ((1 / 2 : ℝ) ^ k) * P.real (EA q) := by
        have hconst : P.real (EA q) * Φ (gridPt k q) = ∫ _ω in EA q, Φ (gridPt k q) ∂P := by
          rw [setIntegral_const, smul_eq_mul]
        rw [hconst, ← integral_sub hΦXs_int.integrableOn
          (integrableOn_const (measure_ne_top P _))]
        have hpt (ω : Ω) (hω : ω ∈ EA q) :
            |Φ (X s ω) - Φ (gridPt k q)| ≤
              L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) * ((1 / 2 : ℝ) ^ k) := by
          have hvec : vecEuclidNorm (X s ω - gridPt k q) ≤ Real.sqrt N * ((1 / 2 : ℝ) ^ k) := by
            rw [vecEuclidNorm_def]
            have hsum : ∑ i : Fin N, (X s ω i - gridPt k q i) ^ 2 ≤
                (N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
              calc ∑ i : Fin N, (X s ω i - gridPt k q i) ^ 2
                  ≤ ∑ _i : Fin N, ((1 / 2 : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                    have hfl : ⌊(2 : ℝ) ^ k * X s ω i⌋ = q i := hω.2 i
                    have hlo : (q i : ℝ) ≤ (2 : ℝ) ^ k * X s ω i := by
                      rw [← hfl]; exact Int.floor_le _
                    have hhi : (2 : ℝ) ^ k * X s ω i < (q i : ℝ) + 1 := by
                      rw [← hfl]; exact Int.lt_floor_add_one _
                    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
                    have habs : |X s ω i - gridPt k q i| ≤ (1 / 2 : ℝ) ^ k := by
                      have hlo' : (q i : ℝ) / (2 : ℝ) ^ k ≤ X s ω i :=
                        (div_le_iff₀' h2k_pos).mpr hlo
                      have hhi' : X s ω i ≤ ((q i : ℝ) + 1) / (2 : ℝ) ^ k :=
                        (le_div_iff₀' h2k_pos).mpr hhi.le
                      have hdiv : ((q i : ℝ) + 1) / (2 : ℝ) ^ k =
                          (q i : ℝ) / (2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
                        rw [add_div, one_div_pow]
                      rw [abs_le]; dsimp only [gridPt]
                      constructor <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = (N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by simp
            calc Real.sqrt (∑ i : Fin N, (X s ω i - gridPt k q i) ^ 2)
                ≤ Real.sqrt ((N : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsum
              _ = Real.sqrt N * (1 / 2 : ℝ) ^ k := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by positivity)]
          calc |Φ (X s ω) - Φ (gridPt k q)|
              ≤ L_f * C_est * vecEuclidNorm (X s ω - gridPt k q) := hΦ_lip _ _
            _ ≤ (L_f * C_est) * (Real.sqrt N * ((1 / 2 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_left hvec (mul_nonneg hL_nn (Real.sqrt_nonneg _))
            _ = L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) * ((1 / 2 : ℝ) ^ k) := by
                dsimp only [C_est]
                rw [show L_f * Real.sqrt (3 * Real.exp (K * (t : ℝ))) *
                      (Real.sqrt (N : ℝ) * (1 / 2 : ℝ) ^ k) =
                    L_f * (Real.sqrt (3 * Real.exp (K * (t : ℝ))) * Real.sqrt (N : ℝ)) *
                      (1 / 2 : ℝ) ^ k by ring,
                  ← Real.sqrt_mul (by positivity),
                  show 3 * Real.exp (K * (t : ℝ)) * (N : ℝ) =
                    3 * (N : ℝ) * Real.exp (K * (t : ℝ)) by ring]
        calc |∫ ω in EA q, (Φ (X s ω) - Φ (gridPt k q)) ∂P|
            ≤ ∫ ω in EA q, |Φ (X s ω) - Φ (gridPt k q)| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω in EA q, L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                ((1 / 2 : ℝ) ^ k) ∂P :=
              setIntegral_mono_on
                ((hΦXs_int.integrableOn.sub (integrableOn_const (measure_ne_top P _))).abs)
                (integrableOn_const (measure_ne_top P _)) (hEA_mΩ q) hpt
          _ = L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
                ((1 / 2 : ℝ) ^ k) * P.real (EA q) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h_Φ_sum : HasSum (fun q : Fin N → ℤ ↦ P.real (EA q) * Φ (gridPt k q))
          (∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)) := by
        refine Summable.hasSum ?_
        exact Summable.of_norm_bounded (g := fun q ↦ B_f * P.real (EA q))
          (h_P_sum.summable.mul_left B_f) fun q ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
            exact mul_le_mul_of_nonneg_right (hΦ_bdd _) measureReal_nonneg
      let M_k := L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) * ((1 / 2 : ℝ) ^ k)
      have h_sum1 : |∫ ω in E, f (X (s + t) ω) ∂P -
            ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)| ≤ M_k * P.real E := by
        have hdiff_hasSum := h_int_Xst.sub h_Φ_sum
        have hbd : HasSum (fun q : Fin N → ℤ ↦ M_k * P.real (EA q)) (M_k * P.real E) :=
          h_P_sum.mul_left M_k
        calc |∫ ω in E, f (X (s + t) ω) ∂P - ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)|
            = ‖∑' q : Fin N → ℤ, (∫ ω in EA q, f (X (s + t) ω) ∂P -
                P.real (EA q) * Φ (gridPt k q))‖ := by
              rw [← hdiff_hasSum.tsum_eq, Real.norm_eq_abs]
          _ ≤ ∑' q : Fin N → ℤ, ‖∫ ω in EA q, f (X (s + t) ω) ∂P -
                P.real (EA q) * Φ (gridPt k q)‖ :=
              norm_tsum_le_tsum_norm (hdiff_hasSum.summable.norm)
          _ ≤ ∑' q : Fin N → ℤ, M_k * P.real (EA q) :=
              Summable.tsum_le_tsum (fun q ↦ by
                  dsimp only [M_k]; rw [Real.norm_eq_abs]; exact h_term1 q)
                (hdiff_hasSum.summable.norm) hbd.summable
          _ = M_k * P.real E := hbd.tsum_eq
      have h_sum2 : |∫ ω in E, Φ (X s ω) ∂P -
            ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)| ≤ M_k * P.real E := by
        have hdiff_hasSum := h_int_Φ.sub h_Φ_sum
        have hbd : HasSum (fun q : Fin N → ℤ ↦ M_k * P.real (EA q)) (M_k * P.real E) :=
          h_P_sum.mul_left M_k
        calc |∫ ω in E, Φ (X s ω) ∂P - ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)|
            = ‖∑' q : Fin N → ℤ, (∫ ω in EA q, Φ (X s ω) ∂P -
                P.real (EA q) * Φ (gridPt k q))‖ := by
              rw [← hdiff_hasSum.tsum_eq, Real.norm_eq_abs]
          _ ≤ ∑' q : Fin N → ℤ, ‖∫ ω in EA q, Φ (X s ω) ∂P -
                P.real (EA q) * Φ (gridPt k q)‖ :=
              norm_tsum_le_tsum_norm (hdiff_hasSum.summable.norm)
          _ ≤ ∑' q : Fin N → ℤ, M_k * P.real (EA q) :=
              Summable.tsum_le_tsum (fun q ↦ by
                  dsimp only [M_k]; rw [Real.norm_eq_abs]; exact h_term2 q)
                (hdiff_hasSum.summable.norm) hbd.summable
          _ = M_k * P.real E := hbd.tsum_eq
      have hPE_le : P.real E ≤ 1 := measureReal_le_one
      have hMk_nn : 0 ≤ M_k := by positivity
      calc |∫ ω in E, f (X (s + t) ω) ∂P - ∫ ω in E, Φ (X s ω) ∂P|
          = |(∫ ω in E, f (X (s + t) ω) ∂P -
                ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)) +
              (∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q) -
                ∫ ω in E, Φ (X s ω) ∂P)| := by ring_nf
        _ ≤ |∫ ω in E, f (X (s + t) ω) ∂P -
                ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)| +
              |∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q) -
                ∫ ω in E, Φ (X s ω) ∂P| := abs_add_le _ _
        _ = |∫ ω in E, f (X (s + t) ω) ∂P -
                ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)| +
              |∫ ω in E, Φ (X s ω) ∂P -
                ∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q)| := by
              rw [abs_sub_comm (∑' q : Fin N → ℤ, P.real (EA q) * Φ (gridPt k q))
                (∫ ω in E, Φ (X s ω) ∂P)]
        _ ≤ M_k * P.real E + M_k * P.real E := add_le_add h_sum1 h_sum2
        _ ≤ M_k * 1 + M_k * 1 := by gcongr
        _ = 2 * L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) *
              ((1 / 2 : ℝ) ^ k) := by dsimp only [M_k]; ring
    have h_tend : Tendsto (fun k : ℕ ↦
        2 * L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))) * ((1 / 2 : ℝ) ^ k))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          (2 * L_f * Real.sqrt (3 * (N : ℝ) * Real.exp (K * (t : ℝ))))
    have h0 : |∫ ω in E, f (X (s + t) ω) ∂P - ∫ ω in E, Φ (X s ω) ∂P| = 0 :=
      le_antisymm (ge_of_tendsto h_tend (Eventually.of_forall h_approx)) (abs_nonneg _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
  have hcond_Fs : (fun ω ↦ Φ (X s ω)) =ᵐ[P] P[fun ω ↦ f (X (s + t) ω) | ℱ s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hfXst_int
      (fun E _ _ ↦ hΦXs_int.integrableOn) (fun E hE _ ↦ hset_eq E hE) ?_
    exact (hΦXs_sm.mono (hXs_sm.measurable.comap_le)).aestronglyMeasurable
  have hXs_le_Fs : MeasurableSpace.comap (X s) inferInstance ≤ ℱ s := hXs_sm.measurable.comap_le
  have hXs_le_mΩ : MeasurableSpace.comap (X s) inferInstance ≤ mΩ := hXs_le_Fs.trans (ℱ.le s)
  have htower :
      P[P[fun ω ↦ f (X (s + t) ω) | ℱ s] | MeasurableSpace.comap (X s) inferInstance] =ᵐ[P]
        P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] :=
    condExp_condExp_of_le hXs_le_Fs (ℱ.le s)
  have hΦ_cond :
      P[fun ω ↦ Φ (X s ω) | MeasurableSpace.comap (X s) inferInstance] =ᵐ[P] fun ω ↦ Φ (X s ω) :=
    EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hXs_le_mΩ hΦXs_sm hΦXs_int
  have hcongr :
      P[fun ω ↦ Φ (X s ω) | MeasurableSpace.comap (X s) inferInstance] =ᵐ[P]
        P[P[fun ω ↦ f (X (s + t) ω) | ℱ s] | MeasurableSpace.comap (X s) inferInstance] :=
    condExp_congr_ae hcond_Fs
  exact (hcond_Fs.symm.trans hΦ_cond.symm).trans (hcongr.trans htower)

private lemma isMarkovProcess_of_tendsto_L1
    {m₁ m₂ : MeasurableSpace Ω} (_hm₁ : m₁ ≤ mΩ) (_hm₂ : m₂ ≤ mΩ)
    {g : Ω → ℝ} {gₙ : ℕ → Ω → ℝ} (hg : Integrable g P) (hgₙ : ∀ n, Integrable (gₙ n) P)
    (htend : Tendsto (fun n ↦ ∫ ω, |gₙ n ω - g ω| ∂P) atTop (𝓝 0))
    (heq : ∀ n, P[gₙ n | m₁] =ᵐ[P] P[gₙ n | m₂]) :
    P[g | m₁] =ᵐ[P] P[g | m₂] := by
  have hL1 (n : ℕ) :
      ∫ ω, |P[g | m₁] ω - P[g | m₂] ω| ∂P ≤ 2 * ∫ ω, |gₙ n ω - g ω| ∂P := by
    have htri : ∀ᵐ ω ∂P,
        |P[g | m₁] ω - P[g | m₂] ω| ≤
          |P[g - gₙ n | m₁] ω| + |P[gₙ n - g | m₂] ω| := by
      have h1 := condExp_sub hg (hgₙ n) m₁
      have h2 := condExp_sub (hgₙ n) hg m₂
      filter_upwards [h1, h2, heq n] with ω hω1 hω2 hωeq
      simp only [Pi.sub_apply] at hω1 hω2 hωeq
      rw [show P[g | m₁] ω - P[g | m₂] ω =
          (P[g | m₁] ω - P[gₙ n | m₁] ω) + (P[gₙ n | m₂] ω - P[g | m₂] ω) by
          rw [hωeq]; ring, ← hω1, ← hω2]
      exact abs_add_le _ _
    have hi_lhs : Integrable (fun ω ↦ |P[g | m₁] ω - P[g | m₂] ω|) P :=
      (integrable_condExp.sub integrable_condExp).abs
    have hi_rhs : Integrable (fun ω ↦ |P[g - gₙ n | m₁] ω| + |P[gₙ n - g | m₂] ω|) P :=
      integrable_condExp.abs.add integrable_condExp.abs
    calc ∫ ω, |P[g | m₁] ω - P[g | m₂] ω| ∂P
        ≤ ∫ ω, (|P[g - gₙ n | m₁] ω| + |P[gₙ n - g | m₂] ω|) ∂P :=
          integral_mono_ae hi_lhs hi_rhs htri
      _ = (∫ ω, |P[g - gₙ n | m₁] ω| ∂P) + ∫ ω, |P[gₙ n - g | m₂] ω| ∂P :=
          integral_add integrable_condExp.abs integrable_condExp.abs
      _ ≤ (∫ ω, |g ω - gₙ n ω| ∂P) + ∫ ω, |gₙ n ω - g ω| ∂P :=
          add_le_add (integral_abs_condExp_le _) (integral_abs_condExp_le _)
      _ = 2 * ∫ ω, |gₙ n ω - g ω| ∂P := by
          rw [show (fun ω ↦ |g ω - gₙ n ω|) = (fun ω ↦ |gₙ n ω - g ω|) by
            ext ω; exact abs_sub_comm _ _]
          ring
  have hzero : ∫ ω, |P[g | m₁] ω - P[g | m₂] ω| ∂P = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using htend.const_mul 2) (Eventually.of_forall hL1))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 : (fun ω ↦ |P[g | m₁] ω - P[g | m₂] ω|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (integrable_condExp.sub integrable_condExp).abs).mp hzero
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- **Markov property for general nonlinear Lipschitz Itô SDEs (Theorem 2.5)**:
under the hypotheses of Theorem 2.5 together with `hW_indep`, every strong `L²` solution `X` of
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ is a Markov process with respect to `ℱ`. -/
theorem isMarkovProcess_of_isSDESolution [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hW_indep : ∀ s : ℝ≥0, Indep (multiBrownianFutureSigma W s) (ℱ s) P)
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ} {C D : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X) :
    IsMarkovProcess ℱ X P := by
  refine ⟨hX.stronglyMeasurable_eval, fun s t f hf_meas ⟨B, hf_bdd⟩ ↦ ?_⟩
  have hXst_mΩ : Measurable (X (s + t)) :=
    (hX.stronglyMeasurable_eval (s + t)).measurable.mono (ℱ.le (s + t)) le_rfl
  have hXs_le : MeasurableSpace.comap (X s) inferInstance ≤ mΩ :=
    ((hX.stronglyMeasurable_eval s).measurable.mono (ℱ.le s) le_rfl).comap_le
  have hFs_le : ℱ s ≤ mΩ := ℱ.le s
  have hind_set : ∀ S : Set (Fin N → ℝ), MeasurableSet S →
      P[fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω) | ℱ s] =ᵐ[P]
        P[fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω) |
          MeasurableSpace.comap (X s) inferInstance] := by
    have hborel : (inferInstance : MeasurableSpace (Fin N → ℝ)) =
        MeasurableSpace.generateFrom {S : Set (Fin N → ℝ) | IsClosed S} :=
      BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter hborel isPiSystem_isClosed with
    | empty =>
      simp only [Set.indicator_empty]
      exact EventuallyEq.of_eq
        ((condExp_const hFs_le (0 : ℝ)).trans (condExp_const hXs_le (0 : ℝ)).symm)
    | basic S hS =>
      by_cases hSne : S.Nonempty
      · let fₙ (n : ℕ) (y : Fin N → ℝ) : ℝ := max 0 (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist y S)
        have hfₙ_bdd (n : ℕ) (y : Fin N → ℝ) : |fₙ n y| ≤ 1 := by
          have h0 : 0 ≤ fₙ n y := le_max_left _ _
          have h1 : fₙ n y ≤ 1 := max_le (by norm_num)
            (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg))
          rw [abs_of_nonneg h0]; exact h1
        have hfₙ_lip (n : ℕ) (y z : Fin N → ℝ) :
            |fₙ n y - fₙ n z| ≤ ((n + 1 : ℕ) : ℝ) * dist y z := by
          have hmax : |fₙ n y - fₙ n z| ≤
              |(1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist y S) -
                (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist z S)| := by
            simp only [fₙ]
            rw [max_comm 0 _, max_comm 0 _]
            exact abs_max_sub_max_le_abs _ _ 0
          have hid : (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist y S) -
              (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist z S) =
              ((n + 1 : ℕ) : ℝ) * (Metric.infDist z S - Metric.infDist y S) := by ring
          have habsc : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg (n + 1))
          rw [hid, abs_mul, habsc] at hmax
          have hinf : |Metric.infDist z S - Metric.infDist y S| ≤ dist y z := by
            rw [abs_sub_le_iff]
            exact ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := S),
                dist_comm z y],
              by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := S)]⟩
          exact hmax.trans (mul_le_mul_of_nonneg_left hinf (Nat.cast_nonneg _))
        have hg : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) P :=
          Integrable.of_bound
            (((measurable_const).indicator hS.measurableSet).comp hXst_mΩ).aestronglyMeasurable 1
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; by_cases h : X (s + t) ω ∈ S <;> simp [h])
        have hgₙ (n : ℕ) : Integrable (fun ω ↦ fₙ n (X (s + t) ω)) P := by
          have hc_fn : Continuous (fₙ n) :=
            continuous_const.max (continuous_const.sub
              (continuous_const.mul (Metric.continuous_infDist_pt S)))
          exact Integrable.of_bound (hc_fn.measurable.comp hXst_mΩ).aestronglyMeasurable 1
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hfₙ_bdd n _)
        have htend_pt (ω : Ω) : Tendsto
            (fun n ↦ |fₙ n (X (s + t) ω) - S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)|)
            atTop (𝓝 0) := by
          by_cases hmem : X (s + t) ω ∈ S
          · have hdist0 : Metric.infDist (X (s + t) ω) S = 0 := Metric.infDist_zero_of_mem hmem
            simp [fₙ, hmem, hdist0]
          · have hpos : 0 < Metric.infDist (X (s + t) ω) S :=
              (hS.notMem_iff_infDist_pos hSne).mp hmem
            have hev : ∀ᶠ n : ℕ in atTop,
                |fₙ n (X (s + t) ω) - S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| = 0 := by
              obtain ⟨K, hK⟩ := exists_nat_one_div_lt hpos
              filter_upwards [eventually_ge_atTop K] with n hn
              have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
              have hle : 1 ≤ ((n + 1 : ℕ) : ℝ) * Metric.infDist (X (s + t) ω) S := by
                have h1 : 1 / ((K : ℝ) + 1) < Metric.infDist (X (s + t) ω) S := hK
                have h2 : (K : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
                have h3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity) h2
                exact (div_le_iff₀' hn_pos).mp (h3.trans h1.le)
              have hle' : 1 ≤ ((n : ℝ) + 1) * Metric.infDist (X (s + t) ω) S := by
                simpa [Nat.cast_add, Nat.cast_one] using hle
              simp only [fₙ, Set.indicator_of_notMem hmem, sub_zero, abs_eq_zero, max_eq_left_iff]
              linarith
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        have htend_int : Tendsto
            (fun n ↦ ∫ ω, |fₙ n (X (s + t) ω) - S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| ∂P)
            atTop (𝓝 0) := by
          simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
            (fun n ↦ ((hgₙ n).sub hg).abs.aestronglyMeasurable) (integrable_const 2)
            (fun n ↦ .of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              calc |fₙ n (X (s + t) ω) - S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)|
                  ≤ |fₙ n (X (s + t) ω)| + |S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| :=
                    abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (hfₙ_bdd n _)
                    (by by_cases h : X (s + t) ω ∈ S <;> simp [h])
                _ = 2 := by norm_num)
            (.of_forall htend_pt)
        exact isMarkovProcess_of_tendsto_L1 hFs_le hXs_le hg hgₙ htend_int fun n ↦
          isMarkovProcess_lipschitz_of_isSDESolution hW_cont hW_indep hb_meas hσ_meas hgrowth hlip
            hX s t (Nat.cast_nonneg _) (hfₙ_lip n) (hfₙ_bdd n)
      · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
        simp only [Set.indicator_empty]
        exact EventuallyEq.of_eq
          ((condExp_const hFs_le (0 : ℝ)).trans (condExp_const hXs_le (0 : ℝ)).symm)
    | compl S hSm ih =>
      have hgS : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) P :=
        Integrable.of_bound
          (((measurable_const).indicator hSm).comp hXst_mΩ).aestronglyMeasurable 1
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; by_cases h : X (s + t) ω ∈ S <;> simp [h])
      have heq_ind : (fun ω ↦ Sᶜ.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) =
          (fun _ ↦ (1 : ℝ)) - fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω) := by
        ext ω; by_cases h : X (s + t) ω ∈ S <;> simp [h]
      rw [heq_ind]
      have h1 := condExp_sub (integrable_const (1 : ℝ)) hgS (ℱ s)
      have h2 := condExp_sub (integrable_const (1 : ℝ)) hgS
        (MeasurableSpace.comap (X s) inferInstance)
      filter_upwards [h1, h2, ih] with ω hω1 hω2 hωih
      rw [hω1, hω2]
      simp only [Pi.sub_apply, condExp_const hFs_le, condExp_const hXs_le] at hωih ⊢
      rw [hωih]
    | iUnion f_seq hdisj hfm ih =>
      let U := ⋃ n, f_seq n
      have hgU : Integrable (fun ω ↦ U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) P :=
        Integrable.of_bound
          (((measurable_const).indicator (MeasurableSet.iUnion hfm)).comp
            hXst_mΩ).aestronglyMeasurable 1
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; by_cases h : X (s + t) ω ∈ U <;> simp [h])
      let gₙ (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, (f_seq k).indicator (fun _ ↦ (1 : ℝ))
        (X (s + t) ω)
      have hgₙ_int (n : ℕ) : Integrable (gₙ n) P :=
        integrable_finsetSum (Finset.range n) fun k _ ↦
          Integrable.of_bound
            (((measurable_const).indicator (hfm k)).comp hXst_mΩ).aestronglyMeasurable 1
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; by_cases h : X (s + t) ω ∈ f_seq k <;> simp [h])
      have heq_n (n : ℕ) : P[gₙ n | ℱ s] =ᵐ[P]
          P[gₙ n | MeasurableSpace.comap (X s) inferInstance] := by
        induction n with
        | zero =>
          simp only [gₙ, Finset.range_zero, Finset.sum_empty]
          exact EventuallyEq.of_eq
            ((condExp_const hFs_le (0 : ℝ)).trans (condExp_const hXs_le (0 : ℝ)).symm)
        | succ n ihn =>
          have hsum_eq : gₙ (n + 1) = gₙ n + fun ω ↦
              (f_seq n).indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω) := by
            ext ω; simp [gₙ, Finset.sum_range_succ]
          have hfn_int :
              Integrable (fun ω ↦ (f_seq n).indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) P :=
            Integrable.of_bound
              (((measurable_const).indicator (hfm n)).comp hXst_mΩ).aestronglyMeasurable 1
              (.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs]; by_cases h : X (s + t) ω ∈ f_seq n <;> simp [h])
          rw [hsum_eq]
          filter_upwards [condExp_add (hgₙ_int n) hfn_int (ℱ s),
            condExp_add (hgₙ_int n) hfn_int (MeasurableSpace.comap (X s) inferInstance),
            ihn, ih n] with ω ha1 ha2 h1 h2
          rw [ha1, ha2]
          simp only [Pi.add_apply] at h1 h2 ⊢
          rw [h1, h2]
      have hbd_pt (n : ℕ) (ω : Ω) : |gₙ n ω| ≤ 1 := by
        by_cases hex : ∃ k ∈ Finset.range n, X (s + t) ω ∈ f_seq k
        · obtain ⟨k, hk_mem, hk_in⟩ := hex
          have h1 : gₙ n ω = 1 := by
            dsimp only [gₙ]
            rw [Finset.sum_eq_single k]
            · simp [hk_in]
            · intro j _ hjne
              have hjnot : X (s + t) ω ∉ f_seq j := fun hj_in ↦
                Set.disjoint_left.mp (hdisj hjne) hj_in hk_in
              simp [hjnot]
            · intro hkm; exact absurd hk_mem hkm
          rw [h1]; norm_num
        · push Not at hex
          have h0 : gₙ n ω = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]
          rw [h0]; norm_num
      have htend_pt (ω : Ω) :
          Tendsto (fun n ↦ |gₙ n ω - U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)|) atTop (𝓝 0) := by
        by_cases hmem : X (s + t) ω ∈ U
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
          have hev : ∀ᶠ n : ℕ in atTop,
              |gₙ n ω - U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| = 0 := by
            filter_upwards [eventually_ge_atTop (k + 1)] with n hn
            have h1 : gₙ n ω = 1 := by
              dsimp only [gₙ]
              rw [Finset.sum_eq_single k]
              · simp [hk]
              · intro j _ hjne
                have hjnot : X (s + t) ω ∉ f_seq j := fun hj_in ↦
                  Set.disjoint_left.mp (hdisj hjne) hj_in hk
                simp [hjnot]
              · intro hkm; exact absurd (Finset.mem_range.mpr (by omega)) hkm
            simp [h1, hmem]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have h0 (n : ℕ) : gₙ n ω = 0 := by
            simp only [gₙ]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hnot : X (s + t) ω ∉ f_seq k := fun hk ↦ hmem (Set.mem_iUnion.mpr ⟨k, hk⟩)
            simp [hnot]
          simp [h0, hmem]
      have htend_int : Tendsto
          (fun n ↦ ∫ ω, |gₙ n ω - U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| ∂P) atTop (𝓝 0) := by
        simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
          (fun n ↦ ((hgₙ_int n).sub hgU).abs.aestronglyMeasurable) (integrable_const 2)
          (fun n ↦ .of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            calc |gₙ n ω - U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)|
                ≤ |gₙ n ω| + |U.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hbd_pt n ω) (by by_cases h : X (s + t) ω ∈ U <;> simp [h])
              _ = 2 := by norm_num)
          (.of_forall htend_pt)
      exact isMarkovProcess_of_tendsto_L1 hFs_le hXs_le hgU hgₙ_int htend_int heq_n
  -- Extend from set indicators to all SimpleFunc, then to all bounded measurable functions
  have hsimple : ∀ g : SimpleFunc (Fin N → ℝ) ℝ,
      P[fun ω ↦ g (X (s + t) ω) | ℱ s] =ᵐ[P]
        P[fun ω ↦ g (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] := by
    intro g
    induction g using SimpleFunc.induction with
    | @const c S hS =>
      have h_eq : (fun ω ↦ SimpleFunc.piecewise S hS (SimpleFunc.const _ c)
            (SimpleFunc.const _ 0) (X (s + t) ω)) =
          c • fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω) := by
        ext ω; by_cases h : X (s + t) ω ∈ S <;> simp [h]
      rw [h_eq]
      have h1 := condExp_smul (μ := P) c
        (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω)) (ℱ s)
      have h2 := condExp_smul (μ := P) c
        (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (s + t) ω))
        (MeasurableSpace.comap (X s) inferInstance)
      filter_upwards [h1, h2, hind_set S hS] with ω hω1 hω2 hωind
      rw [hω1, hω2]
      simp only [Pi.smul_apply, hωind]
    | @add f₁ f₂ _ h₁ h₂ =>
      have hint1 : Integrable (fun ω ↦ f₁ (X (s + t) ω)) P :=
        Integrable.of_bound
          (f₁.stronglyMeasurable.measurable.comp hXst_mΩ).aestronglyMeasurable
          (f₁.range.sup' ⟨f₁ 0, f₁.mem_range_self 0⟩ fun x ↦ ‖x‖) <| .of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact Finset.le_sup' (fun x ↦ ‖x‖) (f₁.mem_range_self (X (s + t) ω))
      have hint2 : Integrable (fun ω ↦ f₂ (X (s + t) ω)) P :=
        Integrable.of_bound
          (f₂.stronglyMeasurable.measurable.comp hXst_mΩ).aestronglyMeasurable
          (f₂.range.sup' ⟨f₂ 0, f₂.mem_range_self 0⟩ fun x ↦ ‖x‖) <| .of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact Finset.le_sup' (fun x ↦ ‖x‖) (f₂.mem_range_self (X (s + t) ω))
      have h_add : (fun ω ↦ (f₁ + f₂) (X (s + t) ω)) =
          (fun ω ↦ f₁ (X (s + t) ω)) + fun ω ↦ f₂ (X (s + t) ω) := rfl
      rw [h_add]
      filter_upwards [condExp_add hint1 hint2 (ℱ s),
        condExp_add hint1 hint2 (MeasurableSpace.comap (X s) inferInstance),
        h₁, h₂] with ω ha1 ha2 h1' h2'
      rw [ha1, ha2]
      simp only [Pi.add_apply] at h1' h2' ⊢
      rw [h1', h2']
  let gₙ : ℕ → SimpleFunc (Fin N → ℝ) ℝ := fun n ↦ hf_meas.stronglyMeasurable.approxBounded B n
  have hB_nn : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hg : Integrable (fun ω ↦ f (X (s + t) ω)) P :=
    Integrable.of_bound (hf_meas.comp hXst_mΩ).aestronglyMeasurable B
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  have hgₙ_int (n : ℕ) : Integrable (fun ω ↦ gₙ n (X (s + t) ω)) P :=
    Integrable.of_bound
      ((gₙ n).stronglyMeasurable.measurable.comp hXst_mΩ).aestronglyMeasurable B
      (.of_forall fun ω ↦ hf_meas.stronglyMeasurable.norm_approxBounded_le hB_nn n (X (s + t) ω))
  have htend_int :
      Tendsto (fun n ↦ ∫ ω, |gₙ n (X (s + t) ω) - f (X (s + t) ω)| ∂P) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
      (fun n ↦ ((hgₙ_int n).sub hg).abs.aestronglyMeasurable) (integrable_const (2 * B))
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 : |gₙ n (X (s + t) ω)| ≤ B := by
          simpa [Real.norm_eq_abs] using
            hf_meas.stronglyMeasurable.norm_approxBounded_le hB_nn n (X (s + t) ω)
        calc |gₙ n (X (s + t) ω) - f (X (s + t) ω)|
            ≤ |gₙ n (X (s + t) ω)| + |f (X (s + t) ω)| := abs_sub _ _
          _ ≤ B + B := add_le_add h1 (hf_bdd _)
          _ = 2 * B := by ring)
      (.of_forall fun ω ↦ by
        have ht : Tendsto (fun n ↦ gₙ n (X (s + t) ω)) atTop (𝓝 (f (X (s + t) ω))) :=
          hf_meas.stronglyMeasurable.tendsto_approxBounded_of_norm_le
            (by simpa [Real.norm_eq_abs] using hf_bdd (X (s + t) ω))
        simpa [Real.norm_eq_abs, sub_self, abs_zero] using (ht.sub tendsto_const_nhds).norm)
    simpa using hdom
  exact isMarkovProcess_of_tendsto_L1 hFs_le hXs_le hg hgₙ_int htend_int fun n ↦ hsimple (gₙ n)

/-- **Diffusion-process conclusion for general nonlinear Lipschitz Itô SDEs (Theorem 2.5)**:
under the hypotheses of Theorem 2.5 together with `hW_indep`, every strong `L²` solution `X` is a
diffusion process (`IsDiffusionProcess ℱ X P`). -/
theorem isDiffusionProcess_of_isSDESolution [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hW_indep : ∀ s : ℝ≥0, Indep (multiBrownianFutureSigma W s) (ℱ s) P)
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ} {C D : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X) :
    IsDiffusionProcess ℱ X P :=
  ⟨isMarkovProcess_of_isSDESolution hW_cont hW_indep hb_meas hσ_meas hgrowth hlip hX,
    hX.ae_continuous_vec⟩

/-- **Natural-filtration diffusion-process conclusion for general nonlinear Lipschitz Itô SDEs**:
under the hypotheses of Theorem 2.5 together with `hW_indep`, every strong `L²` solution `X` is a
diffusion process with respect to its own standard (natural) filtration `Filtration.natural X`. -/
theorem isDiffusionProcess_natural_of_isSDESolution [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hW_indep : ∀ s : ℝ≥0, Indep (multiBrownianFutureSigma W s) (ℱ s) P)
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ} {C D : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X) :
    IsDiffusionProcess
      (Filtration.natural X fun t ↦ (hX.stronglyMeasurable_eval t).mono (ℱ.le t)) X P :=
  isDiffusionProcess_natural_of_isDiffusionProcess
    (isDiffusionProcess_of_isSDESolution hW_cont hW_indep hb_meas hσ_meas hgrowth hlip hX)

end MarkovProperty

end Papers.arxiv_2409_12102

end
end
