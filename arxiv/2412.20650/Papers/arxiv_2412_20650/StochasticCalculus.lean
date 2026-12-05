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

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Papers.arxiv_2412_20650.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Process.TimeAverage

/-!
# Finite-Horizon Vector Itô Processes and Matrix-Weighted Product Rule

This module formalizes finite-horizon Euclidean-vector Brownian Itô processes and the
deterministic Carathéodory matrix-weighted Itô product rule under standard Lean axioms, supporting
Sections 2–4 of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field
backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Time-measure & coordinate helpers**:
  `Papers.arxiv_2412_20650.timeMeasure_restrict_Iic_of_le`,
  `Papers.arxiv_2412_20650.ae_timeMeasure_mem_Ioc`,
  `Papers.arxiv_2412_20650.ae_prod_le_of_timeMeasure`,
  `Papers.arxiv_2412_20650.prod_timeMeasure_mono`,
  `Papers.arxiv_2412_20650.memLp_coord_timeMeasure`.
- **Vector Itô processes**: `Papers.arxiv_2412_20650.IsVecItoProcessOn`,
  `Papers.arxiv_2412_20650.vecItoProcessOn`,
  `Papers.arxiv_2412_20650.exists_isVecItoProcessOn`,
  `Papers.arxiv_2412_20650.isVecItoProcessOn_vecItoProcessOn`,
  `Papers.arxiv_2412_20650.isVecItoProcessOn_zero`.
- **Matrix-weighted Itô product rule**:
  `Papers.arxiv_2412_20650.IsVecItoProcessOn.integral_inner_matVecMul_eq`,
  `Papers.arxiv_2412_20650.IsVecItoProcessOn.integral_inner_matVecMul_sub_eq`,
  `Papers.arxiv_2412_20650.IsVecItoProcessOn.integral_inner_eq`,
  `Papers.arxiv_2412_20650.IsVecItoProcessOn.integral_inner_sub_eq`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): underlying vector Itô calculus
  for Sections 2–4 (`lines 213–1399`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Finite-Horizon Vector Itô Processes & Matrix-Weighted Product Rule -/

section VecItoProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d d₁ d₂ : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private def gateTimeIic {E : Type*} [Zero E] (T : ℝ≥0) (v : ℝ≥0 → Ω → E) : ℝ≥0 → Ω → E :=
  fun t ω ↦ if t ≤ T then v t ω else 0

/-- Restricting `timeMeasure t` to `Iic s` recovers `timeMeasure s` when `s ≤ t`. -/
theorem timeMeasure_restrict_Iic_of_le {t s : ℝ≥0} (hs : s ≤ t) :
    (timeMeasure t).restrict (Iic s) = timeMeasure s := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iic,
    show Iic s ∩ Ioc 0 t = Ioc 0 s by
      ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs⟩⟩,
    ← timeMeasure_def]

/-- Almost every time point under `timeMeasure t` lies in `Ioc 0 t`. -/
theorem ae_timeMeasure_mem_Ioc (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ∈ Ioc 0 t := by
  rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc

/-- Almost every space-time pair under `(timeMeasure t).prod P` satisfies `p.1 ≤ t`. -/
theorem ae_prod_le_of_timeMeasure (P : Measure Ω) (t : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ≤ t :=
  Measure.quasiMeasurePreserving_fst.ae ((ae_timeMeasure_mem_Ioc t).mono fun _ hu ↦ hu.2)

/-- Monotonicity of `(timeMeasure s).prod P` in the horizon `s`. -/
theorem prod_timeMeasure_mono (P : Measure Ω) [SFinite P] {s t : ℝ≥0} (hst : s ≤ t) :
    (timeMeasure s).prod P ≤ (timeMeasure t).prod P := by
  rw [← timeMeasure_restrict_Iic_of_le hst]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

private lemma isStronglyProgressive_gateTimeIic {T : ℝ≥0} {v : ℝ≥0 → Ω → ℝ}
    (hv : IsProgMeasurableOn ℱ T v) : IsStronglyProgressive ℱ (gateTimeIic T v) := by
  intro S; by_cases hST : S ≤ T
  · rw [show (fun p : Iic S × Ω ↦ gateTimeIic T v p.1.1 p.2) = fun p ↦ v p.1.1 p.2 from
      funext fun p ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (p.1.2.trans hST) hnot]
    exact hv S hST
  · let proj : Iic S × Ω → Iic T × Ω := fun p ↦ (⟨min p.1.1 T, min_le_right _ _⟩, p.2)
    have hproj : @Measurable (Iic S × Ω) (Iic T × Ω)
        (Subtype.instMeasurableSpace.prod (ℱ S)) (Subtype.instMeasurableSpace.prod (ℱ T)) proj :=
      (((measurable_subtype_coe.comp measurable_fst).min measurable_const).subtype_mk).prodMk
        (measurable_id.mono (ℱ.mono (le_of_not_ge hST)) le_rfl |>.comp measurable_snd)
    rw [show (fun p : Iic S × Ω ↦ gateTimeIic T v p.1.1 p.2) =
        {p : Iic S × Ω | p.1.1 ≤ T}.indicator (fun p ↦ v (proj p).1.1 (proj p).2) by
      ext p; by_cases hp : p.1.1 ≤ T <;> simp [gateTimeIic, proj, hp]]
    exact ((hv T le_rfl).comp_measurable hproj).indicator
      ((measurable_subtype_coe.comp measurable_fst) measurableSet_Iic)

private def predRep (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (v : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : IsProgMeasurableOn ℱ T v then
    gateTimeIic T
      (isStronglyProgressive_gateTimeIic h).exists_isStronglyPredictable_ae_time.choose
  else 0

private lemma isStronglyPredictable_predRep (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (v : ℝ≥0 → Ω → ℝ) :
    IsStronglyPredictable ℱ (predRep ℱ T v) := by
  classical
  dsimp only [predRep]; split_ifs with h
  · have hsp :=
      (isStronglyProgressive_gateTimeIic h).exists_isStronglyPredictable_ae_time.choose_spec.1
    exact Measurable.isStronglyPredictable_ite_zero hsp.measurable measurableSet_Iic
  · exact stronglyMeasurable_const

private lemma ae_prod_predRep_eq [SFinite P] {T : ℝ≥0} {v : ℝ≥0 → Ω → ℝ}
    (hv : IsProgMeasurableOn ℱ T v) :
    Function.uncurry (predRep ℱ T v) =ᵐ[(timeMeasure T).prod P] Function.uncurry v := by
  classical
  let f₁ : ℝ≥0 × Ω → ℝ := Function.uncurry (predRep ℱ T v)
  let f₂ : ℝ≥0 × Ω → ℝ := fun p ↦ gateTimeIic T v p.1 p.2
  have hm₁ : Measurable f₁ :=
    ((isStronglyPredictable_predRep ℱ T v).mono ℱ.predictable_le_prod).measurable
  have hm₂ : Measurable f₂ := by
    let cap : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (⟨min p.1 T, min_le_right _ _⟩, p.2)
    have hcap : Measurable cap :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    have hbase : Measurable (fun p : ℝ≥0 × Ω ↦ gateTimeIic T v (cap p).1.1 (cap p).2) :=
      (((isStronglyProgressive_gateTimeIic hv T).mono
        (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).measurable).comp hcap
    rw [show f₂ = fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Iic T then gateTimeIic T v (cap p).1.1 p.2 else 0 by
      ext p; by_cases hpT : p.1 ≤ T <;> simp [f₂, gateTimeIic, cap, hpT]]
    exact Measurable.ite (measurable_fst measurableSet_Iic) hbase measurable_const
  have hmeq : MeasurableSet {p : ℝ≥0 × Ω | f₁ p = f₂ p} := measurableSet_eq_fun hm₁ hm₂
  have h12 : f₁ =ᵐ[(timeMeasure T).prod P] f₂ := by
    refine (Measure.ae_prod_iff_ae_ae hmeq).mpr
      ((Measure.ae_ae_comm (measurable_swap hmeq)).mp (.of_forall fun ω ↦ ?_))
    have hG :=
      (isStronglyProgressive_gateTimeIic hv).exists_isStronglyPredictable_ae_time.choose_spec.2 ω
    have hIoc : ∀ᵐ r : ℝ ∂volume.restrict (Ioc (0 : ℝ) T),
        predRep ℱ T v r.toNNReal ω = v r.toNNReal ω := by
      filter_upwards [hG.filter_mono (ae_mono (Measure.restrict_mono_set volume
        Ioc_subset_Ioi_self)), ae_restrict_mem measurableSet_Ioc] with r hr hr_mem
      have hrT : r.toNNReal ≤ T := by simpa using Real.toNNReal_le_toNNReal hr_mem.2
      dsimp only [predRep]; split_ifs
      change (if r.toNNReal ≤ T then _ else 0) = v r.toNNReal ω
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hrT hnot, hr]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hrT hnot
    have hmap : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T),
        predRep ℱ T v r.toNNReal ω = v r.toNNReal ω := by rwa [map_coe_timeMeasure T]
    filter_upwards [(ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap).mono fun s hs ↦ by
      simpa [Real.toNNReal_coe] using hs, ae_timeMeasure_mem_Ioc T] with s hs hsT
    exact hs.trans (ite_eq_left_iff.mpr fun hnot ↦ absurd hsT.2 hnot).symm
  filter_upwards [h12, ae_prod_le_of_timeMeasure P T] with p hp hpT
  exact hp.trans (ite_eq_left_iff.mpr fun hnot ↦ absurd hpT hnot)

private lemma brownianIntegrable_predRep [IsFiniteMeasure P] {T : ℝ≥0} {v : ℝ≥0 → Ω → ℝ}
    (hv : MemProgressiveL2 ℱ P T v) : BrownianIntegrable ℱ P (predRep ℱ T v) := by
  have hpred := isStronglyPredictable_predRep ℱ T v
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hmemT : MemLp (Function.uncurry (predRep ℱ T v)) 2 ((timeMeasure T).prod P) :=
    hv.2.ae_eq (ae_prod_predRep_eq hv.1).symm
  have haesm (R : ℝ≥0) :
      AEStronglyMeasurable (Function.uncurry (predRep ℱ T v)) ((timeMeasure R).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine lt_of_le_of_lt ?_ hmemT.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm S),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm T)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsub_meas :
      ((timeMeasure S).prod P).restrict (Iic T ×ˢ univ) ≤ (timeMeasure T).prod P := by
    rw [← Measure.prod_restrict]; refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (show Iic T ∩ Ioc 0 S ⊆ Ioc 0 T from fun _ hr ↦ ⟨hr.2.1, hr.1⟩)
      le_rfl
  calc ∫⁻ q, ‖Function.uncurry (predRep ℱ T v) q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeMeasure S).prod P)
      = ∫⁻ q in Iic T ×ˢ univ, ‖Function.uncurry (predRep ℱ T v) q‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((timeMeasure S).prod P) := by
        symm; refine setLIntegral_eq_of_support_subset fun q hq ↦ ?_
        simp only [mem_prod, mem_Iic, mem_univ, and_true]; simp only [Function.mem_support] at hq
        by_contra hnot; apply hq
        have h0 : predRep ℱ T v q.1 q.2 = 0 := by
          classical
          dsimp only [predRep]; split_ifs
          · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot
          · rfl
        rw [Function.uncurry_apply_pair, h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    _ ≤ ∫⁻ q, ‖Function.uncurry (predRep ℱ T v) q‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((timeMeasure T).prod P) := lintegral_mono' hsub_meas le_rfl

/-- Finite-horizon Euclidean-vector Brownian Itô process on `[0, T]`. -/
@[expose] def IsVecItoProcessOn (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemAtTimeL2 ℱ P 0 X₀ ∧ MemProgressiveL2 ℱ P T b ∧ MemProgressiveL2 ℱ P T σ ∧
    IsProgMeasurableOn ℱ T X ∧ (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
    ∀ i : Fin d, ∃ bᵢ σᵢ : ℝ≥0 → Ω → ℝ,
      Function.uncurry bᵢ =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ (b t ω).ofLp i) ∧
      Function.uncurry σᵢ =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ (σ t ω).ofLp i) ∧
      IsBrownianItoProcess hW (fun ω ↦ (X₀ ω).ofLp i) bᵢ σᵢ (fun t ω ↦ (X (min t T) ω).ofLp i)

/-- Definitional expansion of `IsVecItoProcessOn`. -/
theorem isVecItoProcessOn_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsVecItoProcessOn hW T X₀ b σ X =
      (MemAtTimeL2 ℱ P 0 X₀ ∧ MemProgressiveL2 ℱ P T b ∧ MemProgressiveL2 ℱ P T σ ∧
        IsProgMeasurableOn ℱ T X ∧ (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
        ∀ i : Fin d, ∃ bᵢ σᵢ : ℝ≥0 → Ω → ℝ,
          Function.uncurry bᵢ =ᵐ[(timeMeasure T).prod P]
            Function.uncurry (fun t ω ↦ (b t ω).ofLp i) ∧
          Function.uncurry σᵢ =ᵐ[(timeMeasure T).prod P]
            Function.uncurry (fun t ω ↦ (σ t ω).ofLp i) ∧
          IsBrownianItoProcess hW (fun ω ↦ (X₀ ω).ofLp i) bᵢ σᵢ
            (fun t ω ↦ (X (min t T) ω).ofLp i)) := by rfl

/-- Characterization of `IsVecItoProcessOn`. -/
@[simp, grind =] theorem isVecItoProcessOn_iff (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsVecItoProcessOn hW T X₀ b σ X ↔
      MemAtTimeL2 ℱ P 0 X₀ ∧ MemProgressiveL2 ℱ P T b ∧ MemProgressiveL2 ℱ P T σ ∧
        IsProgMeasurableOn ℱ T X ∧ (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
        ∀ i : Fin d, ∃ bᵢ σᵢ : ℝ≥0 → Ω → ℝ,
          Function.uncurry bᵢ =ᵐ[(timeMeasure T).prod P]
            Function.uncurry (fun t ω ↦ (b t ω).ofLp i) ∧
          Function.uncurry σᵢ =ᵐ[(timeMeasure T).prod P]
            Function.uncurry (fun t ω ↦ (σ t ω).ofLp i) ∧
          IsBrownianItoProcess hW (fun ω ↦ (X₀ ω).ofLp i) bᵢ σᵢ
            (fun t ω ↦ (X (min t T) ω).ofLp i) := by rfl

private lemma isBrownianItoProcess_stop_Iic (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (h : IsBrownianItoProcess hW X₀ b σ X) :
    IsBrownianItoProcess hW X₀ (gateTimeIic T b) (gateTimeIic T σ)
      (fun t ω ↦ X (min t T) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine isBrownianItoProcess_iff.mpr ⟨h.stronglyMeasurable_init, h.memLp_init,
    h.brownianIntegrable_drift.ite_le_const T, h.brownianIntegrable_diffusion.ite_le_const T,
    fun t ↦ (h.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    h.ae_continuous.mono fun _ hω ↦ hω.comp (continuous_id.min continuous_const), fun t ↦ ?_⟩
  filter_upwards [h.ae_eq_decomp (min t T),
    (hW.itoIntegral_indicator_Iic_indist hc h.brownianIntegrable_diffusion T).ae_eq_eval t]
    with ω hXω hIω
  have hb_ae : (fun s ↦ gateTimeIic T b s ω) =ᵐ[timeMeasure t]
      (Iic (min t T)).indicator (fun s ↦ b s ω) :=
    (ae_timeMeasure_mem_Ioc t).mono fun s hs ↦ by
      by_cases hsT : s ≤ T
      · simp [gateTimeIic, hsT, hs.2]
      · simp [gateTimeIic, hsT, show ¬ s ≤ min t T from fun hm ↦ hsT (hm.trans (min_le_right _ _))]
  have hb_eq :
      ∫ s, gateTimeIic T b s ω ∂(timeMeasure t) = ∫ s, b s ω ∂(timeMeasure (min t T)) := by
    rw [integral_congr_ae hb_ae, integral_indicator measurableSet_Iic,
      timeMeasure_restrict_Iic_of_le (min_le_left t T)]
  have hIω' : hW.itoIntegral (gateTimeIic T σ) t ω = hW.itoIntegral σ (min t T) ω := hIω
  rw [hXω, hb_eq, hIω']

/-- Existence of a finite-horizon Euclidean-vector Itô process on `[0, T]`. -/
theorem exists_isVecItoProcessOn (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : MemAtTimeL2 ℱ P 0 X₀) (hb : MemProgressiveL2 ℱ P T b)
    (hσ : MemProgressiveL2 ℱ P T σ) : ∃ X, IsVecItoProcessOn hW T X₀ b σ X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb_c := memProgressiveL2_iff_forall_coord.mp hb
  have hσ_c := memProgressiveL2_iff_forall_coord.mp hσ
  let bP (i : Fin d) := predRep ℱ T (fun s ω ↦ (b s ω).ofLp i)
  let σP (i : Fin d) := predRep ℱ T (fun s ω ↦ (σ s ω).ofLp i)
  have hbP_bi (i : Fin d) := brownianIntegrable_predRep (hb_c i)
  have hσP_bi (i : Fin d) := brownianIntegrable_predRep (hσ_c i)
  have hraw (i : Fin d) :=
    hW.isBrownianItoProcess_itoProcess hc (hX₀.coord i).1 (hX₀.coord i).2 (hbP_bi i) (hσP_bi i)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    hW.itoProcess (fun ω' ↦ (X₀ ω').ofLp i) (bP i) (σP i) (min t T) ω
  have hX_apply (t : ℝ≥0) (ω : Ω) (i : Fin d) :
      (X t ω).ofLp i = hW.itoProcess (fun ω' ↦ (X₀ ω').ofLp i) (bP i) (σP i) (min t T) ω := rfl
  have hprog_coord (i : Fin d) : IsProgMeasurableOn ℱ T (fun t ω ↦ (X t ω).ofLp i) := by
    have hpred :
        IsStronglyPredictable ℱ (hW.itoProcess (fun ω ↦ (X₀ ω).ofLp i) (bP i) (σP i)) := by
      have h0 : IsStronglyPredictable ℱ (fun _ ω ↦ (X₀ ω).ofLp i) :=
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨(hX₀.coord i).1, (hX₀.coord i).2⟩)
          |>.isStronglyPredictable
      have h1 : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s, bP i s ω ∂(timeMeasure t)) := by
        rw [show (fun t ω ↦ ∫ s, bP i s ω ∂(timeMeasure t)) = fun t ω ↦
            ∫ s in Ioc 0 t, bP i s ω ∂nnvolume by ext; rw [timeMeasure_def, nnvolume_def]]
        exact isStronglyPredictable_integral_Ioc (hbP_bi i).isStronglyPredictable
      rw [hW.itoProcess_def]
      exact (h0.add h1).add (hW.isStronglyPredictable_itoIntegral hc (hσP_bi i))
    intro t ht
    change StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Iic t × Ω ↦ hW.itoProcess (fun ω' ↦ (X₀ ω').ofLp i) (bP i) (σP i) (min p.1.1 T) p.2)
    simp_rw [show ∀ p : Iic t × Ω, min p.1.1 T = p.1.1 from fun p ↦ min_eq_left (p.1.2.trans ht)]
    exact isProgMeasurableOn_of_isStronglyPredictable (T := T) hpred t ht
  refine ⟨X, hX₀, hb, hσ, isProgMeasurableOn_of_forall_coord hprog_coord,
    (eventually_all.mpr fun i ↦ (hraw i).ae_continuous.mono fun _ hω ↦
      hω.comp (continuous_id.min continuous_const)).mono fun _ hω ↦
        ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi hω)).continuousOn,
    fun i ↦ ⟨gateTimeIic T (bP i), gateTimeIic T (σP i),
      (ae_prod_predRep_eq (hb_c i).1).mp ((ae_prod_le_of_timeMeasure P T).mono fun _ hpT hp ↦
        (ite_eq_left_iff.mpr fun hnot ↦ absurd hpT hnot).trans hp),
      (ae_prod_predRep_eq (hσ_c i).1).mp ((ae_prod_le_of_timeMeasure P T).mono fun _ hpT hp ↦
        (ite_eq_left_iff.mpr fun hnot ↦ absurd hpT hnot).trans hp),
      by simpa only [hX_apply, min_assoc, min_self] using
        isBrownianItoProcess_stop_Iic hW hc T (hraw i)⟩⟩

/-- Canonical Euclidean-vector Itô process on `[0, T]` associated with `(X₀, b, σ)`. -/
def vecItoProcessOn (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ MemAtTimeL2 ℱ P 0 X₀ ∧
      MemProgressiveL2 ℱ P T b ∧ MemProgressiveL2 ℱ P T σ then
    (exists_isVecItoProcessOn hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Definitional expansion of `vecItoProcessOn`. -/
theorem vecItoProcessOn_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    vecItoProcessOn hW T X₀ b σ = by
      classical
      exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ MemAtTimeL2 ℱ P 0 X₀ ∧
          MemProgressiveL2 ℱ P T b ∧ MemProgressiveL2 ℱ P T σ then
        (exists_isVecItoProcessOn hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := by rfl

/-- `vecItoProcessOn hW T X₀ b σ` satisfies `IsVecItoProcessOn hW T X₀ b σ`. -/
theorem isVecItoProcessOn_vecItoProcessOn (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : MemAtTimeL2 ℱ P 0 X₀) (hb : MemProgressiveL2 ℱ P T b)
    (hσ : MemProgressiveL2 ℱ P T σ) :
    IsVecItoProcessOn hW T X₀ b σ (vecItoProcessOn hW T X₀ b σ) := by
  classical
  rw [vecItoProcessOn_def]; split_ifs with h
  · exact (exists_isVecItoProcessOn hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec
  · exact absurd ⟨hc, hX₀, hb, hσ⟩ h

/-- The zero process satisfies `IsVecItoProcessOn` with zero initial value, drift, and
diffusion. -/
theorem isVecItoProcessOn_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    IsVecItoProcessOn hW T (0 : Ω → EuclideanSpace ℝ (Fin d)) 0 0 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  refine ⟨memAtTimeL2_zero ℱ P 0, memProgressiveL2_zero ℱ P T, memProgressiveL2_zero ℱ P T,
    isProgMeasurableOn_zero ℱ T, .of_forall fun _ ↦ continuousOn_const, fun _ ↦
      ⟨0, 0, .rfl, .rfl, isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero,
        h0_bi, h0_bi, fun _ ↦ stronglyMeasurable_zero, .of_forall fun _ ↦ continuous_const,
        fun t ↦ ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hI0 ↦ by
          have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [hI0']⟩⟩⟩

namespace IsVecItoProcessOn

variable {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
  {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
  {b σ b₁ σ₁ b₂ σ₂ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Initial-state membership in `MemAtTimeL2 ℱ P 0`. -/
theorem memAtTimeL2_init (h : IsVecItoProcessOn hW T X₀ b σ X) : MemAtTimeL2 ℱ P 0 X₀ := h.1

/-- Drift membership in `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_drift (h : IsVecItoProcessOn hW T X₀ b σ X) :
    MemProgressiveL2 ℱ P T b := h.2.1

/-- Diffusion membership in `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_diffusion (h : IsVecItoProcessOn hW T X₀ b σ X) :
    MemProgressiveL2 ℱ P T σ := h.2.2.1

/-- Progressive measurability of `X` on `[0, T]`. -/
theorem isProgMeasurableOn (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsProgMeasurableOn ℱ T X := h.2.2.2.1

/-- Almost-sure sample-path continuity of `X` on `[0, T]`. -/
theorem ae_continuousOn (h : IsVecItoProcessOn hW T X₀ b σ X) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T) := h.2.2.2.2.1

/-- At time `0`, `X 0` agrees `P`-almost everywhere with `X₀`. -/
theorem zero_ae_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsVecItoProcessOn hW T X₀ b σ X) : X 0 =ᵐ[P] X₀ :=
  (eventually_all.mpr fun i ↦ by
    obtain ⟨_, _, _, _, hi⟩ := h.2.2.2.2.2 i
    exact (hi.zero_ae_eq hc).mono fun _ hω ↦ by simpa using hω).mono fun _ hω ↦ by
      ext i; exact hω i

/-- Congruence of `IsVecItoProcessOn` under a.e.-equal data and indistinguishable paths. -/
theorem congr (h : IsVecItoProcessOn hW T X₀ b₁ σ₁ X)
    (hY₀ : MemAtTimeL2 ℱ P 0 Y₀) (hXY₀ : X₀ =ᵐ[P] Y₀) (hb₂ : MemProgressiveL2 ℱ P T b₂)
    (hb_ae : Function.uncurry b₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry b₂)
    (hσ₂ : MemProgressiveL2 ℱ P T σ₂)
    (hσ_ae : Function.uncurry σ₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry σ₂)
    (hY_prog : IsProgMeasurableOn ℱ T Y)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hXY : ∀ t ≤ T, X t =ᵐ[P] Y t) : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y := by
  refine ⟨hY₀, hb₂, hσ₂, hY_prog, hY_cont, fun i ↦ ?_⟩
  obtain ⟨bᵢ, σᵢ, hbᵢ, hσᵢ, hi⟩ := h.2.2.2.2.2 i
  refine ⟨bᵢ, σᵢ,
    hbᵢ.trans (hb_ae.mono fun _ hp ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hp),
    hσᵢ.trans (hσ_ae.mono fun _ hp ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hp),
    isBrownianItoProcess_iff.mpr ⟨(hY₀.coord i).1, (hY₀.coord i).2,
      hi.brownianIntegrable_drift, hi.brownianIntegrable_diffusion,
      fun t ↦ ((hY_prog.coord i).stronglyMeasurable_eval (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)),
      hY_cont.mono fun _ hω ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        ((continuousOn_iff_continuous_domRestrict.mp hω).comp
          ((continuous_id.min continuous_const).subtype_mk fun t ↦ ⟨zero_le, min_le_right t T⟩)),
      fun t ↦ ?_⟩⟩
  filter_upwards [hXY (min t T) (min_le_right t T), hi.ae_eq_decomp t, hXY₀] with ω hYt hXt h0
  rw [← congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hYt, hXt,
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h0]

/-- Membership in `MemContinuousL2` and Doob $L^2$-supremum bound for `IsVecItoProcessOn`. -/
theorem memContinuousL2_and_integral_sq_sSup_le (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsVecItoProcessOn hW T X₀ b σ X) :
    MemContinuousL2 ℱ P T X ∧
      ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
        3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂P + 3 * (T : ℝ) * expectedTimeEnergy P T b +
          12 * expectedTimeEnergy P T σ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S (i : Fin d) (ω : Ω) : ℝ := sSup ((fun t ↦ |(X (min t T) ω).ofLp i|) '' Icc 0 T)
  let SX (ω : Ω) : ℝ := sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  have hS_lp_le (i : Fin d) : MemLp (S i) 2 P ∧
      ∫ ω, S i ω ^ 2 ∂P ≤ 3 * ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P +
        3 * (T : ℝ) * ∫ p, ((b p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) +
        12 * ∫ p, ((σ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) := by
    obtain ⟨bᵢ, σᵢ, hbᵢ, hσᵢ, hi⟩ := h.2.2.2.2.2 i
    have hbi_eq : ∫ p, bᵢ p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) =
        ∫ p, ((b p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) :=
      integral_congr_ae (hbᵢ.mono fun p hp ↦ by dsimp [Function.uncurry] at hp ⊢; rw [hp])
    have hσi_eq : ∫ p, σᵢ p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) =
        ∫ p, ((σ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) :=
      integral_congr_ae (hσᵢ.mono fun p hp ↦ by dsimp [Function.uncurry] at hp ⊢; rw [hp])
    refine ⟨hi.memLp_sSup_abs_Icc hc T, (hi.integral_sq_sSup_abs_Icc_le hc T).trans_eq ?_⟩
    rw [hbi_eq, hσi_eq]
  have hSX_le : ∀ᵐ ω ∂P, 0 ≤ SX ω ∧ SX ω ^ 2 ≤ ∑ i : Fin d, S i ω ^ 2 := by
    filter_upwards [h.ae_continuousOn] with ω hcX
    have hbdd : BddAbove ((fun t ↦ ‖X t ω‖) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove
    have hnn : 0 ≤ SX ω := (norm_nonneg (X 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    refine ⟨hnn, (pow_le_pow_left₀ hnn
      (csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hci : ContinuousOn (fun r ↦ |(X (min r T) ω).ofLp i|) (Icc 0 T) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hcX).abs).congr
        fun r hr ↦ by simp [min_eq_left hr.2]
    have hle_i : |(X t ω).ofLp i| ≤ S i ω := by
      simpa [min_eq_left ht.2] using
        le_csSup (isCompact_Icc.image_of_continuousOn hci).bddAbove ⟨t, ht, rfl⟩
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle_i 2
  have hSX_aesm : AEStronglyMeasurable SX P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) T)
    have : Countable D := hDc.to_subtype
    refine (Measurable.iSup fun q : D ↦
      ((h.isProgMeasurableOn.stronglyMeasurable_eval q.1.2.2).mono (ℱ.le _)).norm.measurable)
        |>.aestronglyMeasurable.congr (h.ae_continuousOn.mono fun ω hcX ↦ ?_)
    dsimp only [SX]; rw [Set.image_eq_range, sSup_range]
    exact hDd.ciSup' (continuousOn_iff_continuous_domRestrict.mp hcX.norm)
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin d, |S i ω|) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hS_lp_le i).1.abs
  have hSX_lp : MemLp SX 2 P := hsum_lp.of_le hSX_aesm (hSX_le.mono fun ω ⟨hnn, hsq⟩ ↦ by
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact (sq_le_sq₀ hnn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp (hsq.trans (by
      simpa [sq_abs] using
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (S i ω)))))
  refine ⟨⟨h.isProgMeasurableOn, h.ae_continuousOn, hSX_lp⟩, ?_⟩
  have hint_le : ∫ ω, SX ω ^ 2 ∂P ≤ ∑ i : Fin d, ∫ ω, S i ω ^ 2 ∂P :=
    (integral_mono_ae hSX_lp.integrable_sq
      (integrable_finsetSum Finset.univ fun i _ ↦ (hS_lp_le i).1.integrable_sq)
      (hSX_le.mono fun _ hω ↦ hω.2)).trans_eq
      (integral_finsetSum Finset.univ fun i _ ↦ (hS_lp_le i).1.integrable_sq)
  have hsum_X0 : ∑ i : Fin d, ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P = ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (h.memAtTimeL2_init.coord i).2.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω ↦ (EuclideanSpace.real_norm_sq_eq (X₀ ω)).symm)
  have hsum_en (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hu : MemProgressiveL2 ℱ P T u) :
      ∑ i : Fin d, ∫ p, ((u p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) =
        expectedTimeEnergy P T u := by
    have hi (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ ((u p.1 p.2).ofLp i) ^ 2)
        ((timeMeasure T).prod P) := (memProgressiveL2_iff_forall_coord.mp hu i).2.integrable_sq
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi i, expectedTimeEnergy_def]
    exact integral_congr_ae (.of_forall fun p ↦ (EuclideanSpace.real_norm_sq_eq (u p.1 p.2)).symm)
  calc ∫ ω, SX ω ^ 2 ∂P
      ≤ ∑ i : Fin d, (3 * ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P +
          3 * (T : ℝ) * ∫ p, ((b p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) +
          12 * ∫ p, ((σ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P)) :=
        hint_le.trans (Finset.sum_le_sum fun i _ ↦ (hS_lp_le i).2)
    _ = 3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂P + 3 * (T : ℝ) * expectedTimeEnergy P T b +
          12 * expectedTimeEnergy P T σ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_X0,
          hsum_en b h.memProgressiveL2_drift, hsum_en σ h.memProgressiveL2_diffusion]

/-- Membership in `MemContinuousL2 ℱ P T` extracted from `IsVecItoProcessOn`. -/
theorem memContinuousL2 (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsVecItoProcessOn hW T X₀ b σ X) : MemContinuousL2 ℱ P T X :=
  (h.memContinuousL2_and_integral_sq_sSup_le hc).1

/-- Doob $L^2$-supremum bound on `[0, T]` extracted from `IsVecItoProcessOn`. -/
theorem integral_sq_sSup_norm_Icc_le (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsVecItoProcessOn hW T X₀ b σ X) :
    ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
      3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂P + 3 * (T : ℝ) * expectedTimeEnergy P T b +
        12 * expectedTimeEnergy P T σ :=
  (h.memContinuousL2_and_integral_sq_sSup_le hc).2

/-- Closure of `IsVecItoProcessOn` under addition. -/
theorem add (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y) :
    IsVecItoProcessOn hW T (X₀ + Y₀) (b₁ + b₂) (σ₁ + σ₂) (X + Y) := by
  refine ⟨h₁.memAtTimeL2_init.add h₂.memAtTimeL2_init,
    h₁.memProgressiveL2_drift.add h₂.memProgressiveL2_drift,
    h₁.memProgressiveL2_diffusion.add h₂.memProgressiveL2_diffusion,
    h₁.isProgMeasurableOn.add h₂.isProgMeasurableOn,
    (h₁.ae_continuousOn.and h₂.ae_continuousOn).mono fun _ ⟨c₁, c₂⟩ ↦ c₁.add c₂, fun i ↦ ?_⟩
  obtain ⟨b₁i, σ₁i, hb₁i, hσ₁i, h₁i⟩ := h₁.2.2.2.2.2 i
  obtain ⟨b₂i, σ₂i, hb₂i, hσ₂i, h₂i⟩ := h₂.2.2.2.2.2 i
  exact ⟨b₁i + b₂i, σ₁i + σ₂i, hb₁i.add hb₂i, hσ₁i.add hσ₂i, h₁i.add hc h₂i⟩

/-- Closure of `IsVecItoProcessOn` under scalar multiplication. -/
theorem smul (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (r : ℝ) (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsVecItoProcessOn hW T (fun ω ↦ r • X₀ ω) (fun t ω ↦ r • b t ω) (fun t ω ↦ r • σ t ω)
      (fun t ω ↦ r • X t ω) := by
  refine ⟨h.memAtTimeL2_init.smul r, h.memProgressiveL2_drift.smul r,
    h.memProgressiveL2_diffusion.smul r, h.isProgMeasurableOn.smul r,
    h.ae_continuousOn.mono fun _ hω ↦ hω.const_smul r, fun i ↦ ?_⟩
  obtain ⟨bᵢ, σᵢ, hbᵢ, hσᵢ, hi⟩ := h.2.2.2.2.2 i
  exact ⟨fun t ω ↦ r * bᵢ t ω, fun t ω ↦ r * σᵢ t ω,
    hbᵢ.mono fun p hp ↦ by dsimp [Function.uncurry] at hp ⊢; rw [hp],
    hσᵢ.mono fun p hp ↦ by dsimp [Function.uncurry] at hp ⊢; rw [hp], hi.const_mul hc r⟩

/-- Closure of `IsVecItoProcessOn` under negation. -/
theorem neg (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsVecItoProcessOn hW T (-X₀) (-b) (-σ) (-X) := by
  simpa only [show (fun ω ↦ (-1 : ℝ) • X₀ ω) = -X₀ by ext; simp,
    show (fun t ω ↦ (-1 : ℝ) • b t ω) = -b by ext; simp,
    show (fun t ω ↦ (-1 : ℝ) • σ t ω) = -σ by ext; simp,
    show (fun t ω ↦ (-1 : ℝ) • X t ω) = -X by ext; simp] using h.smul hc (-1)

/-- Closure of `IsVecItoProcessOn` under subtraction. -/
theorem sub (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y) :
    IsVecItoProcessOn hW T (X₀ - Y₀) (b₁ - b₂) (σ₁ - σ₂) (X - Y) := by
  simpa only [sub_eq_add_neg] using h₁.add hc (h₂.neg hc)

/-- Closure of `IsVecItoProcessOn` under constant matrix-vector multiplication `matVecMul M`. -/
theorem matVecMul_const (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (M : Matrix (Fin d₁) (Fin d) ℝ) (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsVecItoProcessOn hW T (fun ω ↦ matVecMul M (X₀ ω)) (fun t ω ↦ matVecMul M (b t ω))
      (fun t ω ↦ matVecMul M (σ t ω)) (fun t ω ↦ matVecMul M (X t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hsum_ito (i : Fin d₁) : ∀ (s : Finset (Fin d)),
      ∃ b_s σ_s : ℝ≥0 → Ω → ℝ,
        Function.uncurry b_s =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (fun t ω ↦ ∑ j ∈ s, M i j * (b t ω).ofLp j) ∧
        Function.uncurry σ_s =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (fun t ω ↦ ∑ j ∈ s, M i j * (σ t ω).ofLp j) ∧
        IsBrownianItoProcess hW (fun ω ↦ ∑ j ∈ s, M i j * (X₀ ω).ofLp j) b_s σ_s
          (fun t ω ↦ ∑ j ∈ s, M i j * (X (min t T) ω).ofLp j) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, .rfl, .rfl,
        isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h0_bi,
          fun _ ↦ stronglyMeasurable_zero, .of_forall fun _ ↦ continuous_const,
          fun t ↦ ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hI0 ↦ by
            have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [hI0']⟩⟩
    | @insert k s hks ih =>
      obtain ⟨bs, σs, hbs, hσs, his⟩ := ih; obtain ⟨bk, σk, hbk, hσk, hik⟩ := h.2.2.2.2.2 k
      refine ⟨(fun t ω ↦ M i k * bk t ω) + bs, (fun t ω ↦ M i k * σk t ω) + σs, ?_, ?_, ?_⟩
      · filter_upwards [hbk, hbs] with p h1 h2
        dsimp [Function.uncurry] at h1 h2 ⊢; rw [Finset.sum_insert hks, h1, h2]
      · filter_upwards [hσk, hσs] with p h1 h2
        dsimp [Function.uncurry] at h1 h2 ⊢; rw [Finset.sum_insert hks, h1, h2]
      · convert (hik.const_mul hc (M i k)).add hc his using 1 <;>
          ext <;> simp [Finset.sum_insert hks]
  refine ⟨h.memAtTimeL2_init.matVecMul M,
    h.memProgressiveL2_drift.matVecMul (memDetLinfty_const T M),
    h.memProgressiveL2_diffusion.matVecMul (memDetLinfty_const T M),
    fun t ht ↦ by simpa only [matVecCLM_apply] using
      (matVecCLM M).continuous.comp_stronglyMeasurable (h.isProgMeasurableOn t ht),
    h.ae_continuousOn.mono fun _ hω ↦ by simpa only [Function.comp_def, matVecCLM_apply] using
      (matVecCLM M).continuous.comp_continuousOn hω, fun i ↦ ?_⟩
  obtain ⟨bi, σi, hbi, hσi, hii⟩ := hsum_ito i Finset.univ
  exact ⟨bi, σi,
    hbi.trans (.of_forall fun _ ↦ by simp [Function.uncurry, Matrix.mulVec, dotProduct]),
    hσi.trans (.of_forall fun _ ↦ by simp [Function.uncurry, Matrix.mulVec, dotProduct]),
    by simpa [Matrix.mulVec, dotProduct] using hii⟩

/-- Uniqueness up to indistinguishability on `[0, T]` for `IsVecItoProcessOn`. -/
theorem ae_eq_on_Icc (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b σ X) (h₂ : IsVecItoProcessOn hW T X₀ b σ Y) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = Y t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdiff := h₁.sub hc h₂
  have hsq : ∫ ω, (sSup ((fun t ↦ ‖(X - Y) t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤ 0 := by
    simpa [expectedTimeEnergy_def] using hdiff.integral_sq_sSup_norm_Icc_le hc
  have h0_ae : (fun ω ↦ (sSup ((fun t ↦ ‖(X - Y) t ω‖) '' Icc 0 T)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hdiff.memContinuousL2 hc).2.2.integrable_sq).mp
      (le_antisymm hsq (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [h0_ae, hdiff.ae_continuousOn] with ω h0 hcXY t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((le_csSup (isCompact_Icc.image_of_continuousOn hcXY.norm).bddAbove ⟨t, ht, rfl⟩).trans_eq
      (sq_eq_zero_iff.mp h0)))

end IsVecItoProcessOn

/-- Coordinate projection of an $L^2$ space-time process on `[0, T]` onto `(timeMeasure u).prod P`
for `u ≤ T`. -/
theorem memLp_coord_timeMeasure {k : ℕ} {T u : ℝ≥0} [SFinite P] (hu : u ≤ T)
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hv : MemLp (Function.uncurry v) 2 ((timeMeasure T).prod P)) (idx : Fin k) :
    MemLp (fun p : ℝ≥0 × Ω ↦ (v p.1 p.2).ofLp idx) 2 ((timeMeasure u).prod P) := by
  have hle := prod_timeMeasure_mono P hu
  exact (hv.mono_measure hle).of_le
    ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) idx).comp_aestronglyMeasurable
      (hv.mono_measure hle).aestronglyMeasurable)
    (.of_forall fun p ↦ PiLp.norm_apply_le (v p.1 p.2) idx)

private lemma integral_prod_sub_eq_setIntegral_Ioc [SFinite P] {T s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ T) {F : ℝ≥0 × Ω → ℝ} (hF : Integrable F ((timeMeasure T).prod P)) :
    ∫ p, F p ∂((timeMeasure t).prod P) - ∫ p, F p ∂((timeMeasure s).prod P) =
      ∫ p in Ioc s t ×ˢ univ, F p ∂((timeMeasure T).prod P) := by
  have hres (r : ℝ≥0) (hr : r ≤ T) : ∫ p, F p ∂((timeMeasure r).prod P) =
      ∫ p in Iic r ×ˢ univ, F p ∂((timeMeasure T).prod P) := by
    rw [← Measure.prod_restrict, timeMeasure_restrict_Iic_of_le hr, Measure.restrict_univ]
  have hunion : (Iic s ×ˢ (univ : Set Ω)) ∪ (Ioc s t ×ˢ univ) = Iic t ×ˢ univ := by
    ext ⟨u, _⟩; simp only [mem_union, mem_prod, mem_Iic, mem_univ, and_true, mem_Ioc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hst) And.right,
      fun h ↦ by by_cases hus : u ≤ s <;> [exact Or.inl hus; exact Or.inr ⟨lt_of_not_ge hus, h⟩]⟩
  rw [hres t ht, hres s (hst.trans ht), ← hunion,
    setIntegral_union (disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ not_lt_of_ge h1.1 h2.1.1)
      (measurableSet_Ioc.prod MeasurableSet.univ) hF.integrableOn hF.integrableOn]; ring

private lemma integral_det_ac_ibp_Ioc {f f' h : ℝ → ℝ} {T t : ℝ≥0} (ht : t ≤ T) {g₀ : ℝ}
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T)
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (f' r) r)
    (hh : IntegrableOn h (Ioc (0 : ℝ) t) volume) :
    f t * (g₀ + ∫ u in Ioc (0 : ℝ) t, h u) - f 0 * g₀ =
      ∫ s in Ioc (0 : ℝ) t, (f' s * (g₀ + ∫ u in Ioc (0 : ℝ) s, h u) + f s * h s) := by
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have hf_ac_t : AbsolutelyContinuousOnInterval f 0 t :=
    hf_ac.mono (by rw [uIcc_of_le ht0, uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right htT)
  have hh_int : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr hh
  let g_ivl : ℝ → ℝ := fun s ↦ g₀ + ∫ u in (0 : ℝ)..s, h u
  have hg_ac : AbsolutelyContinuousOnInterval g_ivl 0 t :=
    (LipschitzWith.const g₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hh_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hibp := (hf_ac_t.integral_deriv_mul_eq_sub hg_ac).symm
  rw [show g_ivl 0 = g₀ by simp [g_ivl],
    show g_ivl t = g₀ + ∫ u in Ioc (0 : ℝ) t, h u by
      simp [g_ivl, intervalIntegral.integral_of_le ht0],
    intervalIntegral.integral_of_le ht0] at hibp
  refine hibp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hf_deriv,
    ae_restrict_of_ae hh_int.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc]
    with s hdf hdg hs
  have hd_g : HasDerivAt g_ivl (h s) s :=
    (hdg (by rw [uIcc_of_le ht0]; exact ⟨hs.1.le, hs.2⟩) 0 left_mem_uIcc).const_add g₀
  rw [hdf.deriv, hd_g.deriv, show g_ivl s = g₀ + ∫ u in Ioc (0 : ℝ) s, h u by
    simp [g_ivl, intervalIntegral.integral_of_le hs.1.le]]

private lemma matrix_entry_norm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  have hnn : 0 ≤ ∑ r : Fin m, ∑ c : Fin n, ‖M r c‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdef : ‖M‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (M r c) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num [Real.norm_eq_abs, sq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, hdef]
  exact (Finset.single_le_sum (f := fun c ↦ (M i c) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ c : Fin n, (M r c) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma integrable_det_entry_mul_prod {m n : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} (hM : MemDetLinfty T M) (i : Fin m) (j : Fin n)
    {g : ℝ≥0 × Ω → ℝ} (hg : Integrable g ((timeMeasure t).prod P)) :
    Integrable (fun p : ℝ≥0 × Ω ↦ M (p.1 : ℝ) i j * g p) ((timeMeasure t).prod P) := by
  obtain ⟨C, _, hC⟩ := hM.exists_ae_norm_le
  have hM_sm : StronglyMeasurable (fun r : Iic T ↦ M (r : ℝ) i j) :=
    (continuous_id.matrix_elem i j).comp_stronglyMeasurable hM.stronglyMeasurable_Iic
  let cap : ℝ≥0 × Ω → Iic T := fun p ↦ ⟨min p.1 T, min_le_right _ _⟩
  have hcap : Measurable cap := (measurable_fst.min measurable_const).subtype_mk
  have haesm_M :
      AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M (p.1 : ℝ) i j) ((timeMeasure t).prod P) :=
    (hM_sm.comp_measurable hcap).aestronglyMeasurable.congr
      ((ae_prod_le_of_timeMeasure P t).mono fun p hpt ↦ by
        dsimp [cap]; rw [min_eq_left (hpt.trans ht)])
  have hM_ae : ∀ᵐ u : ℝ≥0 ∂(timeMeasure t), ‖M (u : ℝ)‖ ≤ C := by
    have hmap : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t), ‖M r‖ ≤ C := by
      rw [map_coe_timeMeasure t]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))) hC
    exact ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap
  refine (hg.norm.const_mul C).mono' (haesm_M.mul hg.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM_ae] with p hp
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((matrix_entry_norm_le (M (p.1 : ℝ)) i j).trans hp) (norm_nonneg _)

namespace IsVecItoProcessOn

variable {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}

/-- **Deterministic Carathéodory matrix-weighted Itô product rule on `[0, t]` (`t ≤ T`)**. -/
theorem integral_inner_matVecMul_eq {X₀ : Ω → EuclideanSpace ℝ (Fin d₁)}
    {b₁ σ₁ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₁)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d₂)}
    {b₂ σ₂ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y)
    {Φ Φ' : ℝ → Matrix (Fin d₂) (Fin d₁) ℝ} (hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T)
    (hΦ' : MemDetLinfty T Φ')
    (hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Φ (Φ' s) s)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ⟪matVecMul (Φ t) (X t ω), Y t ω⟫_ℝ ∂P -
        ∫ ω, ⟪matVecMul (Φ 0) (X₀ ω), Y₀ ω⟫_ℝ ∂P =
      ∫ p, (⟪matVecMul (Φ' (p.1 : ℝ)) (X p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (b₁ p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (X p.1 p.2), b₂ p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (σ₁ p.1 p.2), σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_linf : MemDetLinfty T Φ := memDetLinfty_of_continuousOn
    (by simpa only [uIcc_of_le T.coe_nonneg] using hΦ_ac.continuousOn)
  have hX := (h₁.memContinuousL2 hc).memProgressiveL2.2
  have hY := (h₂.memContinuousL2 hc).memProgressiveL2.2
  let k_fn (i : Fin d₂) (j : Fin d₁) (p : ℝ≥0 × Ω) : ℝ :=
    (X p.1 p.2).ofLp j * (b₂ p.1 p.2).ofLp i + (b₁ p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i +
      (σ₁ p.1 p.2).ofLp j * (σ₂ p.1 p.2).ofLp i
  have hk_int (i : Fin d₂) (j : Fin d₁) (u : ℝ≥0) (hu : u ≤ T) :
      Integrable (k_fn i j) ((timeMeasure u).prod P) :=
    (((memLp_coord_timeMeasure hu hX j).integrable_mul
      (memLp_coord_timeMeasure hu h₂.memProgressiveL2_drift.2 i)).add
      ((memLp_coord_timeMeasure hu h₁.memProgressiveL2_drift.2 j).integrable_mul
        (memLp_coord_timeMeasure hu hY i))).add
      ((memLp_coord_timeMeasure hu h₁.memProgressiveL2_diffusion.2 j).integrable_mul
        (memLp_coord_timeMeasure hu h₂.memProgressiveL2_diffusion.2 i))
  have hentry_int (i : Fin d₂) (j : Fin d₁) : Integrable (fun p : ℝ≥0 × Ω ↦
      Φ' (p.1 : ℝ) i j * ((X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i) +
        Φ (p.1 : ℝ) i j * k_fn i j p) ((timeMeasure t).prod P) :=
    (integrable_det_entry_mul_prod ht hΦ' i j ((memLp_coord_timeMeasure ht hX j).integrable_mul
      (memLp_coord_timeMeasure ht hY i))).add
      (integrable_det_entry_mul_prod ht hΦ_linf i j (hk_int i j t ht))
  have hentry (i : Fin d₂) (j : Fin d₁) :
      Φ t i j * (∫ ω, (X t ω).ofLp j * (Y t ω).ofLp i ∂P) -
          Φ 0 i j * (∫ ω, (X₀ ω).ofLp j * (Y₀ ω).ofLp i ∂P) =
        ∫ p, (Φ' (p.1 : ℝ) i j * ((X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i) +
          Φ (p.1 : ℝ) i j * k_fn i j p) ∂((timeMeasure t).prod P) := by
    let clM : Matrix (Fin d₂) (Fin d₁) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun M ↦ by change |M i j| ≤ 1 * ‖M‖; rw [one_mul]; exact matrix_entry_norm_le M i j)
    have hfij_ac : AbsolutelyContinuousOnInterval (fun r ↦ Φ r i j) 0 T :=
      hΦ_ac.comp_of_contDiffAt (φ := clM) fun _ _ ↦ clM.contDiff.contDiffAt
    have hfij_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt (fun s ↦ Φ s i j) (Φ' r i j) r :=
      hΦ_deriv.mono fun r hr ↦ clM.hasFDerivAt.comp_hasDerivAt r hr
    let ψ : ℝ≥0 → ℝ := fun u ↦ if u ≤ T then ∫ ω, k_fn i j (u, ω) ∂P else 0
    let h_real : ℝ → ℝ := fun s ↦ ψ s.toNNReal
    let g₀ : ℝ := ∫ ω, (X₀ ω).ofLp j * (Y₀ ω).ofLp i ∂P
    have hh_ioc : IntegrableOn h_real (Ioc (0 : ℝ) t) volume := by
      have hψ_int : Integrable ψ (timeMeasure t) :=
        (hk_int i j t ht).integral_prod_left.congr ((ae_timeMeasure_mem_Ioc t).mono fun u hu ↦
          (ite_eq_left_iff.mpr fun hnot ↦ absurd (hu.2.trans ht) hnot).symm)
      rwa [show ψ = h_real ∘ ((↑) : ℝ≥0 → ℝ) by ext u; simp [h_real, Real.toNNReal_coe],
        ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
        map_coe_timeMeasure] at hψ_int
    have hg_eq (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) :
        ∫ ω, (X s.toNNReal ω).ofLp j * (Y s.toNNReal ω).ofLp i ∂P =
          g₀ + ∫ u in Ioc 0 s, h_real u := by
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_toNNReal hst).trans (by simpa using ht)
      obtain ⟨b₁j, σ₁j, hb₁j, hσ₁j, h₁j⟩ := h₁.2.2.2.2.2 j
      obtain ⟨b₂i, σ₂i, hb₂i, hσ₂i, h₂i⟩ := h₂.2.2.2.2.2 i
      have hmul := h₁j.integral_mul_eq hc h₂i s.toNNReal
      simp only [min_eq_left hsT] at hmul
      have hprod_eq : ∫ p, ((X (min p.1 T) p.2).ofLp j * b₂i p.1 p.2 +
            b₁j p.1 p.2 * (Y (min p.1 T) p.2).ofLp i + σ₁j p.1 p.2 * σ₂i p.1 p.2)
            ∂((timeMeasure s.toNNReal).prod P) =
          ∫ p, k_fn i j p ∂((timeMeasure s.toNNReal).prod P) := by
        refine integral_congr_ae ?_
        filter_upwards [hb₁j.filter_mono (ae_mono (prod_timeMeasure_mono P hsT)),
          hσ₁j.filter_mono (ae_mono (prod_timeMeasure_mono P hsT)),
          hb₂i.filter_mono (ae_mono (prod_timeMeasure_mono P hsT)),
          hσ₂i.filter_mono (ae_mono (prod_timeMeasure_mono P hsT)),
          ae_prod_le_of_timeMeasure P s.toNNReal] with p hb1 hσ1 hb2 hσ2 hps
        dsimp only [Function.uncurry, k_fn] at hb1 hσ1 hb2 hσ2 ⊢
        rw [min_eq_left (hps.trans hsT), hb1, hσ1, hb2, hσ2]
      rw [hmul, hprod_eq, integral_prod _ (hk_int i j s.toNNReal hsT)]; congr 1
      rw [integral_congr_ae ((ae_timeMeasure_mem_Ioc s.toNNReal).mono fun u hu ↦
          (ite_eq_left_iff.mpr fun hnot ↦ absurd (hu.2.trans hsT) hnot).symm),
        integral_timeMeasure_eq_setIntegral, Real.coe_toNNReal s hs0]
    have hibp := integral_det_ac_ibp_Ioc ht (g₀ := g₀) hfij_ac hfij_deriv hh_ioc
    rw [show g₀ + ∫ u in Ioc (0 : ℝ) t, h_real u =
        ∫ ω, (X t ω).ofLp j * (Y t ω).ofLp i ∂P by
      simpa only [Real.toNNReal_coe] using (hg_eq t t.coe_nonneg le_rfl).symm] at hibp
    have hibp' : Φ t i j * (∫ ω, (X t ω).ofLp j * (Y t ω).ofLp i ∂P) - Φ 0 i j * g₀ =
        ∫ s in Ioc (0 : ℝ) t,
          (Φ' (s.toNNReal : ℝ) i j * (∫ ω, (X s.toNNReal ω).ofLp j * (Y s.toNNReal ω).ofLp i ∂P) +
            Φ (s.toNNReal : ℝ) i j * (∫ ω, k_fn i j (s.toNNReal, ω) ∂P)) := by
      refine hibp.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_toNNReal hs.2).trans (by simpa using ht)
      rw [← hg_eq s hs.1.le hs.2]; dsimp only [h_real, ψ]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsT hnot, Real.coe_toNNReal s hs.1.le]
    rw [hibp', ← integral_timeMeasure_eq_setIntegral t
      (fun u : ℝ≥0 ↦ Φ' (u : ℝ) i j * (∫ ω, (X u ω).ofLp j * (Y u ω).ofLp i ∂P) +
        Φ (u : ℝ) i j * (∫ ω, k_fn i j (u, ω) ∂P)),
      integral_prod _ (hentry_int i j)]
    have hXY_int : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i)
        ((timeMeasure t).prod P) :=
      (memLp_coord_timeMeasure ht hX j).integrable_mul (memLp_coord_timeMeasure ht hY i)
    refine integral_congr_ae ?_
    filter_upwards [hXY_int.prod_right_ae, (hk_int i j t ht).prod_right_ae] with u hu1 hu2
    rw [integral_add (hu1.const_mul _) (hu2.const_mul _), integral_const_mul, integral_const_mul]
  have hinner_expand (M : Matrix (Fin d₂) (Fin d₁) ℝ) (x : EuclideanSpace ℝ (Fin d₁))
      (y : EuclideanSpace ℝ (Fin d₂)) :
      ⟪matVecMul M x, y⟫_ℝ = ∑ i : Fin d₂, ∑ j : Fin d₁, M i j * (x.ofLp j * y.ofLp i) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [matVecMul_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hLHS (M : Matrix (Fin d₂) (Fin d₁) ℝ) {r : ℝ≥0}
      {U : Ω → EuclideanSpace ℝ (Fin d₁)} {V : Ω → EuclideanSpace ℝ (Fin d₂)}
      (hU : MemAtTimeL2 ℱ P r U) (hV : MemAtTimeL2 ℱ P r V) :
      ∫ ω, ⟪matVecMul M (U ω), V ω⟫_ℝ ∂P =
        ∑ i : Fin d₂, ∑ j : Fin d₁, M i j * ∫ ω, (U ω).ofLp j * (V ω).ofLp i ∂P := by
    have hij (i : Fin d₂) (j : Fin d₁) :
        Integrable (fun ω ↦ M i j * ((U ω).ofLp j * (V ω).ofLp i)) P :=
      ((hU.coord j).2.integrable_mul (hV.coord i).2).const_mul (M i j)
    simp_rw [hinner_expand]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hij i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hRHS : ∫ p, (⟪matVecMul (Φ' (p.1 : ℝ)) (X p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (b₁ p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (X p.1 p.2), b₂ p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (σ₁ p.1 p.2), σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) =
      ∑ i : Fin d₂, ∑ j : Fin d₁, ∫ p,
        (Φ' (p.1 : ℝ) i j * ((X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i) +
          Φ (p.1 : ℝ) i j * k_fn i j p) ∂((timeMeasure t).prod P) := by
    have hsum_eq : ∑ i : Fin d₂, ∑ j : Fin d₁, ∫ p,
        (Φ' (p.1 : ℝ) i j * ((X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i) +
          Φ (p.1 : ℝ) i j * k_fn i j p) ∂((timeMeasure t).prod P) =
      ∫ p, (∑ i : Fin d₂, ∑ j : Fin d₁,
        (Φ' (p.1 : ℝ) i j * ((X p.1 p.2).ofLp j * (Y p.1 p.2).ofLp i) +
          Φ (p.1 : ℝ) i j * k_fn i j p)) ∂((timeMeasure t).prod P) := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hentry_int i j).symm
    rw [hsum_eq]; refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    simp_rw [hinner_expand, k_fn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS (Φ t) ((h₁.memContinuousL2 hc).memAtTimeL2 ht)
      ((h₂.memContinuousL2 hc).memAtTimeL2 ht),
    hLHS (Φ 0) h₁.memAtTimeL2_init h₂.memAtTimeL2_init, hRHS, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun j _ ↦ hentry i j)

/-- **Deterministic Carathéodory matrix-weighted Itô product rule on `(s, t]` (`s ≤ t ≤ T`)**. -/
theorem integral_inner_matVecMul_sub_eq {X₀ : Ω → EuclideanSpace ℝ (Fin d₁)}
    {b₁ σ₁ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₁)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d₂)}
    {b₂ σ₂ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y)
    {Φ Φ' : ℝ → Matrix (Fin d₂) (Fin d₁) ℝ} (hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T)
    (hΦ' : MemDetLinfty T Φ')
    (hΦ_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Φ (Φ' r) r)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    ∫ ω, ⟪matVecMul (Φ t) (X t ω), Y t ω⟫_ℝ ∂P -
        ∫ ω, ⟪matVecMul (Φ s) (X s ω), Y s ω⟫_ℝ ∂P =
      ∫ p in Ioc s t ×ˢ univ, (⟪matVecMul (Φ' (p.1 : ℝ)) (X p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (b₁ p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (X p.1 p.2), b₂ p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (σ₁ p.1 p.2), σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_linf : MemDetLinfty T Φ := memDetLinfty_of_continuousOn
    (by simpa only [uIcc_of_le T.coe_nonneg] using hΦ_ac.continuousOn)
  have hX := (h₁.memContinuousL2 hc).memProgressiveL2
  have hY := (h₂.memContinuousL2 hc).memProgressiveL2
  have hG_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (Φ' (p.1 : ℝ)) (X p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (b₁ p.1 p.2), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (X p.1 p.2), b₂ p.1 p.2⟫_ℝ +
        ⟪matVecMul (Φ (p.1 : ℝ)) (σ₁ p.1 p.2), σ₂ p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (((((hX.matVecMul hΦ').2.integrable_inner hY.2).add
      ((h₁.memProgressiveL2_drift.matVecMul hΦ_linf).2.integrable_inner hY.2)).add
      ((hX.matVecMul hΦ_linf).2.integrable_inner h₂.memProgressiveL2_drift.2)).add
      ((h₁.memProgressiveL2_diffusion.matVecMul hΦ_linf).2.integrable_inner
        h₂.memProgressiveL2_diffusion.2))
  linarith [h₁.integral_inner_matVecMul_eq hc h₂ hΦ_ac hΦ' hΦ_deriv ht,
    h₁.integral_inner_matVecMul_eq hc h₂ hΦ_ac hΦ' hΦ_deriv (hst.trans ht),
    integral_prod_sub_eq_setIntegral_Ioc hst ht hG_int]

section
variable {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
  {b σ b₁ σ₁ b₂ σ₂ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Expected Euclidean inner-product Itô product rule on `[0, t]` (`t ≤ T`). -/
theorem integral_inner_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P = ∫ ω, ⟪X₀ ω, Y₀ ω⟫_ℝ ∂P +
      ∫ p, (⟪X p.1 p.2, b₂ p.1 p.2⟫_ℝ + ⟪b₁ p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪σ₁ p.1 p.2, σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) := by
  have h1 := h₁.integral_inner_matVecMul_eq hc h₂
    (Φ := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (Φ' := 0)
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval (memDetLinfty_zero T)
    (.of_forall fun _ ↦ hasDerivAt_const _ _) ht
  simp only [one_matVecMul, Pi.zero_apply, zero_matVecMul, inner_zero_left, zero_add] at h1
  have hrw : ∫ p, (⟪b₁ p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪X p.1 p.2, b₂ p.1 p.2⟫_ℝ +
        ⟪σ₁ p.1 p.2, σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) =
      ∫ p, (⟪X p.1 p.2, b₂ p.1 p.2⟫_ℝ + ⟪b₁ p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪σ₁ p.1 p.2, σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  linarith

/-- Expected Euclidean inner-product Itô product rule over `(s, t]` (`s ≤ t ≤ T`). -/
theorem integral_inner_sub_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsVecItoProcessOn hW T X₀ b₁ σ₁ X) (h₂ : IsVecItoProcessOn hW T Y₀ b₂ σ₂ Y)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P - ∫ ω, ⟪X s ω, Y s ω⟫_ℝ ∂P =
      ∫ p in Ioc s t ×ˢ univ, (⟪X p.1 p.2, b₂ p.1 p.2⟫_ℝ + ⟪b₁ p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪σ₁ p.1 p.2, σ₂ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hF_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪X p.1 p.2, b₂ p.1 p.2⟫_ℝ + ⟪b₁ p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪σ₁ p.1 p.2, σ₂ p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    ((((h₁.memContinuousL2 hc).memProgressiveL2.2.integrable_inner
      h₂.memProgressiveL2_drift.2).add
      (h₁.memProgressiveL2_drift.2.integrable_inner
        (h₂.memContinuousL2 hc).memProgressiveL2.2)).add
      (h₁.memProgressiveL2_diffusion.2.integrable_inner h₂.memProgressiveL2_diffusion.2))
  linarith [h₁.integral_inner_eq hc h₂ ht, h₁.integral_inner_eq hc h₂ (hst.trans ht),
    integral_prod_sub_eq_setIntegral_Ioc hst ht hF_int]

end

end IsVecItoProcessOn

end VecItoProcess

end Papers.arxiv_2412_20650

end
