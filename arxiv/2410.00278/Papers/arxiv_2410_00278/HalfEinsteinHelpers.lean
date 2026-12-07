module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinDecomp

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic, $L^4$/$L^2$ Product, and Itô Calculus Helpers for Half-Einstein Decomposition

Supporting analytic, measure-theoretic, predictability, and multidimensional Itô-linearity helpers
used in `HalfEinsteinMartingale` and `HalfEinsteinIBP` for Proposition 2.6 in `arXiv:2410.00278v2`
(*Neural network approaches for variance reduction in fluctuation formulas* by G. A. Pavliotis,
R. Spacek, G. Stoltz, and U. Vaes):

1. Clamped-kernel, `nnvolume`/`volume` integral, and convolution-rewrite identities.
2. $L^4$/$L^2$ product bounds, predictability, and `BrownianIntegrable` regularity along `D.traj`.
3. Multidimensional Itô linearity, pathwise `IsMultiItoProcess` identities, and vanishing
   dyadic cross-variation for BV integrators (`tendstoInMeasure_zero_cross_variation`).

## Source correspondence

* `main.tex` (`arXiv:2410.00278v2`), Section 2, proof of Proposition 2.6
  (`\label{prop:var_standard_HE}`, lines 830–915 and 954–965).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology

section Helpers

/-- Identity `clampUnit (t / T) = t / T` when `0 < T` and `0 ≤ t ≤ T`. -/
lemma clampUnit_div_eq {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    clampUnit (t / T) = t / T :=
  clampUnit_eq_of_mem ⟨div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩

/-- Identity `clampUnit ((t - s) / T) = (t - s) / T` when `0 < T` and `0 ≤ s ≤ t ≤ T`. -/
lemma clampUnit_sub_div_eq {T s t : ℝ} (hT : 0 < T) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) : clampUnit ((t - s) / T) = (t - s) / T :=
  clampUnit_eq_of_mem ⟨div_nonneg (sub_nonneg.mpr hst) hT.le, (div_le_one hT).mpr (by linarith)⟩

private lemma abs_pow_four (r : ℝ) : |r| ^ 4 = r ^ 4 := by
  rw [show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, sq_abs]; ring

/-- Rewrites an interval integral on `(a : ℝ)..(b : ℝ)` against `toNNReal` to `nnvolume`. -/
lemma intervalIntegral_Ioc_toNNReal_eq_nnvolume
    (φ : ℝ≥0 → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ r in (a : ℝ)..(b : ℝ), φ r.toNNReal = ∫ s in Ioc a b, φ s ∂nnvolume := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    show ∫ r in Ioc (a : ℝ) (b : ℝ), φ r.toNNReal =
        ∫ r in Ioc (a : ℝ) (b : ℝ), φ r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) by
      rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun r (hr : r ∈ Ioc (a : ℝ) (b : ℝ)) ↦ a.coe_nonneg.trans hr.1.le],
    ← integral_indicator measurableSet_Ioc, he.integral_map,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have hmem : (s : ℝ) ∈ Ioc (a : ℝ) (b : ℝ) ↔ s ∈ Ioc a b := by
    simp only [mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  by_cases hs : s ∈ Ioc a b <;> dsimp only
  · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, Real.toNNReal_coe]
  · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]

/-- Rewrites an interval integral on `0..T` against `toNNReal` to `Ioc 0 T.toNNReal`. -/
lemma intervalIntegral_toNNReal_eq_nnvolume (φ : ℝ≥0 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T, φ r.toNNReal = ∫ s in Ioc 0 T.toNNReal, φ s ∂nnvolume := by
  simpa only [NNReal.coe_zero, Real.coe_toNNReal T hT] using
    intervalIntegral_Ioc_toNNReal_eq_nnvolume φ (zero_le : 0 ≤ T.toNNReal)

/-- Converts an `nnvolume` integral over `Iic t` on `ℝ≥0` to `Ioc 0 t`. -/
lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integrableOn_Ioc_of_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b) volume) : IntegrableOn f (Ioc a b) volume := by
  simpa only [IntegrableOn, restrict_Ioc_eq_restrict_Icc] using hf

/-- Equivalence between `Integrable (fun x ↦ (u x) ^ 4) ν` and `MemLp u 4 ν`. -/
lemma integrable_pow_four_iff_memLp_four {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {u : α → ℝ} (hu_m : AEStronglyMeasurable u ν) :
    Integrable (fun x ↦ (u x) ^ 4) ν ↔ MemLp u 4 ν := by
  have heq : (fun x ↦ ‖u x‖ ^ (4 : ℝ≥0∞).toReal) = fun x ↦ (u x) ^ 4 := by
    ext x; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_pow_four]
  rw [← integrable_norm_rpow_iff hu_m (by norm_num) ENNReal.ofNat_ne_top, heq]

/-- Product membership `MemLp (fun x ↦ u x * v x) 2 ν` from `u, v ∈ L^4(ν)`. -/
lemma memLp_two_mul_of_memLp_four {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 4 ν) (hv : MemLp v 4 ν) :
    MemLp (fun x ↦ u x * v x) 2 ν := by
  have hm := hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr
    ((((integrable_pow_four_iff_memLp_four hu.aestronglyMeasurable).mpr hu).add
      ((integrable_pow_four_iff_memLp_four hv.aestronglyMeasurable).mpr hv)).mono' (hm.pow 2)
      (.of_forall fun x ↦ ?_))
  rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.mul_apply]
  nlinarith [sq_nonneg ((u x) ^ 2 - (v x) ^ 2), sq_nonneg (u x * v x)]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Truncates a strongly predictable real process at time `T` while preserving predictability. -/
lemma isStronglyPredictable_ite_le {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (T : ℝ) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then H t ω else 0) :=
  hH.measurable.isStronglyPredictable_ite_zero (P := fun t : ℝ≥0 ↦ (t : ℝ) ≤ T)
    (measurableSet_le NNReal.continuous_coe.measurable (measurable_const (a := T)))

/-- Product integrability of `φ (D.traj q.1 q.2)` under `(timeMeasure T).prod P`. -/
lemma integrable_prod_traj_comp
    (D : StationaryItoDiffusion μ ℱ W P) (T : ℝ≥0) {φ : 𝒳 → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ μ) :
    Integrable (fun q : ℝ≥0 × Ω ↦ φ (D.traj q.1 q.2)) ((timeMeasure T).prod P) := by
  have := D.isProbabilityMeasure
  have hm := hφ_meas.comp D.measurable_uncurry_traj
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun q : ℝ≥0 × Ω ↦ ‖φ (D.traj q.1 q.2)‖ₑ) hm.eNorm.aemeasurable]
  have hconst (s : ℝ≥0) : ∫⁻ ω, ‖φ (D.traj s ω)‖ₑ ∂P = ∫⁻ x, ‖φ x‖ₑ ∂μ := by
    have hmap := lintegral_map' hφ_meas.eNorm.aemeasurable (D.hasLaw_traj s).aemeasurable
    rwa [(D.hasLaw_traj s).map_eq, eq_comm] at hmap
  simp_rw [hconst, lintegral_const]
  exact ENNReal.mul_lt_top hφ_int.hasFiniteIntegral (measure_lt_top _ _)

/-- Fubini swap between `P` and `nnvolume.restrict (Ioc 0 T)`. -/
lemma integral_prod_nnvolume_eq
    (D : StationaryItoDiffusion μ ℱ W P) (T : ℝ≥0) {F : ℝ≥0 → Ω → ℝ}
    (hF : Integrable (Function.uncurry F) ((timeMeasure T).prod P)) :
    (∫ ω, (∫ s in Ioc 0 T, F s ω ∂nnvolume) ∂P) =
      ∫ s in Ioc 0 T, (∫ ω, F s ω ∂P) ∂nnvolume := by
  have := D.isProbabilityMeasure
  simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
    (integral_prod_symm (Function.uncurry F) hF).symm.trans (integral_prod (Function.uncurry F) hF)

/-- Lifts a `P`-almost-sure property to `(timeMeasure S').prod P`. -/
lemma ae_prod_timeMeasure_lift
    (D : StationaryItoDiffusion μ ℱ W P) (S' : ℝ≥0) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S').prod P), Q p.2 := by
  have := D.isProbabilityMeasure
  have hzero : ((timeMeasure S').prod P) (univ ×ˢ toMeasurable P {ω | ¬Q ω}) = 0 := by
    rw [Measure.prod_prod, measure_toMeasurable, ae_iff.mp hQ, mul_zero]
  exact ae_iff.mpr (measure_mono_null (s := {p : ℝ≥0 × Ω | ¬Q p.2})
    (fun _ hp ↦ mem_prod.mpr ⟨mem_univ _, subset_toMeasurable P _ hp⟩) hzero)

/-- Infers `MemLp (D.diffGrad Φ k) 4 μ` from `MemLp (D.chi Φ) 2 μ`. -/
lemma memLp_diffGrad_four_of_memLp_chi_two
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain)
    (hchi : MemLp (D.chi Φ) 2 μ) (k : κ) : MemLp (D.diffGrad Φ k : 𝒳 → ℝ) 4 μ := by
  have hm : AEStronglyMeasurable (D.diffGrad Φ k : 𝒳 → ℝ) μ :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable
  refine (integrable_pow_four_iff_memLp_four hm).mp (hchi.integrable_sq.mono' (hm.pow 4)
    (.of_forall fun x ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : (D.diffGrad Φ k x) ^ 2 ≤ D.chi Φ x := D.chi_apply Φ x ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.diffGrad Φ j x)) (Finset.mem_univ k)
  exact (show ((D.diffGrad Φ k x) ^ 2) ^ 2 = (D.diffGrad Φ k x) ^ 4 by ring) ▸
    pow_le_pow_left₀ (sq_nonneg _) hle 2

/-- Extracts `BrownianIntegrable` for each coordinate of `D.diffGrad Φ` along `D.traj`. -/
lemma brownianIntegrable_diffGrad
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) (k : κ) :
    BrownianIntegrable ℱ P (fun s ω ↦ (D.diffGrad Φ k) (D.traj s ω)) :=
  let ⟨_, _, hito⟩ := D.exists_ito_modification Φ; hito.brownianIntegrable_diff k

/-- Preserves `BrownianIntegrable` under bounded measurable deterministic multiplication. -/
lemma brownianIntegrable_det_mul
    {φ : ℝ≥0 → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ u, |φ u| ≤ C)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun u ω ↦ φ u * H u ω) := by
  have hφ_pred : IsStronglyPredictable ℱ (fun u _ ↦ φ u) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hφ_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hprod_pred := hφ_pred.mul hH.isStronglyPredictable
  refine ⟨hprod_pred, fun S ↦ ((hH.memLp S).const_mul C).mono
    (hprod_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |φ p.1 * H p.1 p.2| ≤ |C * H p.1 p.2|
  rw [abs_mul, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hφ_bdd p.1) (abs_nonneg _)

/-- Product `MemLp ... 2 ((timeMeasure T).prod P)` from uniform-in-time `L^2(P)` bounds. -/
lemma memLp_prod_of_uniform_L2
    (D : StationaryItoDiffusion μ ℱ W P) {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H) (T : ℝ≥0) {C : ℝ}
    (hL2 : ∀ s ≤ T, MemLp (H s) 2 P ∧ ∫ ω, (H s ω) ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  have := D.isProbabilityMeasure
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun q : ℝ≥0 × Ω ↦ ‖Function.uncurry H q ^ 2‖ₑ)
    (hm.pow 2).eNorm]
  simp only [Function.uncurry_apply_pair]
  have hle_tot : ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
      ENNReal.ofReal (max 0 C) * (timeMeasure T) univ := by
    rw [← lintegral_const, timeMeasure_eq_nnvolume_restrict]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    obtain ⟨hmem, hle⟩ := hL2 s hs.2
    rw [show ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H s ω) ^ 2 ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- Strong predictability of `fun s ω ↦ φ (D.traj s ω)` for measurable `φ`. -/
lemma isStronglyPredictable_traj_comp
    (D : StationaryItoDiffusion μ ℱ W P) {φ : 𝒳 → ℝ} (hφ : Measurable φ) :
    IsStronglyPredictable ℱ (fun s ω ↦ φ (D.traj s ω)) :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  (hφ.comp D.measurable_predictable_traj).stronglyMeasurable

/-- Strong predictability of the constant-in-time process `fun _ ω ↦ φ (D.traj 0 ω)`. -/
lemma isStronglyPredictable_traj_zero_comp
    (D : StationaryItoDiffusion μ ℱ W P) {φ : 𝒳 → ℝ} (hφ : Measurable φ) :
    IsStronglyPredictable ℱ (fun _ ω ↦ φ (D.traj 0 ω)) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun _ ↦ ((hφ.comp (D.adapted_traj 0)).stronglyMeasurable).mono (ℱ.mono bot_le))
    (fun _ ↦ continuous_const)

/-- Strict positivity `0 < p.1` almost everywhere under `(timeMeasure S').prod P`. -/
lemma ae_prod_timeMeasure_pos (D : StationaryItoDiffusion μ ℱ W P) (S' : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S').prod P), 0 < p.1 := by
  have := D.isProbabilityMeasure
  have hz : ((timeMeasure S').prod P) ({0} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_apply (measurableSet_singleton 0)]; simp
  exact ae_iff.mpr (measure_mono_null (fun p hp ↦ by
    simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hp; exact ⟨hp, trivial⟩) hz)

/-- Promotes slicewise `P`-a.e. equality `H₁ t =ᵐ[P] H₂ t` to product a.e. equality. -/
lemma ae_eq_prod_of_forall_ae_eq
    (D : StationaryItoDiffusion μ ℱ W P) {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : Measurable (Function.uncurry H₁)) (hH₂ : Measurable (Function.uncurry H₂))
    (heq : ∀ t : ℝ≥0, H₁ t =ᵐ[P] H₂ t) :
    (∀ S' : ℝ≥0, Function.uncurry H₁ =ᵐ[(timeMeasure S').prod P] Function.uncurry H₂) ∧
    (∀ T : ℝ, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      H₁ s.toNNReal ω = H₂ s.toNNReal ω) := by
  have := D.isProbabilityMeasure
  refine ⟨fun S' ↦ ?_, fun T ↦ ?_⟩
  · let E : Set (ℝ≥0 × Ω) := {p | H₁ p.1 p.2 ≠ H₂ p.1 p.2}
    have hE_meas : MeasurableSet E := (show E = (fun p : ℝ≥0 × Ω ↦
        H₁ p.1 p.2 - H₂ p.1 p.2) ⁻¹' {(0 : ℝ)}ᶜ by ext p; simp [E, sub_ne_zero]) ▸
      (measurableSet_singleton (0 : ℝ)).compl.preimage (hH₁.sub hH₂)
    have hsec (t : ℝ≥0) : P (Prod.mk t ⁻¹' E) = 0 := by
      simpa only [E, preimage_ofPred_eq, ne_eq] using ae_iff.mp (heq t)
    refine ae_iff.mpr ?_; change ((timeMeasure S').prod P) E = 0
    rw [Measure.prod_apply hE_meas]; simp [hsec]
  · let ν : Measure ℝ := volume.restrict (Ioc 0 T)
    have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    let E' : Set (Ω × ℝ) := {q | H₁ q.2.toNNReal q.1 ≠ H₂ q.2.toNNReal q.1}
    have hcomp (H : ℝ≥0 → Ω → ℝ) (hH : Measurable (Function.uncurry H)) :=
      hH.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    have hE'_meas : MeasurableSet E' := (show E' = (fun q : Ω × ℝ ↦ H₁ q.2.toNNReal q.1 -
        H₂ q.2.toNNReal q.1) ⁻¹' {(0 : ℝ)}ᶜ by ext q; simp [E', sub_ne_zero]) ▸
      (measurableSet_singleton (0 : ℝ)).compl.preimage ((hcomp H₁ hH₁).sub (hcomp H₂ hH₂))
    have hsec (s : ℝ) : P ((fun ω ↦ (ω, s)) ⁻¹' E') = 0 := by
      simpa only [E', preimage_ofPred_eq, ne_eq] using ae_iff.mp (heq s.toNNReal)
    have hzero : (P.prod ν) E' = 0 := by rw [Measure.prod_apply_symm hE'_meas]; simp [hsec]
    have hae : ∀ᵐ q : Ω × ℝ ∂(P.prod ν), q ∉ E' := compl_mem_ae_iff.mpr hzero
    rw [Measure.ae_prod_iff_ae_ae hE'_meas.compl] at hae
    exact hae.mono fun ω hω ↦ hω.mono fun s hs ↦ not_not.mp fun hne ↦ hs hne

/-- `BrownianIntegrable` for cutoff `A_t * diffGrad G k (X_t)` from uniform `L^4` bounds. -/
lemma brownianIntegrable_cutoff_mul_diffGrad
    (D : StationaryItoDiffusion μ ℱ W P) (G : ↥D.generatorDomain)
    (hchiG : MemLp (D.chi G) 2 μ) {A : ℝ≥0 → Ω → ℝ} {T : ℝ}
    (hcut_pred : IsStronglyPredictable ℱ (fun t ω ↦ if (t : ℝ) ≤ T then A t ω else 0)) {C : ℝ}
    (hA_L4 : ∀ t : ℝ≥0, (t : ℝ) ≤ T → MemLp (A t) 4 P ∧ ∫ ω, (A t ω) ^ 4 ∂P ≤ C) (k : κ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ (if (t : ℝ) ≤ T then A t ω else 0) * (D.diffGrad G k) (D.traj t ω)) := by
  have := D.isProbabilityMeasure
  have hdG_L4 := memLp_diffGrad_four_of_memLp_chi_two D G hchiG k
  have hdG_meas : Measurable (D.diffGrad G k : 𝒳 → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hprod_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ (if (t : ℝ) ≤ T then A t ω else 0) * (D.diffGrad G k) (D.traj t ω)) :=
    hcut_pred.mul (brownianIntegrable_diffGrad D G k).isStronglyPredictable
  refine ⟨hprod_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine memLp_prod_of_uniform_L2 D hprod_pred S
    (C := max C 0 + ∫ x, (D.diffGrad G k x) ^ 4 ∂μ) fun t _ ↦ ?_
  have hdG_t_L4 : MemLp (fun ω ↦ (D.diffGrad G k) (D.traj t ω)) 4 P :=
    (D.hasLaw_traj t).memLp_comp hdG_L4
  have hA_cut_L4 : MemLp (fun ω ↦ if (t : ℝ) ≤ T then A t ω else 0) 4 P := by
    by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte]
    exacts [(hA_L4 t ht).1, MemLp.zero]
  have hprod := memLp_two_mul_of_memLp_four hA_cut_L4 hdG_t_L4
  have hA4_int := (integrable_pow_four_iff_memLp_four hA_cut_L4.aestronglyMeasurable).mpr hA_cut_L4
  have hdG4_int := (integrable_pow_four_iff_memLp_four hdG_t_L4.aestronglyMeasurable).mpr hdG_t_L4
  have hint_le := integral_mono hprod.integrable_sq (hA4_int.add hdG4_int) fun ω ↦ by
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((if (t : ℝ) ≤ T then A t ω else 0) ^ 2 -
      ((D.diffGrad G k) (D.traj t ω)) ^ 2),
      sq_nonneg ((if (t : ℝ) ≤ T then A t ω else 0) * (D.diffGrad G k) (D.traj t ω))]
  dsimp only [Pi.add_apply] at hint_le
  have hG_eq : ∫ ω, ((D.diffGrad G k) (D.traj t ω)) ^ 4 ∂P = ∫ x, (D.diffGrad G k x) ^ 4 ∂μ :=
    (D.hasLaw_traj t).integral_comp (hdG_meas.pow_const 4).aestronglyMeasurable
  rw [integral_add hA4_int hdG4_int, hG_eq] at hint_le
  refine ⟨hprod, hint_le.trans (add_le_add ?_ le_rfl)⟩
  by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte]
  · exact (hA_L4 t ht).2.trans (le_max_left _ _)
  · rw [zero_pow (by norm_num), integral_zero]; exact le_max_right _ _

/-- Scalar homogeneity of `indepMultiIto` up to `P`-almost-sure equality at fixed time `t`. -/
lemma indepMultiIto_const_mul_ae_eq (D : StationaryItoDiffusion μ ℱ W P) (c : ℝ)
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k)) (t : ℝ≥0) :
    indepMultiIto D.isFilteredIndepPreBrownian (fun k s ω ↦ c * H k s ω) t =ᵐ[P]
      fun ω ↦ c * indepMultiIto D.isFilteredIndepPreBrownian H t ω := by
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  filter_upwards [ae_all_iff.mpr fun k ↦ ((coord k).itoIntegral_const_mul_indist
    (D.ae_continuous_W k) (hH k) c).ae_eq_eval t] with ω hω
  simp only [indepMultiIto_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Additivity of `indepMultiIto` up to `P`-almost-sure equality at fixed time `t`. -/
lemma indepMultiIto_add_ae_eq (D : StationaryItoDiffusion μ ℱ W P)
    {H K : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k))
    (hK : ∀ k, BrownianIntegrable ℱ P (K k)) (t : ℝ≥0) :
    indepMultiIto D.isFilteredIndepPreBrownian (fun k s ω ↦ H k s ω + K k s ω) t =ᵐ[P]
      fun ω ↦ indepMultiIto D.isFilteredIndepPreBrownian H t ω +
        indepMultiIto D.isFilteredIndepPreBrownian K t ω := by
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  filter_upwards [ae_all_iff.mpr fun k ↦ ((coord k).itoIntegral_add_indist
    (D.ae_continuous_W k) (hH k) (hK k)).ae_eq_eval t] with ω hω
  simp only [indepMultiIto_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Subtraction linearity of `indepMultiIto` up to `P`-almost-sure equality at fixed time `t`. -/
lemma indepMultiIto_sub_ae_eq (D : StationaryItoDiffusion μ ℱ W P)
    {H K : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k))
    (hK : ∀ k, BrownianIntegrable ℱ P (K k)) (t : ℝ≥0) :
    indepMultiIto D.isFilteredIndepPreBrownian (fun k s ω ↦ H k s ω - K k s ω) t =ᵐ[P]
      fun ω ↦ indepMultiIto D.isFilteredIndepPreBrownian H t ω -
        indepMultiIto D.isFilteredIndepPreBrownian K t ω := by
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  filter_upwards [ae_all_iff.mpr fun k ↦ ((coord k).itoIntegral_sub_indist
    (D.ae_continuous_W k) (hH k) (hK k)).ae_eq_eval t] with ω hω
  simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Congruence of `indepMultiIto` under product a.e. equality of predictable integrands. -/
lemma indepMultiIto_congr_ae_eq (D : StationaryItoDiffusion μ ℱ W P)
    {H K : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k))
    (hK_pred : ∀ k, IsStronglyPredictable ℱ (K k))
    (heq : ∀ k S, Function.uncurry (H k) =ᵐ[(timeMeasure S).prod P] Function.uncurry (K k))
    (t : ℝ≥0) :
    indepMultiIto D.isFilteredIndepPreBrownian H t =ᵐ[P]
      indepMultiIto D.isFilteredIndepPreBrownian K t := by
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  filter_upwards [ae_all_iff.mpr fun k ↦ ((coord k).itoIntegral_congr_indist
    (D.ae_continuous_W k) (hH k) (hK_pred k) (heq k)).ae_eq_eval t] with ω hω
  simp only [indepMultiIto_apply]; exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Almost-sure pathwise `IntegrableOn` on `Icc 0 T` of `φ (D.traj s.toNNReal ω)`. -/
lemma ae_integrableOn_traj_Icc (D : StationaryItoDiffusion μ ℱ W P)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hφ : MemLp φ p μ) (T : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ φ (D.traj s.toNNReal ω)) (Icc 0 T) volume := by
  have := D.isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  let F : ℝ × Ω → ℝ := fun q ↦ φ (D.traj q.1.toNNReal q.2)
  have hF_meas := hφ_meas.comp (D.measurable_uncurry_traj.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hF_int : Integrable F (ν.prod P) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod (fun q : ℝ × Ω ↦ ‖F q‖ₑ) hF_meas.eNorm.aemeasurable]
    have hconst (s : ℝ) : ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P = ∫⁻ x, ‖φ x‖ₑ ∂μ := by
      have hmap := lintegral_map' hφ_meas.eNorm.aemeasurable (D.hasLaw_traj s.toNNReal).aemeasurable
      rwa [(D.hasLaw_traj s.toNNReal).map_eq, eq_comm] at hmap
    simp_rw [hconst, lintegral_const]
    exact ENNReal.mul_lt_top (hφ.integrable hp).hasFiniteIntegral (measure_lt_top _ _)
  filter_upwards [hF_int.prod_left_ae] with ω hω
  simpa only [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc] using hω

/-- Fourth-power Hölder/Cauchy–Schwarz bound and expectation for time integrals of `φ(X_s)`. -/
lemma ae_integral_pow_four_Ioc_le (D : StationaryItoDiffusion μ ℱ W P)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ : MemLp φ 4 μ) {t : ℝ≥0} :
    (∀ᵐ ω ∂P, (∫ s in Ioc (0 : ℝ) (t : ℝ), |φ (D.traj s.toNNReal ω)|) ^ 4 ≤
      (t : ℝ) ^ 3 * ∫ s in Ioc (0 : ℝ) (t : ℝ), (φ (D.traj s.toNNReal ω)) ^ 4) ∧
    (Integrable (fun ω ↦ (t : ℝ) ^ 3 * (∫ s in Ioc (0 : ℝ) (t : ℝ),
      (φ (D.traj s.toNNReal ω)) ^ 4)) P) ∧
    (∫ ω, (t : ℝ) ^ 3 * (∫ s in Ioc (0 : ℝ) (t : ℝ), (φ (D.traj s.toNNReal ω)) ^ 4) ∂P) =
      (t : ℝ) ^ 4 * ∫ x, (φ x) ^ 4 ∂μ := by
  have := D.isProbabilityMeasure
  let τ : Measure ℝ≥0 := timeMeasure t
  have h2_prod := integrable_prod_traj_comp D t (hφ_meas.pow_const 2)
    (hφ.mono_exponent (by norm_num)).integrable_sq
  have h4_prod := integrable_prod_traj_comp D t (hφ_meas.pow_const 4)
    ((integrable_pow_four_iff_memLp_four hφ_meas.aestronglyMeasurable).mpr hφ)
  have hrew (ψ : ℝ → ℝ) (ω : Ω) :
      (∫ s in Ioc (0 : ℝ) (t : ℝ), ψ (φ (D.traj s.toNNReal ω))) =
        ∫ s in Ioc 0 t, ψ (φ (D.traj s ω)) ∂nnvolume := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    simpa only [Real.toNNReal_coe] using
      intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ ψ (φ (D.traj s ω))) t.coe_nonneg
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Ioc (0 : ℝ) (t : ℝ), |φ (D.traj s.toNNReal ω)|) ^ 4 ≤
        (t : ℝ) ^ 3 * ∫ s in Ioc (0 : ℝ) (t : ℝ), (φ (D.traj s.toNNReal ω)) ^ 4 := by
    filter_upwards [h2_prod.prod_left_ae, h4_prod.prod_left_ae] with ω hω2 hω4
    have hm_traj : Measurable (fun s : ℝ≥0 ↦ φ (D.traj s ω)) :=
      hφ_meas.comp (D.measurable_uncurry_traj.comp (measurable_id.prodMk measurable_const))
    have hm2 : MemLp (fun s : ℝ≥0 ↦ φ (D.traj s ω)) 2 τ :=
      (memLp_two_iff_integrable_sq hm_traj.aestronglyMeasurable).mpr
        (by simpa only [τ, timeMeasure_eq_nnvolume_restrict] using hω2)
    have hm4 : MemLp (fun s : ℝ≥0 ↦ (φ (D.traj s ω)) ^ 2) 2 τ :=
      (memLp_two_iff_integrable_sq (hm_traj.pow_const 2).aestronglyMeasurable).mpr (by
        simpa only [τ, timeMeasure_eq_nnvolume_restrict,
          show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using hω4)
    have hcs1 := sq_setIntegral_Ioc_abs_le hm2
    have hcs2 := sq_setIntegral_Ioc_abs_le hm4
    simp_rw [abs_sq, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] at hcs2
    have hpow : (∫ s in Ioc 0 t, |φ (D.traj s ω)| ∂nnvolume) ^ 4 ≤
        (t : ℝ) ^ 3 * ∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 4 ∂nnvolume := by
      calc (∫ s in Ioc 0 t, |φ (D.traj s ω)| ∂nnvolume) ^ 4
          = ((∫ s in Ioc 0 t, |φ (D.traj s ω)| ∂nnvolume) ^ 2) ^ 2 := by ring
        _ ≤ ((t : ℝ) * ∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 2 ∂nnvolume) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (t : ℝ) ^ 2 * (∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 2 ∂nnvolume) ^ 2 := by ring
        _ ≤ (t : ℝ) ^ 2 * ((t : ℝ) * ∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 4 ∂nnvolume) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (t : ℝ) ^ 3 * ∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 4 ∂nnvolume := by ring
    simpa only [hrew abs ω, hrew (· ^ 4) ω] using hpow
  have hint_nn : Integrable (fun ω ↦ ∫ s in Ioc 0 t, (φ (D.traj s ω)) ^ 4 ∂nnvolume) P := by
    simpa only [τ, timeMeasure_eq_nnvolume_restrict] using h4_prod.integral_prod_right
  refine ⟨hae_cs, by simpa only [hrew (· ^ 4)] using hint_nn.const_mul ((t : ℝ) ^ 3), ?_⟩
  simp_rw [hrew (· ^ 4), integral_const_mul,
    integral_prod_nnvolume_eq D t (F := fun s ω ↦ (φ (D.traj s ω)) ^ 4) h4_prod]
  have hconst (s : ℝ≥0) : ∫ ω, (φ (D.traj s ω)) ^ 4 ∂P = ∫ x, (φ x) ^ 4 ∂μ :=
    (D.hasLaw_traj s).integral_comp (hφ_meas.pow_const 4).aestronglyMeasurable
  simp_rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal]; ring

/-- `MemLp ... 4 P` and explicit fourth-moment bound for bounded-kernel trajectory integrals. -/
lemma memLp_four_conv_traj_le
    (D : StationaryItoDiffusion μ ℱ W P) {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ)
    (hφ_L4 : MemLp φ 4 μ) {t : ℝ≥0} {ker : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hker_bdd : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ), |ker s| ≤ M)
    (hsm : AEStronglyMeasurable
      (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), ker s * φ (D.traj s.toNNReal ω)) P) :
    MemLp (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), ker s * φ (D.traj s.toNNReal ω)) 4 P ∧
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), ker s * φ (D.traj s.toNNReal ω)) ^ 4 ∂P ≤
        M ^ 4 * (t : ℝ) ^ 4 * ∫ x, (φ x) ^ 4 ∂μ := by
  obtain ⟨hae_cs, hint_dom, heval_dom⟩ := ae_integral_pow_four_Ioc_le D hφ_meas hφ_L4 (t := t)
  have h1_int := ae_integrableOn_traj_Icc D hφ_meas one_le_two
    (hφ_L4.mono_exponent (by norm_num)) (t : ℝ)
  have hae_le : ∀ᵐ ω ∂P,
      (∫ s in (0 : ℝ)..(t : ℝ), ker s * φ (D.traj s.toNNReal ω)) ^ 4 ≤
        M ^ 4 * ((t : ℝ) ^ 3 * ∫ s in Ioc (0 : ℝ) (t : ℝ), (φ (D.traj s.toNNReal ω)) ^ 4) := by
    filter_upwards [hae_cs, h1_int] with ω hω_cs hω_int
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hnorm : |∫ s in Ioc (0 : ℝ) (t : ℝ), ker s * φ (D.traj s.toNNReal ω)| ≤
        M * ∫ s in Ioc (0 : ℝ) (t : ℝ), |φ (D.traj s.toNNReal ω)| := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrableOn_Ioc_of_Icc hω_int).norm.const_mul M)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hker_bdd s hs) (abs_nonneg _)
    calc (∫ s in Ioc (0 : ℝ) (t : ℝ), ker s * φ (D.traj s.toNNReal ω)) ^ 4
        = |∫ s in Ioc (0 : ℝ) (t : ℝ), ker s * φ (D.traj s.toNNReal ω)| ^ 4 :=
          (abs_pow_four _).symm
      _ ≤ (M * ∫ s in Ioc (0 : ℝ) (t : ℝ), |φ (D.traj s.toNNReal ω)|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm 4
      _ = M ^ 4 * (∫ s in Ioc (0 : ℝ) (t : ℝ), |φ (D.traj s.toNNReal ω)|) ^ 4 := by ring
      _ ≤ M ^ 4 * ((t : ℝ) ^ 3 * ∫ s in Ioc (0 : ℝ) (t : ℝ), (φ (D.traj s.toNNReal ω)) ^ 4) :=
          mul_le_mul_of_nonneg_left hω_cs (pow_nonneg hM 4)
  have hint4 : Integrable
      (fun ω ↦ (∫ s in (0 : ℝ)..(t : ℝ), ker s * φ (D.traj s.toNNReal ω)) ^ 4) P :=
    (hint_dom.const_mul (M ^ 4)).mono' (hsm.pow 4) (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hω)
  refine ⟨(integrable_pow_four_iff_memLp_four hsm).mp hint4,
    (integral_mono_ae hint4 (hint_dom.const_mul (M ^ 4)) hae_le).trans_eq ?_⟩
  rw [integral_const_mul, heval_dom, ← mul_assoc]

/-- Simultaneous `P`-a.s. pathwise identity for `t ≤ T₀` from `IsMultiItoProcess`. -/
lemma ae_forall_le_ito_process_eq
    (D : StationaryItoDiffusion μ ℱ W P) {X a : ℝ≥0 → Ω → ℝ} {b : κ → ℝ≥0 → Ω → ℝ}
    {X_init : Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P
      (fun k ↦ D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k) X X_init a b)
    (T₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω = X 0 ω + multiLocalItoIntegral D.isFilteredIndepPreBrownian b t ω +
        ∫ s in Iic t, a s ω ∂nnvolume := by
  have := D.isProbabilityMeasure
  let M := multiLocalItoIntegral D.isFilteredIndepPreBrownian b
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ X 0 ω + M t ω + ∫ s in Iic t, a s ω ∂nnvolume
  have hM_cont := D.isFilteredIndepPreBrownian.ae_continuous_multiLocalItoIntegral
    D.ae_continuous_W fun k ↦ (hX.brownianIntegrable_diff k).locallyBrownianIntegrable
  have hM_indist := D.isFilteredIndepPreBrownian.multiLocalItoIntegral_eq_indepMultiIto_indist
    D.ae_continuous_W hX.brownianIntegrable_diff
  have hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ R t ω) (Icc 0 T₀) := by
    filter_upwards [hM_cont, hX.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn]
      with ω hMω haω
    have hint_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Iic t, a s ω ∂nnvolume) := by
      simp_rw [integral_Iic_eq_Ioc]; exact continuous_integral_Ioc_of_forall_integrable haω
    exact ((continuous_const.add hMω).add hint_cont).continuousOn
  have hpt (t : ℝ≥0) : X t =ᵐ[P] R t := by
    filter_upwards [hX.ae_eq t, hX.zero_ae_eq D.ae_continuous_W, hM_indist.ae_eq_eval t]
      with ω h1 h2 h3
    dsimp only [R, M]
    rw [h1, h2, ← indepMultiIto_apply D.isFilteredIndepPreBrownian, ← h3, integral_Iic_eq_Ioc]; ring
  exact ae_forall_Iic_of_rat_and_T (hX.ae_continuous_X.mono fun _ h ↦ h.continuousOn) hRc
    (hpt T₀) (hpt 0) fun q hq ↦ hpt ⟨q, hq.1⟩

/-- Vanishing of dyadic cross-variation in `P`-measure between a continuous and BV process. -/
lemma tendstoInMeasure_zero_cross_variation
    (D : StationaryItoDiffusion μ ℱ W P) {Y I : ℝ≥0 → Ω → ℝ}
    (hY_sa : StronglyAdapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hI_sa : StronglyAdapted ℱ I) {b_I : ℝ≥0 → Ω → ℝ} {T₀ : ℝ≥0}
    (hb_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b_I s ω) (Ioc 0 T₀) nnvolume)
    (hI_eq : ∀ᵐ ω ∂P, ∀ t ≤ T₀, I t ω = ∫ s in Ioc 0 t, b_I s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        (Y ((((k + 1 : ℕ) : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)) ω -
          Y (((k : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)) ω) *
        (I ((((k + 1 : ℕ) : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)) ω -
          I (((k : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)) ω))
      atTop (0 : Ω → ℝ) := by
  have := D.isProbabilityMeasure
  have hY_sm (r : ℝ≥0) : StronglyMeasurable (Y r) := (hY_sa r).mono (ℱ.le r)
  have hI_sm (r : ℝ≥0) : StronglyMeasurable (I r) := (hI_sa r).mono (ℱ.le r)
  refine tendstoInMeasure_of_tendsto_ae (fun m ↦ (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      ((hY_sm _).sub (hY_sm _)).mul ((hI_sm _).sub (hI_sm _))).aestronglyMeasurable) ?_
  filter_upwards [hY_cont, hb_int, hI_eq] with ω hcY hbω hIω
  have hY_uc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T₀)).uniformContinuousOn_of_continuous
    hcY.continuousOn
  let J : ℝ≥0 → ℝ := fun u ↦ ∫ s in Ioc 0 u, |b_I s ω| ∂nnvolume
  have hIoc_sub {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Ioc 0 T₀) nnvolume)
      {u v : ℝ≥0} (huv : u ≤ v) (hv : v ≤ T₀) :
      ∫ s in Ioc 0 v, g s ∂nnvolume - ∫ s in Ioc 0 u, g s ∂nnvolume =
        ∫ s in Ioc u v, g s ∂nnvolume := by
    have hunion := setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 u) (h2 : _ ∈ Ioc u v) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hg.mono_set (Ioc_subset_Ioc_right (huv.trans hv)))
      (hg.mono_set ((Ioc_subset_Ioc_left zero_le).trans (Ioc_subset_Ioc_right hv)))
    rw [Ioc_union_Ioc_eq_Ioc zero_le huv] at hunion; linarith
  have hI_diff {u v : ℝ≥0} (huv : u ≤ v) (hv : v ≤ T₀) : |I v ω - I u ω| ≤ J v - J u := by
    have hb_abs : IntegrableOn (fun s ↦ |b_I s ω|) (Ioc 0 T₀) nnvolume := by
      dsimp only [IntegrableOn]; simpa only [Real.norm_eq_abs] using hbω.norm
    rw [hIω v hv, hIω u (huv.trans hv), hIoc_sub hbω huv hv, hIoc_sub hb_abs huv hv]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ b_I s ω)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ₀ : ℝ := ε / (J T₀ + 1)
  have hJ_nn : 0 ≤ J T₀ := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hY_uc (δ₀ / 2)
    (half_pos (div_pos hε (by linarith)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) :
    Tendsto (fun m : ℕ ↦ (T₀ : ℝ) / (2 ^ m : ℝ)) atTop (𝓝 0))) δ hδ_pos
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
  let t (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)
  have ht_le {k : ℕ} (hk : k ≤ 2 ^ m) : t k ≤ T₀ := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) zero_le).trans_eq (mul_comm _ _)
  have hdist {k : ℕ} : dist (t (k + 1)) (t k) < δ := by
    have hNm := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
    have hdiff : dist (t (k + 1)) (t k) = (T₀ : ℝ) / (2 ^ m : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_add,
        Nat.cast_one, show ((k : ℝ) + 1) * (T₀ : ℝ) / (2 : ℝ) ^ m -
          (k : ℝ) * (T₀ : ℝ) / (2 : ℝ) ^ m = (T₀ : ℝ) / (2 : ℝ) ^ m by ring,
        abs_of_nonneg (by positivity)]
    exact hdiff ▸ hNm
  have hnorm_le : ‖∑ k ∈ Finset.range (2 ^ m),
        (Y (t (k + 1)) ω - Y (t k) ω) * (I (t (k + 1)) ω - I (t k) ω)‖ ≤
        (δ₀ / 2) * ∑ k ∈ Finset.range (2 ^ m), (J (t (k + 1)) - J (t k)) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hI_diff (by dsimp only [t]; gcongr; exact Nat.le_succ k) (ht_le hk))
      (abs_nonneg _) (by positivity)
    simpa only [Real.dist_eq] using
      (hδ (t (k + 1)) ⟨zero_le, ht_le hk⟩ (t k) ⟨zero_le, ht_le hk.le⟩ hdist).le
  have ht2 : t (2 ^ m) = T₀ := by
    dsimp only [t]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  rw [Finset.sum_range_sub (fun k ↦ J (t k)) (2 ^ m), show t 0 = 0 by simp [t], ht2,
    show J 0 = 0 by simp [J], sub_zero] at hnorm_le
  have hlt1 : J T₀ / (J T₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  calc _ ≤ (δ₀ / 2) * J T₀ := hnorm_le
    _ = (ε / 2) * (J T₀ / (J T₀ + 1)) := by dsimp only [δ₀]; ring
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hlt1.le (by positivity)
    _ < ε := by linarith

/-- Rewrites the `nnvolume`-integral of the `b_I` kernel into the convolution `T⁻¹ * ∫ w * h`. -/
lemma integral_Ioc_kernel_eq_conv {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ} (hh : IntegrableOn h (Icc 0 T) volume)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    (∫ u in Ioc 0 t,
      (T⁻¹ * w 0 * h (u : ℝ) + (T ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ),
        derivWithin w (Icc 0 1) (clampUnit (((u : ℝ) - s) / T)) * h s) ∂nnvolume) =
      T⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), w (((t : ℝ) - s) / T) * h s := by
  have hrhs : ∫ u in (0 : ℝ)..(t : ℝ), T⁻¹ * (w 0 * h u +
        T⁻¹ * ∫ s in (0 : ℝ)..u, derivWithin w (Icc 0 1) ((u - s) / T) * h s) =
      ∫ u in (0 : ℝ)..(t : ℝ), T⁻¹ * (w 0 * h (u.toNNReal : ℝ) +
        T⁻¹ * ∫ s in (0 : ℝ)..(u.toNNReal : ℝ),
          derivWithin w (Icc 0 1) (((u.toNNReal : ℝ) - s) / T) * h s) := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hu; rw [Real.coe_toNNReal u hu.1.le]
  rw [(conv_eq_fubini_and_ibp hw hT t.coe_nonneg ht hh).1, ← intervalIntegral.integral_const_mul,
    hrhs, intervalIntegral_toNNReal_eq_nnvolume (fun u ↦ T⁻¹ * (w 0 * h (u : ℝ) +
      T⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ), derivWithin w (Icc 0 1) (((u : ℝ) - s) / T) * h s))
      t.coe_nonneg, Real.toNNReal_coe]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hinner : ∫ s in (0 : ℝ)..(u : ℝ),
        derivWithin w (Icc 0 1) (clampUnit (((u : ℝ) - s) / T)) * h s =
      ∫ s in (0 : ℝ)..(u : ℝ), derivWithin w (Icc 0 1) (((u : ℝ) - s) / T) * h s := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le u.coe_nonneg] at hs
    rw [clampUnit_sub_div_eq hT hs.1.le hs.2 ((NNReal.coe_le_coe.mpr hu.2).trans ht)]
  rw [hinner]; ring

end Helpers

end Papers.arxiv_2410_00278

end
end
