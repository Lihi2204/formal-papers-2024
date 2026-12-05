module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457, https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.Defs
public import PaperLib.Probability.StochasticDifferentialEquation.OneSidedSDE
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pointwise and Product Negative Moments for `arXiv:2410.10457`

Formalization of the first part of Section 2.4 of Do, Ngo, and Taguchi (`arXiv:2410.10457`):
- `negative_moment_quad_var_bound` (\eqref{negative_2}),
- `negative_moment_prod_le` (uniform product negative moments via Doléans–Dade & Fatou),
- `theorem_Thm_negative_pointwise` (\eqref{negative_0}), and
- `radialDunkl_dom_integral` (integrability and moment bound for the dominating process).
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem
  TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

section PrivateHelpers

private lemma inner_matrixCol (v : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    ⟪v, matrixCol A j⟫_ℝ = ∑ i : Fin d, v.ofLp i * A i j := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, matrixCol_apply, mul_comm]

private lemma sum_inner_matrixCol_sq_le_norm_frob (v : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin r) ℝ) :
    ∑ j : Fin r, ⟪v, matrixCol A j⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * frobNorm A ^ 2 := by
  calc ∑ j : Fin r, ⟪v, matrixCol A j⟫_ℝ ^ 2
      ≤ ∑ j : Fin r, ‖v‖ ^ 2 * ‖matrixCol A j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v _) 2
    _ = ‖v‖ ^ 2 * frobNorm A ^ 2 := by rw [← Finset.mul_sum, sum_norm_sq_matrixCol]

private lemma abs_inner_matrixCol_le (v : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    |⟪v, matrixCol A j⟫_ℝ| ≤ ‖v‖ * frobNorm A := by
  have hsq : ⟪v, matrixCol A j⟫_ℝ ^ 2 ≤ (‖v‖ * frobNorm A) ^ 2 :=
    (Finset.single_le_sum (f := fun k : Fin r ↦ ⟪v, matrixCol A k⟫_ℝ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      ((sum_inner_matrixCol_sq_le_norm_frob v A).trans_eq (by ring))
  simpa only [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (norm_nonneg v) (frobNorm_nonneg A))] using Real.sqrt_le_sqrt hsq

private lemma rpow_finset_prod {α : Type*} (s : Finset α) (f : α → ℝ) (q : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∏ a ∈ s, f a) ^ q = ∏ a ∈ s, f a ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (prod_nonneg fun b hb ↦ hf b (mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (mem_insert_of_mem hb)]

private lemma finset_prod_le_prod {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun b hb ↦ hf b (mem_insert_of_mem hb)) (fun b hb ↦ hfg b (mem_insert_of_mem hb)))
      (prod_nonneg fun b hb ↦ hf b (mem_insert_of_mem hb))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma rpow_le_one_add_rpow {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) :
    u ^ a ≤ 1 + u ^ b := by
  rcases le_total u 1 with h1 | h1
  · exact (Real.rpow_le_rpow hu h1 ha).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg hu b))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hab).trans (le_add_of_nonneg_left zero_le_one)

private lemma coe_untopA_min_coe (t : ℝ≥0) (x : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) x).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  cases x with
  | top => simp; rfl
  | coe a => rw [← WithTop.coe_min]; rfl

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma ae_ne_stoppingTime_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (S : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), (p.1 : WithTop ℝ≥0) ≠ σ p.2 := by
  have hmeas : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) = σ p.2} :=
    measurableSet_eq_fun (WithTop.continuous_coe.measurable.comp measurable_fst)
      ((hσ.measurable.mono hσ.measurableSpace_le le_rfl).comp measurable_snd)
  rw [ae_iff]; simp only [not_not]; rw [Measure.prod_apply_symm hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
  change timeMeasure S {s : ℝ≥0 | (s : WithTop ℝ≥0) = σ ω} = 0
  rw [timeMeasure_def, ← nnvolume_def]
  rcases eq_or_ne (σ ω) ⊤ with h | hx
  · rw [h, show {s : ℝ≥0 | (s : WithTop ℝ≥0) = ⊤} = ∅ from by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact WithTop.coe_ne_top]
    simp
  · lift σ ω to ℝ≥0 using hx with x hx'
    simp only [WithTop.coe_eq_coe, Set.ofPred_eq_eq_singleton]
    rw [Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma fatou_ae_tendsto_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {fn : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_asm : AEStronglyMeasurable f P) (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hfn_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ fn n ω)
    (hbd : ∀ n, Integrable (fn n) P ∧ ∫ ω, fn n ω ∂P ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (f ω))) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ B := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal B :=
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (fn n ω)) atTop ∂P := lintegral_congr_ae
            (hlim.mono fun _ hω ↦ ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (fn n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hbd n).1.aemeasurable.ennreal_ofReal
      _ = liminf (fun n ↦ ENNReal.ofReal (∫ ω, fn n ω ∂P)) atTop := by
          congr 1; ext n; exact (ofReal_integral_eq_lintegral_ofReal (hbd n).1 (hfn_nn n)).symm
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Eventually.frequently
          (.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hbd n).2))
  have hf_int : Integrable f P := ⟨hf_asm, hasFiniteIntegral_iff_eNorm.mpr <| by
    rw [lintegral_congr_ae (hf_nn.mono fun _ hω ↦ Real.eNorm_eq_ofReal hω)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]

private lemma isStronglyPredictable_indicator_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ (Set.Iic T).indicator (fun _ ↦ f s ω) s) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
  have hms : MeasurableSet[ℱ.predictable] ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
      ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  rw [show Function.uncurry (fun s ω ↦ (Set.Iic T).indicator (fun _ ↦ f s ω) s) =
      ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact hf.indicator hms

private lemma locallyBrownianIntegrable_indicator_comp_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Y σ_j : ℝ≥0 → Ω → ℝ} {φ : ℝ → ℝ}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hY_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω) (hσ : LocallyBrownianIntegrable ℱ P σ_j)
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ (Set.Ioi 0)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Set.Iic T).indicator (fun _ ↦
      (Set.Ioi (0 : ℝ)).indicator φ (Y s ω) * σ_j s ω) s) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ (Set.Iic T).indicator (fun _ ↦
      (Set.Ioi (0 : ℝ)).indicator φ (Y s ω) * σ_j s ω) s) := by
    refine isStronglyPredictable_indicator_Iic ?_ T
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (((hφ_meas.indicator isOpen_Ioi.measurableSet).comp hY_pred.measurable).stronglyMeasurable
      ).mul hσ.isStronglyPredictable
  refine ⟨hpred, ?_⟩
  filter_upwards [hY_cont, hY_pos, hσ.ae_memLp] with ω hcY hpos hlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hφ_cont.comp hcY.continuousOn fun s hs ↦ hpos s hs.2)
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hlp' : MemLp (fun s ↦ σ_j s ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hlp S
  refine (hlp'.norm.const_mul C).mono' (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (.of_forall fun s ↦ ?_)
  by_cases hs : s ≤ T
  · simp only [Set.indicator_of_mem (show s ∈ Set.Iic T from hs),
      Set.indicator_of_mem (show Y s ω ∈ Set.Ioi (0 : ℝ) from hpos s hs), Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Function.comp_apply, Real.norm_eq_abs] using hC s ⟨zero_le,
        hs⟩) (abs_nonneg _)
  · simp only [Set.indicator_of_notMem (show s ∉ Set.Iic T from hs), norm_zero]
    exact mul_nonneg hC_nn (norm_nonneg _)

private lemma brownianIntegrable_ite_le_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable 𝒢 H) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ) {C : ℝ}
    (hbd : ∀ S : ℝ≥0, ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure S).prod P),
      (z.1 : WithTop ℝ≥0) < σ z.2 → |H z.1 z.2| ≤ C) :
    BrownianIntegrable 𝒢 P (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H s ω else 0) := by
  have hpred := hH.ite_le hσ
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound ((hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable) (max C 0) ?_
  filter_upwards [hbd S, ae_ne_stoppingTime_prod hσ S] with z hz hne
  change |if (z.1 : WithTop ℝ≥0) ≤ σ z.2 then H z.1 z.2 else 0| ≤ max C 0
  by_cases hle : (z.1 : WithTop ℝ≥0) ≤ σ z.2
  · rw [ite_eq_left hle]; exact (hz (lt_of_le_of_ne hle hne)).trans (le_max_left _ _)
  · rw [ite_eq_right hle, abs_zero]; exact le_max_right _ _

private lemma stopped_multiLocalItoIntegral_eq_indepMultiIto {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (ℱ.ambientNullAugmentation P) σ)
    (hHσ : ∀ j, BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0)) :
    stoppedProcess (multiLocalItoIntegral hB H) σ ≡ᵐ[P]
      indepMultiIto hB.ambientNullAugmentation
        (fun j (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) := by
  have := hB.isProbabilityMeasure
  have hB' := hB.ambientNullAugmentation
  have hH' (j : κ) := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) (hH j)
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_ambientNullAugmentation_indist (hc j) (hH j),
    ae_all_iff.mpr fun j ↦ (hB'.coord_isFilteredPreBrownianReal j)
      |>.stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hc j) (hH' j) hσ (hHσ j)]
    with ω haug hstop t
  simp only [stoppedProcess, multiLocalItoIntegral_apply, indepMultiIto_apply]
  exact sum_congr rfl fun j _ ↦
    (haug j (min (t : WithTop ℝ≥0) (σ ω)).untopA).symm.trans (hstop j t)

private lemma locallyBrownianIntegrable_finsetSum {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset α) {H : α → ℝ≥0 → Ω → ℝ}
    (hH : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (H a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, H a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  | @insert a s ha ih =>
    simpa only [sum_insert ha, Pi.add_apply] using
      (hH a (mem_insert_self a s)).add (ih fun b hb ↦ hH b (mem_insert_of_mem hb))

private lemma multiLocalItoIntegral_finsetSum_indist {α κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (s : Finset α)
    {H : α → κ → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, ∀ j, LocallyBrownianIntegrable ℱ P (H a j)) :
    multiLocalItoIntegral hB (fun j t ω ↦ ∑ a ∈ s, H a j t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ a ∈ s, multiLocalItoIntegral hB (H a) t ω := by
  classical
  have := hB.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)] with ω hω t
    simp only [multiLocalItoIntegral_apply, sum_empty]; exact sum_eq_zero fun j _ ↦ hω j t
  | @insert a s ha ih =>
    have hadd_j (j : κ) := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_add_indist (hc j)
      (hH a (mem_insert_self a s) j)
      (locallyBrownianIntegrable_finsetSum s fun b hb ↦ hH b (mem_insert_of_mem hb) j)
    filter_upwards [ae_all_iff.mpr hadd_j, ih fun b hb ↦ hH b (mem_insert_of_mem hb)]
      with ω h1 h2 t
    simp only [sum_insert ha, multiLocalItoIntegral_apply]
    refine (sum_congr rfl fun j _ ↦ h1 j t).trans ?_
    simp only [Pi.add_apply]; rw [sum_add_distrib]
    exact congrArg (_ + ·) (by simpa only [multiLocalItoIntegral_apply] using h2 t)

private lemma integrable_setIntegral_Ioc_of_uniform_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    {F : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF_sm : StronglyMeasurable (Function.uncurry F))
    (hF_nn : ∀ s ∈ Set.Ioc a b, ∀ ω, 0 ≤ F s ω)
    (hF_int_t : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ F s ω) (Set.Ioc a b) nnvolume)
    (hF_bd : ∀ s ∈ Set.Ioc a b, Integrable (F s) P ∧ ∫ ω, F s ω ∂P ≤ C) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc a b, F s ω ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Ioc a b, F s ω ∂nnvolume) ∂P ≤ ((b : ℝ) - (a : ℝ)) * C := by
  let μ := nnvolume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hlint_prod : ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (F s ω) ∂μ) ∂P ≤
      ENNReal.ofReal (((b : ℝ) - (a : ℝ)) * C) := by
    rw [← lintegral_prod_symm (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (F p.1 p.2))
        hF_sm.measurable.ennreal_ofReal.aemeasurable,
      lintegral_prod (f := fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (F p.1 p.2))
        hF_sm.measurable.ennreal_ofReal.aemeasurable]
    calc ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (F s ω) ∂P) ∂μ
        ≤ ∫⁻ _s, ENNReal.ofReal C ∂μ := lintegral_mono_ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hF_bd s hs).1
              (.of_forall fun ω ↦ hF_nn s hs ω)]
            exact ENNReal.ofReal_le_ofReal (hF_bd s hs).2)
      _ = ENNReal.ofReal (((b : ℝ) - (a : ℝ)) * C) := by
          rw [lintegral_const, Measure.restrict_apply_univ, nnvolume_Ioc,
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hab, ← ENNReal.ofReal_mul hC, mul_comm]
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Ioc a b, F s ω ∂nnvolume) ∂P =
      ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (F s ω) ∂μ) ∂P := lintegral_congr_ae (hF_int_t.mono fun ω hω ↦
    ofReal_integral_eq_lintegral_ofReal hω
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hF_nn s hs ω))
  have hnn (ω : Ω) : 0 ≤ ∫ s in Set.Ioc a b, F s ω ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hF_nn s hs ω
  have hint : Integrable (fun ω ↦ ∫ s in Set.Ioc a b, F s ω ∂nnvolume) P :=
    ⟨(hF_sm.integral_prod_left (μ := μ)).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr <| by
      rw [lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hnn ω), hlint_eq]
      exact hlint_prod.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hba_nn hC)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), hlint_eq]; exact hlint_prod

private lemma multiItoQuadVar_ite_le_eq {κ Ω : Type*} [Fintype κ] {H : κ → ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hHsq : ∀ j, IntegrableOn (fun (s : ℝ≥0) ↦ (if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) ^ 2)
      (Set.Ioc 0 t) nnvolume) :
    multiItoQuadVar (fun j (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ σ ω' then H j s ω' else 0) t ω =
      ∫ s in Set.Ioc 0 (min (t : WithTop ℝ≥0) (σ ω)).untopA,
        (∑ j : κ, (if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) ^ 2) ∂nnvolume := by
  let Hn (j : κ) (s : ℝ≥0) (ω' : Ω) := if (s : WithTop ℝ≥0) ≤ σ ω' then H j s ω' else 0
  let u := (min (t : WithTop ℝ≥0) (σ ω)).untopA
  have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) := coe_untopA_min_coe t _
  have hut : u ≤ t := WithTop.coe_le_coe.mp (hu_eq ▸ min_le_left _ _)
  rw [multiItoQuadVar_apply]; simp_rw [itoQuadVar_apply]
  have htot : IntegrableOn (fun s ↦ ∑ j : κ, (Hn j s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    integrable_finsetSum Finset.univ fun j _ ↦ hHsq j
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hHsq j, ← Ioc_union_Ioc_eq_Ioc zero_le hut,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (htot.mono_set (Ioc_subset_Ioc_right hut)) (htot.mono_set (Ioc_subset_Ioc_left zero_le))]
  have hzero : ∫ s in Set.Ioc u t, (∑ j : κ, (Hn j s ω) ^ 2) ∂nnvolume = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ sum_eq_zero fun j _ ↦ by
      have hgt : σ ω < (s : WithTop ℝ≥0) := by
        have hu_lt : (u : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hs.1
        rw [hu_eq] at hu_lt
        rcases min_cases (t : WithTop ℝ≥0) (σ ω) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact absurd (hm ▸ hu_lt) (not_lt.mpr (WithTop.coe_le_coe.mpr hs.2))
        · exact hm ▸ hu_lt
      dsimp only [Hn]; rw [ite_eq_right hgt.not_ge, zero_pow two_ne_zero]
  rw [hzero, add_zero]

private lemma integrableOn_mul_continuousOn_Ioc {u : ℝ≥0} {g h : ℝ≥0 → ℝ}
    (hg_c : ContinuousOn g (Set.Icc 0 u)) (hh_int : IntegrableOn h (Set.Ioc 0 u) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Set.Ioc 0 u) nnvolume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).exists_bound_of_continuousOn hg_c
  refine (hh_int.norm.const_mul C).mono'
    (((hg_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      hh_int.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩) (abs_nonneg _)

private lemma minRoot_continuous (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (hne : Rpos.Nonempty) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Rpos.inf' hne (fun β ↦ ⟪β, x⟫_ℝ)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ ({a} : Finset _).inf' _ (fun β ↦ ⟪β, x⟫_ℝ)) =
        fun x ↦ ⟪a, x⟫_ℝ := funext fun x ↦ Finset.inf'_singleton (f := fun β ↦ ⟪β, x⟫_ℝ)
    rw [h]; exact continuous_const.inner continuous_id
  | cons a s ha hs ih =>
    have h : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Finset.cons a s ha).inf' _ (fun β ↦ ⟪β, x⟫_ℝ)) =
        fun x ↦ min ⟪a, x⟫_ℝ (s.inf' hs (fun β ↦ ⟪β, x⟫_ℝ)) :=
      funext fun x ↦ Finset.inf'_cons hs (f := fun β ↦ ⟪β, x⟫_ℝ)
    rw [h]; exact (continuous_const.inner continuous_id).min ih

private lemma exists_everywhere_chamber_aug {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_ch : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ openWeylChamber Rpos)
    (hX0 : X 0 =ᵐ[P] fun _ ↦ ξ) (hξ : ξ ∈ openWeylChamber Rpos) :
    ∃ Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      StronglyAdapted (ℱ.ambientNullAugmentation P) Xc ∧
      (∀ ω, Continuous (fun t ↦ Xc t ω)) ∧
      (∀ ω, ∀ t ≤ T, Xc t ω ∈ openWeylChamber Rpos) ∧ (∀ ω, Xc 0 ω = ξ) ∧ Xc ≡ᵐ[P] X := by
  classical
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      (∀ t ≤ T, X t ω ∈ openWeylChamber Rpos) ∧ X 0 ω = ξ := by
    filter_upwards [hX_cont, hX_ch, hX0] with _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  have hN_good {ω : Ω} (hω : ω ∈ Nᶜ) := not_not.mp fun hc' ↦ hω (hN_sub hc')
  have hN_ae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
    rw [ae_iff]; simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hN_null
  refine ⟨fun t ω ↦ if ω ∈ Nᶜ then X t ω else ξ,
    fun t ↦ StronglyMeasurable.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
      ((hX_pred.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t))
      stronglyMeasurable_const,
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [hω, ↓reduceIte]
               · exact (hN_good hω).1
               · exact continuous_const,
    fun ω t ht ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [hω, ↓reduceIte]
                    · exact (hN_good hω).2.1 t ht
                    · exact hξ,
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [hω, ↓reduceIte]; exact (hN_good hω).2.2,
    hN_ae.mono fun _ hω _ ↦ ite_eq_left hω⟩

private lemma hitting_chamber_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {Rpos : Finset (EuclideanSpace ℝ (Fin d))} (hne : Rpos.Nonempty)
    {Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXc_sa : StronglyAdapted 𝒢 Xc)
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω)) {ξ : EuclideanSpace ℝ (Fin d)}
    (hXc0 : ∀ ω, Xc 0 ω = ξ) {ε : ℝ} (hε : ε < Rpos.inf' hne (fun β ↦ ⟪β, ξ⟫_ℝ)) :
    let ρ := hittingAfter (fun t ω ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc t ω⟫_ℝ)) (Set.Iic ε) 0
    IsStoppingTime 𝒢 ρ ∧
    (∀ ω (u : ℝ≥0), (u : WithTop ℝ≥0) ≤ ρ ω → ∀ β ∈ Rpos, ε ≤ ⟪β, Xc u ω⟫_ℝ) := by
  intro ρ
  have hm_cont (ω : Ω) : Continuous (fun t ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc t ω⟫_ℝ)) :=
    (minRoot_continuous Rpos hne).comp (hXc_cont ω)
  have hm_ad : Adapted 𝒢 (fun t ω ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc t ω⟫_ℝ)) := fun t ↦
    (minRoot_continuous Rpos hne).measurable.comp (hXc_sa t).measurable
  have hgt : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < ρ ω →
      ε < Rpos.inf' hne (fun β ↦ ⟪β, Xc s ω⟫_ℝ) := fun ω s hs ↦ by_contra fun hle ↦
    hs.not_ge ((isClosed_Iic.hittingAfter_le_iff (hm_cont ω)).mpr ⟨s, ⟨zero_le, le_rfl⟩,
      not_lt.mp hle⟩)
  have hpos : ∀ ω, 0 < ρ ω := fun ω ↦ by_contra fun hle ↦ by
    obtain ⟨u, hu, hεu⟩ := (isClosed_Iic.hittingAfter_le_iff (hm_cont ω)).mp
      (show ρ ω ≤ (0 : ℝ≥0) from not_lt.mp hle)
    change Rpos.inf' hne (fun β ↦ ⟪β, Xc u ω⟫_ℝ) ≤ ε at hεu
    rw [le_antisymm hu.2 hu.1, hXc0 ω] at hεu; exact hε.not_ge hεu
  refine ⟨hm_ad.isStoppingTime_hittingAfter_of_isClosed hm_cont isClosed_Iic 0,
    fun ω u hu β hβ ↦ (?_ : ε ≤ Rpos.inf' hne (fun β ↦ ⟪β, Xc u ω⟫_ℝ)).trans (Finset.inf'_le _ hβ)⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
  · exact (hgt ω 0 (hpos ω)).le
  · let seq (n : ℕ) : ℝ≥0 := u * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hseq_lt (n : ℕ) : seq n < u := by
      dsimp only [seq]; rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hu_pos
    have hseq_tend : Tendsto seq atTop (𝓝 u) := NNReal.tendsto_coe.mp <| by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      simpa only [seq, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
        Nat.cast_one, NNReal.coe_add, NNReal.coe_one, mul_div_assoc, mul_one] using
        (h1.congr fun n ↦ by field_simp; ring).const_mul (u : ℝ)
    exact ge_of_tendsto ((hm_cont ω).continuousAt.tendsto.comp hseq_tend)
      (.of_forall fun n ↦ (hgt ω (seq n) ((WithTop.coe_lt_coe.mpr (hseq_lt n)).trans_le hu)).le)

private lemma exists_nat_lt_hitting_chamber {Ω : Type*}
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} (hne : Rpos.Nonempty)
    {Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω))
    {T : ℝ≥0} (hXc_ch : ∀ ω, ∀ t ≤ T, Xc t ω ∈ openWeylChamber Rpos) (δ₀ : ℝ) (ω : Ω) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (T : WithTop ℝ≥0) <
      hittingAfter (fun t ω' ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc t ω'⟫_ℝ))
        (Set.Iic (δ₀ / (n + 2 : ℝ))) 0 ω := by
  have hm_cont : Continuous (fun t ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc t ω⟫_ℝ)) :=
    (minRoot_continuous Rpos hne).comp (hXc_cont ω)
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le) hm_cont.continuousOn
  have hm_pos : 0 < Rpos.inf' hne (fun β ↦ ⟪β, Xc t₀ ω⟫_ℝ) :=
    (Finset.lt_inf'_iff hne).mpr fun β hβ ↦ (mem_openWeylChamber_iff.mp (hXc_ch ω t₀ ht₀.2)) β hβ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ₀ / Rpos.inf' hne (fun β ↦ ⟪β, Xc t₀ ω⟫_ℝ))
  refine ⟨N₀, fun n hn ↦ by_contra fun hle ↦ ?_⟩
  obtain ⟨u, hu, hεu⟩ := (isClosed_Iic.hittingAfter_le_iff hm_cont).mp (not_lt.mp hle)
  change Rpos.inf' hne (fun β ↦ ⟪β, Xc u ω⟫_ℝ) ≤ δ₀ / (n + 2 : ℝ) at hεu
  have h2 : δ₀ / (n + 2 : ℝ) < Rpos.inf' hne (fun β ↦ ⟪β, Xc t₀ ω⟫_ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hm_pos).mp
      (hN₀.trans_le (by exact_mod_cast (hn.trans (Nat.le_add_right n 2))))).trans_eq (mul_comm _ _)
  exact (h2.trans_le (hmin hu)).not_ge hεu

private lemma radialDunkl_positive_moments {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X) {p : ℝ} (hp : 0 < p) :
    ∃ C ≥ 0, Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p) P ∧
      ∫ ω, sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤ C := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := hA.b_linear_growth
  obtain ⟨Mσ, hMσ_nn, hMσ⟩ := hA.frobNorm_sigma_bdd hne
  let Kk : ℝ := ∑ α ∈ Rpos, kSup T k α
  have hKk_nn : 0 ≤ Kk := sum_nonneg fun α _ ↦ kSup_nonneg T k α
  obtain ⟨C, hC_nn, hC⟩ := exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth T hp
    (K₁ := Cb + Kk) (K₂ := 2 * Cb) (Mσ := Mσ) (Mξ := ‖ξ‖)
    (by positivity) (by positivity) hMσ_nn (norm_nonneg ξ)
  refine ⟨C, hC_nn, hC hB hc ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
    (fun s hs x ↦ ?_) (fun s hs x ↦ by rw [clipTime_of_le hs]; exact hMσ s hs x)
    (.of_forall fun _ ↦ le_rfl)⟩
  rw [inner_add_right]
  have hb1 : ⟪x, b s x⟫_ℝ ≤ Cb + 2 * Cb * ‖x‖ ^ 2 := by
    have h1 := (real_inner_le_norm x (b s x)).trans
      (mul_le_mul_of_nonneg_left (hCb s hs x) (norm_nonneg x))
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hf1 : ⟪x, fK Rpos k s x⟫_ℝ ≤ Kk := by
    rw [fK_def, inner_sum]; refine sum_le_sum fun α hα ↦ ?_
    rw [real_inner_smul_right, real_inner_comm α x]
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · rw [h0, mul_zero]; exact kSup_nonneg T k α
    · rw [div_mul_cancel₀ _ h0]; exact hA.k_le_kSup hs hα
  linarith

end PrivateHelpers

/-! ### Section 1: Quadratic-Variation Domination (\eqref{negative_2}) -/

/-- Quadratic-variation domination \eqref{negative_2} from the proof of Theorem `Thm_negative`. -/
theorem negative_moment_quad_var_bound
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hA : Assump1 Rpos T b σ k) {q : ℝ} (hq : 0 ≤ q)
    (hqp : ENNReal.ofReal q ≤ pStar Rpos T σ k)
    {t : ℝ≥0} (ht : t ≤ T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    q * ∑ j : Fin r, ⟪∑ β ∈ Rpos, (1 / ⟪β, x⟫_ℝ) • β, matrixCol (σ t x) j⟫_ℝ ^ 2 +
      ∑ j : Fin r, ∑ β ∈ Rpos, ⟪β, matrixCol (σ t x) j⟫_ℝ ^ 2 / ⟪β, x⟫_ℝ ^ 2 ≤
      ∑ β ∈ Rpos, 2 * k t β * ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := ∑ β ∈ Rpos, (1 / ⟪β, x⟫_ℝ) • β
  have hv_sq : ‖v‖ ^ 2 = ∑ β ∈ Rpos, ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_norm_sq_div_inner_sq_eq hR hpos hx]
    dsimp only [v]; rw [sum_inner]
    refine sum_congr rfl fun α _ ↦ ?_; rw [inner_sum]
    exact sum_congr rfl fun β _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h1 : q * ∑ j : Fin r, ⟪v, matrixCol (σ t x) j⟫_ℝ ^ 2 ≤
      q * (sigmaBar σ t x ^ 2 * ∑ β ∈ Rpos, ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2) :=
    hv_sq ▸ mul_le_mul_of_nonneg_left (sum_inner_matrixCol_sq_le_sigmaBar_sq σ t x v) hq
  have h2 : ∑ j : Fin r, ∑ β ∈ Rpos, ⟪β, matrixCol (σ t x) j⟫_ℝ ^ 2 / ⟪β, x⟫_ℝ ^ 2 ≤
      sigmaBar σ t x ^ 2 * ∑ β ∈ Rpos, ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_le_sum fun β _ ↦ ?_; rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sum_inner_matrixCol_sq_le_sigmaBar_sq σ t x β) (sq_nonneg _)
  have h3 : (q + 1) * (sigmaBar σ t x ^ 2 * ∑ β ∈ Rpos, ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2) ≤
      ∑ β ∈ Rpos, 2 * k t β * ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun β hβ ↦ ?_
    have hmul := mul_sigmaBar_sq_le_of_le_pStar hA hq hqp ht hβ x
    calc (q + 1) * (sigmaBar σ t x ^ 2 * (‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2))
        = ((q + 1) * sigmaBar σ t x ^ 2) * (‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2) := by ring
      _ ≤ (2 * k t β) * (‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = 2 * k t β * ‖β‖ ^ 2 / ⟪β, x⟫_ℝ ^ 2 := by ring
  linarith

/-! ### Section 2: Product Negative-Moment Bound (`negative_moment_prod_le`) -/

/-- Uniform-in-time product negative-moment bound for any finite $q > 0$ with $q \le p_*$:
there exists $C \ge 0$ such that for all $t \in [0, T]$,
$\mathbb{E}[\prod_{\beta \in R_+} \langle \beta, X(t) \rangle^{-q}] \le C$. -/
theorem negative_moment_prod_le
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hA : Assump1 Rpos T b σ k) (hξ : ξ ∈ openWeylChamber Rpos)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {q : ℝ} (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ pStar Rpos T σ k) :
    ∃ C ≥ 0, ∀ t ≤ T,
      Integrable (fun ω ↦ ∏ β ∈ Rpos, ⟪β, X t ω⟫_ℝ ^ (-q)) P ∧
        ∫ ω, (∏ β ∈ Rpos, ⟪β, X t ω⟫_ℝ ^ (-q)) ∂P ≤ C := by
  classical
  have := hB.isProbabilityMeasure
  rcases Rpos.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_le_one, fun _ _ ↦ by simp⟩
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨Mσ, hMσ_nn, hMσ⟩ := hA.frobNorm_sigma_bdd hne
  obtain ⟨K, hK_nn, hK_int, hK_bd⟩ := hA.drift_chamber
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ch, hXc0, hXc_ind⟩ :=
    exists_everywhere_chamber_aug hX_sde.isStronglyPredictable hX_sde.ae_continuous
      hX_ch (hX_sde.zero_ae_eq hc) hξ
  let C₀ : ℝ := (∏ β ∈ Rpos, ⟪β, ξ⟫_ℝ ^ (-q)) *
    Real.exp (q * (Rpos.card : ℝ) * ∫ s in Set.Iic T, K s ∂nnvolume)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (prod_nonneg fun β hβ ↦
    Real.rpow_nonneg ((mem_openWeylChamber_iff.mp hξ) β hβ).le (-q)) (Real.exp_pos _).le
  let G (β : EuclideanSpace ℝ (Fin d)) (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T).indicator (fun _ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ x⁻¹) ⟪β, X s ω⟫_ℝ *
      ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ) s
  have hG_loc (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) (j : Fin r) :
      LocallyBrownianIntegrable ℱ P (G β j) := by
    obtain ⟨hp', hc', _, hd', _⟩ := hX_sde.inner_sde hc β
    exact locallyBrownianIntegrable_indicator_comp_mul hp' hc'
      (hX_ch.mono fun _ hω s hs ↦ (mem_openWeylChamber_iff.mp (hω s hs)) β hβ)
      (by simpa only [inner_matrixCol] using hd' j)
      measurable_inv (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
  have hlog_eq (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, Real.log ⟪β, X t ω⟫_ℝ - Real.log ⟪β, ξ⟫_ℝ =
        multiLocalItoIntegral hB (G β) t ω +
        ∫ s in Set.Iic t, (⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ -
          (1 / 2) * (∑ j : Fin r, ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) /
            ⟪β, X s ω⟫_ℝ ^ 2) ∂nnvolume := by
    obtain ⟨hp', hc', hdr', hd', heq'⟩ := hX_sde.inner_sde hc β
    have heq'' : ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪β, X t ω⟫_ℝ = ⟪β, X 0 ω⟫_ℝ +
        multiLocalItoIntegral hB (fun j s ω' ↦ ⟪β, matrixCol (clipTime T σ s (X s ω')) j⟫_ℝ) t ω +
        ∫ s in Set.Iic t, ⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ ∂nnvolume := by
      filter_upwards [heq', hX_sde.zero_ae_eq hc] with ω hω h0 t ht
      simpa only [inner_matrixCol, h0] using hω t ht
    filter_upwards [hB.ito_formula_log_multi hc hp' hc'
      (hX_ch.mono fun _ hω s hs ↦ (mem_openWeylChamber_iff.mp (hω s hs)) β hβ)
      (fun j ↦ by simpa only [inner_matrixCol] using hd' j) hdr' heq'',
      hX_sde.zero_ae_eq hc] with ω hito h0 t ht
    simpa only [h0, G] using hito t ht
  let H (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := -q * ∑ β ∈ Rpos, G β j s ω
  have hH_loc (j : Fin r) : LocallyBrownianIntegrable ℱ P (H j) :=
    (locallyBrownianIntegrable_finsetSum Rpos fun β hβ ↦ hG_loc β hβ j).const_mul (-q)
  have hH_sum : multiLocalItoIntegral hB H ≡ᵐ[P]
      fun t ω ↦ -q * ∑ β ∈ Rpos, multiLocalItoIntegral hB (G β) t ω := by
    filter_upwards [hB.multiLocalItoIntegral_const_mul_indist hc (-q)
        (fun j ↦ locallyBrownianIntegrable_finsetSum Rpos fun β hβ ↦ hG_loc β hβ j),
      multiLocalItoIntegral_finsetSum_indist hB hc Rpos fun β hβ j ↦ hG_loc β hβ j]
      with ω h1ω h2ω t; exact (h1ω t).trans (congrArg ((-q) * ·) (h2ω t))
  let δ₀ : ℝ := Rpos.inf' hne (fun β ↦ ⟪β, ξ⟫_ℝ)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun β hβ ↦
    (mem_openWeylChamber_iff.mp hξ) β hβ
  have hstop_bd (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      let ρ := hittingAfter (fun s ω ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc s ω⟫_ℝ))
        (Set.Iic (δ₀ / (n + 2 : ℝ))) 0
      let σn (ω : Ω) := min (T : WithTop ℝ≥0) (ρ ω)
      Integrable (fun ω ↦ ∏ β ∈ Rpos, ⟪β, stoppedProcess Xc σn t ω⟫_ℝ ^ (-q)) P ∧
        ∫ ω, (∏ β ∈ Rpos, ⟪β, stoppedProcess Xc σn t ω⟫_ℝ ^ (-q)) ∂P ≤ C₀ := by
    intro ρ σn
    let ε : ℝ := δ₀ / (n + 2 : ℝ)
    have hε_pos : 0 < ε := div_pos hδ₀_pos (by positivity)
    obtain ⟨hρ_stop, hρ_ge⟩ := hitting_chamber_props hne hXc_sa hXc_cont hXc0
      (div_lt_self hδ₀_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2))
    have hσn_stop : IsStoppingTime 𝒢 σn := (isStoppingTime_const 𝒢 T).min hρ_stop
    let Hn (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ σn ω then H j s ω else 0
    have hHn_bi (j : Fin r) : BrownianIntegrable 𝒢 P (Hn j) := by
      refine brownianIntegrable_ite_le_of_ae_bdd
        (locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
          (hH_loc j)).isStronglyPredictable hσn_stop (C := q * ∑ β ∈ Rpos, ε⁻¹ * (‖β‖ * Mσ))
        fun S ↦ ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXc_ind]
        with z hz hlt
      have hsT : z.1 ≤ T := WithTop.coe_le_coe.mp (hlt.le.trans (min_le_left _ _))
      dsimp only [H, G]; rw [abs_mul, abs_neg, abs_of_pos hq]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun β hβ ↦ ?_)) hq.le
      have hβ_ge : ε ≤ ⟪β, X z.1 z.2⟫_ℝ :=
        hz z.1 ▸ hρ_ge z.2 z.1 (hlt.le.trans (min_le_right _ _)) β hβ
      have hβ_pos : 0 < ⟪β, X z.1 z.2⟫_ℝ := lt_of_lt_of_le hε_pos hβ_ge
      simp only [Set.indicator_of_mem (show z.1 ∈ Set.Iic T from hsT),
        Set.indicator_of_mem (show ⟪β, X z.1 z.2⟫_ℝ ∈ Set.Ioi (0 : ℝ) from hβ_pos),
        clipTime_of_le hsT, abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
      exact mul_le_mul (inv_anti₀ hε_pos hβ_ge)
        ((abs_inner_matrixCol_le β (σ z.1 (X z.1 z.2)) j).trans
          (mul_le_mul_of_nonneg_left (hMσ z.1 hsT (X z.1 z.2)) (norm_nonneg β)))
        (abs_nonneg _) (inv_nonneg.mpr hε_pos.le)
    have hprod_int : Integrable (fun ω ↦ ∏ β ∈ Rpos, ⟪β, stoppedProcess Xc σn t ω⟫_ℝ ^ (-q)) P := by
      refine (integrable_const ((ε ^ (-q)) ^ Rpos.card)).mono'
        (measurable_prod Rpos fun β _ ↦ ((continuous_const.inner continuous_id).measurable.comp
          (((hXc_sa.stoppedProcess hXc_cont hσn_stop) t).mono (𝒢.le t)).measurable).pow_const (-q)
          ).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hge (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) :
          ε ≤ ⟪β, stoppedProcess Xc σn t ω⟫_ℝ := hρ_ge ω _ ((coe_untopA_min_coe t _).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))) β hβ
      rw [Real.norm_of_nonneg (prod_nonneg fun β hβ ↦
        Real.rpow_nonneg (hε_pos.le.trans (hge β hβ)) (-q)), ← prod_const]
      exact finset_prod_le_prod Rpos (fun β hβ ↦ Real.rpow_nonneg (hε_pos.le.trans (hge β hβ)) (-q))
        fun β hβ ↦ by
          rw [Real.rpow_neg (hε_pos.le.trans (hge β hβ)), Real.rpow_neg hε_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos q)
            (Real.rpow_le_rpow hε_pos.le (hge β hβ) hq.le)
    let Z := doleansDadeExp (indepMultiIto hB' Hn) (multiItoQuadVar Hn)
    have hZ_int : Integrable (Z t) P :=
      (hB'.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc
        (fun j ↦ (hHn_bi j).locallyBrownianIntegrable) 1 t).1.congr
        (((hB'.multiLocalItoIntegral_eq_indepMultiIto_indist hc hHn_bi).ae_eq_eval t).mono
          fun _ hω ↦ by simp only [Z, doleansDadeExp_apply, hω, one_mul, one_pow])
    have hpw_le : ∀ᵐ ω ∂P, (∏ β ∈ Rpos, ⟪β, stoppedProcess Xc σn t ω⟫_ℝ ^ (-q)) ≤ C₀ * Z t ω := by
      filter_upwards [hXc_ind, hX_ch, ae_all_iff.mpr fun β : {β // β ∈ Rpos} ↦ hlog_eq β.1 β.2,
        hH_sum, stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hH_loc hσn_stop hHn_bi,
        ae_all_iff.mpr fun j ↦ (hHn_bi j).locallyBrownianIntegrable.ae_integrableOn_sq,
        ae_all_iff.mpr fun β : {β // β ∈ Rpos} ↦ (hX_sde.inner_sde hc β.1).2.2.1,
        ae_all_iff.mpr fun β : {β // β ∈ Rpos} ↦
          ae_all_iff.mpr fun j ↦ (hX_sde.inner_sde hc β.1).2.2.2.1 j |>.ae_integrableOn_sq]
        with ω hXω hch hlog hHs hMstop hHnsq hβdr hβsq
      let u := (min (t : WithTop ℝ≥0) (σn ω)).untopA
      have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σn ω) := coe_untopA_min_coe t _
      have huT : u ≤ T := (WithTop.coe_le_coe.mp (hu_eq ▸ min_le_left _ _)).trans ht
      have hu_le_σ : (u : WithTop ℝ≥0) ≤ σn ω := hu_eq ▸ min_le_right _ _
      have hexp_prod (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ openWeylChamber Rpos) :
          (∏ β ∈ Rpos, ⟪β, y⟫_ℝ ^ (-q)) = Real.exp (-q * ∑ β ∈ Rpos, Real.log ⟪β, y⟫_ℝ) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact prod_congr rfl fun β hβ ↦ by
          rw [Real.rpow_def_of_pos ((mem_openWeylChamber_iff.mp hy) β hβ), mul_comm]
      have hlog_dr_int (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) :
          IntegrableOn (fun s ↦ ⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ -
            (1 / 2) * (∑ j : Fin r, ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) /
              ⟪β, X s ω⟫_ℝ ^ 2) (Set.Ioc 0 u) nnvolume := by
        have hc1 : Continuous (fun s ↦ ⟪β, X s ω⟫_ℝ) := ((continuous_const (y := β)).inner
          continuous_id).comp (hXc_cont ω) |>.congr fun s ↦ by simp only [Function.comp_apply,
            id_eq, hXω s]
        have hne_u : ∀ s ∈ Set.Icc 0 u, ⟪β, X s ω⟫_ℝ ≠ 0 := fun s hs ↦
          ((mem_openWeylChamber_iff.mp (hch s (hs.2.trans huT))) β hβ).ne'
        have hdr_u : IntegrableOn (fun s ↦ ⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ)
            (Set.Ioc 0 u) nnvolume := by
          rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
          exact (hβdr ⟨β, hβ⟩).mono_set (Set.Iic_subset_Iic.mpr huT)
        have hsq_u : IntegrableOn (fun s ↦ ∑ j : Fin r,
            ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) (Set.Ioc 0 u) nnvolume :=
          integrable_finsetSum Finset.univ fun j _ ↦ by
            simpa only [IntegrableOn, inner_matrixCol] using hβsq ⟨β, hβ⟩ j u
        have h1 := integrableOn_mul_continuousOn_Ioc (hc1.continuousOn.inv₀ hne_u) hdr_u
        have h2 := integrableOn_mul_continuousOn_Ioc
          ((continuousOn_const (c := (1 / 2 : ℝ))).mul
            ((hc1.pow 2).continuousOn.inv₀ fun s hs ↦ pow_ne_zero 2 (hne_u s hs))) hsq_u
        exact (h1.sub h2).congr_fun
          (fun s _ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]; ring)
          measurableSet_Ioc
      have hexp_le : -q * ∑ β ∈ Rpos, (Real.log ⟪β, X u ω⟫_ℝ - Real.log ⟪β, ξ⟫_ℝ) ≤
          q * (Rpos.card : ℝ) * (∫ s in Set.Iic T, K s ∂nnvolume) +
            (indepMultiIto hB' Hn t ω - (1 / 2) * multiItoQuadVar Hn t ω) := by
        have hsum_ito : ∑ β ∈ Rpos, (Real.log ⟪β, X u ω⟫_ℝ - Real.log ⟪β, ξ⟫_ℝ) =
            (∑ β ∈ Rpos, multiLocalItoIntegral hB (G β) u ω) +
            ∫ s in Set.Ioc 0 u, (∑ β ∈ Rpos,
              (⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ -
                (1 / 2) * (∑ j : Fin r, ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) /
                  ⟪β, X s ω⟫_ℝ ^ 2)) ∂nnvolume := by
          rw [integral_finsetSum Rpos fun β hβ ↦ hlog_dr_int β hβ, ← sum_add_distrib]
          exact sum_congr rfl fun β hβ ↦ by
            rw [← nnvolume_restrict_Iic_eq_Ioc]; exact hlog ⟨β, hβ⟩ u huT
        have hM_eq : -q * ∑ β ∈ Rpos, multiLocalItoIntegral hB (G β) u ω =
            indepMultiIto hB' Hn t ω := by
              rw [← hHs u]; simpa only [stoppedProcess, u] using hMstop t
        rw [hsum_ito, mul_add, hM_eq, multiItoQuadVar_ite_le_eq fun j ↦ hHnsq j t]
        have hi1 := (integrable_finsetSum Rpos fun β hβ ↦ hlog_dr_int β hβ).const_mul (-q)
        have hi2 := (integrable_finsetSum Finset.univ fun j _ ↦ hHnsq j u).const_mul (1 / 2)
        have hK_u : IntegrableOn (fun s ↦ q * (Rpos.card : ℝ) * K s) (Set.Ioc 0 u) nnvolume :=
          ((hK_int.mono_set (Set.Iic_subset_Iic.mpr huT)).mono_set
            Set.Ioc_subset_Iic_self).const_mul _
        have hint_mono := setIntegral_mono_on (hi1.add hi2) hK_u measurableSet_Ioc fun s hs ↦ by
          have hsT : s ≤ T := hs.2.trans huT
          have hs_ch : X s ω ∈ openWeylChamber Rpos := hch s hsT
          have hs_le_σ : (s : WithTop ℝ≥0) ≤ σn ω := (WithTop.coe_le_coe.mpr hs.2).trans hu_le_σ
          have hHn_eq (j : Fin r) : Hn j s ω =
              -q * ⟪∑ β ∈ Rpos, (1 / ⟪β, X s ω⟫_ℝ) • β, matrixCol (σ s (X s ω)) j⟫_ℝ := by
            dsimp only [Hn, H, G]; rw [ite_eq_left hs_le_σ, sum_inner]; congr 1
            exact sum_congr rfl fun β hβ ↦ by
              simp only [Set.indicator_of_mem (show s ∈ Set.Iic T from hsT),
                Set.indicator_of_mem (show ⟪β, X s ω⟫_ℝ ∈ Set.Ioi (0 : ℝ) from
                  (mem_openWeylChamber_iff.mp hs_ch) β hβ),
                clipTime_of_le hsT, real_inner_smul_left, one_div]
          have hqv_eq : ∑ j : Fin r, (Hn j s ω) ^ 2 = q ^ 2 * ∑ j : Fin r,
              ⟪∑ β ∈ Rpos, (1 / ⟪β, X s ω⟫_ℝ) • β, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [hHn_eq j]; ring
          have hb_bd : ∑ β ∈ Rpos, (-q) * (⟪β, b s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ) ≤
              q * (Rpos.card : ℝ) * K s := by
            calc ∑ β ∈ Rpos, (-q) * (⟪β, b s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ)
                = ∑ β ∈ Rpos, q * (⟪β, -b s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ) :=
                  sum_congr rfl fun _ _ ↦ by rw [inner_neg_right]; ring
              _ ≤ ∑ _β ∈ Rpos, q * K s := sum_le_sum fun β hβ ↦
                  mul_le_mul_of_nonneg_left (hK_bd s hsT β hβ (X s ω) hs_ch) hq.le
              _ = q * (Rpos.card : ℝ) * K s := by rw [sum_const, nsmul_eq_mul]; ring
          have hfK_eq : ∑ β ∈ Rpos, ⟪β, fK Rpos k s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ =
              ∑ β ∈ Rpos, k s β * ‖β‖ ^ 2 / ⟪β, X s ω⟫_ℝ ^ 2 := by
            rw [hA.weighted_harmonic s hsT (X s ω) hs_ch]
            refine sum_congr rfl fun α _ ↦ ?_; rw [fK_def, inner_sum, Finset.sum_div]
            exact sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
          have hsw : ∑ β ∈ Rpos, (1 / 2) * (∑ j : Fin r,
              ⟪β, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2) / ⟪β, X s ω⟫_ℝ ^ 2 =
              (1 / 2) * ∑ j : Fin r, ∑ β ∈ Rpos,
                ⟪β, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2 / ⟪β, X s ω⟫_ℝ ^ 2 := by
            rw [Finset.sum_comm (s := Finset.univ), Finset.mul_sum]
            exact sum_congr rfl fun β _ ↦ by rw [← Finset.sum_div, mul_div_assoc]
          have hsplit : (-q) * (∑ β ∈ Rpos, (⟪β, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ /
              ⟪β, X s ω⟫_ℝ - (1 / 2) * (∑ j : Fin r,
                ⟪β, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) / ⟪β, X s ω⟫_ℝ ^ 2)) =
              (∑ β ∈ Rpos, (-q) * (⟪β, b s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ)) -
              q * (∑ β ∈ Rpos, ⟪β, fK Rpos k s (X s ω)⟫_ℝ / ⟪β, X s ω⟫_ℝ) +
              (q / 2) * (∑ j : Fin r, ∑ β ∈ Rpos,
                ⟪β, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2 / ⟪β, X s ω⟫_ℝ ^ 2) := by
            simp_rw [clipTime_of_le hsT, inner_add_right, add_div, sum_sub_distrib,
              sum_add_distrib]; rw [hsw, mul_sub, mul_add, Finset.mul_sum]; ring
          have hrhs_eq : (q / 2) * ∑ β ∈ Rpos, 2 * k s β * ‖β‖ ^ 2 / ⟪β, X s ω⟫_ℝ ^ 2 =
              q * ∑ β ∈ Rpos, k s β * ‖β‖ ^ 2 / ⟪β, X s ω⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          have hqvb' := mul_le_mul_of_nonneg_left
            (negative_moment_quad_var_bound hR hpos hA hq.le hqp hsT hs_ch)
            (by positivity : (0 : ℝ) ≤ q / 2)
          simp only [Pi.add_apply]; rw [hsplit, hfK_eq, hqv_eq]; linarith
        simp only [Pi.add_apply] at hint_mono
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
          integral_const_mul] at hint_mono
        have hK_le : ∫ s in Set.Ioc 0 u, K s ∂nnvolume ≤ ∫ s in Set.Iic T, K s ∂nnvolume := by
          rw [nnvolume_restrict_Iic_eq_Ioc]
          refine setIntegral_mono_set
            (show IntegrableOn K (Set.Ioc 0 T) nnvolume by
              simpa only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] using hK_int)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hK_nn s hs.2)
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right huT))
        have hK_mul := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ q * (Rpos.card : ℝ))
        linarith
      change ∏ β ∈ Rpos, ⟪β, Xc u ω⟫_ℝ ^ (-q) ≤ C₀ * Z t ω
      rw [hXω u, hexp_prod _ (hch u huT), show -q * ∑ β ∈ Rpos, Real.log ⟪β, X u ω⟫_ℝ =
          -q * ∑ β ∈ Rpos, Real.log ⟪β, ξ⟫_ℝ +
          (-q * ∑ β ∈ Rpos, (Real.log ⟪β, X u ω⟫_ℝ - Real.log ⟪β, ξ⟫_ℝ)) by
            rw [sum_sub_distrib]; ring, Real.exp_add, ← hexp_prod _ hξ]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
        (prod_nonneg fun β hβ ↦ Real.rpow_nonneg ((mem_openWeylChamber_iff.mp hξ) β hβ).le (-q))
        ).trans_eq (by rw [Real.exp_add]; simp only [C₀, Z, doleansDadeExp_apply]; ring)
    refine ⟨hprod_int, ?_⟩
    have hle_int := integral_mono_ae hprod_int (hZ_int.const_mul C₀) hpw_le
    rw [integral_const_mul] at hle_int
    exact hle_int.trans ((mul_le_mul_of_nonneg_left
      (hB'.integral_doleansDadeExp_indepMultiIto_le_one hc hHn_bi t) hC₀_nn).trans_eq (mul_one C₀))
  refine ⟨C₀, hC₀_nn, fun t ht ↦ fatou_ae_tendsto_le hC₀_nn ?_ ?_ ?_ (fun n ↦ hstop_bd n t ht) ?_⟩
  · have hm : Measurable (fun ω ↦ ∏ β ∈ Rpos, ⟪β, Xc t ω⟫_ℝ ^ (-q)) :=
      Finset.measurable_prod Rpos fun β _ ↦ ((continuous_const.inner continuous_id).measurable.comp
        ((hXc_sa t).mono (𝒢.le t)).measurable).pow_const (-q)
    exact hm.aestronglyMeasurable.congr (hXc_ind.mono fun _ hω ↦ by simp only [hω t])
  · exact hX_ch.mono fun _ hω ↦ prod_nonneg fun β hβ ↦
      Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hω t ht)) β hβ).le (-q)
  · intro n; refine .of_forall fun ω ↦ prod_nonneg fun β hβ ↦ Real.rpow_nonneg
      ((mem_openWeylChamber_iff.mp (hXc_ch ω _ ((WithTop.coe_le_coe.mp
        ((coe_untopA_min_coe t _).trans_le (min_le_left _ _))).trans ht))) β hβ).le (-q)
  · filter_upwards [hXc_ind] with ω hω
    obtain ⟨N₀, hN₀⟩ := exists_nat_lt_hitting_chamber hne hXc_cont hXc_ch δ₀ ω
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
    dsimp only; rw [stoppedProcess_eq_of_le (by
      rw [min_eq_left (hN₀ n hn).le]; exact WithTop.coe_le_coe.mpr ht), hω t]

/-! ### Section 3: Pointwise Negative Moments (\eqref{negative_0}) -/

/-- Pointwise negative-moment bound \eqref{negative_0} (first part of Theorem `Thm_negative`):
for any $p > 0$ with $p < p_*$, there exists $C \ge 0$ such that for all $\alpha \in R_+$ and
$t \in [0, T]$, $\langle \alpha, X(t) \rangle^{-p} \in L^1(P)$ and
$\mathbb{E}[\langle \alpha, X(t) \rangle^{-p}] \le C$. -/
theorem theorem_Thm_negative_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hξ : ξ ∈ openWeylChamber Rpos)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {p : ℝ} (hp : 0 < p) (hlt : ENNReal.ofReal p < pStar Rpos T σ k) :
    ∃ C ≥ 0, ∀ α ∈ Rpos, ∀ t ≤ T,
      Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) P ∧
        ∫ ω, ⟪α, X t ω⟫_ℝ ^ (-p) ∂P ≤ C := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨q, hpq, hqp⟩ := exists_real_gt_le_pStar hlt
  have hq : 0 < q := lt_trans hp hpq
  have hqp_pos : 0 < q - p := sub_pos.mpr hpq
  obtain ⟨C_prod, hC_prod_nn, hprod⟩ := negative_moment_prod_le hB hc hR hpos hA hξ hX hq hqp
  let r₁ : ℝ := q / p; let r₂ : ℝ := q / (q - p)
  have hconj : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hp).mpr hpq, by
      dsimp only [r₁, r₂]
      field_simp [hq.ne', hp.ne', hqp_pos.ne']
      ring⟩
  have hr₂_pos : 0 < r₂ := div_pos hq hqp_pos
  let e : ℝ := p * r₂ * (Rpos.card : ℝ)
  have he_pos : 0 < e := by
    have : (0 : ℝ) < (Rpos.card : ℝ) := Nat.cast_pos.mpr hne.card_pos; positivity
  obtain ⟨C_pos, hC_pos_nn, hpos_int, hpos_bd⟩ :=
    radialDunkl_positive_moments hB hc hne hA hX he_pos
  let B_max : ℝ := ∏ β ∈ Rpos, max (1 : ℝ) (‖β‖ ^ (p * r₂))
  have hB_max_nn : 0 ≤ B_max := prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  let C : ℝ := C_prod ^ (1 / r₁) * (B_max * (1 + C_pos)) ^ (1 / r₂)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun α hα t ht ↦ ?_⟩
  let F (ω : Ω) : ℝ := ∏ β ∈ Rpos, ⟪β, X t ω⟫_ℝ ^ (-p)
  let G (ω : Ω) : ℝ := ∏ β ∈ Rpos.erase α, (‖β‖ * ‖X t ω‖) ^ p
  have hXt_m : Measurable (X t) :=
    ((hX_sde.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hα_nn : ∀ᵐ ω ∂P, 0 ≤ ⟪α, X t ω⟫_ℝ ^ (-p) := hX_ch.mono fun _ hω ↦
    Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hω t ht)) α hα).le (-p)
  have hF_r1 : ∫⁻ ω, ENNReal.ofReal (F ω) ^ r₁ ∂P ≤ ENNReal.ofReal C_prod := by
    have heq : ∀ᵐ ω ∂P, ENNReal.ofReal (F ω) ^ r₁ =
        ENNReal.ofReal (∏ β ∈ Rpos, ⟪β, X t ω⟫_ℝ ^ (-q)) := hX_ch.mono fun ω hω ↦ by
      have hch := mem_openWeylChamber_iff.mp (hω t ht)
      rw [ENNReal.ofReal_rpow_of_nonneg (prod_nonneg fun β hβ ↦
        Real.rpow_nonneg (hch β hβ).le (-p)) (by positivity)]
      congr 1; rw [rpow_finset_prod Rpos _ r₁ fun β hβ ↦ Real.rpow_nonneg (hch β hβ).le (-p)]
      exact prod_congr rfl fun β hβ ↦ by
        rw [← Real.rpow_mul (hch β hβ).le]; congr 1; dsimp only [r₁]; field_simp [hp.ne']
    rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal (hprod t ht).1
      (hX_ch.mono fun _ hω ↦ prod_nonneg fun β hβ ↦
        Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hω t ht)) β hβ).le (-q))]
    exact ENNReal.ofReal_le_ofReal (hprod t ht).2
  have hG_r2 : ∫⁻ ω, ENNReal.ofReal (G ω) ^ r₂ ∂P ≤ ENNReal.ofReal (B_max * (1 + C_pos)) := by
    refine (lintegral_mono_ae (g := fun ω ↦
        ENNReal.ofReal (B_max * (1 + sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) ^ e)))
      (hX_sde.ae_continuous.mono fun ω hcX ↦ ?_)).trans ?_
    · rw [ENNReal.ofReal_rpow_of_nonneg (prod_nonneg fun _ _ ↦ by positivity) hr₂_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [rpow_finset_prod (Rpos.erase α) _ r₂ fun _ _ ↦ by positivity]
      have hsplit : ∏ β ∈ Rpos.erase α, ((‖β‖ * ‖X t ω‖) ^ p) ^ r₂ =
          (∏ β ∈ Rpos.erase α, ‖β‖ ^ (p * r₂)) *
            ‖X t ω‖ ^ (p * r₂ * ((Rpos.erase α).card : ℝ)) := by
        rw [prod_congr rfl fun β _ ↦ by
          rw [Real.mul_rpow (norm_nonneg β) (norm_nonneg _),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (norm_nonneg β), ← Real.rpow_mul (norm_nonneg _)],
          prod_mul_distrib, prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      rw [hsplit]
      have hB_le : ∏ β ∈ Rpos.erase α, ‖β‖ ^ (p * r₂) ≤ B_max :=
        ((finset_prod_le_prod (Rpos.erase α) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          fun _ _ ↦ le_max_right _ _).trans (le_mul_of_one_le_left
            (prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _))
        ).trans_eq (mul_prod_erase Rpos (fun β ↦ max (1 : ℝ) (‖β‖ ^ (p * r₂))) hα)
      have hX_le : ‖X t ω‖ ^ (p * r₂ * ((Rpos.erase α).card : ℝ)) ≤
          1 + sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) ^ e :=
        (rpow_le_one_add_rpow (norm_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left
          ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.erase_subset α Rpos)))
          (by positivity))).trans
          (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _)
            (le_csSup (isCompact_Icc.image hcX.norm).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩) he_pos.le))
      exact mul_le_mul hB_le hX_le (Real.rpow_nonneg (norm_nonneg _) _) hB_max_nn
    · have hint1 : Integrable (fun ω ↦
          B_max * (1 + sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) ^ e)) P :=
        ((integrable_const (1 : ℝ)).add hpos_int).const_mul B_max
      rw [← ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun ω ↦
        mul_nonneg hB_max_nn (add_nonneg zero_le_one (Real.rpow_nonneg
          (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)) e)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul, integral_add (integrable_const 1) hpos_int,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) hB_max_nn
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (⟪α, X t ω⟫_ℝ ^ (-p)) ∂P ≤ ENNReal.ofReal C := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (⟪α, X t ω⟫_ℝ ^ (-p)) ∂P ≤
        ∫⁻ ω, (ENNReal.ofReal (F ω) * ENNReal.ofReal (G ω)) ∂P :=
      lintegral_mono_ae (hX_ch.mono fun ω hω ↦ by
        have hch := mem_openWeylChamber_iff.mp (hω t ht)
        rw [← ENNReal.ofReal_mul (prod_nonneg fun β hβ ↦ Real.rpow_nonneg (hch β hβ).le (-p))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac : ⟪α, X t ω⟫_ℝ ^ (-p) = F ω * ∏ β ∈ Rpos.erase α, ⟪β, X t ω⟫_ℝ ^ p := by
          dsimp only [F]; rw [← mul_prod_erase Rpos _ hα, mul_assoc, ← prod_mul_distrib,
            prod_eq_one fun β hβ ↦ by
              rw [← Real.rpow_add (hch β (mem_of_mem_erase hβ)), neg_add_cancel, Real.rpow_zero],
            mul_one]
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (finset_prod_le_prod (Rpos.erase α)
          (fun β hβ ↦ Real.rpow_nonneg (hch β (mem_of_mem_erase hβ)).le p) fun β hβ ↦
          Real.rpow_le_rpow (hch β (mem_of_mem_erase hβ)).le (real_inner_le_norm β _) hp.le)
          (prod_nonneg fun β hβ ↦ Real.rpow_nonneg (hch β hβ).le (-p)))
    have hF_m : Measurable F := measurable_prod Rpos fun β _ ↦
      ((continuous_const.inner continuous_id).measurable.comp hXt_m).pow_const (-p)
    have hG_m : Measurable G := measurable_prod (Rpos.erase α) fun _ _ ↦
      (measurable_const.mul hXt_m.norm).pow_const p
    refine ((h1.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj
      hF_m.ennreal_ofReal.aemeasurable hG_m.ennreal_ofReal.aemeasurable)).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hF_r1 (by positivity))
        (ENNReal.rpow_le_rpow hG_r2 (by positivity)))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hC_prod_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hint : Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) P :=
    ⟨(((continuous_const.inner continuous_id).measurable.comp hXt_m).pow_const (-p)
      ).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr <| by
        rw [lintegral_congr_ae (hα_nn.mono fun _ hω ↦ Real.eNorm_eq_ofReal hω)]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC_nn).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint hα_nn]

/-- Integrability and moment bound for the dominating process
$1 + \|X(u)\|^q + \sum_{\beta \in R_+} |\langle \beta, X(u) \rangle|^{-q}$ on $[0, T]$. -/
lemma radialDunkl_dom_integral
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hξ : ξ ∈ openWeylChamber Rpos)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {q : ℝ} (hq : 0 < q) (hlt : ENNReal.ofReal q < pStar Rpos T σ k) :
    let D (u : ℝ≥0) (ω : Ω) : ℝ := 1 + ‖X u ω‖ ^ q + ∑ β ∈ Rpos, |⟪β, X u ω⟫_ℝ| ^ (-q)
    ∃ C_D ≥ 0,
      (∀ s t, s ≤ t → t ≤ T →
        Integrable (fun ω ↦ ∫ u in Set.Ioc s t, D u ω ∂nnvolume) P ∧
          ∫ ω, (∫ u in Set.Ioc s t, D u ω ∂nnvolume) ∂P ≤ ((t : ℝ) - (s : ℝ)) * C_D) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun u ↦ D u ω) (Set.Ioc 0 T) nnvolume) := by
  classical
  intro D
  have := hB.isProbabilityMeasure
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨C_neg, hC_neg_nn, hneg⟩ :=
    theorem_Thm_negative_pointwise hB hc hR hpos hne hA hξ hX hq hlt
  obtain ⟨C_pos, hC_pos_nn, hpos_int, hpos_bd⟩ := radialDunkl_positive_moments hB hc hne hA hX hq
  have hX_sm : StronglyMeasurable (Function.uncurry X) :=
    hX_sde.isStronglyPredictable.mono ℱ.predictable_le_prod
  have hD_sm : StronglyMeasurable (Function.uncurry D) :=
    ((measurable_const.add (hX_sm.norm.measurable.pow_const q)).add
      (measurable_sum Rpos fun β _ ↦ (continuous_abs.measurable.comp
        (((continuous_const (y := β)).inner continuous_id).measurable.comp hX_sm.measurable)
        ).pow_const (-q))).stronglyMeasurable
  have hD_nn (u : ℝ≥0) (ω : Ω) : 0 ≤ D u ω :=
    add_nonneg (add_nonneg zero_le_one (by positivity))
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hD_int_T : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ D u ω) (Set.Ioc 0 T) nnvolume :=
    (hX_sde.ae_continuous.and hX_ch).mono fun ω ⟨hcX, hch⟩ ↦
      (((continuousOn_const.add (hcX.norm.continuousOn.rpow_const fun _ _ ↦ Or.inr hq.le)
        ).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).add
      (integrable_finsetSum Rpos fun β hβ ↦
        ((ContinuousOn.rpow_const (s := Set.Icc 0 T)
          ((((continuous_const (y := β)).inner continuous_id).comp hcX).abs.continuousOn)
          fun u hu ↦ Or.inl (abs_ne_zero.mpr ((mem_openWeylChamber_iff.mp (hch u hu.2)) β hβ).ne')
          ).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  let C_D : ℝ := 1 + C_pos + (Rpos.card : ℝ) * C_neg
  refine ⟨C_D, by positivity, fun s t hst ht ↦ integrable_setIntegral_Ioc_of_uniform_bound hst
      (by positivity) hD_sm (fun u _ ω ↦ hD_nn u ω)
      (hD_int_T.mono fun _ hω ↦ hω.mono_set (Set.Ioc_subset_Ioc zero_le ht)) fun u hu ↦ ?_,
    hD_int_T⟩
  have huT : u ≤ T := hu.2.trans ht
  have hXu_le : ∀ᵐ ω ∂P, ‖X u ω‖ ^ q ≤ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) ^ q :=
    hX_sde.ae_continuous.mono fun ω hcX ↦ Real.rpow_le_rpow (norm_nonneg _)
      (le_csSup (isCompact_Icc.image hcX.norm).bddAbove ⟨u, ⟨zero_le, huT⟩, rfl⟩) hq.le
  have hXu_int : Integrable (fun ω ↦ ‖X u ω‖ ^ q) P := hpos_int.mono'
    (((((hX_sde.isStronglyPredictable.stronglyAdapted u).mono (ℱ.le u)).measurable
      ).norm.pow_const q).aestronglyMeasurable)
    (hXu_le.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hω)
  have hβ_int (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) :
      Integrable (fun ω ↦ |⟪β, X u ω⟫_ℝ| ^ (-q)) P ∧ ∫ ω, |⟪β, X u ω⟫_ℝ| ^ (-q) ∂P ≤ C_neg := by
    have hae : (fun ω ↦ ⟪β, X u ω⟫_ℝ ^ (-q)) =ᵐ[P] fun ω ↦ |⟪β, X u ω⟫_ℝ| ^ (-q) :=
      hX_ch.mono fun ω hch ↦ by
        dsimp only; rw [abs_of_pos ((mem_openWeylChamber_iff.mp (hch u huT)) β hβ)]
    exact ⟨(hneg β hβ u huT).1.congr hae, (integral_congr_ae hae.symm).trans_le (hneg β hβ u huT).2⟩
  have hi1 : Integrable (fun ω ↦ 1 + ‖X u ω‖ ^ q) P := (integrable_const (1 : ℝ)).add hXu_int
  have hi2 : Integrable (fun ω ↦ ∑ β ∈ Rpos, |⟪β, X u ω⟫_ℝ| ^ (-q)) P :=
    integrable_finsetSum Rpos fun β hβ ↦ (hβ_int β hβ).1
  refine ⟨hi1.add hi2, ?_⟩
  rw [integral_add hi1 hi2, integral_add (integrable_const 1) hXu_int, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_finsetSum Rpos fun β hβ ↦ (hβ_int β hβ).1]
  have hXu_bd := (integral_mono_ae hXu_int hpos_int hXu_le).trans hpos_bd
  have hsum : ∑ β ∈ Rpos, ∫ ω, |⟪β, X u ω⟫_ℝ| ^ (-q) ∂P ≤ (Rpos.card : ℝ) * C_neg :=
    (sum_le_sum fun β hβ ↦ (hβ_int β hβ).2).trans_eq (by simp [nsmul_eq_mul])
  dsimp only [C_D]; linarith

end

end Papers.arxiv_2410_10457
