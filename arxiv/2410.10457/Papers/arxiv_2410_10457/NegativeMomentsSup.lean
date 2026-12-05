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

public import Papers.arxiv_2410_10457.NegativeMoments

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Running-Supremum Negative Moments and Kolmogorov Continuity Estimate for `arXiv:2410.10457`

Formalization of the running-supremum negative-moment bound (\eqref{negative_1}), combined
Theorem `Thm_negative`, and Kolmogorov-type increment estimate (`Lemma \ref{Lem_Kol_0}`) from
Section 2.4 of Do, Ngo, and Taguchi (`arXiv:2410.10457`).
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

private lemma rpow_mul_le_rpow_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    a ^ q * b ≤ a ^ (q + 1) + b ^ (q + 1) := by
  have hpow {x : ℝ} (hx : 0 ≤ x) : x ^ q * x = x ^ (q + 1) := by
    rcases hx.eq_or_lt with rfl | hx'
    · rw [Real.zero_rpow (by linarith : q + 1 ≠ 0), mul_zero]
    · rw [Real.rpow_add hx', Real.rpow_one]
  rcases le_total a b with hab | hba
  · exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hq) hb).trans_eq (hpow hb)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
  · exact ((mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg ha q)).trans_eq (hpow ha)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hb _))

private lemma mul_sqrt_mul_sqrt_le {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c * a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ (1 / 2) * a + (c ^ 2 / 2) * b := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  nlinarith [sq_nonneg (Real.sqrt a - c * Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma rpow_sum_le_card_rpow_sum {α : Type*} (s : Finset α) {f : α → ℝ} {p : ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hp : 0 < p) :
    (∑ a ∈ s, f a) ^ p ≤ (s.card : ℝ) ^ p * ∑ a ∈ s, f a ^ p := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hp.ne']
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s f hne
    calc (∑ a ∈ s, f a) ^ p
        ≤ ((s.card : ℝ) * f a₀) ^ p := Real.rpow_le_rpow (sum_nonneg hf)
          ((sum_le_sum fun a ha ↦ hmax a ha).trans_eq (by simp [nsmul_eq_mul])) hp.le
      _ = (s.card : ℝ) ^ p * f a₀ ^ p := Real.mul_rpow (Nat.cast_nonneg _) (hf a₀ ha₀)
      _ ≤ (s.card : ℝ) ^ p * ∑ a ∈ s, f a ^ p := mul_le_mul_of_nonneg_left
          (single_le_sum (fun a ha ↦ Real.rpow_nonneg (hf a ha) p) ha₀) (by positivity)

private lemma rpow_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  simpa [Fin.sum_univ_two] using rpow_sum_le_card_rpow_sum (Finset.univ : Finset (Fin 2))
    (f := ![a, b]) (fun i _ ↦ by fin_cases i <;> assumption) hp

private lemma norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    refine sum_le_sum fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ ↦ abs_nonneg (v.ofLp j)) (mem_univ i)) (abs_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg v),
    Real.sqrt_sq (sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq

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

private lemma rpow_setIntegral_Ioc_sub_le {f : ℝ≥0 → ℝ} {s t : ℝ≥0} {q : ℝ} (hst : s ≤ t)
    (hq : 1 ≤ q) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn (fun u ↦ f u ^ q) (Set.Ioc s t) nnvolume) :
    (∫ u in Set.Ioc s t, f u ∂nnvolume) ^ q ≤
      ((t : ℝ) - (s : ℝ)) ^ (q - 1) * ∫ u in Set.Ioc s t, f u ^ q ∂nnvolume := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp [Real.zero_rpow hq_pos.ne']
  have hts_pos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst_lt)
  let μ := nnvolume.restrict (Set.Ioc s t)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hf_asm : AEStronglyMeasurable f μ :=
    ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).comp_aestronglyMeasurable
      hf_int.aestronglyMeasurable).congr (.of_forall fun u ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (hf_nn u), mul_one_div_cancel hq_pos.ne', Real.rpow_one])
  have hf_int1 : IntegrableOn f (Set.Ioc s t) nnvolume :=
    ((integrableOn_const (C := (1 : ℝ)) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).add
      hf_int).mono' hf_asm (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (hf_nn u)]
        simpa only [Pi.add_apply,
          Real.rpow_one] using rpow_le_one_add_rpow (hf_nn u) zero_le_one hq)
  have hIq_nn : 0 ≤ ∫ u in Set.Ioc s t, f u ^ q ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun u _ ↦ Real.rpow_nonneg (hf_nn u) q
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := f) (p := 1)
    (q := ENNReal.ofReal q) (by simpa [ENNReal.one_le_ofReal] using hq) hf_asm
  rw [eLpNorm_one_eq_lintegral_eNorm hf_asm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hf_asm, ENNReal.toReal_one, ENNReal.toReal_ofReal hq_pos.le, div_one,
    Measure.restrict_apply_univ, nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hst,
    lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (hf_nn u),
    ← ofReal_integral_eq_lintegral_ofReal hf_int1 (.of_forall hf_nn),
    lintegral_congr fun u ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn u), ENNReal.ofReal_rpow_of_nonneg (hf_nn u) hq_pos.le],
    ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun u ↦ Real.rpow_nonneg (hf_nn u) q),
    ENNReal.ofReal_rpow_of_nonneg hIq_nn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hts_pos.le
      (by rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ hq),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIq_nn _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hholder
  have hrpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf_nn u)
    hholder hq_pos.le
  rwa [Real.mul_rpow (Real.rpow_nonneg hIq_nn _) (Real.rpow_nonneg hts_pos.le _),
    ← Real.rpow_mul hIq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hts_pos.le, show (1 - 1 / q) * q = q - 1 by field_simp [hq_pos.ne'],
    mul_comm] at hrpow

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

private lemma brownianIntegrable_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hF : IsStronglyPredictable ℱ F) (hFb : ∀ s ω, |F s ω| ≤ K) : BrownianIntegrable ℱ P F :=
  ⟨hF, fun _ ↦ MemLp.of_bound (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hFb p.1 p.2)⟩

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

private lemma measurable_sSup_nonneg_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ_ad : Adapted 𝒢 Z)
    (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) (T : ℝ≥0) :
    Measurable (fun ω ↦ sSup ((fun u ↦ Z u ω) '' Set.Icc 0 T)) := by
  refine (measurable_of_Ici fun c ↦ ?_).mono (𝒢.le T) le_rfl
  have heq : (fun ω ↦ sSup ((fun u ↦ Z u ω) '' Set.Icc 0 T)) ⁻¹' Set.Ici c =
      {ω | hittingAfter Z (Set.Ici c) 0 ω ≤ (T : WithTop ℝ≥0)} := by
    ext ω; rw [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
      isClosed_Ici.hittingAfter_le_iff (hZ_cont ω)]
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le) (hZ_cont ω).continuousOn
    rw [le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le).image _)
        fun _ ⟨_, hu, hr⟩ ↦ hr ▸ hmax hu)
      (le_csSup (isCompact_Icc.image (hZ_cont ω)).bddAbove ⟨t₀, ht₀, rfl⟩)]
    exact ⟨fun h ↦ ⟨t₀, ht₀, h⟩, fun ⟨_, hu, hcu⟩ ↦ hcu.trans (hmax hu)⟩
  rw [heq]; exact hZ_ad.isStoppingTime_hittingAfter_of_isClosed hZ_cont isClosed_Ici 0 T

end PrivateHelpers

/-! ### Section 4: Running-Supremum Negative Moments (\eqref{negative_1}) -/

private lemma negative_moment_sup_drift_le
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assump1 Rpos T b σ k)
    {Cb Mσ p : ℝ} (hCb_nn : 0 ≤ Cb) (hp : 0 < p)
    (hCb : ∀ s ≤ T, ∀ x, ‖b s x‖ ≤ Cb * (1 + ‖x‖))
    (hMσ : ∀ s ≤ T, ∀ x, frobNorm (σ s x) ≤ Mσ)
    {α x : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos) {s : ℝ≥0} (hsT : s ≤ T)
    (hx : x ∈ openWeylChamber Rpos) :
    let D := 1 + ‖x‖ ^ (p + 2) + ∑ β ∈ Rpos, |⟪β, x⟫_ℝ| ^ (-(p + 2))
    let Kα := 2 * (p * ‖α‖ * Cb) + 2 * (∑ β ∈ Rpos, p * (kSup T k β * ‖α‖ * ‖β‖)) +
      (1 / 2) * p * (p + 1) * ‖α‖ ^ 2 * Mσ ^ 2
    (-p) * ⟪α, x⟫_ℝ ^ (-p - 1) * ⟪α, b s x + fK Rpos k s x⟫_ℝ +
      (1 / 2) * ((-p) * (-p - 1) * ⟪α, x⟫_ℝ ^ (-p - 2)) *
        ∑ j : Fin r, ⟪α, matrixCol (clipTime T σ s x) j⟫_ℝ ^ 2 ≤ Kα * D := by
  intro D Kα
  have hch := mem_openWeylChamber_iff.mp hx
  have hαp : 0 < ⟪α, x⟫_ℝ := hch α hα
  have hinv_p1 : ⟪α, x⟫_ℝ ^ (-p - 1) = (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) := by
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hαp.le, ← Real.inv_rpow hαp.le]
  have hneg_le_D (β : EuclideanSpace ℝ (Fin d)) (hβ : β ∈ Rpos) : (⟪β, x⟫_ℝ)⁻¹ ^ (p + 2) ≤ D := by
    have h1' : |⟪β, x⟫_ℝ| ^ (-(p + 2)) ≤ ∑ γ ∈ Rpos, |⟪γ, x⟫_ℝ| ^ (-(p + 2)) :=
      single_le_sum (f := fun γ ↦ |⟪γ, x⟫_ℝ| ^ (-(p + 2)))
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hβ
    rw [abs_of_pos (hch β hβ), Real.rpow_neg (hch β hβ).le, ← Real.inv_rpow (hch β hβ).le] at h1'
    dsimp only [D]; linarith [Real.rpow_nonneg (norm_nonneg x) (p + 2)]
  have hb_le : (-p) * ⟪α, x⟫_ℝ ^ (-p - 1) * ⟪α, b s x⟫_ℝ ≤ 2 * (p * ‖α‖ * Cb) * D := by
    have habs : -⟪α, b s x⟫_ℝ ≤ ‖α‖ * (Cb * (1 + ‖x‖)) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm α _).trans
        (mul_le_mul_of_nonneg_left (hCb s hsT _) (norm_nonneg α)))
    have h2 := rpow_le_one_add_rpow (inv_nonneg.mpr hαp.le)
      (by linarith : (0 : ℝ) ≤ p + 1) (by linarith : p + 1 ≤ p + 2)
    have h3 := rpow_mul_le_rpow_add_rpow (inv_nonneg.mpr hαp.le) (norm_nonneg x)
      (by linarith : (0 : ℝ) ≤ p + 1)
    rw [show p + 1 + 1 = p + 2 by ring] at h3
    have hpos_le : 1 + ‖x‖ ^ (p + 2) + (⟪α, x⟫_ℝ)⁻¹ ^ (p + 2) ≤ D := by
      have h1' : |⟪α, x⟫_ℝ| ^ (-(p + 2)) ≤ ∑ γ ∈ Rpos, |⟪γ, x⟫_ℝ| ^ (-(p + 2)) :=
        single_le_sum (f := fun γ ↦ |⟪γ, x⟫_ℝ| ^ (-(p + 2)))
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
      rw [abs_of_pos hαp, Real.rpow_neg hαp.le, ← Real.inv_rpow hαp.le] at h1'
      dsimp only [D]; linarith
    have hsum_le : (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (1 + ‖x‖) ≤ 2 * D := by
      rw [mul_add, mul_one]; linarith [hneg_le_D α hα]
    calc (-p) * ⟪α, x⟫_ℝ ^ (-p - 1) * ⟪α, b s x⟫_ℝ
        = p * (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (-⟪α, b s x⟫_ℝ) := by rw [hinv_p1]; ring
      _ ≤ p * (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (‖α‖ * (Cb * (1 + ‖x‖))) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (p * ‖α‖ * Cb) * ((⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (1 + ‖x‖)) := by ring
      _ ≤ (p * ‖α‖ * Cb) * (2 * D) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (p * ‖α‖ * Cb) * D := by ring
  have hf_le : (-p) * ⟪α, x⟫_ℝ ^ (-p - 1) * ⟪α, fK Rpos k s x⟫_ℝ ≤
      2 * (∑ β ∈ Rpos, p * (kSup T k β * ‖α‖ * ‖β‖)) * D := by
    rw [fK_def, inner_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun β hβ ↦ ?_
    have hβp : 0 < ⟪β, x⟫_ℝ := hch β hβ
    have hk0 : 0 ≤ k s β := (hA.k_pos s hsT β hβ).le
    have hks := kSup_nonneg T k β
    have habs : -(k s β / ⟪β, x⟫_ℝ * ⟪α, β⟫_ℝ) ≤ kSup T k β * ‖α‖ * ‖β‖ * (⟪β, x⟫_ℝ)⁻¹ := by
      rw [neg_mul_eq_mul_neg, div_eq_mul_inv]
      calc k s β * (⟪β, x⟫_ℝ)⁻¹ * (-⟪α, β⟫_ℝ)
          ≤ k s β * (⟪β, x⟫_ℝ)⁻¹ * (‖α‖ * ‖β‖) := mul_le_mul_of_nonneg_left
            ((neg_le_abs _).trans (abs_real_inner_le_norm α β)) (by positivity)
        _ ≤ kSup T k β * (⟪β, x⟫_ℝ)⁻¹ * (‖α‖ * ‖β‖) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hA.k_le_kSup hsT hβ) (by positivity)) (by positivity)
        _ = kSup T k β * ‖α‖ * ‖β‖ * (⟪β, x⟫_ℝ)⁻¹ := by ring
    have hprod_le : (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (⟪β, x⟫_ℝ)⁻¹ ≤ 2 * D := by
      have h3 := rpow_mul_le_rpow_add_rpow (inv_nonneg.mpr hαp.le) (inv_nonneg.mpr hβp.le)
        (by linarith : (0 : ℝ) ≤ p + 1)
      rw [show p + 1 + 1 = p + 2 by ring] at h3; linarith [hneg_le_D α hα, hneg_le_D β hβ]
    rw [real_inner_smul_right]
    calc (-p) * ⟪α, x⟫_ℝ ^ (-p - 1) * (k s β / ⟪β, x⟫_ℝ * ⟪α, β⟫_ℝ)
        = p * (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (-(k s β / ⟪β, x⟫_ℝ * ⟪α, β⟫_ℝ)) := by rw [hinv_p1]; ring
      _ ≤ p * (⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (kSup T k β * ‖α‖ * ‖β‖ * (⟪β, x⟫_ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = p * (kSup T k β * ‖α‖ * ‖β‖) * ((⟪α, x⟫_ℝ)⁻¹ ^ (p + 1) * (⟪β, x⟫_ℝ)⁻¹) := by ring
      _ ≤ p * (kSup T k β * ‖α‖ * ‖β‖) * (2 * D) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 2 * (p * (kSup T k β * ‖α‖ * ‖β‖)) * D := by ring
  have hq_le : (1 / 2) * ((-p) * (-p - 1) * ⟪α, x⟫_ℝ ^ (-p - 2)) *
      ∑ j : Fin r, ⟪α, matrixCol (clipTime T σ s x) j⟫_ℝ ^ 2 ≤
      (1 / 2) * p * (p + 1) * ‖α‖ ^ 2 * Mσ ^ 2 * D := by
    rw [clipTime_of_le hsT, show -p - 2 = -(p + 2) by ring,
      show (-p) * (-p - 1) = p * (p + 1) by ring, Real.rpow_neg hαp.le, ← Real.inv_rpow hαp.le]
    have hsig : ∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2 ≤ ‖α‖ ^ 2 * Mσ ^ 2 :=
      (sum_inner_matrixCol_sq_le_norm_frob α _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (frobNorm_nonneg _) (hMσ s hsT _) 2) (sq_nonneg _))
    have hleD := hneg_le_D α hα
    calc (1 / 2) * (p * (p + 1) * (⟪α, x⟫_ℝ)⁻¹ ^ (p + 2)) *
          ∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2
        ≤ (1 / 2) * (p * (p + 1) * D) * (‖α‖ ^ 2 * Mσ ^ 2) := by gcongr
      _ = (1 / 2) * p * (p + 1) * ‖α‖ ^ 2 * Mσ ^ 2 * D := by ring
  rw [inner_add_right, mul_add]; dsimp only [Kα]; linarith

private lemma negative_moment_sup_per_alpha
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
    {p : ℝ} (hp : 0 < p) (hlt : ENNReal.ofReal (p + 2) < pStar Rpos T σ k)
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos) :
    ∃ Cα ≥ 0, Integrable (fun ω ↦ sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T) ∂P ≤ Cα := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨Cb, hCb_nn, hCb⟩ := hA.b_linear_growth
  obtain ⟨Mσ, hMσ_nn, hMσ⟩ := hA.frobNorm_sigma_bdd hne
  let D (s : ℝ≥0) (ω : Ω) : ℝ := 1 + ‖X s ω‖ ^ (p + 2) + ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-(p + 2))
  obtain ⟨C_D, hCD_nn, hD_all, hD_int_T⟩ :=
    radialDunkl_dom_integral hB hc hR hpos hne hA hξ hX (by linarith : 0 < p + 2) hlt
  have hID : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, D s ω ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Ioc 0 T, D s ω ∂nnvolume) ∂P ≤ (T : ℝ) * C_D := by
    simpa only [NNReal.coe_zero, sub_zero] using hD_all 0 T zero_le le_rfl
  let ID (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 T, D s ω ∂nnvolume
  have hD_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ D s ω :=
    add_nonneg (add_nonneg zero_le_one (by positivity)) (sum_nonneg fun _ _ ↦ by positivity)
  have hID_nn (ω : Ω) : 0 ≤ ID ω := setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hD_nn s ω
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ch, hXc0, hXc_ind⟩ :=
    exists_everywhere_chamber_aug hX_sde.isStronglyPredictable hX_sde.ae_continuous
      hX_ch (hX_sde.zero_ae_eq hc) hξ
  let δ₀ : ℝ := Rpos.inf' hne (fun β ↦ ⟪β, ξ⟫_ℝ)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun β hβ ↦
    (mem_openWeylChamber_iff.mp hξ) β hβ
  obtain ⟨hα_pred, hα_cont, hα_dr, hα_diff, hα_eq⟩ := hX_sde.inner_sde hc α
  let G (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := (Set.Iic T).indicator (fun _ ↦
    (Set.Ioi (0 : ℝ)).indicator (fun y ↦ (-p) * y ^ (-p - 1)) ⟪α, X s ω⟫_ℝ *
      ⟪α, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ) s
  have hG_loc (j : Fin r) : LocallyBrownianIntegrable ℱ P (G j) :=
    locallyBrownianIntegrable_indicator_comp_mul hα_pred hα_cont
      (hX_ch.mono fun _ hω s hs ↦ (mem_openWeylChamber_iff.mp (hω s hs)) α hα)
      (by simpa only [inner_matrixCol] using hα_diff j)
      (measurable_const.mul (measurable_id.pow_const _))
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)))
  have hito_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪α, X t ω⟫_ℝ ^ (-p) - ⟪α, ξ⟫_ℝ ^ (-p) =
      multiLocalItoIntegral hB G t ω +
      ∫ s in Set.Iic t, ((-p) * ⟪α, X s ω⟫_ℝ ^ (-p - 1) *
          ⟪α, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ +
        (1 / 2) * ((-p) * (-p - 1) * ⟪α, X s ω⟫_ℝ ^ (-p - 2)) *
          ∑ j : Fin r, ⟪α, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) ∂nnvolume := by
    have hα_eq' : ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪α, X t ω⟫_ℝ = ⟪α, X 0 ω⟫_ℝ +
        multiLocalItoIntegral hB (fun j s ω' ↦ ⟪α, matrixCol (clipTime T σ s (X s ω')) j⟫_ℝ) t ω +
        ∫ s in Set.Iic t, ⟪α, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ ∂nnvolume := by
      filter_upwards [hα_eq, hX_sde.zero_ae_eq hc] with ω hω h0 t ht
      simpa only [inner_matrixCol, h0] using hω t ht
    filter_upwards [hB.ito_formula_rpow_multi hc (-p) hα_pred hα_cont
      (hX_ch.mono fun _ hω s hs ↦ (mem_openWeylChamber_iff.mp (hω s hs)) α hα)
      (fun j ↦ by simpa only [inner_matrixCol] using hα_diff j) hα_dr hα_eq',
      hX_sde.zero_ae_eq hc] with ω hito h0 t ht; simpa only [h0, G] using hito t ht
  let Kα : ℝ := 2 * (p * ‖α‖ * Cb) +
    2 * (∑ β ∈ Rpos, p * (kSup T k β * ‖α‖ * ‖β‖)) + (1 / 2) * p * (p + 1) * ‖α‖ ^ 2 * Mσ ^ 2
  have hKα_nn : 0 ≤ Kα := add_nonneg (add_nonneg (by positivity) (mul_nonneg zero_le_two
    (sum_nonneg fun β _ ↦ by have := kSup_nonneg T k β; positivity))) (by positivity)
  let c_m : ℝ := bdgConst 1 * p * ‖α‖ * Mσ
  let Cα : ℝ := 2 * (⟪α, ξ⟫_ℝ ^ (-p) + (c_m ^ 2 / 2 + Kα) * ((T : ℝ) * C_D))
  have hCα_nn : 0 ≤ Cα := by
    have := Real.rpow_nonneg ((mem_openWeylChamber_iff.mp hξ) α hα).le (-p); positivity
  let ρ (n : ℕ) := hittingAfter (fun s ω ↦ Rpos.inf' hne (fun β ↦ ⟪β, Xc s ω⟫_ℝ))
    (Set.Iic (δ₀ / (n + 2 : ℝ))) 0
  let σn (n : ℕ) (ω : Ω) := min (T : WithTop ℝ≥0) (ρ n ω)
  let Zn (n : ℕ) (ω : Ω) :=
    sSup ((fun t ↦ ⟪α, stoppedProcess Xc (σn n) t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)
  have hstop_sup (n : ℕ) : Integrable (Zn n) P ∧ ∫ ω, Zn n ω ∂P ≤ Cα := by
    let ε : ℝ := δ₀ / (n + 2 : ℝ)
    have hε_pos : 0 < ε := div_pos hδ₀_pos (by positivity)
    obtain ⟨hρ_stop, hρ_ge⟩ := hitting_chamber_props hne hXc_sa hXc_cont hXc0
      (div_lt_self hδ₀_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2))
    have hσn_stop : IsStoppingTime 𝒢 (σn n) := (isStoppingTime_const 𝒢 T).min hρ_stop
    let Hn (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ σn n ω then G j s ω else 0
    have hHn_bi (j : Fin r) : BrownianIntegrable 𝒢 P (Hn j) := by
      refine brownianIntegrable_ite_le_of_ae_bdd
        (locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
          (hG_loc j)).isStronglyPredictable hσn_stop (C := p * ε ^ (-p - 1) * (‖α‖ * Mσ)) fun S ↦ ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXc_ind]
        with z hz hlt
      have hsT : z.1 ≤ T := WithTop.coe_le_coe.mp (hlt.le.trans (min_le_left _ _))
      have hα_ge : ε ≤ ⟪α, X z.1 z.2⟫_ℝ :=
        hz z.1 ▸ hρ_ge z.2 z.1 (hlt.le.trans (min_le_right _ _)) α hα
      have hα_pos : 0 < ⟪α, X z.1 z.2⟫_ℝ := lt_of_lt_of_le hε_pos hα_ge
      dsimp only [G]
      simp only [Set.indicator_of_mem (show z.1 ∈ Set.Iic T from hsT),
        Set.indicator_of_mem (show ⟪α, X z.1 z.2⟫_ℝ ∈ Set.Ioi (0 : ℝ) from hα_pos),
        clipTime_of_le hsT, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_nonneg (Real.rpow_nonneg hα_pos.le _)]
      have hrp : ⟪α, X z.1 z.2⟫_ℝ ^ (-p - 1) ≤ ε ^ (-p - 1) := by
        rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hα_pos.le, Real.rpow_neg hε_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos _)
          (Real.rpow_le_rpow hε_pos.le hα_ge (by linarith))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrp hp.le)
        ((abs_inner_matrixCol_le α (σ z.1 (X z.1 z.2)) j).trans
          (mul_le_mul_of_nonneg_left (hMσ z.1 hsT (X z.1 z.2)) (norm_nonneg α)))
        (abs_nonneg _) (by positivity)
    have hZ_cont (ω : Ω) : Continuous (fun t ↦ ⟪α, stoppedProcess Xc (σn n) t ω⟫_ℝ ^ (-p)) := by
      have hm : Continuous (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (σn n ω)).untopA) := by
        rcases eq_or_ne (σn n ω) ⊤ with htop | hne'
        · exact continuous_id.congr fun t ↦ by simp only [htop, min_top_right]; rfl
        · lift σn n ω to ℝ≥0 using hne' with a ha
          exact (continuous_id.min continuous_const).congr fun t ↦ by rw [← WithTop.coe_min]; rfl
      refine (((continuous_const (y := α)).inner continuous_id).comp ((hXc_cont ω).comp hm)
        ).rpow_const fun t ↦ Or.inl (lt_of_lt_of_le hε_pos (hρ_ge ω _ ((coe_untopA_min_coe t _
          ).trans_le ((min_le_right _ _).trans (min_le_right _ _))) α hα)).ne'
    have hZn_nn (ω : Ω) : 0 ≤ Zn n ω := Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ Real.rpow_nonneg
      (hε_pos.le.trans (hρ_ge ω _ ((coe_untopA_min_coe t _).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))) α hα)) (-p)
    have hZn_int : Integrable (Zn n) P := (integrable_const (ε ^ (-p))).mono'
      (measurable_sSup_nonneg_Icc (fun t ↦ (((continuous_const (y := α)).inner
        continuous_id).measurable.comp ((hXc_sa.stoppedProcess hXc_cont hσn_stop) t).measurable
        ).pow_const (-p)) hZ_cont T).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hZn_nn ω)]
        refine csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) fun _ ⟨t, _, ht⟩ ↦ ?_
        rw [← ht]; dsimp only [stoppedProcess]
        have hge : ε ≤ ⟪α, Xc (min (t : WithTop ℝ≥0) (σn n ω)).untopA ω⟫_ℝ :=
          hρ_ge ω _ ((coe_untopA_min_coe t _).trans_le
            ((min_le_right _ _).trans (min_le_right _ _))) α hα
        rw [Real.rpow_neg (hε_pos.le.trans hge), Real.rpow_neg hε_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos p) (Real.rpow_le_rpow hε_pos.le hge hp.le))
    have hQ_sqrt : ∀ᵐ ω ∂P, multiItoQuadVar Hn T ω ^ (1 / 2 : ℝ) ≤
        (p * ‖α‖ * Mσ) * Zn n ω ^ (1 / 2 : ℝ) * ID ω ^ (1 / 2 : ℝ) := by
      filter_upwards [hXc_ind, hX_ch, hD_int_T,
        ae_all_iff.mpr fun j ↦ (hHn_bi j).locallyBrownianIntegrable.ae_integrableOn_sq]
        with ω hXω hch hDint hHnsq
      let u := (min (T : WithTop ℝ≥0) (σn n ω)).untopA
      have hu_eq : (u : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (σn n ω) := coe_untopA_min_coe T _
      have huT : u ≤ T := WithTop.coe_le_coe.mp (hu_eq ▸ min_le_left _ _)
      have hu_le_σ : (u : WithTop ℝ≥0) ≤ σn n ω := hu_eq ▸ min_le_right _ _
      have hZn_nn' := hZn_nn ω
      have hqv_le : multiItoQuadVar Hn T ω ≤ (p * ‖α‖ * Mσ) ^ 2 * Zn n ω * ID ω := by
        rw [multiItoQuadVar_ite_le_eq fun j ↦ hHnsq j T]
        have hint_l : IntegrableOn (fun s ↦ ∑ j : Fin r, (Hn j s ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
          IntegrableOn.mono_set (integrable_finsetSum Finset.univ fun j _ ↦ hHnsq j T)
            (Set.Ioc_subset_Ioc_right huT)
        have h1 : ∫ s in Set.Ioc 0 u, (∑ j : Fin r, (Hn j s ω) ^ 2) ∂nnvolume ≤
            ∫ s in Set.Ioc 0 u, ((p * ‖α‖ * Mσ) ^ 2 * Zn n ω * D s ω) ∂nnvolume := by
          refine setIntegral_mono_on hint_l ((hDint.mono_set (Set.Ioc_subset_Ioc_right huT)
            ).const_mul _) measurableSet_Ioc fun s hs ↦ ?_
          have hsT : s ≤ T := hs.2.trans huT
          have hs_le_σ : (s : WithTop ℝ≥0) ≤ σn n ω := (WithTop.coe_le_coe.mpr hs.2).trans hu_le_σ
          have hα_pos : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hch s hsT)) α hα
          have hle_Zn : ⟪α, X s ω⟫_ℝ ^ (-p) ≤ Zn n ω :=
            le_csSup (isCompact_Icc.image (hZ_cont ω)).bddAbove
            ⟨s, ⟨zero_le, hsT⟩, by dsimp only; rw [stoppedProcess_eq_of_le hs_le_σ, hXω s]⟩
          have hle_D : ⟪α, X s ω⟫_ℝ ^ (-(p + 2)) ≤ D s ω := by
            have h1' := single_le_sum (f := fun β ↦ |⟪β, X s ω⟫_ℝ| ^ (-(p + 2)))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
            rw [abs_of_pos hα_pos] at h1'; dsimp only [D]
            linarith [Real.rpow_nonneg (norm_nonneg (X s ω)) (p + 2)]
          have hsum_eq : ∑ j : Fin r, (Hn j s ω) ^ 2 =
              p ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-p) * ⟪α, X s ω⟫_ℝ ^ (-(p + 2)) *
                ∑ j : Fin r, ⟪α, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; dsimp only [Hn, G]
            rw [ite_eq_left hs_le_σ, Set.indicator_of_mem (show s ∈ Set.Iic T from hsT),
              Set.indicator_of_mem (show ⟪α, X s ω⟫_ℝ ∈ Set.Ioi (0 : ℝ) from hα_pos),
              clipTime_of_le hsT, mul_pow, mul_pow, neg_sq,
              ← Real.rpow_natCast (⟪α, X s ω⟫_ℝ ^ (-p - 1)) 2, ← Real.rpow_mul hα_pos.le,
              show (-p - 1) * (2 : ℕ) =
                -p + -(p + 2) by push_cast; ring, Real.rpow_add hα_pos]; ring
          have hsig : ∑ j : Fin r, ⟪α, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2 ≤ (‖α‖ * Mσ) ^ 2 := by
            refine (sum_inner_matrixCol_sq_le_norm_frob α _).trans ?_; rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (frobNorm_nonneg _) (hMσ s hsT _) 2) (sq_nonneg _)
          have hnn1 : 0 ≤ ⟪α, X s ω⟫_ℝ ^ (-(p + 2)) := Real.rpow_nonneg hα_pos.le _
          have hD_nn' := hD_nn s ω; rw [hsum_eq]
          calc p ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-p) * ⟪α, X s ω⟫_ℝ ^ (-(p + 2)) *
                ∑ j : Fin r, ⟪α, matrixCol (σ s (X s ω)) j⟫_ℝ ^ 2
              ≤ p ^ 2 * Zn n ω * D s ω * (‖α‖ * Mσ) ^ 2 := by gcongr
            _ = (p * ‖α‖ * Mσ) ^ 2 * Zn n ω * D s ω := by ring
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hDint
          (.of_forall fun s ↦ hD_nn s ω) (Eventually.of_forall (Set.Ioc_subset_Ioc_right huT)))
            (by positivity))
      calc multiItoQuadVar Hn T ω ^ (1 / 2 : ℝ)
          ≤ ((p * ‖α‖ * Mσ) ^ 2 * Zn n ω * ID ω) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (multiItoQuadVar_nonneg Hn T ω) hqv_le (by positivity)
        _ = (p * ‖α‖ * Mσ) * Zn n ω ^ (1 / 2 : ℝ) * ID ω ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (hID_nn ω), Real.mul_rpow (by positivity) hZn_nn',
              ← Real.rpow_natCast (p * ‖α‖ * Mσ) 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hQ_int : Integrable (fun ω ↦ multiItoQuadVar Hn T ω ^ ((1 : ℝ) / 2)) P := by
      refine ((hZn_int.const_mul (1 / 2)).add
        (hID.1.const_mul ((p * ‖α‖ * Mσ) ^ 2 / 2))).mono'
        ((((isStronglyPredictable_multiItoQuadVar fun j ↦ (hHn_bi j).isStronglyPredictable
          ).stronglyAdapted T).mono (𝒢.le T)).measurable.pow_const _).aestronglyMeasurable
        (hQ_sqrt.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (multiItoQuadVar_nonneg Hn T ω) _)]
          exact hω.trans (mul_sqrt_mul_sqrt_le (hZn_nn ω) (hID_nn ω)))
    let Mn := indepMultiIto hB' Hn
    have hM_sup_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Mn t ω|) '' Set.Icc 0 T)) P := by
      simpa only [Real.rpow_one] using
        hB'.integrable_sSup_abs_rpow_indepMultiIto hc hHn_bi T zero_lt_one hQ_int
    have hM_sup_bd : ∫ ω, sSup ((fun t ↦ |Mn t ω|) '' Set.Icc 0 T) ∂P ≤
        (1 / 2) * ∫ ω, Zn n ω ∂P + (c_m ^ 2 / 2) * ((T : ℝ) * C_D) := by
      have hbdg : ∫ ω, sSup ((fun t ↦ |Mn t ω|) '' Set.Icc 0 T) ∂P ≤
          bdgConst 1 * ∫ ω, multiItoQuadVar Hn T ω ^ (1 / 2 : ℝ) ∂P := by
        simpa only [Real.rpow_one] using
          hB'.integral_sSup_abs_rpow_indepMultiIto_le_bdg hc hHn_bi T zero_lt_one hQ_int
      have hq_le := integral_mono_ae (hQ_int.const_mul (bdgConst 1))
        ((hZn_int.const_mul (1 / 2)).add (hID.1.const_mul (c_m ^ 2 / 2)))
        (hQ_sqrt.mono fun ω hω ↦
          calc bdgConst 1 * multiItoQuadVar Hn T ω ^ (1 / 2 : ℝ)
              ≤ bdgConst 1 * ((p * ‖α‖ * Mσ) * Zn n ω ^ (1 / 2 : ℝ) * ID ω ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hω (bdgConst_nonneg 1)
            _ = c_m * Zn n ω ^ (1 / 2 : ℝ) * ID ω ^ (1 / 2 : ℝ) := by dsimp only [c_m]; ring
            _ ≤ (1 / 2) * Zn n ω + (c_m ^ 2 / 2) * ID ω :=
              mul_sqrt_mul_sqrt_le (hZn_nn ω) (hID_nn ω))
      simp only [Pi.add_apply] at hq_le
      rw [integral_const_mul, integral_add (hZn_int.const_mul (1 / 2))
        (hID.1.const_mul (c_m ^ 2 / 2)), integral_const_mul, integral_const_mul] at hq_le
      have hcm_le := mul_le_mul_of_nonneg_left hID.2 (by positivity : 0 ≤ c_m ^ 2 / 2); linarith
    have hZn_pw : ∀ᵐ ω ∂P, Zn n ω ≤
        ⟪α, ξ⟫_ℝ ^ (-p) + sSup ((fun t ↦ |Mn t ω|) '' Set.Icc 0 T) + Kα * ID ω := by
      filter_upwards [hXc_ind, hX_ch, hX_sde.ae_continuous, hD_int_T, hito_eq,
        stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hG_loc hσn_stop hHn_bi,
        hB'.ae_continuous_indepMultiIto hc hHn_bi, hα_dr,
        ae_all_iff.mpr fun j ↦ (hα_diff j).ae_integrableOn_sq]
        with ω hXω hch hcX hDint hito hMstop hcMn hαdr hαsq
      refine csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) fun _ ⟨t, ht, hrt⟩ ↦ ?_
      rw [← hrt]
      let u := (min (t : WithTop ℝ≥0) (σn n ω)).untopA
      have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σn n ω) := coe_untopA_min_coe t _
      have huT : u ≤ T := (WithTop.coe_le_coe.mp (hu_eq ▸ min_le_left _ _)).trans ht.2
      have heq := hito u huT
      have hM_le : multiLocalItoIntegral hB G u ω ≤ sSup ((fun s ↦ |Mn s ω|) '' Set.Icc 0 T) :=
        (le_abs_self _).trans ((show |multiLocalItoIntegral hB G u ω| = |Mn t ω| by
            congr 1; simpa only [stoppedProcess, Mn, u] using hMstop t).trans_le
          (le_csSup (isCompact_Icc.image hcMn.abs).bddAbove ⟨t, ht, rfl⟩))
      have hc1 : Continuous (fun s ↦ ⟪α, X s ω⟫_ℝ) :=
        ((continuous_const (y := α)).inner continuous_id).comp hcX
      have hne_u : ∀ s ∈ Set.Icc 0 u, ⟪α, X s ω⟫_ℝ ≠ 0 := fun s hs ↦
        ((mem_openWeylChamber_iff.mp (hch s (hs.2.trans huT))) α hα).ne'
      have hint_lhs : IntegrableOn (fun s ↦ (-p) * ⟪α, X s ω⟫_ℝ ^ (-p - 1) *
          ⟪α, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ +
          (1 / 2) * ((-p) * (-p - 1) * ⟪α, X s ω⟫_ℝ ^ (-p - 2)) *
            ∑ j : Fin r, ⟪α, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2)
          (Set.Ioc 0 u) nnvolume := by
        have hdr_u : IntegrableOn (fun s ↦ ⟪α, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ)
            (Set.Ioc 0 u) nnvolume := by
          rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
          exact hαdr.mono_set (Set.Iic_subset_Iic.mpr huT)
        have hsq_u : IntegrableOn (fun s ↦ ∑ j : Fin r,
            ⟪α, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) (Set.Ioc 0 u) nnvolume :=
          integrable_finsetSum Finset.univ fun j _ ↦ by
            simpa only [IntegrableOn, inner_matrixCol] using hαsq j u
        exact (integrableOn_mul_continuousOn_Ioc
          (continuousOn_const.mul
            (hc1.continuousOn.rpow_const fun s hs ↦ Or.inl (hne_u s hs))) hdr_u
          ).add (integrableOn_mul_continuousOn_Ioc
          (continuousOn_const.mul (continuousOn_const.mul
            (hc1.continuousOn.rpow_const fun s hs ↦ Or.inl (hne_u s hs)))) hsq_u)
      have hdr_le : ∫ s in Set.Iic u, ((-p) * ⟪α, X s ω⟫_ℝ ^ (-p - 1) *
          ⟪α, b s (X s ω) + fK Rpos k s (X s ω)⟫_ℝ +
          (1 / 2) * ((-p) * (-p - 1) * ⟪α, X s ω⟫_ℝ ^ (-p - 2)) *
            ∑ j : Fin r, ⟪α, matrixCol (clipTime T σ s (X s ω)) j⟫_ℝ ^ 2) ∂nnvolume ≤
          Kα * ID ω := by
        rw [nnvolume_restrict_Iic_eq_Ioc, ← integral_const_mul]
        exact (setIntegral_mono_on hint_lhs ((hDint.mono_set (Set.Ioc_subset_Ioc_right huT)
          ).const_mul Kα) measurableSet_Ioc fun s hs ↦ negative_moment_sup_drift_le hA hCb_nn
            hp hCb hMσ hα (hs.2.trans huT) (hch s (hs.2.trans huT))).trans
          (setIntegral_mono_set (hDint.const_mul Kα)
            (.of_forall fun s ↦ mul_nonneg hKα_nn (hD_nn s ω))
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right huT)))
      change ⟪α, Xc u ω⟫_ℝ ^ (-p) ≤ _; rw [hXω u]; linarith
    refine ⟨hZn_int, ?_⟩
    have hi1 : Integrable (fun ω ↦ ⟪α, ξ⟫_ℝ ^ (-p) +
        sSup ((fun t ↦ |Mn t ω|) '' Set.Icc 0 T)) P := (integrable_const _).add hM_sup_int
    have htot := integral_mono_ae hZn_int (hi1.add (hID.1.const_mul Kα)) hZn_pw
    simp only [Pi.add_apply] at htot
    rw [integral_add hi1 (hID.1.const_mul Kα), integral_add (integrable_const _) hM_sup_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at htot
    have hK_le := mul_le_mul_of_nonneg_left hID.2 hKα_nn
    dsimp only [Cα]; linarith
  refine ⟨Cα, hCα_nn, ?_⟩
  refine fatou_ae_tendsto_le (fn := Zn) hCα_nn ?_ ?_ ?_ hstop_sup ?_
  · have hc_all (ω : Ω) : Continuous (fun t ↦ ⟪α, Xc (min t T) ω⟫_ℝ ^ (-p)) :=
      (((continuous_const (y := α)).inner continuous_id).comp ((hXc_cont ω).comp
        (continuous_id.min continuous_const))).rpow_const fun t ↦ Or.inl
        ((mem_openWeylChamber_iff.mp (hXc_ch ω _ (min_le_right t T))) α hα).ne'
    have hm := measurable_sSup_nonneg_Icc (fun t ↦ (((continuous_const (y := α)).inner
      continuous_id).measurable.comp ((hXc_sa (min t T)).mono
      (𝒢.mono (min_le_left t T))).measurable).pow_const (-p)) hc_all T
    exact hm.aestronglyMeasurable.congr (hXc_ind.mono fun ω hω ↦ congrArg sSup
      (Set.image_congr fun t ht ↦ by dsimp only [Function.comp_apply, id_eq]; rw [min_eq_left ht.2,
        hω t]))
  · exact hX_ch.mono fun _ hω ↦ Real.sSup_nonneg fun _ ⟨t, ht, hr⟩ ↦
      hr ▸ Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hω t ht.2)) α hα).le (-p)
  · intro n; refine .of_forall fun ω ↦ Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦ hr ▸ Real.rpow_nonneg
      ((mem_openWeylChamber_iff.mp (hXc_ch ω _ (WithTop.coe_le_coe.mp ((coe_untopA_min_coe t _
        ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))))) α hα).le (-p)
  · filter_upwards [hXc_ind] with ω hω
    obtain ⟨N₀, hN₀⟩ := exists_nat_lt_hitting_chamber hne hXc_cont hXc_ch δ₀ ω
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
    have hσ_eq : σn n ω = (T : WithTop ℝ≥0) := min_eq_left (hN₀ n hn).le
    exact (congrArg sSup (Set.image_congr fun t ht ↦ by
      rw [stoppedProcess_eq_of_le (by rw [hσ_eq]; exact WithTop.coe_le_coe.mpr ht.2), hω t])).symm

/-- Running-supremum negative-moment bound \eqref{negative_1} (second part of Theorem
`Thm_negative`): for any $p > 0$ with $p + 2 < p_*$, there exists $C \ge 0$ such that for all
$\alpha \in R_+$, $\sup_{t \in [0, T]} \langle \alpha, X(t) \rangle^{-p} \in L^1(P)$ and
$\mathbb{E}[\sup_{t \in [0, T]} \langle \alpha, X(t) \rangle^{-p}] \le C$. -/
theorem theorem_Thm_negative_sup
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
    {p : ℝ} (hp : 0 < p) (hlt : ENNReal.ofReal (p + 2) < pStar Rpos T σ k) :
    ∃ C ≥ 0, ∀ α ∈ Rpos,
      Integrable (fun ω ↦ sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T) ∂P ≤ C := by
  classical
  have hper (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :=
    negative_moment_sup_per_alpha hB hc hR hpos hne hA hξ hX hp hlt hα
  choose fC hfC_nn hfC_int hfC_bd using hper
  refine ⟨∑ α ∈ Rpos, if h : α ∈ Rpos then fC α h else 0,
    sum_nonneg fun α hα ↦ by rw [dite_eq_left hα]; exact hfC_nn α hα,
    fun α hα ↦ ⟨hfC_int α hα, (hfC_bd α hα).trans ?_⟩⟩
  simpa only [dite_eq_left hα] using single_le_sum (f := fun β ↦ if h : β ∈ Rpos then fC β h else 0)
    (fun β hβ ↦ by rw [dite_eq_left hβ]; exact hfC_nn β hβ) hα

/-! ### Section 5: Combined Theorem `Thm_negative` -/

/-- Theorem `Thm_negative` (`\ref{Thm_negative}` of `arXiv:2410.10457`): combines the uniform
pointwise (\eqref{negative_0}) and running-supremum (\eqref{negative_1}) negative-moment bounds. -/
theorem theorem_Thm_negative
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
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X) :
    (∀ p > 0, ENNReal.ofReal p < pStar Rpos T σ k →
      ∃ C ≥ 0, ∀ α ∈ Rpos, ∀ t ≤ T,
        Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) P ∧
          ∫ ω, ⟪α, X t ω⟫_ℝ ^ (-p) ∂P ≤ C) ∧
    (∀ p > 0, ENNReal.ofReal (p + 2) < pStar Rpos T σ k →
      ∃ C ≥ 0, ∀ α ∈ Rpos,
        Integrable (fun ω ↦ sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)) P ∧
          ∫ ω, sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T) ∂P ≤ C) :=
  ⟨fun _ hp hlt ↦ theorem_Thm_negative_pointwise hB hc hR hpos hne hA hξ hX hp hlt,
   fun _ hp hlt ↦ theorem_Thm_negative_sup hB hc hR hpos hne hA hξ hX hp hlt⟩

/-! ### Section 6: Kolmogorov-Type Increment Estimate (`Lemma \ref{Lem_Kol_0}`) -/

/-- Lemma `Lem_Kol_0` (`\ref{Lem_Kol_0}` of `arXiv:2410.10457`): under `Assump1`, for any
$p \in [1, p_*)$, there exists $C > 0$ such that for all $s, t \in [0, T]$,
$\|X(t) - X(s)\|^p \in L^1(P)$ and $\mathbb{E}[\|X(t) - X(s)\|^p] \le C |t - s|^{p/2}$. -/
theorem lemma_Lem_Kol_0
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
    {p : ℝ} (hp : 1 ≤ p) (hlt : ENNReal.ofReal p < pStar Rpos T σ k) :
    ∃ C > 0, ∀ s ≤ T, ∀ t ≤ T,
      Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ p) P ∧
        ∫ ω, ‖X t ω - X s ω‖ ^ p ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ (p / 2) := by
  classical
  have := hB.isProbabilityMeasure
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨Cb, hCb_nn, hCb⟩ := hA.b_linear_growth
  obtain ⟨Mσ, hMσ_nn, hMσ⟩ := hA.frobNorm_sigma_bdd hne
  have hfrob_clip (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : frobNorm (clipTime T σ u x) ≤ Mσ := by
    by_cases hu : u ≤ T
    · rw [clipTime_of_le hu]; exact hMσ u hu x
    · rw [clipTime_of_gt (not_le.mp hu)]
      have h0 : frobNorm (0 : Matrix (Fin d) (Fin r) ℝ) ^ 2 = 0 := by rw [frobNorm_sq]; simp
      nlinarith
  let H_diff (i : Fin d) (j : Fin r) (u : ℝ≥0) (ω : Ω) : ℝ := clipTime T σ u (X u ω) i j
  have hH_bi (i : Fin d) (j : Fin r) : BrownianIntegrable ℱ P (H_diff i j) :=
    brownianIntegrable_of_bdd (hX_sde.locallyBrownianIntegrable_diff i j).isStronglyPredictable
      (K := Mσ) fun u ω ↦ (abs_entry_le_frobNorm _ i j).trans (hfrob_clip u _)
  let D (u : ℝ≥0) (ω : Ω) : ℝ := 1 + ‖X u ω‖ ^ p + ∑ α ∈ Rpos, |⟪α, X u ω⟫_ℝ| ^ (-p)
  obtain ⟨C_D, hCD_nn, hD_all, hD_int_T⟩ :=
    radialDunkl_dom_integral hB hc hR hpos hne hA hξ hX hp_pos hlt
  let K_dom : ℝ := 2 ^ p * (2 ^ p * Cb ^ p + (Rpos.card : ℝ) ^ p *
    ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p)
  have hK_dom_nn : 0 ≤ K_dom := mul_nonneg (by positivity) (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun α _ ↦ by have := kSup_nonneg T k α; positivity)))
  let C : ℝ := 1 + (d : ℝ) ^ p * (d : ℝ) * (2 ^ p *
    (bdgConst p * Mσ ^ p + (T : ℝ) ^ (p / 2) * (K_dom * C_D)))
  have hC_pos : 0 < C := by have := bdgConst_nonneg p; positivity
  have hle_case (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) :
      Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ p) P ∧
        ∫ ω, ‖X t ω - X s ω‖ ^ p ∂P ≤ C * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
    have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hID_int : Integrable (fun ω ↦ ∫ u in Set.Ioc s t, D u ω ∂nnvolume) P :=
      (hD_all s t hst ht).1
    have hID_bd : ∫ ω, (∫ u in Set.Ioc s t, D u ω ∂nnvolume) ∂P ≤ ((t : ℝ) - (s : ℝ)) * C_D :=
      (hD_all s t hst ht).2
    have hM_bd (i : Fin d) :
        Integrable (fun ω ↦ |indepMultiIto hB (H_diff i) t ω -
          indepMultiIto hB (H_diff i) s ω| ^ p) P ∧
        ∫ ω, |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ p ∂P ≤
          bdgConst p * (Mσ ^ p * ((t : ℝ) - (s : ℝ)) ^ (p / 2)) := by
      have hQ_le (ω : Ω) : (∫ u in Set.Ioc s t, ∑ j : Fin r,
        (H_diff i j u ω) ^ 2 ∂nnvolume) ^ (p / 2) ≤
          Mσ ^ p * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
        have hsum_le (u : ℝ≥0) : ∑ j : Fin r, (H_diff i j u ω) ^ 2 ≤ Mσ ^ 2 := by
          refine (single_le_sum (f := fun i' : Fin d ↦ ∑ j : Fin r,
              (clipTime T σ u (X u ω) i' j) ^ 2) (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
              (mem_univ i)).trans ?_
          rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hfrob_clip u _) 2
        have hint_sq : IntegrableOn (fun u ↦ ∑ j : Fin r, (H_diff i j u ω) ^ 2)
            (Set.Ioc s t) nnvolume :=
          IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (measurable_sum Finset.univ fun j _ ↦
              (((hH_bi i j).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
                (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
            (Mσ ^ 2) (.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_le u)
        have hI_le := (setIntegral_mono_on hint_sq
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun u _ ↦ hsum_le u).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm])
        exact (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
          sum_nonneg fun _ _ ↦ sq_nonneg _) hI_le (by positivity)).trans_eq (by
            rw [Real.mul_rpow (sq_nonneg Mσ) hts_nn, ← Real.rpow_natCast Mσ 2,
              ← Real.rpow_mul hMσ_nn, show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring])
      have hQ_int : Integrable (fun ω ↦
          (∫ u in Set.Ioc s t, ∑ j : Fin r, (H_diff i j u ω) ^ 2 ∂nnvolume) ^ (p / 2)) P :=
        (integrable_const _).mono'
          ((((measurable_sum Finset.univ fun j _ ↦
            (((hH_bi i j).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const 2
            ).stronglyMeasurable.integral_prod_left (μ := nnvolume.restrict (Set.Ioc s t))
            ).measurable.pow_const (p / 2)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioc
              fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) _)]; exact hQ_le ω)
      exact ⟨hB.integrable_abs_rpow_indepMultiIto_sub hc (hH_bi i) hst hp_pos hQ_int,
        (hB.integral_abs_rpow_indepMultiIto_sub_le_bdg hc (hH_bi i) hst hp_pos hQ_int).trans
          (mul_le_mul_of_nonneg_left ((integral_mono_ae hQ_int (integrable_const _)
            (.of_forall hQ_le)).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul,
              one_mul]))
            (bdgConst_nonneg p))⟩
    let Dom (ω : Ω) : ℝ := (d : ℝ) ^ p * ∑ i : Fin d, 2 ^ p *
      (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ p +
        ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (K_dom * ∫ u in Set.Ioc s t, D u ω ∂nnvolume))
    have hterm_int (i : Fin d) : Integrable (fun ω ↦ 2 ^ p *
        (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ p +
          ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (K_dom * ∫ u in Set.Ioc s t, D u ω ∂nnvolume))) P :=
      ((hM_bd i).1.add ((hID_int.const_mul K_dom).const_mul _)).const_mul _
    have hDom_int : Integrable Dom P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _
    have hpw : ∀ᵐ ω ∂P, ‖X t ω - X s ω‖ ^ p ≤ Dom ω := by
      filter_upwards [hX_ch, hD_int_T, ae_all_iff.mpr fun i : Fin d ↦ hX_sde.ae_eq_coord i,
        ae_all_iff.mpr fun i : Fin d ↦ hX_sde.ae_integrableOn_drift i,
        ae_all_iff.mpr fun i : Fin d ↦
          hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hH_bi i)]
        with ω hch hDintT hcoord hdr hMeq
      have hDint : IntegrableOn (fun u ↦ D u ω) (Set.Ioc s t) nnvolume :=
        hDintT.mono_set (Set.Ioc_subset_Ioc zero_le ht)
      have h1 : ‖X t ω - X s ω‖ ^ p ≤ (d : ℝ) ^ p * ∑ i : Fin d, |(X t ω - X s ω).ofLp i| ^ p :=
        (Real.rpow_le_rpow (norm_nonneg _) (norm_euclidean_le_sum_abs _) hp_pos.le).trans
          (by simpa only [card_univ, Fintype.card_fin] using
            (rpow_sum_le_card_rpow_sum (Finset.univ : Finset (Fin d))
              (f := fun i : Fin d ↦ |(X t ω - X s ω).ofLp i|) (fun _ _ ↦ abs_nonneg _) hp_pos))
      refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity))
      have hI_s : IntegrableOn (fun u ↦ (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i)
          (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
        exact (hdr i).mono_set (Set.Iic_subset_Iic.mpr (hst.trans ht))
      have hI_st : IntegrableOn (fun u ↦ (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i)
          (Set.Ioc s t) nnvolume :=
        (by rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
            exact (hdr i).mono_set (Set.Iic_subset_Iic.mpr ht) :
          IntegrableOn _ (Set.Ioc 0 t) nnvolume).mono_set (Ioc_subset_Ioc_left zero_le)
      have hsub : (X t ω - X s ω).ofLp i =
          (indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω) +
            ∫ u in Set.Ioc s t, (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i ∂nnvolume := by
        have hst_i := hcoord i s (hst.trans ht); have htt_i := hcoord i t ht
        have hdiff_dr : (∫ u in Set.Iic t, (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i ∂nnvolume) -
            (∫ u in Set.Iic s, (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i ∂nnvolume) =
            ∫ u in Set.Ioc s t, (b u (X u ω) + fK Rpos k u (X u ω)).ofLp i ∂nnvolume := by
          rw [nnvolume_restrict_Iic_eq_Ioc, nnvolume_restrict_Iic_eq_Ioc,
            ← Ioc_union_Ioc_eq_Ioc zero_le hst,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI_s hI_st]; ring
        have hM1 := hMeq i t; have hM2 := hMeq i s
        change (X t ω).ofLp i - (X s ω).ofLp i = _; linarith
      have habs_le : |(X t ω - X s ω).ofLp i| ≤
          |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| +
            ∫ u in Set.Ioc s t, |(b u (X u ω) + fK Rpos k u (X u ω)).ofLp i| ∂nnvolume := by
        rw [hsub]; exact (abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)
      refine ((Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le).trans
        (rpow_add_le (abs_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
          hp_pos)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
      have hpt_dr (u : ℝ≥0) (hu : u ∈ Set.Ioc s t) :
          |(b u (X u ω) + fK Rpos k u (X u ω)).ofLp i| ^ p ≤ K_dom * D u ω := by
        have huT : u ≤ T := hu.2.trans ht
        have hch_u := mem_openWeylChamber_iff.mp (hch u huT)
        have hcoord_le : |(b u (X u ω) + fK Rpos k u (X u ω)).ofLp i| ≤
            Cb * (1 + ‖X u ω‖) + ∑ α ∈ Rpos, (kSup T k α * ‖α‖) * |⟪α, X u ω⟫_ℝ| ^ (-1 : ℝ) := by
          have h1' := (PiLp.norm_apply_le (b u (X u ω) +
            fK Rpos k u (X u ω)) i).trans (norm_add_le _ _)
          have h2' : ‖fK Rpos k u (X u ω)‖ ≤
              ∑ α ∈ Rpos, (kSup T k α * ‖α‖) * |⟪α, X u ω⟫_ℝ| ^ (-1 : ℝ) := by
            rw [fK_def]; refine (norm_sum_le Rpos _).trans (sum_le_sum fun α hα ↦ ?_)
            have hαp : 0 < ⟪α, X u ω⟫_ℝ := hch_u α hα
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hA.k_pos u huT α hα),
              abs_of_pos hαp, Real.rpow_neg_one, div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (hA.k_le_kSup huT hα) (by positivity)) (norm_nonneg _)).trans_eq (by ring)
          rw [Real.norm_eq_abs] at h1'; linarith [hCb u huT (X u ω)]
        have hsum_nn : 0 ≤ ∑ α ∈ Rpos, (kSup T k α * ‖α‖) * |⟪α, X u ω⟫_ℝ| ^ (-1 : ℝ) :=
          sum_nonneg fun α _ ↦ mul_nonneg (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α))
            (Real.rpow_nonneg (abs_nonneg _) _)
        refine ((Real.rpow_le_rpow (abs_nonneg _) hcoord_le hp_pos.le).trans
          (rpow_add_le (by positivity) hsum_nn hp_pos)).trans ?_
        have hb1 : (Cb * (1 + ‖X u ω‖)) ^ p ≤ 2 ^ p * Cb ^ p * D u ω := by
          rw [Real.mul_rpow hCb_nn (by positivity)]
          have h1p := rpow_add_le zero_le_one (norm_nonneg (X u ω)) hp_pos
          rw [Real.one_rpow] at h1p
          have hleD : 1 + ‖X u ω‖ ^ p ≤ D u ω := by
            dsimp only [D]; linarith [sum_nonneg (s := Rpos)
              fun α _ ↦ Real.rpow_nonneg (abs_nonneg ⟪α, X u ω⟫_ℝ) (-p)]
          exact (mul_le_mul_of_nonneg_left
            (h1p.trans (mul_le_mul_of_nonneg_left hleD (by positivity)))
              (by positivity)).trans_eq (by ring)
        have hf1 : (∑ α ∈ Rpos, (kSup T k α * ‖α‖) * |⟪α, X u ω⟫_ℝ| ^ (-1 : ℝ)) ^ p ≤
            ((Rpos.card : ℝ) ^ p * ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p) * D u ω := by
          refine (rpow_sum_le_card_rpow_sum Rpos
            (f := fun α ↦ (kSup T k α * ‖α‖) * |⟪α, X u ω⟫_ℝ| ^ (-1 : ℝ))
            (fun α _ ↦ mul_nonneg (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α))
              (Real.rpow_nonneg (abs_nonneg _) _)) hp_pos).trans ?_
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_mul]; refine sum_le_sum fun α hα ↦ ?_
          have hks := kSup_nonneg T k α
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), neg_one_mul]
          have hleD : |⟪α, X u ω⟫_ℝ| ^ (-p) ≤ D u ω := by
            have h1' := single_le_sum (s := Rpos) (f := fun β ↦ |⟪β, X u ω⟫_ℝ| ^ (-p))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
            dsimp only [D]; linarith [Real.rpow_nonneg (norm_nonneg (X u ω)) p]
          exact mul_le_mul_of_nonneg_left hleD (by positivity)
        exact (mul_le_mul_of_nonneg_left (add_le_add hb1 hf1) (by positivity)).trans_eq
          (by dsimp only [K_dom]; ring)
      have hInt_p : IntegrableOn (fun u ↦ |(b u (X u ω) + fK Rpos k u (X u ω)).ofLp i| ^ p)
          (Set.Ioc s t) nnvolume :=
        (hDint.const_mul K_dom).mono'
          ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
            hI_st.aestronglyMeasurable.norm)
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt_dr u hu)
      exact (rpow_setIntegral_Ioc_sub_le hst hp (fun _ ↦ abs_nonneg _) hInt_p).trans
        (mul_le_mul_of_nonneg_left ((setIntegral_mono_on hInt_p (hDint.const_mul K_dom)
          measurableSet_Ioc hpt_dr).trans_eq (integral_const_mul _ _))
          (Real.rpow_nonneg hts_nn _))
    have hX_int : Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ p) P := hDom_int.mono'
      ((((((hX_sde.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub
        ((hX_sde.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).measurable).norm
        ).pow_const p).aestronglyMeasurable)
      (hpw.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hω)
    refine ⟨hX_int, (integral_mono_ae hX_int hDom_int hpw).trans ?_⟩
    dsimp only [Dom]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    have hts_pow : ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (K_dom * (((t : ℝ) - (s : ℝ)) * C_D)) ≤
        (T : ℝ) ^ (p / 2) * (K_dom * C_D) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
      rcases hts_nn.eq_or_lt with h0 | hpos_ts
      · rw [← h0, zero_mul, mul_zero, mul_zero, Real.zero_rpow (by positivity), mul_zero]
      · have hle_T : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
          have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht; linarith [NNReal.coe_nonneg s]
        calc ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (K_dom * (((t : ℝ) - (s : ℝ)) * C_D))
            = (((t : ℝ) - (s : ℝ)) ^ (p - 1) * ((t : ℝ) - (s : ℝ)) ^ (1 : ℝ)) * (K_dom * C_D) := by
              rw [Real.rpow_one]; ring
          _ = ((t : ℝ) - (s : ℝ)) ^ (p / 2) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) * (K_dom * C_D) := by
              rw [← Real.rpow_add hpos_ts, ← Real.rpow_add hpos_ts,
                show p - 1 + 1 = p / 2 + p / 2 by ring]
          _ ≤ (T : ℝ) ^ (p / 2) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) * (K_dom * C_D) := by
              have := Real.rpow_le_rpow hts_nn hle_T (by positivity : (0 : ℝ) ≤ p / 2); gcongr
          _ = (T : ℝ) ^ (p / 2) * (K_dom * C_D) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by ring
    have hsum_bd : ∑ i : Fin d, ∫ ω, 2 ^ p *
        (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ p +
          ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (K_dom * ∫ u in Set.Ioc s t, D u ω ∂nnvolume)) ∂P ≤
        (d : ℝ) * (2 ^ p * (bdgConst p * Mσ ^ p + (T : ℝ) ^ (p / 2) * (K_dom * C_D))) *
          ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
      refine (sum_le_sum (g := fun _ ↦ 2 ^ p * (bdgConst p * Mσ ^ p +
          (T : ℝ) ^ (p / 2) * (K_dom * C_D)) * ((t : ℝ) - (s : ℝ)) ^ (p / 2)) fun i _ ↦ ?_
        ).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      rw [integral_const_mul, integral_add (hM_bd i).1 ((hID_int.const_mul K_dom).const_mul _),
        integral_const_mul, integral_const_mul]
      have h1 := (hM_bd i).2
      have h2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hID_bd hK_dom_nn)
        (Real.rpow_nonneg hts_nn _)).trans hts_pow
      have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans
      (by dsimp only [C]; nlinarith [Real.rpow_nonneg hts_nn (p / 2)])
  refine ⟨C, hC_pos, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]; exact hle_case s t hst ht
  · have heq : (fun ω ↦ ‖X t ω - X s ω‖ ^ p) = fun ω ↦ ‖X s ω - X t ω‖ ^ p :=
      funext fun ω ↦ by rw [norm_sub_rev]
    rw [heq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact hle_case t s hts hs

end

end Papers.arxiv_2410_10457
