module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06859.KernelVanishing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $L^2$ Convergence of the Continuous-Time Averaging Process

This module builds on `Papers.arxiv_2408_06859.KernelVanishing` to establish $L^2(P)$
convergence of the continuous-time averaging process to the initial mean $m_1$ on infinite
connected bounded-degree graphs:

* `tendsto_integral_sq_avgProcess_sub_mean`: convergence of the second moment
  `𝔼[(η_t(v) - m₁)^2] → 0` as `t → ∞` (Theorem 1.1).
* `tendsto_eLpNorm_avgProcess_sub_mean`, `tendsto_eLpNorm_avgProcess_constWeight_sub_mean`:
  convergence in `eLpNorm · 2 P` seminorm form for general time-varying weights in `[μ₀, 1 - μ₀]`
  and constant weights `μc ∈ (0, 1/2]` (Theorem 1.1).

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Theorem 1.1 (`\label{avgthm}`,
  lines 166–170) and its proof in Section 3 (`\label{avg}`, lines 377–384).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section L2Convergence

private theorem clockSigmaAlg_le_comap_clocks {V Ω : Type*} [m₀ : MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (t : ℝ) :
    clockSigmaAlg G N t ≤ MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance := by
  have hle : MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance ≤ m₀ :=
    Measurable.comap_le (measurable_pi_iff.mpr fun e ↦ (hN.isPoissonRandomMeasure e).measurable)
  have hid_mN :
      @Measurable Ω (G.edgeSet → Measure ℝ)
        (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance) _ (fun ω e ↦ N e ω) :=
    (@measurable_iff_comap_le _ _ (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance) _).mpr
      le_rfl
  have hNe_mN : ∀ e : G.edgeSet,
      @Measurable Ω (Measure ℝ)
        (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance) _ (N e) := fun e ↦
    (measurable_pi_apply e).comp hid_mN
  have hN_mN :
      @IsEdgePoissonClocks V Ω (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)
        G r (P.trim hle) N := by
    refine ⟨fun e ↦ ?_, ?_⟩
    · rw [@TauCeti.Probability.isPoissonRandomMeasure_iff Ω ℝ
        (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)]
      have hc := (@TauCeti.Probability.isPoissonRandomMeasure_iff Ω ℝ m₀ _
        P (N e) (edgeIntensity r)).mp (hN.isPoissonRandomMeasure e)
      refine ⟨hNe_mN e, ?_, ?_⟩
      · intro n A hA hd
        obtain ⟨hind_Ω, hlaw_Ω⟩ := hc.2.1 n A hA hd
        have hAi_mN : ∀ i : Fin n,
            @Measurable Ω ℝ≥0∞ (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance) _
              (fun ω ↦ N e ω (A i)) := fun i ↦
          (Measure.measurable_coe (hA i).1).comp (hNe_mN e)
        have hAi_Ω : ∀ i : Fin n,
            @Measurable Ω ℝ≥0∞ m₀ _ (fun ω ↦ N e ω (A i)) := fun i ↦
          (Measure.measurable_coe (hA i).1).comp (hN.isPoissonRandomMeasure e).measurable
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [@iIndepFun_iff_measure_inter_preimage_eq_mul Ω
            (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)]
          intro S sets hsets
          have hinter_mN :
              @MeasurableSet Ω (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)
                (⋂ i ∈ S, (fun ω ↦ N e ω (A i)) ⁻¹' sets i) := by
            let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance
            exact Finset.measurableSet_biInter S fun i hi ↦ hAi_mN i (hsets i hi)
          rw [trim_measurableSet_eq hle hinter_mN,
            (@iIndepFun_iff_measure_inter_preimage_eq_mul Ω m₀).mp hind_Ω S hsets]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [trim_measurableSet_eq hle (hAi_mN i (hsets i hi))]
        · refine ⟨(hAi_mN i).aemeasurable, ?_⟩
          ext s hs
          rw [Measure.map_apply (hAi_mN i) hs,
            trim_measurableSet_eq hle (hAi_mN i hs),
            ← Measure.map_apply (hAi_Ω i) hs, (hlaw_Ω i).map_eq]
      · intro A hA hΛ
        have hae_Ω := hc.2.2 A hA hΛ
        have hset_mN :
            @MeasurableSet Ω (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)
              {ω | N e ω A ≠ ∞} := by
          let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance
          exact ((Measure.measurable_coe hA).comp (hNe_mN e)) (measurableSet_singleton ∞).compl
        rw [ae_iff, trim_measurableSet_eq hle hset_mN]
        exact ae_iff.mp hae_Ω
    · rw [@iIndepFun_iff_measure_inter_preimage_eq_mul Ω
        (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)]
      intro S sets hsets
      have hinter_mN :
          @MeasurableSet Ω (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)
            (⋂ e ∈ S, N e ⁻¹' sets e) := by
        let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance
        exact Finset.measurableSet_biInter S fun e he ↦ hNe_mN e (hsets e he)
      rw [trim_measurableSet_eq hle hinter_mN,
        (@iIndepFun_iff_measure_inter_preimage_eq_mul Ω m₀).mp hN.iIndepFun S hsets]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [trim_measurableSet_eq hle (hNe_mN e (hsets e he))]
  exact @clockSigmaAlg_le V Ω (MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance)
    G r (P.trim hle) N hN_mN t

private theorem indepFun_clockMeasurable_pair {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {t : ℝ} {η₀ : V → Ω → ℝ}
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    {X : Ω → ℝ} (hX : Measurable[clockSigmaAlg G N t] X) (u w : V) :
    ProbabilityTheory.IndepFun X (fun ω ↦ η₀ u ω * η₀ w ω) P := by
  have hX_comap : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance :=
    (Measurable.comap_le hX).trans (clockSigmaAlg_le_comap_clocks hN t)
  have huw_comap : MeasurableSpace.comap (fun ω ↦ η₀ u ω * η₀ w ω) inferInstance ≤
      MeasurableSpace.comap (fun ω z ↦ η₀ z ω) inferInstance := by
    have hcomp : (fun ω ↦ η₀ u ω * η₀ w ω) =
        (fun f : V → ℝ ↦ f u * f w) ∘ (fun ω z ↦ η₀ z ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_apply u).mul (measurable_pi_apply w)).comap_le
  exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep hX_comap) huw_comap).symm

private theorem weighted_finset_sum_sq_le {V : Type*} (S : Finset V) (w x : V → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    (∑ u ∈ S, w u * x u) ^ 2 ≤ (∑ u ∈ S, w u) * (∑ u ∈ S, w u * x u ^ 2) := by
  have h1 : ∑ u ∈ S, w u * x u = ∑ u ∈ S, Real.sqrt (w u) * (Real.sqrt (w u) * x u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw u hu)]
  have h2 : ∑ u ∈ S, Real.sqrt (w u) ^ 2 = ∑ u ∈ S, w u :=
    Finset.sum_congr rfl fun u hu ↦ Real.sq_sqrt (hw u hu)
  have h3 : ∑ u ∈ S, (Real.sqrt (w u) * x u) ^ 2 = ∑ u ∈ S, w u * x u ^ 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw u hu)]
  rw [h1, ← h2, ← h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq S (fun u ↦ Real.sqrt (w u)) (fun u ↦ Real.sqrt (w u) * x u)

private theorem integrable_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_eq s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem integral_sq_avgProcess_zero_mean_le {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u))
    (hη₀_memLp : ∀ u, MemLp (η₀ u) 2 P)
    (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = 0)
    (hη₀_indep : ProbabilityTheory.iIndepFun η₀ P)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    Integrable
        (fun ω ↦ (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v) ^ 2) P ∧
      ∫ ω, (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v) ^ 2 ∂P ≤
        (∫ ω, (η₀ v ω) ^ 2 ∂P) *
          ∫ ω, maxRecipientKernel G d r μ (fun e ↦ N e ω) t v ∂P := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  let K : V → Ω → ℝ := fun u ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v
  let Y : Ω → ℝ := fun ω ↦ maxRecipientKernel G d r μ (fun e ↦ N e ω) t v
  let Z : Ω → ℝ := fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v
  let m₂ : ℝ := ∫ ω, (η₀ v ω) ^ 2 ∂P
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hK_meas_clk : ∀ u : V, Measurable[clockSigmaAlg G N t] (K u) := fun u ↦
    measurable_sadKernel hG r t μ hμ_meas N u v
  have hK_meas : ∀ u : V, Measurable (K u) := fun u ↦
    (hK_meas_clk u).mono (clockSigmaAlg_le hN t) le_rfl
  have hK_int : ∀ u : V, Integrable (K u) P := fun u ↦ by
    refine ⟨(hK_meas u).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
    rw [Real.norm_of_nonneg (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)]
    exact sadKernel_le_one_of_Icc_one hgood hr hμ01 t u v
  have hη₀_sq_int : ∀ u : V, Integrable (fun ω ↦ (η₀ u ω) ^ 2) P := fun u ↦
    (hη₀_memLp u).integrable_sq
  have hη₀_sq_mean : ∀ u : V, ∫ ω, (η₀ u ω) ^ 2 ∂P = m₂ := fun u ↦
    ((hident u v).comp (measurable_id.pow_const 2)).integral_eq
  have hsumm_K : Summable (fun u : V ↦ ∫ ω, K u ω ∂P) ∧
      ∑' u : V, ∫ ω, K u ω ∂P = 1 := by
    have hlint : ∑' u : V, ∫⁻ ω, ENNReal.ofReal (K u ω) ∂P = 1 := by
      rw [← lintegral_tsum fun u ↦ (hK_meas u).ennreal_ofReal.aemeasurable]
      have hae : (fun ω ↦ ∑' u : V, ENNReal.ofReal (K u ω)) =ᵐ[P] fun _ ↦ (1 : ℝ≥0∞) := by
        filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
        let B := (finite_support_sadKernel_left_of_isPathwiseGood hgood hr μ t v).toFinset
        have hsupp : ∀ u ∉ B, K u ω = 0 := by
          intro u hu
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
          exact le_antisymm hu (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
        have hsumm : Summable (fun u : V ↦ K u ω) :=
          summable_of_ne_finset_zero (s := B) hsupp
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun u ↦ sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v) hsumm,
          tsum_sadKernel_left_eq_one_of_isPathwiseGood hgood hr μ t v, ENNReal.ofReal_one]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
    have hterm_eq : ∀ u : V,
        ∫⁻ ω, ENNReal.ofReal (K u ω) ∂P = ENNReal.ofReal (∫ ω, K u ω ∂P) := fun u ↦
      (ofReal_integral_eq_lintegral_ofReal (hK_int u) (by
        filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
        exact sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)).symm
    simp_rw [hterm_eq] at hlint
    have hnn : ∀ u : V, 0 ≤ ∫ ω, K u ω ∂P := fun u ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      exact sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v
    have hsumm : Summable (fun u : V ↦ ∫ ω, K u ω ∂P) := by
      refine summable_of_sum_le (c := 1) hnn fun s ↦ ?_
      rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
        ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hnn u), ENNReal.ofReal_one, ← hlint]
      exact sum_le_tsum s
    refine ⟨hsumm, ?_⟩
    have hofReal1 : ENNReal.ofReal (∑' u : V, ∫ ω, K u ω ∂P) = ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hsumm, hlint, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) zero_le_one).mp hofReal1
  let G_dom : Ω → ℝ := fun ω ↦ ∑' u : V, K u ω * (η₀ u ω) ^ 2
  have hG_dom_int : Integrable G_dom P := by
    have hterm_meas : ∀ u : V, Measurable (fun ω ↦ K u ω * (η₀ u ω) ^ 2) := fun u ↦
      (hK_meas u).mul ((hη₀_meas u).pow_const 2)
    have hterm_int : ∀ u : V, Integrable (fun ω ↦ K u ω * (η₀ u ω) ^ 2) P := fun u ↦
      ((indepFun_clockMeasurable_pair hN hindep (hK_meas_clk u) u u).congr
        (Filter.EventuallyEq.rfl)
        (Filter.Eventually.of_forall fun ω ↦ (sq (η₀ u ω)).symm)).integrable_mul
        (hK_int u) (hη₀_sq_int u)
    have hterm_norm : ∀ u : V,
        ∫ ω, ‖K u ω * (η₀ u ω) ^ 2‖ ∂P = (∫ ω, K u ω ∂P) * m₂ := by
      intro u
      have hae_eq : (fun ω ↦ ‖K u ω * (η₀ u ω) ^ 2‖) =ᵐ[P] fun ω ↦ K u ω * (η₀ u ω) ^ 2 := by
        filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
        exact Real.norm_of_nonneg
          (mul_nonneg (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v) (sq_nonneg _))
      have hind := (indepFun_clockMeasurable_pair hN hindep (hK_meas_clk u) u u).congr
        Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ (sq (η₀ u ω)).symm)
      rw [integral_congr_ae hae_eq, hind.integral_fun_mul_eq_mul_integral
        (hK_meas u).aestronglyMeasurable ((hη₀_meas u).pow_const 2).aestronglyMeasurable,
        hη₀_sq_mean u]
    have hsumm_norm : Summable (fun u : V ↦ ∫ ω, ‖K u ω * (η₀ u ω) ^ 2‖ ∂P) := by
      simp_rw [hterm_norm]; exact hsumm_K.1.mul_right m₂
    refine ⟨AEStronglyMeasurable.tsum fun u ↦ (hterm_meas u).aestronglyMeasurable, ?_⟩
    have hae_le : ∀ᵐ ω ∂P, ‖G_dom ω‖ₑ ≤ ∑' u : V, ‖K u ω * (η₀ u ω) ^ 2‖ₑ := by
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      let B := (finite_support_sadKernel_left_of_isPathwiseGood hgood hr μ t v).toFinset
      have hvan : ∀ u ∉ B, K u ω * (η₀ u ω) ^ 2 = 0 := by
        intro u hu
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
        have h0 : K u ω = 0 :=
          le_antisymm hu (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
        simp [h0]
      dsimp only [G_dom]
      rw [tsum_eq_sum (s := B) hvan]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
    have hle : ∫⁻ ω, ‖G_dom ω‖ₑ ∂P ≤ ∑' u : V, ∫⁻ ω, ‖K u ω * (η₀ u ω) ^ 2‖ₑ ∂P := by
      rw [← lintegral_tsum fun u ↦ (hterm_meas u).eNorm.aemeasurable]
      exact lintegral_mono_ae hae_le
    refine lt_of_le_of_lt hle ?_
    have hterm_enorm : ∀ u : V,
        ∫⁻ ω, ‖K u ω * (η₀ u ω) ^ 2‖ₑ ∂P =
          ENNReal.ofReal (∫ ω, ‖K u ω * (η₀ u ω) ^ 2‖ ∂P) := by
      intro u
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hterm_int u).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    simp_rw [hterm_enorm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_norm]
    exact ENNReal.ofReal_lt_top
  have : Nonempty V := ⟨v⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  let S : ℕ → Finset V := fun n ↦ (Finset.range n).image enum
  let Zn : ℕ → Ω → ℝ := fun n ω ↦ (∑ u ∈ S n, K u ω * η₀ u ω) ^ 2
  have hZn_meas : ∀ n : ℕ, Measurable (Zn n) := fun n ↦
    (Finset.measurable_sum (S n) fun u _ ↦ (hK_meas u).mul (hη₀_meas u)).pow_const 2
  have hae_good : ∀ᵐ ω ∂P,
      IsPathwiseGood G d r (fun e ↦ N e ω) ∧
      (∀ n : ℕ, ‖Zn n ω‖ ≤ G_dom ω) ∧
      Filter.Tendsto (fun n : ℕ ↦ Zn n ω) Filter.atTop (nhds ((Z ω) ^ 2)) := by
    filter_upwards [hN.ae_isPathwiseGood hG hr,
      avgProcess_eq_tsum_sadKernel_ae hG hN hr ht μ v η₀] with ω hgood ⟨_, hZ_eq⟩
    have hK_nn : ∀ u : V, 0 ≤ K u ω := fun u ↦ sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v
    let B := (finite_support_sadKernel_left_of_isPathwiseGood hgood hr μ t v).toFinset
    have hsupp : ∀ u ∉ B, K u ω = 0 := by
      intro u hu
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
      exact le_antisymm hu (hK_nn u)
    have hsum1 : ∑' u : V, K u ω = 1 := tsum_sadKernel_left_eq_one_of_isPathwiseGood hgood hr μ t v
    have hbound_n : ∀ n : ℕ, ‖Zn n ω‖ ≤ G_dom ω := by
      intro n
      have hcs := weighted_finset_sum_sq_le (S n) (fun u ↦ K u ω) (fun u ↦ η₀ u ω)
        (fun u _ ↦ hK_nn u)
      have hsum_le1 : ∑ u ∈ S n, K u ω ≤ 1 := by
        rw [← hsum1]
        exact Summable.sum_le_tsum (S n) (fun u _ ↦ hK_nn u)
          (summable_of_ne_finset_zero (s := B) hsupp)
      have hsum_sq_le : ∑ u ∈ S n, K u ω * (η₀ u ω) ^ 2 ≤ G_dom ω := by
        dsimp only [G_dom]
        refine Summable.sum_le_tsum (S n)
          (fun u _ ↦ mul_nonneg (hK_nn u) (sq_nonneg _)) ?_
        refine summable_of_ne_finset_zero (s := B) fun u hu ↦ ?_
        rw [hsupp u hu, zero_mul]
      have hZn_nn : 0 ≤ Zn n ω := sq_nonneg _
      rw [Real.norm_of_nonneg hZn_nn]
      calc Zn n ω
          ≤ (∑ u ∈ S n, K u ω) * (∑ u ∈ S n, K u ω * (η₀ u ω) ^ 2) := hcs
        _ ≤ 1 * G_dom ω :=
            mul_le_mul hsum_le1 hsum_sq_le (Finset.sum_nonneg fun u _ ↦
              mul_nonneg (hK_nn u) (sq_nonneg _)) zero_le_one
        _ = G_dom ω := one_mul _
    have htend : Filter.Tendsto (fun n : ℕ ↦ Zn n ω) Filter.atTop (nhds ((Z ω) ^ 2)) := by
      have hex_N : ∃ N₀ : ℕ, B ⊆ S N₀ := by
        have hex_idx : ∀ u ∈ B, ∃ k : ℕ, enum k = u := fun u _ ↦ henum u
        choose idx hidx using hex_idx
        refine ⟨(B.attach.image fun u ↦ idx u.1 u.2).sup id + 1, fun u hu ↦ ?_⟩
        rw [Finset.mem_image]
        refine ⟨idx u hu, Finset.mem_range.mpr ?_, hidx u hu⟩
        have hle : idx u hu ≤ (B.attach.image fun x ↦ idx x.1 x.2).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_attach B ⟨u, hu⟩))
        omega
      obtain ⟨N₀, hBN₀⟩ := hex_N
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hBn : B ⊆ S n := hBN₀.trans (Finset.image_subset_image (Finset.range_mono hn))
      have heq_sum : ∑ u ∈ S n, K u ω * η₀ u ω = ∑' u : V, K u ω * η₀ u ω :=
        (tsum_eq_sum (s := S n) fun u hu ↦ by
          rw [hsupp u fun huB ↦ hu (hBn huB), zero_mul]).symm
      dsimp only [Zn, Z]
      rw [heq_sum, ← hZ_eq]
    exact ⟨hgood, hbound_n, htend⟩
  have hZ_sq_aem : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ 2) P :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n ↦ (hZn_meas n).aestronglyMeasurable)
      (by filter_upwards [hae_good] with ω ⟨_, _, htend⟩; exact htend)
  have hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) P :=
    hG_dom_int.mono' hZ_sq_aem
      (by
        filter_upwards [hae_good] with ω ⟨_, hbound_n, htend⟩
        have hnorm_lim : Filter.Tendsto (fun n : ℕ ↦ ‖Zn n ω‖) Filter.atTop (nhds ‖(Z ω) ^ 2‖) :=
          htend.norm
        exact le_of_tendsto' hnorm_lim hbound_n)
  have hZn_int_eq : ∀ n : ℕ, ∫ ω, Zn n ω ∂P = ∑ u ∈ S n, (∫ ω, (K u ω) ^ 2 ∂P) * m₂ := by
    intro n
    have hexp : ∀ ω, Zn n ω =
        ∑ u ∈ S n, ∑ w ∈ S n, (K u ω * K w ω) * (η₀ u ω * η₀ w ω) := by
      intro ω
      dsimp only [Zn]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hterm_int : ∀ (u w : V),
        Integrable (fun ω ↦ (K u ω * K w ω) * (η₀ u ω * η₀ w ω)) P := by
      intro u w
      have hKK_int : Integrable (fun ω ↦ K u ω * K w ω) P := by
        refine ⟨((hK_meas u).mul (hK_meas w)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) ?_⟩
        filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
        have h0 : 0 ≤ K u ω * K w ω := mul_nonneg
          (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
          (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t w v)
        have h1 : K u ω * K w ω ≤ 1 * 1 := mul_le_mul
          (sadKernel_le_one_of_Icc_one hgood hr hμ01 t u v)
          (sadKernel_le_one_of_Icc_one hgood hr hμ01 t w v)
          (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t w v) zero_le_one
        rw [Real.norm_of_nonneg h0]
        linarith
      exact (indepFun_clockMeasurable_pair hN hindep
        ((hK_meas_clk u).mul (hK_meas_clk w)) u w).integrable_mul
        hKK_int ((hη₀_memLp u).integrable_mul (hη₀_memLp w))
    simp_rw [hexp]
    rw [integral_finset_sum_eq (S n) fun u _ ↦
      integrable_finset_sum_eq (S n) fun w _ ↦ hterm_int u w]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finset_sum_eq (S n) fun w _ ↦ hterm_int u w, Finset.sum_eq_single u]
    · have hmul := (indepFun_clockMeasurable_pair hN hindep
        ((hK_meas_clk u).mul (hK_meas_clk u)) u u).integral_fun_mul_eq_mul_integral
        ((hK_meas u).mul (hK_meas u)).aestronglyMeasurable
        ((hη₀_meas u).mul (hη₀_meas u)).aestronglyMeasurable
      simp only [Pi.mul_apply] at hmul
      rw [hmul]
      have hsq1 : (fun ω ↦ K u ω * K u ω) = fun ω ↦ (K u ω) ^ 2 := by ext ω; rw [sq]
      have hsq2 : (fun ω ↦ η₀ u ω * η₀ u ω) = fun ω ↦ (η₀ u ω) ^ 2 := by ext ω; rw [sq]
      rw [hsq1, hsq2, hη₀_sq_mean u]
    · intro w _ hwu
      have hmul := (indepFun_clockMeasurable_pair hN hindep
        ((hK_meas_clk u).mul (hK_meas_clk w)) u w).integral_fun_mul_eq_mul_integral
        ((hK_meas u).mul (hK_meas w)).aestronglyMeasurable
        ((hη₀_meas u).mul (hη₀_meas w)).aestronglyMeasurable
      simp only [Pi.mul_apply] at hmul
      rw [hmul,
        (hη₀_indep.indepFun hwu.symm).integral_fun_mul_eq_mul_integral
          (hη₀_meas u).aestronglyMeasurable (hη₀_meas w).aestronglyMeasurable,
        hη₀_mean u, zero_mul, mul_zero]
    · intro hu_not; exact False.elim (hu_not ‹_›)
  have hY_meas : Measurable Y := by
    have hfin_range : ∀ ω,
        sSup (Set.range fun u : V ↦ K u ω) = ⨆ u : V, K u ω := fun _ ↦ rfl
    have heq : Y = fun ω ↦ ⨆ u : V, K u ω := by
      ext ω; exact hfin_range ω
    rw [heq]
    exact Measurable.iSup hK_meas
  have hY_int : Integrable Y P := by
    refine ⟨hY_meas.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
    rw [Real.norm_of_nonneg (maxRecipientKernel_nonneg_of_Icc_one hgood hr hμ01 t v)]
    exact maxRecipientKernel_le_one_of_Icc_one hgood hr hμ01 t v
  have hZn_le_Y : ∀ n : ℕ, ∫ ω, Zn n ω ∂P ≤ m₂ * ∫ ω, Y ω ∂P := by
    intro n
    rw [hZn_int_eq n]
    have hK_sq_int : ∀ u : V, Integrable (fun ω ↦ (K u ω) ^ 2) P := fun u ↦ by
      refine ⟨((hK_meas u).pow_const 2).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) ?_⟩
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      have h0 : 0 ≤ (K u ω) ^ 2 := sq_nonneg _
      have h1 : (K u ω) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀
        (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
        (sadKernel_le_one_of_Icc_one hgood hr hμ01 t u v) 2
      rw [Real.norm_of_nonneg h0]
      linarith
    have hYK_int : ∀ u : V, Integrable (fun ω ↦ Y ω * K u ω) P := fun u ↦ by
      refine ⟨(hY_meas.mul (hK_meas u)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) ?_⟩
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      have h0 : 0 ≤ Y ω * K u ω := mul_nonneg
        (maxRecipientKernel_nonneg_of_Icc_one hgood hr hμ01 t v)
        (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
      have h1 : Y ω * K u ω ≤ 1 * 1 := mul_le_mul
        (maxRecipientKernel_le_one_of_Icc_one hgood hr hμ01 t v)
        (sadKernel_le_one_of_Icc_one hgood hr hμ01 t u v)
        (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v) zero_le_one
      rw [Real.norm_of_nonneg h0]
      linarith
    have hstep1 : ∑ u ∈ S n, (∫ ω, (K u ω) ^ 2 ∂P) * m₂ ≤
        m₂ * ∑ u ∈ S n, ∫ ω, Y ω * K u ω ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [mul_comm m₂]
      refine mul_le_mul_of_nonneg_right (integral_mono_ae (hK_sq_int u) (hYK_int u) ?_) hm₂_nn
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      rw [sq, mul_comm (K u ω)]
      exact mul_le_mul_of_nonneg_right
        (sadKernel_le_maxRecipientKernel_of_Icc_one hgood hr hμ01 t u v)
        (sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v)
    have hstep2 : ∑ u ∈ S n, ∫ ω, Y ω * K u ω ∂P ≤ ∫ ω, Y ω ∂P := by
      rw [← integral_finset_sum_eq (S n) fun u _ ↦ hYK_int u]
      refine integral_mono_ae
        (integrable_finset_sum_eq (S n) fun u _ ↦ hYK_int u) hY_int ?_
      filter_upwards [hN.ae_isPathwiseGood hG hr] with ω hgood
      have hK_nn : ∀ u : V, 0 ≤ K u ω := fun u ↦ sadKernel_nonneg_of_Icc_one hgood hr hμ01 t u v
      let B := (finite_support_sadKernel_left_of_isPathwiseGood hgood hr μ t v).toFinset
      have hsupp : ∀ u ∉ B, K u ω = 0 := by
        intro u hu
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
        exact le_antisymm hu (hK_nn u)
      have hsum_le1 : ∑ u ∈ S n, K u ω ≤ 1 := by
        rw [← tsum_sadKernel_left_eq_one_of_isPathwiseGood hgood hr μ t v]
        exact Summable.sum_le_tsum (S n) (fun u _ ↦ hK_nn u)
          (summable_of_ne_finset_zero (s := B) hsupp)
      calc ∑ u ∈ S n, Y ω * K u ω
          = Y ω * ∑ u ∈ S n, K u ω := (Finset.mul_sum _ _ _).symm
        _ ≤ Y ω * 1 := mul_le_mul_of_nonneg_left hsum_le1
            (maxRecipientKernel_nonneg_of_Icc_one hgood hr hμ01 t v)
        _ = Y ω := mul_one _
    calc ∑ u ∈ S n, (∫ ω, (K u ω) ^ 2 ∂P) * m₂
        ≤ m₂ * ∑ u ∈ S n, ∫ ω, Y ω * K u ω ∂P := hstep1
      _ ≤ m₂ * ∫ ω, Y ω ∂P := mul_le_mul_of_nonneg_left hstep2 hm₂_nn
  have htend_int : Filter.Tendsto (fun n : ℕ ↦ ∫ ω, Zn n ω ∂P) Filter.atTop
      (nhds (∫ ω, (Z ω) ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence G_dom
      (fun n ↦ (hZn_meas n).aestronglyMeasurable) hG_dom_int
      (fun n ↦ by filter_upwards [hae_good] with ω ⟨_, hbound_n, _⟩; exact hbound_n n)
      (by filter_upwards [hae_good] with ω ⟨_, _, htend⟩; exact htend)
  refine ⟨hZ_sq_int, ?_⟩
  exact le_of_tendsto_of_tendsto htend_int tendsto_const_nhds
    (Filter.Eventually.of_forall hZn_le_Y)

/-- $L^2$ convergence in second-moment form (Theorem 1.1): on an infinite
connected bounded-degree graph `G` with i.i.d. finite-second-moment initial opinions of mean `m₁`
independent of the edge Poisson clocks, `𝔼[(η_t(v) - m₁)^2] → 0` as `t → ∞` for every `v ∈ V`. -/
theorem tendsto_integral_sq_avgProcess_sub_mean {V Ω : Type*} [MeasurableSpace Ω] [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u))
    (hη₀_memLp : ∀ u, MemLp (η₀ u) 2 P)
    {m₁ : ℝ} (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = m₁)
    (hη₀_indep : ProbabilityTheory.iIndepFun η₀ P)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
  have hμ_half : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2) := fun e s ↦
    ⟨le_trans hμ₀_pos.le (hμ e s).1, (hμ e s).2⟩
  have hμ_unit : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ_half e s).1, (hμ_half e s).2.trans (by norm_num)⟩
  let η₀' : V → Ω → ℝ := fun u ω ↦ η₀ u ω - m₁
  have hη₀'_meas : ∀ u, Measurable (η₀' u) := fun u ↦ (hη₀_meas u).sub measurable_const
  have hη₀'_memLp : ∀ u, MemLp (η₀' u) 2 P := fun u ↦ (hη₀_memLp u).sub (memLp_const m₁)
  have hη₀'_mean : ∀ u, ∫ ω, η₀' u ω ∂P = 0 := by
    intro u
    rw [integral_sub ((hη₀_memLp u).integrable one_le_two) (integrable_const m₁),
      hη₀_mean u, integral_const, probReal_univ, one_smul, sub_self]
  have hη₀'_indep : ProbabilityTheory.iIndepFun η₀' P :=
    hη₀_indep.comp (fun _ x ↦ x - m₁) fun _ ↦ measurable_id.sub measurable_const
  have hindep' : ProbabilityTheory.IndepFun (fun ω w ↦ η₀' w ω) (fun ω e ↦ N e ω) P :=
    hindep.comp
      (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply w).sub measurable_const) measurable_id
  have hident' : ∀ u w, ProbabilityTheory.IdentDistrib (η₀' u) (η₀' w) P P := fun u w ↦
    (hident u w).comp (measurable_id.sub measurable_const)
  let m₂ : ℝ := ∫ ω, (η₀' v ω) ^ 2 ∂P
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  let Y : ℝ → Ω → ℝ := fun t ω ↦ maxRecipientKernel G d r μ (fun e ↦ N e ω) t v
  have hY_meas : ∀ t : ℝ, Measurable (Y t) := fun t ↦
    Measurable.iSup fun u ↦
      (measurable_sadKernel hG r t μ hμ_meas N u v).mono (clockSigmaAlg_le hN t) le_rfl
  have hY_int : ∀ t : ℝ, Integrable (Y t) P := fun t ↦ by
    refine ⟨(hY_meas t).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [hN.ae_isPathwiseGood hG hr.le] with ω hgood
    rw [Real.norm_of_nonneg (maxRecipientKernel_nonneg_of_Icc_one hgood hr.le hμ_unit t v)]
    exact maxRecipientKernel_le_one_of_Icc_one hgood hr.le hμ_unit t v
  have hY_int_tendsto : Filter.Tendsto (fun t : ℝ ↦ ∫ ω, Y t ω ∂P) Filter.atTop (nhds 0) := by
    refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
    have h0 : (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hY_meas (u n)).aestronglyMeasurable) (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      filter_upwards [hN.ae_isPathwiseGood hG hr.le] with ω hgood
      rw [Real.norm_of_nonneg (maxRecipientKernel_nonneg_of_Icc_one hgood hr.le hμ_unit (u n) v)]
      exact maxRecipientKernel_le_one_of_Icc_one hgood hr.le hμ_unit (u n) v
    · filter_upwards [tendsto_maxRecipientKernel_zero_ae hconn hG hr hN hμ₀_pos hμ₀_half hμ]
        with ω hrec
      exact (hrec v).comp hu
  have hmul_tendsto : Filter.Tendsto (fun t : ℝ ↦ m₂ * ∫ ω, Y t ω ∂P) Filter.atTop (nhds 0) := by
    simpa using hY_int_tendsto.const_mul m₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tendsto
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  rw [Filter.eventually_atTop]
  refine ⟨0, fun t ht ↦ ?_⟩
  have hae_shift :
      (fun ω ↦ (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2) =ᵐ[P]
        fun ω ↦ (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀' u ω) v) ^ 2 := by
    filter_upwards [hN.ae_isPathwiseGood hG hr.le] with ω hgood
    rw [← avgProcess_sub_const_of_isPathwiseGood hgood hr.le ht μ (fun u ↦ η₀ u ω) m₁ v]
  rw [integral_congr_ae hae_shift]
  exact (integral_sq_avgProcess_zero_mean_le hG hN hr.le ht hμ_meas hμ_half
    hη₀'_meas hη₀'_memLp hη₀'_mean hη₀'_indep hindep' hident' v).2

/-- $L^2$ convergence in `eLpNorm · 2 P` seminorm form (Theorem 1.1). -/
theorem tendsto_eLpNorm_avgProcess_sub_mean {V Ω : Type*} [MeasurableSpace Ω] [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u))
    (hη₀_memLp : ∀ u, MemLp (η₀ u) 2 P)
    {m₁ : ℝ} (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = m₁)
    (hη₀_indep : ProbabilityTheory.iIndepFun η₀ P)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    Filter.Tendsto
      (fun t : ℝ ↦
        eLpNorm (fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) 2 P)
      Filter.atTop (nhds 0) := by
  classical
  have hsq_tendsto := tendsto_integral_sq_avgProcess_sub_mean hconn hG hr hN hμ_meas
    hμ₀_pos hμ₀_half hμ hη₀_meas hη₀_memLp hη₀_mean hη₀_indep hindep hident v
  have hrpow_tendsto :
      Filter.Tendsto
        (fun t : ℝ ↦
          ENNReal.ofReal
            ((∫ ω, (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2 ∂P) ^
              (1 / (2 : ℝ))))
        Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal ((0 : ℝ) ^ (1 / (2 : ℝ))) := by simp
    rw [h0]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hsq_tendsto)
  refine hrpow_tendsto.congr fun t ↦ ?_
  have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
  have haesm_sub :
      AEStronglyMeasurable
        (fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) P := by
    rcases le_or_gt t 0 with ht | ht
    · have heq :
          (fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) =
            fun ω ↦ η₀ v ω - m₁ := by
        ext ω; simp [avgProcess_of_nonpos G d r μ _ ht]
      rw [heq]
      exact ((hη₀_meas v).sub measurable_const).aestronglyMeasurable
    · have : Nonempty V := ⟨v⟩
      obtain ⟨enum, henum⟩ := exists_surjective_nat V
      let S : ℕ → Finset V := fun n ↦ (Finset.range n).image enum
      let Yn : ℕ → Ω → ℝ := fun n ω ↦
        (∑ u ∈ S n, sadKernel G d r μ (fun e ↦ N e ω) t u v * η₀ u ω) - m₁
      have hYn_meas : ∀ n : ℕ, Measurable (Yn n) := fun n ↦
        (Finset.measurable_sum (S n) fun u _ ↦
          ((measurable_sadKernel hG r t μ hμ_meas N u v).mono
            (clockSigmaAlg_le hN t) le_rfl).mul (hη₀_meas u)).sub measurable_const
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n ↦ (hYn_meas n).aestronglyMeasurable) ?_
      filter_upwards [hN.ae_isPathwiseGood hG hr.le,
        avgProcess_eq_tsum_sadKernel_ae hG hN hr.le ht.le μ v η₀] with ω hgood ⟨_, hZ_eq⟩
      let B := (finite_support_sadKernel_left_of_isPathwiseGood hgood hr.le μ t v).toFinset
      have hsupp : ∀ u ∉ B, sadKernel G d r μ (fun e ↦ N e ω) t u v = 0 := by
        intro u hu
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
        exact le_antisymm hu
          (sadKernel_nonneg_of_Icc_one hgood hr.le
            (fun e s ↦ ⟨le_trans hμ₀_pos.le (hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u v)
      have hex_N : ∃ N₀ : ℕ, B ⊆ S N₀ := by
        have hex_idx : ∀ u ∈ B, ∃ k : ℕ, enum k = u := fun u _ ↦ henum u
        choose idx hidx using hex_idx
        refine ⟨(B.attach.image fun u ↦ idx u.1 u.2).sup id + 1, fun u hu ↦ ?_⟩
        rw [Finset.mem_image]
        refine ⟨idx u hu, Finset.mem_range.mpr ?_, hidx u hu⟩
        have hle : idx u hu ≤ (B.attach.image fun x ↦ idx x.1 x.2).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_attach B ⟨u, hu⟩))
        omega
      obtain ⟨N₀, hBN₀⟩ := hex_N
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hBn : B ⊆ S n := hBN₀.trans (Finset.image_subset_image (Finset.range_mono hn))
      have heq_sum :
          ∑ u ∈ S n, sadKernel G d r μ (fun e ↦ N e ω) t u v * η₀ u ω =
            ∑' u : V, sadKernel G d r μ (fun e ↦ N e ω) t u v * η₀ u ω :=
        (tsum_eq_sum (s := S n) fun u hu ↦ by
          rw [hsupp u fun huB ↦ hu (hBn huB), zero_mul]).symm
      dsimp only [Yn]
      rw [heq_sum, ← hZ_eq]
  have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne h2_top haesm_sub]
  have htoReal : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := rfl
  rw [htoReal]
  have hlin_eq :
      ∫⁻ ω, ‖avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁‖ₑ ^ (2 : ℝ) ∂P =
        ENNReal.ofReal
          (∫ ω, (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2 ∂P) := by
    have hpt :
        (fun ω ↦ ‖avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁‖ₑ ^ (2 : ℝ)) =
          fun ω ↦ ENNReal.ofReal
            ((avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2) := by
      ext ω
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
        Real.norm_eq_abs, sq_abs]
    rw [hpt]
    have hint_sq :
        Integrable
          (fun ω ↦ (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2) P := by
      have : IsProbabilityMeasure P := hN.isProbabilityMeasure
      have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
      have hμ_half : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2) := fun e s ↦
        ⟨le_trans hμ₀_pos.le (hμ e s).1, (hμ e s).2⟩
      let η₀' : V → Ω → ℝ := fun u ω ↦ η₀ u ω - m₁
      have hη₀'_meas : ∀ u, Measurable (η₀' u) := fun u ↦ (hη₀_meas u).sub measurable_const
      have hη₀'_memLp : ∀ u, MemLp (η₀' u) 2 P := fun u ↦ (hη₀_memLp u).sub (memLp_const m₁)
      have hη₀'_mean : ∀ u, ∫ ω, η₀' u ω ∂P = 0 := fun u ↦ by
        rw [integral_sub ((hη₀_memLp u).integrable one_le_two) (integrable_const m₁),
          hη₀_mean u, integral_const, probReal_univ, one_smul, sub_self]
      have hη₀'_indep : ProbabilityTheory.iIndepFun η₀' P :=
        hη₀_indep.comp (fun _ x ↦ x - m₁) fun _ ↦ measurable_id.sub measurable_const
      have hindep' : ProbabilityTheory.IndepFun (fun ω w ↦ η₀' w ω) (fun ω e ↦ N e ω) P :=
        hindep.comp
          (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply w).sub measurable_const)
          measurable_id
      have hident' : ∀ u w, ProbabilityTheory.IdentDistrib (η₀' u) (η₀' w) P P := fun u w ↦
        (hident u w).comp (measurable_id.sub measurable_const)
      rcases le_or_gt t 0 with ht | ht
      · have heq :
            (fun ω ↦ (avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v - m₁) ^ 2) =
              fun ω ↦ (η₀' v ω) ^ 2 := by
          ext ω; simp [η₀', avgProcess_of_nonpos G d r μ _ ht]
        rw [heq]
        exact (hη₀'_memLp v).integrable_sq
      · refine ((integral_sq_avgProcess_zero_mean_le hG hN hr.le ht.le hμ_meas hμ_half
          hη₀'_meas hη₀'_memLp hη₀'_mean hη₀'_indep hindep' hident' v).1).congr ?_
        filter_upwards [hN.ae_isPathwiseGood hG hr.le] with ω hgood
        rw [avgProcess_sub_const_of_isPathwiseGood hgood hr.le ht.le μ (fun u ↦ η₀ u ω) m₁ v]
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlin_eq, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]

/-- Constant-weight specialization of Theorem 1.1 for `μ e s = μc ∈ (0, 1/2]`. -/
theorem tendsto_eLpNorm_avgProcess_constWeight_sub_mean {V Ω : Type*} [MeasurableSpace Ω]
    [Infinite V] {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μc : ℝ} (hμc : μc ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u))
    (hη₀_memLp : ∀ u, MemLp (η₀ u) 2 P)
    {m₁ : ℝ} (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = m₁)
    (hη₀_indep : ProbabilityTheory.iIndepFun η₀ P)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    Filter.Tendsto
      (fun t : ℝ ↦
        eLpNorm (fun ω ↦ avgProcess G d r (fun _ _ ↦ μc) (fun e ↦ N e ω) t
          (fun u ↦ η₀ u ω) v - m₁) 2 P)
      Filter.atTop (nhds 0) :=
  tendsto_eLpNorm_avgProcess_sub_mean hconn hG hr hN (fun _ ↦ measurable_const)
    hμc.1 hμc.2 (fun _ _ ↦ ⟨le_rfl, hμc.2⟩)
    hη₀_meas hη₀_memLp hη₀_mean hη₀_indep hindep hident v

end L2Convergence

end Papers.arxiv_2408_06859
end
