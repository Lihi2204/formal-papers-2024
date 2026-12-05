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

public import Papers.arxiv_2408_06859.GraphicalProcess
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.IdentDistrib

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of the Average and Finite-Graph Consensus

This module establishes two foundational results for the continuous-time averaging process on
graphs:

* `avgProcess_integrable`, `condExp_avgProcess_ae`, and `integral_avgProcess_eq`: integrability,
  clock-filtration conditional expectation `𝔼[η_t(v) | ℱ_t] = m₁`, and preservation of the mean
  `𝔼[η_t(v)] = m₁` on countable bounded-degree graphs with identically distributed initial
  opinions independent of the Poisson edge clocks (Lemma 2.4).
* `tendsto_avgProcess_finite_of_forall_edge_rings` and `tendsto_avgProcess_finite_ae`: pathwise
  and almost-sure convergence of all vertex values to the sample mean `(1 / |V|) ∑_u η₀(u)` on
  finite connected graphs (Lemma 2.5).

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Lemma 2.4
  (`\label{averagepreserving}`, lines 280–291) and Lemma 2.5 (`\label{finite}`, lines 293–309).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section AveragePreservation

private theorem sadKernel_nonneg {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (u v : V) :
    0 ≤ sadKernel G d r μ M t u v := by
  by_cases ht : t ≤ 0
  · rw [sadKernel_of_nonpos G d r μ M ht u v]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu]
  · push Not at ht
    by_cases hgood : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t
    · rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht hgood Finset.Subset.rfl μ (diracProfile u)]
      refine applyUpdates_nonneg (fun p hp ↦ ?_) (fun w ↦ ?_) v
      · obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
        exact hμ e.val s
      · by_cases hwu : w = u
        · subst hwu; simp
        · simp [hwu]
    · rw [sadKernel_eq_avgProcess_dirac, avgProcess_of_not_good hgood]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]

private theorem sadKernel_le_one {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ 1 := by
  by_cases ht : t ≤ 0
  · rw [sadKernel_of_nonpos G d r μ M ht u v]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu]
  · push Not at ht
    by_cases hgood : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t
    · rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht hgood Finset.Subset.rfl μ (diracProfile u)]
      exact sadProfile_le_one u (fun p hp ↦ by
        obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
        exact hμ e.val s) v
    · rw [sadKernel_eq_avgProcess_dirac, avgProcess_of_not_good hgood]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]

private theorem tsum_sadKernel_eq_one_ae {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (μ : Sym2 V → ℝ → ℝ) (v : V) :
    ∀ᵐ ω ∂P, ∑' u : V, sadKernel G d r μ (fun e ↦ N e ω) t u v = 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [tsum_eq_single v]
    · simp [sadKernel_of_nonpos G d r μ _ le_rfl]
    · intro u huv
      simp [sadKernel_of_nonpos G d r μ _ le_rfl, Ne.symm huv]
  · filter_upwards [hN.ae_isGoodAllSlices hG hr ht] with ω hgood
    let M := fun e ↦ N e ω
    have hgood' := isGoodAllSlices_restrict_Ioc ht hgood
    let S₀ := causalFinsetOfGoodAllSlices hgood' {v}
    let F := incidentEdgeFinset G hG.finite_neighborSet S₀
    let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
    have hF_eq : incidentEdgeFinset G (hgood' 0
        (Finset.mem_range.mpr (sliceCount_pos d r t))).1 S₀ = F := by
      ext e; simp only [F, mem_incidentEdgeFinset]
    obtain ⟨S', hv', hφ_rev_supp, hφ_rev_zero⟩ := exists_finset_support_sadProfile v φ.reverse
    have hsad_eq : ∀ u : V, sadKernel G d r μ M t u v = sadProfile v φ.reverse u := by
      intro u
      rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht_pos hgood' Finset.Subset.rfl μ
          (diracProfile u), hF_eq, ← sadProfile_def, ← sadProfile_reverse_eq]
    rw [tsum_eq_sum (s := S') (fun u hu ↦ by rw [hsad_eq u, hφ_rev_zero u hu])]
    calc ∑ u ∈ S', sadKernel G d r μ M t u v
        = ∑ u ∈ S', sadProfile v φ.reverse u := Finset.sum_congr rfl fun u _ ↦ hsad_eq u
      _ = 1 := sum_sadProfile_eq_one hv' hφ_rev_supp

private theorem integrable_sadKernel {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) (r t : ℝ)
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (u v : V) :
    Integrable (fun ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  have hm : Measurable (fun ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v) :=
    (measurable_sadKernel hG r t μ hμ_meas N u v).mono (clockSigmaAlg_le hN t) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sadKernel_nonneg G d r hμ01 _ t u v)]
  exact sadKernel_le_one G d r hμ01 _ t u v

private theorem summable_integral_sadKernel {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (v : V) :
    Summable (fun u : V ↦ ∫ ω, sadKernel G d r μ (fun e ↦ N e ω) t u v ∂P) ∧
      ∑' u : V, ∫ ω, sadKernel G d r μ (fun e ↦ N e ω) t u v ∂P = 1 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  let K : V → Ω → ℝ := fun u ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v
  have hK_meas : ∀ u : V, Measurable (K u) := fun u ↦
    (measurable_sadKernel hG r t μ hμ_meas N u v).mono (clockSigmaAlg_le hN t) le_rfl
  have hK_int : ∀ u : V, Integrable (K u) P := fun u ↦
    integrable_sadKernel hG r t hN hμ_meas hμ u v
  have hlint : ∑' u : V, ∫⁻ ω, ENNReal.ofReal (K u ω) ∂P = 1 := by
    rw [← lintegral_tsum (fun u ↦ (hK_meas u).ennreal_ofReal.aemeasurable)]
    have hae : (fun ω ↦ ∑' u : V, ENNReal.ofReal (K u ω)) =ᵐ[P] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [avgProcess_eq_tsum_sadKernel_ae hG hN hr ht μ v (fun _ _ ↦ 0),
        tsum_sadKernel_eq_one_ae hG hN hr ht μ v] with ω ⟨hfin, _⟩ hsum1
      have hsumm : Summable (fun u : V ↦ K u ω) := by
        refine summable_of_ne_finset_zero (s := hfin.toFinset) fun u hu ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
        exact le_antisymm hu (sadKernel_nonneg G d r hμ01 _ t u v)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ sadKernel_nonneg G d r hμ01 _ t u v) hsumm,
        hsum1, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
  have hterm_eq : ∀ u : V,
      ∫⁻ ω, ENNReal.ofReal (K u ω) ∂P = ENNReal.ofReal (∫ ω, K u ω ∂P) := fun u ↦
    (ofReal_integral_eq_lintegral_ofReal (hK_int u)
      (Filter.Eventually.of_forall fun ω ↦ sadKernel_nonneg G d r hμ01 _ t u v)).symm
  simp_rw [hterm_eq] at hlint
  have hnonneg_int : ∀ u : V, 0 ≤ ∫ ω, K u ω ∂P := fun u ↦
    integral_nonneg fun ω ↦ sadKernel_nonneg G d r hμ01 _ t u v
  have hsumm : Summable (fun u : V ↦ ∫ ω, K u ω ∂P) := by
    refine summable_of_sum_le (c := 1) hnonneg_int fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hnonneg_int u), ENNReal.ofReal_one, ← hlint]
    exact sum_le_tsum s
  refine ⟨hsumm, ?_⟩
  have hofReal1 : ENNReal.ofReal (∑' u : V, ∫ ω, K u ω ∂P) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg_int hsumm, hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg_int) zero_le_one).mp hofReal1

private theorem clockSigmaAlg_le_comap {V Ω : Type*} [m₀ : MeasurableSpace Ω] {G : SimpleGraph V}
    {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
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

private theorem indepFun_clockMeasurable_eta0 {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {t : ℝ} {η₀ : V → Ω → ℝ}
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    {X : Ω → ℝ} (hX : Measurable[clockSigmaAlg G N t] X) (u : V) :
    ProbabilityTheory.IndepFun X (η₀ u) P := by
  have hX_comap : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω e ↦ N e ω) inferInstance :=
    (Measurable.comap_le hX).trans (clockSigmaAlg_le_comap hN t)
  have hu_comap : MeasurableSpace.comap (η₀ u) inferInstance ≤
      MeasurableSpace.comap (fun ω w ↦ η₀ w ω) inferInstance := by
    have hcomp : η₀ u = (fun f : V → ℝ ↦ f u) ∘ (fun ω w ↦ η₀ w ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
  exact (indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hindep hX_comap) hu_comap).symm

/-- Integrability of `avgProcess` at time `t ≥ 0` for identically distributed initial opinions
with finite mean independent of the edge Poisson clocks (Lemma 2.4). -/
theorem avgProcess_integrable {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u)) (hη₀_int : ∀ u, Integrable (η₀ u) P)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    Integrable (fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  let K : V → Ω → ℝ := fun u ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v
  let F : V → Ω → ℝ := fun u ω ↦ K u ω * η₀ u ω
  have hK_meas : ∀ u : V, Measurable (K u) := fun u ↦
    (measurable_sadKernel hG r t μ hμ_meas N u v).mono (clockSigmaAlg_le hN t) le_rfl
  have hK_int : ∀ u : V, Integrable (K u) P := fun u ↦
    integrable_sadKernel hG r t hN hμ_meas hμ u v
  have hF_meas : ∀ u : V, Measurable (F u) := fun u ↦ (hK_meas u).mul (hη₀_meas u)
  have hF_int : ∀ u : V, Integrable (F u) P := fun u ↦
    (indepFun_clockMeasurable_eta0 hN hindep
      (measurable_sadKernel hG r t μ hμ_meas N u v) u).integrable_mul (hK_int u) (hη₀_int u)
  let C : ℝ := ∫ ω, ‖η₀ v ω‖ ∂P
  have hC_eq : ∀ u : V, ∫ ω, ‖η₀ u ω‖ ∂P = C := fun u ↦ (hident u v).norm.integral_eq
  have hF_norm_int : ∀ u : V, ∫ ω, ‖F u ω‖ ∂P = (∫ ω, K u ω ∂P) * C := by
    intro u
    have hnorm : (fun ω ↦ ‖F u ω‖) = fun ω ↦ K u ω * ‖η₀ u ω‖ := by
      ext ω
      simp only [F, K, norm_mul, Real.norm_of_nonneg (sadKernel_nonneg G d r hμ01 _ t u v)]
    have hindep_norm : ProbabilityTheory.IndepFun (K u) (fun ω ↦ ‖η₀ u ω‖) P :=
      (indepFun_clockMeasurable_eta0 hN hindep
        (measurable_sadKernel hG r t μ hμ_meas N u v) u).comp measurable_id measurable_norm
    rw [hnorm, hindep_norm.integral_fun_mul_eq_mul_integral
        (hK_meas u).aestronglyMeasurable (hη₀_meas u).norm.aestronglyMeasurable,
      hC_eq u]
  obtain ⟨hsumm_K, _⟩ := summable_integral_sadKernel hG hN hr ht hμ_meas hμ v
  have hsumm_norm : Summable (fun u : V ↦ ∫ ω, ‖F u ω‖ ∂P) := by
    simp_rw [hF_norm_int]
    exact hsumm_K.mul_right C
  have htsum_int : Integrable (fun ω ↦ ∑' u : V, F u ω) P := by
    refine ⟨AEStronglyMeasurable.tsum fun u ↦ (hF_meas u).aestronglyMeasurable, ?_⟩
    have hae_le : ∀ᵐ ω ∂P, ‖∑' u : V, F u ω‖ₑ ≤ ∑' u : V, ‖F u ω‖ₑ := by
      filter_upwards [avgProcess_eq_tsum_sadKernel_ae hG hN hr ht μ v η₀] with ω ⟨hfin, _⟩
      have hvan : ∀ u ∉ hfin.toFinset, F u ω = 0 := by
        intro u hu
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hu
        have h0 : K u ω = 0 := le_antisymm hu (sadKernel_nonneg G d r hμ01 _ t u v)
        simp [F, h0]
      rw [tsum_eq_sum (s := hfin.toFinset) hvan]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
    have hle : ∫⁻ ω, ‖∑' u : V, F u ω‖ₑ ∂P ≤ ∑' u : V, ∫⁻ ω, ‖F u ω‖ₑ ∂P := by
      rw [← lintegral_tsum fun u ↦ (hF_meas u).eNorm.aemeasurable]
      exact lintegral_mono_ae hae_le
    refine lt_of_le_of_lt hle ?_
    have hterm_enorm : ∀ u : V,
        ∫⁻ ω, ‖F u ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F u ω‖ ∂P) := by
      intro u
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hF_int u).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    simp_rw [hterm_enorm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_norm]
    exact ENNReal.ofReal_lt_top
  refine htsum_int.congr ?_
  filter_upwards [avgProcess_eq_tsum_sadKernel_ae hG hN hr ht μ v η₀] with ω ⟨_, heq⟩
  exact heq.symm

/-- Conditional expectation of the averaging process at time `t ≥ 0` given the clock filtration
`clockSigmaAlg G N t` equals the common initial mean `m₁` almost surely (Lemma 2.4). -/
theorem condExp_avgProcess_ae {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u)) (hη₀_int : ∀ u, Integrable (η₀ u) P)
    {m₁ : ℝ} (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = m₁)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    P[fun ω ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v | clockSigmaAlg G N t]
      =ᵐ[P] fun _ ↦ m₁ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  let K : V → Ω → ℝ := fun u ω ↦ sadKernel G d r μ (fun e ↦ N e ω) t u v
  let F : V → Ω → ℝ := fun u ω ↦ K u ω * η₀ u ω
  have hK_meas_clk : ∀ u : V, Measurable[clockSigmaAlg G N t] (K u) := fun u ↦
    measurable_sadKernel hG r t μ hμ_meas N u v
  have hK_meas : ∀ u : V, Measurable (K u) := fun u ↦
    (hK_meas_clk u).mono (clockSigmaAlg_le hN t) le_rfl
  have hK_int : ∀ u : V, Integrable (K u) P := fun u ↦
    integrable_sadKernel hG r t hN hμ_meas hμ u v
  have hF_int : ∀ u : V, Integrable (F u) P := fun u ↦
    (indepFun_clockMeasurable_eta0 hN hindep (hK_meas_clk u) u).integrable_mul
      (hK_int u) (hη₀_int u)
  let C : ℝ := ∫ ω, ‖η₀ v ω‖ ∂P
  obtain ⟨hsumm_K, _⟩ := summable_integral_sadKernel hG hN hr ht hμ_meas hμ v
  have hsumm_F_norm : Summable (fun u : V ↦ ∫ ω, ‖F u ω‖ ∂P) := by
    have hterm : ∀ u : V, ∫ ω, ‖F u ω‖ ∂P = (∫ ω, K u ω ∂P) * C := by
      intro u
      have hnorm : (fun ω ↦ ‖F u ω‖) = fun ω ↦ K u ω * ‖η₀ u ω‖ := by
        ext ω
        simp only [F, K, norm_mul, Real.norm_of_nonneg (sadKernel_nonneg G d r hμ01 _ t u v)]
      have hindep_norm : ProbabilityTheory.IndepFun (K u) (fun ω ↦ ‖η₀ u ω‖) P :=
        (indepFun_clockMeasurable_eta0 hN hindep (hK_meas_clk u) u).comp
          measurable_id measurable_norm
      rw [hnorm, hindep_norm.integral_fun_mul_eq_mul_integral
          (hK_meas u).aestronglyMeasurable (hη₀_meas u).norm.aestronglyMeasurable,
        (hident u v).norm.integral_eq]
    simp_rw [hterm]
    exact hsumm_K.mul_right C
  have hf_int := avgProcess_integrable hG hN hr ht hμ_meas hμ hη₀_meas hη₀_int hindep hident v
  refine (ae_eq_condExp_of_forall_setIntegral_eq (clockSigmaAlg_le hN t) hf_int
    (fun A _ hA_fin ↦ integrableOn_const hA_fin.ne)
    (fun A hA_clk _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hA_meas : MeasurableSet A := clockSigmaAlg_le hN t A hA_clk
  have hset_eq : ∫ ω in A, avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v ∂P =
      ∫ ω in A, ∑' u : V, F u ω ∂P := by
    refine setIntegral_congr_ae hA_meas ?_
    filter_upwards [avgProcess_eq_tsum_sadKernel_ae hG hN hr ht μ v η₀] with ω ⟨_, heq⟩ _
    exact heq
  rw [hset_eq]
  have hsumm_F_A : Summable (fun u : V ↦ ∫ ω in A, ‖F u ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun u ↦ setIntegral_le_integral (hF_int u).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)) hsumm_F_norm
  rw [← integral_tsum_of_summable_integral_norm (fun u ↦ (hF_int u).integrableOn) hsumm_F_A]
  have hterm_A : ∀ u : V,
      ∫ ω in A, F u ω ∂P = (∫ ω in A, K u ω ∂P) * m₁ := by
    intro u
    let indA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hindA_clk : Measurable[clockSigmaAlg G N t] indA :=
      measurable_const.indicator hA_clk
    have hindA_meas : Measurable indA := hindA_clk.mono (clockSigmaAlg_le hN t) le_rfl
    have hprod_eq : (fun ω ↦ (indA * K u) ω * η₀ u ω) = A.indicator (F u) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [indA, F, hω]
    have hprod_K_eq : (fun ω ↦ (indA * K u) ω) = A.indicator (K u) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    have hindep_u := indepFun_clockMeasurable_eta0 hN hindep (hindA_clk.mul (hK_meas_clk u)) u
    rw [← integral_indicator hA_meas, ← hprod_eq,
      hindep_u.integral_fun_mul_eq_mul_integral
        (hindA_meas.mul (hK_meas u)).aestronglyMeasurable (hη₀_meas u).aestronglyMeasurable,
      hprod_K_eq, integral_indicator hA_meas, hη₀_mean u]
  simp_rw [hterm_A, tsum_mul_right]
  have hsumm_K_A : Summable (fun u : V ↦ ∫ ω in A, ‖K u ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun u ↦ setIntegral_le_integral (hK_int u).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)) ?_
    have hK_norm : ∀ u : V, ∫ ω, ‖K u ω‖ ∂P = ∫ ω, K u ω ∂P := fun u ↦ by
      congr 1; ext ω; exact Real.norm_of_nonneg (sadKernel_nonneg G d r hμ01 _ t u v)
    simp_rw [hK_norm]
    exact hsumm_K
  rw [integral_tsum_of_summable_integral_norm (fun u ↦ (hK_int u).integrableOn) hsumm_K_A]
  have htsum_K_A : ∫ ω in A, ∑' u : V, K u ω ∂P = ∫ ω in A, (1 : ℝ) ∂P := by
    refine setIntegral_congr_ae hA_meas ?_
    filter_upwards [tsum_sadKernel_eq_one_ae hG hN hr ht μ v] with ω hsum1 _
    exact hsum1
  simp [htsum_K_A]

/-- Preservation of the average (Lemma 2.4): on a countable
bounded-degree graph `G` with i.i.d. initial opinions of common mean `m₁` independent of the
Poisson edge clocks, `𝔼[η_t(v)] = m₁` for all `v ∈ V` and `t ≥ 0`. -/
theorem integral_avgProcess_eq {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {μ : Sym2 V → ℝ → ℝ} (hμ_meas : ∀ e, Measurable (μ e))
    (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {η₀ : V → Ω → ℝ} (hη₀_meas : ∀ u, Measurable (η₀ u)) (hη₀_int : ∀ u, Integrable (η₀ u) P)
    {m₁ : ℝ} (hη₀_mean : ∀ u, ∫ ω, η₀ u ω ∂P = m₁)
    (hindep : ProbabilityTheory.IndepFun (fun ω w ↦ η₀ w ω) (fun ω e ↦ N e ω) P)
    (hident : ∀ u w, ProbabilityTheory.IdentDistrib (η₀ u) (η₀ w) P P) (v : V) :
    ∫ ω, avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v ∂P = m₁ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  rw [← integral_condExp (clockSigmaAlg_le hN t),
    integral_congr_ae
      (condExp_avgProcess_ae hG hN hr ht hμ_meas hμ hη₀_meas hη₀_int hη₀_mean hindep hident v),
    integral_const, probReal_univ, one_smul]

end AveragePreservation

section FiniteGraphConsensus

private theorem isGoodAllSlices_of_fintype {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.HasBoundedDegree d) (r : ℝ)
    {t : ℝ} (ht : 0 < t) {M : G.edgeSet → Measure ℝ}
    (hclean : ∀ n : ℕ, IsSimpleDisjointOn Finset.univ M (Set.Ioc 0 (n : ℝ))) :
    IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t := by
  classical
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hclean_0t : IsSimpleDisjointOn Finset.univ M (Set.Ioc 0 t) :=
    (hclean ⌈t⌉₊).mono (Set.Ioc_subset_Ioc_right (Nat.le_ceil t))
  intro k hk
  rw [Finset.mem_range] at hk
  have hak_nonneg : 0 ≤ (k : ℝ) * (t / (K : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg k) (div_nonneg ht.le hK_pos.le)
  have hbk_le_t : ((k : ℝ) + 1) * (t / (K : ℝ)) ≤ t := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    push_cast at hk1
    calc ((k : ℝ) + 1) * (t / (K : ℝ))
        ≤ (K : ℝ) * (t / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg ht.le hK_pos.le)
      _ = t := mul_div_cancel₀ t hK_pos.ne'
  have hsub_ab : Set.Ioc ((k : ℝ) * (t / (sliceCount d r t : ℝ)))
      (((k : ℝ) + 1) * (t / (sliceCount d r t : ℝ))) ⊆ Set.Ioc 0 t :=
    Set.Ioc_subset_Ioc hak_nonneg hbk_le_t
  refine isGoodSlice_iff.mpr ⟨hG.finite_neighborSet, fun x ↦ Set.toFinite _, fun F ↦ ?_⟩
  have hsub_clean := hclean_0t.mono hsub_ab
  refine ⟨fun e _ ↦ (hclean_0t.1 e (Finset.mem_univ e)).restrict,
    fun e _ ↦ ?_, fun e _ s hs ↦ ?_, fun e₁ _ e₂ _ hne s hs ↦ ?_⟩
  · dsimp only
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab]
    exact hsub_clean.2.1 e (Finset.mem_univ e)
  · dsimp only
    rw [Measure.restrict_apply (measurableSet_singleton s),
      Set.singleton_inter_of_mem (hsub_ab hs)]
    exact hsub_clean.2.2.1 e (Finset.mem_univ e) s hs
  · rcases hsub_clean.2.2.2 e₁ (Finset.mem_univ e₁) e₂ (Finset.mem_univ e₂) hne s hs with h1 | h2
    · left
      dsimp only
      rw [Measure.restrict_apply (measurableSet_singleton s),
        Set.singleton_inter_of_mem (hsub_ab hs)]
      exact h1
    · right
      dsimp only
      rw [Measure.restrict_apply (measurableSet_singleton s),
        Set.singleton_inter_of_mem (hsub_ab hs)]
      exact h2

private theorem avgProcess_eq_applyUpdates_univ_of_fintype {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.HasBoundedDegree d) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) {M : G.edgeSet → Measure ℝ}
    (hclean : ∀ n : ℕ, IsSimpleDisjointOn Finset.univ M (Set.Ioc 0 (n : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) (η₀ : V → ℝ) :
    avgProcess G d r μ M t η₀ =
      applyUpdates (chronologicalEdges Finset.univ M 0 t (fun e s ↦ μ e.val s)) η₀ := by
  classical
  ext v
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [avgProcess_of_nonpos G d r μ M le_rfl η₀ v, chronologicalEdges_self, applyUpdates_nil]
  · have hgood := isGoodAllSlices_of_fintype hG r ht_pos hclean
    rw [avgProcess_eq_applyUpdates_of_sealed ht_pos hgood (Finset.subset_univ _) μ η₀]
    have hF_univ : incidentEdgeFinset G (hgood 0
        (Finset.mem_range.mpr (sliceCount_pos d r t))).1 Finset.univ = Finset.univ := by
      ext e
      simp only [mem_incidentEdgeFinset, Finset.mem_univ, true_and, iff_true]
      rcases e with ⟨e_val, he_adj⟩
      induction e_val using Sym2.ind with
      | _ u w => exact ⟨u, Sym2.mem_mk_left u w⟩
    rw [hF_univ]

private theorem applyUpdates_le_of_le {V : Type*} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) {η : V → ℝ} {U : ℝ}
    (hU : ∀ v, η v ≤ U) (v : V) :
    applyUpdates φ η v ≤ U := by
  induction φ generalizing η with
  | nil => exact hU v
  | cons p φ ih =>
    have hp := hφ p List.mem_cons_self
    exact ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq))
      (edgeUpdate_le_of_le p.1 hp.1 hp.2 hU)

private theorem le_applyUpdates_of_le {V : Type*} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) {η : V → ℝ} {L : ℝ}
    (hL : ∀ v, L ≤ η v) (v : V) :
    L ≤ applyUpdates φ η v := by
  induction φ generalizing η with
  | nil => exact hL v
  | cons p φ ih =>
    have hp := hφ p List.mem_cons_self
    exact ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq))
      (le_edgeUpdate_of_le p.1 hp.1 hp.2 hL)

private theorem sum_sq_applyUpdates_le {V : Type*} [Fintype V] {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) (η : V → ℝ) :
    ∑ v : V, applyUpdates φ η v ^ 2 ≤ ∑ v : V, η v ^ 2 := by
  induction φ generalizing η with
  | nil => exact le_rfl
  | cons p φ ih =>
    have hp := hφ p List.mem_cons_self
    calc ∑ v : V, applyUpdates (p :: φ) η v ^ 2
        = ∑ v : V, applyUpdates φ (edgeUpdate p.1 p.2 η) v ^ 2 := rfl
      _ ≤ ∑ v : V, edgeUpdate p.1 p.2 η v ^ 2 :=
        ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)) (edgeUpdate p.1 p.2 η)
      _ ≤ ∑ v : V, η v ^ 2 := by
        rcases p with ⟨e, μ'⟩
        induction e using Sym2.ind with
        | _ u w =>
          by_cases huw : u = w
          · subst huw; simp
          · have hdrop := sum_sq_sub_edgeUpdate (Finset.mem_univ u) (Finset.mem_univ w) huw μ' η
            have hnonneg : 0 ≤ 2 * μ' * (1 - μ') * (η u - η w) ^ 2 := by
              have h1 := hp.1
              have h2 : 0 ≤ 1 - μ' := sub_nonneg.mpr hp.2
              positivity
            linarith

private theorem exists_gap_of_fintype {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    (hne : (Finset.univ : Finset V).Nonempty) (η : V → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε ≤ Finset.univ.sup' hne η - Finset.univ.inf' hne η) :
    ∃ a b : ℝ, Finset.univ.inf' hne η ≤ a ∧ b ≤ Finset.univ.sup' hne η ∧
      ε / (Fintype.card V : ℝ) ≤ b - a ∧ ∀ v : V, η v ≤ a ∨ b ≤ η v := by
  classical
  let L : List ℝ := (Finset.univ.image η).sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (Finset.univ.image η) (· ≤ ·)
  have hL_len : L.length ≤ Fintype.card V := by
    simpa [L] using Finset.card_image_le (s := (Finset.univ : Finset V)) (f := η)
  have hle_get : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_sorted i j hi hj hlt
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_mem_eq_sup' hne η
  obtain ⟨vmin, _, hmin⟩ := Finset.exists_mem_eq_inf' hne η
  have hvmax_L : η vmax ∈ L :=
    (Finset.mem_sort _).mpr (Finset.mem_image_of_mem η (Finset.mem_univ _))
  have hvmin_L : η vmin ∈ L :=
    (Finset.mem_sort _).mpr (Finset.mem_image_of_mem η (Finset.mem_univ _))
  have hL_ne : L ≠ [] := List.ne_nil_of_mem hvmax_L
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have hL_first : L[0] ≤ Finset.univ.inf' hne η := by
    obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hvmin_L
    have h0j := hle_get hL_pos hj (Nat.zero_le j)
    linarith [hmin, hzj]
  have hL_last : Finset.univ.sup' hne η ≤ L[L.length - 1] := by
    obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hvmax_L
    have hjlast := hle_get hj (Nat.sub_lt hL_pos Nat.one_pos) (Nat.le_sub_one_of_lt hj)
    linarith [hmax, hzj]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  let δ := ε / (Fintype.card V : ℝ)
  have hδ_pos : 0 < δ := div_pos hε hn_pos
  have hex_step : ∃ i : ℕ, ∃ hi : i + 1 < L.length, δ ≤ L[i + 1] - L[i] := by
    by_contra hno
    push Not at hno
    have hL_ge2 : 2 ≤ L.length := by
      by_contra hlt2
      have hlen1 : L.length - 1 = 0 := by omega
      have heq0 : L[L.length - 1] = L[0] := by simp [hlen1]
      linarith
    have hbound : ∀ m : ℕ, 1 ≤ m → ∀ hm : m < L.length, L[m] - L[0] < (m : ℝ) * δ := by
      intro m hm1
      induction m with
      | zero => omega
      | succ m ih =>
        intro hm
        have hstep_m := hno m hm
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with rfl | hm_pos
        · simpa using hstep_m
        · have hprev := ih hm_pos (Nat.lt_of_succ_lt hm)
          push_cast
          linarith
    have hlast_bound := hbound (L.length - 1) (by omega) (Nat.sub_lt hL_pos Nat.one_pos)
    have hlen_le_n : ((L.length - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : L.length - 1 ≤ Fintype.card V)
    have hmul_le : ((L.length - 1 : ℕ) : ℝ) * δ ≤ (Fintype.card V : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen_le_n hδ_pos.le
    have hmul_eq : (Fintype.card V : ℝ) * δ = ε := mul_div_cancel₀ ε hn_pos.ne'
    linarith
  obtain ⟨i, hi, hab_diff⟩ := hex_step
  refine ⟨L[i], L[i + 1], ?_, ?_, hab_diff, fun v ↦ ?_⟩
  · have h0i := hle_get hL_pos (by omega : i < L.length) (Nat.zero_le i)
    have hmin_le : Finset.univ.inf' hne η ≤ L[0] := by
      have hmem0 : L[0] ∈ L := List.getElem_mem hL_pos
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hmem0)
      rw [← hw]
      exact Finset.inf'_le η (Finset.mem_univ w)
    linarith
  · have hilast := hle_get hi (Nat.sub_lt hL_pos Nat.one_pos) (Nat.le_sub_one_of_lt hi)
    have hmax_ge : L[L.length - 1] ≤ Finset.univ.sup' hne η := by
      have hmeml : L[L.length - 1] ∈ L := List.getElem_mem (Nat.sub_lt hL_pos Nat.one_pos)
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hmeml)
      rw [← hw]
      exact Finset.le_sup' η (Finset.mem_univ w)
    linarith
  · have hvL : η v ∈ L := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem η (Finset.mem_univ v))
    obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hvL
    by_cases hji : j ≤ i
    · left
      rw [← hzj]
      exact hle_get hj (by omega : i < L.length) hji
    · right
      rw [← hzj]
      exact hle_get hi hj (by omega : i + 1 ≤ j)

private theorem sum_sq_sub_applyUpdates_ge_of_cross {V : Type*} [Fintype V]
    {G : SimpleGraph V} {μ₀ a b : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hab : a < b) {ψ : List (Sym2 V × ℝ)}
    (hψ_w : ∀ p ∈ ψ, p.2 ∈ Set.Icc μ₀ (1 - μ₀))
    (hψ_adj : ∀ p ∈ ψ, ∃ u w, G.Adj u w ∧ p.1 = s(u, w))
    {η : V → ℝ} (hsplit : ∀ v : V, η v ≤ a ∨ b ≤ η v)
    (hcross : ∃ p ∈ ψ, ∃ u w, p.1 = s(u, w) ∧ ((η u ≤ a ∧ b ≤ η w) ∨ (η w ≤ a ∧ b ≤ η u))) :
    2 * μ₀ * (1 - μ₀) * (b - a) ^ 2 ≤
      ∑ v : V, η v ^ 2 - ∑ v : V, applyUpdates ψ η v ^ 2 := by
  induction ψ generalizing η with
  | nil => simp at hcross
  | cons q ψ ih =>
    have hμ₀_01 : ∀ p ∈ q :: ψ, p.2 ∈ Set.Icc (0 : ℝ) 1 := fun p hp ↦
      ⟨hμ₀_pos.le.trans (hψ_w p hp).1, (hψ_w p hp).2.trans (by linarith)⟩
    obtain ⟨u, w, hadj, hq_eq⟩ := hψ_adj q List.mem_cons_self
    have huw : u ≠ w := hadj.ne
    have hq_w := hψ_w q List.mem_cons_self
    let η' := edgeUpdate q.1 q.2 η
    have hdrop1 : ∑ v : V, η v ^ 2 - ∑ v : V, η' v ^ 2 =
        2 * q.2 * (1 - q.2) * (η u - η w) ^ 2 := by
      dsimp [η']
      rw [hq_eq]
      exact sum_sq_sub_edgeUpdate (Finset.mem_univ u) (Finset.mem_univ w) huw q.2 η
    have hdrop2 : 0 ≤ ∑ v : V, η' v ^ 2 - ∑ v : V, applyUpdates ψ η' v ^ 2 :=
      sub_nonneg.mpr (sum_sq_applyUpdates_le
        (fun p hp ↦ hμ₀_01 p (List.mem_cons_of_mem q hp)) η')
    by_cases hq_cross : (η u ≤ a ∧ b ≤ η w) ∨ (η w ≤ a ∧ b ≤ η u)
    · have hdiff_sq : (b - a) ^ 2 ≤ (η u - η w) ^ 2 := by
        rcases hq_cross with ⟨hu, hw⟩ | ⟨hw, hu⟩ <;> nlinarith
      have hcoeff : 2 * μ₀ * (1 - μ₀) ≤ 2 * q.2 * (1 - q.2) := by
        have h1 := hq_w.1
        have h2 := hq_w.2
        nlinarith
      have hq_nonneg : 0 ≤ q.2 := hμ₀_pos.le.trans hq_w.1
      have h1q_nonneg : 0 ≤ 1 - q.2 := sub_nonneg.mpr (hq_w.2.trans (by linarith))
      have hstep : 2 * μ₀ * (1 - μ₀) * (b - a) ^ 2 ≤
          2 * q.2 * (1 - q.2) * (η u - η w) ^ 2 :=
        mul_le_mul hcoeff hdiff_sq (sq_nonneg _) (by positivity)
      rw [applyUpdates_cons]
      linarith
    · have hsame : (η u ≤ a ∧ η w ≤ a) ∨ (b ≤ η u ∧ b ≤ η w) := by
        rcases hsplit u with hu_low | hu_high <;> rcases hsplit w with hw_low | hw_high
        · exact Or.inl ⟨hu_low, hw_low⟩
        · exact False.elim (hq_cross (Or.inl ⟨hu_low, hw_high⟩))
        · exact False.elim (hq_cross (Or.inr ⟨hw_low, hu_high⟩))
        · exact Or.inr ⟨hu_high, hw_high⟩
      have hq_01 : q.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hμ₀_pos.le.trans hq_w.1, hq_w.2.trans (by linarith)⟩
      have hlow_iff : ∀ x : V, η' x ≤ a ↔ η x ≤ a := by
        intro x
        dsimp [η']
        rw [hq_eq]
        by_cases hxu : x = u
        · subst hxu
          rw [edgeUpdate_sym2_left huw]
          rcases hsame with ⟨hu, hw⟩ | ⟨hu, hw⟩
          · exact ⟨fun _ ↦ hu, fun _ ↦ by nlinarith [hq_01.1, hq_01.2]⟩
          · constructor <;> intro h <;> nlinarith [hq_01.1, hq_01.2]
        · by_cases hxw : x = w
          · subst hxw
            rw [edgeUpdate_sym2_right huw]
            rcases hsame with ⟨hu, hw⟩ | ⟨hu, hw⟩
            · exact ⟨fun _ ↦ hw, fun _ ↦ by nlinarith [hq_01.1, hq_01.2]⟩
            · constructor <;> intro h <;> nlinarith [hq_01.1, hq_01.2]
          · have hx : x ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hxu, hxw⟩
            rw [edgeUpdate_of_notMem hx]
      have hhigh_iff : ∀ x : V, b ≤ η' x ↔ b ≤ η x := by
        intro x
        dsimp [η']
        rw [hq_eq]
        by_cases hxu : x = u
        · subst hxu
          rw [edgeUpdate_sym2_left huw]
          rcases hsame with ⟨hu, hw⟩ | ⟨hu, hw⟩
          · constructor <;> intro h <;> nlinarith [hq_01.1, hq_01.2]
          · exact ⟨fun _ ↦ hu, fun _ ↦ by nlinarith [hq_01.1, hq_01.2]⟩
        · by_cases hxw : x = w
          · subst hxw
            rw [edgeUpdate_sym2_right huw]
            rcases hsame with ⟨hu, hw⟩ | ⟨hu, hw⟩
            · constructor <;> intro h <;> nlinarith [hq_01.1, hq_01.2]
            · exact ⟨fun _ ↦ hw, fun _ ↦ by nlinarith [hq_01.1, hq_01.2]⟩
          · have hx : x ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hxu, hxw⟩
            rw [edgeUpdate_of_notMem hx]
      have hsplit' : ∀ x : V, η' x ≤ a ∨ b ≤ η' x := fun x ↦ by
        rw [hlow_iff x, hhigh_iff x]; exact hsplit x
      have hcross' : ∃ p ∈ ψ, ∃ x y, p.1 = s(x, y) ∧
          ((η' x ≤ a ∧ b ≤ η' y) ∨ (η' y ≤ a ∧ b ≤ η' x)) := by
        obtain ⟨p, hp_mem, x, y, hp_eq, hp_side⟩ := hcross
        rcases List.mem_cons.mp hp_mem with rfl | hp_tail
        · rw [hq_eq, Sym2.eq_iff] at hp_eq
          rcases hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hq_cross hp_side)
          · exact False.elim (hq_cross hp_side.symm)
        · refine ⟨p, hp_tail, x, y, hp_eq, ?_⟩
          simpa only [hlow_iff, hhigh_iff] using hp_side
      have hih := ih (fun p hp ↦ hψ_w p (List.mem_cons_of_mem q hp))
        (fun p hp ↦ hψ_adj p (List.mem_cons_of_mem q hp)) hsplit' hcross'
      have hdrop1_nonneg : 0 ≤ ∑ v : V, η v ^ 2 - ∑ v : V, η' v ^ 2 := by
        rw [hdrop1]
        have h1 := hq_01.1
        have h2 : 0 ≤ 1 - q.2 := sub_nonneg.mpr hq_01.2
        positivity
      rw [applyUpdates_cons]
      linarith

/-- Pathwise consensus on finite connected graphs (Lemma 2.5): if `G` is finite
and connected, edge weights lie in `[μ₀, 1 - μ₀]` (`0 < μ₀ ≤ 1/2`), clock arrivals are simple and
non-simultaneous on every `(0, n]`, and every edge rings after every `t ≥ 0`, then every vertex
value converges to the initial sample mean `(1 / |V|) ∑ u, η₀ u` as `t → ∞`. -/
theorem tendsto_avgProcess_finite_of_forall_edge_rings {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hG : G.HasBoundedDegree d) {r : ℝ} (_hr : 0 ≤ r) {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ}
    (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀))
    {M : G.edgeSet → Measure ℝ}
    (hclean : ∀ n : ℕ, IsSimpleDisjointOn Finset.univ M (Set.Ioc 0 (n : ℝ)))
    (hall_rings : ∀ (t : ℝ) (e : G.edgeSet), 0 ≤ t → 0 < M e (Set.Ioi t))
    (η₀ : V → ℝ) (v : V) :
    Filter.Tendsto (fun t : ℝ ↦ avgProcess G d r μ M t η₀ v) Filter.atTop
      (nhds ((∑ u : V, η₀ u) / (Fintype.card V : ℝ))) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
  have hμ01 : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨hμ₀_pos.le.trans (hμ e s).1, (hμ e s).2.trans (by linarith)⟩
  let η : ℝ → V → ℝ := fun t ↦
    applyUpdates (chronologicalEdges Finset.univ M 0 t (fun e s ↦ μ e.val s)) η₀
  have hη_eq : ∀ {t : ℝ}, 0 ≤ t → avgProcess G d r μ M t η₀ = η t := fun ht ↦
    avgProcess_eq_applyUpdates_univ_of_fintype hG r μ hclean ht η₀
  have hη_cocycle : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      η t₂ = applyUpdates
        (chronologicalEdges Finset.univ M t₁ t₂ (fun e s ↦ μ e.val s)) (η t₁) := by
    intro t₁ t₂ ht₁ ht₁₂
    have hfin : ∀ e ∈ (Finset.univ : Finset G.edgeSet), M e (Set.Ioc 0 t₂) < ∞ := fun e _ ↦
      ((hclean ⌈t₂⌉₊).mono (Set.Ioc_subset_Ioc_right (Nat.le_ceil t₂))).2.1 e
        (Finset.mem_univ e)
    dsimp [η]
    rw [chronologicalEdges_append ht₁ ht₁₂ hfin, applyUpdates_append]
  let maxVal : (V → ℝ) → ℝ := fun ξ ↦ Finset.univ.sup' hne ξ
  let minVal : (V → ℝ) → ℝ := fun ξ ↦ Finset.univ.inf' hne ξ
  let W : (V → ℝ) → ℝ := fun ξ ↦ ∑ u : V, ξ u ^ 2
  have hmax_anti : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → maxVal (η t₂) ≤ maxVal (η t₁) := by
    intro t₁ t₂ ht₁ ht₁₂
    rw [hη_cocycle ht₁ ht₁₂]
    refine Finset.sup'_le _ _ fun u _ ↦ applyUpdates_le_of_le (fun p hp ↦ ?_) (fun w ↦ ?_) u
    · obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
      exact hμ01 e.val s
    · exact Finset.le_sup' (η t₁) (Finset.mem_univ w)
  have hmin_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → minVal (η t₁) ≤ minVal (η t₂) := by
    intro t₁ t₂ ht₁ ht₁₂
    rw [hη_cocycle ht₁ ht₁₂]
    refine Finset.le_inf' _ _ fun u _ ↦ le_applyUpdates_of_le (fun p hp ↦ ?_) (fun w ↦ ?_) u
    · obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
      exact hμ01 e.val s
    · exact Finset.inf'_le (η t₁) (Finset.mem_univ w)
  have hW_anti : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → W (η t₂) ≤ W (η t₁) := by
    intro t₁ t₂ ht₁ ht₁₂
    rw [hη_cocycle ht₁ ht₁₂]
    exact sum_sq_applyUpdates_le (fun p hp ↦ by
      obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
      exact hμ01 e.val s) (η t₁)
  let avg₀ : ℝ := (∑ u : V, η₀ u) / (Fintype.card V : ℝ)
  have hsum_eq : ∀ {t : ℝ}, 0 ≤ t → ∑ u : V, η t u = ∑ u : V, η₀ u := by
    intro t _
    exact sum_applyUpdates_eq (fun p _ w _ ↦ Finset.mem_univ w) η₀
  have hbounds : ∀ {t : ℝ}, 0 ≤ t →
      minVal (η t) ≤ avg₀ ∧ avg₀ ≤ maxVal (η t) := by
    intro t ht
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hconn.nonempty
    have hlow : (Fintype.card V : ℝ) * minVal (η t) ≤ ∑ u : V, η₀ u := by
      rw [← hsum_eq ht]
      calc (Fintype.card V : ℝ) * minVal (η t)
          = ∑ _u : V, minVal (η t) := by simp
        _ ≤ ∑ u : V, η t u := Finset.sum_le_sum fun u _ ↦ Finset.inf'_le (η t) (Finset.mem_univ u)
    have hhigh : ∑ u : V, η₀ u ≤ (Fintype.card V : ℝ) * maxVal (η t) := by
      rw [← hsum_eq ht]
      calc ∑ u : V, η t u
          ≤ ∑ _u : V, maxVal (η t) :=
            Finset.sum_le_sum fun u _ ↦ Finset.le_sup' (η t) (Finset.mem_univ u)
        _ = (Fintype.card V : ℝ) * maxVal (η t) := by simp
    exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr (by linarith)⟩
  have hex_small_osc : ∀ {ε : ℝ}, 0 < ε → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ maxVal (η t₀) - minVal (η t₀) < ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hcard : 2 ≤ Fintype.card V := by
      by_contra hlt2
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hsame : maxVal (η 0) = minVal (η 0) := by
        obtain ⟨vmax, _, hmax⟩ := Finset.exists_mem_eq_sup' hne (η 0)
        obtain ⟨vmin, _, hmin⟩ := Finset.exists_mem_eq_inf' hne (η 0)
        dsimp [maxVal, minVal]
        rw [hmax, hmin, Subsingleton.elim vmax vmin]
      linarith [hno 0 le_rfl]
    let n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1_sub_pos : 0 < 1 - μ₀ := by linarith
    let δE : ℝ := 2 * μ₀ * (1 - μ₀) * (ε / (n : ℝ)) ^ 2
    have hδE_pos : 0 < δE := by positivity
    have hstep_drop : ∀ t : ℝ, 0 ≤ t → ∃ T : ℝ, t ≤ T ∧ W (η T) ≤ W (η t) - δE := by
      intro t ht
      obtain ⟨a, b, hmin_a, hb_max, hba_ge, hsplit⟩ :=
        exists_gap_of_fintype hcard hne (η t) hε (hno t ht)
      have hab : a < b := by
        have : 0 < ε / (n : ℝ) := div_pos hε hn_pos
        linarith
      obtain ⟨vmin, _, hvmin⟩ := Finset.exists_mem_eq_inf' hne (η t)
      obtain ⟨vmax, _, hvmax⟩ := Finset.exists_mem_eq_sup' hne (η t)
      obtain ⟨pwalk⟩ := hconn vmin vmax
      have hwalk_cross : ∀ {x y : V} (p : G.Walk x y),
          η t x ≤ a → b ≤ η t y → ∃ u w : V, G.Adj u w ∧ η t u ≤ a ∧ b ≤ η t w := by
        intro x y p
        induction p with
        | nil => intro hx hy; exfalso; linarith
        | @cons x' y' z' hx'y' q ih =>
          intro hx' hz'
          rcases hsplit y' with hy'_low | hy'_high
          · exact ih hy'_low hz'
          · exact ⟨x', y', hx'y', hx', hy'_high⟩
      obtain ⟨u₀, w₀, hadj₀, hu₀, hw₀⟩ :=
        hwalk_cross pwalk (by linarith) (by linarith)
      let e₀ : G.edgeSet := ⟨s(u₀, w₀), hadj₀⟩
      have hpos_Ioi : 0 < M e₀ (Set.Ioi t) := hall_rings t e₀ ht
      have hex_m : ∃ m : ℕ, 0 < M e₀ (Set.Ioc t (t + (m : ℝ) + 1)) := by
        by_contra hzero_all
        push Not at hzero_all
        have hpart : Set.Ioi t = ⋃ m : ℕ, Set.Ioc t (t + (m : ℝ) + 1) := by
          ext s
          simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
          refine ⟨fun hst ↦ ⟨⌈s - t⌉₊, hst, ?_⟩, fun ⟨_, hst, _⟩ ↦ hst⟩
          have hceil : s - t ≤ (⌈s - t⌉₊ : ℝ) := Nat.le_ceil (s - t)
          linarith
        have hnull : M e₀ (Set.Ioi t) = 0 := by
          rw [hpart]
          exact measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hzero_all m)
        rw [hnull] at hpos_Ioi
        exact lt_irrefl 0 hpos_Ioi
      obtain ⟨m, hm_pos⟩ := hex_m
      let t₂ : ℝ := (m : ℝ) + 1
      let T : ℝ := t + t₂
      have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
      have htT : t ≤ T := by dsimp [T]; linarith
      have hclean_tT : IsSimpleDisjointOn Finset.univ M (Set.Ioc t T) :=
        (hclean ⌈T⌉₊).mono (Set.Ioc_subset_Ioc ht (Nat.le_ceil T))
      obtain ⟨Te, hTe_sub, hTe_eq⟩ := hclean_tT.exists_finset_eq_sum_dirac (Finset.mem_univ e₀)
      have hTe_ne : Te.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : M e₀ (Set.Ioc t (t + (m : ℝ) + 1)) = 0 := by
          have hsub_eq : Set.Ioc t (t + (m : ℝ) + 1) = Set.Ioc t T := by
            dsimp [T, t₂]; ring_nf
          rw [hsub_eq, ← Measure.restrict_apply_univ, hTe_eq, hemp, Finset.sum_empty,
            FunLike.coe_zero, Pi.zero_apply]
        rw [h0] at hm_pos
        exact lt_irrefl 0 hm_pos
      obtain ⟨s₀, hs₀_Te⟩ := hTe_ne
      have hs₀_Ioc : s₀ ∈ Set.Ioc t T := hTe_sub hs₀_Te
      have hs₀_mass : 1 ≤ M e₀ {s₀} := by
        have h1 : (1 : ℝ≥0∞) ≤ (M e₀).restrict (Set.Ioc t T) {s₀} := by
          rw [hTe_eq, ← Finset.add_sum_erase Te _ hs₀_Te]
          simp [Measure.dirac_apply_of_mem (Set.mem_singleton s₀)]
        exact h1.trans (Measure.restrict_le_self _)
      let M' : G.edgeSet → Measure ℝ := fun e ↦
        ((M e).map (fun s ↦ s - t)).restrict (Set.Ioi 0)
      have hm_sub : Measurable (fun s : ℝ ↦ s - t) := measurable_id.sub measurable_const
      have hM'_apply : ∀ (e : G.edgeSet) {A : Set ℝ}, MeasurableSet A →
          M' e A = M e ((fun s ↦ s + t) '' (A ∩ Set.Ioi 0)) := by
        intro e A hA
        dsimp [M']
        rw [Measure.restrict_apply hA,
          Measure.map_apply hm_sub (hA.inter measurableSet_Ioi)]
        congr 1
        ext s
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_image]
        constructor
        · rintro ⟨hsA, hst⟩
          exact ⟨s - t, ⟨hsA, hst⟩, sub_add_cancel s t⟩
        · rintro ⟨u, ⟨huA, hu0⟩, rfl⟩
          simpa using ⟨huA, hu0⟩
      have hM'_Ioc : ∀ (e : G.edgeSet) {a' b' : ℝ}, 0 ≤ a' →
          M' e (Set.Ioc a' b') = M e (Set.Ioc (a' + t) (b' + t)) := by
        intro e a' b' ha'
        rw [hM'_apply e measurableSet_Ioc]
        congr 1
        ext s
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨u, ⟨⟨hu1, hu2⟩, _⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hs1, hs2⟩
          exact ⟨s - t, ⟨⟨by linarith, by linarith⟩, by linarith⟩, sub_add_cancel s t⟩
      have hM'_single : ∀ (e : G.edgeSet) (u : ℝ), 0 < u → M' e {u} = M e {u + t} := by
        intro e u hu
        rw [hM'_apply e (measurableSet_singleton u)]
        congr 1
        ext s
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · rintro ⟨w, ⟨rfl, _⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨u, ⟨rfl, hu⟩, rfl⟩
      have hclean_M' : IsSimpleDisjointOn Finset.univ M' (Set.Ioc 0 t₂) := by
        refine ⟨fun e _ ↦ ?_, fun e _ ↦ ?_, fun e _ u hu ↦ ?_, fun e₁ _ e₂ _ hne u hu ↦ ?_⟩
        · exact (hclean_tT.1 e (Finset.mem_univ e)).map.restrict
        · rw [hM'_Ioc e le_rfl, zero_add, add_comm t₂ t]
          exact hclean_tT.2.1 e (Finset.mem_univ e)
        · rw [hM'_single e u hu.1]
          exact hclean_tT.2.2.1 e (Finset.mem_univ e) (u + t)
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [hM'_single e₁ u hu.1, hM'_single e₂ u hu.1]
          exact hclean_tT.2.2.2 e₁ (Finset.mem_univ e₁) e₂ (Finset.mem_univ e₂) hne (u + t)
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨L', hL'_map, _, _, hL'_mem, _, _⟩ :=
        exists_strict_sorted_events_of_isSimpleDisjointOn hclean_M' (fun e s ↦ μ e.val (s + t))
      have hs₀_sub_mem : (s₀ - t, e₀) ∈ L' := by
        rw [hL'_mem]
        refine ⟨Finset.mem_univ e₀, ⟨sub_pos.mpr hs₀_Ioc.1, sub_le_iff_le_add'.mpr hs₀_Ioc.2⟩, ?_⟩
        rw [hM'_single e₀ (s₀ - t) (sub_pos.mpr hs₀_Ioc.1), sub_add_cancel]
        exact hs₀_mass
      have hshift_eq : chronologicalEdges Finset.univ M' 0 t₂ (fun e s ↦ μ e.val (s + t)) =
          chronologicalEdges Finset.univ M t T (fun e s ↦ μ e.val s) := by
        dsimp [T]
        exact chronologicalEdges_shift_Ioc (t₁ := t) (t₂ := t₂) Finset.univ M
          (fun e _ ↦ hclean_tT.2.1 e (Finset.mem_univ e))
          (fun e s ↦ μ e.val s)
      let φ := chronologicalEdges Finset.univ M t T (fun e s ↦ μ e.val s)
      have hp_mem : (e₀.val, μ e₀ s₀) ∈ φ := by
        dsimp [φ]
        rw [← hshift_eq, hL'_map, List.mem_map]
        refine ⟨(s₀ - t, e₀), hs₀_sub_mem, ?_⟩
        simp [sub_add_cancel]
      have hdrop_φ := sum_sq_sub_applyUpdates_ge_of_cross hμ₀_pos hμ₀_half hab
        (fun p hp ↦ by
          obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
          exact hμ e.val s)
        (fun p hp ↦ by
          obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
          rcases e with ⟨e_val, he_adj⟩
          induction e_val using Sym2.ind with
          | _ a₁ a₂ => exact ⟨a₁, a₂, he_adj, rfl⟩)
        hsplit
        ⟨(e₀.val, μ e₀ s₀), hp_mem, u₀, w₀, rfl, Or.inl ⟨hu₀, hw₀⟩⟩
      have hδE_le : δE ≤ 2 * μ₀ * (1 - μ₀) * (b - a) ^ 2 := by
        dsimp [δE, n]
        have hsq : (ε / (Fintype.card V : ℝ)) ^ 2 ≤ (b - a) ^ 2 := by
          have : 0 ≤ ε / (Fintype.card V : ℝ) := div_nonneg hε.le hn_pos.le
          nlinarith
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      refine ⟨T, htT, ?_⟩
      rw [hη_cocycle ht htT]
      dsimp [W] at hdrop_φ ⊢
      linarith
    choose nextT hnextT_le hnextT_drop using hstep_drop
    let tSeq : ℕ → ℝ := Nat.rec 0 fun _ prev ↦
      if hprev : 0 ≤ prev then nextT prev hprev else prev
    have htSeq_nonneg : ∀ k : ℕ, 0 ≤ tSeq k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        dsimp [tSeq]
        rw [dite_eq_left ih]
        exact ih.trans (hnextT_le (tSeq k) ih)
    have htSeq_drop : ∀ k : ℕ, W (η (tSeq k)) ≤ W (η 0) - (k : ℝ) * δE := by
      intro k
      induction k with
      | zero => simp [tSeq]
      | succ k ih =>
        have hk := htSeq_nonneg k
        have hstep : tSeq (k + 1) = nextT (tSeq k) hk := by
          dsimp [tSeq]
          rw [dite_eq_left hk]
        rw [hstep]
        have h1 := hnextT_drop (tSeq k) hk
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (W (η 0) / δE)
    have hlt0 : W (η (tSeq k)) < 0 := by
      have hmul : W (η 0) < (k : ℝ) * δE := (div_lt_iff₀ hδE_pos).mp hk
      linarith [htSeq_drop k]
    have hnonnegW : 0 ≤ W (η (tSeq k)) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀, hosc₀⟩ := hex_small_osc hε
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := ht₀.trans ht
  rw [hη_eq ht_nonneg, Real.dist_eq, abs_lt]
  have hmax_le := hmax_anti ht₀ ht
  have hmin_ge := hmin_mono ht₀ ht
  have h_eta_low : minVal (η t) ≤ η t v := Finset.inf'_le (η t) (Finset.mem_univ v)
  have h_eta_high : η t v ≤ maxVal (η t) := Finset.le_sup' (η t) (Finset.mem_univ v)
  obtain ⟨havg_low, havg_high⟩ := hbounds ht_nonneg
  constructor <;> linarith

/-- Almost-sure consensus on finite connected graphs (Lemma 2.5): for a
continuous-time averaging process on a finite connected graph `G` with Poisson edge clocks of
rate `r > 0` and weights `μ e s ∈ [μ₀, 1 - μ₀]` (`0 < μ₀ ≤ 1/2`), almost surely every vertex
value converges to the initial sample mean `(1 / |V|) ∑ u, η₀ u` as `t → ∞`. -/
theorem tendsto_avgProcess_finite_ae {V Ω : Type*} [MeasurableSpace Ω] [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ}
    (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀))
    (η₀ : V → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ v : V,
      Filter.Tendsto (fun t : ℝ ↦ avgProcess G d r μ (fun e ↦ N e ω) t (fun u ↦ η₀ u ω) v)
        Filter.atTop (nhds ((∑ u : V, η₀ u ω) / (Fintype.card V : ℝ))) := by
  classical
  have hae_clean : ∀ᵐ ω ∂P,
      ∀ n : ℕ, IsSimpleDisjointOn Finset.univ (fun e ↦ N e ω) (Set.Ioc 0 (n : ℝ)) := by
    rw [ae_all_iff]
    intro n
    exact hN.ae_isSimpleDisjointOn_Ioc hr.le le_rfl (Nat.cast_nonneg n) Finset.univ
  filter_upwards [hae_clean, hN.ae_forall_edge_unbounded_arrivals hr] with ω hclean hunb v
  refine tendsto_avgProcess_finite_of_forall_edge_rings hconn hG hr.le
    hμ₀_pos hμ₀_half hμ hclean (fun t e ht ↦ ?_) (fun u ↦ η₀ u ω) v
  obtain ⟨q, hq⟩ := exists_rat_gt t
  have hq_nonneg : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (ht.trans hq.le)
  exact lt_of_lt_of_le (hunb e q hq_nonneg) (measure_mono (Set.Ioi_subset_Ioi hq.le))

end FiniteGraphConsensus

end Papers.arxiv_2408_06859
end
