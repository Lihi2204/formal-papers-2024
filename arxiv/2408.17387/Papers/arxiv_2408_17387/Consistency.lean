module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17387.JointKG
public import Papers.arxiv_2408_17387.UniformConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Asymptotic Consistency of Joint Knowledge Gradient (Section 3.1 & Appendix A.4)

Formalizes Appendix A.4 and Theorem 3.2 (`thm:jointkg-consistency` /
`thm:app-jointkg-consistent`, Theorem A.17) of `arXiv:2408.17387v1`: `advantageVar` and
`claim_advantage_tail_bound` (Claim L1258–1260); `tendsto_uniform_twoStageCrossCov_sub_zero`,
`limitCovConst`, `twoStageCov_limitCov_eq_const_ae_simultaneous`, and `exists_limitCov_const`
(Prop. A.14, `thm:app-kbar-constant`); `limitMeanOffset`, `twoStageObj_eq_limitMean_add_const_ae`,
`exists_limitMean_offset_pointwise`, `twoStageObj_eq_limitMean_add_const_ae_simultaneous`, and
`exists_limitMean_offset_simultaneous` (Props. A.15–A.16,
`thm:app-fbar-minus-mubar-const-pointwise` and `thm:app-fbar-minus-mubar-const-simultaneous`, via a
countable family of Borel policies on compact metric spaces); and `jointKG_consistency_ae`,
`jointKG_consistency_in_mean`, `jointKG_consistency_integral`, and
`jointKG_consistency_optRecommendation`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory symmDiff

/-! ### Private Standard-Normal Tail and Countable Policy Approximation Helpers -/

section PrivateHelpers

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : P {ω | p ω} = 1 :=
  let hc := ae_iff.mp h
  (prob_compl_eq_zero_iff₀ (NullMeasurableSet.of_null hc).of_compl).mp hc

private lemma gaussianReal_zero_one_real_Ioi_pos (R : ℝ) :
    0 < (gaussianReal 0 1).real (Set.Ioi R) := by
  have hsupp : Function.support (gaussianPDF 0 1) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
  have hpos : 0 < (gaussianReal 0 1) (Set.Ioi R) := by
    rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
      hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

private lemma gaussianReal_zero_one_real_affine_gt (a b δ : ℝ) (hb : b ≠ 0) :
    (gaussianReal 0 1).real {z : ℝ | δ < a + b * z} =
      (gaussianReal 0 1).real (Set.Ioi ((δ - a) / |b|)) := by
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · have hset : {z : ℝ | δ < a + b * z} = (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi ((δ - a) / |b|) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, abs_of_neg hb_neg,
        div_lt_iff₀ (neg_pos.mpr hb_neg)]; constructor <;> intro h <;> linarith
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [hset, Measure.real, Measure.real]; congr 1
    rw [← Measure.map_apply measurable_neg measurableSet_Ioi, hmap]
  · rw [show {z : ℝ | δ < a + b * z} = Set.Ioi ((δ - a) / |b|) by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
      constructor <;> intro h <;> linarith]

private noncomputable def policyOfList {Y U : Type*} {D_Y : Set Y} {ℬ : Set (Set U)}
    (y₀ : Y) : List (D_Y × Finset ℬ) → U → Y
  | [] => fun _ ↦ y₀
  | (y, F) :: rest => fun u ↦
      @ite _ (u ∈ ⋃ B ∈ F, (B.1 : Set U)) (Classical.dec _) y.1 (policyOfList y₀ rest u)

private lemma measurable_policyOfList {Y U : Type*} [MeasurableSpace Y] [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {D_Y : Set Y} {ℬ : Set (Set U)}
    (hℬ : ∀ B ∈ ℬ, IsOpen B) (y₀ : Y) :
    ∀ L : List (D_Y × Finset ℬ), Measurable (policyOfList y₀ L)
  | [] => measurable_const
  | (_, F) :: rest =>
      Measurable.ite (MeasurableSet.biUnion F.countable_toSet fun B _ ↦ (hℬ B.1 B.2).measurableSet)
        measurable_const (measurable_policyOfList hℬ y₀ rest)

private lemma dist_policyOfList_lt {Y U : Type*} [MetricSpace Y] {D_Y : Set Y} {ℬ : Set (Set U)}
    (y₀ : Y) (z : Y) (r : ℝ) (u : U) :
    ∀ L : List (D_Y × Finset ℬ), (∃ p ∈ L, u ∈ ⋃ B ∈ p.2, (B.1 : Set U)) →
      (∀ p ∈ L, u ∈ (⋃ B ∈ p.2, (B.1 : Set U)) → dist z p.1.1 < r) →
      dist z (policyOfList y₀ L u) < r
  | [], ⟨_, hp, _⟩, _ => absurd hp List.not_mem_nil
  | (y, F) :: rest, ⟨p, hp, hpu⟩, hall => by
      dsimp only [policyOfList]; split_ifs with hu
      · exact hall (y, F) (List.mem_cons_self ..) hu
      · rcases List.mem_cons.mp hp with rfl | hp_rest
        · exact absurd hpu hu
        · exact dist_policyOfList_lt y₀ z r u rest ⟨p, hp_rest, hpu⟩
            fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)

private lemma exists_finset_basis_symmDiff_lt {U : Type*} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    {ℬ : Set (Set U)} (hℬ_count : ℬ.Countable) (hℬ_basis : IsTopologicalBasis ℬ)
    {E : Set U} (hE : MeasurableSet E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset ℬ, ν (E ∆ ⋃ B ∈ F, (B.1 : Set U)) < δ := by
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨V, hV, _, hVE⟩ := hE.exists_isOpen_symmDiff_lt (μ := ν) (measure_ne_top ν E) hhalf.ne'
  have hopen : ∃ F : Finset ℬ,
      (⋃ B ∈ F, (B.1 : Set U)) ⊆ V ∧ ν (V \ ⋃ B ∈ F, (B.1 : Set U)) < δ / 2 := by
    let S : Set ℬ := {B : ℬ | B.1 ⊆ V}
    by_cases hS : S.Nonempty
    · have : Countable ℬ := hℬ_count.to_subtype
      obtain ⟨e, he⟩ := (Set.to_countable S).exists_eq_range hS
      let A : ℕ → Set U := fun n ↦ ⋃ j ∈ Finset.range n, (e j).1
      have hA_sub : ∀ n, A n ⊆ V := fun n u hu ↦ by
        simp only [A, Set.mem_iUnion] at hu; obtain ⟨j, _, hj⟩ := hu
        exact (show e j ∈ S by rw [he]; exact Set.mem_range_self j) hj
      have hinter : (⋂ n : ℕ, (V \ A n)) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        obtain ⟨B, hB, huB, hBV⟩ := hℬ_basis.exists_subset_of_mem_open (Set.mem_iInter.mp hu 0).1 hV
        obtain ⟨j, hj⟩ := (he ▸ hBV : (⟨B, hB⟩ : ℬ) ∈ Set.range e)
        exact (Set.mem_iInter.mp hu (j + 1)).2 <| Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), by simpa [hj] using huB⟩⟩
      have htend : Tendsto (fun n ↦ ν (V \ A n)) atTop (𝓝 0) := by
        simpa [Function.comp_def, hinter] using tendsto_measure_iInter_atTop (μ := ν)
          (s := fun n ↦ V \ A n)
          (fun n ↦ (hV.measurableSet.diff
            (isOpen_biUnion fun j _ ↦ hℬ_basis.isOpen (e j).2).measurableSet).nullMeasurableSet)
          (fun m n hmn ↦ Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun j hj ↦
            Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn)))
          ⟨0, measure_ne_top ν _⟩
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hhalf)).exists
      have heq : (⋃ B ∈ (Finset.range n).image e, (B.1 : Set U)) = A n := by ext u; simp [A]
      exact ⟨(Finset.range n).image e, heq ▸ hA_sub n, heq ▸ hn⟩
    · have hV_empty : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        let ⟨B, hB, _, hBV⟩ := hℬ_basis.exists_subset_of_mem_open hu hV; hS ⟨⟨B, hB⟩, hBV⟩
      exact ⟨∅, by simp [hV_empty], by simpa [hV_empty] using hhalf⟩
  obtain ⟨F, hFV, hVA⟩ := hopen; refine ⟨F, ?_⟩
  let A : Set U := ⋃ B ∈ F, (B.1 : Set U)
  have hsub : E ∆ A ⊆ V ∆ E ∪ (V \ A) := by
    rw [symmDiff_comm V E, show V \ A = V ∆ A by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr hFV, Set.union_empty]]
    exact symmDiff_triangle E V A
  calc ν (E ∆ A) ≤ ν (V ∆ E) + ν (V \ A) := (measure_mono hsub).trans (measure_union_le _ _)
    _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hVE hVA
    _ = δ := ENNReal.add_halves δ

private lemma exists_policyOfList_tendsto_ae {Y U : Type*}
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] {D_Y : Set Y} (hD_dense : Dense D_Y)
    {ℬ : Set (Set U)} (hℬ_count : ℬ.Countable) (hℬ_basis : IsTopologicalBasis ℬ)
    (y₀ : Y) {g : U → Y} (hg : Measurable g) :
    ∃ L : ℕ → List (D_Y × Finset ℬ),
      ∀ᵐ u ∂ν, Tendsto (fun m ↦ policyOfList y₀ (L m) u) atTop (𝓝 (g u)) := by
  have hstep : ∀ m : ℕ, ∃ (L : List (D_Y × Finset ℬ)) (Bad : Set U),
      ν Bad ≤ (1 / 2 : ℝ≥0∞) ^ m ∧
      ∀ u, u ∉ Bad → dist (g u) (policyOfList y₀ L u) < 1 / (m + 1 : ℝ) := fun m ↦ by
    set r : ℝ := 1 / (m + 1 : ℝ); have hr : 0 < r := by positivity
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun y : D_Y ↦ Metric.ball y.1 r) (fun _ ↦ Metric.isOpen_ball) fun z _ ↦ by
        obtain ⟨y, hd, hy⟩ := Metric.dense_iff.mp hD_dense z r hr
        exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [Metric.mem_ball, dist_comm] using hd⟩
    let ys : List D_Y := S.toList
    have hys_pos : 0 < ys.length := by
      have hm := hS (Set.mem_univ y₀); simp only [Set.mem_iUnion] at hm
      obtain ⟨y, hyS, _⟩ := hm; exact List.length_pos_of_mem (Finset.mem_toList.mpr hyS)
    let k : ℕ := ys.length; let B_raw : Fin k → Set U := fun i ↦ g ⁻¹' Metric.ball (ys.get i).1 r
    let δ : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ m / (k : ℝ≥0∞)
    have hδ_pos : 0 < δ :=
      ENNReal.div_pos (ENNReal.pow_ne_zero (by norm_num) m) (ENNReal.natCast_ne_top k)
    choose F hF using fun i : Fin k ↦ exists_finset_basis_symmDiff_lt ν hℬ_count hℬ_basis
      (hg Metric.isOpen_ball.measurableSet) hδ_pos
    let L : List (D_Y × Finset ℬ) := List.ofFn fun i : Fin k ↦ (ys.get i, F i)
    refine ⟨L, ⋃ i : Fin k, (B_raw i ∆ ⋃ B ∈ F i, (B.1 : Set U)), ?_, fun u hu ↦ ?_⟩
    · calc ν (⋃ i : Fin k, (B_raw i ∆ ⋃ B ∈ F i, (B.1 : Set U)))
          ≤ ∑ i : Fin k, ν (B_raw i ∆ ⋃ B ∈ F i, (B.1 : Set U)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ ↦ (hF i).le
        _ = (1 / 2 : ℝ≥0∞) ^ m := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hys_pos.ne') (ENNReal.natCast_ne_top k)]
    · have hu_iff : ∀ i : Fin k, u ∈ (⋃ B ∈ F i, (B.1 : Set U)) ↔ u ∈ B_raw i := fun i ↦ by
        have hnot : u ∉ B_raw i ∆ ⋃ B ∈ F i, (B.1 : Set U) :=
          fun h ↦ hu (Set.mem_iUnion.mpr ⟨i, h⟩)
        rw [Set.mem_symmDiff] at hnot; tauto
      have hm := hS (Set.mem_univ (g u)); simp only [Set.mem_iUnion] at hm
      obtain ⟨y, hyS, hyb⟩ := hm
      obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hyS)
      rw [← hi₀] at hyb
      refine dist_policyOfList_lt y₀ (g u) r u L
        ⟨(ys.get i₀, F i₀), List.mem_ofFn.mpr ⟨i₀, rfl⟩, (hu_iff i₀).mpr hyb⟩
        fun p hp hpu ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact (hu_iff i).mp hpu
  choose L Bad hBad_le hBad_dist using hstep
  have htsum_ne_top : (∑' m : ℕ, ν (Bad m)) ≠ ∞ := ne_of_lt <| lt_of_le_of_lt
    (tsum_le_tsum hBad_le) (by
      rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (by norm_num)))
  refine ⟨L, ?_⟩
  filter_upwards [ae_eventually_notMem htsum_ne_top] with u hu
  rw [Metric.tendsto_atTop]; intro r hr
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hu
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hr
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h1 : dist (policyOfList y₀ (L m) u) (g u) < 1 / (m + 1 : ℝ) := by
    rw [dist_comm]; exact hBad_dist m u (hN₁ m (le_of_max_le_left hm))
  exact h1.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (le_of_max_le_right hm))) hN₂)

end PrivateHelpers

/-! ### Innovation Advantage Variable and Limiting Constants -/

section CoreDefs

section LimitConstDefs

variable {X Y U Ω : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  [CompactSpace Y] [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U]

/-- Constant value $c_1(\omega) = \bar{k}^\infty(x_0, y_0; x_0, y_0)(\omega)$ of the limiting
two-stage covariance at a fixed basepoint $(x_0, y_0)$. -/
noncomputable def limitCovConst (ν : Measure U) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (f : Ω → C(X × Y × U, ℝ))
    (x₀ : X) (y₀ : Y) (ω : Ω) : ℝ :=
  twoStageCov ν (limitCov P ℱ f ω) x₀ x₀ (fun _ ↦ y₀) (fun _ ↦ y₀)

theorem limitCovConst_def (ν : Measure U) {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (f : Ω → C(X × Y × U, ℝ)) (x₀ : X) (y₀ : Y) (ω : Ω) :
    limitCovConst ν ℱ P f x₀ y₀ ω =
      twoStageCov ν (limitCov P ℱ f ω) x₀ x₀ (fun _ ↦ y₀) (fun _ ↦ y₀) := by rfl

/-- Random offset $c_2(\omega) = \bar{f}(x_0, y_0)(\omega) - \bar{\mu}^\infty(x_0, y_0)(\omega)$
between $\bar{f}$ and $\bar{\mu}^\infty$ at a fixed basepoint $(x_0, y_0)$. -/
noncomputable def limitMeanOffset (ν : Measure U) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (f : Ω → C(X × Y × U, ℝ))
    (x₀ : X) (y₀ : Y) (ω : Ω) : ℝ :=
  twoStageObj ν (f ω) x₀ (fun _ ↦ y₀) - twoStageObj ν (limitMean P ℱ f ω) x₀ (fun _ ↦ y₀)

theorem limitMeanOffset_def (ν : Measure U) {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (f : Ω → C(X × Y × U, ℝ)) (x₀ : X) (y₀ : Y) (ω : Ω) :
    limitMeanOffset ν ℱ P f x₀ y₀ ω =
      twoStageObj ν (f ω) x₀ (fun _ ↦ y₀) -
        twoStageObj ν (limitMean P ℱ f ω) x₀ (fun _ ↦ y₀) := by rfl

end LimitConstDefs

section LimitConstMeas

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

theorem measurable_limitCovConst (ν : Measure U) [IsProbabilityMeasure ν] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (f : Ω → C(X × Y × U, ℝ)) (x₀ : X) (y₀ : Y) :
    Measurable[mΩ] (limitCovConst ν ℱ P f x₀ y₀) := by
  rw [show limitCovConst ν ℱ P f x₀ y₀ =
      (twoStageCovCLM ν x₀ x₀ (fun _ ↦ y₀) (fun _ ↦ y₀) measurable_const measurable_const) ∘
        (limitCov P ℱ f) by
    ext ω; rw [Function.comp_apply, twoStageCovCLM_apply, limitCovConst_def]]
  exact ((twoStageCovCLM ν x₀ x₀ (fun _ ↦ y₀) (fun _ ↦ y₀) measurable_const
    measurable_const).continuous.comp_stronglyMeasurable
    ((stronglyMeasurable_limitCov P ℱ f).mono (iSup_le fun n ↦ ℱ.le n))).measurable

theorem measurable_limitMeanOffset (ν : Measure U) [IsProbabilityMeasure ν]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f) (x₀ : X) (y₀ : Y) :
    Measurable[mΩ] (limitMeanOffset ν ℱ P f x₀ y₀) := by
  have h1 : Measurable[mΩ] (fun ω ↦ twoStageObj ν (f ω) x₀ (fun _ ↦ y₀)) := by
    simpa only [Function.comp_def, twoStageObjCLM_apply] using
      (twoStageObjCLM ν x₀ (fun _ ↦ y₀) measurable_const).continuous.measurable.comp hf_meas
  have h2 : Measurable[mΩ] (fun ω ↦ twoStageObj ν (limitMean P ℱ f ω) x₀ (fun _ ↦ y₀)) := by
    simpa only [Function.comp_def, twoStageObjCLM_apply] using
      ((twoStageObjCLM ν x₀ (fun _ ↦ y₀) measurable_const).continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_limitMean P ℱ f).mono (iSup_le fun n ↦ ℱ.le n))).measurable
  rw [show limitMeanOffset ν ℱ P f x₀ y₀ =
      (fun ω ↦ twoStageObj ν (f ω) x₀ (fun _ ↦ y₀)) -
        (fun ω ↦ twoStageObj ν (limitMean P ℱ f ω) x₀ (fun _ ↦ y₀)) by
    ext ω; exact limitMeanOffset_def ..]
  exact h1.sub h2

variable [Nonempty X] [Nonempty Y]

/-- One-step innovation advantage variable
$w_{\tilde{x}}^n(x', g') = \overline{\mu_{n+1}'}(x', g') - \overline{\mu_{n+1}'}(x^{*n}, g^{*n})$
after a hypothesized noisy observation `hypObs f ε n xCand`. -/
noncomputable def advantageVar (ν : Measure U) [IsProbabilityMeasure ν]
    (μ₀ : C(X × Y × U, ℝ)) (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ)
    (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ)
    (xCand : X × Y × U) (x' : X) (g' : U → Y) (ω : Ω) : ℝ :=
  let μn := krigingMean μ₀ k₀ σ f xDesign ε n ω
  let kn := krigingCov k₀ σ xDesign n ω
  let μ' := krigingMeanStep μn kn (σ ^ 2) xCand (hypObs f ε n xCand ω)
  twoStageObj ν μ' x' g' - twoStageObj ν μ' (optDesign ν μn) (fun u ↦ optPolicy ν (μn, u))

theorem advantageVar_def (ν : Measure U) [IsProbabilityMeasure ν]
    (μ₀ : C(X × Y × U, ℝ)) (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ)
    (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ)
    (xCand : X × Y × U) (x' : X) (g' : U → Y) (ω : Ω) :
    advantageVar ν μ₀ k₀ σ f xDesign ε n xCand x' g' ω =
      let μn := krigingMean μ₀ k₀ σ f xDesign ε n ω
      let kn := krigingCov k₀ σ xDesign n ω
      let μ' := krigingMeanStep μn kn (σ ^ 2) xCand (hypObs f ε n xCand ω)
      twoStageObj ν μ' x' g' -
        twoStageObj ν μ' (optDesign ν μn) (fun u ↦ optPolicy ν (μn, u)) := by rfl

end LimitConstMeas

end CoreDefs

/-! ### Private Algebraic and Measurability Helpers for Appendix A.4 -/

section AdvantageHelpers

private lemma div_mul_sqrt_eq_div_sqrt (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (c / d) * Real.sqrt d = c / Real.sqrt d := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · have hsq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hd_pos.ne', hsq]; rw [Real.sq_sqrt hd_pos.le]

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure U) [IsProbabilityMeasure ν]

private lemma twoStageObj_krigingMeanStep (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) (v : ℝ)
    (x : X) {g : U → Y} (hg : Measurable g) :
    twoStageObj ν (krigingMeanStep μ k σSq xCand v) x g =
      twoStageObj ν μ x g +
        (twoStageCrossCov ν k x g xCand / (k (xCand, xCand) + σSq)) * (v - μ xCand) := by
  have heq : krigingMeanStep μ k σSq xCand v = μ + (v - μ xCand) • krigingWeight k σSq xCand := by
    ext t; simp only [krigingMeanStep_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]; ring
  have hw : twoStageObj ν (krigingWeight k σSq xCand) x g =
      twoStageCrossCov ν k x g xCand / (k (xCand, xCand) + σSq) := by
    rw [twoStageObj_def, twoStageCrossCov_def]; simp only [krigingWeight_apply]
    exact integral_div _ _
  rw [heq, twoStageObj_add ν _ _ x hg, twoStageObj_smul, hw, mul_comm]

private lemma measurable_twoStageCrossCov_const (x' : X) {g' : U → Y} (hg' : Measurable g')
    (xCand : X × Y × U) :
    Measurable (fun k : C((X × Y × U) × (X × Y × U), ℝ) ↦ twoStageCrossCov ν k x' g' xCand) := by
  have hF : StronglyMeasurable (fun p : C((X × Y × U) × (X × Y × U), ℝ) × U ↦
      p.1 ((x', g' p.2, p.2), xCand)) :=
    (continuous_eval.measurable.comp (measurable_fst.prodMk
      ((measurable_const.prodMk ((hg'.comp measurable_snd).prodMk measurable_snd)).prodMk
        measurable_const))).stronglyMeasurable
  simp_rw [twoStageCrossCov_def]; exact (hF.integral_prod_right' (ν := ν)).measurable

private lemma twoStageCov_eq_integral_twoStageCrossCov (K : C((X × Y × U) × (X × Y × U), ℝ))
    (x' x : X) {g' g : U → Y} (hg' : Measurable g') (hg : Measurable g) :
    twoStageCov ν K x' x g' g = ∫ u, twoStageCrossCov ν K x' g' (x, g u, u) ∂ν := by
  rw [twoStageCov_def, integral_integral_swap (integrable_eval_cov_prod ν K x' x hg' hg)]
  congr 1; ext u; rw [twoStageCrossCov_def]

private lemma stronglyMeasurable_twoStageObj_rec {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → C(X × Y × U, ℝ)} (hf : Measurable f) {xRec : Ω → X} (hx : Measurable xRec)
    {gRec : Ω → U → Y} (hg : Measurable (Function.uncurry gRec)) :
    StronglyMeasurable (fun ω ↦ twoStageObj ν (f ω) (xRec ω) (gRec ω)) := by
  have hF : StronglyMeasurable (fun p : Ω × U ↦
      f p.1 (xRec p.1, Function.uncurry gRec p, p.2)) :=
    (continuous_eval.measurable.comp ((hf.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk (hg.prodMk measurable_snd)))).stronglyMeasurable
  simp_rw [twoStageObj_def]; exact hF.integral_prod_right' (ν := ν)

variable [Nonempty X] [Nonempty Y]

private lemma measurable_twoStageCrossCov_opt (xCand : X × Y × U) :
    Measurable (fun q : C(X × Y × U, ℝ) × C((X × Y × U) × (X × Y × U), ℝ) ↦
      twoStageCrossCov ν q.2 (optDesign ν q.1) (fun u ↦ optPolicy ν (q.1, u)) xCand) := by
  let Q := C(X × Y × U, ℝ) × C((X × Y × U) × (X × Y × U), ℝ)
  have hF : StronglyMeasurable (fun p : Q × U ↦
      p.1.2 ((optDesign ν p.1.1, optPolicy ν (p.1.1, p.2), p.2), xCand)) :=
    (continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      ((((measurable_optDesign ν).comp (measurable_fst.comp measurable_fst)).prodMk
        (((measurable_optPolicy ν).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          measurable_snd)).prodMk measurable_const))).stronglyMeasurable
  simp_rw [twoStageCrossCov_def]; exact (hF.integral_prod_right' (ν := ν)).measurable

end AdvantageHelpers

/-! ### Appendix A.4 and Theorem 3.2 Consistency Proofs -/

section ConsistencyTheorems

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
  (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
  {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
  {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k)) {σ : ℝ}
  (hε_law : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
  (h_init : Indep (MeasurableSpace.comap f inferInstance ⊔
    ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
  (h_fε : IndepFun f (fun ω k ↦ ε k ω) P) (h_ε : iIndepFun ε P)
  (ν : Measure U) [IsProbabilityMeasure ν]
  (hadapt : ∀ k, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
  {n₀ : ℕ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
  (hopt : ∀ n ≥ n₀, ∀ᵐ ω ∂P,
    (⨆ xCand : X × Y × U, jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ
      f xDesign ε n xCand ω) - η n ≤
    jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
      (xDesign n ω) ω)

include hf hε_law h_init h_fε h_ε hadapt hη hopt

/-- For $\delta > 0$ and
$\rho_\delta^n = \delta^{-1} \sup_{\tilde{x}} \alpha_{\mathrm{jKG}}^n(\tilde{x})$, we have
$\rho_\delta^n \to 0$ a.s. and $P(w_{\tilde{x}}^n(x', g') > \delta \mid \mathcal{F}_n) \le
\rho_\delta^n$ a.s. for all $n, \tilde{x}, x'$ and measurable $g'$. -/
theorem claim_advantage_tail_bound {δ : ℝ} (hδ : 0 < δ) :
    let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
    let ρ : ℕ → Ω → ℝ := fun n ω ↦
      (⨆ xCand : X × Y × U, jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n xCand ω) / δ
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ ρ n ω) atTop (𝓝 0)) ∧
    ∀ (n : ℕ) (xCand : X × Y × U) (x' : X) (g' : U → Y), Measurable g' →
      P[{ω | δ < advantageVar ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
          xCand x' g' ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ≤ᵐ[P] ρ n := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let μ₀ := hf.meanContinuousMap; let k₀ := hf.covarianceContinuousMap
  have hk₀_psd := isSymmetricPSD_covarianceContinuousMap hf
  refine ⟨(tendsto_ae_iSup_jointKG_zero hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
      ν hadapt hη hopt).mono fun _ hω ↦ by simpa [zero_div] using hω.div_const δ,
    fun n xCand x' g' hg' ↦ ?_⟩
  let μn := krigingMean μ₀ k₀ σ f xDesign ε n; let kn := krigingCov k₀ σ xDesign n
  have hμn_m : Measurable[ℱ n] μn :=
    measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n fun k _ ↦ hadapt k
  have hkn_m : Measurable[ℱ n] kn :=
    measurable_krigingCov hℱ₀ hf_meas hx hε k₀ σ n fun k _ ↦ hadapt k
  let a : Ω → ℝ := fun ω ↦ twoStageObj ν (μn ω) x' g' - twoStageMax ν (μn ω)
  let C : Ω → ℝ := fun ω ↦ twoStageCrossCov ν (kn ω) x' g' xCand -
    twoStageCrossCov ν (kn ω) (optDesign ν (μn ω)) (fun u ↦ optPolicy ν (μn ω, u)) xCand
  let b : Ω → ℝ := fun ω ↦ C ω / (kn ω (xCand, xCand) + σ ^ 2)
  have ha_m : Measurable[ℱ n] a := by
    simpa only [Function.comp_def, Pi.sub_def, twoStageObjCLM_apply] using
      ((twoStageObjCLM ν x' g' hg').continuous.measurable.comp hμn_m).sub
        ((continuous_twoStageMax ν).measurable.comp hμn_m)
  have hb_m : Measurable[ℱ n] b :=
    (((measurable_twoStageCrossCov_const ν x' hg' xCand).comp hkn_m).sub
      ((measurable_twoStageCrossCov_opt ν xCand).comp (hμn_m.prodMk hkn_m))).div
      (((ContinuousMap.measurable_eval (xCand, xCand)).comp hkn_m).add measurable_const)
  have hadv_eq : ∀ ω, advantageVar ν hf.meanContinuousMap hf.covarianceContinuousMap σ f
      xDesign ε n xCand x' g' ω = a ω + b ω * ((f ω xCand + ε n ω) - μn ω xCand) := fun ω ↦ by
    rw [advantageVar_def]; dsimp only
    rw [hypObs_def, twoStageObj_krigingMeanStep ν _ _ (σ ^ 2) xCand _ x' hg',
      twoStageObj_krigingMeanStep ν _ _ (σ ^ 2) xCand _ _ (measurable_optPolicy_right ν _),
      twoStageObj_optDesign_optPolicy ν _]; dsimp only [a, b, C, μn, kn, μ₀, k₀]; ring
  have htail := condExp_indicator_gt_obs_eq_gaussianReal (X := fun _ ↦ xCand) (ℱ.le n) hf_meas
    hμn_m hkn_m (isSymmetricPSD_krigingCov hk₀_psd σ xDesign n)
    (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n
      fun k _ ↦ hadapt k) measurable_const (hε n) (hε_law n)
    (indep_noise_f_sup_seqFiltration hℱ₀ hf_meas hx hε h_init h_fε h_ε n fun k _ ↦ hadapt k)
    ha_m hb_m (measurable_const (a := δ))
  simp_rw [hadv_eq]
  filter_upwards [htail] with ω hω
  rw [hω, div_mul_sqrt_eq_div_sqrt (C ω)
    (add_nonneg ((isSymmetricPSD_krigingCov hk₀_psd σ xDesign n ω).diag_nonneg xCand)
      (sq_nonneg σ))]
  refine (gaussianReal_real_advantage_gt_le_jointKGDet_div ν (μn ω)
    (isSymmetricPSD_krigingCov hk₀_psd σ xDesign n ω) (sq_nonneg σ) xCand x' hg' hδ).trans ?_
  rw [← jointKG_def]
  exact div_le_div_of_nonneg_right
    (le_ciSup (bddAbove_range_jointKG ν μ₀ hk₀_psd σ f xDesign ε n ω) xCand) hδ.le

/-- Uniform convergence of the two-stage cross-covariance difference to zero on a single
probability-1 event simultaneously for all $x' \in X$ and all measurable $g' : U \to Y$. -/
theorem tendsto_uniform_twoStageCrossCov_sub_zero :
    ∀ᵐ ω ∂P, ∀ (x' : X) (g' : U → Y), Measurable g' →
      ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ xCand : X × Y × U,
        |twoStageCrossCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω) x' g' xCand -
          twoStageCrossCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω)
            (optDesign ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
              f xDesign ε n ω))
            (fun u ↦ optPolicy ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
              f xDesign ε n ω, u))
            xCand| < r := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let μ₀ := hf.meanContinuousMap; let k₀ := hf.covarianceContinuousMap
  have hk₀_psd := isSymmetricPSD_covarianceContinuousMap hf
  filter_upwards [tendsto_ae_iSup_jointKG_zero hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
      ν hadapt hη hopt,
    tendsto_ae_krigingMean_limitMean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt]
    with ω hKG hμ
  intro x' g' hg' r hr
  set M : ℝ := ‖limitMean P ℱ f ω‖ + 1; set S : ℝ := Real.sqrt (‖k₀‖ + σ ^ 2)
  set R : ℝ := (1 + 2 * M) * S / r; set p₀ : ℝ := (gaussianReal 0 1).real (Set.Ioi R)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hμ).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hKG.eventually (gt_mem_nhds (gaussianReal_zero_one_real_Ioi_pos R)))
  refine ⟨max N₁ N₂, fun n hn xCand ↦ ?_⟩
  set μn := krigingMean μ₀ k₀ σ f xDesign ε n ω; set kn := krigingCov k₀ σ xDesign n ω
  set C : ℝ := twoStageCrossCov ν kn x' g' xCand -
    twoStageCrossCov ν kn (optDesign ν μn) (fun u ↦ optPolicy ν (μn, u)) xCand
  by_contra hge; push Not at hge
  have hC_pos : 0 < |C| := lt_of_lt_of_le hr hge
  have hkn_psd : IsSymmetricPSD kn := isSymmetricPSD_krigingCov hk₀_psd σ xDesign n ω
  set d : ℝ := kn (xCand, xCand) + σ ^ 2
  have hd_pos : 0 < d := (add_nonneg (hkn_psd.diag_nonneg xCand) (sq_nonneg σ)).lt_of_ne' fun h ↦ by
    have hk0 : kn (xCand, xCand) = 0 := by linarith [hkn_psd.diag_nonneg xCand, sq_nonneg σ]
    have hz : ∀ (z : X) (q : U → Y), twoStageCrossCov ν kn z q xCand = 0 := fun z q ↦ by
      rw [twoStageCrossCov_def]; simp [hkn_psd.eq_zero_of_diag_eq_zero hk0]
    simp [C, hz] at hC_pos
  set s : ℝ := Real.sqrt d; have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_le : s ≤ S := Real.sqrt_le_sqrt <| by
    linarith [le_trans (le_abs_self _) (by simpa using kn.norm_coe_le_norm (xCand, xCand)),
      norm_krigingCov_le_prior hk₀_psd σ xDesign n ω]
  set a : ℝ := twoStageObj ν μn x' g' - twoStageMax ν μn; set b : ℝ := C / s
  have hM_nn : 0 ≤ M := by positivity
  have hμn_le : ‖μn‖ ≤ M := by
    linarith [hN₁ n (le_of_max_le_left hn), norm_sub_norm_le μn (limitMean P ℱ f ω)]
  have h1a_le : 1 - a ≤ 1 + 2 * M := by
    linarith [abs_twoStageObj_le_norm ν μn x' g', abs_twoStageMax_le_norm ν μn,
      neg_abs_le (twoStageObj ν μn x' g'), le_abs_self (twoStageMax ν μn)]
  have hthr_le : (1 - a) / |b| ≤ R := by
    rw [show |b| = |C| / s by rw [abs_div, abs_of_pos hs_pos], div_div_eq_mul_div]
    exact (div_le_div_of_nonneg_right
        (mul_le_mul h1a_le hs_le hs_pos.le (by linarith)) hC_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hr hge)
  have hp₀_le : p₀ ≤ (gaussianReal 0 1).real {z : ℝ | 1 < a + b * z} := by
    rw [gaussianReal_zero_one_real_affine_gt a b 1 (div_ne_zero (abs_pos.mp hC_pos) hs_pos.ne')]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hthr_le))
  have hmarkov : (gaussianReal 0 1).real {z : ℝ | 1 < a + b * z} ≤
      jointKGDet ν μn kn (σ ^ 2) xCand := by
    simpa only [one_mul, a, b, C, s, d] using
      mul_gaussianReal_real_advantage_gt_le_jointKGDet ν μn hkn_psd (sq_nonneg σ) xCand x' hg' 1
  have hle := le_ciSup (bddAbove_range_jointKG ν μ₀ hk₀_psd σ f xDesign ε n ω) xCand
  rw [jointKG_def] at hle; linarith [hN₂ n (le_of_max_le_right hn)]

/-- Simultaneous almost-sure constancy of the limiting two-stage covariance kernel: on a single
probability-1 event, $\bar{k}^\infty(x, g; x', g') = c_1$ for all $x, x' \in X$ and measurable
$g, g' : U \to Y$. -/
theorem twoStageCov_limitCov_eq_const_ae_simultaneous (x₀ : X) (y₀ : Y) :
    ∀ᵐ ω ∂P, ∀ (x x' : X) (g g' : U → Y), Measurable g → Measurable g' →
      twoStageCov ν (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω)
        x x' g g' =
      limitCovConst ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P f x₀ y₀ ω := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let μ₀ := hf.meanContinuousMap; let k₀ := hf.covarianceContinuousMap
  filter_upwards [tendsto_uniform_twoStageCrossCov_sub_zero hℱ₀ hf_meas hf hx hε hε_law h_init
      h_fε h_ε ν hadapt hη hopt,
    tendsto_ae_krigingCov_limitCov hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt,
    isSymmetricPSD_limitCov_ae hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt]
    with ω hcross hklim hkpsd
  set kInf := limitCov P ℱ f ω
  let kn : ℕ → C((X × Y × U) × (X × Y × U), ℝ) := fun n ↦ krigingCov k₀ σ xDesign n ω
  let μn : ℕ → C(X × Y × U, ℝ) := fun n ↦ krigingMean μ₀ k₀ σ f xDesign ε n ω
  let xStar : ℕ → X := fun n ↦ optDesign ν (μn n)
  let gStar : ℕ → U → Y := fun n u ↦ optPolicy ν (μn n, u)
  have hgStar : ∀ n, Measurable (gStar n) := fun n ↦ measurable_optPolicy_right ν (μn n)
  have hstep : ∀ (x' x : X) (g' g : U → Y), Measurable g' → Measurable g →
      Tendsto (fun n ↦ twoStageCov ν kInf x' x g' g - twoStageCov ν kInf (xStar n) x (gStar n) g)
        atTop (𝓝 0) := fun x' x g' g hg' hg ↦ by
    have hdiff_n : Tendsto (fun n ↦ twoStageCov ν (kn n) x' x g' g -
        twoStageCov ν (kn n) (xStar n) x (gStar n) g) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro r hr
      obtain ⟨N, hN⟩ := hcross x' g' hg' (r / 2) (half_pos hr)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, twoStageCov_eq_integral_twoStageCrossCov ν (kn n) x' x hg' hg,
        twoStageCov_eq_integral_twoStageCrossCov ν (kn n) (xStar n) x (hgStar n) hg]
      have hi : ∀ (z : X) (q : U → Y) (_ : Measurable q),
          Integrable (fun u ↦ twoStageCrossCov ν (kn n) z q (x, g u, u)) ν := fun z q hq ↦ by
        simpa only [twoStageCrossCov_def] using
          (integrable_eval_cov_prod ν (kn n) z x hq hg).integral_prod_right
      rw [← integral_sub (hi x' g' hg') (hi (xStar n) (gStar n) (hgStar n)), ← Real.norm_eq_abs]
      refine ((norm_integral_le_integral_norm _).trans <|
        (integral_mono ((hi x' g' hg').sub (hi (xStar n) (gStar n) (hgStar n))).norm
          (integrable_const (r / 2)) fun u ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.sub_apply, kn, xStar, gStar, μn, μ₀, k₀]
          exact (hN n hn (x, g u, u)).le).trans_eq (by simp)).trans_lt (half_lt_self hr)
    refine squeeze_zero_norm' (a := fun n ↦
        |twoStageCov ν (kn n) x' x g' g - twoStageCov ν (kn n) (xStar n) x (gStar n) g| +
        2 * ‖kn n - kInf‖) (Filter.Eventually.of_forall fun n ↦ ?_)
      (by simpa using hdiff_n.abs.add ((tendsto_iff_norm_sub_tendsto_zero.mp hklim).const_mul 2))
    rw [Real.norm_eq_abs]
    set d₁ := twoStageCov ν (kn n) x' x g' g - twoStageCov ν (kn n) (xStar n) x (gStar n) g
    set d₂ := twoStageCov ν (kn n) x' x g' g - twoStageCov ν kInf x' x g' g
    set d₃ := twoStageCov ν (kn n) (xStar n) x (gStar n) g -
      twoStageCov ν kInf (xStar n) x (gStar n) g
    rw [show twoStageCov ν kInf x' x g' g - twoStageCov ν kInf (xStar n) x (gStar n) g =
        (d₁ - d₂) + d₃ by dsimp only [d₁, d₂, d₃]; ring]
    linarith [abs_add_le (d₁ - d₂) d₃, abs_sub d₁ d₂,
      abs_twoStageCov_sub_le ν (kn n) kInf x' x hg' hg,
      abs_twoStageCov_sub_le ν (kn n) kInf (xStar n) x (hgStar n) hg]
  have hfirst : ∀ (x' x : X) (g' g : U → Y), Measurable g' → Measurable g →
      twoStageCov ν kInf x' x g' g = twoStageCov ν kInf x₀ x (fun _ ↦ y₀) g :=
    fun x' x g' g hg' hg ↦ sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (by
      simpa only [sub_zero, sub_sub_sub_cancel_right] using
        (hstep x' x g' g hg' hg).sub (hstep x₀ x (fun _ ↦ y₀) g measurable_const hg)))
  intro x x' g g' hg hg'
  rw [limitCovConst_def, hfirst x x' g g' hg hg',
    twoStageCov_symm ν kInf hkpsd.symm x₀ x' measurable_const hg',
    hfirst x' x₀ g' (fun _ ↦ y₀) hg' measurable_const]

/-- Existence of a measurable random variable $c_1 : \Omega \to \mathbb{R}$ such that for all
$x, x' \in X$ and measurable $g, g' : U \to Y$,
$P(\bar{k}^\infty(x, g; x', g') = c_1) = 1$. -/
theorem exists_limitCov_const :
    ∃ c₁ : Ω → ℝ, Measurable c₁ ∧
      ∀ (x x' : X) (g g' : U → Y), Measurable g → Measurable g' →
        P {ω | twoStageCov ν
          (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x x' g g' = c₁ ω} =
          1 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let x₀ : X := Classical.arbitrary X; let y₀ : Y := Classical.arbitrary Y
  exact ⟨limitCovConst ν ℱ P f x₀ y₀, measurable_limitCovConst ν ℱ P f x₀ y₀,
    fun x x' g g' hg hg' ↦ prob_eq_one_of_ae <|
      (twoStageCov_limitCov_eq_const_ae_simultaneous hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
        ν hadapt hη hopt x₀ y₀).mono fun _ hω ↦ hω x x' g g' hg hg'⟩

/-- Pointwise almost-sure equality of $\bar{f}$ and $\bar{\mu}^\infty$ up to `limitMeanOffset`. -/
theorem twoStageObj_eq_limitMean_add_const_ae (x₀ : X) (y₀ : Y) (x : X)
    {g : U → Y} (hg : Measurable g) :
    ∀ᵐ ω ∂P, twoStageObj ν (f ω) x g =
      twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g +
        limitMeanOffset ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P f x₀ y₀ ω := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let A : Ω → ℝ := fun ω ↦ twoStageObj ν (f ω) x g - twoStageObj ν (limitMean P ℱ f ω) x g
  let B : Ω → ℝ := fun ω ↦
    twoStageObj ν (f ω) x₀ (fun _ ↦ y₀) - twoStageObj ν (limitMean P ℱ f ω) x₀ (fun _ ↦ y₀)
  let Z : Ω → ℝ := fun ω ↦ A ω - B ω
  have hL2 : ∀ (z : X) (q : U → Y) (_ : Measurable q),
      MemLp (fun ω ↦ twoStageObj ν (f ω) z q - twoStageObj ν (limitMean P ℱ f ω) z q) 2 P :=
    fun z q hq ↦ by
      have hf_sm : AEStronglyMeasurable (fun ω ↦ twoStageObj ν (f ω) z q) P := by
        simpa only [Function.comp_def, twoStageObjCLM_apply] using
          (twoStageObjCLM ν z q hq).continuous.comp_aestronglyMeasurable
            hf.aestronglyMeasurable_continuousMap
      have hμ_sm : AEStronglyMeasurable (fun ω ↦ twoStageObj ν (limitMean P ℱ f ω) z q) P := by
        simpa only [Function.comp_def, twoStageObjCLM_apply] using
          ((twoStageObjCLM ν z q hq).continuous.comp_stronglyMeasurable
            ((stronglyMeasurable_limitMean P ℱ f).mono
              (iSup_le fun n ↦ ℱ.le n))).aestronglyMeasurable
      exact ((hf.memLp_continuousMap (p := 2) (by simp)).norm.mono' hf_sm
          (ae_of_all P fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_twoStageObj_le_norm ν (f ω) z q)).sub
        ((memLp_limitMean ℱ hf (p := 2) (by simp)).norm.mono' hμ_sm
          (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_twoStageObj_le_norm ν _ z q))
  have hA_L2 : MemLp A 2 P := hL2 x g hg; have hB_L2 : MemLp B 2 P := hL2 x₀ _ measurable_const
  have hAA := hA_L2.integrable_mul hA_L2; have hAB := hA_L2.integrable_mul hB_L2
  have hBA := hB_L2.integrable_mul hA_L2; have hBB := hB_L2.integrable_mul hB_L2
  have hce_zero : P[fun ω ↦ Z ω ^ 2 | ⨆ n, ℱ n] =ᵐ[P] 0 := by
    rw [show (fun ω ↦ Z ω ^ 2) = ((A * A - A * B) - B * A) + B * B by
      ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Z]; ring]
    filter_upwards [condExp_add ((hAA.sub hAB).sub hBA) hBB (⨆ n, ℱ n),
      condExp_sub (hAA.sub hAB) hBA (⨆ n, ℱ n), condExp_sub hAA hAB (⨆ n, ℱ n),
      condExp_twoStageCov_limitCov ν ℱ hf x x hg hg,
      condExp_twoStageCov_limitCov ν ℱ hf x x₀ hg (g' := fun _ ↦ y₀) measurable_const,
      condExp_twoStageCov_limitCov ν ℱ hf x₀ x (g := fun _ ↦ y₀) measurable_const hg,
      condExp_twoStageCov_limitCov ν ℱ hf x₀ x₀ (g := fun _ ↦ y₀) (g' := fun _ ↦ y₀)
        measurable_const measurable_const,
      twoStageCov_limitCov_eq_const_ae_simultaneous hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
        ν hadapt hη hopt x₀ y₀] with ω e1 e2 e3 c1 c2 c3 c4 hconst
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3]
    change P[fun ω ↦ A ω * A ω | ⨆ n, ℱ n] ω - P[fun ω ↦ A ω * B ω | ⨆ n, ℱ n] ω -
      P[fun ω ↦ B ω * A ω | ⨆ n, ℱ n] ω + P[fun ω ↦ B ω * B ω | ⨆ n, ℱ n] ω = 0
    rw [c1, c2, c3, c4, hconst x x g g hg hg, hconst x x₀ g (fun _ ↦ y₀) hg measurable_const,
      hconst x₀ x (fun _ ↦ y₀) g measurable_const hg,
      hconst x₀ x₀ (fun _ ↦ y₀) (fun _ ↦ y₀) measurable_const measurable_const]; ring
  have hint_zero : ∫ ω, Z ω ^ 2 ∂P = 0 := by
    rw [← integral_condExp (iSup_le fun n ↦ ℱ.le n), integral_congr_ae hce_zero]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
    (hA_L2.sub hB_L2).integrable_sq).mp hint_zero] with ω hω
  have hZ0 : Z ω = 0 := sq_eq_zero_iff.mp hω
  rw [limitMeanOffset_def]; dsimp only [Z, A, B] at hZ0; linarith

/-- Existence of a measurable random variable $c_2 : \Omega \to \mathbb{R}$ such that for all
$x \in X$ and measurable $g : U \to Y$,
$P(\bar{f}(x, g) = \bar{\mu}^\infty(x, g) + c_2) = 1$. -/
theorem exists_limitMean_offset_pointwise :
    ∃ c₂ : Ω → ℝ, Measurable c₂ ∧
      ∀ (x : X) (g : U → Y), Measurable g →
        P {ω | twoStageObj ν (f ω) x g =
          twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g +
            c₂ ω} = 1 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let x₀ : X := Classical.arbitrary X; let y₀ : Y := Classical.arbitrary Y
  exact ⟨limitMeanOffset ν ℱ P f x₀ y₀, measurable_limitMeanOffset ν ℱ P hf_meas x₀ y₀,
    fun x g hg ↦ prob_eq_one_of_ae (twoStageObj_eq_limitMean_add_const_ae hℱ₀ hf_meas hf hx hε
      hε_law h_init h_fε h_ε ν hadapt hη hopt x₀ y₀ x hg)⟩

/-- Simultaneous almost-sure equality of $\bar{f}$ and $\bar{\mu}^\infty$ up to `limitMeanOffset`
across all $x \in X$ and all measurable policies $g : U \to Y$. -/
theorem twoStageObj_eq_limitMean_add_const_ae_simultaneous (x₀ : X) (y₀ : Y) :
    ∀ᵐ ω ∂P, ∀ (x : X) (g : U → Y), Measurable g →
      twoStageObj ν (f ω) x g =
        twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g +
          limitMeanOffset ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P f x₀ y₀ ω := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  obtain ⟨D_X, hDX_count, hDX_dense⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨D_Y, hDY_count, hDY_dense⟩ := TopologicalSpace.exists_countable_dense Y
  let ℬ : Set (Set U) := TopologicalSpace.countableBasis U
  have hℬ_count := TopologicalSpace.countable_countableBasis U
  have hℬ_basis := TopologicalSpace.isBasis_countableBasis U
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := fun _ hB ↦ hℬ_basis.isOpen hB
  have : Countable D_X := hDX_count.to_subtype; have : Countable D_Y := hDY_count.to_subtype
  have : Countable ℬ := hℬ_count.to_subtype
  have hcount_ae : ∀ᵐ ω ∂P, ∀ p : D_X × List (D_Y × Finset ℬ),
      twoStageObj ν (f ω) p.1.1 (policyOfList y₀ p.2) =
        twoStageObj ν (limitMean P ℱ f ω) p.1.1 (policyOfList y₀ p.2) +
          limitMeanOffset ν ℱ P f x₀ y₀ ω :=
    ae_all_iff.mpr fun p ↦ twoStageObj_eq_limitMean_add_const_ae hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε ν hadapt hη hopt x₀ y₀ p.1.1 (measurable_policyOfList hℬ_open y₀ p.2)
  filter_upwards [hcount_ae] with ω hω
  intro x g hg
  choose dx hdx using fun m : ℕ ↦
    let ⟨z, hd, hz⟩ := Metric.dense_iff.mp hDX_dense x (1 / (m + 1 : ℝ)) (by positivity)
    (⟨⟨z, hz⟩, hd⟩ : ∃ z : D_X, dist z.1 x < 1 / (m + 1 : ℝ))
  have hdx_lim : Tendsto (fun m ↦ (dx m).1) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    exact ⟨N, fun m hm ↦ (hdx m).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)) hN)⟩
  obtain ⟨L, hL⟩ := exists_policyOfList_tendsto_ae ν hDY_dense hℬ_count hℬ_basis y₀ hg
  set h : C(X × Y × U, ℝ) := f ω - limitMean P ℱ f ω
  have hconst : ∀ m : ℕ, twoStageObj ν h (dx m).1 (policyOfList y₀ (L m)) =
      limitMeanOffset ν ℱ P f x₀ y₀ ω := fun m ↦ by
    rw [twoStageObj_sub ν _ _ _ (measurable_policyOfList hℬ_open y₀ (L m))]
    linarith [hω (dx m, L m)]
  have htend : Tendsto (fun m ↦ twoStageObj ν h (dx m).1 (policyOfList y₀ (L m))) atTop
      (𝓝 (twoStageObj ν h x g)) := by
    simp_rw [twoStageObj_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖h‖)
      (fun m ↦ (integrable_eval_policy ν h (dx m).1
        (measurable_policyOfList hℬ_open y₀ (L m))).aestronglyMeasurable)
      (integrable_const ‖h‖) (fun _ ↦ ae_of_all ν fun _ ↦ h.norm_coe_le_norm _) ?_
    filter_upwards [hL] with u hu
    exact (h.continuous.tendsto (x, g u, u)).comp
      (hdx_lim.prodMk_nhds (hu.prodMk_nhds tendsto_const_nhds))
  have heq : twoStageObj ν h x g = limitMeanOffset ν ℱ P f x₀ y₀ ω :=
    tendsto_nhds_unique htend (by simpa only [hconst] using tendsto_const_nhds)
  rw [twoStageObj_sub ν (f ω) (limitMean P ℱ f ω) x hg] at heq; linarith

/-- Existence of a measurable random variable $c_2 : \Omega \to \mathbb{R}$ such that
$P(\forall x \in X, \forall g : U \to Y \text{ measurable}, \bar{f}(x, g) =
\bar{\mu}^\infty(x, g) + c_2) = 1$. -/
theorem exists_limitMean_offset_simultaneous :
    ∃ c₂ : Ω → ℝ, Measurable c₂ ∧
      P {ω | ∀ (x : X) (g : U → Y), Measurable g →
        twoStageObj ν (f ω) x g =
          twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g +
            c₂ ω} = 1 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let x₀ : X := Classical.arbitrary X; let y₀ : Y := Classical.arbitrary Y
  exact ⟨limitMeanOffset ν ℱ P f x₀ y₀, measurable_limitMeanOffset ν ℱ P hf_meas x₀ y₀,
    prob_eq_one_of_ae (twoStageObj_eq_limitMean_add_const_ae_simultaneous hℱ₀ hf_meas hf hx hε
      hε_law h_init h_fε h_ε ν hadapt hη hopt x₀ y₀)⟩

/-- Almost-sure asymptotic consistency of joint knowledge gradient recommendations: for any
recommendations $(x^{*n}, g^{*n})$ maximizing $\bar{\mu}^n$ with measurable sample policies,
$\bar{f}(x^{*n}, g^{*n}) \to \sup_{x, g} \bar{f}(x, g)$ almost surely. -/
theorem jointKG_consistency_ae (xRec : ℕ → Ω → X) (gRec : ℕ → Ω → U → Y)
    (hgRec_meas : ∀ n ω, Measurable (gRec n ω))
    (hRec_opt : ∀ n ω,
      twoStageObj ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω) (xRec n ω) (gRec n ω) =
      twoStageMax ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ twoStageObj ν (f ω) (xRec n ω) (gRec n ω)) atTop
      (𝓝 (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1)) := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  filter_upwards [twoStageObj_eq_limitMean_add_const_ae_simultaneous hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε ν hadapt hη hopt (Classical.arbitrary X) (Classical.arbitrary Y),
    tendsto_ae_krigingMean_limitMean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt]
    with ω hsim hμ
  rw [← twoStageMax_eq_iSup_twoStageObj ν (f ω)]
  set xStar : X := optDesign ν (f ω); set gStar : U → Y := fun u ↦ optPolicy ν (f ω, u)
  have hgStar : Measurable gStar := measurable_optPolicy_right ν (f ω)
  have hgap : Tendsto (fun n ↦ twoStageMax ν (f ω) - twoStageObj ν (f ω) (xRec n ω) (gRec n ω))
      atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n ↦ sub_nonneg.mpr (twoStageObj_le_twoStageMax ν (f ω) (xRec n ω) (gRec n ω)
        (hgRec_meas n ω)))
      (fun n ↦ ?_) (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hμ).const_mul 2)
    set μn := krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω
    set μInf := limitMean P ℱ f ω
    have h1 := hsim xStar gStar hgStar
    have h2 := hsim (xRec n ω) (gRec n ω) (hgRec_meas n ω)
    have hopt_le : twoStageObj ν μn xStar gStar ≤ twoStageObj ν μn (xRec n ω) (gRec n ω) := by
      rw [hRec_opt n ω]; exact twoStageObj_le_twoStageMax ν μn xStar gStar hgStar
    have he1 : |twoStageObj ν μInf xStar gStar - twoStageObj ν μn xStar gStar| ≤ ‖μn - μInf‖ := by
      rw [norm_sub_rev]; exact abs_twoStageObj_sub_le ν μInf μn xStar hgStar
    have he2 := abs_twoStageObj_sub_le ν μn μInf (xRec n ω) (hgRec_meas n ω)
    rw [← twoStageObj_optDesign_optPolicy ν (f ω)]
    change twoStageObj ν (f ω) xStar gStar - twoStageObj ν (f ω) (xRec n ω) (gRec n ω) ≤
      2 * ‖μn - μInf‖
    linarith [le_abs_self (twoStageObj ν μInf xStar gStar - twoStageObj ν μn xStar gStar),
      le_abs_self (twoStageObj ν μn (xRec n ω) (gRec n ω) -
        twoStageObj ν μInf (xRec n ω) (gRec n ω))]
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := twoStageMax ν (f ω))).sub hgap

/-- $L^1$ (in-mean) asymptotic consistency of joint knowledge gradient recommendations: when
$(x^{*n}, g^{*n})$ are jointly measurable and maximize $\bar{\mu}^n$,
$\mathbb{E}[|\bar{f}(x^{*n}, g^{*n}) - \sup_{x, g} \bar{f}(x, g)|] \to 0$ as $n \to \infty$. -/
theorem jointKG_consistency_in_mean (xRec : ℕ → Ω → X) (gRec : ℕ → Ω → U → Y)
    (hxRec : ∀ n, Measurable (xRec n)) (hgRec : ∀ n, Measurable (Function.uncurry (gRec n)))
    (hgRec_meas : ∀ n ω, Measurable (gRec n ω))
    (hRec_opt : ∀ n ω,
      twoStageObj ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω) (xRec n ω) (gRec n ω) =
      twoStageMax ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω)) :
    Tendsto (fun n ↦ ∫ ω, |twoStageObj ν (f ω) (xRec n ω) (gRec n ω) -
      (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1)| ∂P)
      atTop (𝓝 0) := by
  let bound : Ω → ℝ := fun ω ↦
    2 * ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν (f ω) x g.1|
  have hbound_int : Integrable bound P := by
    simpa only [Real.rpow_one] using
      (integrable_iSup_abs_twoStageObj_rpow ν hf zero_le_one).const_mul 2
  have hmax_sm : AEStronglyMeasurable (fun ω ↦
      ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1) P := by
    simp_rw [← twoStageMax_eq_iSup_twoStageObj ν]
    exact (continuous_twoStageMax ν).comp_aestronglyMeasurable hf.aestronglyMeasurable_continuousMap
  have hdiff_sm : ∀ n, AEStronglyMeasurable (fun ω ↦
      |twoStageObj ν (f ω) (xRec n ω) (gRec n ω) -
        ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1|) P := fun n ↦ by
    simpa only [Pi.sub_def, Real.norm_eq_abs] using
      ((stronglyMeasurable_twoStageObj_rec ν hf_meas (hxRec n) (hgRec n)).aestronglyMeasurable.sub
        hmax_sm).norm
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence bound hdiff_sm hbound_int (f := fun _ ↦ (0 : ℝ))
    (fun n ↦ ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs, ← twoStageMax_eq_iSup_twoStageObj ν (f ω)]
      dsimp only [bound]; rw [iSup_abs_twoStageObj_eq_max ν (f ω)]
      have hmin := twoStageMin_le_twoStageObj ν (f ω) (xRec n ω) (gRec n ω) (hgRec_meas n ω)
      have hmax := twoStageObj_le_twoStageMax ν (f ω) (xRec n ω) (gRec n ω) (hgRec_meas n ω)
      rw [abs_of_nonpos (sub_nonpos.mpr hmax)]
      linarith [le_max_left (twoStageMax ν (f ω)) (-twoStageMin ν (f ω)),
        le_max_right (twoStageMax ν (f ω)) (-twoStageMin ν (f ω))])
    ((jointKG_consistency_ae hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν hadapt hη hopt
      xRec gRec hgRec_meas hRec_opt).mono fun ω hω ↦ by
      simpa only [sub_self, abs_zero] using (hω.sub (tendsto_const_nhds (x :=
        ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1))).abs)

/-- Convergence of expected values under joint knowledge gradient recommendations:
$\mathbb{E}[\bar{f}(x^{*n}, g^{*n})] \to \mathbb{E}[\sup_{x, g} \bar{f}(x, g)]$ as $n \to \infty$.
-/
theorem jointKG_consistency_integral (xRec : ℕ → Ω → X) (gRec : ℕ → Ω → U → Y)
    (hxRec : ∀ n, Measurable (xRec n)) (hgRec : ∀ n, Measurable (Function.uncurry (gRec n)))
    (hgRec_meas : ∀ n ω, Measurable (gRec n ω))
    (hRec_opt : ∀ n ω,
      twoStageObj ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω) (xRec n ω) (gRec n ω) =
      twoStageMax ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω)) :
    Tendsto (fun n ↦ ∫ ω, twoStageObj ν (f ω) (xRec n ω) (gRec n ω) ∂P) atTop
      (𝓝 (∫ ω, (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1) ∂P)) := by
  have hrec_int : ∀ n, Integrable (fun ω ↦ twoStageObj ν (f ω) (xRec n ω) (gRec n ω)) P := fun n ↦
    hf.integrable_continuousMap.norm.mono'
      (stronglyMeasurable_twoStageObj_rec ν hf_meas (hxRec n) (hgRec n)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_twoStageObj_le_norm ν (f ω) (xRec n ω) (gRec n ω))
  have hmax_int : Integrable (fun ω ↦
      ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1) P := by
    simp_rw [← twoStageMax_eq_iSup_twoStageObj ν]; exact integrable_twoStageMax_f ν hf
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (jointKG_consistency_in_mean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν hadapt hη hopt
      xRec gRec hxRec hgRec hgRec_meas hRec_opt))
  rw [Real.norm_eq_abs, ← integral_sub (hrec_int n) hmax_int]; exact abs_integral_le_integral_abs

/-- Almost-sure and $L^1$ (in-mean) consistency instantiated directly on the canonical measurable
recommendation selectors $(\mathrm{optDesign}(\mu_n), \mathrm{optPolicy}(\mu_n, \cdot))$ with no
auxiliary recommendation hypotheses. -/
theorem jointKG_consistency_optRecommendation :
    let μn : ℕ → Ω → C(X × Y × U, ℝ) :=
      krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε
    (∀ᵐ ω ∂P, Tendsto
      (fun n ↦ twoStageObj ν (f ω) (optDesign ν (μn n ω)) (fun u ↦ optPolicy ν (μn n ω, u)))
      atTop (𝓝 (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1))) ∧
    Tendsto (fun n ↦ ∫ ω,
      |twoStageObj ν (f ω) (optDesign ν (μn n ω)) (fun u ↦ optPolicy ν (μn n ω, u)) -
        (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν (f ω) x g.1)| ∂P)
      atTop (𝓝 0) := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let μn := krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε
  have hμn_m : ∀ n, Measurable[mΩ] (μn n) := fun n ↦
    (measurable_krigingMean hℱ₀ hf_meas hx hε hf.meanContinuousMap hf.covarianceContinuousMap σ n
      fun k _ ↦ hadapt k).mono (ℱ.le n) le_rfl
  exact ⟨jointKG_consistency_ae hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν hadapt hη hopt
      (fun n ω ↦ optDesign ν (μn n ω)) (fun n ω u ↦ optPolicy ν (μn n ω, u))
      (fun n ω ↦ measurable_optPolicy_right ν (μn n ω))
      (fun n ω ↦ twoStageObj_optDesign_optPolicy ν (μn n ω)),
    jointKG_consistency_in_mean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν hadapt hη hopt
      (fun n ω ↦ optDesign ν (μn n ω)) (fun n ω u ↦ optPolicy ν (μn n ω, u))
      (fun n ↦ (measurable_optDesign ν).comp (hμn_m n))
      (fun n ↦ (measurable_optPolicy ν).comp
        (((hμn_m n).comp measurable_fst).prodMk measurable_snd))
      (fun n ω ↦ measurable_optPolicy_right ν (μn n ω))
      (fun n ω ↦ twoStageObj_optDesign_optPolicy ν (μn n ω))⟩

end ConsistencyTheorems

end Papers.arxiv_2408_17387
