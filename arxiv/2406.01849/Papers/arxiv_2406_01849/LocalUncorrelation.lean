module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2406_01849.Conditioning

import PaperLib.Probability.Moments.TruncatedFirstMoment
import Papers.arxiv_2406_01849.DomainRigidity
import Papers.arxiv_2406_01849.LocalDeterminacy
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.ConditionalProbability

/-!
# Local Uncorrelation and Interval-Support Characterization of Independence

This module formalizes product-support identities for bivariate probability laws, local
rectangle-conditioned uncorrelation (`IsLocallyUncorrelated`), the characterization of stochastic
independence via local uncorrelation on order-connected marginal supports without moment or
atomlessness assumptions, and the positive joint Lebesgue density specialization on compact
rectangles (`arXiv:2406.01849`).

## Main declarations

* `support_subset_prod_support_map`, `support_map_prodMk_subset`, `support_prod_eq`,
  `support_map_prodMk_eq_of_indepFun`.
* `IsLocallyUncorrelated`, `isLocallyUncorrelated_def`, `isLocallyUncorrelated_iff`,
  `isLocallyUncorrelated_comm`, `condRectCov_singleton_left`, `condRectCov_singleton_right`,
  `isLocallyUncorrelated_iff_lt`, `isLocallyUncorrelated_iff_diam_le`,
  `isLocallyUncorrelated_of_indepFun`, `indepFun_iff_isLocallyUncorrelated`.
* `support_and_indepFun_iff_of_pos_jointDensity_on_Icc`.

## Source correspondence

* `arXiv:2406.01849`: Section 5 Part B (Theorem 7 and Remark 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Topological Support of Joint vs Product Measures -/

private lemma map_prodMk_fst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
  rw [Measure.map_map measurable_fst (hX.prodMk hY)]; rfl

private lemma map_prodMk_snd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
  rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

private lemma condSetMean_map_eq_integral_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) {A : Set ℝ} (hA : MeasurableSet A) :
    condSetMean (P.map X) A = (P[|X ⁻¹' A])[X] :=
  condSetMean_map P hX hA

section JointAndProductSupport

/-- For any Borel measure `P` on `ℝ × ℝ`, the topological support of `P` is contained in the
Cartesian product of the supports of its two coordinate marginals. -/
theorem support_subset_prod_support_map (P : Measure (ℝ × ℝ)) :
    Measure.support P ⊆ Measure.support (P.map Prod.fst) ×ˢ Measure.support (P.map Prod.snd) :=
  fun _ hp ↦ ⟨Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
    continuous_fst.continuousAt hp, Measure.mem_support_map_of_continuousAt
    measurable_snd.aemeasurable continuous_snd.continuousAt hp⟩

/-- For measurable real random variables `X, Y : Ω → ℝ`, the joint support of `(X, Y)` is contained
in the Cartesian product of the marginal supports of `X` and `Y`. -/
theorem support_map_prodMk_subset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    Measure.support (P.map (fun ω ↦ (X ω, Y ω))) ⊆
      Measure.support (P.map X) ×ˢ Measure.support (P.map Y) := by
  simpa only [map_prodMk_fst P hX hY, map_prodMk_snd P hX hY] using
    support_subset_prod_support_map (P.map (fun ω ↦ (X ω, Y ω)))

/-- The topological support of a binary product measure `P₁.prod P₂` on `ℝ × ℝ` (with `SFinite P₂`)
equals the Cartesian product `P₁.support ×ˢ P₂.support`. -/
theorem support_prod_eq (P₁ P₂ : Measure ℝ) [SFinite P₂] :
    Measure.support (P₁.prod P₂) = Measure.support P₁ ×ˢ Measure.support P₂ := by
  ext ⟨x, y⟩; simp only [Set.mem_prod, Measure.mem_support_iff_forall]
  refine ⟨fun hxy ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hx, hy⟩ W hW ↦ ?_⟩
  · have hpos := hxy (U ×ˢ Set.univ) (prod_mem_nhds hU Filter.univ_mem)
    rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (left_ne_zero_of_mul hpos.ne')
  · have hpos := hxy (Set.univ ×ˢ V) (prod_mem_nhds Filter.univ_mem hV)
    rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hpos.ne')
  · obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hW
    have hpos : 0 < (P₁.prod P₂) (U ×ˢ V) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos (hx U hU).ne' (hy V hV).ne'
    exact hpos.trans_le (measure_mono hsub)

/-- If measurable real random variables `X, Y : Ω → ℝ` are independent under a probability measure
`P`, then the support of their joint law equals the Cartesian product of their marginal supports. -/
theorem support_map_prodMk_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X)
    (hY : Measurable Y) :
    Measure.support (P.map (fun ω ↦ (X ω, Y ω))) =
      Measure.support (P.map X) ×ˢ Measure.support (P.map Y) := by
  rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, support_prod_eq]

end JointAndProductSupport

/-! ### 2. Local Uncorrelation and Equivalence with Independence on Interval Supports -/

section LocalUncorrelation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real random variables `X` and `Y` are locally uncorrelated under `P` if there exists a scale
`ε > 0` such that `condRectCov X Y [a, b] [c, d] P = 0` for every compact rectangle
`[a, b] × [c, d]` with `a ≤ b`, `c ≤ d`, `max (b - a) (d - c) ≤ ε`, and nonzero event probability
`P (rectEvent X Y [a, b] [c, d]) ≠ 0`. -/
def IsLocallyUncorrelated (X Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
    P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
    condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0

/-- Definitional unfolding of `IsLocallyUncorrelated`. -/
theorem isLocallyUncorrelated_def (X Y : Ω → ℝ) (P : Measure Ω) :
    IsLocallyUncorrelated X Y P =
      ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
        P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by rfl

/-- Equivalence characterization of `IsLocallyUncorrelated`. -/
@[simp, grind =]
theorem isLocallyUncorrelated_iff {X Y : Ω → ℝ} {P : Measure Ω} :
    IsLocallyUncorrelated X Y P ↔
      ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
        P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by rfl

/-- Symmetry of `IsLocallyUncorrelated` in `X` and `Y`. -/
theorem isLocallyUncorrelated_comm {X Y : Ω → ℝ} {P : Measure Ω} :
    IsLocallyUncorrelated X Y P ↔ IsLocallyUncorrelated Y X P := by
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b c d hab hcd hmax hpos ↦ by
    rw [condRectCov_comm]
    exact h c d a b hcd hab (max_comm (d - c) (b - a) ▸ hmax) (rectEvent_comm Y X _ _ ▸ hpos)⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b c d hab hcd hmax hpos ↦ by
      rw [condRectCov_comm]
      exact h c d a b hcd hab (max_comm (d - c) (b - a) ▸ hmax) (rectEvent_comm X Y _ _ ▸ hpos)⟩⟩

/-- Conditioning on a degenerate left singleton `{a}` yields vanishing rectangle covariance. -/
theorem condRectCov_singleton_left {X Y : Ω → ℝ} (hX : Measurable X) (a : ℝ) (B : Set ℝ)
    (P : Measure Ω) : condRectCov X Y {a} B P = 0 := by
  rw [condRectCov_def]; set μ : Measure Ω := P[|rectEvent X Y {a} B]
  rcases eq_zero_or_isProbabilityMeasure μ with h0 | hprob
  · simp [h0]
  · have hmeas : MeasurableSet (X ⁻¹' {a}ᶜ) := hX (measurableSet_singleton a).compl
    have hdisj : rectEvent X Y {a} B ∩ X ⁻¹' {a}ᶜ = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_rectEvent_iff, mem_singleton_iff, mem_preimage,
        mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun ⟨hxa, _⟩ ↦ hxa
    have hae : X =ᵐ[μ] fun _ ↦ a := (measure_eq_zero_iff_ae_notMem.mp (by
      rw [cond_apply' hmeas, hdisj, measure_empty, mul_zero])).mono fun _ hω ↦ not_not.mp hω
    have hmean : μ[X] = a := by rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hprod_ae : (fun ω ↦ (X ω - μ[X]) * (Y ω - μ[Y])) =ᵐ[μ] 0 :=
      hae.mono fun ω hω ↦ by simp [hω, hmean]
    rw [covariance, integral_congr_ae hprod_ae, Pi.zero_def, integral_zero]

/-- Conditioning on a degenerate right singleton `{c}` yields vanishing rectangle covariance. -/
theorem condRectCov_singleton_right {X Y : Ω → ℝ} (hY : Measurable Y) (A : Set ℝ) (c : ℝ)
    (P : Measure Ω) : condRectCov X Y A {c} P = 0 := by
  rw [condRectCov_comm]; exact condRectCov_singleton_left hY c A P

/-- Equivalence of `IsLocallyUncorrelated` with vanishing conditional covariance restricted to
strictly non-degenerate compact rectangles (`a < b` and `c < d`). -/
theorem isLocallyUncorrelated_iff_lt {X Y : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hY : Measurable Y) :
    IsLocallyUncorrelated X Y P ↔ ∃ ε > 0, ∀ a b c d : ℝ, a < b → c < d →
      max (b - a) (d - c) ≤ ε → P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by
  rw [isLocallyUncorrelated_iff]
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b c d hab hcd ↦ h a b c d hab.le hcd.le⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b c d hab hcd hmax hpos ↦ ?_⟩⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [Set.Icc_self]; exact condRectCov_singleton_left hX a (Set.Icc c d) P
  · rcases hcd.eq_or_lt with rfl | hcd_lt
    · rw [Set.Icc_self]; exact condRectCov_singleton_right hY (Set.Icc a b) c P
    · exact h a b c d hab_lt hcd_lt hmax hpos

private lemma diam_Icc_prod_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Metric.diam (Set.Icc a b ×ˢ Set.Icc c d) = max (b - a) (d - c) := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (le_max_of_le_left (sub_nonneg.mpr hab))
    fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le_max
        (abs_sub_le_iff.mpr ⟨sub_le_sub hp₁.1.2 hp₂.1.1, sub_le_sub hp₂.1.2 hp₁.1.1⟩)
        (abs_sub_le_iff.mpr ⟨sub_le_sub hp₁.2.2 hp₂.2.1, sub_le_sub hp₂.2.2 hp₁.2.1⟩)) ?_
  have hdist : dist (a, c) (b, d) = max (b - a) (d - c) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm a b, abs_sub_comm c d,
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
  exact hdist ▸ Metric.dist_le_diam_of_mem (Bornology.IsBounded.prod isCompact_Icc.isBounded
    isCompact_Icc.isBounded) ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩ ⟨⟨hab, le_rfl⟩, ⟨hcd, le_rfl⟩⟩

/-- Characterization of `IsLocallyUncorrelated` via `Metric.diam ([a, b] ×ˢ [c, d]) ≤ ε` with
respect to the canonical sup metric on `ℝ × ℝ`. -/
theorem isLocallyUncorrelated_iff_diam_le {X Y : Ω → ℝ} {P : Measure Ω} :
    IsLocallyUncorrelated X Y P ↔ ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      Metric.diam (Set.Icc a b ×ˢ Set.Icc c d) ≤ ε →
      P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by
  rw [isLocallyUncorrelated_iff]
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b c d hab hcd hd ↦
    h a b c d hab hcd (diam_Icc_prod_Icc hab hcd ▸ hd)⟩, fun ⟨ε, hε, h⟩ ↦
    ⟨ε, hε, fun a b c d hab hcd hd ↦ h a b c d hab hcd ((diam_Icc_prod_Icc hab hcd).symm ▸ hd)⟩⟩

/-- Independent measurable real random variables under a finite measure are locally uncorrelated. -/
theorem isLocallyUncorrelated_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) : IsLocallyUncorrelated X Y P :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦
    condRectCov_eq_zero_of_indepFun hXY hX hY measurableSet_Icc measurableSet_Icc⟩

private lemma support_restrict_eq_closure_inter_of_isOpen {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) {W : Set α} (hW : IsOpen W) :
    (μ.restrict W).support = closure (W ∩ μ.support) := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_closure ?_) ?_
  · rw [mem_ae_iff, Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet]
    have hsub : (closure (W ∩ μ.support))ᶜ ∩ W ⊆ μ.supportᶜ :=
      fun x hx hx_supp ↦ hx.1 (subset_closure ⟨hx.2, hx_supp⟩)
    exact measure_mono_null hsub Measure.measure_compl_support
  · refine closure_minimal ?_ Measure.isClosed_support
    simpa only [hW.interior_eq] using Measure.interior_inter_support (μ := μ) (s := W)

private lemma support_fst_and_snd_of_support_eq_prod {Q : Measure (ℝ × ℝ)} (hQ : Q ≠ 0)
    {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) (hsupp : Q.support = A ×ˢ B) :
    (Q.map Prod.fst).support = A ∧ (Q.map Prod.snd).support = B := by
  obtain ⟨⟨a₀, b₀⟩, ha₀, hb₀⟩ := hsupp ▸ Measure.nonempty_support hQ
  refine ⟨Subset.antisymm (Measure.support_subset_of_isClosed hA ?_) (fun a ha ↦ ?_),
    Subset.antisymm (Measure.support_subset_of_isClosed hB ?_) (fun b hb ↦ ?_)⟩
  · rw [mem_ae_iff, Measure.map_apply measurable_fst hA.isOpen_compl.measurableSet]
    have hsub : Prod.fst ⁻¹' Aᶜ ⊆ Q.supportᶜ :=
      fun p hp hp_supp ↦ hp (by rw [hsupp] at hp_supp; exact hp_supp.1)
    exact measure_mono_null hsub Measure.measure_compl_support
  · have hm : (a, b₀) ∈ Q.support := by rw [hsupp]; exact ⟨ha, hb₀⟩
    exact Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
      continuous_fst.continuousAt hm
  · rw [mem_ae_iff, Measure.map_apply measurable_snd hB.isOpen_compl.measurableSet]
    have hsub : Prod.snd ⁻¹' Bᶜ ⊆ Q.supportᶜ :=
      fun p hp hp_supp ↦ hp (by rw [hsupp] at hp_supp; exact hp_supp.2)
    exact measure_mono_null hsub Measure.measure_compl_support
  · have hm : (a₀, b) ∈ Q.support := by rw [hsupp]; exact ⟨ha₀, hb⟩
    exact Measure.mem_support_map_of_continuousAt measurable_snd.aemeasurable
      continuous_snd.continuousAt hm

private lemma support_cond_rectEvent_of_isOpen {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hsupp : (P.map (fun ω ↦ (X ω, Y ω))).support = (P.map X).support ×ˢ (P.map Y).support)
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hpos : P (rectEvent X Y U V) ≠ 0) :
    let P' := P[|rectEvent X Y U V]
    (P'.map (fun ω ↦ (X ω, Y ω))).support =
      closure (U ∩ (P.map X).support) ×ˢ closure (V ∩ (P.map Y).support) ∧
      (P'.map X).support = closure (U ∩ (P.map X).support) ∧
      (P'.map Y).support = closure (V ∩ (P.map Y).support) := by
  intro P'; let J := P.map (fun ω ↦ (X ω, Y ω))
  have hmap_eq : P'.map (fun ω ↦ (X ω, Y ω)) = J[|U ×ˢ V] := by
    ext D hD; rw [Measure.map_apply (hX.prodMk hY) hD,
      cond_apply (measurableSet_rectEvent hX hY hU.measurableSet hV.measurableSet),
      cond_apply (hU.prod hV).measurableSet, Measure.map_apply (hX.prodMk hY)
        (hU.prod hV).measurableSet, Measure.map_apply (hX.prodMk hY)
        ((hU.prod hV).measurableSet.inter hD), rectEvent_eq_preimage_prod, Set.preimage_inter]
  have hJ_supp : (P'.map (fun ω ↦ (X ω, Y ω))).support =
      closure (U ∩ (P.map X).support) ×ˢ closure (V ∩ (P.map Y).support) := by
    rw [hmap_eq, ProbabilityTheory.cond, Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr
      (measure_ne_top J _)), support_restrict_eq_closure_inter_of_isOpen J (hU.prod hV),
      hsupp, Set.prod_inter_prod, closure_prod_eq]
  let _ : IsProbabilityMeasure P' := cond_isProbabilityMeasure hpos
  obtain ⟨hX', hY'⟩ := support_fst_and_snd_of_support_eq_prod (IsProbabilityMeasure.ne_zero
    (P'.map (fun ω ↦ (X ω, Y ω)))) isClosed_closure isClosed_closure hJ_supp
  exact ⟨hJ_supp, map_prodMk_fst P' hX hY ▸ hX', map_prodMk_snd P' hX hY ▸ hY'⟩

private lemma ordConnected_closure_inter {I S : Set ℝ} (hI : OrdConnected I)
    (hS : OrdConnected S) : OrdConnected (closure (I ∩ S)) :=
  (((convex_iff_ordConnected.mpr hI).inter (convex_iff_ordConnected.mpr hS)).closure).ordConnected

private lemma tendsto_integral_cond_of_monotone {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} {W : Set Ω} {Z : Ω → ℝ} (hmeas : ∀ k, MeasurableSet (E k))
    (hmono : Monotone E) (hunion : (⋃ k, E k) = W) (hint : IntegrableOn Z W P)
    (hpos : P W ≠ 0) : Tendsto (fun k ↦ (P[|E k])[Z]) atTop (𝓝 ((P[|W])[Z])) := by
  have hm : Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 (P.real W)) := by
    simpa only [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal
      (measure_ne_top P W)).comp (hunion ▸ tendsto_measure_iUnion_atTop hmono)
  have hi : Tendsto (fun k ↦ ∫ ω in E k, Z ω ∂P) atTop (𝓝 (∫ ω in W, Z ω ∂P)) :=
    hunion ▸ tendsto_setIntegral_of_monotone hmeas hmono (hunion.symm ▸ hint)
  simp_rw [integral_cond_eq_div_measureReal]
  simpa only [Pi.div_def] using
    Filter.Tendsto.div hi hm (ENNReal.toReal_pos hpos (measure_ne_top P W)).ne'

private lemma innerIcc_props {c d : ℝ} (hcd : c < d) :
    let B : ℕ → Set ℝ := fun k ↦ Set.Icc (c + (d - c) / ((k : ℝ) + 3))
      (d - (d - c) / ((k : ℝ) + 3))
    (∀ k : ℕ, c + (d - c) / ((k : ℝ) + 3) < d - (d - c) / ((k : ℝ) + 3)) ∧
      (∀ k : ℕ, (d - (d - c) / ((k : ℝ) + 3)) - (c + (d - c) / ((k : ℝ) + 3)) ≤ d - c) ∧
      Monotone B ∧ (⋃ k, B k) = Set.Ioo c d := by
  intro B; have hlen : 0 < d - c := sub_pos.mpr hcd
  refine ⟨fun k ↦ ?_, fun k ↦ by linarith [show 0 < (d - c) / ((k : ℝ) + 3) by positivity],
    fun m n hmn ↦ ?_, ?_⟩
  · have hle : (d - c) / ((k : ℝ) + 3) ≤ (d - c) / 3 := div_le_div_of_nonneg_left hlen.le
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]); linarith
  · have hanti : (d - c) / ((n : ℝ) + 3) ≤ (d - c) / ((m : ℝ) + 3) := div_le_div_of_nonneg_left
      hlen.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 3)
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  · ext x; simp only [B, Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioo]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hstep : 0 < (d - c) / ((k : ℝ) + 3) := by positivity
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · set δ : ℝ := min (x - c) (d - x)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      obtain ⟨k, hk⟩ := exists_nat_gt ((d - c) / δ)
      have hmul : d - c < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      have hstep_lt : (d - c) / ((k : ℝ) + 3) < δ :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      exact ⟨k, by linarith [min_le_left (x - c) (d - x)],
        by linarith [min_le_right (x - c) (d - x)]⟩

private lemma integrableOn_of_subset_rectEvent_Icc {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {S : Set Ω} (hS : MeasurableSet S)
    {a b c d : ℝ} (hsub : S ⊆ rectEvent X Y (Set.Icc a b) (Set.Icc c d)) :
    IntegrableOn X S P ∧ IntegrableOn Y S P ∧ IntegrableOn (X * Y) S P := by
  set CX : ℝ := max |a| |b|; set CY : ℝ := max |c| |d|
  have hbX : ∀ ω ∈ S, ‖X ω‖ ≤ CX := fun ω hω ↦ by
    obtain ⟨haX, hXb⟩ := (mem_rectEvent_iff.mp (hsub hω)).1; rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans haX),
      hXb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hbY : ∀ ω ∈ S, ‖Y ω‖ ≤ CY := fun ω hω ↦ by
    obtain ⟨hcY, hYd⟩ := (mem_rectEvent_iff.mp (hsub hω)).2; rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |c| |d|)).trans ((neg_abs_le c).trans hcY),
      hYd.trans ((le_abs_self d).trans (le_max_right |c| |d|))⟩
  refine ⟨Integrable.of_bound hX.aestronglyMeasurable CX (ae_restrict_of_forall_mem hS hbX),
    Integrable.of_bound hY.aestronglyMeasurable CY (ae_restrict_of_forall_mem hS hbY),
    Integrable.of_bound (hX.mul hY).aestronglyMeasurable (CX * CY)
      (ae_restrict_of_forall_mem hS fun ω hω ↦ ?_)⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hbX ω hω) (hbY ω hω) (norm_nonneg _) (le_trans (norm_nonneg _) (hbX ω hω))

private lemma condRectCov_eq_zero_cond_Ioo {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {ε : ℝ}
    (hcov : ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0)
    {a₀ b₀ c₀ d₀ : ℝ} (ha₀ : a₀ < b₀) (hc₀ : c₀ < d₀) :
    let P' := P[|rectEvent X Y (Set.Ioo a₀ b₀) (Set.Ioo c₀ d₀)]
    ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P' (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P' = 0 := by
  intro P' a b c d hab hcd hmax hP'pos
  set W := rectEvent X Y (Set.Ioo a₀ b₀) (Set.Ioo c₀ d₀)
  set E := rectEvent X Y (Set.Icc a b) (Set.Icc c d)
  have hW_meas : MeasurableSet W :=
    measurableSet_rectEvent hX hY measurableSet_Ioo measurableSet_Ioo
  have hE_meas : MeasurableSet E :=
    measurableSet_rectEvent hX hY measurableSet_Icc measurableSet_Icc
  have hPWE : P (W ∩ E) ≠ 0 := by
    rw [cond_apply hW_meas] at hP'pos; exact right_ne_zero_of_mul hP'pos
  obtain ⟨_, _, hU_mono, hU_union⟩ := innerIcc_props ha₀
  obtain ⟨_, _, hV_mono, hV_union⟩ := innerIcc_props hc₀
  let lX (k : ℕ) := max (a₀ + (b₀ - a₀) / ((k : ℝ) + 3)) a
  let rX (k : ℕ) := min (b₀ - (b₀ - a₀) / ((k : ℝ) + 3)) b
  let lY (k : ℕ) := max (c₀ + (d₀ - c₀) / ((k : ℝ) + 3)) c
  let rY (k : ℕ) := min (d₀ - (d₀ - c₀) / ((k : ℝ) + 3)) d
  let Ek (k : ℕ) : Set Ω := rectEvent X Y (Set.Icc (lX k) (rX k)) (Set.Icc (lY k) (rY k))
  have hIcc_inter : ∀ u₁ u₂ v₁ v₂ : ℝ, Set.Icc u₁ u₂ ∩ Set.Icc v₁ v₂ =
      Set.Icc (max u₁ v₁) (min u₂ v₂) := fun _ _ _ _ ↦ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]; tauto
  have hEk_eq : ∀ k, Ek k = rectEvent X Y (Set.Icc (a₀ + (b₀ - a₀) / ((k : ℝ) + 3))
      (b₀ - (b₀ - a₀) / ((k : ℝ) + 3)) ∩ Set.Icc a b) (Set.Icc (c₀ + (d₀ - c₀) / ((k : ℝ) + 3))
      (d₀ - (d₀ - c₀) / ((k : ℝ) + 3)) ∩ Set.Icc c d) := fun k ↦ by rw [hIcc_inter, hIcc_inter]
  have hEk_mono : Monotone Ek := fun m n hmn ω hω ↦ by
    rw [hEk_eq, mem_rectEvent_iff] at hω ⊢
    exact ⟨⟨hU_mono hmn hω.1.1, hω.1.2⟩, ⟨hV_mono hmn hω.2.1, hω.2.2⟩⟩
  have hEk_union : (⋃ k, Ek k) = W ∩ E := by
    ext ω; simp only [hEk_eq, Set.mem_iUnion, mem_rectEvent_iff, Set.mem_inter_iff, W, E]
    refine ⟨fun ⟨k, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨hU_union ▸ Set.mem_iUnion.mpr ⟨k, h1⟩,
        hV_union ▸ Set.mem_iUnion.mpr ⟨k, h3⟩⟩, h2, h4⟩, fun ⟨⟨hu, hv⟩, ha_b, hc_d⟩ ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hu)
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (hV_union.symm ▸ hv)
    exact ⟨max k₁ k₂, ⟨hU_mono (le_max_left _ _) hk₁, ha_b⟩,
      ⟨hV_mono (le_max_right _ _) hk₂, hc_d⟩⟩
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun _ ↦
    measurableSet_rectEvent hX hY measurableSet_Icc measurableSet_Icc
  obtain ⟨hiX, hiY, hiXY⟩ := integrableOn_of_subset_rectEvent_Icc (P := P) hX hY
    (hW_meas.inter hE_meas) (Set.inter_subset_right : W ∩ E ⊆ E)
  have ht_pos : Tendsto (fun k ↦ P (Ek k)) atTop (𝓝 (P (W ∩ E))) :=
    hEk_union ▸ tendsto_measure_iUnion_atTop hEk_mono
  have hev_zero : ∀ᶠ k in atTop, (P[|Ek k])[X * Y] - (P[|Ek k])[X] * (P[|Ek k])[Y] = 0 := by
    filter_upwards [ht_pos.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hPWE))] with k hk_pos
    have hk_ne : P (Ek k) ≠ 0 := hk_pos.ne'
    have hlX : lX k ≤ rX k := by by_contra h; exact hk_ne (by simp [Ek, rectEvent_def, h])
    have hlY : lY k ≤ rY k := by by_contra h; exact hk_ne (by simp [Ek, rectEvent_def, h])
    have hcov_k := hcov (lX k) (rX k) (lY k) (rY k) hlX hlY ((max_le_max (sub_le_sub
      (min_le_right _ b) (le_max_right _ a)) (sub_le_sub (min_le_right _ d)
      (le_max_right _ c))).trans hmax) hk_ne
    rwa [condRectCov_eq_sub_of_subset_Icc hX hY Subset.rfl Subset.rfl P] at hcov_k
  have ht_lim : Tendsto (fun k ↦ (P[|Ek k])[X * Y] - (P[|Ek k])[X] * (P[|Ek k])[Y]) atTop
      (𝓝 ((P[|W ∩ E])[X * Y] - (P[|W ∩ E])[X] * (P[|W ∩ E])[Y])) :=
    (tendsto_integral_cond_of_monotone hEk_meas hEk_mono hEk_union hiXY hPWE).sub
      ((tendsto_integral_cond_of_monotone hEk_meas hEk_mono hEk_union hiX hPWE).mul
        (tendsto_integral_cond_of_monotone hEk_meas hEk_mono hEk_union hiY hPWE))
  rw [condRectCov_eq_sub_of_subset_Icc hX hY Subset.rfl Subset.rfl P',
    cond_cond_eq_cond_inter hW_meas hE_meas P]
  exact tendsto_nhds_unique ht_lim (Filter.Tendsto.congr' (EventuallyEq.symm hev_zero)
    tendsto_const_nhds)

private lemma condRectCov_eq_zero_add_const_right {P : Measure Ω} {X Y : Ω → ℝ}
    (hY : Measurable Y) {ε : ℝ}
    (hcov : ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0) (s : ℝ) :
    ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P (rectEvent X (fun ω ↦ Y ω + s) (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X (fun ω ↦ Y ω + s) (Set.Icc a b) (Set.Icc c d) P = 0 := by
  intro a b c d hab hcd hmax hpos
  have hrect : rectEvent X (fun ω ↦ Y ω + s) (Set.Icc a b) (Set.Icc c d) =
      rectEvent X Y (Set.Icc a b) (Set.Icc (c - s) (d - s)) := by
    ext ω; simp only [mem_rectEvent_iff, Set.mem_Icc]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, by linarith, by linarith⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩
  rw [hrect] at hpos; rw [condRectCov_def, hrect]
  set μ := P[|rectEvent X Y (Set.Icc a b) (Set.Icc (c - s) (d - s))]
  rcases eq_zero_or_isProbabilityMeasure μ with h0 | hprob
  · simp [h0]
  · have hY_int : Integrable Y μ :=
      (memLp_two_cond_rectEvent_right_of_subset_Icc hY Subset.rfl P).integrable one_le_two
    rw [covariance_add_const_right hY_int s, ← condRectCov_def]
    exact hcov a b (c - s) (d - s) hab (by linarith)
      (by simpa only [sub_sub_sub_cancel_right] using hmax) hpos

private lemma condSetMean_smul_pos {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) (A : Set ℝ) :
    condSetMean (ENNReal.ofReal c • μ) A = condSetMean μ A := by
  rw [condSetMean_eq_div_measureReal, condSetMean_eq_div_measureReal, Measure.restrict_smul,
    integral_smul_measure, measureReal_def, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
    mul_div_mul_left _ _ hc.ne']

private lemma integral_mul_cond_Icc_Ioo_eq {P' : Measure Ω} [IsProbabilityMeasure P']
    {X Y' : Ω → ℝ} (hX : Measurable X) (hY' : Measurable Y') {ε : ℝ}
    (hcov : ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P' (rectEvent X Y' (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y' (Set.Icc a b) (Set.Icc c d) P' = 0)
    {a b c' d' : ℝ} (hab : a < b) (hcd' : c' < d') (hlen_ab : b - a ≤ ε) (hlen' : d' - c' ≤ ε)
    (hU_pos : P' (rectEvent X Y' (Set.Icc a b) (Set.Ioo c' d')) ≠ 0) :
    (P'[|rectEvent X Y' (Set.Icc a b) (Set.Ioo c' d')])[X * Y'] =
      (P'[|rectEvent X Y' (Set.Icc a b) (Set.Ioo c' d')])[X] *
        (P'[|rectEvent X Y' (Set.Icc a b) (Set.Ioo c' d')])[Y'] := by
  set U := rectEvent X Y' (Set.Icc a b) (Set.Ioo c' d')
  obtain ⟨hBk_lt, hBk_len, hBk_mono, hBk_union⟩ := innerIcc_props hcd'
  let Uk (k : ℕ) : Set Ω := rectEvent X Y' (Set.Icc a b)
    (Set.Icc (c' + (d' - c') / ((k : ℝ) + 3)) (d' - (d' - c') / ((k : ℝ) + 3)))
  have hUk_mono : Monotone Uk := fun m n hmn _ hω ↦ by
    rw [mem_rectEvent_iff] at hω ⊢; exact ⟨hω.1, hBk_mono hmn hω.2⟩
  have hUk_union : (⋃ k, Uk k) = U := by
    ext ω; simp only [Uk, U, Set.mem_iUnion, mem_rectEvent_iff]
    exact ⟨fun ⟨k, hx, hy⟩ ↦ ⟨hx, by rw [← hBk_union]; exact Set.mem_iUnion.mpr ⟨k, hy⟩⟩,
      fun ⟨hx, hy⟩ ↦ by
        rw [← hBk_union] at hy; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy; exact ⟨k, hx, hk⟩⟩
  have hUk_meas : ∀ k, MeasurableSet (Uk k) := fun _ ↦
    measurableSet_rectEvent hX hY' measurableSet_Icc measurableSet_Icc
  obtain ⟨hiX, hiY', hiXY'⟩ := integrableOn_of_subset_rectEvent_Icc (P := P') hX hY'
    (measurableSet_rectEvent hX hY' measurableSet_Icc measurableSet_Ioo)
    ((fun _ hω ↦ by rw [mem_rectEvent_iff] at hω ⊢; exact ⟨hω.1, Set.Ioo_subset_Icc_self hω.2⟩) :
      U ⊆ rectEvent X Y' (Set.Icc a b) (Set.Icc c' d'))
  have ht_U : Tendsto (fun k ↦ P' (Uk k)) atTop (𝓝 (P' U)) :=
    hUk_union ▸ tendsto_measure_iUnion_atTop hUk_mono
  have hev_U : ∀ᶠ k in atTop, (P'[|Uk k])[X * Y'] - (P'[|Uk k])[X] * (P'[|Uk k])[Y'] = 0 := by
    filter_upwards [ht_U.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hU_pos))] with k hk_pos
    have hcov_k := hcov a b _ _ hab.le (hBk_lt k).le
      (max_le hlen_ab ((hBk_len k).trans hlen')) hk_pos.ne'
    rwa [condRectCov_eq_sub_of_subset_Icc hX hY' Subset.rfl Subset.rfl P'] at hcov_k
  have ht_lim : Tendsto (fun k ↦ (P'[|Uk k])[X * Y'] - (P'[|Uk k])[X] * (P'[|Uk k])[Y'])
      atTop (𝓝 ((P'[|U])[X * Y'] - (P'[|U])[X] * (P'[|U])[Y'])) :=
    (tendsto_integral_cond_of_monotone hUk_meas hUk_mono hUk_union hiXY' hU_pos).sub
      ((tendsto_integral_cond_of_monotone hUk_meas hUk_mono hUk_union hiX hU_pos).mul
        (tendsto_integral_cond_of_monotone hUk_meas hUk_mono hUk_union hiY' hU_pos))
  exact sub_eq_zero.mp (tendsto_nhds_unique ht_lim (Filter.Tendsto.congr'
    (EventuallyEq.symm hev_U) tendsto_const_nhds))

private lemma measureReal_mul_setIntegral_Ioo_eq {P' : Measure Ω} [IsProbabilityMeasure P']
    {X Y' : Ω → ℝ} (hX : Measurable X) (hY' : Measurable Y') {M : ℝ} (hM : 0 ≤ M)
    (hX_bdd : ∀ᵐ ω ∂P', ‖X ω‖ ≤ M) (hX_ord : OrdConnected (Measure.support (P'.map X)))
    (hsupp' : Measure.support (P'.map (fun ω ↦ (X ω, Y' ω))) =
      Measure.support (P'.map X) ×ˢ Measure.support (P'.map Y')) {ε : ℝ} (hε : 0 < ε)
    (hcov : ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P' (rectEvent X Y' (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y' (Set.Icc a b) (Set.Icc c d) P' = 0)
    {c' d' : ℝ} (hc' : 0 < c') (hcd' : c' < d') (hlen' : d' - c' ≤ ε) {E : Set ℝ}
    (hE : MeasurableSet E) :
    let B := Set.Ioo c' d'
    P'.real (Y' ⁻¹' B) * (∫ ω in X ⁻¹' E ∩ Y' ⁻¹' B, Y' ω ∂P') =
      P'.real (X ⁻¹' E ∩ Y' ⁻¹' B) * (∫ ω in Y' ⁻¹' B, Y' ω ∂P') := by
  intro B; have hB_meas : MeasurableSet (Y' ⁻¹' B) := hY' measurableSet_Ioo
  by_cases hB_pos : P' (Y' ⁻¹' B) = 0
  · simp [measureReal_def, hB_pos, measure_mono_null Set.inter_subset_right hB_pos]
  · let Z : Ω → ℝ := (Y' ⁻¹' B).indicator Y'
    have hZ_meas : Measurable Z := hY'.indicator hB_meas
    have hZ_nonneg : ∀ ω, 0 ≤ Z ω := Set.indicator_nonneg fun _ hω ↦ hc'.le.trans hω.1.le
    have hZ_norm : ∀ ω, ‖Z ω‖ ≤ d' := fun ω ↦ by
      by_cases hω : ω ∈ Y' ⁻¹' B <;> dsimp only [Z]
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hc'.le.trans hω.1.le)]; exact hω.2.le
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact (hc'.trans hcd').le
    have hZ_int : Integrable Z P' := Integrable.of_bound hZ_meas.aestronglyMeasurable d'
      (.of_forall hZ_norm)
    have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P' :=
      Integrable.of_bound (hX.mul hZ_meas).aestronglyMeasurable (M * d') <|
        hX_bdd.mono fun ω hω ↦ by rw [norm_mul]; exact mul_le_mul hω (hZ_norm ω) (norm_nonneg _) hM
    have hZ_setInt : ∀ (g : Ω → ℝ) (F : Set ℝ), MeasurableSet F →
        ∫ ω in X ⁻¹' F, g ω * Z ω ∂P' = ∫ ω in X ⁻¹' F ∩ Y' ⁻¹' B, g ω * Y' ω ∂P' :=
      fun g F hF ↦ by
        rw [← integral_indicator (hX hF), ← integral_indicator ((hX hF).inter hB_meas)]
        congr 1 with ω
        by_cases h1 : ω ∈ X ⁻¹' F <;> by_cases h2 : ω ∈ Y' ⁻¹' B <;> simp [Z, h1, h2]
    have hZ_setInt₁ : ∀ F : Set ℝ, MeasurableSet F →
        ∫ ω in X ⁻¹' F, Z ω ∂P' = ∫ ω in X ⁻¹' F ∩ Y' ⁻¹' B, Y' ω ∂P' := fun F hF ↦ by
      simpa only [one_mul] using hZ_setInt (fun _ ↦ 1) F hF
    have hpos_int : ∀ S : Set Ω, MeasurableSet S → S ⊆ Y' ⁻¹' B → P' S ≠ 0 →
        0 < ∫ ω in S, Y' ω ∂P' := fun S hS hsub hS_pos ↦ by
      have hle : ∫ _ in S, c' ∂P' ≤ ∫ ω in S, Y' ω ∂P' := setIntegral_mono_on (integrableOn_const
        (hs := measure_ne_top P' S)) ((hZ_int.integrableOn.mono_set hsub).congr_fun (fun _ hω ↦
          Set.indicator_of_mem (hsub hω) Y') hS) hS fun _ hω ↦ (hsub hω).1.le
      rw [setIntegral_const, smul_eq_mul] at hle
      exact (mul_pos (ENNReal.toReal_pos hS_pos (measure_ne_top P' S)) hc').trans_le hle
    set cZ : ℝ := ∫ ω in Y' ⁻¹' B, Y' ω ∂P'
    have hcZ_pos : 0 < cZ := hpos_int (Y' ⁻¹' B) hB_meas Subset.rfl hB_pos
    let M₁ : Measure ℝ := weightedPushforwardMeasure X Z P'
    let _ : IsFiniteMeasure M₁ := isFiniteMeasure_weightedPushforwardMeasure hZ_int
    let P₁ : Measure ℝ := (P'[|Y' ⁻¹' B]).map X
    let _ : IsProbabilityMeasure (P'[|Y' ⁻¹' B]) := cond_isProbabilityMeasure hB_pos
    let Q₁ : Measure ℝ := ENNReal.ofReal cZ⁻¹ • M₁
    have hQ₁_prob : IsProbabilityMeasure Q₁ := ⟨by
      have hM₁ : M₁.real Set.univ = cZ := by
        rw [weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int .univ,
          hZ_setInt₁ _ .univ, Set.preimage_univ, Set.univ_inter]
      rw [_root_.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top M₁ Set.univ),
        ← measureReal_def, hM₁, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcZ_pos.le),
        inv_mul_cancel₀ hcZ_pos.ne', ENNReal.ofReal_one]⟩
    have hnull_iff : ∀ F : Set ℝ, MeasurableSet F → (Q₁ F = 0 ↔ P₁ F = 0) := fun F hF ↦ by
      have hP₁ : P₁ F = 0 ↔ P' (X ⁻¹' F ∩ Y' ⁻¹' B) = 0 := by
        rw [Measure.map_apply hX hF, cond_apply hB_meas, mul_eq_zero, Set.inter_comm]
        exact ⟨fun h ↦ h.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P' _)), Or.inr⟩
      have hQ₁ : Q₁ F = 0 ↔ P' (X ⁻¹' F ∩ Y' ⁻¹' B) = 0 := by
        rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero,
          or_iff_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hcZ_pos)).ne',
          ← measureReal_eq_zero_iff (h := measure_ne_top M₁ F),
          weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int hF, hZ_setInt₁ F hF]
        exact ⟨fun h0 ↦ by_contra fun hne ↦ (hpos_int _ ((hX hF).inter hB_meas)
            Set.inter_subset_right hne).ne' h0, fun h0 ↦ setIntegral_measure_zero _ h0⟩
      rw [hQ₁, hP₁]
    have hP₁_supp : P₁.support = (P'.map X).support := by
      have hrect_B : Y' ⁻¹' B = rectEvent X Y' Set.univ B := by
        rw [rectEvent_def, Set.preimage_univ, Set.univ_inter]
      have hsupp_B := (support_cond_rectEvent_of_isOpen hX hY' hsupp' isOpen_univ isOpen_Ioo
        (hrect_B ▸ hB_pos)).2.1
      rwa [← hrect_B, Set.univ_inter, Measure.isClosed_support.closure_eq] at hsupp_B
    have hQ₁_supp : Q₁.support = P₁.support := Subset.antisymm
      (Measure.AbsolutelyContinuous.mk fun F hF h0 ↦ (hnull_iff F hF).mpr h0).support_mono
      (Measure.AbsolutelyContinuous.mk fun F hF h0 ↦ (hnull_iff F hF).mp h0).support_mono
    have hPQ_eq : P₁ = Q₁ := by
      refine eq_of_condSetMean_Icc_le_eq_of_ordConnected (hP₁_supp ▸ hX_ord)
        (hQ₁_supp ▸ hP₁_supp ▸ hX_ord) hε (fun a b _ _ hQ_pos hP_zero ↦
          hQ_pos ((hnull_iff _ measurableSet_Icc).mpr hP_zero)) fun a b hab hlen_ab hQ_pos ↦ ?_
      set A := Set.Icc a b; set U := rectEvent X Y' A B
      have hU_pos : P' U ≠ 0 := fun h0 ↦ hQ_pos ((hnull_iff A measurableSet_Icc).mpr (by
        rw [Measure.map_apply hX measurableSet_Icc, cond_apply hB_meas, Set.inter_comm,
          ← rectEvent_def, h0, mul_zero]))
      have hm_P₁ : condSetMean P₁ A = (P'[|U])[X] := by
        rw [condSetMean_map_eq_integral_cond _ hX measurableSet_Icc,
          cond_cond_eq_cond_inter hB_meas (hX measurableSet_Icc) P',
          Set.inter_comm, ← rectEvent_def]
      have hm_Q₁ : condSetMean Q₁ A = (P'[|U])[X * Y'] / (P'[|U])[Y'] := by
        rw [condSetMean_smul_pos (inv_pos.mpr hcZ_pos), condSetMean_eq_div_measureReal,
          ← weightedSignedPushforwardMeasure_eq_setIntegral hX hZ_meas hZ_nonneg hXZ_int
            measurableSet_Icc, weightedSignedPushforwardMeasure_apply hX hXZ_int measurableSet_Icc,
          weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int measurableSet_Icc,
          hZ_setInt X A measurableSet_Icc, hZ_setInt₁ A measurableSet_Icc, ← rectEvent_def,
          integral_cond_eq_div_measureReal, integral_cond_eq_div_measureReal]
        change (∫ ω in U, X ω * Y' ω ∂P') / ∫ ω in U, Y' ω ∂P' =
          ((∫ ω in U, X ω * Y' ω ∂P') / P'.real U) / ((∫ ω in U, Y' ω ∂P') / P'.real U)
        rw [← div_div_div_cancel_right₀ (ENNReal.toReal_pos hU_pos (measure_ne_top P' U)).ne']; rfl
      have hEY'_ne : (P'[|U])[Y'] ≠ 0 := by
        rw [integral_cond_eq_div_measureReal]; exact div_ne_zero (hpos_int U
          (measurableSet_rectEvent hX hY' measurableSet_Icc measurableSet_Ioo)
          (fun _ hω ↦ (mem_rectEvent_iff.mp hω).2) hU_pos).ne'
          (ENNReal.toReal_pos hU_pos (measure_ne_top P' U)).ne'
      rw [hm_Q₁, hm_P₁, integral_mul_cond_Icc_Ioo_eq hX hY' hcov hab hcd' hlen_ab hlen' hU_pos,
        mul_div_cancel_right₀ _ hEY'_ne]
    have hreal_E : P₁.real E = Q₁.real E := congrArg (fun κ : Measure ℝ ↦ κ.real E) hPQ_eq
    have hP₁_E : P₁.real E = P'.real (X ⁻¹' E ∩ Y' ⁻¹' B) / P'.real (Y' ⁻¹' B) := by
      rw [map_measureReal_apply hX hE, measureReal_def, cond_apply hB_meas, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm, inv_mul_eq_div]
    have hQ₁_E : Q₁.real E = (∫ ω in X ⁻¹' E ∩ Y' ⁻¹' B, Y' ω ∂P') / cZ := by
      rw [measureReal_def, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (inv_nonneg.mpr hcZ_pos.le), ← measureReal_def, weightedPushforwardMeasure_real_apply hX
        hZ_nonneg hZ_int hE, hZ_setInt₁ E hE, inv_mul_eq_div]
    rw [hP₁_E, hQ₁_E] at hreal_E
    have hcross := (div_eq_div_iff
      (ENNReal.toReal_pos hB_pos (measure_ne_top P' _)).ne' hcZ_pos.ne').mp hreal_E
    rw [measureReal_def] at hcross ⊢
    rw [mul_comm (∫ ω in X ⁻¹' E ∩ Y' ⁻¹' B, Y' ω ∂P') ((P' (Y' ⁻¹' B)).toReal)] at hcross
    exact hcross.symm

private lemma outerIoo_props {c d s : ℝ} (hs : 0 < s) :
    let δ : ℕ → ℝ := fun k ↦ s / ((k : ℝ) + 1)
    let B : ℕ → Set ℝ := fun k ↦ Set.Ioo (c - δ k) (d + δ k)
    (∀ k, 0 < δ k) ∧ (∀ k, δ k ≤ s) ∧ Antitone B ∧ (⋂ k, B k) = Set.Icc c d := by
  intro δ B; refine ⟨fun _ ↦ by positivity, fun k ↦ div_le_self hs.le
    (by linarith [Nat.cast_nonneg (α := ℝ) k]), fun m n hmn ↦ ?_, ?_⟩
  · have hle : δ n ≤ δ m := div_le_div_of_nonneg_left hs.le
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
  · ext y; simp only [B, Set.mem_iInter, Set.mem_Ioo, Set.mem_Icc]
    refine ⟨fun hy ↦ ⟨?_, ?_⟩, fun ⟨hcy, hyd⟩ k ↦
      ⟨by linarith [show 0 < δ k by positivity], by linarith [show 0 < δ k by positivity]⟩⟩
    · by_contra hlt; obtain ⟨k, hk⟩ := exists_nat_gt (s / (c - y))
      have hcy : 0 < c - y := sub_pos.mpr (not_le.mp hlt)
      have hδk : δ k < c - y := (div_lt_iff₀ (by positivity)).mpr
        (by linarith [(div_lt_iff₀ hcy).mp hk]); linarith [(hy k).1]
    · by_contra hgt; obtain ⟨k, hk⟩ := exists_nat_gt (s / (y - d))
      have hyd : 0 < y - d := sub_pos.mpr (not_le.mp hgt)
      have hδk : δ k < y - d := (div_lt_iff₀ (by positivity)).mpr
        (by linarith [(div_lt_iff₀ hyd).mp hk]); linarith [(hy k).2]

private lemma indepFun_of_windowed {P' : Measure Ω} [IsProbabilityMeasure P'] {X Y' : Ω → ℝ}
    (hX : Measurable X) (hY' : Measurable Y') {M : ℝ} (hM : 0 ≤ M)
    (hX_bdd : ∀ᵐ ω ∂P', ‖X ω‖ ≤ M) (hY'_int : Integrable Y' P')
    (hX_ord : OrdConnected (Measure.support (P'.map X)))
    (hY'_ord : OrdConnected (Measure.support (P'.map Y')))
    (hY'_sub : Measure.support (P'.map Y') ⊆ Set.Ici 1)
    (hsupp' : Measure.support (P'.map (fun ω ↦ (X ω, Y' ω))) =
      Measure.support (P'.map X) ×ˢ Measure.support (P'.map Y')) {ε : ℝ} (hε : 0 < ε)
    (hcov : ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) ≤ ε →
      P' (rectEvent X Y' (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      condRectCov X Y' (Set.Icc a b) (Set.Icc c d) P' = 0) : X ⟂ᵢ[P'] Y' := by
  have hopen_mul : ∀ U : Set ℝ, IsOpen U → ∀ V : Set ℝ, MeasurableSet V →
      P' (X ⁻¹' U ∩ Y' ⁻¹' V) = P' (X ⁻¹' U) * P' (Y' ⁻¹' V) := by
    intro U hU V hV; by_cases hU_pos : P' (X ⁻¹' U) = 0
    · rw [measure_mono_null Set.inter_subset_left hU_pos, hU_pos, zero_mul]
    · let ν₁ : Measure ℝ := P'.map Y'
      let _ : IsProbabilityMeasure (P'[|X ⁻¹' U]) := cond_isProbabilityMeasure hU_pos
      let ν₂ : Measure ℝ := (P'[|X ⁻¹' U]).map Y'
      have hν₂_supp : ν₂.support = ν₁.support := by
        have hrect_U : X ⁻¹' U = rectEvent X Y' U Set.univ := by
          rw [rectEvent_def, Set.preimage_univ, Set.inter_univ]
        have hsupp_U := (support_cond_rectEvent_of_isOpen hX hY' hsupp' hU isOpen_univ
          (hrect_U ▸ hU_pos)).2.2
        rwa [← hrect_U, Set.univ_inter, Measure.isClosed_support.closure_eq] at hsupp_U
      set ε' : ℝ := min (ε / 2) (1 / 2)
      have hν_eq : ν₁ = ν₂ := by
        refine eq_of_condSetMean_Icc_le_eq_of_ordConnected hY'_ord (hν₂_supp ▸ hY'_ord)
          (ε := ε') (lt_min (half_pos hε) (by norm_num))
          (fun c d _ _ h₂ h₁ ↦ h₂ ?_) fun c d hcd hlen_cd h₂ ↦ ?_
        · rw [Measure.map_apply hY' measurableSet_Icc] at h₁
          rw [Measure.map_apply hY' measurableSet_Icc, cond_apply (hX hU.measurableSet),
            measure_mono_null Set.inter_subset_right h₁, mul_zero]
        · obtain ⟨y₀, hy₀_Icc, hy₀_supp⟩ :=
            Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr h₂)
          have hd_ge_one : 1 ≤ d := (hY'_sub (hν₂_supp ▸ hy₀_supp) : 1 ≤ y₀).trans hy₀_Icc.2
          have hc_ge_half : 1 / 2 ≤ c := by
            linarith [hlen_cd.trans (min_le_right (ε / 2) (1 / 2))]
          obtain ⟨hδ_pos, hδ_le, hBk_anti, hBk_inter⟩ :=
            outerIoo_props (c := c) (d := d) (show 0 < min (ε / 4) (1 / 4) by positivity)
          let Bk (k : ℕ) : Set ℝ := Set.Ioo (c - min (ε / 4) (1 / 4) / ((k : ℝ) + 1))
            (d + min (ε / 4) (1 / 4) / ((k : ℝ) + 1))
          have hseq : ∀ k, P'.real (Y' ⁻¹' Bk k) * (∫ ω in X ⁻¹' U ∩ Y' ⁻¹' Bk k, Y' ω ∂P') =
              P'.real (X ⁻¹' U ∩ Y' ⁻¹' Bk k) * (∫ ω in Y' ⁻¹' Bk k, Y' ω ∂P') := fun k ↦ by
            have hck_pos : 0 < c - min (ε / 4) (1 / 4) / ((k : ℝ) + 1) := by
              linarith [(hδ_le k).trans (min_le_right (ε / 4) (1 / 4))]
            have hlen_k : (d + min (ε / 4) (1 / 4) / ((k : ℝ) + 1)) -
                (c - min (ε / 4) (1 / 4) / ((k : ℝ) + 1)) ≤ ε := by
              linarith [hlen_cd.trans (min_le_left (ε / 2) (1 / 2)),
                (hδ_le k).trans (min_le_left (ε / 4) (1 / 4))]
            exact measureReal_mul_setIntegral_Ioo_eq hX hY' hM hX_bdd hX_ord hsupp' hε hcov
              hck_pos (by linarith [hδ_pos k]) hlen_k hU.measurableSet
          have hinter_eq : ∀ F : Set Ω, (⋂ k, F ∩ Y' ⁻¹' Bk k) = F ∩ Y' ⁻¹' Set.Icc c d :=
            fun F ↦ by rw [← Set.inter_iInter, ← Set.preimage_iInter, hBk_inter]
          have ht_m : ∀ (F : Set Ω), MeasurableSet F →
              Tendsto (fun k ↦ P'.real (F ∩ Y' ⁻¹' Bk k)) atTop
                (𝓝 (P'.real (F ∩ Y' ⁻¹' Set.Icc c d))) := fun F hF ↦ by
            simpa only [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal
              (measure_ne_top P' _)).comp (hinter_eq F ▸ tendsto_measure_iInter_atTop (fun _ ↦
                (hF.inter (hY' measurableSet_Ioo)).nullMeasurableSet) (fun _ _ h ↦
                  Set.inter_subset_inter_right F (Set.preimage_mono (hBk_anti h)))
                ⟨0, measure_ne_top P' _⟩)
          have ht_i : ∀ (F : Set Ω), MeasurableSet F →
              Tendsto (fun k ↦ ∫ ω in F ∩ Y' ⁻¹' Bk k, Y' ω ∂P') atTop
                (𝓝 (∫ ω in F ∩ Y' ⁻¹' Set.Icc c d, Y' ω ∂P')) := fun F hF ↦
            hinter_eq F ▸ tendsto_setIntegral_of_antitone (fun _ ↦
              hF.inter (hY' measurableSet_Ioo)) (fun _ _ h ↦ Set.inter_subset_inter_right F
                (Set.preimage_mono (hBk_anti h))) ⟨0, hY'_int.integrableOn⟩
          have ht_lhs := ((ht_m Set.univ .univ).congr (fun k ↦ by rw [Set.univ_inter])).mul
            (ht_i (X ⁻¹' U) (hX hU.measurableSet))
          have ht_rhs := (ht_m (X ⁻¹' U) (hX hU.measurableSet)).mul
            ((ht_i Set.univ .univ).congr (fun k ↦ by rw [Set.univ_inter]))
          have hlim_eq : P'.real (Y' ⁻¹' Set.Icc c d) *
              (∫ ω in X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d, Y' ω ∂P') =
              P'.real (X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d) * (∫ ω in Y' ⁻¹' Set.Icc c d, Y' ω ∂P') := by
            simpa only [Set.univ_inter] using
              tendsto_nhds_unique ht_lhs (ht_rhs.congr fun k ↦ (hseq k).symm)
          have hUX_pos : P' (X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d) ≠ 0 := by
            rw [Measure.map_apply hY' measurableSet_Icc, cond_apply (hX hU.measurableSet)] at h₂
            exact right_ne_zero_of_mul h₂
          have hY_pos : P' (Y' ⁻¹' Set.Icc c d) ≠ 0 := fun h0 ↦
            hUX_pos (measure_mono_null Set.inter_subset_right h0)
          rw [condSetMean_map_eq_integral_cond _ hY' measurableSet_Icc,
            condSetMean_map_eq_integral_cond _ hY' measurableSet_Icc,
            cond_cond_eq_cond_inter (hX hU.measurableSet) (hY' measurableSet_Icc) P',
            integral_cond_eq_div_measureReal, integral_cond_eq_div_measureReal]
          have hlim_eq' : (∫ ω in X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d, Y' ω ∂P') *
              P'.real (Y' ⁻¹' Set.Icc c d) =
              (∫ ω in Y' ⁻¹' Set.Icc c d, Y' ω ∂P') * P'.real (X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d) := by
            rw [mul_comm (∫ ω in X ⁻¹' U ∩ Y' ⁻¹' Set.Icc c d, Y' ω ∂P'),
              mul_comm (∫ ω in Y' ⁻¹' Set.Icc c d, Y' ω ∂P')]; exact hlim_eq
          exact (div_eq_div_iff (ENNReal.toReal_pos hUX_pos (measure_ne_top P' _)).ne'
            (ENNReal.toReal_pos hY_pos (measure_ne_top P' _)).ne').mpr hlim_eq'
      have hV_eq : ν₂ V = ν₁ V := by rw [hν_eq]
      rw [Measure.map_apply hY' hV, Measure.map_apply hY' hV] at hV_eq
      rw [← cond_mul_eq_inter (hX hU.measurableSet), hV_eq, mul_comm]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  let μ₁ : Measure ℝ := (P'.restrict (Y' ⁻¹' B)).map X
  let μ₂ : Measure ℝ := P' (Y' ⁻¹' B) • (P'.map X)
  have hμ_eq : μ₁ = μ₂ := ext_of_generate_finite {U : Set ℝ | IsOpen U} BorelSpace.measurable_eq
    isPiSystem_isOpen (fun U hU ↦ by
      rw [Measure.map_apply hX hU.measurableSet, Measure.restrict_apply (hX hU.measurableSet),
        _root_.smul_apply, smul_eq_mul, Measure.map_apply hX hU.measurableSet,
        hopen_mul U hU B hB, mul_comm]) (by
      rw [Measure.map_apply hX .univ, Measure.restrict_apply' (hY' hB), Set.preimage_univ,
        Set.univ_inter, _root_.smul_apply, smul_eq_mul, Measure.map_apply hX .univ,
        Set.preimage_univ, measure_univ, mul_one])
  have hA_eq : μ₁ A = μ₂ A := congrArg (fun κ : Measure ℝ ↦ κ A) hμ_eq
  rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA), _root_.smul_apply, smul_eq_mul,
    Measure.map_apply hX hA, mul_comm] at hA_eq; exact hA_eq

/-- If measurable real random variables `X, Y : Ω → ℝ` on a probability space `(Ω, P)` have
order-connected marginal supports and joint support equal to the product of their marginal supports,
then `X` and `Y` are independent if and only if they are locally uncorrelated (without moment or
atomlessness assumptions). -/
theorem indepFun_iff_isLocallyUncorrelated {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_ord : OrdConnected (Measure.support (P.map X)))
    (hY_ord : OrdConnected (Measure.support (P.map Y)))
    (hsupp : Measure.support (P.map (fun ω ↦ (X ω, Y ω))) =
      Measure.support (P.map X) ×ˢ Measure.support (P.map Y)) :
    X ⟂ᵢ[P] Y ↔ IsLocallyUncorrelated X Y P := by
  refine ⟨fun hXY ↦ isLocallyUncorrelated_of_indepFun hXY hX hY, fun ⟨ε, hε, hcov⟩ ↦ ?_⟩
  let M (N : ℕ) : ℝ := (N : ℝ) + 1
  let W (N : ℕ) : Set Ω := rectEvent X Y (Set.Ioo (-M N) (M N)) (Set.Ioo (-M N) (M N))
  have hW_meas : ∀ N, MeasurableSet (W N) := fun _ ↦
    measurableSet_rectEvent hX hY measurableSet_Ioo measurableSet_Ioo
  have hW_mono : Monotone W := fun m n hmn _ hω ↦ by
    rw [mem_rectEvent_iff] at hω ⊢
    have hle : M m ≤ M n := by dsimp [M]; exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨Set.Ioo_subset_Ioo (neg_le_neg hle) hle hω.1,
      Set.Ioo_subset_Ioo (neg_le_neg hle) hle hω.2⟩
  have hW_union : (⋃ N, W N) = Set.univ := by
    ext ω; simp only [W, Set.mem_iUnion, mem_rectEvent_iff, Set.mem_Ioo, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt (max |X ω| |Y ω|)
    exact ⟨N, abs_lt.mp ((le_max_left _ _).trans_lt (hN.trans (by dsimp [M]; linarith))),
      abs_lt.mp ((le_max_right _ _).trans_lt (hN.trans (by dsimp [M]; linarith)))⟩
  have hind_N : ∀ N, P (W N) ≠ 0 → X ⟂ᵢ[P[|W N]] Y := fun N hWN_pos ↦ by
    set PN := P[|W N]; let _ : IsProbabilityMeasure PN := cond_isProbabilityMeasure hWN_pos
    have hMN_pos : 0 < M N := by dsimp [M]; positivity
    let Y' : Ω → ℝ := fun ω ↦ Y ω + (M N + 1); have hY'_meas : Measurable Y' := hY.add_const _
    have hae_WN : ∀ᵐ ω ∂PN, ω ∈ W N := ae_cond_mem (hW_meas N)
    have hX_bdd : ∀ᵐ ω ∂PN, ‖X ω‖ ≤ M N := hae_WN.mono fun ω hω ↦ by
      rw [mem_rectEvent_iff] at hω; rw [Real.norm_eq_abs, abs_le]; exact ⟨hω.1.1.le, hω.1.2.le⟩
    have hY'_int : Integrable Y' PN := Integrable.of_bound hY'_meas.aestronglyMeasurable
      (2 * M N + 1) <| hae_WN.mono fun ω hω ↦ by
        rw [mem_rectEvent_iff] at hω; rw [Real.norm_eq_abs, abs_le]
        exact ⟨by dsimp [Y']; linarith [hω.2.1], by dsimp [Y']; linarith [hω.2.2]⟩
    obtain ⟨hJ_N, hSX_N, _⟩ := support_cond_rectEvent_of_isOpen hX hY hsupp
      isOpen_Ioo isOpen_Ioo hWN_pos
    let sh : ℝ ≃ₜ ℝ := Homeomorph.addRight (M N + 1)
    let e : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodCongr (Homeomorph.refl ℝ) sh
    have hmap_e : PN.map (fun ω ↦ (X ω, Y' ω)) = (PN.map (fun ω ↦ (X ω, Y ω))).map e := by
      rw [Measure.map_map e.measurable (hX.prodMk hY)]; rfl
    have hJ'_supp : (PN.map (fun ω ↦ (X ω, Y' ω))).support =
        closure (Set.Ioo (-M N) (M N) ∩ (P.map X).support) ×ˢ
          (sh '' closure (Set.Ioo (-M N) (M N) ∩ (P.map Y).support)) := by
      rw [hmap_e, Measure.support_map_homeomorph, hJ_N]
      ext ⟨x, y⟩; simp only [e, Homeomorph.coe_prodCongr, Set.mem_image, Set.mem_prod]
      refine ⟨fun ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ ↦ ?_, fun ⟨hu, v, hv, hvy⟩ ↦ ⟨(x, v), ⟨hu, hv⟩, ?_⟩⟩
      · obtain ⟨rfl, hsh⟩ := Prod.ext_iff.mp huv; exact ⟨hu, v, hv, hsh⟩
      · exact Prod.ext rfl hvy
    obtain ⟨_, hSY'_eq⟩ := support_fst_and_snd_of_support_eq_prod
      (IsProbabilityMeasure.ne_zero (PN.map (fun ω ↦ (X ω, Y' ω))))
      isClosed_closure (sh.isClosedMap _ isClosed_closure) hJ'_supp
    have hSY'_N : (PN.map Y').support =
        sh '' closure (Set.Ioo (-M N) (M N) ∩ (P.map Y).support) :=
      map_prodMk_snd PN hX hY'_meas ▸ hSY'_eq
    have hY'_ord : OrdConnected (PN.map Y').support := by
      rw [hSY'_N]
      have hbase : OrdConnected (closure (Set.Ioo (-M N) (M N) ∩ (P.map Y).support)) :=
        ordConnected_closure_inter ordConnected_Ioo hY_ord
      refine ⟨fun _ ⟨u, hu, huv⟩ _ ⟨v, hv, hvw⟩ w hw ↦ ⟨w - (M N + 1), hbase.out hu hv
        ⟨by dsimp [sh] at huv; linarith [hw.1], by dsimp [sh] at hvw; linarith [hw.2]⟩,
        by dsimp [sh]; ring⟩⟩
    have hY'_sub : (PN.map Y').support ⊆ Set.Ici 1 := by
      rw [hSY'_N]; rintro _ ⟨u, hu, rfl⟩
      have hu_ge : -M N ≤ u := (closure_minimal (Set.inter_subset_left.trans
        fun _ (hz : _ ∈ Set.Ioo (-M N) (M N)) ↦ hz.1.le) isClosed_Ici) hu
      dsimp [sh]; exact Set.mem_Ici.mpr (by linarith)
    have hcov_PN := condRectCov_eq_zero_add_const_right hY (condRectCov_eq_zero_cond_Ioo hX hY hcov
      (neg_lt_self hMN_pos) (neg_lt_self hMN_pos)) (M N + 1)
    have hind' : X ⟂ᵢ[PN] Y' := indepFun_of_windowed hX hY'_meas hMN_pos.le hX_bdd hY'_int
      (hSX_N ▸ ordConnected_closure_inter ordConnected_Ioo hX_ord) hY'_ord hY'_sub
      (by rw [hJ'_supp, ← hSX_N, ← hSY'_N]) hε hcov_PN
    exact (hind'.comp measurable_id (measurable_id.sub_const (M N + 1))).congr
      Filter.EventuallyEq.rfl (.of_forall fun ω ↦ by dsimp [Y']; ring)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  have ht_real : ∀ E : Set Ω,
      Tendsto (fun N ↦ P.real (W N ∩ E)) atTop (𝓝 (P.real E)) := fun E ↦ by
    have hunion_E : (⋃ N, W N ∩ E) = E := by rw [← Set.iUnion_inter, hW_union, Set.univ_inter]
    simpa only [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal
      (measure_ne_top P E)).comp ((tendsto_measure_iUnion_atTop fun _ _ h ↦
        Set.inter_subset_inter_left E (hW_mono h)).congr' (Eventually.of_forall fun _ ↦ rfl)
          |>.trans (by rw [hunion_E]))
  have ht_WN : Tendsto (fun N ↦ P.real (W N)) atTop (𝓝 1) := by
    simpa only [Set.inter_univ, probReal_univ] using ht_real Set.univ
  have ht_cond : ∀ E : Set Ω, Tendsto (fun N ↦ (P[|W N]).real E) atTop (𝓝 (P.real E)) := by
    intro E; simp_rw [show ∀ N, (P[|W N]).real E = P.real (W N ∩ E) / P.real (W N) from fun N ↦ by
      rw [measureReal_def, cond_apply (hW_meas N), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, inv_mul_eq_div]]
    simpa only [div_one, Pi.div_def] using Filter.Tendsto.div (ht_real E) ht_WN one_ne_zero
  have hev_mul : ∀ᶠ N in atTop, (P[|W N]).real (X ⁻¹' A ∩ Y ⁻¹' B) =
      (P[|W N]).real (X ⁻¹' A) * (P[|W N]).real (Y ⁻¹' B) := by
    filter_upwards [ht_WN.eventually (eventually_gt_nhds zero_lt_one)] with N hpos
    have hWN_ne : P (W N) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    simp only [measureReal_def, (hind_N N hWN_ne).measure_inter_preimage_eq_mul A B hA hB,
      ENNReal.toReal_mul]
  have hreal_mul : P.real (X ⁻¹' A ∩ Y ⁻¹' B) = P.real (X ⁻¹' A) * P.real (Y ⁻¹' B) :=
    tendsto_nhds_unique (ht_cond _)
      (Filter.Tendsto.congr' (EventuallyEq.symm hev_mul) ((ht_cond _).mul (ht_cond _)))
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' A ∩ Y ⁻¹' B)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' A)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (Y ⁻¹' B)),
    ← measureReal_def, ← measureReal_def, ← measureReal_def, hreal_mul,
    ENNReal.ofReal_mul measureReal_nonneg]

end LocalUncorrelation

/-! ### 3. Positive Joint Lebesgue Density on a Compact Rectangle -/

section PositiveJointDensity

/-- If measurable real random variables `X, Y : Ω → ℝ` on `(Ω, P)` admit a joint Lebesgue density
`f : ℝ × ℝ → ℝ` that is strictly positive on `[a, b] × [c, d]` (`a < b`, `c < d`) and vanishes
outside `[a, b] × [c, d]`, then `(P.map X).support = [a, b]`, `(P.map Y).support = [c, d]`, the
joint support equals `(P.map X).support ×ˢ (P.map Y).support`, and `X ⟂ᵢ[P] Y ↔
IsLocallyUncorrelated X Y P`. -/
theorem support_and_indepFun_iff_of_pos_jointDensity_on_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_dens : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf_pos : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, 0 < f p)
    (hf_zero : ∀ p ∉ Set.Icc a b ×ˢ Set.Icc c d, f p = 0) :
    Measure.support (P.map X) = Set.Icc a b ∧ Measure.support (P.map Y) = Set.Icc c d ∧
      Measure.support (P.map (fun ω ↦ (X ω, Y ω))) =
        Measure.support (P.map X) ×ˢ Measure.support (P.map Y) ∧
      (X ⟂ᵢ[P] Y ↔ IsLocallyUncorrelated X Y P) := by
  have hcl : closure (Set.Ioo a b ×ˢ Set.Ioo c d) = Set.Icc a b ×ˢ Set.Icc c d := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  have hJ_supp : Measure.support (P.map (fun ω ↦ (X ω, Y ω))) = Set.Icc a b ×ˢ Set.Icc c d := by
    rw [hf_dens, ← hcl]
    refine Measure.support_withDensity_eq_closure_of_subset
      hf_meas.ennreal_ofReal (isOpen_Ioo.prod isOpen_Ioo) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · rw [Function.mem_support]
      exact (ENNReal.ofReal_pos.mpr
        (hf_pos p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)).ne'
    · rw [hcl]; by_contra hnot; exact hp (by simp [hf_zero p hnot])
  obtain ⟨hX_supp, hY_supp⟩ := support_fst_and_snd_of_support_eq_prod
    (IsProbabilityMeasure.ne_zero (P.map (fun ω ↦ (X ω, Y ω)))) isClosed_Icc isClosed_Icc hJ_supp
  rw [map_prodMk_fst P hX hY] at hX_supp; rw [map_prodMk_snd P hX hY] at hY_supp
  have hprod_supp : Measure.support (P.map (fun ω ↦ (X ω, Y ω))) =
      Measure.support (P.map X) ×ˢ Measure.support (P.map Y) := by rw [hJ_supp, hX_supp, hY_supp]
  exact ⟨hX_supp, hY_supp, hprod_supp, indepFun_iff_isLocallyUncorrelated hX hY
    (hX_supp ▸ ordConnected_Icc) (hY_supp ▸ ordConnected_Icc) hprod_supp⟩

end PositiveJointDensity

end Papers.arxiv_2406_01849
