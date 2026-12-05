module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Spaces of metrics are
   Baire", arXiv:2402.04565, https://arxiv.org/abs/2402.04565. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04565.ContinuousPseudometric
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.PartitionOfUnity

/-!
# Baire Category Theorems for Spaces of Compatible and Complete Metrics

This module formalizes the Archimedean main results (Theorems 1.1–1.4 and Theorem 2.1) of
Yoshito Ishiki's paper *Spaces of metrics are Baire* (`arXiv:2402.04565`):

- `exists_continuousPseudometric_lebesgueNumber` and `lebesgueNumberSet_nonempty` (Theorem 2.1):
  every open covering $\mathcal{C}$ of a paracompact Hausdorff space $X$ admits a continuous
  pseudometric $D \in \mathrm{CPM}(X)$ with a positive Lebesgue number (in fact $r = 1$),
  constructed from a locally finite bump covering subordinated to $\mathcal{C}$ via the $\ell^1$
  pseudometric $D(x, y) = \sum_i |f_i(x) - f_i(y)|$.
- `isOpen_lebesgueNumberSet`, `dense_lebesgueNumberSet`, and
  `isOpen_and_dense_lebesgueNumberSet` (Theorem 1.1): $\mathrm{L}(\mathcal{C})$ is open and
  dense in $(\mathrm{CPM}(X), \mathcal{D}_X)$.
- `mem_residual_uniformIdSet` (Theorem 1.2): for every metrizable space $X$ and every
  $w \in \mathrm{CPM}(X)$, the uniform-continuity locus $\mathrm{I}(w)$ is comeager in
  $\mathrm{CPM}(X)$.
- `mem_residual_compatibleMetricSet`, `baireSpace_compatibleMetricSet`, and
  `baireSpace_compatibleMetric` (Theorem 1.3): for every metrizable space $X$, $\mathrm{Met}(X)$
  is comeager in $\mathrm{CPM}(X)$, and $(\mathrm{Met}(X), \mathcal{D}_X)$ (equivalently
  `TopologicalSpace.CompatibleMetric X`) is a Baire space.
- `mem_residual_completeMetricSet`, `mem_residual_completeMetricSet_in_compatibleMetricSet`,
  and `mem_residual_isComplete_compatibleMetric` (Theorem 1.4): for every completely metrizable
  space $X$, $\mathrm{Comp}(X)$ is comeager in both $\mathrm{CPM}(X)$ and $\mathrm{Met}(X)$.

## Main declarations

- `Papers.arxiv_2402_04565.exists_continuousPseudometric_lebesgueNumber`,
  `Papers.arxiv_2402_04565.lebesgueNumberSet_nonempty`: existence of continuous pseudometrics
  with positive Lebesgue numbers on paracompact Hausdorff spaces.
- `Papers.arxiv_2402_04565.isOpen_lebesgueNumberSet`,
  `Papers.arxiv_2402_04565.dense_lebesgueNumberSet`,
  `Papers.arxiv_2402_04565.isOpen_and_dense_lebesgueNumberSet`: openness and density of
  $\mathrm{L}(\mathcal{C})$.
- `Papers.arxiv_2402_04565.mem_residual_uniformIdSet`: comeagerness of $\mathrm{I}(w)$.
- `Papers.arxiv_2402_04565.mem_residual_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_compatibleMetric`: comeagerness and Baireness of
  $\mathrm{Met}(X)$.
- `Papers.arxiv_2402_04565.mem_residual_completeMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_completeMetricSet_in_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_isComplete_compatibleMetric`: comeagerness of
  $\mathrm{Comp}(X)$ in $\mathrm{CPM}(X)$ and $\mathrm{Met}(X)$.

## Source correspondence

- Source preprint: `smbaire.tex` (`arXiv:2402.04565`).
- Theorem 2.1:
  `Papers.arxiv_2402_04565.exists_continuousPseudometric_lebesgueNumber`,
  `Papers.arxiv_2402_04565.lebesgueNumberSet_nonempty`.
- Theorem 1.1:
  `Papers.arxiv_2402_04565.isOpen_lebesgueNumberSet`,
  `Papers.arxiv_2402_04565.dense_lebesgueNumberSet`,
  `Papers.arxiv_2402_04565.isOpen_and_dense_lebesgueNumberSet`.
- Theorem 1.2:
  `Papers.arxiv_2402_04565.mem_residual_uniformIdSet`.
- Theorem 1.3:
  `Papers.arxiv_2402_04565.mem_residual_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_compatibleMetric`.
- Theorem 1.4:
  `Papers.arxiv_2402_04565.mem_residual_completeMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_completeMetricSet_in_compatibleMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_isComplete_compatibleMetric`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04565

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal BigOperators

section LebesgueExistence

private noncomputable def bumpL1Dist {X I : Type*} [TopologicalSpace X]
    (f : BumpCovering I X univ) (x y : X) : ℝ :=
  ∑ᶠ i : I, |f i x - f i y|

private lemma bumpL1Dist_eq_sum {X I : Type*} [TopologicalSpace X]
    (f : BumpCovering I X univ) {x y : X} {S : Finset I}
    (hS : ∀ i ∉ S, f i x = 0 ∧ f i y = 0) :
    bumpL1Dist f x y = ∑ i ∈ S, |f i x - f i y| := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hiS
  obtain ⟨hx0, hy0⟩ := hS i hiS
  simp [Function.mem_support, hx0, hy0] at hi

private noncomputable def bumpL1Pseudometric {X I : Type*} [TopologicalSpace X]
    (f : BumpCovering I X univ) : ContinuousPseudometric X where
  dist := bumpL1Dist f
  dist_self x := by simp [bumpL1Dist]
  dist_comm x y := by
    classical
    let S : Finset I := (f.point_finite x).toFinset ∪ (f.point_finite y).toFinset
    have hS : ∀ i ∉ S, f i x = 0 ∧ f i y = 0 := by
      intro i hi
      simp only [S, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq, not_or, not_not] at hi
      exact hi
    rw [bumpL1Dist_eq_sum f hS, bumpL1Dist_eq_sum f fun i hi ↦ (hS i hi).symm]
    exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  dist_triangle x y z := by
    classical
    let S : Finset I :=
      (f.point_finite x).toFinset ∪ (f.point_finite y).toFinset ∪ (f.point_finite z).toFinset
    have hS : ∀ i ∉ S, f i x = 0 ∧ f i y = 0 ∧ f i z = 0 := by
      intro i hi
      simp only [S, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq, not_or, not_not] at hi
      exact ⟨hi.1.1, hi.1.2, hi.2⟩
    rw [bumpL1Dist_eq_sum f fun i hi ↦ ⟨(hS i hi).1, (hS i hi).2.2⟩,
      bumpL1Dist_eq_sum f fun i hi ↦ ⟨(hS i hi).1, (hS i hi).2.1⟩,
      bumpL1Dist_eq_sum f fun i hi ↦ ⟨(hS i hi).2.1, (hS i hi).2.2⟩,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (f i x) (f i y) (f i z)
  continuous_dist := by
    classical
    rw [continuous_iff_continuousAt]
    intro ⟨x₀, y₀⟩
    obtain ⟨U, hU_nhds, hU_fin⟩ := f.locallyFinite x₀
    obtain ⟨V, hV_nhds, hV_fin⟩ := f.locallyFinite y₀
    let S : Finset I := hU_fin.toFinset ∪ hV_fin.toFinset
    have hUV : U ×ˢ V ∈ 𝓝 (x₀, y₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hU_nhds hV_nhds
    have hev : (fun p : X × X ↦ bumpL1Dist f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
        fun p : X × X ↦ ∑ i ∈ S, |f i p.1 - f i p.2| := by
      refine Filter.eventually_of_mem hUV ?_
      rintro ⟨x, y⟩ ⟨hxU, hyV⟩
      refine bumpL1Dist_eq_sum f fun i hiS ↦ ⟨?_, ?_⟩
      · by_contra hx0
        have hiU : i ∈ hU_fin.toFinset := hU_fin.mem_toFinset.mpr ⟨x, hx0, hxU⟩
        exact hiS (Finset.mem_union_left _ hiU)
      · by_contra hy0
        have hiV : i ∈ hV_fin.toFinset := hV_fin.mem_toFinset.mpr ⟨y, hy0, hyV⟩
        exact hiS (Finset.mem_union_right _ hiV)
    have hcontS : Continuous (fun p : X × X ↦ ∑ i ∈ S, |f i p.1 - f i p.2|) := by
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have ha_cont : Continuous (fun p : X × X ↦ |f a p.1 - f a p.2|) :=
          (((f a).continuous.comp continuous_fst).sub ((f a).continuous.comp continuous_snd)).abs
        simpa [Finset.sum_insert ha, Pi.add_def] using ha_cont.add ih
    exact hcontS.continuousAt.congr_of_eventuallyEq hev

/-- Every open covering `C` of a paracompact Hausdorff space `X` admits a continuous pseudometric
`D : ContinuousPseudometric X` and a positive Lebesgue number `r > 0` (`1` in fact). -/
theorem exists_continuousPseudometric_lebesgueNumber {X I : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {C : I → Set X}
    (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    ∃ D : ContinuousPseudometric X, ∃ r : ℝ, IsLebesgueNumber C D r := by
  classical
  have _ : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  obtain ⟨f, hfsub⟩ := BumpCovering.exists_isSubordinate isClosed_univ C hCo (by simp [hCu])
  let D : ContinuousPseudometric X := bumpL1Pseudometric f
  refine ⟨D, 1, zero_lt_one, fun x ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := f.eventuallyEq_one' x (mem_univ x)
  have hfx : f i₀ x = 1 := hi₀.eq_of_nhds
  refine ⟨i₀, fun y hy ↦ ?_⟩
  rw [ContinuousPseudometric.mem_openBall_iff] at hy
  let S : Finset I :=
    (f.point_finite x).toFinset ∪ (f.point_finite y).toFinset ∪ {i₀}
  have hS : ∀ i ∉ S, f i x = 0 ∧ f i y = 0 := by
    intro i hi
    simp only [S, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_singleton,
      not_or, not_not] at hi
    exact ⟨hi.1.1, hi.1.2⟩
  have hle : |f i₀ x - f i₀ y| ≤ D x y := by
    change |f i₀ x - f i₀ y| ≤ bumpL1Dist f x y
    rw [bumpL1Dist_eq_sum f hS]
    exact Finset.single_le_sum (f := fun i ↦ |f i x - f i y|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_union_right _ (Finset.mem_singleton_self i₀))
  have hlt : |1 - f i₀ y| < 1 := by
    calc
      |1 - f i₀ y| = |f i₀ x - f i₀ y| := by rw [hfx]
      _ ≤ D x y := hle
      _ < 1 := hy
  have hpos : 0 < f i₀ y := by
    linarith [(abs_lt.mp hlt).2]
  exact hfsub i₀ (subset_closure (Function.mem_support.mpr hpos.ne'))

/-- For every open covering `C` of a paracompact Hausdorff space `X`, the Lebesgue-number locus
`lebesgueNumberSet C` is nonempty. -/
theorem lebesgueNumberSet_nonempty {X I : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {C : I → Set X}
    (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    (lebesgueNumberSet C).Nonempty := by
  obtain ⟨D, r, hr⟩ := exists_continuousPseudometric_lebesgueNumber hCo hCu
  exact ⟨D, r, hr⟩

end LebesgueExistence

section MainArchimedeanTheorems

/-- For any topological space `X` and any indexed family `C : I → Set X`, the set
`lebesgueNumberSet C` is open in `(ContinuousPseudometric X, supEDist)`. -/
theorem isOpen_lebesgueNumberSet {X I : Type*} [TopologicalSpace X] (C : I → Set X) :
    IsOpen (lebesgueNumberSet C) := by
  rw [EMetric.isOpen_iff]
  intro d ⟨r, hr0, hcov⟩
  refine ⟨ENNReal.ofReal (r / 2), ENNReal.ofReal_pos.mpr (half_pos hr0), fun e he ↦ ?_⟩
  rw [Metric.mem_eball, edist_comm] at he
  refine ⟨r / 2, half_pos hr0, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  refine ⟨i, fun y hy ↦ hi ?_⟩
  rw [ContinuousPseudometric.mem_openBall_iff] at hy ⊢
  have hdiff : |d x y - e x y| < r / 2 := ContinuousPseudometric.abs_sub_lt_of_edist_lt he x y
  have hd_lt : d x y < e x y + r / 2 := by linarith [(abs_lt.mp hdiff).2]
  linarith

/-- For every open covering `C` of a paracompact Hausdorff space `X`, `lebesgueNumberSet C` is
dense in `(ContinuousPseudometric X, supEDist)`. -/
theorem dense_lebesgueNumberSet {X I : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {C : I → Set X}
    (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    Dense (lebesgueNumberSet C) := by
  rw [EMetric.dense_iff]
  intro d ε hε
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := (ENNReal.lt_iff_exists_add_pos_lt (a := 0) (b := ε)).mp hε
  rw [zero_add] at hr₀_lt
  obtain ⟨e, l, hl0, hcov⟩ := exists_continuousPseudometric_lebesgueNumber hCo hCu
  let h : ContinuousPseudometric X := e.trunc zero_le_one
  let r : ℝ := min l (1 / 2)
  have hr_pos : 0 < r := lt_min hl0 (by norm_num)
  have h_ball : ∀ x : X, h.openBall x r ⊆ e.openBall x l := by
    intro x y hy
    rw [ContinuousPseudometric.mem_openBall_iff, ContinuousPseudometric.trunc_apply] at hy
    rw [ContinuousPseudometric.mem_openBall_iff]
    have hlt_half : min (e x y) 1 < 1 / 2 := hy.trans_le (min_le_right _ _)
    have he_eq : min (e x y) 1 = e x y := by
      refine min_eq_left ?_
      by_contra! hgt
      rw [min_eq_right hgt.le] at hlt_half
      linarith
    rw [he_eq] at hy
    exact hy.trans_le (min_le_left _ _)
  let δ : ℝ := (r₀ : ℝ) / 2
  have hδ_pos : 0 < δ := half_pos hr₀_pos
  let p : ContinuousPseudometric X := d + ContinuousPseudometric.smulOfNonneg hδ_pos.le h
  refine ⟨p, ?_, ?_⟩
  · have hbound : edist d p ≤ ENNReal.ofReal δ := by
      refine (ContinuousPseudometric.edist_le_ofReal_iff hδ_pos.le).mpr fun x y ↦ ?_
      have heq : d x y - p x y = -(δ * h x y) := by
        change d x y - (d x y + δ * h x y) = -(δ * h x y)
        ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hδ_pos.le (h.dist_nonneg x y))]
      have hh_le : h x y ≤ 1 := min_le_right _ _
      nlinarith
    have hlt_r₀ : ENNReal.ofReal δ < (r₀ : ℝ≥0∞) := by
      have hcast : (r₀ : ℝ≥0∞) = ENNReal.ofReal (r₀ : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (half_lt_self hr₀_pos)
    change edist p d < ε
    rw [edist_comm]
    exact hbound.trans_lt (hlt_r₀.trans hr₀_lt)
  · refine ⟨δ * r, mul_pos hδ_pos hr_pos, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨i, fun y hy ↦ hi (h_ball x ?_)⟩
    rw [ContinuousPseudometric.mem_openBall_iff] at hy ⊢
    have hle : δ * h x y ≤ p x y := by
      change δ * h x y ≤ d x y + δ * h x y
      exact le_add_of_nonneg_left (d.dist_nonneg x y)
    exact lt_of_mul_lt_mul_left (hle.trans_lt hy) hδ_pos.le

/-- For every open covering `C` of a paracompact Hausdorff space `X`, `lebesgueNumberSet C` is
open and dense in `(ContinuousPseudometric X, supEDist)`. -/
theorem isOpen_and_dense_lebesgueNumberSet {X I : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {C : I → Set X}
    (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    IsOpen (lebesgueNumberSet C) ∧ Dense (lebesgueNumberSet C) :=
  ⟨isOpen_lebesgueNumberSet C, dense_lebesgueNumberSet hCo hCu⟩

/-- For every metrizable space `X` and every `w : ContinuousPseudometric X`, the uniform-continuity
locus `uniformIdSet w` is comeager (`residual`) in `(ContinuousPseudometric X, supEDist)`. -/
theorem mem_residual_uniformIdSet {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (w : ContinuousPseudometric X) :
    uniformIdSet w ∈ residual (ContinuousPseudometric X) := by
  have _ : ParacompactSpace X := by
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  let O : ℕ → X → Set X := fun n x ↦ w.openBall x ((1 / 2 : ℝ) ^ n)
  have hOo : ∀ n x, IsOpen (O n x) := fun n x ↦ w.isOpen_openBall x _
  have hOu : ∀ n, ⋃ x : X, O n x = univ := fun n ↦ by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨x, w.mem_openBall_self x (by positivity)⟩
  have hres : (⋂ n : ℕ, lebesgueNumberSet (O n)) ∈ residual (ContinuousPseudometric X) := by
    have _ : BaireSpace (ContinuousPseudometric X) := baireSpace_continuousPseudometric X
    rw [mem_residual]
    refine ⟨⋂ n : ℕ, lebesgueNumberSet (O n), Subset.rfl, ?_, ?_⟩
    · exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_lebesgueNumberSet (O n)
    · exact dense_iInter_of_isOpen_nat (fun n ↦ isOpen_lebesgueNumberSet (O n))
        fun n ↦ dense_lebesgueNumberSet (hOo n) (hOu n)
  refine mem_of_superset hres fun d hd ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hdm : d ∈ lebesgueNumberSet (O (m + 1)) := mem_iInter.mp hd (m + 1)
  obtain ⟨δ, hδ_pos, hcov⟩ := hdm
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hcov x
  have hzx : w z x < (1 / 2 : ℝ) ^ (m + 1) :=
    hz (d.mem_openBall_self x hδ_pos)
  have hzy : w z y < (1 / 2 : ℝ) ^ (m + 1) :=
    hz hxy
  have htri : w x y ≤ w z x + w z y := by
    rw [w.dist_comm z x]
    exact w.dist_triangle x z y
  have hpow : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    ring
  linarith

/-- For every metrizable space `X`, `compatibleMetricSet X` is comeager (`residual`) in
`(ContinuousPseudometric X, supEDist)`. -/
theorem mem_residual_compatibleMetricSet (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    compatibleMetricSet X ∈ residual (ContinuousPseudometric X) := by
  obtain ⟨m⟩ :=
    (PaperLib.TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mpr
      inferInstance
  let w : ContinuousPseudometric X := toContinuousPseudometric m
  have hw : w ∈ compatibleMetricSet X := toContinuousPseudometric_mem_compatibleMetricSet m
  exact mem_of_superset (mem_residual_uniformIdSet w) (uniformIdSet_subset_compatibleMetricSet hw)

/-- For every metrizable space `X`, `(compatibleMetricSet X, supEDist)` is a Baire space. -/
theorem baireSpace_compatibleMetricSet (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    BaireSpace (compatibleMetricSet X) := by
  have _ : BaireSpace (ContinuousPseudometric X) := baireSpace_continuousPseudometric X
  exact baireSpace_of_mem_residual (mem_residual_compatibleMetricSet X)

/-- For every metrizable space `X`, `TopologicalSpace.CompatibleMetric X` is a Baire space. -/
theorem baireSpace_compatibleMetric (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    BaireSpace (PaperLib.TopologicalSpace.CompatibleMetric X) := by
  have _ : BaireSpace (compatibleMetricSet X) := baireSpace_compatibleMetricSet X
  exact (compatibleMetricHomeomorph X).isOpenEmbedding.baireSpace

/-- For every completely metrizable space `X`, `completeMetricSet X` is comeager (`residual`) in
`(ContinuousPseudometric X, supEDist)`. -/
theorem mem_residual_completeMetricSet (X : Type*) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] :
    completeMetricSet X ∈ residual (ContinuousPseudometric X) := by
  let m : PaperLib.TopologicalSpace.CompatibleMetric X :=
    PaperLib.TopologicalSpace.CompatibleMetric.ofMetricSpace (completelyMetrizableMetric X) rfl
  have hm_comp : m.IsComplete := by
    rw [PaperLib.TopologicalSpace.CompatibleMetric.isComplete_def]
    have hu : m.toMetricSpace.toUniformSpace = (completelyMetrizableMetric X).toUniformSpace := by
      refine UniformSpace.ext ?_
      rw [@PseudoMetricSpace.uniformity_dist X m.toMetricSpace.toPseudoMetricSpace,
        @PseudoMetricSpace.uniformity_dist X (completelyMetrizableMetric X).toPseudoMetricSpace]
      rfl
    rw [hu]
    exact complete_completelyMetrizableMetric X
  let w : ContinuousPseudometric X := toContinuousPseudometric m
  have hw_met : w ∈ compatibleMetricSet X := toContinuousPseudometric_mem_compatibleMetricSet m
  have hw_comp : w.IsComplete := (isComplete_toContinuousPseudometric_iff m).mpr hm_comp
  refine mem_of_superset (mem_residual_uniformIdSet w) fun d hd ↦ ?_
  refine ⟨uniformIdSet_subset_compatibleMetricSet hw_met hd, ?_⟩
  rw [ContinuousPseudometric.isComplete_def]
  refine @Metric.complete_of_cauchySeq_tendsto X d.toPseudoMetricSpace ?_
  intro u hu
  have huw : @CauchySeq X ℕ w.toPseudoMetricSpace.toUniformSpace _ u := by
    let _ : PseudoMetricSpace X := w.toPseudoMetricSpace
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, himp⟩ := hd ε hε
    obtain ⟨N, hN⟩ := by
      let _ : PseudoMetricSpace X := d.toPseudoMetricSpace
      exact Metric.cauchySeq_iff.mp hu δ hδ
    exact ⟨N, fun m hm n hn ↦ himp (u m) (u n) (hN m hm n hn)⟩
  obtain ⟨p, hp⟩ := @cauchySeq_tendsto_of_complete X ℕ w.toPseudoMetricSpace.toUniformSpace _
    hw_comp u huw
  refine ⟨p, ?_⟩
  have hd_gen : d.GeneratesTopology := uniformIdSet_subset_compatibleMetricSet hw_met hd
  have hw_gen : w.GeneratesTopology := hw_met
  let _ : PseudoMetricSpace X := d.toPseudoMetricSpace
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (hd_gen.2 {y | d p y < ε}).mp
    (d.isOpen_openBall p ε) p (by simp [hε])
  obtain ⟨η, hη_pos, hη_sub⟩ := (hw_gen.2 {y | d p y < δ}).mp
    (d.isOpen_openBall p δ) p (by simp [hδ_pos])
  obtain ⟨N, hN⟩ := by
    let _ : PseudoMetricSpace X := w.toPseudoMetricSpace
    exact Metric.tendsto_atTop.mp hp η hη_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hwn : w (u n) p < η := hN n hn
  have hwp : w p (u n) < η := by rwa [w.dist_comm p (u n)]
  have hdn : d p (u n) < δ := hη_sub (u n) hwp
  have hdp : d p (u n) < ε := hδ_sub (u n) hdn
  simpa [ContinuousPseudometric.toPseudoMetricSpace_dist, d.dist_comm (u n) p] using hdp

/-- For every completely metrizable space `X`, `completeMetricSet X` is comeager (`residual`) in
`(compatibleMetricSet X, supEDist)`. -/
theorem mem_residual_completeMetricSet_in_compatibleMetricSet (X : Type*) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] :
    (Subtype.val : compatibleMetricSet X → ContinuousPseudometric X) ⁻¹' completeMetricSet X ∈
      residual (compatibleMetricSet X) := by
  have _ : BaireSpace (ContinuousPseudometric X) := baireSpace_continuousPseudometric X
  exact mem_residual_subtype_of_mem_residual (completeMetricSet_subset_compatibleMetricSet X)
    (mem_residual_completeMetricSet X)

/-- For every completely metrizable space `X`, the set of complete compatible metrics is comeager
(`residual`) in `TopologicalSpace.CompatibleMetric X`. -/
theorem mem_residual_isComplete_compatibleMetric (X : Type*) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] :
    {m : PaperLib.TopologicalSpace.CompatibleMetric X | m.IsComplete} ∈
      residual (PaperLib.TopologicalSpace.CompatibleMetric X) := by
  let h := compatibleMetricHomeomorph X
  have hpre :
      h ⁻¹' ((Subtype.val : compatibleMetricSet X → ContinuousPseudometric X) ⁻¹'
        completeMetricSet X) =
        {m : PaperLib.TopologicalSpace.CompatibleMetric X | m.IsComplete} := by
    ext m
    change m ∈ h ⁻¹' ((Subtype.val : compatibleMetricSet X → ContinuousPseudometric X) ⁻¹'
      completeMetricSet X) ↔ m.IsComplete
    rw [mem_preimage, mem_preimage, mem_completeMetricSet_iff]
    have hval : (h m : ContinuousPseudometric X) = toContinuousPseudometric m := rfl
    rw [hval, isComplete_toContinuousPseudometric_iff]
    exact and_iff_right (toContinuousPseudometric_mem_compatibleMetricSet m)
  rw [← hpre]
  have _ : BaireSpace (compatibleMetricSet X) := baireSpace_compatibleMetricSet X
  have _ : BaireSpace (PaperLib.TopologicalSpace.CompatibleMetric X) :=
    baireSpace_compatibleMetric X
  obtain ⟨G, hGsub, hGδ, hGd⟩ := mem_residual.mp
    (mem_residual_completeMetricSet_in_compatibleMetricSet X)
  rw [mem_residual]
  refine ⟨h ⁻¹' G, preimage_mono hGsub, hGδ.preimage h.continuous, ?_⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨y, hyG, hyU⟩ := hGd.exists_mem_open (h.isOpenMap U hUo) (hUne.image h)
  obtain ⟨x, hxU, rfl⟩ := hyU
  exact ⟨x, hxU, hyG⟩

end MainArchimedeanTheorems

end Papers.arxiv_2402_04565
