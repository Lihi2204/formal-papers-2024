module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v2,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.WeakMeanMetric
public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Properties of Weak Mean Equicontinuous Systems

This module establishes the empirical-measure preliminaries of Section 2.2 and the structural and
ergodic properties of weakly mean equicontinuous dynamical systems from Section 3 of Zhongxuan Yang
and Xiaojun Huang, *"A note on weak mean equicontinuity and strong mean sensitivity"*,
`arXiv:2401.09741v2`:

1. Nonemptiness and $T$-invariance of empirical limit measures $M_x$, and equivalence between
   observable-generic points (`IsGenericObsPt`) and generic points (`Dynamics.IsGenericPoint`).
2. Uniformity of weak mean equicontinuity on compact pseudometric spaces.
3. Borel measurability of the weakly mean asymptotic, weakly mean proximal, and strong mean
   proximal cells and relations.
4. Weak mean asymptoticity of proximal and regionally proximal pairs, descent under topological
   semiconjugacies (Theorem 3.5), coordinate projections of products (Theorem 3.6), non-invariance
   under self-products (Remark 3.7), and the permutation exceedance-density characterization.
5. Unique ergodicity of orbit closures and transitive systems, minimality of ergodic measure
   supports (with uniform recurrence of support points), and full system support equivalence.

## Main declarations

* `Papers.arxiv_2401_09741.nonempty_empiricalLimitMeasures`,
  `empiricalLimitMeasures_subset_invariantProbMeasures`, `isGenericObsPt_iff_exists_isGenericPoint`,
  `IsGenericPoint.mem_invariantProbMeasures`
* `Papers.arxiv_2401_09741.isWeaklyMeanEquicontinuous_uniform`,
  `isWeaklyMeanEquicontinuous_iff_uniform`
* `Papers.arxiv_2401_09741.measurableSet_weakMeanAsymptoticRel`,
  `measurableSet_weakMeanAsymptoticCell`, `measurableSet_weakMeanProximalRel`,
  `measurableSet_weakMeanProximalCell`, `measurableSet_strongMeanProximalRel`,
  `measurableSet_strongMeanProximalCell`
* `Papers.arxiv_2401_09741.IsWeaklyMeanEquicontinuous`
  `.isWeaklyMeanAsymptoticPair_of_isProximalPair`,
  `isWeaklyMeanAsymptoticPair_of_isRegionallyProximalPair`
* `Papers.arxiv_2401_09741.IsTopologicalSemiconj.isWeaklyMeanEquicontinuous`,
  `isWeaklyMeanEquicontinuous_fst_of_prod`, `isWeaklyMeanEquicontinuous_snd_of_prod`,
  `exists_isWeaklyMeanEquicontinuous_not_prod_self`,
  `isWeaklyMeanEquicontinuous_iff_limsup_permExceedCount`
* `Papers.arxiv_2401_09741.IsWeaklyMeanEquicontinuous.isUniquelyErgodic_closure_orbit`,
  `isUniquelyErgodic_of_isPointTransitive`, `isMinimalSubset_support_of_ergodic`,
  `closure_orbit_eq_support_of_mem_support`, `isMinimalSubset_closure_orbit_of_mem_support`,
  `isUniformlyRecurrentPt_of_mem_support`, `isMinimalMap_iff_systemSupport_eq_univ`

## Source correspondence

* Section 2.2 (`main.tex`, lines 174, 176–180): empirical limit
  measures $M_x$ and generic points (`IsGenericObsPt`, `Dynamics.IsGenericPoint`).
* Section 3 (`main.tex`, lines 235–468): Propositions 3.1–3.4,
  Theorems 3.5–3.6, Remark 3.7, Theorem 3.8, and Lemmas 3.9–3.11.

## Formalization Notes

* Proposition 3.1 (`main.tex:285–302`) includes an unused $\delta > 0$ and states Borel
  measurability for $\mathrm{WMProx}$ while proving it for $\mathrm{WMAsym}$; Proposition 3.2
  (`main.tex:304–322`) includes an unused $\delta > 0$ and writes $\mathrm{SMAsym}$ for
  $\mathrm{SMProx}$. Both $\mathrm{WMAsym}$ and $\mathrm{WMProx}$, as well as $\mathrm{SMProx}$,
  are proved Borel below.
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-! ### Empirical Limit Measures and Generic Points (Section 2.2) -/

section EmpiricalMeasures

private lemma sum_range_shift_sub {R : Type*} [Ring R] (h : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), h (k + 1) - ∑ k ∈ Finset.range (n + 1), h k = h (n + 1) - h 0 := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ]
  simp [Fin.val_last, add_comm]

private lemma sum_range_succ_eq_zero_add {R : Type*} [AddCommMonoid R] (h : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), h k = h 0 + ∑ k ∈ Finset.range n, h (k + 1) := by
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]; simp

private lemma integral_occupationProbMeasure_bcf {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) (x : X) (g : X →ᵇ ℝ) (n : ℕ) :
    ∫ z, g z ∂((occupationProbMeasure (fun k ↦ T^[k] x) n : ProbabilityMeasure X) : Measure X) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (T^[k] x) := by
  rw [coe_occupationProbMeasure,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable]

private lemma tendsto_occupationAvg_sub_cesaro_zero {X : Type*} [TopologicalSpace X]
    (T : X → X) (x : X) (g : X →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (T^[k] x) -
        (∑ k ∈ Finset.range n, g (T^[k + 1] x)) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖g‖))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let S : ℝ := ∑ k ∈ Finset.range n, g (T^[k + 1] x)
  have hsum : ∑ k ∈ Finset.range (n + 1), g (T^[k] x) = g x + S := by
    simpa [S] using sum_range_succ_eq_zero_add (fun k ↦ g (T^[k] x)) n
  have hS_abs : |S| ≤ (n : ℝ) * ‖g‖ := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ g.norm_coe_le_norm _).trans_eq (by simp))
  have hgx : |g x| ≤ ‖g‖ := g.norm_coe_le_norm x
  rw [Real.norm_eq_abs, show ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (T^[k] x) -
      S / (n : ℝ) = g x / ((n : ℝ) + 1) - S / ((n : ℝ) * ((n : ℝ) + 1)) by
    rw [hsum]; push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring]
  calc |g x / ((n : ℝ) + 1) - S / ((n : ℝ) * ((n : ℝ) + 1))|
      ≤ |g x| / ((n : ℝ) + 1) + |S| / ((n : ℝ) * ((n : ℝ) + 1)) :=
        (abs_sub _ _).trans (by rw [abs_div, abs_div, abs_of_pos hn1_pos,
          abs_of_pos (mul_pos hn_pos hn1_pos)])
    _ ≤ ‖g‖ / ((n : ℝ) + 1) + ((n : ℝ) * ‖g‖) / ((n : ℝ) * ((n : ℝ) + 1)) := by gcongr
    _ = ((n : ℝ) + 1)⁻¹ * (2 * ‖g‖) := by field_simp [hn_pos.ne', hn1_pos.ne']; ring

/-- For any map $T : X \to X$ on a compact metric Borel space and any $x \in X$, the set $M_x$ of
weak-$*$ cluster points of the empirical occupation measures of $x$ is nonempty
(`main.tex:174`). -/
theorem nonempty_empiricalLimitMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X) (x : X) :
    (empiricalLimitMeasures T x).Nonempty := by
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure X)) :=
    Dynamics.isSeqCompact_of_isCompact_probabilityMeasure Dynamics.isCompact_probabilityMeasure_univ
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ :=
    hseq (fun n : ℕ ↦ Set.mem_univ (occupationProbMeasure (fun k ↦ T^[k] x) n))
  refine ⟨μ, mem_empiricalLimitMeasures_iff.mpr (ClusterPt.mono hφ_lim.mapClusterPt
    ((Filter.tendsto_map (f := occupationProbMeasure (fun k ↦ T^[k] x))).comp
      hφ_mono.tendsto_atTop))⟩

/-- For a continuous map $T : X \to X$ on a metric Borel space and any $x \in X$, every
empirical limit measure $\mu \in M_x$ is $T$-invariant (`main.tex:174`). -/
theorem empiricalLimitMeasures_subset_invariantProbMeasures {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (x : X) : empiricalLimitMeasures T x ⊆ Dynamics.invariantProbMeasures T := by
  intro μ hμ; rw [mem_empiricalLimitMeasures_iff] at hμ
  rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq hT]; intro g
  let gT : X →ᵇ ℝ := g.compContinuous ⟨T, hT⟩
  let Φ : ProbabilityMeasure X → ℝ := fun ν ↦ ∫ z, gT z ∂(ν : Measure X) - ∫ z, g z ∂(ν : Measure X)
  have hcl : ClusterPt (Φ μ)
      (Filter.map (Φ ∘ occupationProbMeasure (fun k ↦ T^[k] x)) atTop) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction gT).sub
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        g)).continuousAt.mapClusterPt hμ
  have htend : Tendsto (Φ ∘ occupationProbMeasure (fun k ↦ T^[k] x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (by simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖g‖))
    intro n; dsimp only [Function.comp_apply, Φ]
    rw [integral_occupationProbMeasure_bcf T x gT n, integral_occupationProbMeasure_bcf T x g n]
    simp_rw [show ∀ k : ℕ, gT (T^[k] x) = g (T^[k + 1] x) from fun k ↦ by
      simp [gT, Function.iterate_succ_apply']]
    rw [← mul_sub, sum_range_shift_sub (fun k ↦ g (T^[k] x)) n, Function.iterate_zero_apply,
      Real.norm_eq_abs, abs_mul]
    have h1 := g.norm_coe_le_norm (T^[n + 1] x); have h2 := g.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1 h2
    rw [show |(((n + 1 : ℕ) : ℝ)⁻¹)| = ((n : ℝ) + 1)⁻¹ by
      push_cast; exact abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by positivity)
  exact sub_eq_zero.mp (by simpa [Φ, gT] using eq_of_nhds_neBot (hcl.mono htend))

/-- If $x \in X$ is generic for $\mu$ under a continuous map $T : X \to X$ on a metric
Borel space, then $\mu$ is a $T$-invariant probability measure. -/
theorem IsGenericPoint.mem_invariantProbMeasures {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {x : X}
    {μ : ProbabilityMeasure X} (hx : Dynamics.IsGenericPoint T x μ) :
    μ ∈ Dynamics.invariantProbMeasures T :=
  empiricalLimitMeasures_subset_invariantProbMeasures hT x
    (mem_empiricalLimitMeasures_iff.mpr (Dynamics.isGenericPoint_iff.mp hx).mapClusterPt)

/-- A point $x \in X$ is observable-generic (`IsGenericObsPt T x`, `main.tex:176–180`) if and
only if it is generic for some Borel probability measure $\mu$ on $X$. -/
theorem isGenericObsPt_iff_exists_isGenericPoint {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} {x : X} :
    IsGenericObsPt T x ↔ ∃ μ : ProbabilityMeasure X, Dynamics.IsGenericPoint T x μ := by
  rw [isGenericObsPt_iff]
  constructor
  · intro hobs
    obtain ⟨μ, hμ⟩ := nonempty_empiricalLimitMeasures T x
    rw [mem_empiricalLimitMeasures_iff] at hμ
    refine ⟨μ, Dynamics.isGenericPoint_iff.mpr
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_)⟩
    obtain ⟨c, hc⟩ := hobs g.toContinuousMap
    have havg : Tendsto (fun n ↦ ∫ z, g z ∂
        ((occupationProbMeasure (fun k ↦ T^[k] x) n : ProbabilityMeasure X) : Measure X))
        atTop (𝓝 c) := by
      have hsum := (tendsto_occupationAvg_sub_cesaro_zero T x g).add hc
      simp only [zero_add, BoundedContinuousFunction.coe_toContinuousMap, sub_add_cancel] at hsum
      exact hsum.congr fun n ↦ (integral_occupationProbMeasure_bcf T x g n).symm
    let Φ : ProbabilityMeasure X → ℝ := fun ν ↦ ∫ z, g z ∂(ν : Measure X)
    have hcl : ClusterPt (Φ μ) (Filter.map (Φ ∘ occupationProbMeasure (fun k ↦ T^[k] x)) atTop) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.mapClusterPt
        hμ
    exact (by simpa [Φ] using eq_of_nhds_neBot (hcl.mono havg)) ▸ havg
  · rintro ⟨μ, hμ⟩ f
    rw [Dynamics.isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hμ
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
    have hdiff := (hμ g).sub (tendsto_occupationAvg_sub_cesaro_zero T x g)
    simp only [sub_zero] at hdiff
    refine ⟨∫ z, g z ∂(μ : Measure X), hdiff.congr fun n ↦ ?_⟩
    rw [integral_occupationProbMeasure_bcf T x g n]; simp [g]

end EmpiricalMeasures

/-! ### Uniform Weak Mean Equicontinuity on Compact Spaces -/

section Uniformity

/-- On a compact pseudometric space, pointwise weak mean equicontinuity implies uniform weak mean
equicontinuity: for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\overline{F}(x, y) < \varepsilon$ whenever $d(x, y) < \delta$. -/
theorem isWeaklyMeanEquicontinuous_uniform {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : IsWeaklyMeanEquicontinuous T) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → upperWeakMeanDist T x y < ε := by
  intro ε hε; simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff] at hT
  choose r hr_pos hr_lt using fun z : X ↦ hT z (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr_pos z)⟩)
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hδ x (Set.mem_univ x)
  have htri := upperWeakMeanDist_triangle T x z y; rw [upperWeakMeanDist_comm T x z] at htri
  linarith [hr_lt z x (hz (Metric.mem_ball_self hδ_pos)),
    hr_lt z y (hz (Metric.mem_ball.mpr (by simpa [dist_comm] using hxy)))]

/-- On a compact pseudometric space, weak mean equicontinuity is equivalent to uniform weak mean
equicontinuity. -/
theorem isWeaklyMeanEquicontinuous_iff_uniform {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} :
    IsWeaklyMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → upperWeakMeanDist T x y < ε :=
  ⟨isWeaklyMeanEquicontinuous_uniform, fun h ↦ by
    simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff]
    intro x ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := h ε hε
    exact ⟨δ, hδ_pos, fun y hy ↦ hδ x y (by simpa [dist_comm] using Metric.mem_ball.mp hy)⟩⟩

end Uniformity

/-! ### Borel Measurability of Asymptotic and Proximal Relations and Cells -/

section BorelMeasurability

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert _ _ hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_inf'_lt_iff {ι α : Type*} [LinearOrder α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α} {a : α} : s.inf' hs f < a ↔ ∃ i ∈ s, f i < a :=
  ⟨fun h ↦ let ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hs f; ⟨i, hi, he ▸ h⟩,
    fun ⟨_, hi, hlt⟩ ↦ (Finset.inf'_le f hi).trans_lt hlt⟩

private lemma tendsto_zero_iff_forall_nat_lt {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Tendsto u atTop (𝓝 0) ↔ ∀ m : ℕ, ∃ l : ℕ, ∀ n, l ≤ n → u n < 1 / (m + 1 : ℝ) := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h m ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h (1 / (m + 1 : ℝ)) (by positivity)
    exact ⟨l, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (hu n)] using hl n hn⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨l, hl⟩ := h m
    exact ⟨l, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]; exact (hl n hn).trans hm⟩

private lemma liminf_eq_zero_iff_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    liminf u atTop = 0 ↔
      (∀ m l : ℕ, ∃ n, l ≤ n ∧ u n < 1 / (m + 1 : ℝ)) ∨
        (∀ M : ℕ, ∃ l : ℕ, ∀ n, l ≤ n → (M : ℝ) ≤ u n) := by
  let S : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, a ≤ u n}
  by_cases hBdd : BddAbove S
  · have hCobd : IsCoboundedUnder (· ≥ ·) atTop u := hBdd
    have hBd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu⟩
    have hnoUnb : ¬ ∀ M : ℕ, ∃ l : ℕ, ∀ n, l ≤ n → (M : ℝ) ≤ u n := fun hM ↦ by
      obtain ⟨b, hb⟩ := hBdd; obtain ⟨M, hMb⟩ := exists_nat_gt b; obtain ⟨l, hl⟩ := hM M
      exact hMb.not_ge (hb (eventually_atTop.mpr ⟨l, hl⟩))
    rw [or_iff_left hnoUnb, le_antisymm_iff,
      and_iff_left (le_liminf_of_le hCobd (Eventually.of_forall hu)), liminf_le_iff hCobd hBd]
    refine ⟨fun h m l ↦ (frequently_atTop.mp (h (1 / (m + 1 : ℝ)) (by positivity))) l,
      fun h y hy ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hy
    exact frequently_atTop.mpr fun l ↦ let ⟨n, hnl, hnu⟩ := h m l; ⟨n, hnl, hnu.trans hm⟩
  · have hUnb : ∀ M : ℕ, ∃ l : ℕ, ∀ n, l ≤ n → (M : ℝ) ≤ u n := fun M ↦ by
      by_contra hnot
      refine hBdd ⟨(M : ℝ), fun a ha ↦ not_lt.mp fun hlt ↦ ?_⟩
      obtain ⟨l, hl⟩ := eventually_atTop.mp ha
      exact hnot ⟨l, fun n hn ↦ hlt.le.trans (hl n hn)⟩
    exact iff_of_true (Real.sSup_of_not_bddAbove hBdd) (Or.inr hUnb)

private lemma continuous_permDist_avg {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (fun p : X × X ↦
      (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) / (n : ℝ)) :=
  (continuous_finset_sum_real Finset.univ fun _ _ ↦
    ((hT.iterate _).comp continuous_fst).dist ((hT.iterate _).comp continuous_snd)).div_const _

private lemma isOpen_weakMeanStep_lt_rel {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsOpen {p : X × X | weakMeanStep T n p.1 p.2 < r} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.eq_univ_of_forall fun p ↦ by simp [weakMeanStep_zero, hr] :
      {p : X × X | weakMeanStep T 0 p.1 p.2 < r} = Set.univ) ▸ isOpen_univ
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : {p : X × X | weakMeanStep T n p.1 p.2 < r} =
        ⋃ σ : Equiv.Perm (Fin n),
          {p : X × X | (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) /
            (n : ℝ) < r} := by
      ext p; simp only [Set.mem_ofPred_eq, weakMeanStep_def, permDistSum_def,
        div_lt_iff₀ hn_pos, finset_inf'_lt_iff, Finset.mem_univ, true_and, Set.mem_iUnion]
    exact heq ▸ isOpen_iUnion fun σ ↦ isOpen_lt (continuous_permDist_avg hT σ) continuous_const

private lemma isOpen_strongMeanStep_lt_rel {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsOpen {p : X × X | strongMeanStep T n p.1 p.2 < r} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.eq_univ_of_forall fun p ↦ by simp [strongMeanStep_def, hr] :
      {p : X × X | strongMeanStep T 0 p.1 p.2 < r} = Set.univ) ▸ isOpen_univ
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : {p : X × X | strongMeanStep T n p.1 p.2 < r} =
        ⋂ σ : Equiv.Perm (Fin n),
          {p : X × X | (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) /
            (n : ℝ) < r} := by
      ext p; simp only [Set.mem_ofPred_eq, strongMeanStep_def, div_lt_iff₀ hn_pos,
        Finset.sup'_lt_iff, Finset.mem_univ, true_implies, Set.mem_iInter]
    exact heq ▸ isOpen_iInter_of_finite fun σ ↦
      isOpen_lt (continuous_permDist_avg hT σ) continuous_const

private lemma strongMeanStep_nonneg {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : 0 ≤ strongMeanStep T n x y := by
  rw [strongMeanStep_def]
  exact div_nonneg ((Finset.le_sup'_iff Finset.univ_nonempty).mpr
    ⟨Equiv.refl (Fin n), Finset.mem_univ _, Finset.sum_nonneg fun _ _ ↦ dist_nonneg⟩)
    (Nat.cast_nonneg n)

private lemma isClosed_le_of_isOpen_lt {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf_nonneg : ∀ a, 0 ≤ f a) (hf_open : ∀ r > 0, IsOpen {a | f a < r}) (r : ℝ) :
    IsClosed {a | r ≤ f a} := by
  by_cases hr : 0 < r
  · exact (by ext a; simp : {a | r ≤ f a} = ({a | f a < r})ᶜ) ▸ (hf_open r hr).isClosed_compl
  · exact (Set.eq_univ_of_forall (s := {a | r ≤ f a}) fun a ↦
      (not_lt.mp hr).trans (hf_nonneg a)) ▸ isClosed_univ

private lemma measurableSet_liminf_eq_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {f : ℕ → α → ℝ} (hf_nonneg : ∀ n a, 0 ≤ f n a)
    (hf_open : ∀ n, ∀ r > 0, IsOpen {a | f n a < r}) :
    MeasurableSet {a | liminf (fun n ↦ f n a) atTop = 0} := by
  have heq : {a | liminf (fun n ↦ f n a) atTop = 0} =
      (⋂ m : ℕ, ⋂ l : ℕ, ⋃ (n : ℕ) (_ : l ≤ n), {a | f n a < 1 / (m + 1 : ℝ)}) ∪
      (⋂ M : ℕ, ⋃ l : ℕ, ⋂ (n : ℕ) (_ : l ≤ n), {a | (M : ℝ) ≤ f n a}) := by
    ext a; simp only [Set.mem_union, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact liminf_eq_zero_iff_of_nonneg (fun n ↦ hf_nonneg n a)
  exact heq ▸ MeasurableSet.union
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (hf_open n _ (by positivity)).measurableSet)
    (MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦
        (isClosed_le_of_isOpen_lt (hf_nonneg n) (hf_open n) M).measurableSet)

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the weakly mean
asymptotic relation $\mathrm{WMAsym}(T)$ is a Borel subset of $X \times X$. -/
theorem measurableSet_weakMeanAsymptoticRel {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) : MeasurableSet (weakMeanAsymptoticRel T) := by
  have heq : weakMeanAsymptoticRel T = ⋂ m : ℕ, ⋃ l : ℕ, ⋂ (n : ℕ) (_ : l ≤ n),
      {p : X × X | weakMeanStep T n p.1 p.2 < 1 / (m + 1 : ℝ)} := by
    ext p; simp only [mem_weakMeanAsymptoticRel_iff, isWeaklyMeanAsymptoticPair_iff,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact tendsto_zero_iff_forall_nat_lt fun n ↦ weakMeanStep_nonneg T n p.1 p.2
  exact heq ▸ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_weakMeanStep_lt_rel hT n (by positivity)).measurableSet

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the weakly mean
asymptotic cell $\mathrm{WMAsym}(T, x)$ is a Borel subset of $X$ for every $x \in X$. -/
theorem measurableSet_weakMeanAsymptoticCell {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (x : X) : MeasurableSet (weakMeanAsymptoticCell T x) :=
  (by ext y; simp : weakMeanAsymptoticCell T x = (fun y : X ↦ (x, y)) ⁻¹' weakMeanAsymptoticRel T)
    ▸ (measurableSet_weakMeanAsymptoticRel hT).preimage
      (continuous_const.prodMk continuous_id).measurable

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the weakly mean
proximal relation $\mathrm{WMProx}(T)$ is a Borel subset of $X \times X$. -/
theorem measurableSet_weakMeanProximalRel {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) : MeasurableSet (weakMeanProximalRel T) :=
  (by ext p; simp [mem_weakMeanProximalRel_iff, isWeaklyMeanProximalPair_iff,
      lowerWeakMeanDist_def] :
    weakMeanProximalRel T = {p : X × X | liminf (fun n ↦ weakMeanStep T n p.1 p.2) atTop = 0}) ▸
    measurableSet_liminf_eq_zero (fun n p ↦ weakMeanStep_nonneg T n p.1 p.2)
      (fun n _ hr ↦ isOpen_weakMeanStep_lt_rel hT n hr)

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the weakly mean
proximal cell $\mathrm{WMProx}(T, x)$ is a Borel subset of $X$ for every $x \in X$. -/
theorem measurableSet_weakMeanProximalCell {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (x : X) : MeasurableSet (weakMeanProximalCell T x) :=
  (by ext y; simp : weakMeanProximalCell T x = (fun y : X ↦ (x, y)) ⁻¹' weakMeanProximalRel T)
    ▸ (measurableSet_weakMeanProximalRel hT).preimage
      (continuous_const.prodMk continuous_id).measurable

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the strong mean
proximal relation $\mathrm{SMProx}(T)$ is a Borel subset of $X \times X$. -/
theorem measurableSet_strongMeanProximalRel {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) : MeasurableSet (strongMeanProximalRel T) :=
  (by ext p; simp [mem_strongMeanProximalRel_iff, isStrongMeanProximalPair_iff] :
    strongMeanProximalRel T =
      {p : X × X | liminf (fun n ↦ strongMeanStep T n p.1 p.2) atTop = 0}) ▸
    measurableSet_liminf_eq_zero (fun n p ↦ strongMeanStep_nonneg T n p.1 p.2)
      (fun n _ hr ↦ isOpen_strongMeanStep_lt_rel hT n hr)

/-- For a continuous map $T$ on a second-countable Borel pseudometric space $X$, the strong mean
proximal cell $\mathrm{SMProx}(T, x)$ is a Borel subset of $X$ for every $x \in X$. -/
theorem measurableSet_strongMeanProximalCell {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (x : X) : MeasurableSet (strongMeanProximalCell T x) :=
  (by ext y; simp : strongMeanProximalCell T x = (fun y : X ↦ (x, y)) ⁻¹' strongMeanProximalRel T)
    ▸ (measurableSet_strongMeanProximalRel hT).preimage
      (continuous_const.prodMk continuous_id).measurable

end BorelMeasurability

/-! ### Proximality, Factor Maps, Products, and Exceedance Counts -/

section StructuralProperties

private lemma isWeaklyMeanAsymptoticPair_of_upperWeakMeanDist_le_zero {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} {x y : X}
    (h : upperWeakMeanDist T x y ≤ 0) : IsWeaklyMeanAsymptoticPair T x y := by
  rw [isWeaklyMeanAsymptoticPair_iff, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
    ((upperWeakMeanDist_def T x y ▸ h).trans_lt hε) (isBoundedUnder_weakMeanStep T x y))
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weakMeanStep_nonneg T n x y)]; exact hN n hn⟩

/-- In a compact weakly mean equicontinuous system, every proximal pair is weakly mean
asymptotic. -/
theorem IsWeaklyMeanEquicontinuous.isWeaklyMeanAsymptoticPair_of_isProximalPair {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : IsWeaklyMeanEquicontinuous T)
    {x y : X} (hprox : IsProximalPair T x y) : IsWeaklyMeanAsymptoticPair T x y := by
  refine isWeaklyMeanAsymptoticPair_of_upperWeakMeanDist_le_zero
    (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  obtain ⟨δ, hδ_pos, hδ⟩ := isWeaklyMeanEquicontinuous_uniform hT ε hε
  obtain ⟨k, _, hk⟩ := isProximalPair_iff.mp hprox δ hδ_pos
  have hlt := hδ (T^[k] x) (T^[k] y) hk; rw [upperWeakMeanDist_iterate] at hlt; exact hlt.le

/-- In a compact weakly mean equicontinuous system, every regionally proximal pair is weakly mean
asymptotic. -/
theorem IsWeaklyMeanEquicontinuous.isWeaklyMeanAsymptoticPair_of_isRegionallyProximalPair
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X}
    (hT : IsWeaklyMeanEquicontinuous T) {x y : X} (hrprox : IsRegionallyProximalPair T x y) :
    IsWeaklyMeanAsymptoticPair T x y := by
  refine isWeaklyMeanAsymptoticPair_of_upperWeakMeanDist_le_zero
    (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  obtain ⟨δ, hδ_pos, hδ⟩ := isWeaklyMeanEquicontinuous_uniform hT (ε / 3) (by positivity)
  obtain ⟨u, v, hxu, hyv, k, _, hkuv⟩ := isRegionallyProximalPair_iff.mp hrprox δ hδ_pos
  have h2 := hδ y v hyv; rw [upperWeakMeanDist_comm] at h2
  have h3 := hδ (T^[k] u) (T^[k] v) hkuv; rw [upperWeakMeanDist_iterate] at h3
  linarith [hδ x u hxu, upperWeakMeanDist_triangle T x u y, upperWeakMeanDist_triangle T u v y]

/-- Weak mean equicontinuity descends along any topological semiconjugacy (factor map) from a
compact pseudometric system onto a compact metric system. -/
theorem IsTopologicalSemiconj.isWeaklyMeanEquicontinuous {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Dynamics.IsTopologicalSemiconj π T S) (hT : IsWeaklyMeanEquicontinuous T) :
    IsWeaklyMeanEquicontinuous S := by
  simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff]
  intro y₀ ε hε
  let M := Metric.diam (Set.univ : Set Y)
  have hM_nonneg : 0 ≤ M := Metric.diam_nonneg
  let η : ℝ := ε / (2 * (M + 1)); have hη_pos : 0 < η := by positivity
  obtain ⟨θ', hθ'_pos, hθ'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hπ.continuous) η hη_pos
  let θ : ℝ := min θ' (min η 1); have hθ_pos : 0 < θ := lt_min hθ'_pos (lt_min hη_pos zero_lt_one)
  have hθ_le_η : θ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨δ, hδ_pos, hδ⟩ := isWeaklyMeanEquicontinuous_uniform hT ((θ / 2) * θ) (by positivity)
  let U : Set X := ⋃ x ∈ π ⁻¹' {y₀}, Metric.ball x δ
  have hUc_closed : IsClosed (π '' Uᶜ) :=
    ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl.isCompact.image
      hπ.continuous).isClosed
  have hy₀_mem : y₀ ∈ (π '' Uᶜ)ᶜ := fun ⟨_, hxUc, hx_eq⟩ ↦
    hxUc (Set.mem_biUnion hx_eq (Metric.mem_ball_self hδ_pos))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUc_closed.isOpen_compl y₀ hy₀_mem
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hπ.surjective y
  have hwU : w ∈ U := by by_contra hwUc; exact hr_sub hy ⟨w, hwUc, rfl⟩
  obtain ⟨x, hx_eq, hxw⟩ := Set.mem_iUnion₂.mp hwU
  have hev_T : ∀ᶠ n in atTop, weakMeanStep T n x w < (θ / 2) * θ :=
    eventually_lt_of_limsup_lt
      (upperWeakMeanDist_def T x w ▸ hδ x w (by simpa [dist_comm] using Metric.mem_ball.mp hxw))
      (isBoundedUnder_weakMeanStep T x w)
  have hcnt_le : ∀ n : ℕ, permExceedCount S n η y₀ (π w) ≤ permExceedCount T n (θ / 2) x w :=
    fun n ↦ by
    rw [permExceedCount_def, permExceedCount_def, Finset.le_inf'_iff]
    intro σ _
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hx_eq, ← (hπ.iterate (i.1 + 1)).eq x, ← (hπ.iterate ((σ i).1 + 1)).eq w] at hi
    exact (half_lt_self hθ_pos).trans_le ((min_le_left _ _).trans (not_lt.mp fun hlt ↦
      hi.not_ge (hθ' hlt).le))
  have hev_S : ∀ᶠ n in atTop, (permExceedCount S n η y₀ (π w) : ℝ) / (n : ℝ) < θ :=
    hev_T.mono fun n hn ↦ by
      have hmul := (permExceedCount_mul_le_weakMeanStep T n (half_pos hθ_pos).le x w).trans_lt hn
      have hlt_T : (permExceedCount T n (θ / 2) x w : ℝ) / (n : ℝ) < θ := by
        nlinarith [half_pos hθ_pos]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_le n))
        (Nat.cast_nonneg n)).trans_lt hlt_T
  have hle_step : ∀ᶠ n in atTop, weakMeanStep S n y₀ (π w) ≤ M * θ + η :=
    hev_S.mono fun n hn ↦ by
      dsimp only [M]
      exact (weakMeanStep_le_diam_mul_permExceedCount S n hη_pos.le y₀ (π w)).trans (by gcongr)
  have hup_le : upperWeakMeanDist S y₀ (π w) ≤ M * θ + η :=
    upperWeakMeanDist_def S y₀ (π w) ▸
      limsup_le_of_le (isCoboundedUnder_le_weakMeanStep S y₀ (π w)) hle_step
  have hbound : M * θ + η ≤ ε / 2 := by
    have hM1 : M + 1 ≠ 0 := by positivity
    calc M * θ + η ≤ M * η + η := by gcongr
      _ = ε / 2 := by dsimp only [η]; field_simp [hM1]
  exact hup_le.trans_lt (hbound.trans_lt (half_lt_self hε))

private lemma weakMeanStep_fst_le_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → X) (S : Y → Y) (n : ℕ) (x u : X) (y₀ : Y) :
    weakMeanStep T n x u ≤ weakMeanStep (Prod.map T S) n (x, y₀) (u, y₀) := by
  rw [weakMeanStep_def, weakMeanStep_def]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [permDistSum_def, permDistSum_def, Finset.le_inf'_iff]
  refine fun σ _ ↦ (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Prod.map_iterate, Prod.map_iterate]; exact le_max_left _ _

private lemma weakMeanStep_snd_le_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → X) (S : Y → Y) (n : ℕ) (x₀ : X) (y v : Y) :
    weakMeanStep S n y v ≤ weakMeanStep (Prod.map T S) n (x₀, y) (x₀, v) := by
  rw [weakMeanStep_def, weakMeanStep_def]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [permDistSum_def, permDistSum_def, Finset.le_inf'_iff]
  refine fun σ _ ↦ (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Prod.map_iterate, Prod.map_iterate]; exact le_max_right _ _

/-- If the product of two compact systems is weakly mean equicontinuous and the second factor is
nonempty, then the first factor is weakly mean equicontinuous. -/
theorem isWeaklyMeanEquicontinuous_fst_of_prod {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] {T : X → X} {S : Y → Y}
    (hprod : IsWeaklyMeanEquicontinuous (Prod.map T S)) : IsWeaklyMeanEquicontinuous T := by
  simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff] at hprod ⊢
  obtain ⟨y₀⟩ := ‹Nonempty Y›; intro x ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hprod (x, y₀) ε hε
  refine ⟨δ, hδ_pos, fun u hu ↦ (upperWeakMeanDist_def T x u ▸ upperWeakMeanDist_def
    (Prod.map T S) (x, y₀) (u, y₀) ▸ limsup_le_limsup
      (Eventually.of_forall fun n ↦ weakMeanStep_fst_le_prod T S n x u y₀)
      (isCoboundedUnder_le_weakMeanStep T x u)
      (isBoundedUnder_weakMeanStep (Prod.map T S) _ _)).trans_lt
      (hδ (u, y₀) (by simpa [Metric.mem_ball, Prod.dist_eq] using hu))⟩

/-- If the product of two compact systems is weakly mean equicontinuous and the first factor is
nonempty, then the second factor is weakly mean equicontinuous. -/
theorem isWeaklyMeanEquicontinuous_snd_of_prod {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty X] {T : X → X} {S : Y → Y}
    (hprod : IsWeaklyMeanEquicontinuous (Prod.map T S)) : IsWeaklyMeanEquicontinuous S := by
  simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff] at hprod ⊢
  obtain ⟨x₀⟩ := ‹Nonempty X›; intro y ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hprod (x₀, y) ε hε
  refine ⟨δ, hδ_pos, fun v hv ↦ (upperWeakMeanDist_def S y v ▸ upperWeakMeanDist_def
    (Prod.map T S) (x₀, y) (x₀, v) ▸ limsup_le_limsup
      (Eventually.of_forall fun n ↦ weakMeanStep_snd_le_prod T S n x₀ y v)
      (isCoboundedUnder_le_weakMeanStep S y v)
      (isBoundedUnder_weakMeanStep (Prod.map T S) _ _)).trans_lt
      (hδ (x₀, v) (by simpa [Metric.mem_ball, Prod.dist_eq] using hv))⟩

/-! ### Remark 3.7: Non-Invariance Under Self-Products -/

section Remark37

private noncomputable def remark37A : Set ℝ :=
  insert (0 : ℝ) (Set.range fun k : ℕ ↦ 1 / ((k : ℝ) + 2))

private lemma compactSpace_remark37A : CompactSpace remark37A :=
  isCompact_iff_compactSpace.mp (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).isCompact_insert_range

private lemma remark37A_eq_zero_or (a : remark37A) :
    a.1 = 0 ∨ ∃ k : ℕ, a.1 = 1 / ((k : ℝ) + 2) := by
  simpa [remark37A, eq_comm] using a.2

private lemma remark37A_nonneg (a : remark37A) : 0 ≤ a.1 := by
  rcases remark37A_eq_zero_or a with ha | ⟨k, ha⟩ <;> [linarith; exact ha ▸ by positivity]

private lemma remark37A_lt_of_dist_lt_aux {u v : remark37A} (huv : u ≠ v) (K : ℕ)
    (hdist : dist u v < 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3))) :
    u.1 < 1 / ((K : ℝ) + 2) := by
  by_contra hle; rw [not_lt] at hle
  rcases remark37A_eq_zero_or u with hu | ⟨k, hu⟩
  · exact absurd hle (not_le.mpr (by rw [hu]; positivity))
  · have hk_le : k ≤ K := by
      have := (one_div_le_one_div (by positivity) (by positivity)).mp (hu ▸ hle)
      exact_mod_cast (by linarith : (k : ℝ) ≤ K)
    have hK_le : 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ≤
        1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by exact_mod_cast Nat.add_le_add_right hk_le 2)
        (by exact_mod_cast Nat.add_le_add_right hk_le 3) (by positivity) (by positivity))
    have hge : 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ |u.1 - v.1| := by
      rcases remark37A_eq_zero_or v with hv | ⟨m, hv⟩
      · rw [hu, hv, sub_zero, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_right (by positivity) (by linarith))
      · have hkm : k ≠ m := fun h ↦ huv (Subtype.ext (by rw [hu, hv, h]))
        rcases lt_or_gt_of_ne hkm with hkm' | hmk
        · have hm1 : 1 / ((m : ℝ) + 2) ≤ 1 / ((k : ℝ) + 3) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 3 ≤ m + 2))
          have hsub : 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) =
              1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
            have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
            have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
            field_simp [h1, h2]; ring
          exact (by rw [hu, hv]; linarith : _ ≤ u.1 - v.1).trans (le_abs_self _)
        · have hm1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ k + 1))
          have hsub : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp [h1, h2]; ring
          have hle_prod : 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          exact (hle_prod.trans (by rw [hu, hv]; linarith : _ ≤ v.1 - u.1)).trans
            (by rw [abs_sub_comm]; exact le_abs_self _)
    rw [Subtype.dist_eq, Real.dist_eq] at hdist; linarith

private lemma remark37A_sep (a b : remark37A) (hab : a ≠ b) (K : ℕ)
    (hdist : dist a b < 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3))) :
    a.1 < 1 / ((K : ℝ) + 2) ∧ b.1 < 1 / ((K : ℝ) + 2) :=
  ⟨remark37A_lt_of_dist_lt_aux hab K hdist,
    remark37A_lt_of_dist_lt_aux hab.symm K (by rwa [dist_comm])⟩

private noncomputable def remark37Alpha (a : remark37A) : UnitAddCircle :=
  ↑(Real.sqrt 2 * (1 + a.1))

private noncomputable def remark37Beta (k : ℕ) : UnitAddCircle :=
  ↑(Real.sqrt 2 * (1 / ((k : ℝ) + 2)))

private lemma addOrderOf_coe_rat_mul_sqrt_two {q : ℚ} (hq : q ≠ 0) :
    addOrderOf (↑((q : ℝ) * Real.sqrt 2) : UnitAddCircle) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two.ratCast_mul hq

private lemma addOrderOf_remark37Alpha (a : remark37A) : addOrderOf (remark37Alpha a) = 0 := by
  rcases remark37A_eq_zero_or a with ha | ⟨k, ha⟩
  · exact (show remark37Alpha a = ↑(((1 : ℚ) : ℝ) * Real.sqrt 2) by
      dsimp only [remark37Alpha]; rw [ha]; norm_num) ▸ addOrderOf_coe_rat_mul_sqrt_two one_ne_zero
  · let q : ℚ := 1 + 1 / ((k : ℚ) + 2)
    exact (show remark37Alpha a = ↑((q : ℝ) * Real.sqrt 2) by
      dsimp only [remark37Alpha]; rw [ha, mul_comm]; push_cast [q]; congr 1) ▸
      addOrderOf_coe_rat_mul_sqrt_two (by positivity)

private lemma addOrderOf_remark37Beta (k : ℕ) : addOrderOf (remark37Beta k) = 0 := by
  let q : ℚ := 1 / ((k : ℚ) + 2)
  exact (show remark37Beta k = ↑((q : ℝ) * Real.sqrt 2) by
    dsimp only [remark37Beta]; rw [mul_comm]; push_cast [q]; rfl) ▸
    addOrderOf_coe_rat_mul_sqrt_two (by positivity)

private noncomputable def remark37T (p : remark37A × UnitAddCircle) : remark37A × UnitAddCircle :=
  (p.1, p.2 + remark37Alpha p.1)

private lemma continuous_remark37T : Continuous remark37T :=
  continuous_fst.prodMk (continuous_snd.add (((AddCircle.continuous_mk' 1).comp
    (continuous_const.mul (continuous_const.add continuous_subtype_val))).comp continuous_fst))

private lemma iterate_remark37T (n : ℕ) (a : remark37A) (θ : UnitAddCircle) :
    remark37T^[n] (a, θ) = (a, θ + n • remark37Alpha a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, remark37T, add_nsmul, one_nsmul, add_assoc]

private lemma unitAddCircle_dist_le_half (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]; obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x - y)
  rw [← ht, UnitAddCircle.norm_eq]; exact abs_sub_round t

private lemma unitAddCircle_haar_eq_volume (s : Set UnitAddCircle) :
    AddCircle.haarAddCircle s = volume s := by
  simpa using (congrArg (fun μ : Measure UnitAddCircle ↦ μ s)
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))).symm

private lemma remark37_grid_dist_ge {M : ℕ} (hM : 0 < M) {j₁ j₂ : Fin M} (h : j₁ ≠ j₂) :
    1 / (M : ℝ) ≤ dist (↑((j₁.1 : ℝ) / (M : ℝ)) : UnitAddCircle)
      (↑((j₂.1 : ℝ) / (M : ℝ)) : UnitAddCircle) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  let m : ℤ := round ((j₁.1 : ℝ) / M - (j₂.1 : ℝ) / M)
  let z : ℤ := (j₁.1 : ℤ) - (j₂.1 : ℤ) - m * (M : ℤ)
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hmul : (j₁.1 : ℤ) - (j₂.1 : ℤ) = m * (M : ℤ) := sub_eq_zero.mp hz0
    have hm0 : m = 0 := by
      by_contra hm; rcases lt_or_gt_of_ne hm with hm | hm <;>
        nlinarith [(by omega : -(M : ℤ) < j₁.1 - j₂.1), (by omega : (j₁.1 : ℤ) - j₂.1 < M)]
    rw [hm0, zero_mul] at hmul; exact h (Fin.ext (by omega))
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
  have hz_eq : (j₁.1 : ℝ) / M - (j₂.1 : ℝ) / M - (m : ℝ) = (z : ℝ) / (M : ℝ) := by
    push_cast [z]; field_simp [hM_pos.ne']
  rw [show round ((j₁.1 : ℝ) / M - (j₂.1 : ℝ) / M) = m from rfl, hz_eq, abs_div,
    abs_of_pos hM_pos]
  exact div_le_div_of_nonneg_right hz_abs hM_pos.le

private lemma exists_perm_pair_disjoint_blocks {M n : ℕ} (A B : Fin M → Finset (Fin n))
    (hA : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂))
    (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) :
    ∃ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
      S.card = ∑ j : Fin M, min (A j).card (B j).card ∧
      ∀ i ∈ S, ∃ j : Fin M, i ∈ A j ∧ σ i ∈ B j := by
  classical
  choose A' hA'_sub hA'_card using
    fun j : Fin M ↦ Finset.exists_subset_card_eq (min_le_left (A j).card (B j).card)
  choose B' hB'_sub hB'_card using
    fun j : Fin M ↦ Finset.exists_subset_card_eq (min_le_right (A j).card (B j).card)
  have hA'_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A' j₁) (A' j₂) :=
    fun _ _ h ↦ (hA h).mono (hA'_sub _) (hA'_sub _)
  have hB'_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B' j₁) (B' j₂) :=
    fun _ _ h ↦ (hB h).mono (hB'_sub _) (hB'_sub _)
  let e : ∀ j : Fin M, ↥(A' j) ≃ ↥(B' j) :=
    fun j ↦ Finset.equivOfCardEq ((hA'_card j).trans (hB'_card j).symm)
  let S₁ := Finset.univ.biUnion A'; let S₂ := Finset.univ.biUnion B'
  have hS₁ : S₁.card = ∑ j : Fin M, min (A j).card (B j).card :=
    (Finset.card_biUnion fun _ _ _ _ h ↦ hA'_disj h).trans
      (Finset.sum_congr rfl fun j _ ↦ hA'_card j)
  have hS₂ : S₂.card = ∑ j : Fin M, min (A j).card (B j).card :=
    (Finset.card_biUnion fun _ _ _ _ h ↦ hB'_disj h).trans
      (Finset.sum_congr rfl fun j _ ↦ hB'_card j)
  let e_c : ↥(Finset.univ \ S₁) ≃ ↥(Finset.univ \ S₂) := Finset.equivOfCardEq (by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hS₁, hS₂])
  let toFun : Fin n → Fin n := fun i ↦ if hi : i ∈ S₁ then
    (e (Finset.mem_biUnion.mp hi).choose ⟨i, (Finset.mem_biUnion.mp hi).choose_spec.2⟩).1
    else (e_c ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hinj_S : ∀ j₁ j₂ (x₁ : A' j₁) (x₂ : A' j₂), (e j₁ x₁).1 = (e j₂ x₂).1 → x₁.1 = x₂.1 := by
    rintro j₁ j₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hval
    have hj : j₁ = j₂ := by_contra fun hne ↦
      Finset.disjoint_left.mp (hB'_disj hne) (e j₁ ⟨x₁, hx₁⟩).2 (hval ▸ (e j₂ ⟨x₂, hx₂⟩).2)
    subst hj; exact congrArg Subtype.val ((e j₁).injective (Subtype.ext hval))
  have hinj : Function.Injective toFun := fun i₁ i₂ hval ↦ by
    dsimp only [toFun] at hval
    split_ifs at hval with h1 h2 h2
    · exact hinj_S _ _ _ _ hval
    · exact False.elim ((Finset.mem_sdiff.mp (e_c ⟨i₂, _⟩).2).2
        (hval ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, (e _ _).2⟩))
    · exact False.elim ((Finset.mem_sdiff.mp (e_c ⟨i₁, _⟩).2).2
        (hval.symm ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, (e _ _).2⟩))
    · exact congrArg Subtype.val (e_c.injective (Subtype.ext hval))
  refine ⟨Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨hinj, rfl⟩), S₁, hS₁, fun i hi ↦ ⟨(Finset.mem_biUnion.mp hi).choose,
    hA'_sub _ (Finset.mem_biUnion.mp hi).choose_spec.2, hB'_sub _ (by
      simp only [Equiv.ofBijective_apply, toFun, hi, ↓reduceDIte]; exact (e _ _).2)⟩⟩

private noncomputable def tentCircle (c : UnitAddCircle) (ρ ρ' : ℝ) : C(UnitAddCircle, ℝ) where
  toFun θ := max 0 (min 1 ((ρ - dist θ c) / (ρ - ρ')))
  continuous_toFun := continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_id.dist continuous_const)).div_const _))

private lemma tentCircle_le_indicator {c : UnitAddCircle} {ρ ρ' : ℝ} (hρ : ρ' < ρ)
    (θ : UnitAddCircle) : tentCircle c ρ ρ' θ ≤ (Metric.closedBall c ρ).indicator 1 θ := by
  by_cases hθ : θ ∈ Metric.closedBall c ρ
  · rw [Set.indicator_of_mem hθ, Pi.one_apply]; exact max_le (by norm_num) (min_le_left _ _)
  · rw [Set.indicator_of_notMem hθ]
    have hgt : ρ < dist θ c := not_le.mp (by simpa [Metric.mem_closedBall] using hθ)
    exact max_le le_rfl
      ((min_le_right _ _).trans (div_neg_of_neg_of_pos (by linarith) (by linarith)).le)

private lemma indicator_le_tentCircle {c : UnitAddCircle} {ρ ρ' : ℝ} (hρ : ρ' < ρ)
    (θ : UnitAddCircle) : (Metric.closedBall c ρ').indicator 1 θ ≤ tentCircle c ρ ρ' θ := by
  by_cases hθ : θ ∈ Metric.closedBall c ρ'
  · rw [Set.indicator_of_mem hθ, Pi.one_apply]
    have hle : dist θ c ≤ ρ' := by simpa [Metric.mem_closedBall] using hθ
    exact le_max_of_le_right (le_min le_rfl ((one_le_div (by linarith)).mpr (by linarith)))
  · rw [Set.indicator_of_notMem hθ]; exact le_max_left _ _

private lemma unitAddCircle_closedBall_card_ge (c : UnitAddCircle) {ρ ρ' : ℝ}
    (hρ'_pos : 0 < ρ') (hρ' : ρ' < ρ) (h2ρ' : 2 * ρ' ≤ 1)
    {α : UnitAddCircle} (hα : addOrderOf α = 0) (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * (2 * ρ' - δ) ≤
      ∑ i : Fin n, (Metric.closedBall c ρ).indicator (1 : UnitAddCircle → ℝ)
        (θ + (i.1 + 1) • α) := by
  have hint_ge : 2 * ρ' ≤ ∫ z, tentCircle c ρ ρ' z ∂AddCircle.haarAddCircle := by
    have hind_int : Integrable ((Metric.closedBall c ρ').indicator (1 : UnitAddCircle → ℝ))
        AddCircle.haarAddCircle := (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
    have htent_int : Integrable (tentCircle c ρ ρ') AddCircle.haarAddCircle :=
      (tentCircle c ρ ρ').continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hvol : ∫ z, (Metric.closedBall c ρ').indicator (1 : UnitAddCircle → ℝ) z ∂
        AddCircle.haarAddCircle = 2 * ρ' := by
      rw [integral_indicator_one measurableSet_closedBall, measureReal_def,
        unitAddCircle_haar_eq_volume, AddCircle.volume_closedBall, min_eq_right h2ρ',
        ENNReal.toReal_ofReal (by positivity)]
    exact hvol ▸ integral_mono hind_int htent_int (indicator_le_tentCircle hρ')
  have htu := Metric.tendstoUniformly_iff.mp
    (AddCircle.tendstoUniformly_cesaro_add_left hα (tentCircle c ρ ρ')) δ hδ
  filter_upwards [eventually_ge_atTop 1, htu] with n hn1 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn' := hn (θ + α)
  have hshift : ∑ k ∈ Finset.range n, tentCircle c ρ ρ' (θ + α + k • α) =
      ∑ k ∈ Finset.range n, tentCircle c ρ ρ' (θ + (k + 1) • α) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k 1, add_nsmul, one_nsmul, add_assoc]
  rw [Real.dist_eq, abs_lt, hshift] at hn'
  have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * ρ' - δ ≤
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, tentCircle c ρ ρ' (θ + (k + 1) • α)) hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, ← Fin.sum_univ_eq_sum_range] at hmul
  exact hmul.trans (Finset.sum_le_sum fun i _ ↦ tentCircle_le_indicator hρ' _)

private lemma unitAddCircle_weakMeanStep_lt {α₁ α₂ : UnitAddCircle}
    (hα₁ : addOrderOf α₁ = 0) (hα₂ : addOrderOf α₂ = 0) (θ₁ θ₂ : UnitAddCircle)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∃ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂)) / (n : ℝ) < r := by
  classical
  obtain ⟨M, hM_lt⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 4)
  let M' := M + 2; have hM'_pos : 0 < M' := by omega
  have hM'_real : (0 : ℝ) < M' := Nat.cast_pos.mpr hM'_pos
  have hM'2 : (2 : ℝ) ≤ M' := by exact_mod_cast (by omega : 2 ≤ M')
  have h1M'_lt : 1 / (M' : ℝ) < r / 4 := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (by omega : M + 1 ≤ M'))).trans_lt hM_lt
  let δ₀ : ℝ := min (r / 16) (1 / 4); have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_q : δ₀ ≤ 1 / 4 := min_le_right _ _; have hδ₀_r : δ₀ ≤ r / 16 := min_le_left _ _
  let ρ : ℝ := (1 - δ₀) / (2 * (M' : ℝ)); let ρ' : ℝ := (1 - 2 * δ₀) / (2 * (M' : ℝ))
  have hρ'_pos : 0 < ρ' := div_pos (by linarith) (by positivity)
  have hρ'_lt : ρ' < ρ := div_lt_div_of_pos_right (by linarith) (by positivity)
  have h2ρ' : 2 * ρ' = (1 - 2 * δ₀) / (M' : ℝ) := by dsimp only [ρ']; field_simp [hM'_real.ne']
  have h2ρ'_le : 2 * ρ' ≤ 1 := h2ρ' ▸ div_le_one_of_le₀ (by linarith) (by positivity)
  let c : Fin M' → UnitAddCircle := fun j ↦ ↑((j.1 : ℝ) / (M' : ℝ))
  have hB_disj : Pairwise fun j₁ j₂ : Fin M' ↦
      Disjoint (Metric.closedBall (c j₁) ρ) (Metric.closedBall (c j₂) ρ) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro θ hθ₁ hθ₂
    have h2ρ : 2 * ρ < 1 / (M' : ℝ) := by
      rw [show 2 * ρ = (1 - δ₀) / M' by dsimp only [ρ]; field_simp [hM'_real.ne']]
      exact div_lt_div_of_pos_right (by linarith) hM'_real
    linarith [remark37_grid_dist_ge hM'_pos hne, dist_triangle (c j₁) θ (c j₂),
      (by simpa [Metric.mem_closedBall, dist_comm] using hθ₁ : dist (c j₁) θ ≤ ρ),
      (by simpa [Metric.mem_closedBall] using hθ₂ : dist θ (c j₂) ≤ ρ)]
  have hc : ∀ (α : UnitAddCircle) (_ : addOrderOf α = 0) (θ : UnitAddCircle) (j : Fin M'),
      ∀ᶠ n : ℕ in atTop, (n : ℝ) * ((1 - 3 * δ₀) / (M' : ℝ)) ≤
        ((Finset.univ.filter fun i : Fin n ↦
          θ + (i.1 + 1) • α ∈ Metric.closedBall (c j) ρ).card : ℝ) := fun α hα θ j ↦ by
    have hev := unitAddCircle_closedBall_card_ge (c j) hρ'_pos hρ'_lt h2ρ'_le hα θ
      (div_pos hδ₀_pos hM'_real)
    rw [h2ρ', show (1 - 2 * δ₀) / (M' : ℝ) - δ₀ / (M' : ℝ) = (1 - 3 * δ₀) / (M' : ℝ) by ring]
      at hev
    exact hev.mono fun n hn ↦ hn.trans_eq (by
      simp only [Set.indicator_apply, Pi.one_apply, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero])
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr (hc α₁ hα₁ θ₁),
    eventually_all.mpr (hc α₂ hα₂ θ₂)] with n hn1 h1 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let A : Fin M' → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun i : Fin n ↦ θ₁ + (i.1 + 1) • α₁ ∈ Metric.closedBall (c j) ρ
  let B : Fin M' → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun i : Fin n ↦ θ₂ + (i.1 + 1) • α₂ ∈ Metric.closedBall (c j) ρ
  have hdisj : ∀ (α θ : UnitAddCircle), Pairwise fun j₁ j₂ ↦
      Disjoint (Finset.univ.filter fun i : Fin n ↦ θ + (i.1 + 1) • α ∈ Metric.closedBall (c j₁) ρ)
        (Finset.univ.filter fun i : Fin n ↦ θ + (i.1 + 1) • α ∈ Metric.closedBall (c j₂) ρ) :=
    fun α θ j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Set.disjoint_left.mp (hB_disj hne) hi₁ hi₂
  obtain ⟨σ, S, hS_card, hS_mem⟩ :=
    exists_perm_pair_disjoint_blocks A B (hdisj α₁ θ₁) (hdisj α₂ θ₂)
  refine ⟨σ, ?_⟩
  have hS_ge : (n : ℝ) * (1 - 3 * δ₀) ≤ (S.card : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    calc (n : ℝ) * (1 - 3 * δ₀) = ∑ _ : Fin M', (n : ℝ) * ((1 - 3 * δ₀) / (M' : ℝ)) := by
          simp [Finset.sum_const, Fintype.card_fin]; field_simp [hM'_real.ne']
      _ ≤ ∑ j : Fin M', ((min (A j).card (B j).card : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by rw [Nat.cast_min]; exact le_min (h1 j) (h2 j)
  have hS_le_n : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcompl_card : ((Finset.univ \ S).card : ℝ) ≤ (n : ℝ) * (3 * δ₀) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hS_le_n]; linarith
  have hsum_split : ∑ i : Fin n, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂) =
      (∑ i ∈ S, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂)) +
      (∑ i ∈ Finset.univ \ S, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂)) :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hS_sum : ∑ i ∈ S, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂) ≤
      (S.card : ℝ) * (2 * ρ) := by
    calc ∑ i ∈ S, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂)
        ≤ ∑ _ ∈ S, (2 * ρ) := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨j, hiA, hσB⟩ := hS_mem i hi
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall]
            at hiA hσB
          linarith [dist_triangle (θ₁ + (i.1 + 1) • α₁) (c j) (θ₂ + ((σ i).1 + 1) • α₂),
            dist_comm (c j) (θ₂ + ((σ i).1 + 1) • α₂)]
      _ = (S.card : ℝ) * (2 * ρ) := by simp
  have hc_sum : ∑ i ∈ Finset.univ \ S, dist (θ₁ + (i.1 + 1) • α₁) (θ₂ + ((σ i).1 + 1) • α₂) ≤
      ((Finset.univ \ S).card : ℝ) * (1 / 2) :=
    (Finset.sum_le_sum fun _ _ ↦ unitAddCircle_dist_le_half _ _).trans_eq (by simp)
  have h2ρ_pos : 0 ≤ 2 * ρ := mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
  have h2ρ_lt : 2 * ρ < r / 4 := by
    have : 2 * ρ ≤ 1 / (M' : ℝ) := by
      rw [show 2 * ρ = (1 - δ₀) / M' by dsimp only [ρ]; field_simp [hM'_real.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hM'_real.le
    exact this.trans_lt h1M'_lt
  have hS_le : (S.card : ℝ) * (2 * ρ) ≤ (n : ℝ) * (2 * ρ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le_n) h2ρ_pos
  rw [div_lt_iff₀ hn_pos]; nlinarith

private lemma isWeaklyMeanEquicontinuous_remark37T :
    IsWeaklyMeanEquicontinuous remark37T := by
  have : CompactSpace remark37A := compactSpace_remark37A
  rw [isWeaklyMeanEquicontinuous_iff_uniform]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  let δ₁ : ℝ := 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3))
  refine ⟨min δ₁ (ε / 2), lt_min (by positivity) (by positivity), fun ⟨a₁, θ₁⟩ ⟨a₂, θ₂⟩ hxy ↦ ?_⟩
  by_cases ha : a₁ = a₂
  · subst ha
    have hθ : dist θ₁ θ₂ < ε / 2 := (le_max_right (dist a₁ a₁) (dist θ₁ θ₂)).trans_lt
      (by simpa [Prod.dist_eq] using hxy.trans_le (min_le_right _ _))
    have hstep : ∀ n : ℕ, weakMeanStep remark37T n (a₁, θ₁) (a₁, θ₂) ≤ dist θ₁ θ₂ := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [weakMeanStep_zero, dist_nonneg]
      · rw [weakMeanStep_def, permDistSum_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
        refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
        have hterm : ∀ i : Fin n,
            dist (remark37T^[i.1 + 1] (a₁, θ₁)) (remark37T^[i.1 + 1] (a₁, θ₂)) = dist θ₁ θ₂ :=
          fun i ↦ by rw [iterate_remark37T, iterate_remark37T, Prod.dist_eq, dist_self,
            max_eq_right dist_nonneg, dist_add_right]
        simp only [Equiv.refl_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm, le_rfl]
    exact (upperWeakMeanDist_def remark37T _ _ ▸ limsup_le_of_le
      (isCoboundedUnder_le_weakMeanStep _ _ _) (Eventually.of_forall hstep)).trans_lt (by linarith)
  · have hda : dist a₁ a₂ < δ₁ := (le_max_left (dist a₁ a₂) (dist θ₁ θ₂)).trans_lt
      (by simpa [Prod.dist_eq] using hxy.trans_le (min_le_left _ _))
    obtain ⟨ha₁_lt, ha₂_lt⟩ := remark37A_sep a₁ a₂ ha K hda
    have h1K : 1 / ((K : ℝ) + 2) < ε / 4 :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hK
    have hda_lt : dist a₁ a₂ < ε / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [remark37A_nonneg a₁, remark37A_nonneg a₂],
        by linarith [remark37A_nonneg a₁, remark37A_nonneg a₂]⟩
    have hev := unitAddCircle_weakMeanStep_lt (addOrderOf_remark37Alpha a₁)
      (addOrderOf_remark37Alpha a₂) θ₁ θ₂ (by positivity : 0 < ε / 2)
    have hstep : ∀ᶠ n in atTop, weakMeanStep remark37T n (a₁, θ₁) (a₂, θ₂) ≤ 3 * ε / 4 := by
      filter_upwards [hev, eventually_ge_atTop 1] with n ⟨σ, hσ⟩ hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [weakMeanStep_def, permDistSum_def, div_le_iff₀ hn_pos]
      refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
      have hsum : ∑ i : Fin n,
          dist (remark37T^[i.1 + 1] (a₁, θ₁)) (remark37T^[(σ i).1 + 1] (a₂, θ₂)) ≤
          (n : ℝ) * dist a₁ a₂ + ∑ i : Fin n,
            dist (θ₁ + (i.1 + 1) • remark37Alpha a₁)
              (θ₂ + ((σ i).1 + 1) • remark37Alpha a₂) := by
        calc ∑ i : Fin n,
              dist (remark37T^[i.1 + 1] (a₁, θ₁)) (remark37T^[(σ i).1 + 1] (a₂, θ₂))
            ≤ ∑ i : Fin n, (dist a₁ a₂ + dist (θ₁ + (i.1 + 1) • remark37Alpha a₁)
                (θ₂ + ((σ i).1 + 1) • remark37Alpha a₂)) := Finset.sum_le_sum fun i _ ↦ by
              rw [iterate_remark37T, iterate_remark37T, Prod.dist_eq]
              exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      have hσ_mul := (div_lt_iff₀ hn_pos).mp hσ; nlinarith
    exact (upperWeakMeanDist_def remark37T _ _ ▸ limsup_le_of_le
      (isCoboundedUnder_le_weakMeanStep _ _ _) hstep).trans_lt (by linarith)

private lemma integral_dist_zero_unitAddCircle_ge :
    (1 / 8 : ℝ) ≤ ∫ θ : UnitAddCircle, dist θ 0 ∂AddCircle.haarAddCircle := by
  let s : Set UnitAddCircle := (Metric.closedBall (0 : UnitAddCircle) (1 / 4))ᶜ
  have hvol_ball : AddCircle.haarAddCircle (Metric.closedBall (0 : UnitAddCircle) (1 / 4)) =
      ENNReal.ofReal (1 / 2) := by
    rw [unitAddCircle_haar_eq_volume, AddCircle.volume_closedBall]; congr 1; norm_num
  have hvol_s : AddCircle.haarAddCircle s = ENNReal.ofReal (1 / 2) := by
    rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), measure_univ, hvol_ball,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; congr 1; norm_num
  have hint : Integrable (fun θ : UnitAddCircle ↦ dist θ 0) AddCircle.haarAddCircle :=
    (continuous_id.dist continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ _ in s, (1 / 4 : ℝ) ∂AddCircle.haarAddCircle ≤
      ∫ θ in s, dist θ 0 ∂AddCircle.haarAddCircle :=
    setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_closedBall.compl
      fun θ hθ ↦ (not_le.mp (by simpa [s, Metric.mem_closedBall] using hθ)).le
  have hconst : ∫ _ in s, (1 / 4 : ℝ) ∂AddCircle.haarAddCircle = 1 / 8 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_s,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hle : ∫ θ in s, dist θ 0 ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, dist θ 0 ∂AddCircle.haarAddCircle :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ dist_nonneg)
  linarith

private lemma not_isWeaklyMeanEquicontinuous_prod_remark37T :
    ¬ IsWeaklyMeanEquicontinuous (Prod.map remark37T remark37T) := by
  have : CompactSpace remark37A := compactSpace_remark37A; intro hWME
  let a₀ : remark37A := ⟨0, Set.mem_insert _ _⟩
  let p : (remark37A × UnitAddCircle) × (remark37A × UnitAddCircle) := ((a₀, 0), (a₀, 0))
  obtain ⟨δ, hδ_pos, hδ⟩ := isWeaklyMeanEquicontinuousPt_iff.mp
    (isWeaklyMeanEquicontinuous_iff.mp hWME p) (1 / 17) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  have hk2 : 1 / ((k : ℝ) + 2) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hk
  let ak : remark37A := ⟨1 / ((k : ℝ) + 2), Set.mem_insert_of_mem _ ⟨k, rfl⟩⟩
  let q : (remark37A × UnitAddCircle) × (remark37A × UnitAddCircle) := ((a₀, 0), (ak, 0))
  have hq_ball : q ∈ Metric.ball p δ := by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    rw [Metric.mem_ball]
    simp only [p, q, a₀, ak, Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq,
      sub_zero, abs_of_pos hpos, max_eq_left hpos.le, max_eq_right hpos.le]
    exact hk2
  have hlt := hδ q hq_ball
  have hsub_alpha : remark37Alpha ak - remark37Alpha a₀ = remark37Beta k := by
    dsimp only [remark37Alpha, remark37Beta, a₀, ak]; rw [← AddCircle.coe_sub]; congr 1; ring
  have hstep_lb : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        dist (remark37Beta k + j • remark37Beta k) 0) ≤
        weakMeanStep (Prod.map remark37T remark37T) n p q := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [weakMeanStep_def, permDistSum_def, le_div_iff₀ hn_pos, Finset.le_inf'_iff]
    intro σ _
    have hterm : ∀ i : Fin n, (1 / 2 : ℝ) * dist (((σ i).1 + 1) • remark37Beta k) 0 ≤
        dist ((Prod.map remark37T remark37T)^[i.1 + 1] p)
          ((Prod.map remark37T remark37T)^[(σ i).1 + 1] q) := fun i ↦ by
      simp only [p, q, Prod.map_iterate, Prod.map_apply, iterate_remark37T, zero_add]
      let D1 := dist (a₀, (i.1 + 1) • remark37Alpha a₀) (a₀, ((σ i).1 + 1) • remark37Alpha a₀)
      let D2 := dist (a₀, (i.1 + 1) • remark37Alpha a₀) (ak, ((σ i).1 + 1) • remark37Alpha ak)
      have hd1 : dist ((i.1 + 1) • remark37Alpha a₀) (((σ i).1 + 1) • remark37Alpha a₀) ≤ D1 := by
        dsimp only [D1]; rw [Prod.dist_eq]; exact le_max_right _ _
      have hd2 : dist ((i.1 + 1) • remark37Alpha a₀) (((σ i).1 + 1) • remark37Alpha ak) ≤ D2 := by
        dsimp only [D2]; rw [Prod.dist_eq]; exact le_max_right _ _
      have hdist_eq : dist (((σ i).1 + 1) • remark37Beta k) 0 =
          dist (((σ i).1 + 1) • remark37Alpha a₀) (((σ i).1 + 1) • remark37Alpha ak) := by
        rw [dist_zero_right, dist_eq_norm, ← hsub_alpha, nsmul_sub, norm_sub_rev]
      have htri := dist_triangle (((σ i).1 + 1) • remark37Alpha a₀)
        ((i.1 + 1) • remark37Alpha a₀) (((σ i).1 + 1) • remark37Alpha ak)
      rw [dist_comm (((σ i).1 + 1) • remark37Alpha a₀) ((i.1 + 1) • remark37Alpha a₀)] at htri
      rw [Prod.dist_eq]
      linarith [le_max_left D1 D2, le_max_right D1 D2]
    have h1 : ∑ j ∈ Finset.range n, dist (remark37Beta k + j • remark37Beta k) 0 =
        ∑ i : Fin n, dist (((σ i).1 + 1) • remark37Beta k) 0 :=
      (Fin.sum_univ_eq_sum_range _ n).symm.trans (Fintype.sum_equiv σ _ _ fun i ↦ by
        rw [add_comm (σ i).1 1, add_nsmul, one_nsmul]).symm
    calc (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          dist (remark37Beta k + j • remark37Beta k) 0) * (n : ℝ)
        = (1 / 2 : ℝ) * ∑ j ∈ Finset.range n, dist (remark37Beta k + j • remark37Beta k) 0 := by
          field_simp [hn_pos.ne']
      _ ≤ ∑ i : Fin n, dist ((Prod.map remark37T remark37T)^[i.1 + 1] p)
            ((Prod.map remark37T remark37T)^[(σ i).1 + 1] q) := by
          rw [h1, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  let dZero : C(UnitAddCircle, ℝ) := ⟨fun θ ↦ dist θ 0, continuous_id.dist continuous_const⟩
  have hces := (AddCircle.tendstoUniformly_cesaro_add_left (addOrderOf_remark37Beta k)
    dZero).tendsto_at (remark37Beta k)
  have hev_lb : ∀ᶠ n in atTop,
      (1 / 17 : ℝ) ≤ weakMeanStep (Prod.map remark37T remark37T) n p q := by
    have hces_ge : ∀ᶠ n : ℕ in atTop,
        (2 / 17 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          dist (remark37Beta k + j • remark37Beta k) 0 :=
      hces.eventually (Ici_mem_nhds (by
        have := integral_dist_zero_unitAddCircle_ge
        dsimp only [dZero, ContinuousMap.coe_mk]; linarith))
    filter_upwards [eventually_ge_atTop 1, hces_ge] with n hn1 hn_ces
    exact (by linarith : (1 / 17 : ℝ) ≤ (1 / 2 : ℝ) * (2 / 17 : ℝ)).trans
      ((mul_le_mul_of_nonneg_left hn_ces (by norm_num)).trans (hstep_lb n hn1))
  have hup_ge : (1 / 17 : ℝ) ≤ upperWeakMeanDist (Prod.map remark37T remark37T) p q :=
    upperWeakMeanDist_def (Prod.map remark37T remark37T) p q ▸
      le_limsup_of_frequently_le hev_lb.frequently (isBoundedUnder_weakMeanStep _ _ _)
  linarith

/-- Remark 3.7 (`main.tex:427–428`): weak mean equicontinuity is not closed under finite products;
there exists a continuous weakly mean equicontinuous map $T$ on a nonempty compact metric space
$X$ whose self-product $T \times T$ on $X \times X$ is not weakly mean equicontinuous. -/
theorem exists_isWeaklyMeanEquicontinuous_not_prod_self :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X) (T : X → X),
      Continuous T ∧ IsWeaklyMeanEquicontinuous T ∧ ¬ IsWeaklyMeanEquicontinuous (Prod.map T T) :=
  ⟨remark37A × UnitAddCircle, inferInstance,
    @instCompactSpaceProd _ _ _ _ compactSpace_remark37A inferInstance,
    ⟨(⟨0, Set.mem_insert _ _⟩, 0)⟩, remark37T, continuous_remark37T,
    isWeaklyMeanEquicontinuous_remark37T, not_isWeaklyMeanEquicontinuous_prod_remark37T⟩

end Remark37

/-- On a compact pseudometric space, $(X, T)$ is weakly mean equicontinuous if and only if for
every $\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) < \delta$ implies
$\limsup_{n \to \infty} \frac{1}{n} \mathrm{permExceedCount}_n(\varepsilon, x, y) < \varepsilon$. -/
theorem isWeaklyMeanEquicontinuous_iff_limsup_permExceedCount {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} :
    IsWeaklyMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
        limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop < ε := by
  rw [isWeaklyMeanEquicontinuous_iff_uniform]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
    let c : ℝ := (upperWeakMeanDist T x y + ε ^ 2) / 2
    have hlt_c : upperWeakMeanDist T x y < c := by dsimp only [c]; linarith [hδ x y hxy]
    have hc_lt : c < ε ^ 2 := by dsimp only [c]; linarith [hδ x y hxy]
    have hev_div : ∀ᶠ n in atTop, (permExceedCount T n ε x y : ℝ) / (n : ℝ) ≤ c / ε :=
      (eventually_lt_of_limsup_lt (upperWeakMeanDist_def T x y ▸ hlt_c)
        (isBoundedUnder_weakMeanStep T x y)).mono fun n hn ↦ ((lt_div_iff₀' hε).mpr
          ((permExceedCount_mul_le_weakMeanStep T n hε.le x y).trans_lt hn)).le
    have hcobd : IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) :=
      isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity)
    exact (limsup_le_of_le hcobd hev_div).trans_lt
      ((div_lt_iff₀ hε).mpr (by simpa [sq] using hc_lt))
  · intro h ε hε
    let M := Metric.diam (Set.univ : Set X); have hM_nonneg : 0 ≤ M := Metric.diam_nonneg
    let η : ℝ := ε / (2 * (M + 1)); have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := h η hη_pos
    refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (permExceedCount T n η x y : ℝ) / (n : ℝ)) :=
      isBoundedUnder_of ⟨1, fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr
            (Nat.cast_le.mpr (permExceedCount_le_n T n η x y))⟩
    have hstep : ∀ᶠ n in atTop, weakMeanStep T n x y ≤ M * η + η :=
      (eventually_lt_of_limsup_lt (hδ x y hxy) hbdd).mono fun n hn ↦ by
        dsimp only [M]
        exact (weakMeanStep_le_diam_mul_permExceedCount T n hη_pos.le x y).trans (by gcongr)
    have hle : upperWeakMeanDist T x y ≤ M * η + η :=
      upperWeakMeanDist_def T x y ▸ limsup_le_of_le (isCoboundedUnder_le_weakMeanStep T x y) hstep
    have hM1 : M + 1 ≠ 0 := by positivity
    have hbound : M * η + η = ε / 2 := by dsimp only [η]; field_simp [hM1]
    exact (hle.trans_eq hbound).trans_lt (half_lt_self hε)

end StructuralProperties

/-! ### Unique Ergodicity, Ergodic Support Minimality, and Full Support -/

section ErgodicProperties

private lemma upperWeakMeanDist_eq_zero_of_mem_closure_orbit {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hWME : IsWeaklyMeanEquicontinuous T) {x y : X}
    (hy : y ∈ closure (Set.range fun n : ℕ ↦ T^[n] x)) :
    upperWeakMeanDist T y x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperWeakMeanDist_nonneg T y x)
  rw [zero_add]
  simp only [isWeaklyMeanEquicontinuous_iff, isWeaklyMeanEquicontinuousPt_iff] at hWME
  obtain ⟨δ, hδ_pos, hδ⟩ := hWME y ε hε
  obtain ⟨_, ⟨n, rfl⟩, hball⟩ := Metric.mem_closure_iff.mp hy δ hδ_pos
  have hlt := hδ (T^[n] x) (Metric.mem_ball.mpr (by simpa [dist_comm] using hball))
  rw [← Function.iterate_zero_apply T y, upperWeakMeanDist_iterate T y x 0 n] at hlt; exact hlt.le

private lemma mapsTo_closure_orbit {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (x : X) :
    Set.MapsTo T (closure (Set.range fun n : ℕ ↦ T^[n] x))
      (closure (Set.range fun n : ℕ ↦ T^[n] x)) :=
  Set.MapsTo.closure (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩) hT

private lemma iterate_restrict_val {X : Type*} {T : X → X} {K : Set X}
    (hK : Set.MapsTo T K K) (n : ℕ) (z : K) :
    ((Set.MapsTo.restrict T K K hK)^[n] z).1 = T^[n] z.1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Set.MapsTo.val_restrict_apply]

private lemma tendsto_cesaro_sub_closure_orbit {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (hWME : IsWeaklyMeanEquicontinuous T) (x : X)
    (f : BoundedContinuousFunction (↥(closure (Set.range fun n : ℕ ↦ T^[n] x))) ℝ)
    (y : ↥(closure (Set.range fun n : ℕ ↦ T^[n] x))) :
    let K := closure (Set.range fun n : ℕ ↦ T^[n] x)
    let TK : K → K := Set.MapsTo.restrict T K K (mapsTo_closure_orbit hT x)
    let xK : K := ⟨x, subset_closure ⟨0, rfl⟩⟩
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, f (TK^[i + 1] y)) / (n : ℝ) -
      (∑ i ∈ Finset.range n, f (TK^[i + 1] xK)) / (n : ℝ)) atTop (𝓝 0) := by
  intro K TK xK; have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  let C : ℝ := 2 * ‖f‖ / δ; have hC_nonneg : 0 ≤ C := by positivity
  have hpoint : ∀ a b : K, |f a - f b| ≤ ε / 2 + C * dist a.1 b.1 := fun a b ↦ by
    by_cases hlt : dist a b < δ
    · have hf := hδ hlt; rw [Real.dist_eq] at hf
      linarith [mul_nonneg hC_nonneg (dist_nonneg : 0 ≤ dist a.1 b.1)]
    · have hab : δ ≤ dist a.1 b.1 := by simpa [Subtype.dist_eq] using not_lt.mp hlt
      have hC_mul : 2 * ‖f‖ ≤ C * dist a.1 b.1 :=
        (by dsimp only [C]; field_simp [hδ_pos.ne'] : 2 * ‖f‖ = C * δ).trans_le
          (mul_le_mul_of_nonneg_left hab hC_nonneg)
      have ha := f.norm_coe_le_norm a; have hb := f.norm_coe_le_norm b
      rw [Real.norm_eq_abs] at ha hb
      linarith [abs_sub (f a) (f b)]
  have hbound_step : ∀ n : ℕ, 1 ≤ n →
      |(∑ i ∈ Finset.range n, f (TK^[i + 1] y)) / (n : ℝ) -
        (∑ i ∈ Finset.range n, f (TK^[i + 1] xK)) / (n : ℝ)| ≤
        ε / 2 + C * weakMeanStep T n y.1 x := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [weakMeanStep_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (T^[i.1 + 1] y.1) (T^[(σ i).1 + 1] x))
    rw [hσ, ← Fin.sum_univ_eq_sum_range _ n, ← Fin.sum_univ_eq_sum_range _ n,
      ← Fintype.sum_equiv σ (fun i ↦ f (TK^[(σ i).1 + 1] xK)) (fun i ↦ f (TK^[i.1 + 1] xK))
        fun _ ↦ rfl,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hn_pos.le]
    have hsum_le : |∑ i : Fin n, (f (TK^[i.1 + 1] y) - f (TK^[(σ i).1 + 1] xK))| ≤
        (n : ℝ) * (ε / 2) + C * ∑ i : Fin n, dist (T^[i.1 + 1] y.1) (T^[(σ i).1 + 1] x) := by
      calc |∑ i : Fin n, (f (TK^[i.1 + 1] y) - f (TK^[(σ i).1 + 1] xK))|
          ≤ ∑ i : Fin n, |f (TK^[i.1 + 1] y) - f (TK^[(σ i).1 + 1] xK)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, (ε / 2 + C * dist (T^[i.1 + 1] y.1) (T^[(σ i).1 + 1] x)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 := hpoint (TK^[i.1 + 1] y) (TK^[(σ i).1 + 1] xK)
              rwa [iterate_restrict_val (mapsTo_closure_orbit hT x),
                iterate_restrict_val (mapsTo_closure_orbit hT x)] at h1
        _ = (n : ℝ) * (ε / 2) +
              C * ∑ i : Fin n, dist (T^[i.1 + 1] y.1) (T^[(σ i).1 + 1] x) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    exact (div_le_div_of_nonneg_right hsum_le hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have hev_C : ∀ᶠ n in atTop, C * weakMeanStep T n y.1 x < ε / 2 := by
    by_cases hC0 : C = 0
    · exact Eventually.of_forall fun n ↦ by simpa [hC0] using half_pos hε
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      have hlt : upperWeakMeanDist T y.1 x < ε / (2 * C) := by
        rw [upperWeakMeanDist_eq_zero_of_mem_closure_orbit hWME y.2]; positivity
      exact (eventually_lt_of_limsup_lt (upperWeakMeanDist_def T y.1 x ▸ hlt)
        (isBoundedUnder_weakMeanStep T y.1 x)).mono fun n hn ↦
          (mul_lt_mul_of_pos_left hn hC_pos).trans_eq (by field_simp [hC_pos.ne'])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_C.and (eventually_ge_atTop 1))
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, sub_zero]
    exact (hbound_step n (hN n hn).2).trans_lt (by linarith [(hN n hn).1])⟩

private lemma tendsto_cesaro_of_measurePreserving_closure_orbit {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hWME : IsWeaklyMeanEquicontinuous T) (x : X)
    (f : BoundedContinuousFunction (↥(closure (Set.range fun n : ℕ ↦ T^[n] x))) ℝ) :
    let K := closure (Set.range fun n : ℕ ↦ T^[n] x)
    let TK : K → K := Set.MapsTo.restrict T K K (mapsTo_closure_orbit hT x)
    let xK : K := ⟨x, subset_closure ⟨0, rfl⟩⟩
    ∀ {μ : Measure K}, MeasurePreserving TK μ μ → IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (TK^[i + 1] xK)) / (n : ℝ))
        atTop (𝓝 (∫ z : K, f z ∂μ)) := by
  intro K TK xK μ hμ_mp hμ_prob
  have hTK_cont : Continuous TK := hT.continuousOn.mapsToRestrict (mapsTo_closure_orbit hT x)
  let F : ℕ → K → ℝ := fun n y ↦
    (∑ i ∈ Finset.range n, f (TK^[i + 1] y)) / (n : ℝ) -
    (∑ i ∈ Finset.range n, f (TK^[i + 1] xK)) / (n : ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    ((continuous_finset_sum_real (Finset.range n) fun i _ ↦
      f.continuous.comp (hTK_cont.iterate (i + 1))).div_const _).sub continuous_const
      |>.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ y ∂μ, ‖F n y‖ ≤ 2 * ‖f‖ := fun n ↦
    Eventually.of_forall fun y ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have havg : ∀ z : K, |(∑ i ∈ Finset.range n, f (TK^[i + 1] z)) / (n : ℝ)| ≤ ‖f‖ :=
          fun z ↦ by
          rw [abs_div, abs_of_nonneg hn_pos.le, div_le_iff₀ hn_pos]
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦
            f.norm_coe_le_norm _).trans_eq (by simp [mul_comm]))
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [havg y, havg xK])
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖) hF_meas
    (integrable_const _) hF_bound
    (Eventually.of_forall (tendsto_cesaro_sub_closure_orbit hT hWME x f))
  simp only [integral_zero] at hint_lim
  have hint_eq : ∀ᶠ n in atTop, ∫ y : K, F n y ∂μ =
      (∫ y : K, f y ∂μ) - (∑ i ∈ Finset.range n, f (TK^[i + 1] xK)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf_int : ∀ i : ℕ, Integrable (fun y : K ↦ f (TK^[i + 1] y)) μ := fun i ↦
      (f.compContinuous ⟨TK^[i + 1], hTK_cont.iterate (i + 1)⟩).integrable μ
    rw [integral_sub ((integrable_finsetSum (Finset.range n) fun i _ ↦ hf_int i).div_const _)
        (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul, integral_div, integral_finsetSum _ fun i _ ↦ hf_int i]
    have hinv : ∀ i : ℕ, ∫ y : K, f (TK^[i + 1] y) ∂μ = ∫ y : K, f y ∂μ := fun i ↦ by
      have hmp := hμ_mp.iterate (i + 1)
      rw [← integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ f.continuous.aestronglyMeasurable), hmp.map_eq]
    simp_rw [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_pos.ne']
  simpa using (tendsto_const_nhds (x := ∫ z : K, f z ∂μ)).sub (hint_lim.congr' hint_eq)

/-- For a continuous weakly mean equicontinuous map $T$ on a compact metric space $X$, the
restriction of $T$ to the forward orbit closure $\overline{\mathrm{Orb}(x, T)}$ of every point
$x \in X$ is uniquely ergodic. -/
theorem IsWeaklyMeanEquicontinuous.isUniquelyErgodic_closure_orbit {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hWME : IsWeaklyMeanEquicontinuous T) (x : X) :
    MeasureTheory.IsUniquelyErgodic
      (fun z : closure (Set.range fun n : ℕ ↦ T^[n] x) ↦
        ⟨T z.1,
          (Set.MapsTo.closure
            (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩) hT)
            z.2⟩) := by
  let K := closure (Set.range fun n : ℕ ↦ T^[n] x)
  let TK : K → K := Set.MapsTo.restrict T K K (mapsTo_closure_orbit hT x)
  change MeasureTheory.IsUniquelyErgodic TK
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : Nonempty K := ⟨⟨x, subset_closure ⟨0, rfl⟩⟩⟩
  have hTK_cont : Continuous TK := hT.continuousOn.mapsToRestrict (mapsTo_closure_orbit hT x)
  obtain ⟨μ₀, hμ₀_mp, _, hμ₀_prob⟩ := exists_measurePreserving_probabilityMeasure hTK_cont
  refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, fun μ ⟨hμ_mp, hμ_prob⟩ ↦ ?_⟩
  have heq : (⟨μ, hμ_prob⟩ : ProbabilityMeasure K) = ⟨μ₀, hμ₀_prob⟩ :=
    ProbabilityMeasure.eq_of_forall_integral_eq fun f ↦ tendsto_nhds_unique
      (tendsto_cesaro_of_measurePreserving_closure_orbit hT hWME x f hμ_mp hμ_prob)
      (tendsto_cesaro_of_measurePreserving_closure_orbit hT hWME x f hμ₀_mp hμ₀_prob)
  exact congrArg (fun p : ProbabilityMeasure K ↦ (p : Measure K)) heq

/-- Every point-transitive continuous weakly mean equicontinuous map on a compact metric space is
uniquely ergodic. -/
theorem IsWeaklyMeanEquicontinuous.isUniquelyErgodic_of_isPointTransitive {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T)
    (hWME : IsWeaklyMeanEquicontinuous T) : MeasureTheory.IsUniquelyErgodic T := by
  obtain ⟨x, hx⟩ := Dynamics.isPointTransitive_iff.mp htrans
  let e : ↥(closure (Set.range fun n : ℕ ↦ T^[n] x)) ≃ₜ X :=
    (Homeomorph.setCongr (Dynamics.isTransitivePoint_iff.mp hx).closure_eq).trans
      (Homeomorph.Set.univ X)
  exact (e.isUniquelyErgodic_iff_of_semiconj (fun _ ↦ rfl)).mp
    (hWME.isUniquelyErgodic_closure_orbit hT x)

private lemma mapsTo_support_of_measurePreserving {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {μ : Measure X}
    (hμ : MeasurePreserving T μ μ) : Set.MapsTo T μ.support μ.support := fun x hx ↦ by
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx ⊢
  intro V hxV hVo
  rw [← hμ.measure_preimage hVo.measurableSet.nullMeasurableSet]
  exact hx (T ⁻¹' V) hxV (hVo.preimage hT)

private lemma exists_mem_support_closure_orbit_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {μ : Measure X}
    (hErg : Ergodic T μ) (_ : IsProbabilityMeasure μ) :
    ∃ x ∈ μ.support, closure (Set.range fun n : ℕ ↦ T^[n] x) = μ.support := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hb_ae : ∀ U ∈ b, (U ∩ μ.support).Nonempty → ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ U := by
    intro U hUb ⟨y, hyU, hyS⟩
    have hUo : IsOpen U := hb_basis.isOpen hUb
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hyS
    let E : Set X := ⋃ n : ℕ, T^[n] ⁻¹' U
    have hEo : IsOpen E := isOpen_iUnion fun n ↦ hUo.preimage (hT.iterate n)
    have hμE : 0 < μ E :=
      (hyS U hyU hUo).trans_le (measure_mono fun z hz ↦ Set.mem_iUnion.mpr ⟨0, hz⟩)
    have hpre : T ⁻¹' E ⊆ E := fun z hz ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨n + 1, by simpa [Function.iterate_succ_apply'] using hn⟩
    rcases hErg.ae_empty_or_univ_of_preimage_ae_le hEo.measurableSet.nullMeasurableSet
        (Eventually.of_forall hpre) with h_empty | h_univ
    · exact (hμE.ne' (ae_eq_empty.mp h_empty)).elim
    · have hae : ∀ᵐ x ∂μ, x ∈ E := ae_eq_univ.mp h_univ
      exact hae.mono fun x hx ↦ Set.mem_iUnion.mp hx
  have h_all : ∀ᵐ x ∂μ, ∀ U ∈ b, (U ∩ μ.support).Nonempty → ∃ n : ℕ, T^[n] x ∈ U :=
    ((ae_ball_iff (hb_count.mono (Set.sep_subset _ _))).mpr
      fun U (hU : U ∈ b ∧ (U ∩ μ.support).Nonempty) ↦ hb_ae U hU.1 hU.2).mono
        fun x hx U hUb hne ↦ hx U ⟨hUb, hne⟩
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x, hxS, hxU⟩ := (hsupp.and h_all).exists
  refine ⟨x, hxS, Set.Subset.antisymm (closure_minimal (fun _ ⟨n, hn⟩ ↦
    hn ▸ (mapsTo_support_of_measurePreserving hT hErg.toMeasurePreserving).iterate n hxS)
      Measure.isClosed_support) fun y hyS ↦ mem_closure_iff.mpr fun V hVo hyV ↦ ?_⟩
  obtain ⟨U, hUb, hyU, hUV⟩ := hb_basis.isOpen_iff.mp hVo y hyV
  obtain ⟨n, hnx⟩ := hxU U hUb ⟨y, hyU, hyS⟩
  exact ⟨T^[n] x, hUV hnx, ⟨n, rfl⟩⟩

/-- For a continuous weakly mean equicontinuous map $T$ on a compact metric space $X$, the
support of every ergodic Borel probability measure is a minimal closed $T$-invariant subset. -/
theorem IsWeaklyMeanEquicontinuous.isMinimalSubset_support_of_ergodic {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hWME : IsWeaklyMeanEquicontinuous T) {μ : Measure X} (hErg : Ergodic T μ)
    (hProb : IsProbabilityMeasure μ) : Dynamics.IsMinimalSubset T μ.support := by
  obtain ⟨x₀, _, hx₀_eq⟩ := exists_mem_support_closure_orbit_eq hT hErg hProb
  have hS_maps : Set.MapsTo T μ.support μ.support :=
    mapsTo_support_of_measurePreserving hT hErg.toMeasurePreserving
  let TS : μ.support → μ.support := Set.MapsTo.restrict T μ.support μ.support hS_maps
  have hUE_S : MeasureTheory.IsUniquelyErgodic TS :=
    ((Homeomorph.setCongr hx₀_eq).isUniquelyErgodic_iff_of_semiconj (fun _ ↦ rfl)).mp
      (hWME.isUniquelyErgodic_closure_orbit hT x₀)
  have hEmb : MeasurableEmbedding (Subtype.val : μ.support → X) :=
    MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet
  let μS : Measure μ.support := μ.comap Subtype.val
  have hμS_apply : ∀ A : Set μ.support, μS A = μ (Subtype.val '' A) := fun A ↦ hEmb.comap_apply μ A
  have hμS_prob : IsProbabilityMeasure μS := ⟨by
    rw [hμS_apply Set.univ, Subtype.coe_image_univ, ← measure_univ (μ := μ)]
    have hcomp :=
      measure_add_measure_compl (μ := μ) (Measure.isClosed_support (μ := μ)).measurableSet
    rwa [Measure.measure_compl_support, add_zero] at hcomp⟩
  have hTS_cont : Continuous TS := hT.continuousOn.mapsToRestrict hS_maps
  have hsupp : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
  have hμS_mp : MeasurePreserving TS μS μS := ⟨hTS_cont.measurable, by
    ext A hA
    rw [Measure.map_apply hTS_cont.measurable hA, hμS_apply (TS ⁻¹' A), hμS_apply A]
    have himg : Subtype.val '' (TS ⁻¹' A) = μ.support ∩ T ⁻¹' (Subtype.val '' A) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hwS, hwA, rfl⟩; exact ⟨hwS, ⟨T w, hS_maps hwS, hwA, rfl⟩⟩
      · rintro ⟨hzS, a, haS, haA, ha_eq⟩
        exact ⟨z, hzS, by rwa [show TS ⟨z, hzS⟩ = ⟨a, haS⟩ from Subtype.ext ha_eq.symm], rfl⟩
    rw [himg, Measure.measure_inter_eq_of_ae hsupp,
      hErg.measure_preimage (hEmb.measurableSet_image.mpr hA).nullMeasurableSet]⟩
  refine ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), Measure.isClosed_support,
    hS_maps, fun K hKS hKne hKcl hKinv ↦ Set.Subset.antisymm hKS ?_⟩
  have : CompactSpace μ.support := isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  let KS : Set μ.support := Subtype.val ⁻¹' K
  have hKS_cl : IsClosed KS := hKcl.preimage continuous_subtype_val
  obtain ⟨ν, hν_mp, _, hν_prob, hν_supp⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant hKS_cl.isCompact
      (let ⟨y, hyK⟩ := hKne; ⟨⟨y, hKS hyK⟩, hyK⟩)
      hTS_cont.continuousOn (fun z hz ↦ hKinv hz) hTS_cont.measurable
  have hν_KS : ν KS = 1 := (prob_compl_eq_zero_iff hKS_cl.measurableSet).mp
    (measure_mono_null (Set.compl_subset_compl.mpr hν_supp) Measure.measure_compl_support)
  rw [hUE_S.measure_eq hν_mp hν_prob hμS_mp hμS_prob, hμS_apply KS, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hKS] at hν_KS
  exact Measure.support_subset_of_isClosed hKcl
    ((prob_compl_eq_zero_iff hKcl.measurableSet).mpr hν_KS)

/-- Every point $x$ in the support of an ergodic Borel probability measure $\mu$ of a continuous
weakly mean equicontinuous map $T$ on a compact metric space has orbit closure
$\overline{\mathrm{Orb}(x, T)} = \mathrm{supp}(\mu)$. -/
theorem IsWeaklyMeanEquicontinuous.closure_orbit_eq_support_of_mem_support {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hWME : IsWeaklyMeanEquicontinuous T) {μ : Measure X}
    (hErg : Ergodic T μ) (hProb : IsProbabilityMeasure μ) {x : X} (hx : x ∈ μ.support) :
    closure (Set.range fun n : ℕ ↦ T^[n] x) = μ.support :=
  (hWME.isMinimalSubset_support_of_ergodic hT hErg hProb).closure_orbit_eq hT hx

/-- For every point $x$ in the support of an ergodic Borel probability measure $\mu$ of a
continuous weakly mean equicontinuous map $T$ on a compact metric space, the orbit closure
$\overline{\mathrm{Orb}(x, T)}$ is a minimal subset for $T$. -/
theorem IsWeaklyMeanEquicontinuous.isMinimalSubset_closure_orbit_of_mem_support {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hWME : IsWeaklyMeanEquicontinuous T) {μ : Measure X}
    (hErg : Ergodic T μ) (hProb : IsProbabilityMeasure μ) {x : X} (hx : x ∈ μ.support) :
    Dynamics.IsMinimalSubset T (closure (Set.range fun n : ℕ ↦ T^[n] x)) :=
  (hWME.closure_orbit_eq_support_of_mem_support hT hErg hProb hx) ▸
    hWME.isMinimalSubset_support_of_ergodic hT hErg hProb

/-- Every point $x$ in the support of an ergodic Borel probability measure $\mu$ of a continuous
weakly mean equicontinuous map $T$ on a compact metric space is uniformly recurrent (minimal). -/
theorem IsWeaklyMeanEquicontinuous.isUniformlyRecurrentPt_of_mem_support {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hWME : IsWeaklyMeanEquicontinuous T) {μ : Measure X}
    (hErg : Ergodic T μ) (hProb : IsProbabilityMeasure μ) {x : X} (hx : x ∈ μ.support) :
    Dynamics.IsUniformlyRecurrentPt T x :=
  (Dynamics.isUniformlyRecurrentPt_iff_isMinimalSubset_closure_orbit hT).mpr
    (hWME.isMinimalSubset_closure_orbit_of_mem_support hT hErg hProb hx)

/-- A point-transitive continuous weakly mean equicontinuous map $T$ on a compact metric space $X$
is minimal if and only if $\mathrm{supp}(X, T) = X$. -/
theorem IsWeaklyMeanEquicontinuous.isMinimalMap_iff_systemSupport_eq_univ {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T)
    (hWME : IsWeaklyMeanEquicontinuous T) :
    Dynamics.IsMinimalMap T ↔ systemSupport T = Set.univ := by
  obtain ⟨x₀, _⟩ := Dynamics.isPointTransitive_iff.mp htrans; have : Nonempty X := ⟨x₀⟩
  constructor
  · intro hmin
    obtain ⟨μ, hμ_mp, _, hμ_prob⟩ := exists_measurePreserving_probabilityMeasure hT
    have hsupp_eq : μ.support = Set.univ :=
      ((Dynamics.isMinimalMap_iff_isMinimalSubset_univ hT).mp hmin).eq_of_subset (Set.subset_univ _)
        (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)) Measure.isClosed_support
        (mapsTo_support_of_measurePreserving hT hμ_mp)
    rw [systemSupport_def]
    exact Set.eq_univ_of_subset (subset_closure.trans' (hsupp_eq ▸ Set.subset_iUnion₂_of_subset μ
      hμ_mp (Set.subset_iUnion_of_subset hμ_prob Set.Subset.rfl))) rfl
  · intro hsupp
    have hUE := hWME.isUniquelyErgodic_of_isPointTransitive hT htrans
    let μ₀ : Measure X := hUE.uniqueErgodicMeasure
    have h_union : (⋃ (μ : Measure X) (_ : MeasurePreserving T μ μ)
        (_ : IsProbabilityMeasure μ), μ.support) = μ₀.support :=
      Set.Subset.antisymm (Set.iUnion₂_subset fun μ hμ_mp ↦ Set.iUnion_subset fun hμ_prob ↦
        (hUE.eq_uniqueErgodicMeasure hμ_mp hμ_prob).symm ▸ Set.Subset.rfl)
        (Set.subset_iUnion₂_of_subset μ₀ hUE.measurePreserving_uniqueErgodicMeasure
          (Set.subset_iUnion_of_subset hUE.isProbabilityMeasure_uniqueErgodicMeasure
            Set.Subset.rfl))
    rw [systemSupport_def, h_union, Measure.isClosed_support.closure_eq] at hsupp
    exact (Dynamics.isMinimalMap_iff_isMinimalSubset_univ hT).mpr
      (hsupp ▸ hUE.isMinimalSubset_support hT)

end ErgodicProperties

end Papers.arxiv_2401_09741
