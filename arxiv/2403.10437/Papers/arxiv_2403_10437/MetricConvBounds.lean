module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2403_10437.AveragingBounds
import Mathlib.Analysis.Real.Cardinality

/-!
# Metric Convolution Bounds and Uniform Ball-Measure Counterexamples

This module formalizes the unboundedness example for metric convolutions on
$\{0, 1/2\} \times \mathbb{N} \subset \mathbb{R}^2$, pointwise domination of metric convolutions
by averaging operators, and the resulting $L^p$ and $L^\infty$ bounds for open-ball and
closed-ball metric convolutions, together with a non-separable locally finite $\tau$-additive Borel
measure counterexample showing that local finiteness alone does not imply bounded finiteness or
separability of $\mathrm{supp}\,\mu$ (in contrast to `IsMetricMeasure`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2403_10437.LocallyFiniteCounterexampleSpace`,
  `Papers.arxiv_2403_10437.locallyFiniteCounterexampleMeasure`: an uncountable discrete metric
  space with counting measure where $\mu$ is $\tau$-additive and locally finite, yet
  $\mathrm{supp}\,\mu$ is non-separable and unit balls have infinite measure.
* `Papers.arxiv_2403_10437.bigBallsSet`, `Papers.arxiv_2403_10437.bigBallsSpace`,
  `Papers.arxiv_2403_10437.bigBallsMeasure`,
  `Papers.arxiv_2403_10437.isMetricMeasure_bigBallsMeasure`,
  `Papers.arxiv_2403_10437.hasEqualRadiusBesicovitch_bigBallsSpace`,
  `Papers.arxiv_2403_10437.bigBallsFn`, `Papers.arxiv_2403_10437.eLpNorm_bigBallsFn`,
  `Papers.arxiv_2403_10437.le_eLpNorm_closedMetricConv_bigBallsFn`,
  `Papers.arxiv_2403_10437.bigBallsGn`, `Papers.arxiv_2403_10437.eLpNorm_bigBallsGn_top`,
  `Papers.arxiv_2403_10437.eLpNorm_closedMetricConv_bigBallsGn_top`: example on
  $\{0, 1/2\} \times \mathbb{N} \subset \mathbb{R}^2$ demonstrating unboundedness of metric
  convolutions when ball measures $\mu(B(x, r))$ are not uniformly bounded above.
* `Papers.arxiv_2403_10437.openMetricConv_abs_le_iSup_mul_openAveragingOp`,
  `Papers.arxiv_2403_10437.closedMetricConv_abs_le_iSup_mul_closedAveragingOp`: pointwise
  control $|g * \mathbf{1}_{B(x, R)}| \le \left(\sup_{y \in X} \mu(B(y, R))\right)
  A_{R, \mu}|g|(x)$ for every $x \in \mathrm{supp}\,\mu$.
* `Papers.arxiv_2403_10437.eLpNorm_openMetricConv_le`,
  `Papers.arxiv_2403_10437.eLpNorm_openMetricConv_top_le`,
  `Papers.arxiv_2403_10437.memLp_openMetricConv`,
  `Papers.arxiv_2403_10437.openMetricConvCLM`,
  `Papers.arxiv_2403_10437.norm_openMetricConvCLM_le`,
  `Papers.arxiv_2403_10437.eLpNorm_closedMetricConv_le`,
  `Papers.arxiv_2403_10437.eLpNorm_closedMetricConv_top_le`,
  `Papers.arxiv_2403_10437.memLp_closedMetricConv`,
  `Papers.arxiv_2403_10437.closedMetricConvCLM`,
  `Papers.arxiv_2403_10437.norm_closedMetricConvCLM_le`: $L^p$ and operator-norm bounds for
  open-ball and closed-ball metric convolutions.

## Source correspondence

* Example `\label{bigballs}` (`arXiv:2403.10437v1`): `bigBallsSpace`, `bigBallsMeasure`,
  `isMetricMeasure_bigBallsMeasure`, `hasEqualRadiusBesicovitch_bigBallsSpace`, `bigBallsFn`,
  `eLpNorm_bigBallsFn`, `le_eLpNorm_closedMetricConv_bigBallsFn`, `bigBallsGn`,
  `eLpNorm_bigBallsGn_top`, `eLpNorm_closedMetricConv_bigBallsGn_top`.
* Lemma `\label{lemmapointwise}` (`arXiv:2403.10437v1`):
  `openMetricConv_abs_le_iSup_mul_openAveragingOp`,
  `closedMetricConv_abs_le_iSup_mul_closedAveragingOp`.
* Corollary `\label{constantEconv}` (`arXiv:2403.10437v1`): `eLpNorm_openMetricConv_le`,
  `eLpNorm_openMetricConv_top_le`, `memLp_openMetricConv`, `openMetricConvCLM`,
  `norm_openMetricConvCLM_le`, `eLpNorm_closedMetricConv_le`, `eLpNorm_closedMetricConv_top_le`,
  `memLp_closedMetricConv`, `closedMetricConvCLM`, `norm_closedMetricConvCLM_le`.

## Formalization Notes

* In `arXiv:2403.10437v1`, Theorem `\label{constantE}` states local finiteness alongside
  $\tau$-additivity, whereas the support-separability reduction
  (`separableSpace_support_of_isBoundedFiniteMeasure`) and closed-ball measurability in the
  non-separable case require bounded finiteness (`IsMetricMeasure` from `\label{mms}`;
  `LocallyFiniteCounterexampleSpace` exhibits a $\tau$-additive locally finite Borel measure
  whose support is non-separable and whose unit closed balls have infinite measure). Under
  `IsMetricMeasure`, both Theorem `\label{constantE}` (`AveragingBounds.lean`) and Corollary
  `\label{constantEconv}` hold for open and closed balls alike.
-/

@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Non-separability and unbounded ball measure under mere local finiteness -/

/-- Uncountable discrete metric space $\mathbb{R}$ equipped with the $0$--$1$ metric: every
singleton is open and closed of radius $1/2$, while closed balls of radius $1$ equal `Set.univ`. -/
structure LocallyFiniteCounterexampleSpace : Type where
  /-- Underlying real point. -/
  val : ℝ

/-- Extensionality for `LocallyFiniteCounterexampleSpace`. -/
@[ext]
theorem LocallyFiniteCounterexampleSpace.ext {x y : LocallyFiniteCounterexampleSpace}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Standard $0$--$1$ discrete metric on `LocallyFiniteCounterexampleSpace`. -/
noncomputable instance instMetricSpaceLocallyFiniteCounterexampleSpace :
    MetricSpace LocallyFiniteCounterexampleSpace where
  dist x y := let _ := Classical.propDecidable; if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by split_ifs with h1 h2 <;> simp_all
  dist_triangle x y z := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with heq
    · exact heq
    · norm_num at h
  edist_dist x y := by
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]

private lemma discreteTopology_lfSpace : DiscreteTopology LocallyFiniteCounterexampleSpace := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hball : Metric.ball x (1 / 2 : ℝ) = {x} := by
    ext y; simp only [Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hy; by_contra hne
      have h1 : dist y x = 1 := by
        change (let _ := Classical.propDecidable; if y = x then (0 : ℝ) else 1) = 1
        simp [hne]
      linarith
    · rintro rfl; norm_num
  rw [← hball]; exact Metric.isOpen_ball

/-- Borel measurable space on `LocallyFiniteCounterexampleSpace` (`DiscreteTopology`). -/
noncomputable instance instMeasurableSpaceLocallyFiniteCounterexampleSpace :
    MeasurableSpace LocallyFiniteCounterexampleSpace := borel LocallyFiniteCounterexampleSpace

/-- `LocallyFiniteCounterexampleSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceLocallyFiniteCounterexampleSpace :
    BorelSpace LocallyFiniteCounterexampleSpace := ⟨rfl⟩

/-- Counting measure on `LocallyFiniteCounterexampleSpace`. -/
noncomputable def locallyFiniteCounterexampleMeasure : Measure LocallyFiniteCounterexampleSpace :=
  Measure.count

/-- Explicit unfolding of `locallyFiniteCounterexampleMeasure`. -/
theorem locallyFiniteCounterexampleMeasure_def :
    locallyFiniteCounterexampleMeasure = Measure.count := rfl

/-- Counting measure on `LocallyFiniteCounterexampleSpace` is $\tau$-additive. -/
theorem isTauAdditive_locallyFiniteCounterexampleMeasure :
    IsTauAdditive locallyFiniteCounterexampleMeasure := by
  intro 𝒞 _
  classical
  have _ : DiscreteTopology LocallyFiniteCounterexampleSpace := discreteTopology_lfSpace
  have htop : borel LocallyFiniteCounterexampleSpace = ⊤ := borel_eq_top_of_discrete
  have hmeasAll : ∀ s : Set LocallyFiniteCounterexampleSpace, MeasurableSet s := fun s ↦ by
    change @MeasurableSet _ (borel _) s
    rw [htop]; trivial
  apply le_antisymm
  · rw [locallyFiniteCounterexampleMeasure_def, Measure.count_apply (hmeasAll _)]
    by_cases hfin : (⋃₀ 𝒞).Finite
    · let hsub := hfin.toFinset
      have hex : ∀ x ∈ hsub, ∃ U ∈ 𝒞, x ∈ U := fun x hx ↦
        mem_sUnion.mp ((hfin.mem_toFinset).mp hx)
      choose U₀ hU₀C hxU₀ using hex
      let ℱ : Finset (Set LocallyFiniteCounterexampleSpace) :=
        hsub.attach.image fun x ↦ U₀ x.1 x.2
      have hℱ : (↑ℱ : Set (Set LocallyFiniteCounterexampleSpace)) ⊆ 𝒞 := fun V hV ↦ by
        rcases Finset.mem_image.mp hV with ⟨x, _, rfl⟩; exact hU₀C x.1 x.2
      refine le_iSup₂_of_le ℱ hℱ ?_
      have hsub_union : ⋃₀ 𝒞 ⊆ ⋃ V ∈ ℱ, V := fun x hx ↦ by
        have hx' : x ∈ hsub := hfin.mem_toFinset.mpr hx
        exact mem_iUnion₂.mpr
          ⟨U₀ x hx', Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx'⟩), hxU₀ x hx'⟩
      rw [Measure.count_apply (hmeasAll _)]
      exact_mod_cast Set.encard_le_encard hsub_union
    · rw [Set.Infinite.encard_eq hfin]
      refine le_of_forall_lt fun b hb ↦ ?_
      change b < ∞ at hb
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
      obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hfin n
      choose U₀ hU₀C hxU₀ using fun x : t ↦ mem_sUnion.mp (htsub x.2)
      let ℱ : Finset (Set LocallyFiniteCounterexampleSpace) := t.attach.image fun x ↦ U₀ x
      have hℱ : (↑ℱ : Set (Set LocallyFiniteCounterexampleSpace)) ⊆ 𝒞 := fun V hV ↦ by
        rcases Finset.mem_image.mp hV with ⟨x, _, rfl⟩; exact hU₀C x
      have ht_sub_union : (↑t : Set LocallyFiniteCounterexampleSpace) ⊆ ⋃ V ∈ ℱ, V := fun x hx ↦
        mem_iUnion₂.mpr ⟨U₀ ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          hxU₀ ⟨x, hx⟩⟩
      have hle : (n : ℝ≥0∞) ≤
          locallyFiniteCounterexampleMeasure (⋃ V ∈ ℱ, V) := by
        rw [locallyFiniteCounterexampleMeasure_def, Measure.count_apply (hmeasAll _)]
        have h1 := Set.encard_le_encard ht_sub_union
        rw [Set.encard_coe_eq_coe_finsetCard, htcard] at h1
        exact_mod_cast h1
      exact hn.trans_le (hle.trans (le_iSup₂_of_le ℱ hℱ le_rfl))
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU))

/-- `locallyFiniteCounterexampleMeasure` is locally finite because every singleton is open and has
measure $1$. -/
theorem isLocallyFiniteMeasure_locallyFiniteCounterexampleMeasure :
    IsLocallyFiniteMeasure locallyFiniteCounterexampleMeasure := by
  let _ : DiscreteTopology LocallyFiniteCounterexampleSpace := discreteTopology_lfSpace
  refine ⟨fun x ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds (mem_singleton x), ?_⟩⟩
  rw [locallyFiniteCounterexampleMeasure_def, Measure.count_singleton]; exact ENNReal.one_lt_top

/-- The support of `locallyFiniteCounterexampleMeasure` is `Set.univ`, which is uncountable and
discrete, hence not separable. -/
theorem not_separableSpace_support_locallyFiniteCounterexampleMeasure :
    ¬ SeparableSpace ↥locallyFiniteCounterexampleMeasure.support := by
  let _ : DiscreteTopology LocallyFiniteCounterexampleSpace := discreteTopology_lfSpace
  have hsupp : locallyFiniteCounterexampleMeasure.support = Set.univ := by
    ext x; simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
    intro U hU
    have hxU : ({x} : Set LocallyFiniteCounterexampleSpace) ⊆ U :=
      singleton_subset_iff.mpr (mem_of_mem_nhds hU)
    have hpos : (0 : ℝ≥0∞) < locallyFiniteCounterexampleMeasure {x} := by
      rw [locallyFiniteCounterexampleMeasure_def, Measure.count_singleton]; exact zero_lt_one
    exact hpos.trans_le (measure_mono hxU)
  intro hsep
  obtain ⟨D, hDcnt, hDdense⟩ := hsep.exists_countable_dense
  have hD_univ : D = Set.univ := by
    ext y; simp only [mem_univ, iff_true]
    have hopen : IsOpen ({y} : Set ↥locallyFiniteCounterexampleMeasure.support) := isOpen_discrete _
    obtain ⟨z, hz1, hzD⟩ := (dense_iff_inter_open.mp hDdense) {y} hopen ⟨y, mem_singleton y⟩
    rwa [mem_singleton_iff.mp hz1] at hzD
  rw [hD_univ] at hDcnt
  have huniv_cnt : (Set.univ : Set LocallyFiniteCounterexampleSpace).Countable := by
    have himg : (Subtype.val '' (Set.univ : Set ↥locallyFiniteCounterexampleMeasure.support)) =
        Set.univ := by rw [image_univ, Subtype.range_coe, hsupp]
    simpa [himg] using hDcnt.image Subtype.val
  have hreal_cnt : (Set.univ : Set ℝ).Countable := by
    have heq : (Set.univ : Set ℝ) = LocallyFiniteCounterexampleSpace.val '' Set.univ := by
      ext r; exact ⟨fun _ ↦ ⟨⟨r⟩, mem_univ _, rfl⟩, fun _ ↦ mem_univ _⟩
    rw [heq]; exact huniv_cnt.image _
  exact Cardinal.not_countable_real hreal_cnt

/-- Consequently, `locallyFiniteCounterexampleMeasure` is not boundedly finite (unit closed balls
have measure $\infty$). -/
theorem not_isBoundedFiniteMeasure_locallyFiniteCounterexampleMeasure :
    ¬ IsBoundedFiniteMeasure locallyFiniteCounterexampleMeasure := by
  intro hbf
  exact not_separableSpace_support_locallyFiniteCounterexampleMeasure
    (separableSpace_support_of_isBoundedFiniteMeasure hbf)

/-! ### 2. Unboundedness counterexample when ball measures grow without bound -/

/-- The subset $X = \{0, 1/2\} \times \mathbb{N} \subset \mathbb{R}^2$ equipped with the
inherited Euclidean distance on $\mathbb{R}^2$. -/
def bigBallsSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 = 0 ∨ p 0 = 1 / 2) ∧ ∃ n : ℕ, p 1 = n}

/-- Subtype of `EuclideanSpace ℝ (Fin 2)` corresponding to $X = \{0, 1/2\} \times \mathbb{N}$. -/
abbrev bigBallsSpace : Type := ↥bigBallsSet

/-- The point $(0, n) \in X = \{0, 1/2\} \times \mathbb{N}$. -/
noncomputable def bigBallsL (n : ℕ) : bigBallsSpace :=
  ⟨WithLp.toLp 2 ![0, (n : ℝ)], ⟨Or.inl rfl, n, by simp⟩⟩

/-- The point $(1/2, n) \in X = \{0, 1/2\} \times \mathbb{N}$. -/
noncomputable def bigBallsR (n : ℕ) : bigBallsSpace :=
  ⟨WithLp.toLp 2 ![1 / 2, (n : ℝ)], ⟨Or.inr rfl, n, by simp⟩⟩

private lemma bigBallsL_inj : Function.Injective bigBallsL := fun m n h ↦ by
  have h1 := congrArg (fun p : bigBallsSpace ↦ p.1 1) h
  change (m : ℝ) = (n : ℝ) at h1
  exact Nat.cast_injective h1

private lemma bigBallsR_inj : Function.Injective bigBallsR := fun m n h ↦ by
  have h1 := congrArg (fun p : bigBallsSpace ↦ p.1 1) h
  change (m : ℝ) = (n : ℝ) at h1
  exact Nat.cast_injective h1

private lemma bigBallsL_ne_bigBallsR (m n : ℕ) : bigBallsL m ≠ bigBallsR n := fun h ↦ by
  have h0 := congrArg (fun p : bigBallsSpace ↦ p.1 0) h
  change (0 : ℝ) = 1 / 2 at h0
  norm_num at h0

private lemma bigBallsSpace_dichotomy (p : bigBallsSpace) :
    (∃ n : ℕ, p = bigBallsL n) ∨ (∃ n : ℕ, p = bigBallsR n) := by
  rcases p.2 with ⟨h0 | h0, n, h1⟩
  · refine Or.inl ⟨n, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    fin_cases i <;> simp [bigBallsL, h0, h1]
  · refine Or.inr ⟨n, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    fin_cases i <;> simp [bigBallsR, h0, h1]

private lemma bigBalls_dist_ge_one_of_ne_snd {p q : bigBallsSpace} (hpq : p.1 1 ≠ q.1 1) :
    1 ≤ dist p q := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.1 1 = m := p.2.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.1 1 = n := q.2.2
  have hmn : m ≠ n := fun h ↦ hpq (by rw [hm, hn, h])
  have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have hne : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    exact_mod_cast Int.one_le_abs hne
  have hsq1 : (1 : ℝ) ≤ dist (p.1 1) (q.1 1) ^ 2 := by
    rw [Real.dist_eq, hm, hn]
    have h1 : (1 : ℝ) ^ 2 ≤ |(m : ℝ) - (n : ℝ)| ^ 2 :=
      pow_le_pow_left₀ zero_le_one hdiff 2
    simpa [sq_abs] using h1
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg (dist (p.1 0) (q.1 0))]

private lemma bigBallsSpace_discrete : DiscreteTopology bigBallsSpace := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  have hball : Metric.ball p (1 / 2 : ℝ) = {p} := by
    ext q; simp only [Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, by rintro rfl; norm_num⟩
    by_contra hne
    have hge : (1 / 2 : ℝ) ≤ dist q p := by
      rcases bigBallsSpace_dichotomy p with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        rcases bigBallsSpace_dichotomy q with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hmn : m ≠ n := fun h' ↦ hne (congrArg bigBallsL h'.symm)
        have h2 := bigBalls_dist_ge_one_of_ne_snd (p := bigBallsL n) (q := bigBallsL m)
          (by change (n : ℝ) ≠ (m : ℝ); exact_mod_cast hmn.symm)
        linarith
      · rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
        refine Real.le_sqrt_of_sq_le ?_
        rw [Real.dist_eq]
        have h0 : (bigBallsR n).1 0 - (bigBallsL m).1 0 = 1 / 2 := by
          simp [bigBallsR, bigBallsL]
        rw [h0]; nlinarith [sq_nonneg (dist ((bigBallsR n).1 1) ((bigBallsL m).1 1))]
      · rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
        refine Real.le_sqrt_of_sq_le ?_
        rw [Real.dist_eq]
        have h0 : (bigBallsL n).1 0 - (bigBallsR m).1 0 = -(1 / 2) := by
          simp [bigBallsL, bigBallsR]
        rw [h0]; nlinarith [sq_nonneg (dist ((bigBallsL n).1 1) ((bigBallsR m).1 1))]
      · have hmn : m ≠ n := fun h' ↦ hne (congrArg bigBallsR h'.symm)
        have h2 := bigBalls_dist_ge_one_of_ne_snd (p := bigBallsR n) (q := bigBallsR m)
          (by change (n : ℝ) ≠ (m : ℝ); exact_mod_cast hmn.symm)
        linarith
    linarith
  rw [← hball]; exact Metric.isOpen_ball

private lemma bigBalls_countable : Countable bigBallsSpace := by
  have heq : (Set.univ : Set bigBallsSpace) = Set.range bigBallsL ∪ Set.range bigBallsR := by
    ext p; simp only [mem_univ, mem_union, mem_range, true_iff]
    rcases bigBallsSpace_dichotomy p with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  rw [← countable_univ_iff, heq]
  exact (countable_range _).union (countable_range _)

private lemma bigBalls_separable : SeparableSpace bigBallsSpace := by
  have _ := bigBalls_countable
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

private lemma dist_bigBallsL_bigBallsR_self (n : ℕ) :
    dist (bigBallsL n) (bigBallsR n) = 1 / 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [bigBallsL, bigBallsR, Real.dist_eq]

private lemma closedBall_bigBallsL_half (n : ℕ) :
    Metric.closedBall (bigBallsL n) (1 / 2) = {bigBallsL n, bigBallsR n} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_comm] at hp
    rcases bigBallsSpace_dichotomy p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmn : m = n := by
        by_contra hne
        have h1 := bigBalls_dist_ge_one_of_ne_snd (p := bigBallsL n) (q := bigBallsL m)
          (by change (n : ℝ) ≠ (m : ℝ); exact_mod_cast Ne.symm hne)
        linarith
      subst hmn; exact mem_insert _ _
    · have hmn : m = n := by
        by_contra hne
        have h1 := bigBalls_dist_ge_one_of_ne_snd (p := bigBallsL n) (q := bigBallsR m)
          (by change (n : ℝ) ≠ (m : ℝ); exact_mod_cast Ne.symm hne)
        linarith
      subst hmn; exact mem_insert_of_mem _ (mem_singleton _)
  · rcases mem_insert_iff.mp hp with rfl | hR
    · exact Metric.mem_closedBall_self (by norm_num)
    · rw [mem_singleton_iff.mp hR, Metric.mem_closedBall, dist_comm, dist_bigBallsL_bigBallsR_self]

/-- Weight function on `bigBallsSpace`: $\mu(\{(0, n)\}) = n$ and $\mu(\{(1/2, n)\}) = 1$. -/
noncomputable def bigBallsWeight (p : bigBallsSpace) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  if h : ∃ n : ℕ, p = bigBallsL n then (h.choose : ℝ≥0∞) else 1

/-- Borel measurable space on `bigBallsSpace` (`DiscreteTopology`). -/
noncomputable instance instMeasurableSpaceBigBallsSpace :
    MeasurableSpace bigBallsSpace := borel bigBallsSpace

/-- `bigBallsSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceBigBallsSpace : BorelSpace bigBallsSpace := ⟨rfl⟩

/-- Counting-type measure $\mu$ on $X = \{0, 1/2\} \times \mathbb{N}$: unit mass on
$\{1/2\} \times \mathbb{N}$ and $\mu(\{(0, n)\}) = n$ on $\{0\} \times \mathbb{N}$. -/
noncomputable def bigBallsMeasure : Measure bigBallsSpace :=
  Measure.sum fun p : bigBallsSpace ↦ bigBallsWeight p • Measure.dirac p

/-- Explicit unfolding of `bigBallsMeasure`. -/
theorem bigBallsMeasure_def :
    bigBallsMeasure = Measure.sum fun p : bigBallsSpace ↦ bigBallsWeight p • Measure.dirac p :=
  rfl

/-- Measure of $\{(0, n)\}$ under `bigBallsMeasure` is $n$. -/
@[simp, grind =]
theorem bigBallsMeasure_singleton_L (n : ℕ) :
    bigBallsMeasure {bigBallsL n} = n := by
  classical
  have _ : DiscreteTopology bigBallsSpace := bigBallsSpace_discrete
  have htop : borel bigBallsSpace = ⊤ := borel_eq_top_of_discrete
  have hmeas : MeasurableSet ({bigBallsL n} : Set bigBallsSpace) := by
    change @MeasurableSet _ (borel _) _
    rw [htop]; trivial
  have _ : MeasurableSingletonClass bigBallsSpace := ⟨fun p ↦ by
    change @MeasurableSet _ (borel _) _
    rw [htop]; trivial⟩
  rw [bigBallsMeasure_def, Measure.sum_apply _ hmeas, tsum_eq_single (bigBallsL n)]
  · have hex : ∃ m : ℕ, bigBallsL n = bigBallsL m := ⟨n, rfl⟩
    have hch : hex.choose = n := (bigBallsL_inj hex.choose_spec).symm
    simp [bigBallsWeight, hex, hch]
  · intro p hp
    simp [hp]

/-- Measure of $\{(1/2, n)\}$ under `bigBallsMeasure` is $1$. -/
@[simp, grind =]
theorem bigBallsMeasure_singleton_R (n : ℕ) :
    bigBallsMeasure {bigBallsR n} = 1 := by
  classical
  have _ : DiscreteTopology bigBallsSpace := bigBallsSpace_discrete
  have htop : borel bigBallsSpace = ⊤ := borel_eq_top_of_discrete
  have hmeas : MeasurableSet ({bigBallsR n} : Set bigBallsSpace) := by
    change @MeasurableSet _ (borel _) _
    rw [htop]; trivial
  have _ : MeasurableSingletonClass bigBallsSpace := ⟨fun p ↦ by
    change @MeasurableSet _ (borel _) _
    rw [htop]; trivial⟩
  rw [bigBallsMeasure_def, Measure.sum_apply _ hmeas, tsum_eq_single (bigBallsR n)]
  · have hno : ¬ ∃ m : ℕ, bigBallsR n = bigBallsL m :=
      fun ⟨m, h⟩ ↦ bigBallsL_ne_bigBallsR m n h.symm
    simp [bigBallsWeight, hno]
  · intro p hp
    simp [hp]

private lemma bigBallsMeasure_bounded :
    ∀ s : Set bigBallsSpace, Bornology.IsBounded s → bigBallsMeasure s < ∞ := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  · let R : ℝ := Metric.diam s + 1
    have hsub : s ⊆ Metric.closedBall p₀ R := fun q hq ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact (Metric.dist_le_diam_of_mem hs hp₀ hq).trans (by linarith)
    have hfinite_closedBall : (Metric.closedBall p₀ R).Finite := by
      have hbound : ∃ N : ℕ, ∀ q ∈ Metric.closedBall p₀ R,
          ∃ n ≤ N, q = bigBallsL n ∨ q = bigBallsR n := by
        obtain ⟨N, hN⟩ := exists_nat_gt (|p₀.1 1| + R)
        refine ⟨N, fun q hq ↦ ?_⟩
        have hdist1 : |q.1 1 - p₀.1 1| ≤ R := by
          have h1 : dist (q.1 1) (p₀.1 1) ≤ dist q p₀ := by
            rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
            refine Real.le_sqrt_of_sq_le ?_
            nlinarith [sq_nonneg (dist (q.1 0) (p₀.1 0))]
          rw [Real.dist_eq] at h1
          exact h1.trans (Metric.mem_closedBall.mp hq)
        rcases bigBallsSpace_dichotomy q with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · have hn : (n : ℝ) ≤ |p₀.1 1| + R := by
            have hq1 : (bigBallsL n).1 1 = n := by simp [bigBallsL]
            rw [hq1] at hdist1
            linarith [le_abs_self ((n : ℝ) - p₀.1 1), (abs_le.mp hdist1).2, le_abs_self (p₀.1 1),
              neg_le_abs (p₀.1 1)]
          exact ⟨n, Nat.le_of_lt (by exact_mod_cast hn.trans_lt hN), Or.inl rfl⟩
        · have hn : (n : ℝ) ≤ |p₀.1 1| + R := by
            have hq1 : (bigBallsR n).1 1 = n := by simp [bigBallsR]
            rw [hq1] at hdist1
            linarith [le_abs_self ((n : ℝ) - p₀.1 1), (abs_le.mp hdist1).2, le_abs_self (p₀.1 1),
              neg_le_abs (p₀.1 1)]
          exact ⟨n, Nat.le_of_lt (by exact_mod_cast hn.trans_lt hN), Or.inr rfl⟩
      rcases hbound with ⟨N, hN⟩
      refine ((Finset.range (N + 1)).finite_toSet.image bigBallsL |>.union
        ((Finset.range (N + 1)).finite_toSet.image bigBallsR)).subset fun q hq ↦ ?_
      rcases hN q hq with ⟨n, _, rfl | rfl⟩
      · exact Or.inl ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Or.inr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
    have hball_lt : bigBallsMeasure (Metric.closedBall p₀ R) < ∞ := by
      have hbi : Metric.closedBall p₀ R ⊆
          ⋃ p ∈ hfinite_closedBall.toFinset, ({p} : Set bigBallsSpace) := fun q hq ↦ by
        exact mem_iUnion₂.mpr ⟨q, hfinite_closedBall.mem_toFinset.mpr hq, mem_singleton q⟩
      have hsum : bigBallsMeasure (Metric.closedBall p₀ R) ≤
          ∑ p ∈ hfinite_closedBall.toFinset, bigBallsMeasure {p} :=
        (measure_mono hbi).trans (measure_biUnion_finset_le _ _)
      refine hsum.trans_lt ?_
      rw [ENNReal.sum_lt_top]
      intro p _
      rcases bigBallsSpace_dichotomy p with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [bigBallsMeasure_singleton_L]; exact ENNReal.natCast_lt_top n
      · rw [bigBallsMeasure_singleton_R]; exact ENNReal.one_lt_top
    exact (measure_mono hsub).trans_lt hball_lt

/-- `(bigBallsSpace, bigBallsMeasure)` is a metric measure space. -/
theorem isMetricMeasure_bigBallsMeasure : IsMetricMeasure bigBallsMeasure := by
  have _ : SeparableSpace bigBallsSpace := bigBalls_separable
  refine ⟨inferInstance, IsTauAdditive.of_separableSpace bigBallsMeasure, fun s _ hs ↦
    bigBallsMeasure_bounded s hs⟩

private lemma euclid2_open_besicovitch_bound (y : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (c : Fin k → EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hyc : ∀ i, y ∈ Metric.ball (c i) r)
    (hsep : Pairwise fun i j : Fin k ↦ c i ∉ Metric.ball (c j) r) : k ≤ 9 := by
  let slot : ℝ → Fin 3 := fun t ↦
    if t < -r / 3 then 0 else if t < r / 3 then 1 else 2
  have hslot_close : ∀ {u v : ℝ}, |u| < r → |v| < r → slot u = slot v → |u - v| < 2 * r / 3 := by
    intro u v hu hv huv
    have habs_u := abs_lt.mp hu
    have habs_v := abs_lt.mp hv
    dsimp [slot] at huv
    split_ifs at huv with hu1 hu2 hv1 hv2 <;> first
      | exact absurd huv (by decide)
      | (apply abs_lt.mpr; constructor <;> linarith)
  let box : Fin k → Fin 3 × Fin 3 := fun i ↦ (slot (c i 0 - y 0), slot (c i 1 - y 1))
  have hinj : Function.Injective box := fun i j hij ↦ by
    by_contra hne
    have hi : dist (c i) y < r := by rw [dist_comm]; exact Metric.mem_ball.mp (hyc i)
    have hj : dist (c j) y < r := by rw [dist_comm]; exact Metric.mem_ball.mp (hyc j)
    have hcoord : ∀ (m : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        |z m - y m| ≤ dist z y := fun m z ↦ by
      rw [← Real.dist_eq, EuclideanSpace.dist_eq]
      refine Real.le_sqrt_of_sq_le ?_
      fin_cases m <;> rw [Fin.sum_univ_two]
      · simp
      · change dist (z 1) (y 1) ^ 2 ≤ dist (z 0) (y 0) ^ 2 + dist (z 1) (y 1) ^ 2
        linarith [sq_nonneg (dist (z 0) (y 0))]
    have h0 : |c i 0 - c j 0| < 2 * r / 3 := by
      have := hslot_close ((hcoord 0 (c i)).trans_lt hi) ((hcoord 0 (c j)).trans_lt hj)
        (congrArg Prod.fst hij)
      simpa [sub_sub_sub_cancel_right] using this
    have h1 : |c i 1 - c j 1| < 2 * r / 3 := by
      have := hslot_close ((hcoord 1 (c i)).trans_lt hi) ((hcoord 1 (c j)).trans_lt hj)
        (congrArg Prod.snd hij)
      simpa [sub_sub_sub_cancel_right] using this
    have hdist_lt : dist (c i) (c j) < r := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine Real.sqrt_lt' hr |>.mpr ?_
      have hs0 : dist (c i 0) (c j 0) ^ 2 < (2 * r / 3) ^ 2 := by
        rw [Real.dist_eq]; exact sq_lt_sq' (by linarith [abs_nonneg (c i 0 - c j 0)]) h0
      have hs1 : dist (c i 1) (c j 1) ^ 2 < (2 * r / 3) ^ 2 := by
        rw [Real.dist_eq]; exact sq_lt_sq' (by linarith [abs_nonneg (c i 1 - c j 1)]) h1
      nlinarith
    exact hsep hne (Metric.mem_ball.mpr hdist_lt)
  simpa using Fintype.card_le_of_injective box hinj

/-- $\mathbb{R}^2$ with the Euclidean metric satisfies the equal-radius Besicovitch intersection
property (with explicit $3 \times 3$-grid bound $E = 9$). -/
theorem hasEqualRadiusBesicovitch_euclidean2 :
    HasEqualRadiusBesicovitch (EuclideanSpace ℝ (Fin 2)) 9 := by
  refine ⟨by norm_num, ?_⟩
  rw [equalRadiusBesicovitchConst_eq_open]
  refine iSup_le fun y ↦ iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  classical
  rcases h𝒞 with ⟨r, c, hr, hB, hsep⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let s' : Finset 𝒞 := s.filter fun B ↦ y ∈ B.1
  have hsum : ∑ B ∈ s, B.1.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y =
      (s'.card : ℝ≥0∞) := by
    calc
      ∑ B ∈ s, B.1.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y
        = ∑ _B ∈ s', (1 : ℝ≥0∞) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hy : y ∈ B.1 <;> simp [hy]
      _ = (s'.card : ℝ≥0∞) := by simp
  rw [hsum]
  let e : Fin s'.card ≃ ↥s' := s'.equivFin.symm
  have hk := euclid2_open_besicovitch_bound y s'.card (fun i ↦ c (e i).1) hr
    (fun i ↦ by
      have hyB : y ∈ ((e i).1 : Set (EuclideanSpace ℝ (Fin 2))) :=
        (Finset.mem_filter.mp (e i).2).2
      rwa [hB (e i).1] at hyB)
    (fun i j hij ↦ by
      have hne : (e i).1 ≠ (e j).1 := fun h' ↦ hij (e.injective (Subtype.ext h'))
      have hnot := (hsep hne).1
      rwa [hB (e j).1] at hnot)
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  exact_mod_cast hk

/-- `bigBallsSpace` satisfies the equal-radius Besicovitch intersection property (inherited from
$\mathbb{R}^2$). -/
theorem hasEqualRadiusBesicovitch_bigBallsSpace : HasEqualRadiusBesicovitch bigBallsSpace 9 :=
  hasEqualRadiusBesicovitch_euclidean2.subtype bigBallsSet

/-- Test function $f_n = \mathbf{1}_{\{(1/2, n)\}}$ on `bigBallsSpace`. -/
noncomputable def bigBallsFn (n : ℕ) : bigBallsSpace → ℝ :=
  Set.indicator {bigBallsR n} 1

/-- Test function $g_n = \mathbf{1}_{\{(0, n)\}}$ on `bigBallsSpace` ($p = \infty$ case). -/
noncomputable def bigBallsGn (n : ℕ) : bigBallsSpace → ℝ :=
  Set.indicator {bigBallsL n} 1

/-- Explicit unfolding of `bigBallsFn`. -/
theorem bigBallsFn_def (n : ℕ) : bigBallsFn n = Set.indicator {bigBallsR n} 1 := rfl

/-- Explicit unfolding of `bigBallsGn`. -/
theorem bigBallsGn_def (n : ℕ) : bigBallsGn n = Set.indicator {bigBallsL n} 1 := rfl

private lemma measurableSet_bigBalls_singleton (p : bigBallsSpace) :
    MeasurableSet ({p} : Set bigBallsSpace) := by
  have _ : DiscreteTopology bigBallsSpace := bigBallsSpace_discrete
  have htop : borel bigBallsSpace = ⊤ := borel_eq_top_of_discrete
  change @MeasurableSet _ (borel _) _
  rw [htop]; trivial

/-- For every $p \in [1, \infty]$ and $n \in \mathbb{N}$, $\|f_n\|_{L^p(\mu)} = 1$. -/
@[simp, grind =]
theorem eLpNorm_bigBallsFn (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (bigBallsFn n) p bigBallsMeasure = 1 := by
  have hm : NullMeasurableSet ({bigBallsR n} : Set bigBallsSpace) bigBallsMeasure :=
    (measurableSet_bigBalls_singleton _).nullMeasurableSet
  have hμs : bigBallsMeasure {bigBallsR n} ≠ 0 := by simp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [bigBallsFn_def]
  change eLpNorm (({bigBallsR n} : Set bigBallsSpace).indicator fun _ ↦ (1 : ℝ))
    p bigBallsMeasure = 1
  rw [eLpNorm_indicator_const' hm hμs hp0]
  simp

/-- For $n \ge 1$ and $p = \infty$, $\|g_n\|_{L^\infty(\mu)} = 1$. -/
@[simp, grind =]
theorem eLpNorm_bigBallsGn_top (n : ℕ) (hn : 0 < n) :
    eLpNorm (bigBallsGn n) ∞ bigBallsMeasure = 1 := by
  have hm : NullMeasurableSet ({bigBallsL n} : Set bigBallsSpace) bigBallsMeasure :=
    (measurableSet_bigBalls_singleton _).nullMeasurableSet
  have hμs : bigBallsMeasure {bigBallsL n} ≠ 0 := by
    rw [bigBallsMeasure_singleton_L]; exact_mod_cast hn.ne'
  rw [bigBallsGn_def]
  change eLpNorm (({bigBallsL n} : Set bigBallsSpace).indicator fun _ ↦ (1 : ℝ))
    ∞ bigBallsMeasure = 1
  rw [eLpNorm_indicator_const' hm hμs ENNReal.top_ne_zero]
  simp

/-- Evaluation of $f_n * \mathbf{1}_{B^{cl}((0, n), 1/2)}$ on `bigBallsSpace`: equals $1$. -/
theorem closedMetricConv_bigBallsFn_L (n : ℕ) :
    closedMetricConv bigBallsMeasure (bigBallsFn n) (1 / 2) (bigBallsL n) = 1 := by
  have hsing : MeasurableSingletonClass bigBallsSpace :=
    ⟨fun p ↦ measurableSet_bigBalls_singleton p⟩
  rw [closedMetricConv_apply, closedBall_bigBallsL_half n, bigBallsFn_def]
  have hdisj : Disjoint ({bigBallsL n} : Set bigBallsSpace) {bigBallsR n} :=
    Set.disjoint_singleton.mpr (bigBallsL_ne_bigBallsR n n)
  have hmeas_ind : StronglyMeasurable
      (Set.indicator {bigBallsR n} (1 : bigBallsSpace → ℝ)) :=
    stronglyMeasurable_const.indicator (measurableSet_bigBalls_singleton _)
  have hL_int : IntegrableOn (Set.indicator {bigBallsR n} (1 : bigBallsSpace → ℝ))
      {bigBallsL n} bigBallsMeasure := by
    rw [IntegrableOn, Measure.restrict_singleton, bigBallsMeasure_singleton_L]
    exact (integrable_dirac' hmeas_ind (by simp)).smul_measure (ENNReal.natCast_ne_top n)
  have hR_int : IntegrableOn (Set.indicator {bigBallsR n} (1 : bigBallsSpace → ℝ))
      {bigBallsR n} bigBallsMeasure := by
    rw [IntegrableOn, Measure.restrict_singleton, bigBallsMeasure_singleton_R]
    exact (integrable_dirac' hmeas_ind (by simp)).smul_measure ENNReal.one_ne_top
  rw [show ({bigBallsL n, bigBallsR n} : Set bigBallsSpace) = {bigBallsL n} ∪ {bigBallsR n}
      from rfl,
    setIntegral_union hdisj (measurableSet_bigBalls_singleton _) hL_int hR_int,
    Measure.restrict_singleton, Measure.restrict_singleton,
    bigBallsMeasure_singleton_L, bigBallsMeasure_singleton_R,
    integral_smul_measure, integral_smul_measure,
    integral_dirac _ (bigBallsL n), integral_dirac _ (bigBallsR n)]
  simp [bigBallsL_ne_bigBallsR n n]

/-- Lower bound $\|f_n * \mathbf{1}_{B^{cl}(\cdot, 1/2)}\|_{L^p(\mu)} \ge n^{1/p}$
($1 \le p < \infty$) on `bigBallsSpace`, proving unboundedness without uniform ball bounds. -/
theorem le_eLpNorm_closedMetricConv_bigBallsFn (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    (n : ℝ≥0∞) ^ (1 / p.toReal) ≤
      eLpNorm (closedMetricConv bigBallsMeasure (bigBallsFn n) (1 / 2)) p bigBallsMeasure := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hle : (1 : ℝ≥0∞) * (bigBallsMeasure {bigBallsL n}) ^ (1 / p.toReal) ≤
      eLpNorm (closedMetricConv bigBallsMeasure (bigBallsFn n) (1 / 2)) p bigBallsMeasure :=
    le_eLpNorm_of_bddBelow' hp0 hptop 1 <| ae_of_all _ fun q hq ↦ by
      rw [mem_singleton_iff.mp hq, closedMetricConv_bigBallsFn_L n]
      simp
  simpa [bigBallsMeasure_singleton_L] using hle

/-- Evaluation of $g_n * \mathbf{1}_{B^{cl}((0, n), 1/2)}$ on `bigBallsSpace`: equals $n$. -/
theorem closedMetricConv_bigBallsGn_L (n : ℕ) :
    closedMetricConv bigBallsMeasure (bigBallsGn n) (1 / 2) (bigBallsL n) = n := by
  have hsing : MeasurableSingletonClass bigBallsSpace :=
    ⟨fun p ↦ measurableSet_bigBalls_singleton p⟩
  rw [closedMetricConv_apply, closedBall_bigBallsL_half n, bigBallsGn_def]
  have hdisj : Disjoint ({bigBallsL n} : Set bigBallsSpace) {bigBallsR n} :=
    Set.disjoint_singleton.mpr (bigBallsL_ne_bigBallsR n n)
  have hmeas_ind : StronglyMeasurable
      (Set.indicator {bigBallsL n} (1 : bigBallsSpace → ℝ)) :=
    stronglyMeasurable_const.indicator (measurableSet_bigBalls_singleton _)
  have hL_int : IntegrableOn (Set.indicator {bigBallsL n} (1 : bigBallsSpace → ℝ))
      {bigBallsL n} bigBallsMeasure := by
    rw [IntegrableOn, Measure.restrict_singleton, bigBallsMeasure_singleton_L]
    exact (integrable_dirac' hmeas_ind (by simp)).smul_measure (ENNReal.natCast_ne_top n)
  have hR_int : IntegrableOn (Set.indicator {bigBallsL n} (1 : bigBallsSpace → ℝ))
      {bigBallsR n} bigBallsMeasure := by
    rw [IntegrableOn, Measure.restrict_singleton, bigBallsMeasure_singleton_R]
    exact (integrable_dirac' hmeas_ind (by simp)).smul_measure ENNReal.one_ne_top
  rw [show ({bigBallsL n, bigBallsR n} : Set bigBallsSpace) = {bigBallsL n} ∪ {bigBallsR n}
      from rfl,
    setIntegral_union hdisj (measurableSet_bigBalls_singleton _) hL_int hR_int,
    Measure.restrict_singleton, Measure.restrict_singleton,
    bigBallsMeasure_singleton_L, bigBallsMeasure_singleton_R,
    integral_smul_measure, integral_smul_measure,
    integral_dirac _ (bigBallsL n), integral_dirac _ (bigBallsR n)]
  simp [bigBallsL_ne_bigBallsR n n]

/-- Lower bound $\|g_n * \mathbf{1}_{B^{cl}(\cdot, 1/2)}\|_{L^\infty(\mu)} \ge n$ on
`bigBallsSpace` ($n \ge 1$). -/
theorem eLpNorm_closedMetricConv_bigBallsGn_top (n : ℕ) (hn : 0 < n) :
    (n : ℝ≥0∞) ≤
      eLpNorm (closedMetricConv bigBallsMeasure (bigBallsGn n) (1 / 2)) ∞ bigBallsMeasure := by
  have _ : DiscreteTopology bigBallsSpace := bigBallsSpace_discrete
  have htop : borel bigBallsSpace = ⊤ := borel_eq_top_of_discrete
  have hmeas : AEStronglyMeasurable (closedMetricConv bigBallsMeasure (bigBallsGn n) (1 / 2))
      bigBallsMeasure := by
    have _ : DiscreteMeasurableSpace bigBallsSpace :=
      ⟨fun s ↦ by change @MeasurableSet _ (borel _) s; rw [htop]; trivial⟩
    exact (Measurable.of_discrete (α := bigBallsSpace)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  by_contra! hlt
  have hae := ae_iff.mp (ae_lt_of_essSup_lt hlt)
  push Not at hae
  have hL_mem : bigBallsL n ∈ {x : bigBallsSpace |
      (n : ℝ≥0∞) ≤ ‖closedMetricConv bigBallsMeasure (bigBallsGn n) (1 / 2) x‖ₑ} := by
    rw [Set.mem_ofPred_eq, closedMetricConv_bigBallsGn_L n, Real.eNorm_natCast]
  have h0 : bigBallsMeasure {bigBallsL n} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hL_mem) hae
  rw [bigBallsMeasure_singleton_L] at h0
  exact hn.ne' (Nat.cast_eq_zero.mp h0)

/-! ### 3. Pointwise domination of metric convolutions by averaging operators -/

private lemma metricConv_abs_le_iSup_mul_averagingOp {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (B : X → Set X) (g : X → ℝ) (x : X)
    (hx_pos : 0 < μ (B x)) (hfin : (⨆ y : X, μ (B y)) < ∞) :
    ∫ y in B x, |g y| ∂μ ≤
      (⨆ y : X, μ (B y)).toReal * ((μ.real (B x))⁻¹ * ∫ y in B x, |g y| ∂μ) := by
  let M : ℝ := (⨆ y : X, μ (B y)).toReal
  have hx_le : μ (B x) ≤ ⨆ y : X, μ (B y) := le_iSup (fun y ↦ μ (B y)) x
  have hx_ntop : μ (B x) ≠ ∞ := (hx_le.trans_lt hfin).ne
  have hx_real_pos : 0 < μ.real (B x) := ENNReal.toReal_pos hx_pos.ne' hx_ntop
  have hle_M : μ.real (B x) ≤ M := ENNReal.toReal_mono hfin.ne hx_le
  have hM_pos : 0 < M := hx_real_pos.trans_le hle_M
  calc
    ∫ y in B x, |g y| ∂μ = (M / M) * ∫ y in B x, |g y| ∂μ := by
      rw [div_self hM_pos.ne', one_mul]
    _ = M * (M⁻¹ * ∫ y in B x, |g y| ∂μ) := by ring
    _ ≤ M * ((μ.real (B x))⁻¹ * ∫ y in B x, |g y| ∂μ) := by gcongr

/-- Pointwise domination of open-ball metric convolution: for every $x \in \mathrm{supp}\,\mu$
and $R > 0$, whenever $\sup_{y \in X} \mu(B^o(y, R)) < \infty$,
$$|g * \mathbf{1}_{B^o(x, R)}| \le (|g| * \mathbf{1}_{B^o(x, R)}) \le
  \left(\sup_{y \in X} \mu(B^o(y, R))\right) A_{R, \mu}|g|(x).$$ -/
theorem openMetricConv_abs_le_iSup_mul_openAveragingOp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {R : ℝ} (hR : 0 < R)
    (hfin : (⨆ y : X, μ (Metric.ball y R)) < ∞) (g : X → ℝ) {x : X} (hx : x ∈ μ.support) :
    |openMetricConv μ g R x| ≤
      (⨆ y : X, μ (Metric.ball y R)).toReal * openAveragingOp μ (fun y ↦ |g y|) R x := by
  have h1 := abs_openMetricConv_le μ g R x
  have h2 := metricConv_abs_le_iSup_mul_averagingOp μ (fun z ↦ Metric.ball z R) g x
    (measure_ball_pos_of_mem_support hx hR) hfin
  rw [openAveragingOp_eq_div, openMetricConv_apply]
  exact h1.trans h2

/-- Pointwise domination of closed-ball metric convolution: for every $x \in \mathrm{supp}\,\mu$
and $R > 0$, whenever $\sup_{y \in X} \mu(B^{cl}(y, R)) < \infty$,
$$|g * \mathbf{1}_{B^{cl}(x, R)}| \le (|g| * \mathbf{1}_{B^{cl}(x, R)}) \le
  \left(\sup_{y \in X} \mu(B^{cl}(y, R))\right) A_{R, \mu}|g|(x).$$ -/
theorem closedMetricConv_abs_le_iSup_mul_closedAveragingOp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {R : ℝ} (hR : 0 < R)
    (hfin : (⨆ y : X, μ (Metric.closedBall y R)) < ∞) (g : X → ℝ) {x : X} (hx : x ∈ μ.support) :
    |closedMetricConv μ g R x| ≤
      (⨆ y : X, μ (Metric.closedBall y R)).toReal * closedAveragingOp μ (fun y ↦ |g y|) R x := by
  have h1 := abs_closedMetricConv_le μ g R x
  have h2 := metricConv_abs_le_iSup_mul_averagingOp μ (fun z ↦ Metric.closedBall z R) g x
    (measure_closedBall_pos_of_mem_support hx hR) hfin
  rw [closedMetricConv_apply] at h1
  rw [closedAveragingOp_eq_div, closedMetricConv_apply]
  exact h1.trans h2

/-- Unconditional extended-nonnegative pointwise domination for open-ball metric convolution on any
metric measure space $(X, d, \mu)$ and $x \in \mathrm{supp}\,\mu$:
$(|g| * \mathbf{1}_{B^o(x, R)}) \le \left(\sup_{y \in X} \mu(B^o(y, R))\right) A_{R, \mu}|g|(x)$
without requiring $\sup_{y \in X} \mu(B^o(y, R)) < \infty$. -/
theorem ofReal_openMetricConv_abs_le_iSup_mul_openAveragingOp {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {R : ℝ} (hR : 0 < R)
    (g : X → ℝ) {x : X} (hx : x ∈ μ.support) :
    ENNReal.ofReal (openMetricConv μ (fun y ↦ |g y|) R x) ≤
      (⨆ y : X, μ (Metric.ball y R)) * ENNReal.ofReal (openAveragingOp μ (fun y ↦ |g y|) R x) := by
  have h0 : 0 ≤ openMetricConv μ (fun y ↦ |g y|) R x :=
    openMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) R x
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero, ENNReal.ofReal_zero]; exact zero_le
  · rcases eq_or_ne (⨆ y : X, μ (Metric.ball y R)) ∞ with htop | hntop
    · have havg_pos : 0 < openAveragingOp μ (fun y ↦ |g y|) R x := by
        rw [openAveragingOp_eq_div]
        exact mul_pos (inv_pos.mpr (hμ.measureReal_ball_pos hx hR)) hpos
      rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr havg_pos).ne']; exact le_top
    · have hle := openMetricConv_abs_le_iSup_mul_openAveragingOp hR hntop.lt_top (fun y ↦ |g y|) hx
      simp only [abs_abs] at hle
      calc
        ENNReal.ofReal (openMetricConv μ (fun y ↦ |g y|) R x)
          ≤ ENNReal.ofReal ((⨆ y : X, μ (Metric.ball y R)).toReal *
              openAveragingOp μ (fun y ↦ |g y|) R x) :=
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hle)
        _ = (⨆ y : X, μ (Metric.ball y R)) *
              ENNReal.ofReal (openAveragingOp μ (fun y ↦ |g y|) R x) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hntop]

/-- Unconditional extended-nonnegative pointwise domination for closed-ball metric convolution on
any metric measure space $(X, d, \mu)$ and $x \in \mathrm{supp}\,\mu$:
$(|g| * \mathbf{1}_{B^{cl}(x, R)}) \le \left(\sup_{y \in X} \mu(B^{cl}(y, R))\right)
A_{R, \mu}|g|(x)$ without requiring $\sup_{y \in X} \mu(B^{cl}(y, R)) < \infty$. -/
theorem ofReal_closedMetricConv_abs_le_iSup_mul_closedAveragingOp {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {R : ℝ} (hR : 0 < R)
    (g : X → ℝ) {x : X} (hx : x ∈ μ.support) :
    ENNReal.ofReal (closedMetricConv μ (fun y ↦ |g y|) R x) ≤
      (⨆ y : X, μ (Metric.closedBall y R)) *
        ENNReal.ofReal (closedAveragingOp μ (fun y ↦ |g y|) R x) := by
  have h0 : 0 ≤ closedMetricConv μ (fun y ↦ |g y|) R x :=
    closedMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) R x
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero, ENNReal.ofReal_zero]; exact zero_le
  · rcases eq_or_ne (⨆ y : X, μ (Metric.closedBall y R)) ∞ with htop | hntop
    · have havg_pos : 0 < closedAveragingOp μ (fun y ↦ |g y|) R x := by
        rw [closedAveragingOp_eq_div]
        exact mul_pos (inv_pos.mpr (hμ.measureReal_closedBall_pos hx hR)) hpos
      rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr havg_pos).ne']; exact le_top
    · have hle :=
        closedMetricConv_abs_le_iSup_mul_closedAveragingOp hR hntop.lt_top (fun y ↦ |g y|) hx
      simp only [abs_abs] at hle
      calc
        ENNReal.ofReal (closedMetricConv μ (fun y ↦ |g y|) R x)
          ≤ ENNReal.ofReal ((⨆ y : X, μ (Metric.closedBall y R)).toReal *
              closedAveragingOp μ (fun y ↦ |g y|) R x) :=
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hle)
        _ = (⨆ y : X, μ (Metric.closedBall y R)) *
              ENNReal.ofReal (closedAveragingOp μ (fun y ↦ |g y|) R x) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hntop]

/-! ### 4. $L^p$ and $L^\infty$ bounds for metric convolutions -/

private lemma eLpNorm_metricConv_le_engine {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hfull : HasFullSupport μ)
    (ballFn : X → Set X) (hpos : ∀ x ∈ μ.support, 0 < μ (ballFn x))
    (convOp avgOp : (X → ℝ) → X → ℝ)
    (hconv_aesm : ∀ f : X → ℝ, AEStronglyMeasurable f μ → AEStronglyMeasurable (convOp f) μ)
    (hconv_zero_ae : ∀ f : X → ℝ, f =ᵐ[μ] 0 → convOp f = 0)
    (havg_le : ∀ f : X → ℝ, {p : ℝ≥0∞} → 1 ≤ p → p ≠ ∞ →
      eLpNorm (avgOp f) p μ ≤ ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ)
    (hpt : (⨆ y : X, μ (ballFn y)) < ∞ → ∀ (g : X → ℝ) (x : X), x ∈ μ.support →
      |convOp g x| ≤ (⨆ y : X, μ (ballFn y)).toReal * avgOp (fun y ↦ |g y|) x)
    (g : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (convOp g) p μ ≤
      (⨆ y : X, μ (ballFn y)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  by_cases hX : Nonempty X
  · have hEpos : (0 : ℝ≥0∞) < ENNReal.ofReal (E ^ (1 / p.toReal)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hE.one_le) _)
    rcases eq_or_ne (eLpNorm g p μ) 0 with hg0 | hgne0
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hgae : g =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hg0
      rw [hconv_zero_ae g hgae, eLpNorm_zero]; exact zero_le
    · rcases eq_or_ne (⨆ y : X, μ (ballFn y)) ∞ with hsup_top | hsup_ntop
      · rw [hsup_top, ENNReal.top_mul hEpos.ne', ENNReal.top_mul hgne0]; exact le_top
      · rcases eq_or_ne (eLpNorm g p μ) ∞ with hftop | hfntop
        · by_cases hsup0 : (⨆ y : X, μ (ballFn y)) = 0
          · have hμ0 : μ = 0 := by
              by_contra hμne0
              have hae : ∀ᵐ x ∂μ, x ∈ μ.support := hasFullSupport_iff_ae.mp hfull
              have hne : NeZero μ := ⟨hμne0⟩
              obtain ⟨x, hx⟩ := hae.exists
              have hball0 : μ (ballFn x) = 0 :=
                nonpos_iff_eq_zero.mp (hsup0 ▸ le_iSup (fun y ↦ μ (ballFn y)) x)
              exact (hpos x hx).ne' hball0
            rw [hμ0, eLpNorm_measure_zero]; exact zero_le
          · rw [hftop, ENNReal.mul_top (mul_ne_zero hsup0 hEpos.ne')]; exact le_top
        · have hg_aesm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_eLpNorm_ne_top hfntop
          have hconv_aesm' : AEStronglyMeasurable (convOp g) μ := hconv_aesm g hg_aesm
          let M : ℝ := (⨆ y : X, μ (ballFn y)).toReal
          have hpt_ae : ∀ᵐ x ∂μ, ‖convOp g x‖ ≤ M * ‖avgOp (fun y ↦ |g y|) x‖ := by
            filter_upwards [hasFullSupport_iff_ae.mp hfull] with x hx
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            exact (hpt hsup_ntop.lt_top g x hx).trans
              (mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg)
          have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hconv_aesm' hpt_ae p
          have hM_eq : ENNReal.ofReal M = ⨆ y : X, μ (ballFn y) := ENNReal.ofReal_toReal hsup_ntop
          have h2 : eLpNorm (avgOp (fun y ↦ |g y|)) p μ ≤
              ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
            calc
              eLpNorm (avgOp (fun y ↦ |g y|)) p μ
                ≤ ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm (fun y ↦ |g y|) p μ :=
                    havg_le (fun y ↦ |g y|) hp hptop
              _ = ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
                    congr 1; simp_rw [← Real.norm_eq_abs]; exact eLpNorm_norm g hg_aesm
          calc
            eLpNorm (convOp g) p μ ≤ ENNReal.ofReal M * eLpNorm (avgOp (fun y ↦ |g y|)) p μ := h1
            _ ≤ (⨆ y : X, μ (ballFn y)) * (ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ) :=
              by rw [hM_eq]; gcongr
            _ = (⨆ y : X, μ (ballFn y)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ :=
              by ring
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty μ]; simp

private lemma eLpNorm_metricConv_top_le_engine {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hfull : HasFullSupport μ) (ballFn : X → Set X)
    (hpos : ∀ x ∈ μ.support, 0 < μ (ballFn x)) (convOp avgOp : (X → ℝ) → X → ℝ)
    (hconv_aesm : ∀ f : X → ℝ, AEStronglyMeasurable f μ → AEStronglyMeasurable (convOp f) μ)
    (hconv_zero_ae : ∀ f : X → ℝ, f =ᵐ[μ] 0 → convOp f = 0)
    (havg_top : ∀ f : X → ℝ, eLpNorm (avgOp f) ∞ μ ≤ eLpNorm f ∞ μ)
    (hpt : (⨆ y : X, μ (ballFn y)) < ∞ → ∀ (g : X → ℝ) (x : X), x ∈ μ.support →
      |convOp g x| ≤ (⨆ y : X, μ (ballFn y)).toReal * avgOp (fun y ↦ |g y|) x)
    (g : X → ℝ) :
    eLpNorm (convOp g) ∞ μ ≤ (⨆ y : X, μ (ballFn y)) * eLpNorm g ∞ μ := by
  by_cases hX : Nonempty X
  · rcases eq_or_ne (eLpNorm g ∞ μ) 0 with hg0 | hgne0
    · have hgae : g =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hg0
      rw [hconv_zero_ae g hgae, eLpNorm_zero]; exact zero_le
    · rcases eq_or_ne (⨆ y : X, μ (ballFn y)) ∞ with hsup_top | hsup_ntop
      · rw [hsup_top, ENNReal.top_mul hgne0]; exact le_top
      · rcases eq_or_ne (eLpNorm g ∞ μ) ∞ with hftop | hfntop
        · by_cases hsup0 : (⨆ y : X, μ (ballFn y)) = 0
          · have hμ0 : μ = 0 := by
              by_contra hμne0
              have hae : ∀ᵐ x ∂μ, x ∈ μ.support := hasFullSupport_iff_ae.mp hfull
              have hne : NeZero μ := ⟨hμne0⟩
              obtain ⟨x, hx⟩ := hae.exists
              exact (hpos x hx).ne'
                (nonpos_iff_eq_zero.mp (hsup0 ▸ le_iSup (fun y ↦ μ (ballFn y)) x))
            rw [hμ0, eLpNorm_measure_zero]; exact zero_le
          · rw [hftop, ENNReal.mul_top hsup0]; exact le_top
        · have hg_aesm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_eLpNorm_ne_top hfntop
          have hconv_aesm' : AEStronglyMeasurable (convOp g) μ := hconv_aesm g hg_aesm
          let M : ℝ := (⨆ y : X, μ (ballFn y)).toReal
          have hpt_ae : ∀ᵐ x ∂μ, ‖convOp g x‖ ≤ M * ‖avgOp (fun y ↦ |g y|) x‖ := by
            filter_upwards [hasFullSupport_iff_ae.mp hfull] with x hx
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            exact (hpt hsup_ntop.lt_top g x hx).trans
              (mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg)
          have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hconv_aesm' hpt_ae ∞
          have hM_eq : ENNReal.ofReal M = ⨆ y : X, μ (ballFn y) := ENNReal.ofReal_toReal hsup_ntop
          have h2 : eLpNorm (avgOp (fun y ↦ |g y|)) ∞ μ ≤ eLpNorm g ∞ μ := by
            calc
              eLpNorm (avgOp (fun y ↦ |g y|)) ∞ μ ≤ eLpNorm (fun y ↦ |g y|) ∞ μ :=
                  havg_top (fun y ↦ |g y|)
              _ = eLpNorm g ∞ μ := by simp_rw [← Real.norm_eq_abs]; exact eLpNorm_norm g hg_aesm
          calc
            eLpNorm (convOp g) ∞ μ ≤ ENNReal.ofReal M * eLpNorm (avgOp (fun y ↦ |g y|)) ∞ μ := h1
            _ ≤ (⨆ y : X, μ (ballFn y)) * eLpNorm g ∞ μ := by rw [hM_eq]; gcongr
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty μ]; simp

private lemma setConv_zero_of_ae_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → Set X) {f : X → ℝ} (hf : f =ᵐ[μ] 0) :
    (fun x ↦ ∫ y in B x, f y ∂μ) = 0 := by
  ext x; exact integral_eq_zero_of_ae (ae_restrict_of_ae hf)

/-- Auxiliary invariance of set-restricted integrals under almost-everywhere equality. -/
theorem setConv_congr_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → Set X) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    (fun x ↦ ∫ y in B x, f y ∂μ) = fun x ↦ ∫ y in B x, g y ∂μ := by
  ext x; exact integral_congr_ae (ae_restrict_of_ae hfg)

/-- Auxiliary constructor for $L^p$-bounded metric convolution operators. -/
noncomputable def mkMetricConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (ballFn : X → Set X)
    (hsup : (⨆ y : X, μ (ballFn y)) < ∞)
    (hmemLp : ∀ {f : X → ℝ} {p : ℝ≥0∞}, MemLp f p μ → 1 ≤ p →
      MemLp (fun x ↦ ∫ y in ballFn x, f y ∂μ) p μ)
    (heLp : ∀ (f : X → ℝ) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun x ↦ ∫ y in ballFn x, f y ∂μ) p μ ≤
        (⨆ y : X, μ (ballFn y)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ)
    (heLp_top : ∀ f : X → ℝ,
      eLpNorm (fun x ↦ ∫ y in ballFn x, f y ∂μ) ∞ μ ≤ (⨆ y : X, μ (ballFn y)) * eLpNorm f ∞ μ)
    (hcongr : ∀ {f g : X → ℝ}, f =ᵐ[μ] g →
      (fun x ↦ ∫ y in ballFn x, f y ∂μ) = fun x ↦ ∫ y in ballFn x, g y ∂μ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmemLp (Lp.memLp f) hp.out).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        have hfg' : (((hmemLp (Lp.memLp (f + g)) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∫ y in ballFn x, (f + g : Lp ℝ p μ) y ∂μ :=
          (hmemLp (Lp.memLp (f + g)) hp.out).coeFn_toLp
        have hf' : (((hmemLp (Lp.memLp f) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∫ y in ballFn x, f y ∂μ := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        have hg' : (((hmemLp (Lp.memLp g) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∫ y in ballFn x, g y ∂μ := (hmemLp (Lp.memLp g) hp.out).coeFn_toLp
        filter_upwards [hfg', Lp.coeFn_add ((hmemLp (Lp.memLp f) hp.out).toLp _)
            ((hmemLp (Lp.memLp g) hp.out).toLp _), hf', hg'] with x hfg hadd hf hg
        rw [hfg, congrFun (hcongr (Lp.coeFn_add f g)) x, hadd, Pi.add_apply, hf, hg]
        let B : Set X := ballFn x
        have hBfin : μ B < ∞ := (le_iSup (fun y ↦ μ (ballFn y)) x).trans_lt hsup
        have _ : Fact (μ B < ∞) := ⟨hBfin⟩
        have hfB : IntegrableOn f B μ := ((Lp.memLp f).restrict B).integrable hp.out
        have hgB : IntegrableOn g B μ := ((Lp.memLp g).restrict B).integrable hp.out
        exact integral_add hfB hgB
      map_smul' := fun c f ↦ Lp.ext <| by
        have hcf' : (((hmemLp (Lp.memLp (c • f)) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∫ y in ballFn x, (c • f : Lp ℝ p μ) y ∂μ :=
          (hmemLp (Lp.memLp (c • f)) hp.out).coeFn_toLp
        have hf' : (((hmemLp (Lp.memLp f) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∫ y in ballFn x, f y ∂μ := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        filter_upwards [hcf', Lp.coeFn_smul c ((hmemLp (Lp.memLp f) hp.out).toLp _), hf']
          with x hcf hsmul hf
        rw [hcf, congrFun (hcongr (Lp.coeFn_smul c f)) x, RingHom.id_apply, hsmul,
          Pi.smul_apply, hf, smul_eq_mul, ← integral_const_mul]; rfl }
    ((⨆ y : X, μ (ballFn y)).toReal * E ^ (1 / p.toReal)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      rcases eq_or_ne p ∞ with rfl | hptop
      · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one]
        have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hsup.ne (Lp.eLpNorm_ne_top f))
          (heLp_top f)
        rwa [ENNReal.toReal_mul] at hto
      · have hto := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top hsup.ne ENNReal.ofReal_ne_top)
            (Lp.eLpNorm_ne_top f))
          (heLp f hp.out hptop)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hE.1 _)] at hto

private lemma norm_mkMetricConvCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} {ballFn : X → Set X}
    (hsup : (⨆ y : X, μ (ballFn y)) < ∞)
    {hmemLp : ∀ {f : X → ℝ} {p : ℝ≥0∞}, MemLp f p μ → 1 ≤ p →
      MemLp (fun x ↦ ∫ y in ballFn x, f y ∂μ) p μ}
    {heLp : ∀ (f : X → ℝ) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun x ↦ ∫ y in ballFn x, f y ∂μ) p μ ≤
        (⨆ y : X, μ (ballFn y)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ}
    {heLp_top : ∀ f : X → ℝ,
      eLpNorm (fun x ↦ ∫ y in ballFn x, f y ∂μ) ∞ μ ≤ (⨆ y : X, μ (ballFn y)) * eLpNorm f ∞ μ}
    (hcongr : ∀ {f g : X → ℝ}, f =ᵐ[μ] g →
      (fun x ↦ ∫ y in ballFn x, f y ∂μ) = fun x ↦ ∫ y in ballFn x, g y ∂μ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖mkMetricConvCLM hE ballFn hsup hmemLp heLp heLp_top hcongr p‖ ≤
      (⨆ y : X, μ (ballFn y)).toReal * E ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hE.1 _)) _

/-- $L^p$ bound for open-ball metric convolution ($1 \le p < \infty$): on a Borel metric space with
equal-radius Besicovitch constant $E$ and $\tau$-additive measure $\mu$,
$\|g * \mathbf{1}_{B^o(\cdot, R)}\|_{L^p(\mu)} \le
  \left(\sup_{x \in X} \mu(B^o(x, R))\right) E^{1/p} \|g\|_{L^p(\mu)}$ for all $R > 0$. -/
theorem eLpNorm_openMetricConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {R : ℝ} (hR : 0 < R) (g : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (openMetricConv μ g R) p μ ≤
      (⨆ x : X, μ (Metric.ball x R)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ :=
  eLpNorm_metricConv_le_engine hE hμ.hasFullSupport (fun x ↦ Metric.ball x R)
    (fun _ hx ↦ measure_ball_pos_of_mem_support hx hR) (fun f ↦ openMetricConv μ f R)
    (fun f ↦ openAveragingOp μ f R) (fun _ hf ↦ aestronglyMeasurable_openMetricConv hf R)
    (fun _ hf ↦ setConv_zero_of_ae_zero μ (fun x ↦ Metric.ball x R) hf)
    (fun f _ hp' hptop' ↦ eLpNorm_openAveragingOp_le hE hμ hR f hp' hptop')
    (fun hfin f _ hx ↦ openMetricConv_abs_le_iSup_mul_openAveragingOp hR hfin f hx) g hp hptop

/-- $L^\infty$ bound for open-ball metric convolution: on a Borel metric space with $\tau$-additive
measure $\mu$ and $R > 0$, $\|g * \mathbf{1}_{B^o(\cdot, R)}\|_{L^\infty(\mu)} \le
  \left(\sup_{x \in X} \mu(B^o(x, R))\right) \|g\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_openMetricConv_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : IsTauAdditive μ) {R : ℝ} (hR : 0 < R) (g : X → ℝ) :
    eLpNorm (openMetricConv μ g R) ∞ μ ≤ (⨆ x : X, μ (Metric.ball x R)) * eLpNorm g ∞ μ :=
  eLpNorm_metricConv_top_le_engine hμ.hasFullSupport (fun x ↦ Metric.ball x R)
    (fun _ hx ↦ measure_ball_pos_of_mem_support hx hR) (fun f ↦ openMetricConv μ f R)
    (fun f ↦ openAveragingOp μ f R) (fun _ hf ↦ aestronglyMeasurable_openMetricConv hf R)
    (fun _ hf ↦ setConv_zero_of_ae_zero μ (fun x ↦ Metric.ball x R) hf)
    (fun f ↦ eLpNorm_openAveragingOp_top_le μ f R)
    (fun hfin f _ hx ↦ openMetricConv_abs_le_iSup_mul_openAveragingOp hR hfin f hx) g

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `openMetricConv` whenever
$\sup_{x \in X} \mu(B^o(x, R)) < \infty$. -/
theorem memLp_openMetricConv {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.ball x R)) < ∞)
    {g : X → ℝ} {p : ℝ≥0∞} (hg : MemLp g p μ) (hp : 1 ≤ p) :
    MemLp (openMetricConv μ g R) p μ := by
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_openMetricConv_top_le hμ hR g).trans_lt
      (ENNReal.mul_lt_top hfin hg.eLpNorm_lt_top)
  · exact (eLpNorm_openMetricConv_le hE hμ hR g hp hptop).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top) hg.eLpNorm_lt_top)

/-- Continuous linear open-ball metric convolution operator
$C_{R, \mu} : L^p(\mu) \to L^p(\mu)$ ($1 \le p \le \infty$) when
$\sup_{x \in X} \mu(B^o(x, R)) < \infty$. -/
noncomputable def openMetricConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.ball x R)) < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  mkMetricConvCLM hE (fun x ↦ Metric.ball x R) hfin
    (fun hg hp ↦ memLp_openMetricConv hE hμ hR hfin hg hp)
    (fun f _ hp hptop ↦ eLpNorm_openMetricConv_le hE hμ hR f hp hptop)
    (fun f ↦ eLpNorm_openMetricConv_top_le hμ hR f)
    (fun hfg ↦ setConv_congr_ae μ (fun x ↦ Metric.ball x R) hfg) p

/-- Almost-everywhere evaluation of `openMetricConvCLM` agrees with `openMetricConv`. -/
theorem openMetricConvCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.ball x R)) < ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (openMetricConvCLM hE hμ hR hfin p f : X → ℝ) =ᵐ[μ] openMetricConv μ f R := by
  have hmem := memLp_openMetricConv hE hμ hR hfin (Lp.memLp f) hp.out
  exact hmem.coeFn_toLp

/-- Operator-norm bound $\|C_{R, \mu}\|_{L^p \to L^p} \le \left(\sup_x \mu(B^o(x, R))\right)
E^{1/p}$ for `openMetricConvCLM`. -/
theorem norm_openMetricConvCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.ball x R)) < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖openMetricConvCLM hE hμ hR hfin p‖ ≤
      (⨆ x : X, μ (Metric.ball x R)).toReal * E ^ (1 / p.toReal) :=
  norm_mkMetricConvCLM_le hE hfin (fun hfg ↦ setConv_congr_ae μ (fun x ↦ Metric.ball x R) hfg) p

/-- $L^p$ bound for closed-ball metric convolution ($1 \le p < \infty$): on a metric measure space
with equal-radius Besicovitch constant $E$, $\|g * \mathbf{1}_{B^{cl}(\cdot, R)}\|_{L^p(\mu)} \le
  \left(\sup_{x \in X} \mu(B^{cl}(x, R))\right) E^{1/p} \|g\|_{L^p(\mu)}$ for all $R > 0$. -/
theorem eLpNorm_closedMetricConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {R : ℝ} (hR : 0 < R) (g : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (closedMetricConv μ g R) p μ ≤
      (⨆ x : X, μ (Metric.closedBall x R)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ :=
  eLpNorm_metricConv_le_engine hE hμ.hasFullSupport (fun x ↦ Metric.closedBall x R)
    (fun _ hx ↦ measure_closedBall_pos_of_mem_support hx hR) (fun f ↦ closedMetricConv μ f R)
    (fun f ↦ closedAveragingOp μ f R) (fun _ hf ↦ aestronglyMeasurable_closedMetricConv hμ hf R)
    (fun _ hf ↦ setConv_zero_of_ae_zero μ (fun x ↦ Metric.closedBall x R) hf)
    (fun f _ hp' hptop' ↦ eLpNorm_closedAveragingOp_le hμ hE hR f hp' hptop')
    (fun hfin f _ hx ↦ closedMetricConv_abs_le_iSup_mul_closedAveragingOp hR hfin f hx) g hp hptop

/-- $L^\infty$ bound for closed-ball metric convolution: on any metric measure space $(X, d, \mu)$
and $R > 0$, $\|g * \mathbf{1}_{B^{cl}(\cdot, R)}\|_{L^\infty(\mu)} \le
  \left(\sup_{x \in X} \mu(B^{cl}(x, R))\right) \|g\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_closedMetricConv_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {R : ℝ} (hR : 0 < R) (g : X → ℝ) :
    eLpNorm (closedMetricConv μ g R) ∞ μ ≤
      (⨆ x : X, μ (Metric.closedBall x R)) * eLpNorm g ∞ μ :=
  eLpNorm_metricConv_top_le_engine hμ.hasFullSupport (fun x ↦ Metric.closedBall x R)
    (fun _ hx ↦ measure_closedBall_pos_of_mem_support hx hR) (fun f ↦ closedMetricConv μ f R)
    (fun f ↦ closedAveragingOp μ f R) (fun _ hf ↦ aestronglyMeasurable_closedMetricConv hμ hf R)
    (fun _ hf ↦ setConv_zero_of_ae_zero μ (fun x ↦ Metric.closedBall x R) hf)
    (fun f ↦ eLpNorm_closedAveragingOp_top_le hμ f R)
    (fun hfin f _ hx ↦ closedMetricConv_abs_le_iSup_mul_closedAveragingOp hR hfin f hx) g

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `closedMetricConv` whenever
$\sup_{x \in X} \mu(B^{cl}(x, R)) < \infty$. -/
theorem memLp_closedMetricConv {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.closedBall x R)) < ∞)
    {g : X → ℝ} {p : ℝ≥0∞} (hg : MemLp g p μ) (hp : 1 ≤ p) :
    MemLp (closedMetricConv μ g R) p μ := by
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_closedMetricConv_top_le hμ hR g).trans_lt
      (ENNReal.mul_lt_top hfin hg.eLpNorm_lt_top)
  · exact (eLpNorm_closedMetricConv_le hμ hE hR g hp hptop).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top) hg.eLpNorm_lt_top)

/-- Continuous linear closed-ball metric convolution operator
$C_{R, \mu} : L^p(\mu) \to L^p(\mu)$ ($1 \le p \le \infty$) when
$\sup_{x \in X} \mu(B^{cl}(x, R)) < \infty$. -/
noncomputable def closedMetricConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.closedBall x R)) < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  mkMetricConvCLM hE (fun x ↦ Metric.closedBall x R) hfin
    (fun hg hp ↦ memLp_closedMetricConv hμ hE hR hfin hg hp)
    (fun f _ hp hptop ↦ eLpNorm_closedMetricConv_le hμ hE hR f hp hptop)
    (fun f ↦ eLpNorm_closedMetricConv_top_le hμ hR f)
    (fun hfg ↦ setConv_congr_ae μ (fun x ↦ Metric.closedBall x R) hfg) p

/-- Almost-everywhere evaluation of `closedMetricConvCLM` agrees with `closedMetricConv`. -/
theorem closedMetricConvCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.closedBall x R)) < ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (closedMetricConvCLM hμ hE hR hfin p f : X → ℝ) =ᵐ[μ] closedMetricConv μ f R := by
  have hmem := memLp_closedMetricConv hμ hE hR hfin (Lp.memLp f) hp.out
  exact hmem.coeFn_toLp

/-- Operator-norm bound $\|C_{R, \mu}\|_{L^p \to L^p} \le \left(\sup_x \mu(B^{cl}(x, R))\right)
E^{1/p}$ for `closedMetricConvCLM`. -/
theorem norm_closedMetricConvCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {R : ℝ} (hR : 0 < R) (hfin : (⨆ x : X, μ (Metric.closedBall x R)) < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖closedMetricConvCLM hμ hE hR hfin p‖ ≤
      (⨆ x : X, μ (Metric.closedBall x R)).toReal * E ^ (1 / p.toReal) :=
  norm_mkMetricConvCLM_le hE hfin
    (fun hfg ↦ setConv_congr_ae μ (fun x ↦ Metric.closedBall x R) hfg) p

end Papers.arxiv_2403_10437

