/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# $j$-th Nearest Sample Transition Kernel on Metric Spaces

Constructs the discrete-time Markov transition kernel `nearestKernel θ j k` associated with a
probability distribution `θ : MeasureTheory.ProbabilityMeasure S` and integers `1 ≤ j ≤ k`: from
state `s : S`, `k` independent samples `y : Fin k → S` are drawn from `θ`, and the chain jumps to
the `j`-th closest sample to `s`, breaking distance ties uniformly at random.

## Main declarations

* `Papers.arxiv_2403_18153.closerCount`, `Papers.arxiv_2403_18153.tieCount`,
  `Papers.arxiv_2403_18153.tieGroup`: strictly closer sample counts, tie multiplicities, and the
  finite set of indices tied at rank `j` (`1 ≤ j ≤ k`).
* `Papers.arxiv_2403_18153.tieGroup_nonempty`,
  `Papers.arxiv_2403_18153.tieGroup_eq_filter_dist`,
  `Papers.arxiv_2403_18153.tieGroup_eq_singleton_of_pairwise_ne`: nonemptiness and exact
  distance-level structure of `tieGroup`.
* `Papers.arxiv_2403_18153.nearestStepKernel`: deterministic-plus-uniform tie-breaking Markov
  kernel on `S × (Fin k → S)` selecting a uniform element of `tieGroup`.
* `Papers.arxiv_2403_18153.nearestKernel`: the Markov transition kernel $K^{\theta, j, k}$ on `S`.
* `Papers.arxiv_2403_18153.instIsMarkovKernelNearestKernel`,
  `Papers.arxiv_2403_18153.nearestKernel_apply`,
  `Papers.arxiv_2403_18153.pow_apply_le_nearestKernel`,
  `Papers.arxiv_2403_18153.sum_nearestKernel_eq_mul`,
  `Papers.arxiv_2403_18153.nearestKernel_le_mul`,
  `Papers.arxiv_2403_18153.nearestKernel_dirac`: Markov property, explicit integral formula, lower
  and upper absolute-continuity bounds $\theta(A)^k \le K^{\theta, j, k}(s, A) \le k \theta(A)$,
  and exact sum identity over $j$.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 1
  (lines 97–108) and Section 2 (`\label{sec:2}`, eq. `\label{tkA}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_18153

section RankAndTies

variable {S : Type*} [PseudoMetricSpace S] {k : ℕ}

/-- Number of sample indices `m : Fin k` strictly closer to `s` than `y i`. -/
def closerCount (s : S) (y : Fin k → S) (i : Fin k) : ℕ :=
  #{m : Fin k | dist s (y m) < dist s (y i)}

/-- Definitional unfolding of `closerCount`. -/
theorem closerCount_def (s : S) (y : Fin k → S) (i : Fin k) :
    closerCount s y i = #{m : Fin k | dist s (y m) < dist s (y i)} := rfl

/-- Number of sample indices `m : Fin k` at the exact same distance from `s` as `y i`. -/
def tieCount (s : S) (y : Fin k → S) (i : Fin k) : ℕ :=
  #{m : Fin k | dist s (y m) = dist s (y i)}

/-- Definitional unfolding of `tieCount`. -/
theorem tieCount_def (s : S) (y : Fin k → S) (i : Fin k) :
    tieCount s y i = #{m : Fin k | dist s (y m) = dist s (y i)} := rfl

/-- `tieCount s y i` is at least `1`, since `i` itself has the same distance as `y i`. -/
@[simp]
theorem tieCount_pos (s : S) (y : Fin k → S) (i : Fin k) : 0 < tieCount s y i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Every `i : Fin k` satisfies `closerCount s y i + tieCount s y i ≤ k`. -/
theorem closerCount_add_tieCount_le (s : S) (y : Fin k → S) (i : Fin k) :
    closerCount s y i + tieCount s y i ≤ k := by
  have hdisj : Disjoint
      (Finset.univ.filter fun m : Fin k => dist s (y m) < dist s (y i))
      (Finset.univ.filter fun m : Fin k => dist s (y m) = dist s (y i)) := by
    rw [Finset.disjoint_filter]
    intro m _ hm1 hm2
    exact hm1.ne hm2
  rw [closerCount, tieCount, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- The set of sample indices `i : Fin k` tied at 1-indexed distance rank `j` from `s`, i.e.,
`closerCount s y i < j ≤ closerCount s y i + tieCount s y i`. -/
def tieGroup (s : S) (y : Fin k → S) (j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k =>
    closerCount s y i < j ∧ j ≤ closerCount s y i + tieCount s y i

/-- Definitional unfolding of `tieGroup`. -/
theorem tieGroup_def (s : S) (y : Fin k → S) (j : ℕ) :
    tieGroup s y j = Finset.univ.filter fun i : Fin k =>
      closerCount s y i < j ∧ j ≤ closerCount s y i + tieCount s y i := rfl

/-- Membership characterization for `tieGroup`. -/
@[simp, grind =]
theorem mem_tieGroup {s : S} {y : Fin k → S} {j : ℕ} {i : Fin k} :
    i ∈ tieGroup s y j ↔
      closerCount s y i < j ∧ j ≤ closerCount s y i + tieCount s y i := by
  simp [tieGroup]

/-- Two indices in `tieGroup s y j` are equidistant from `s`. -/
theorem dist_eq_of_mem_tieGroup {s : S} {y : Fin k → S} {j : ℕ} {i₁ i₂ : Fin k}
    (h₁ : i₁ ∈ tieGroup s y j) (h₂ : i₂ ∈ tieGroup s y j) :
    dist s (y i₁) = dist s (y i₂) := by
  rw [mem_tieGroup] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : closerCount s y i₁ + tieCount s y i₁ ≤ closerCount s y i₂ := by
      have hdisj : Disjoint
          (Finset.univ.filter fun m : Fin k => dist s (y m) < dist s (y i₁))
          (Finset.univ.filter fun m : Fin k => dist s (y m) = dist s (y i₁)) := by
        rw [Finset.disjoint_filter]; intro m _ hm1 hm2; exact hm1.ne hm2
      rw [closerCount, tieCount, closerCount, ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun m hm => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rcases hm with hm | hm
      · exact hm.trans hlt
      · exact hm.symm ▸ hlt
    omega
  · have hle : closerCount s y i₂ + tieCount s y i₂ ≤ closerCount s y i₁ := by
      have hdisj : Disjoint
          (Finset.univ.filter fun m : Fin k => dist s (y m) < dist s (y i₂))
          (Finset.univ.filter fun m : Fin k => dist s (y m) = dist s (y i₂)) := by
        rw [Finset.disjoint_filter]; intro m _ hm1 hm2; exact hm1.ne hm2
      rw [closerCount, tieCount, closerCount, ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun m hm => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rcases hm with hm | hm
      · exact hm.trans hlt
      · exact hm.symm ▸ hlt
    omega

/-- Any element `i₀ ∈ tieGroup s y j` determines the whole tie group as its equal-distance fiber.
-/
theorem tieGroup_eq_filter_dist {s : S} {y : Fin k → S} {j : ℕ} {i₀ : Fin k}
    (hi₀ : i₀ ∈ tieGroup s y j) :
    tieGroup s y j = Finset.univ.filter (fun i : Fin k => dist s (y i) = dist s (y i₀)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi => dist_eq_of_mem_tieGroup hi hi₀, fun hdist => ?_⟩
  rw [mem_tieGroup] at hi₀ ⊢
  have hc : closerCount s y i = closerCount s y i₀ := by simp [closerCount, hdist]
  have ht : tieCount s y i = tieCount s y i₀ := by simp [tieCount, hdist]
  rwa [hc, ht]

/-- Whenever `i₀ ∈ tieGroup s y j`, the cardinality of `tieGroup s y j` equals `tieCount s y i₀`.
-/
theorem card_tieGroup_eq_tieCount {s : S} {y : Fin k → S} {j : ℕ} {i₀ : Fin k}
    (hi₀ : i₀ ∈ tieGroup s y j) : (tieGroup s y j).card = tieCount s y i₀ := by
  rw [tieGroup_eq_filter_dist hi₀, tieCount]

private lemma exists_mem_tieGroup_aux (s : S) (y : Fin k → S) :
    ∀ (U : Finset (Fin k)) (j : ℕ), 1 ≤ j → j ≤ U.card →
      ∃ i ∈ U, #{m ∈ U | dist s (y m) < dist s (y i)} < j ∧
        j ≤ #{m ∈ U | dist s (y m) < dist s (y i)} + #{m ∈ U | dist s (y m) = dist s (y i)} := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro j hj1 hjU
    have hUne : U.Nonempty := Finset.card_pos.mp (hj1.trans hjU)
    obtain ⟨i₀, hi₀U, hi₀min⟩ := Finset.exists_min_image U (fun m => dist s (y m)) hUne
    let E := U.filter (fun m => dist s (y m) = dist s (y i₀))
    let R := U.filter (fun m => dist s (y i₀) < dist s (y m))
    have hzero : #{m ∈ U | dist s (y m) < dist s (y i₀)} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm
      exact not_lt.mpr (hi₀min m hm)
    by_cases hjE : j ≤ E.card
    · refine ⟨i₀, hi₀U, ?_, ?_⟩
      · rw [hzero]; exact hj1
      · rw [hzero, zero_add]; exact hjE
    · have hlt_E : E.card < j := not_le.mp hjE
      have hER_disj : Disjoint E R := by
        rw [Finset.disjoint_filter]
        intro m _ hm1 hm2
        exact hm2.ne' hm1
      have hER_union : E ∪ R = U := by
        ext m
        simp only [E, R, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
        · intro hm
          rcases eq_or_lt_of_le (hi₀min m hm) with heq | hlt
          · exact Or.inl ⟨hm, heq.symm⟩
          · exact Or.inr ⟨hm, hlt⟩
      have hcardU : E.card + R.card = U.card := by
        rw [← Finset.card_union_of_disjoint hER_disj, hER_union]
      have hRssub : R ⊂ U := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨i₀, hi₀U, ?_⟩
        simp
      obtain ⟨i, hiR, hi1, hi2⟩ := ih R hRssub (j - E.card) (by omega) (by omega)
      have hiU : i ∈ U := (Finset.filter_subset _ _) hiR
      have hlt_dist : dist s (y i₀) < dist s (y i) := (Finset.mem_filter.mp hiR).2
      have hlt_split :
          (U.filter fun m => dist s (y m) < dist s (y i)) =
            E ∪ (R.filter fun m => dist s (y m) < dist s (y i)) := by
        ext m
        simp only [E, R, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hmU, hm⟩
          rcases eq_or_lt_of_le (hi₀min m hmU) with heq | hlt
          · exact Or.inl ⟨hmU, heq.symm⟩
          · exact Or.inr ⟨⟨hmU, hlt⟩, hm⟩
        · rintro (⟨hmU, heq⟩ | ⟨⟨hmU, _⟩, hm⟩)
          · exact ⟨hmU, heq.symm ▸ hlt_dist⟩
          · exact ⟨hmU, hm⟩
      have hdisj_ERlt : Disjoint E (R.filter fun m => dist s (y m) < dist s (y i)) := by
        refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
        have hm1' : dist s (y m) = dist s (y i₀) := (Finset.mem_filter.mp hm1).2
        have hm2' : dist s (y i₀) < dist s (y m) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).2
        exact hm2'.ne' hm1'
      have heq_split :
          (U.filter fun m => dist s (y m) = dist s (y i)) =
            R.filter fun m => dist s (y m) = dist s (y i) := by
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hmU, hm⟩ => ⟨Finset.mem_filter.mpr ⟨hmU, hm.symm ▸ hlt_dist⟩, hm⟩,
          fun ⟨hmR, hm⟩ => ⟨(Finset.mem_filter.mp hmR).1, hm⟩⟩
      have hcard_lt : #{m ∈ U | dist s (y m) < dist s (y i)} =
          E.card + #{m ∈ R | dist s (y m) < dist s (y i)} := by
        rw [hlt_split, Finset.card_union_of_disjoint hdisj_ERlt]
      have hcard_eq : #{m ∈ U | dist s (y m) = dist s (y i)} =
          #{m ∈ R | dist s (y m) = dist s (y i)} := by
        rw [heq_split]
      refine ⟨i, hiU, ?_, ?_⟩ <;> omega

/-- For `1 ≤ j ≤ k`, `tieGroup s y j` is nonempty. -/
theorem tieGroup_nonempty (s : S) (y : Fin k → S) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (tieGroup s y j).Nonempty := by
  obtain ⟨i, _, hi1, hi2⟩ :=
    exists_mem_tieGroup_aux s y Finset.univ j hj1 (by simpa using hjk)
  exact ⟨i, mem_tieGroup.mpr ⟨hi1, hi2⟩⟩

/-- When all sampled points have distinct distances from `s`, `tieGroup s y j` is a singleton. -/
theorem tieGroup_eq_singleton_of_pairwise_ne {s : S} {y : Fin k → S} {j : ℕ}
    (hdist : Pairwise fun a b : Fin k => dist s (y a) ≠ dist s (y b))
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∃! i₀ : Fin k, tieGroup s y j = {i₀} := by
  obtain ⟨i₀, hi₀⟩ := tieGroup_nonempty s y hj1 hjk
  refine ⟨i₀, ?_, ?_⟩
  · ext i
    simp only [Finset.mem_singleton]
    refine ⟨fun hi => ?_, fun h => h ▸ hi₀⟩
    by_contra hne
    exact hdist hne (dist_eq_of_mem_tieGroup hi hi₀)
  · intro i₁ hi₁
    have : i₁ ∈ tieGroup s y j := by rw [hi₁]; exact Finset.mem_singleton_self i₁
    by_contra hne
    exact hdist hne (dist_eq_of_mem_tieGroup this hi₀)

/-- Summing the normalized indicator weights over `j ∈ Icc 1 k` recovers the total indicator count
`∑ i, A.indicator 1 (y i)`. -/
theorem sum_Icc_tieGroup_indicator (s : S) (y : Fin k → S) (A : Set S) :
    ∑ j ∈ Finset.Icc 1 k,
        ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i) =
      ∑ i : Fin k, A.indicator 1 (y i) := by
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i) =
        ∑ i : Fin k,
          if i ∈ tieGroup s y j then ((tieCount s y i : ℝ≥0∞))⁻¹ * A.indicator 1 (y i) else 0 := by
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin k => i ∈ tieGroup s y j) = tieGroup s y j := by
      ext i; simp
    rw [hf]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [card_tieGroup_eq_tieCount hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilter :
      (Finset.Icc 1 k).filter (fun j => i ∈ tieGroup s y j) =
        Finset.Icc (closerCount s y i + 1) (closerCount s y i + tieCount s y i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_tieGroup]
    have hsum := closerCount_add_tieCount_le s y i
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc,
    show closerCount s y i + tieCount s y i + 1 - (closerCount s y i + 1) = tieCount s y i by
      omega,
    nsmul_eq_mul, ← mul_assoc]
  have hpos : (tieCount s y i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (tieCount_pos s y i).ne'
  rw [ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _), one_mul]

end RankAndTies

section KernelConstruction

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.sum_insert has, ih]

private lemma measurable_closerCount (k : ℕ) (i : Fin k) :
    Measurable fun p : S × (Fin k → S) => closerCount p.1 p.2 i := by
  simp only [closerCount_def, Finset.card_filter]
  refine Finset.measurable_sum Finset.univ fun m _ => ?_
  have hm_lt : MeasurableSet {p : S × (Fin k → S) | dist p.1 (p.2 m) < dist p.1 (p.2 i)} := by
    have h1 : Continuous fun p : S × (Fin k → S) => dist p.1 (p.2 m) :=
      continuous_fst.dist ((continuous_apply m).comp continuous_snd)
    have h2 : Continuous fun p : S × (Fin k → S) => dist p.1 (p.2 i) :=
      continuous_fst.dist ((continuous_apply i).comp continuous_snd)
    exact (isOpen_lt h1 h2).measurableSet
  exact measurable_const.ite hm_lt measurable_const

private lemma measurable_tieCount (k : ℕ) (i : Fin k) :
    Measurable fun p : S × (Fin k → S) => tieCount p.1 p.2 i := by
  simp only [tieCount_def, Finset.card_filter]
  refine Finset.measurable_sum Finset.univ fun m _ => ?_
  have hm_eq : MeasurableSet {p : S × (Fin k → S) | dist p.1 (p.2 m) = dist p.1 (p.2 i)} := by
    have h1 : Continuous fun p : S × (Fin k → S) => dist p.1 (p.2 m) :=
      continuous_fst.dist ((continuous_apply m).comp continuous_snd)
    have h2 : Continuous fun p : S × (Fin k → S) => dist p.1 (p.2 i) :=
      continuous_fst.dist ((continuous_apply i).comp continuous_snd)
    exact (isClosed_eq h1 h2).measurableSet
  exact measurable_const.ite hm_eq measurable_const

private lemma measurableSet_mem_tieGroup (j k : ℕ) (i : Fin k) :
    MeasurableSet {p : S × (Fin k → S) | i ∈ tieGroup p.1 p.2 j} := by
  simp only [mem_tieGroup]
  have h1 : Measurable fun p : S × (Fin k → S) => closerCount p.1 p.2 i :=
    measurable_closerCount k i
  have h2 : Measurable fun p : S × (Fin k → S) => closerCount p.1 p.2 i + tieCount p.1 p.2 i :=
    h1.add (measurable_tieCount k i)
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_le measurable_const h2)

private lemma measurable_card_tieGroup (j k : ℕ) :
    Measurable fun p : S × (Fin k → S) => (tieGroup p.1 p.2 j).card := by
  have heq : (fun p : S × (Fin k → S) => (tieGroup p.1 p.2 j).card) =
      fun p => ∑ i : Fin k, if i ∈ tieGroup p.1 p.2 j then 1 else 0 := by
    ext p
    rw [tieGroup_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.ite (measurableSet_mem_tieGroup j k i) measurable_const

/-- The one-step tie-breaking distribution given the current state `s : S` and `k` drawn samples
`y : Fin k → S`: uniform on `tieGroup s y j` when `1 ≤ j ≤ k`, and `δ_s` outside that range. -/
def nearestStepKernel (j k : ℕ) : Kernel (S × (Fin k → S)) S where
  toFun p :=
    if 1 ≤ j ∧ j ≤ k then
      ((tieGroup p.1 p.2 j).card : ℝ≥0∞)⁻¹ • ∑ i ∈ tieGroup p.1 p.2 j, Measure.dirac (p.2 i)
    else
      Measure.dirac p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    by_cases hjk : 1 ≤ j ∧ j ≤ k
    · have heq : (fun p : S × (Fin k → S) =>
          (if 1 ≤ j ∧ j ≤ k then
            ((tieGroup p.1 p.2 j).card : ℝ≥0∞)⁻¹ •
              ∑ i ∈ tieGroup p.1 p.2 j, Measure.dirac (p.2 i)
          else Measure.dirac p.1) A) =
          fun p : S × (Fin k → S) =>
            ((tieGroup p.1 p.2 j).card : ℝ≥0∞)⁻¹ *
              ∑ i : Fin k,
                if i ∈ tieGroup p.1 p.2 j then A.indicator 1 (p.2 i) else 0 := by
        funext p
        simp only [hjk, and_self, ↓reduceIte, smul_apply, smul_eq_mul,
          measure_finset_sum_apply, Measure.dirac_apply' _ hA]
        rw [← Finset.sum_filter]
        congr 2
        ext i
        simp
      rw [heq]
      refine Measurable.mul ?_ ?_
      · exact (measurable_from_top.comp (measurable_card_tieGroup j k)).inv
      · refine Finset.measurable_sum Finset.univ fun i _ => ?_
        have hAi : Measurable fun p : S × (Fin k → S) => A.indicator (1 : S → ℝ≥0∞) (p.2 i) :=
          (measurable_const.indicator hA).comp ((measurable_pi_apply i).comp measurable_snd)
        exact hAi.ite (measurableSet_mem_tieGroup j k i) measurable_const
    · simp only [hjk, ↓reduceIte]
      have h1 : Measurable fun p : S × (Fin k → S) => Measure.dirac p.1 A := by
        simp_rw [Measure.dirac_apply' _ hA]
        exact (measurable_const.indicator hA).comp measurable_fst
      exact h1

/-- Definitional unfolding of `nearestStepKernel`. -/
theorem nearestStepKernel_apply (j k : ℕ) (p : S × (Fin k → S)) :
    nearestStepKernel (S := S) j k p =
      if 1 ≤ j ∧ j ≤ k then
        ((tieGroup p.1 p.2 j).card : ℝ≥0∞)⁻¹ • ∑ i ∈ tieGroup p.1 p.2 j, Measure.dirac (p.2 i)
      else
        Measure.dirac p.1 := rfl

/-- Evaluation of `nearestStepKernel` on a measurable set `A` for `1 ≤ j ≤ k`. -/
theorem nearestStepKernel_apply_measurable {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (s : S) (y : Fin k → S) {A : Set S} (hA : MeasurableSet A) :
    nearestStepKernel (S := S) j k (s, y) A =
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i) := by
  simp [nearestStepKernel_apply, hj1, hjk, smul_apply, Measure.dirac_apply' _ hA]

/-- `nearestStepKernel (S := S) j k` is a Markov kernel for every `j` and `k`. -/
instance instIsMarkovKernelNearestStepKernel (j k : ℕ) :
    IsMarkovKernel (nearestStepKernel (S := S) j k) where
  isProbabilityMeasure p := by
    rw [nearestStepKernel_apply]
    split_ifs with hjk
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, measure_finset_sum_apply]
      simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpos : ((tieGroup p.1 p.2 j).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (tieGroup_nonempty p.1 p.2 hjk.1 hjk.2).card_pos.ne'
      exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)
    · exact Measure.dirac.isProbabilityMeasure

/-- The $j$-th nearest neighbor Markov transition kernel $K^{\theta, j, k}$ on `S`: from state
`s`, sample `k` i.i.d. points from `θ` and jump to the `j`-th closest to `s`, breaking ties
uniformly at random. -/
def nearestKernel (θ : ProbabilityMeasure S) (j k : ℕ) : Kernel S S :=
  (nearestStepKernel (S := S) j k) ∘ₖ
    ((Kernel.id : Kernel S S) ×ₖ Kernel.const S (Measure.pi fun _ : Fin k => (θ : Measure S)))

/-- Definitional unfolding of `nearestKernel`. -/
theorem nearestKernel_def (θ : ProbabilityMeasure S) (j k : ℕ) :
    nearestKernel θ j k =
      (nearestStepKernel (S := S) j k) ∘ₖ
        ((Kernel.id : Kernel S S) ×ₖ
          Kernel.const S (Measure.pi fun _ : Fin k => (θ : Measure S))) := rfl

/-- `nearestKernel θ j k` is a Markov kernel on `S`. -/
instance instIsMarkovKernelNearestKernel (θ : ProbabilityMeasure S) (j k : ℕ) :
    IsMarkovKernel (nearestKernel θ j k) := by
  rw [nearestKernel_def]
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin k => (θ : Measure S)) := inferInstance
  have : IsMarkovKernel
      ((Kernel.id : Kernel S S) ×ₖ
        Kernel.const S (Measure.pi fun _ : Fin k => (θ : Measure S))) := inferInstance
  infer_instance

private lemma integrable_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, Integrable f (μ i)) :
    Integrable f (∑ i ∈ t, μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ t, μ i) = ∑ i ∈ t, ∫ x, f x ∂(μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, integral_add_measure]
    · rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    · exact hf a (Finset.mem_insert_self a s)
    · exact integrable_finset_sum_measure s μ f fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- Integral representation of `nearestKernel θ j k s A` against the `k`-fold product measure
$\theta^{\otimes k}$. -/
theorem nearestKernel_apply (θ : ProbabilityMeasure S) (j k : ℕ) (s : S)
    {A : Set S} (hA : MeasurableSet A) :
    nearestKernel θ j k s A =
      ∫⁻ y : Fin k → S, nearestStepKernel (S := S) j k (s, y) A
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
  rw [nearestKernel_def, Kernel.comp_apply' _ _ _ hA, Kernel.lintegral_prod]
  · simp only [Kernel.id_apply, Kernel.const_apply]
    have hm : Measurable fun b : S =>
        ∫⁻ c : Fin k → S, nearestStepKernel (S := S) j k (b, c) A
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) :=
      ((nearestStepKernel (S := S) j k).measurable_coe hA).lintegral_prod_right'
    rw [lintegral_dirac' _ hm]
  · exact (nearestStepKernel (S := S) j k).measurable_coe hA

/-- Explicit `tieGroup` integral formula for `nearestKernel θ j k s A` when `1 ≤ j ≤ k`. -/
theorem nearestKernel_apply_of_le {θ : ProbabilityMeasure S} {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (s : S) {A : Set S} (hA : MeasurableSet A) :
    nearestKernel θ j k s A =
      ∫⁻ y : Fin k → S,
        ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
  rw [nearestKernel_apply θ j k s hA]
  refine lintegral_congr fun y => ?_
  exact nearestStepKernel_apply_measurable hj1 hjk s y hA

/-- Integral of any measurable `f : S → ℝ≥0∞` against `nearestKernel θ j k s`. -/
theorem lintegral_nearestKernel (θ : ProbabilityMeasure S) (j k : ℕ) (s : S)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂nearestKernel θ j k s =
      ∫⁻ y : Fin k → S, ∫⁻ x, f x ∂nearestStepKernel (S := S) j k (s, y)
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
  rw [nearestKernel_def, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_prod]
  · simp only [Kernel.id_apply, Kernel.const_apply]
    have hm : Measurable fun b : S =>
        ∫⁻ c : Fin k → S, ∫⁻ x, f x ∂nearestStepKernel (S := S) j k (b, c)
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) :=
      (hf.lintegral_kernel).lintegral_prod_right'
    rw [lintegral_dirac' _ hm]
  · exact hf.lintegral_kernel

/-- Bochner integral of any bounded continuous function `f : S →ᵇ ℝ` against
`nearestKernel θ j k s`. -/
theorem integral_nearestKernel {θ : ProbabilityMeasure S} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (s : S) (f : BoundedContinuousFunction S ℝ) :
    ∫ x, f x ∂nearestKernel θ j k s =
      ∫ y : Fin k → S,
        ((tieGroup s y j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup s y j, f (y i)
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
  have hpi : IsMarkovKernel
      ((Kernel.id : Kernel S S) ×ₖ
        Kernel.const S (Measure.pi fun _ : Fin k => (θ : Measure S))) := inferInstance
  have hf_int : Integrable f (nearestKernel θ j k s) := f.integrable _
  rw [nearestKernel_def, Kernel.integral_comp (by simpa [← nearestKernel_def] using hf_int),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hsm : StronglyMeasurable fun p : S × (Fin k → S) =>
      ∫ y, f y ∂nearestStepKernel (S := S) j k p :=
    f.continuous.stronglyMeasurable.integral_kernel
  have hf_prod_int : Integrable
      (fun p : S × (Fin k → S) => ∫ y, f y ∂nearestStepKernel (S := S) j k p)
      ((Measure.dirac s).prod (Measure.pi fun _ : Fin k => (θ : Measure S))) := by
    refine Integrable.of_bound hsm.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun p => ?_)
    calc
      ‖∫ y, f y ∂nearestStepKernel (S := S) j k p‖
        ≤ ∫ y, ‖f y‖ ∂nearestStepKernel (S := S) j k p := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖f‖ ∂nearestStepKernel (S := S) j k p :=
          integral_mono (f.integrable _).norm (integrable_const _) fun y => f.norm_coe_le_norm y
      _ = ‖f‖ := by simp
  have hsm_outer : StronglyMeasurable fun b : S =>
      ∫ c : Fin k → S, ∫ y, f y ∂nearestStepKernel (S := S) j k (b, c)
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) :=
    hsm.integral_prod_right
  rw [MeasureTheory.integral_prod _ hf_prod_int, integral_dirac' _ s hsm_outer]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [nearestStepKernel_apply]
  simp only [hj1, hjk, and_self, ↓reduceIte]
  rw [integral_smul_measure, integral_finset_sum_measure _ _ _ (fun i _ => f.integrable _)]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Lower bound $\theta(A)^k \le K^{\theta, j, k}(s, A)$ (`\label{tkA}` kernel-level bound). -/
theorem pow_apply_le_nearestKernel {θ : ProbabilityMeasure S} {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (s : S) {A : Set S} (hA : MeasurableSet A) :
    (θ : Measure S) A ^ k ≤ nearestKernel θ j k s A := by
  rw [nearestKernel_apply_of_le hj1 hjk s hA]
  let E : Set (Fin k → S) := Set.pi univ (fun _ => A)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => hA
  have hpi : (Measure.pi fun _ : Fin k => (θ : Measure S)) E = (θ : Measure S) A ^ k := by
    simp [E, Measure.pi_pi]
  calc
    (θ : Measure S) A ^ k =
        ∫⁻ _ in E, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
      rw [setLIntegral_one, hpi]
    _ ≤ ∫⁻ y in E, ((tieGroup s y j).card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := by
        refine setLIntegral_mono_ae' hE (Eventually.of_forall fun y hy => ?_)
        have hsum : ∑ i ∈ tieGroup s y j, A.indicator (1 : S → ℝ≥0∞) (y i) =
            ((tieGroup s y j).card : ℝ≥0∞) := by
          have h1 : ∀ i ∈ tieGroup s y j, A.indicator (1 : S → ℝ≥0∞) (y i) = 1 := fun i _ =>
            Set.indicator_of_mem (hy i (mem_univ i)) 1
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hpos : ((tieGroup s y j).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (tieGroup_nonempty s y hj1 hjk).card_pos.ne'
        rw [hsum, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)]
    _ ≤ ∫⁻ y : Fin k → S, ((tieGroup s y j).card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) :=
        setLIntegral_le_lintegral _ _

/-- Summing $K^{\theta, j, k}(s, A)$ over `1 ≤ j ≤ k` yields $k \cdot \theta(A)$ identically. -/
theorem sum_nearestKernel_eq_mul (θ : ProbabilityMeasure S) (k : ℕ) (s : S)
    {A : Set S} (hA : MeasurableSet A) :
    ∑ j ∈ Finset.Icc 1 k, nearestKernel θ j k s A = (k : ℝ≥0∞) * (θ : Measure S) A := by
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      nearestKernel θ j k s A =
        ∫⁻ y : Fin k → S,
          ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) := fun j hj =>
    nearestKernel_apply_of_le (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 s hA
  rw [Finset.sum_congr rfl hterm]
  have hmeas : ∀ j ∈ Finset.Icc 1 k,
      Measurable (fun y : Fin k → S =>
        ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hmeq : (fun y : Fin k → S =>
        ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)) =
        fun y => nearestStepKernel (S := S) j k (s, y) A := by
      funext y; exact (nearestStepKernel_apply_measurable hj'.1 hj'.2 s y hA).symm
    rw [hmeq]
    exact ((nearestStepKernel (S := S) j k).measurable_coe hA).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ hmeas]
  simp_rw [sum_Icc_tieGroup_indicator]
  have hmeas_ind : ∀ i : Fin k, Measurable fun y : Fin k → S => A.indicator (1 : S → ℝ≥0∞) (y i) :=
    fun i => (measurable_const.indicator hA).comp (measurable_pi_apply i)
  rw [lintegral_finsetSum _ (fun i _ => hmeas_ind i)]
  have heval : ∀ i : Fin k,
      ∫⁻ y : Fin k → S, A.indicator (1 : S → ℝ≥0∞) (y i)
        ∂(Measure.pi fun _ : Fin k => (θ : Measure S)) = (θ : Measure S) A := fun i => by
    have hproj : ((Measure.pi fun _ : Fin k => (θ : Measure S)).map (fun y => y i)) =
        (θ : Measure S) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k => (θ : Measure S)) i).map_eq
    calc
      ∫⁻ y : Fin k → S, A.indicator (1 : S → ℝ≥0∞) (y i)
          ∂(Measure.pi fun _ : Fin k => (θ : Measure S))
          = ∫⁻ x : S, A.indicator (1 : S → ℝ≥0∞) x
              ∂((Measure.pi fun _ : Fin k => (θ : Measure S)).map (fun y => y i)) :=
            (lintegral_map (measurable_const.indicator hA) (measurable_pi_apply i)).symm
      _ = ∫⁻ x : S, A.indicator (1 : S → ℝ≥0∞) x ∂(θ : Measure S) := by rw [hproj]
      _ = (θ : Measure S) A := by simp [lintegral_indicator hA]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Upper bound $K^{\theta, j, k}(s, A) \le k \cdot \theta(A)$ (`\label{tkA}` kernel-level bound).
-/
theorem nearestKernel_le_mul {θ : ProbabilityMeasure S} {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (s : S) {A : Set S} (hA : MeasurableSet A) :
    nearestKernel θ j k s A ≤ (k : ℝ≥0∞) * (θ : Measure S) A := by
  rw [← sum_nearestKernel_eq_mul θ k s hA]
  exact Finset.single_le_sum (fun x _ => zero_le (a := nearestKernel θ x k s A))
    (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

omit [PseudoMetricSpace S] [BorelSpace S] [SecondCountableTopology S] in
private lemma pi_dirac_const (k : ℕ) (s₀ : S) :
    (Measure.pi fun _ : Fin k => Measure.dirac s₀) = Measure.dirac (fun _ : Fin k => s₀) := by
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
  by_cases hmem : (fun _ : Fin k => s₀) ∈ Set.pi univ t
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply]
    have hprod : ∀ i : Fin k, Measure.dirac s₀ (t i) = 1 := fun i => by
      rw [Measure.dirac_apply' _ (ht i), Set.indicator_of_mem (hmem i (mem_univ i)), Pi.one_apply]
    simp [hprod]
  · simp only [Set.indicator_of_notMem hmem]
    simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine (Finset.prod_eq_zero (M₀ := ℝ≥0∞) (Finset.mem_univ i) ?_).symm
    rw [Measure.dirac_apply' _ (ht i), Set.indicator_of_notMem hi]

/-- For a Dirac distribution $\theta = \delta_{s_0}$ and $1 \le j \le k$,
$K^{\delta_{s_0}, j, k}(s, \cdot) = \delta_{s_0}$. -/
@[simp]
theorem nearestKernel_dirac (s₀ s : S) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    nearestKernel (Measure.dirac s₀).toProbabilityMeasure j k s = Measure.dirac s₀ := by
  ext A hA
  rw [nearestKernel_apply_of_le hj1 hjk s hA]
  have hcoe : ((Measure.dirac s₀).toProbabilityMeasure : Measure S) = Measure.dirac s₀ := rfl
  simp_rw [hcoe]
  have hmeas : Measurable fun y : Fin k → S =>
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i) := by
    have hmeq : (fun y : Fin k → S =>
        ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)) =
        fun y => nearestStepKernel (S := S) j k (s, y) A := by
      funext y; exact (nearestStepKernel_apply_measurable hj1 hjk s y hA).symm
    rw [hmeq]
    exact ((nearestStepKernel (S := S) j k).measurable_coe hA).comp measurable_prodMk_left
  rw [pi_dirac_const, lintegral_dirac' _ hmeas, Measure.dirac_apply' _ hA]
  by_cases hs₀ : s₀ ∈ A
  · have hsum : ∑ i ∈ tieGroup s (fun _ : Fin k => s₀) j, A.indicator (1 : S → ℝ≥0∞) s₀ =
        ((tieGroup s (fun _ : Fin k => s₀) j).card : ℝ≥0∞) := by
      simp [Set.indicator_of_mem hs₀, nsmul_eq_mul]
    have hpos : ((tieGroup s (fun _ : Fin k => s₀) j).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (tieGroup_nonempty s (fun _ => s₀) hj1 hjk).card_pos.ne'
    rw [hsum, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _), Set.indicator_of_mem hs₀,
      Pi.one_apply]
  · simp [Set.indicator_of_notMem hs₀]

end KernelConstruction

end Papers.arxiv_2403_18153
