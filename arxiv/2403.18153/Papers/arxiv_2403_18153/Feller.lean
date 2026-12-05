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

public import PaperLib.Probability.MarkovChain.KernelConvergence
public import Papers.arxiv_2403_18153.StationaryMap

/-!
# Tie-Free Distance Laws and the Feller Property of `nearestKernel`

Formalizes the tie-free distance conditions and Feller kernel criterion for the $j$-th nearest
sample Markov kernel `Papers.arxiv_2403_18153.nearestKernel`. All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.HasNonatomicDist`: for `θ` and `s : S`, the pushforward of `θ`
  under `dist s` has zero mass on every singleton.
* `Papers.arxiv_2403_18153.HasNoDistTiesAt`: two independent `θ`-samples are almost surely not
  equidistant from `s`.
* `Papers.arxiv_2403_18153.HasAEDistTiesFree`: `HasNonatomicDist θ s` holds for `θ`-almost
  every `s : S`.
* `Papers.arxiv_2403_18153.tieGroup_eventually_const_of_pairwise_ne`,
  `Papers.arxiv_2403_18153.norm_tieGroup_avg_le`,
  `Papers.arxiv_2403_18153.continuousAt_tieGroup_avg_of_notMem`,
  `Papers.arxiv_2403_18153.measure_pi_prod_eq`,
  `Papers.arxiv_2403_18153.measurable_tieGroup_avg`: local constancy, uniform norm bound,
  continuity off the tie locus, two-coordinate product projection, and joint measurability of the
  tie-group average.
* `Papers.arxiv_2403_18153.hasNonatomicDist_iff_hasNoDistTiesAt`: equivalence of the two
  single-point tie-free conditions via Tonelli's theorem.
* `Papers.arxiv_2403_18153.isFellerKernel_nearestKernel_of_forall`: whenever
  `HasNoDistTiesAt θ s` holds for every `s : S`, `nearestKernel θ j k` is a Feller kernel for
  all `j k : ℕ`.
* `Papers.arxiv_2403_18153.hasAEDistTiesFree_iff_three_sample`: equivalence between
  `HasAEDistTiesFree θ` and $(\theta^{\otimes 3})\{d(Y_0, Y_1) = d(Y_0, Y_2)\} = 0$.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 2.1
  (`\label{sec:Feller}`, lines 317–340):
  - Eqs. `\ref{Fel:1}`, `\ref{Fel:2}`: `HasNonatomicDist`, `HasNoDistTiesAt`,
    `hasNonatomicDist_iff_hasNoDistTiesAt`, `isFellerKernel_nearestKernel_of_forall`.
  - Eqs. `\ref{Fel:3}`, `\ref{Fel:3a}`: `HasAEDistTiesFree`,
    `hasAEDistTiesFree_iff_three_sample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section TiePredicates

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]

/-- `HasNonatomicDist θ s` states that the pushforward of `θ` under `dist s : S → ℝ` assigns zero
mass to every singleton. -/
def HasNonatomicDist (θ : ProbabilityMeasure S) (s : S) : Prop :=
  NullSingletonClass ((θ : Measure S).map (dist s))

/-- Definitional unfolding of `HasNonatomicDist`. -/
theorem hasNonatomicDist_def (θ : ProbabilityMeasure S) (s : S) :
    HasNonatomicDist θ s = NullSingletonClass ((θ : Measure S).map (dist s)) := by rfl

/-- `simp` / `grind` characterization of `HasNonatomicDist`. -/
@[simp, grind =]
theorem hasNonatomicDist_iff {θ : ProbabilityMeasure S} {s : S} :
    HasNonatomicDist θ s ↔ NullSingletonClass ((θ : Measure S).map (dist s)) := Iff.rfl

/-- `HasNoDistTiesAt θ s` states that two independent samples from `θ` have probability zero of
lying at equal distance from `s`. -/
def HasNoDistTiesAt (θ : ProbabilityMeasure S) (s : S) : Prop :=
  ((θ : Measure S).prod (θ : Measure S)) {p : S × S | dist s p.1 = dist s p.2} = 0

/-- Definitional unfolding of `HasNoDistTiesAt`. -/
theorem hasNoDistTiesAt_def (θ : ProbabilityMeasure S) (s : S) :
    HasNoDistTiesAt θ s =
      (((θ : Measure S).prod (θ : Measure S)) {p : S × S | dist s p.1 = dist s p.2} = 0) := by
  rfl

/-- `simp` / `grind` characterization of `HasNoDistTiesAt`. -/
@[simp, grind =]
theorem hasNoDistTiesAt_iff {θ : ProbabilityMeasure S} {s : S} :
    HasNoDistTiesAt θ s ↔
      ((θ : Measure S).prod (θ : Measure S)) {p : S × S | dist s p.1 = dist s p.2} = 0 := Iff.rfl

/-- `HasAEDistTiesFree θ` states that for `θ`-almost every `s : S`, the pushforward of `θ` under
`dist s` has no atoms. -/
def HasAEDistTiesFree (θ : ProbabilityMeasure S) : Prop :=
  ∀ᵐ s ∂(θ : Measure S), HasNonatomicDist θ s

/-- Definitional unfolding of `HasAEDistTiesFree`. -/
theorem hasAEDistTiesFree_def (θ : ProbabilityMeasure S) :
    HasAEDistTiesFree θ = (∀ᵐ s ∂(θ : Measure S), HasNonatomicDist θ s) := by rfl

/-- `simp` / `grind` characterization of `HasAEDistTiesFree`. -/
@[simp, grind =]
theorem hasAEDistTiesFree_iff {θ : ProbabilityMeasure S} :
    HasAEDistTiesFree θ ↔ ∀ᵐ s ∂(θ : Measure S), HasNonatomicDist θ s := Iff.rfl

end TiePredicates

section TieGroupHelpers

variable {S : Type*} [PseudoMetricSpace S]

/-- If `y₀` has pairwise distinct distances from `s₀`, then in a neighborhood of `(s₀, y₀)`
sample distances remain pairwise distinct and `tieGroup · · j` is locally constant. -/
theorem tieGroup_eventually_const_of_pairwise_ne {k j : ℕ} (s₀ : S) (y₀ : Fin k → S)
    (hdist : Pairwise fun a b : Fin k ↦ dist s₀ (y₀ a) ≠ dist s₀ (y₀ b)) :
    ∀ᶠ p : S × (Fin k → S) in 𝓝 (s₀, y₀),
      (Pairwise fun a b : Fin k ↦ dist p.1 (p.2 a) ≠ dist p.1 (p.2 b)) ∧
        tieGroup p.1 p.2 j = tieGroup s₀ y₀ j := by
  have hpair : ∀ a b : Fin k, a ≠ b →
      ∀ᶠ p : S × (Fin k → S) in 𝓝 (s₀, y₀),
        dist p.1 (p.2 a) ≠ dist p.1 (p.2 b) ∧
          (dist p.1 (p.2 a) < dist p.1 (p.2 b) ↔ dist s₀ (y₀ a) < dist s₀ (y₀ b)) := by
    intro a b _hab
    have hca : Continuous fun p : S × (Fin k → S) ↦ dist p.1 (p.2 a) :=
      continuous_fst.dist ((continuous_apply a).comp continuous_snd)
    have hcb : Continuous fun p : S × (Fin k → S) ↦ dist p.1 (p.2 b) :=
      continuous_fst.dist ((continuous_apply b).comp continuous_snd)
    rcases lt_or_gt_of_ne (hdist _hab) with hlt | hgt
    · filter_upwards [(isOpen_lt hca hcb).mem_nhds hlt] with p hp
      exact ⟨hp.ne, ⟨fun _ ↦ hlt, fun _ ↦ hp⟩⟩
    · filter_upwards [(isOpen_lt hcb hca).mem_nhds hgt] with p hp
      exact ⟨hp.ne', ⟨fun h ↦ False.elim (hp.asymm h), fun h ↦ False.elim (hgt.asymm h)⟩⟩
  have hall : ∀ᶠ p : S × (Fin k → S) in 𝓝 (s₀, y₀),
      ∀ a b : Fin k, a ≠ b →
        dist p.1 (p.2 a) ≠ dist p.1 (p.2 b) ∧
          (dist p.1 (p.2 a) < dist p.1 (p.2 b) ↔ dist s₀ (y₀ a) < dist s₀ (y₀ b)) := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    by_cases hab : a = b
    · subst hab
      exact Eventually.of_forall fun _ h ↦ absurd rfl h
    · exact Eventually.mono (hpair a b hab) fun p hp _ ↦ hp
  filter_upwards [hall] with p hp
  refine ⟨fun a b hab ↦ (hp a b hab).1, ?_⟩
  have hlt_iff : ∀ a b : Fin k,
      dist p.1 (p.2 a) < dist p.1 (p.2 b) ↔ dist s₀ (y₀ a) < dist s₀ (y₀ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · exact (hp a b hab).2
  have heq_iff : ∀ a b : Fin k,
      dist p.1 (p.2 a) = dist p.1 (p.2 b) ↔ dist s₀ (y₀ a) = dist s₀ (y₀ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · exact ⟨fun h ↦ False.elim ((hp a b hab).1 h), fun h ↦ False.elim (hdist hab h)⟩
  ext i
  simp only [mem_tieGroup, closerCount_def, tieCount_def, hlt_iff, heq_iff]

/-- When `1 ≤ j ≤ k`, the tie-group average of a bounded continuous function `f` is bounded in
norm by `‖f‖`. -/
theorem norm_tieGroup_avg_le {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (f : BoundedContinuousFunction S ℝ) (s : S) (y : Fin k → S) :
    ‖((tieGroup s y j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup s y j, f (y i)‖ ≤ ‖f‖ := by
  have hne : (tieGroup s y j).Nonempty := tieGroup_nonempty s y hj1 hjk
  have hpos : (0 : ℝ) < (tieGroup s y j).card := Nat.cast_pos.mpr hne.card_pos
  calc
    ‖((tieGroup s y j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup s y j, f (y i)‖
      = ((tieGroup s y j).card : ℝ)⁻¹ * ‖∑ i ∈ tieGroup s y j, f (y i)‖ := by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    _ ≤ ((tieGroup s y j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup s y j, ‖f (y i)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ((tieGroup s y j).card : ℝ)⁻¹ * ∑ _i ∈ tieGroup s y j, ‖f‖ := by
        gcongr with i
        exact f.norm_coe_le_norm (y i)
    _ = ((tieGroup s y j).card : ℝ)⁻¹ * ((tieGroup s y j).card : ℝ) * ‖f‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = ‖f‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- The tie-group average of a bounded continuous function `f` is continuous at every `(s₀, y₀)`
outside the distance-tie set. -/
theorem continuousAt_tieGroup_avg_of_notMem {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (f : BoundedContinuousFunction S ℝ) {p₀ : S × (Fin k → S)}
    (hp₀ : p₀ ∉ {p : S × (Fin k → S) |
      ∃ a b : Fin k, a ≠ b ∧ dist p.1 (p.2 a) = dist p.1 (p.2 b)}) :
    ContinuousAt (fun p : S × (Fin k → S) ↦
      ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)) p₀ := by
  have hdist : Pairwise fun a b : Fin k ↦ dist p₀.1 (p₀.2 a) ≠ dist p₀.1 (p₀.2 b) := by
    intro a b hab heq
    exact hp₀ ⟨a, b, hab, heq⟩
  obtain ⟨i₀, hi₀, _⟩ := tieGroup_eq_singleton_of_pairwise_ne hdist hj1 hjk
  have hnhds : ∀ᶠ p : S × (Fin k → S) in 𝓝 p₀,
      ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i) = f (p.2 i₀) := by
    filter_upwards [tieGroup_eventually_const_of_pairwise_ne p₀.1 p₀.2 hdist] with p hp
    rw [hp.2, hi₀]
    simp
  have hcont : ContinuousAt (fun p : S × (Fin k → S) ↦ f (p.2 i₀)) p₀ :=
    (f.continuous.comp ((continuous_apply i₀).comp continuous_snd)).continuousAt
  exact hcont.congr_of_eventuallyEq hnhds

end TieGroupHelpers

section TieEquivAndFeller

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- `dist s` has a non-atomic distribution under `θ` if and only if two independent `θ`-samples
almost surely have distinct distances from `s`. -/
theorem hasNonatomicDist_iff_hasNoDistTiesAt (θ : ProbabilityMeasure S) (s : S) :
    HasNonatomicDist θ s ↔ HasNoDistTiesAt θ s := by
  let μ : Measure S := (θ : Measure S)
  let E : Set (S × S) := {p : S × S | dist s p.1 = dist s p.2}
  have hdist_meas : Measurable (dist s) := (continuous_const.dist continuous_id).measurable
  have hE_meas : MeasurableSet E := by
    have hpair : Measurable fun p : S × S ↦ (dist s p.1, dist s p.2) :=
      (hdist_meas.comp measurable_fst).prodMk (hdist_meas.comp measurable_snd)
    exact hpair measurableSet_diagonal
  have hprod : (μ.prod μ) E = ∫⁻ x : S, (μ.map (dist s)) {dist s x} ∂μ := by
    rw [Measure.prod_apply hE_meas]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' E = dist s ⁻¹' {dist s x} := by
      ext y
      simp [E, eq_comm]
    rw [hpre, Measure.map_apply hdist_meas (measurableSet_singleton _)]
  constructor
  · intro h
    rw [hasNonatomicDist_iff] at h
    rw [hasNoDistTiesAt_iff]
    change (μ.prod μ) E = 0
    rw [hprod]
    have hzero : ∀ x : S, (μ.map (dist s)) {dist s x} = 0 :=
      fun x ↦ h.measure_singleton (dist s x)
    simp [hzero]
  · intro h
    rw [hasNoDistTiesAt_iff] at h
    change (μ.prod μ) E = 0 at h
    rw [hasNonatomicDist_iff]
    refine ⟨fun r ↦ ?_⟩
    let A : Set S := dist s ⁻¹' {r}
    have hsub : A ×ˢ A ⊆ E := fun p hp ↦ by
      simp only [Set.mem_prod, A, Set.mem_preimage, Set.mem_singleton_iff] at hp
      simp [E, hp.1, hp.2]
    have hsq : μ A * μ A = 0 := by
      rw [← Measure.prod_prod]
      exact le_bot_iff.mp ((measure_mono hsub).trans (by simp [h]))
    rw [Measure.map_apply hdist_meas (measurableSet_singleton r)]
    exact mul_self_eq_zero.mp hsq

/-- Pushforward of the `k`-fold product probability measure along two distinct coordinate
projections `(y a, y b)` equals the two-fold product measure `μ.prod μ`. -/
theorem measure_pi_prod_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin k ↦ μ).map (fun y ↦ (y a, y b)) = μ.prod μ := by
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  have hmeas : Measurable fun y : Fin k → α ↦ (y a, y b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  rw [Measure.map_apply hmeas (hA.prod hB)]
  have hpre : (fun y : Fin k → α ↦ (y a, y b)) ⁻¹' (A ×ˢ B) =
      Set.pi Set.univ (fun i : Fin k ↦ if i = a then A else if i = b then B else Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨ha, hb⟩ i
      split_ifs with h1 h2
      · exact h1 ▸ ha
      · exact h2 ▸ hb
      · trivial
    · intro hi
      refine ⟨?_, ?_⟩
      · simpa using hi a
      · have hba : b ≠ a := hab.symm
        simpa [hba] using hi b
  rw [hpre, Measure.pi_pi]
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun i ↦ μ (if i = a then A else if i = b then B else Set.univ)) (Finset.mem_univ a)
  rw [← hsplit]
  simp only [↓reduceIte]
  have hb_mem : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin k)).erase a)
    (fun i ↦ μ (if i = a then A else if i = b then B else Set.univ)) hb_mem
  rw [← hsplit2]
  have hba : b ≠ a := hab.symm
  simp only [hba, ↓reduceIte]
  have hrest : ∏ x ∈ ((Finset.univ : Finset (Fin k)).erase a).erase b,
      μ (if x = a then A else if x = b then B else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hxa, hxb]
  rw [hrest, mul_one]

variable [SecondCountableTopology S]

/-- The tie-group average of a bounded continuous function `f` is jointly measurable in
`(s, y) : S × (Fin k → S)`. -/
theorem measurable_tieGroup_avg (j k : ℕ) (f : BoundedContinuousFunction S ℝ) :
    Measurable fun p : S × (Fin k → S) ↦
      ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i) := by
  have hdist_pair : Measurable fun q : S × S ↦ dist q.1 q.2 := continuous_dist.measurable
  have hdist : ∀ m : Fin k, Measurable fun p : S × (Fin k → S) ↦ dist p.1 (p.2 m) := fun m ↦
    hdist_pair.comp (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))
  have hcloser : ∀ i : Fin k, Measurable fun p : S × (Fin k → S) ↦ closerCount p.1 p.2 i :=
    fun i ↦ by
      simp only [closerCount_def, Finset.card_filter]
      refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
      exact measurable_const.ite (measurableSet_lt (hdist m) (hdist i)) measurable_const
  have htie : ∀ i : Fin k, Measurable fun p : S × (Fin k → S) ↦ tieCount p.1 p.2 i :=
    fun i ↦ by
      simp only [tieCount_def, Finset.card_filter]
      refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
      exact measurable_const.ite (measurableSet_eq_fun (hdist m) (hdist i)) measurable_const
  have hmem : ∀ i : Fin k, MeasurableSet {p : S × (Fin k → S) | i ∈ tieGroup p.1 p.2 j} :=
    fun i ↦ by
      simp only [mem_tieGroup]
      exact (measurableSet_lt (hcloser i) measurable_const).inter
        (measurableSet_le measurable_const ((hcloser i).add (htie i)))
  have hcard : Measurable fun p : S × (Fin k → S) ↦ ((tieGroup p.1 p.2 j).card : ℝ) := by
    have heq : (fun p : S × (Fin k → S) ↦ ((tieGroup p.1 p.2 j).card : ℝ)) =
        fun p ↦ ∑ i : Fin k, if i ∈ tieGroup p.1 p.2 j then (1 : ℝ) else 0 := by
      ext p
      conv_lhs => rw [tieGroup_def, Finset.card_filter]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mem_tieGroup]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.ite (hmem i) measurable_const
  have hsum : Measurable fun p : S × (Fin k → S) ↦ ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i) := by
    have heq : (fun p : S × (Fin k → S) ↦ ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)) =
        fun p ↦ ∑ i : Fin k, if i ∈ tieGroup p.1 p.2 j then f (p.2 i) else 0 := by
      ext p
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hfi : Measurable fun p : S × (Fin k → S) ↦ f (p.2 i) :=
      f.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
    exact hfi.ite (hmem i) measurable_const
  exact hcard.inv.mul hsum

/-- If two independent `θ`-samples almost surely have distinct distances from `s` for every
`s : S`, then `nearestKernel θ j k` is a Feller transition kernel for all `j, k : ℕ`. -/
theorem isFellerKernel_nearestKernel_of_forall {θ : ProbabilityMeasure S}
    (hfree : ∀ s : S, HasNoDistTiesAt θ s) (j k : ℕ) :
    IsFellerKernel (nearestKernel θ j k) := by
  rw [isFellerKernel_iff]
  intro f
  by_cases hjk : 1 ≤ j ∧ j ≤ k
  · let πθ : Measure (Fin k → S) := Measure.pi fun _ : Fin k ↦ (θ : Measure S)
    let F : S → (Fin k → S) → ℝ := fun s y ↦
      ((tieGroup s y j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup s y j, f (y i)
    have hint_eq : ∀ s : S, ∫ x, f x ∂nearestKernel θ j k s = ∫ y, F s y ∂πθ :=
      fun s ↦ integral_nearestKernel hjk.1 hjk.2 s f
    simp_rw [hint_eq]
    rw [continuous_iff_continuousAt]
    intro s₀
    have hpair_null : ∀ a b : Fin k, a ≠ b →
        πθ {y : Fin k → S | dist s₀ (y a) = dist s₀ (y b)} = 0 := by
      intro a b hab
      have hmeas : Measurable fun y : Fin k → S ↦ (y a, y b) :=
        (measurable_pi_apply a).prodMk (measurable_pi_apply b)
      have hdist_s₀ : Measurable (dist s₀) := (continuous_const.dist continuous_id).measurable
      have hset : MeasurableSet {p : S × S | dist s₀ p.1 = dist s₀ p.2} :=
        ((hdist_s₀.comp measurable_fst).prodMk (hdist_s₀.comp measurable_snd))
          measurableSet_diagonal
      have hpre : {y : Fin k → S | dist s₀ (y a) = dist s₀ (y b)} =
          (fun y : Fin k → S ↦ (y a, y b)) ⁻¹' {p : S × S | dist s₀ p.1 = dist s₀ p.2} := rfl
      rw [hpre, ← Measure.map_apply hmeas hset, measure_pi_prod_eq (θ : Measure S) hab]
      exact hasNoDistTiesAt_iff.mp (hfree s₀)
    have hae_pw : ∀ᵐ y ∂πθ, Pairwise fun a b : Fin k ↦ dist s₀ (y a) ≠ dist s₀ (y b) := by
      have hsub : {y : Fin k → S | ¬ Pairwise fun a b : Fin k ↦ dist s₀ (y a) ≠ dist s₀ (y b)} ⊆
          ⋃ (a : Fin k) (b : Fin k) (_ : a ≠ b),
            {y : Fin k → S | dist s₀ (y a) = dist s₀ (y b)} := by
        intro y hy
        simp only [Pairwise, not_forall, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨a, b, hab, heq⟩ := hy
        exact ⟨a, b, hab, heq⟩
      rw [ae_iff]
      refine measure_mono_null hsub ?_
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, hpair_null a b hab]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun s ↦
        ((measurable_tieGroup_avg (S := S) j k f).comp
          measurable_prodMk_left).stronglyMeasurable.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦
        Eventually.of_forall fun y ↦ norm_tieGroup_avg_le hjk.1 hjk.2 f s y)
      (integrable_const _) ?_
    filter_upwards [hae_pw] with y hy
    have hcont : ∀ᶠ p : S × (Fin k → S) in 𝓝 (s₀, y), tieGroup p.1 p.2 j = tieGroup s₀ y j :=
      Eventually.mono (tieGroup_eventually_const_of_pairwise_ne s₀ y hy) fun _ hp ↦ hp.2
    have hnhds : ∀ᶠ s : S in 𝓝 s₀, tieGroup s y j = tieGroup s₀ y j :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hcont
    exact tendsto_const_nhds.congr' (hnhds.mono fun s hs ↦ by simp [F, hs])
  · have hdirac : ∀ s : S, nearestKernel θ j k s = Measure.dirac s := fun s ↦ by
      ext A hA
      rw [nearestKernel_apply θ j k s hA]
      have hstep : ∀ y : Fin k → S, nearestStepKernel (S := S) j k (s, y) A = Measure.dirac s A :=
        fun y ↦ by simp [nearestStepKernel_apply, hjk]
      simp_rw [hstep, lintegral_const, measure_univ, mul_one]
    have heq : (fun s : S ↦ ∫ x, f x ∂nearestKernel θ j k s) = f := by
      ext s
      rw [hdirac s, integral_dirac' (f : S → ℝ) s f.continuous.measurable.stronglyMeasurable]
    rw [heq]
    exact f.continuous

/-- `HasAEDistTiesFree θ` is equivalent to zero probability of a distance tie among three
independent `θ`-samples `(Y 0, Y 1, Y 2)`: `dist (Y 0) (Y 1) = dist (Y 0) (Y 2)`. -/
theorem hasAEDistTiesFree_iff_three_sample (θ : ProbabilityMeasure S) :
    HasAEDistTiesFree θ ↔
      (Measure.pi fun _ : Fin 3 ↦ (θ : Measure S))
        {y : Fin 3 → S | dist (y 0) (y 1) = dist (y 0) (y 2)} = 0 := by
  let μ : Measure S := (θ : Measure S)
  let e₁ : (Fin 3 → S) ≃ᵐ S × (Fin 2 → S) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ S) 0
  let e₂ : S × (Fin 2 → S) ≃ᵐ S × (S × S) :=
    (MeasurableEquiv.refl S).prodCongr MeasurableEquiv.finTwoArrow
  let e : (Fin 3 → S) ≃ᵐ S × (S × S) := e₁.trans e₂
  have he₁ : MeasurePreserving e₁ (Measure.pi fun _ : Fin 3 ↦ μ)
      (μ.prod (Measure.pi fun _ : Fin 2 ↦ μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0
  have he₂ : MeasurePreserving e₂ (μ.prod (Measure.pi fun _ : Fin 2 ↦ μ)) (μ.prod (μ.prod μ)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 3 ↦ μ) (μ.prod (μ.prod μ)) :=
    he₂.comp he₁
  let T : Set (S × (S × S)) := {q : S × (S × S) | dist q.1 q.2.1 = dist q.1 q.2.2}
  have hT_meas : MeasurableSet T := by
    have hdist_pair : Measurable fun p : S × S ↦ dist p.1 p.2 := continuous_dist.measurable
    have h1 : Measurable fun q : S × (S × S) ↦ dist q.1 q.2.1 :=
      hdist_pair.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun q : S × (S × S) ↦ dist q.1 q.2.2 :=
      hdist_pair.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact measurableSet_eq_fun h1 h2
  have hpre : e ⁻¹' T = {y : Fin 3 → S | dist (y 0) (y 1) = dist (y 0) (y 2)} := by
    ext y
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, e, e₁, e₂, MeasurableEquiv.trans_apply]
    rfl
  rw [← hpre, he.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_meas)]
  have hslice : ∀ s : S, Prod.mk s ⁻¹' T = {p : S × S | dist s p.1 = dist s p.2} := fun s ↦ rfl
  simp_rw [hslice]
  rw [hasAEDistTiesFree_iff]
  refine eventually_congr (Eventually.of_forall fun s ↦ ?_)
  exact (hasNonatomicDist_iff_hasNoDistTiesAt θ s).trans hasNoDistTiesAt_iff

end TieEquivAndFeller

end Papers.arxiv_2403_18153
