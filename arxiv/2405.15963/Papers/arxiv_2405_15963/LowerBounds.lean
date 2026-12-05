module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2405_15963.LowerBoundsOffline

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Online Lower Bounds for Minimum Linear Arrangement (Section 5.1)

This module formalizes Section 5.1 of Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk,
and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`):
every `c`-competitive randomized online algorithm (whether a `RandStrategy` or a
`BehavioralStrategy`) for online MinLA on cliques or lines satisfies
`c ≥ (1 / 16) · log₂ n ≥ (1 / 16) · ln n` for all `n ≥ 3`.

We also prove the sharp boundary counterexample `rand_lower_bound_two_counterexample` showing that
the bound `c ≥ (1 / 16) · log n` fails at `n = 2` (where every permutation of `Fin 2` is a MinLA
of every graph, so the lazy algorithm is `(0, 0)`-competitive).

## Main results

* `rand_lower_bound_two_counterexample`: at `n = 2`, the lazy strategy is `(0, 0)`-competitive for
  both `cliqueProblem 2` and `lineProblem 2`, refuting `c ≥ (1 / 16) · log 2`.
* `behavioral_lower_bound_cliques`, `behavioral_lower_bound_lines`: any `(c, 0)`-competitive
  `BehavioralStrategy` for `n ≥ 3` satisfies `(1 / 16) · log₂ n ≤ c` and `(1 / 16) · ln n ≤ c`.
* `rand_lower_bound_cliques`, `rand_lower_bound_lines`: any `(c, 0)`-competitive `RandStrategy`
  (distribution over deterministic strategies) for `n ≥ 3` satisfies `(1 / 16) · log₂ n ≤ c` and
  `(1 / 16) · ln n ≤ c`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online

/-! ### Boundary counterexample at `n = 2` -/

private theorem isMinLA_fin2 (G : SimpleGraph (Fin 2)) (π : Equiv.Perm (Fin 2)) :
    IsMinLA G π := by
  classical
  rw [isMinLA_iff]
  intro σ
  rw [laCost_eq, laCost_eq]
  refine le_of_eq (Finset.sum_congr rfl fun e he ↦ ?_)
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (by simpa using he)
    simp only [Sym2.lift_mk]
    have hstretch : ∀ τ : Equiv.Perm (Fin 2), edgeStretch τ u v = 1 := fun τ ↦ by
      rw [edgeStretch_eq_one_iff]
      have hne : τ u ≠ τ v := fun h ↦ huv (τ.injective h)
      have hu := (τ u).isLt
      have hv := (τ v).isLt
      have hne' : (τ u).val ≠ (τ v).val := fun h ↦ hne (Fin.ext h)
      omega
    rw [hstretch π, hstretch σ]

private noncomputable abbrev lazyCliqueStrategy2 : DetStrategy (cliqueProblem 2) where
  Mem := (cliqueProblem 2).State
  ValidMem s := IsCliqueGraph s.1
  project s := s
  init s₀ := s₀
  step m r := (cliqueMergeStep m.1 r, m.2)
  valid_init hs₀ := ⟨hs₀ ▸ isCliqueGraph_bot, rfl⟩
  valid_step r hm :=
    ⟨isCliqueGraph_cliqueMergeStep hm r, hm, rfl, fun _ ↦ isMinLA_fin2 _ _, fun _ ↦ rfl⟩

private noncomputable abbrev lazyLineStrategy2 : DetStrategy (lineProblem 2) where
  Mem := (lineProblem 2).State
  ValidMem s := IsLineGraph s.1
  project s := s
  init s₀ := s₀
  step m r := (lineMergeStep m.1 r, m.2)
  valid_init hs₀ := ⟨hs₀ ▸ isLineGraph_bot, rfl⟩
  valid_step r hm :=
    ⟨isLineGraph_lineMergeStep hm r, hm, rfl, fun _ ↦ isMinLA_fin2 _ _, fun _ ↦ rfl⟩

private theorem lazyCliqueStrategy2_cost_zero {s₀ : (cliqueProblem 2).State}
    (hs₀ : (cliqueProblem 2).ValidInit s₀) (reqs : List (Fin 2 × Fin 2)) :
    lazyCliqueStrategy2.cost s₀ reqs = 0 := by
  rw [lazyCliqueStrategy2.cost_eq_costFrom hs₀]
  have haux : ∀ (m : (cliqueProblem 2).State) (rs : List (Fin 2 × Fin 2)),
      lazyCliqueStrategy2.costFrom m rs = 0 := by
    intro m rs
    induction rs generalizing m with
    | nil => rfl
    | cons r rs ih =>
      rw [DetStrategy.costFrom_cons]
      change kendallDist m.2 m.2 + lazyCliqueStrategy2.costFrom _ rs = 0
      rw [kendallDist_self, zero_add, ih]
  exact haux s₀ reqs

private theorem lazyLineStrategy2_cost_zero {s₀ : (lineProblem 2).State}
    (hs₀ : (lineProblem 2).ValidInit s₀) (reqs : List (Fin 2 × Fin 2)) :
    lazyLineStrategy2.cost s₀ reqs = 0 := by
  rw [lazyLineStrategy2.cost_eq_costFrom hs₀]
  have haux : ∀ (m : (lineProblem 2).State) (rs : List (Fin 2 × Fin 2)),
      lazyLineStrategy2.costFrom m rs = 0 := by
    intro m rs
    induction rs generalizing m with
    | nil => rfl
    | cons r rs ih =>
      rw [DetStrategy.costFrom_cons]
      change kendallDist m.2 m.2 + lazyLineStrategy2.costFrom _ rs = 0
      rw [kendallDist_self, zero_add, ih]
  exact haux s₀ reqs

/-- Counterexample at `n = 2` to the unqualified Section 5.1 lower bound `c ≥ (1/16) log n`:
every permutation of `Fin 2` is a MinLA of every graph, so the lazy online strategy is
`(0, 0)`-competitive (as both a `RandStrategy` and a `BehavioralStrategy`) on both `cliqueProblem 2`
and `lineProblem 2`, whereas `(1 / 16) · log₂ 2 > 0` and `(1 / 16) · ln 2 > 0`. -/
theorem rand_lower_bound_two_counterexample :
    (∃ μ : RandStrategy (cliqueProblem 2), μ.IsCompetitive 0 0) ∧
    (∃ μ : RandStrategy (lineProblem 2), μ.IsCompetitive 0 0) ∧
    (∃ B : BehavioralStrategy (cliqueProblem 2), B.IsCompetitive 0 0) ∧
    (∃ B : BehavioralStrategy (lineProblem 2), B.IsCompetitive 0 0) ∧
    0 < (1 / 16 : ℝ) * Real.logb 2 (2 : ℝ) ∧
    0 < (1 / 16 : ℝ) * Real.log (2 : ℝ) := by
  have hcl : lazyCliqueStrategy2.IsCompetitive 0 0 := fun s₀ hs₀ reqs _ _ ↦ by
    rw [lazyCliqueStrategy2_cost_zero hs₀]; simp
  have hln : lazyLineStrategy2.IsCompetitive 0 0 := fun s₀ hs₀ reqs _ _ ↦ by
    rw [lazyLineStrategy2_cost_zero hs₀]; simp
  have hlog2 : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlogb2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  refine ⟨⟨PMF.pure lazyCliqueStrategy2,
      by simpa using (RandStrategy.isCompetitive_pure_iff lazyCliqueStrategy2 0 0).mpr hcl⟩,
    ⟨PMF.pure lazyLineStrategy2,
      by simpa using (RandStrategy.isCompetitive_pure_iff lazyLineStrategy2 0 0).mpr hln⟩,
    ⟨BehavioralStrategy.ofDetStrategy lazyCliqueStrategy2,
      by simpa using
        (BehavioralStrategy.isCompetitive_ofDetStrategy_iff lazyCliqueStrategy2 0 0).mpr hcl⟩,
    ⟨BehavioralStrategy.ofDetStrategy lazyLineStrategy2,
      by simpa using
        (BehavioralStrategy.isCompetitive_ofDetStrategy_iff lazyLineStrategy2 0 0).mpr hln⟩,
    by rw [hlogb2]; norm_num, by positivity⟩

/-! ### Logarithm helper inequalities -/

private theorem log_le_logb_two {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

/-! ### Deterministic lower bound at `n = 3` -/

private theorem isMinLA_clique_pair02 :
    IsMinLA (cliqueMergeStep (⊥ : SimpleGraph (Fin 3)) (⟨0, by omega⟩, ⟨2, by omega⟩))
      (Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩) := by
  set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
  set G := cliqueMergeStep (⊥ : SimpleGraph (Fin 3)) r
  set π := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
  have hcl : IsCliqueGraph G := isCliqueGraph_cliqueMergeStep isCliqueGraph_bot r
  rw [isMinLA_cliqueGraph_iff hcl]
  intro C hC
  rw [isContiguous_iff]
  intro x hx y hy z hxz hzy
  obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
  have hvx : G.Reachable v x := mem_compFinset.mp hx
  have hvy : G.Reachable v y := mem_compFinset.mp hy
  have hxy : G.Reachable x y := hvx.symm.trans hvy
  suffices h : x = y ∨ (x = r.1 ∧ y = r.2) ∨ (x = r.2 ∧ y = r.1) by
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (lt_trans hxz hzy) (lt_irrefl _)
    · exfalso
      have h1 : (π r.1).val = 0 := by decide
      have h2 : (π r.2).val = 1 := by decide
      have hlt1 : (π r.1).val < (π z).val := hxz
      have hlt2 : (π z).val < (π r.2).val := hzy
      omega
    · exfalso
      have h1 : (π r.1).val = 0 := by decide
      have h2 : (π r.2).val = 1 := by decide
      have hlt1 : (π r.2).val < (π z).val := hxz
      have hlt2 : (π z).val < (π r.1).val := hzy
      omega
  have hnr : ¬ (⊥ : SimpleGraph (Fin 3)).Reachable r.1 r.2 := by
    intro hr; rw [reachable_bot_iff] at hr; simp [r] at hr
  have hreach := reachable_cliqueMergeStep_iff hnr (u := x) (v := y)
  rw [hreach] at hxy
  rcases hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [reachable_bot_iff] at h; exact Or.inl h
  · rw [reachable_bot_iff] at h1 h2; exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
  · rw [reachable_bot_iff] at h1 h2; exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)

private theorem isMinLA_line_pair02 :
    IsMinLA (lineMergeStep (⊥ : SimpleGraph (Fin 3)) (⟨0, by omega⟩, ⟨2, by omega⟩))
      (Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩) := by
  set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
  set G := lineMergeStep (⊥ : SimpleGraph (Fin 3)) r
  set π := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
  have hln : IsLineGraph G := isLineGraph_lineMergeStep isLineGraph_bot r
  have hval : IsValidLineMerge (⊥ : SimpleGraph (Fin 3)) r := by
    rw [isValidLineMerge_iff]
    refine ⟨fun hr ↦ ?_, by simp, by simp⟩
    rw [reachable_bot_iff] at hr; simp [r] at hr
  rw [isMinLA_lineGraph_iff hln]
  intro u v huv
  rw [adj_lineMergeStep_iff hval] at huv
  rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h (by simp)
  · rw [edgeStretch_eq_one_iff]; left
    have h1 : (π r.1).val = 0 := by decide
    have h2 : (π r.2).val = 1 := by decide
    omega
  · rw [edgeStretch_eq_one_iff]; right
    have h1 : (π r.1).val = 0 := by decide
    have h2 : (π r.2).val = 1 := by decide
    omega

private theorem kendallDist_one_swap12 :
    kendallDist (1 : Equiv.Perm (Fin 3))
      (Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩) = 1 := by
  rw [kendallDist_eq_card_sdiff]
  have hset : leftOfSet (1 : Equiv.Perm (Fin 3)) \
      leftOfSet (Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩) =
      {(⟨1, by omega⟩, ⟨2, by omega⟩)} := by
    ext ⟨u, v⟩
    fin_cases u <;> fin_cases v <;>
      · simp only [Finset.mem_sdiff, Finset.mem_singleton, Prod.mk.injEq, mem_leftOfSet]
        decide
  rw [hset, Finset.card_singleton]

private theorem behavioral_lower_bound_cliques_three (B : BehavioralStrategy (cliqueProblem 3))
    {c : ℝ} (hc : 0 ≤ c) (hcomp : B.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (3 : ℝ) ≤ c := by
  set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
  set s₀ : (cliqueProblem 3).State := (⊥, 1)
  have hs₀ : (cliqueProblem 3).ValidInit s₀ := rfl
  set π₁ : Equiv.Perm (Fin 3) := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
  have hnr : ¬ (⊥ : SimpleGraph (Fin 3)).Reachable r.1 r.2 := by
    intro hr; rw [reachable_bot_iff] at hr; simp [r] at hr
  have hv : (cliqueProblem 3).ValidSchedule s₀ [r] [(cliqueMergeStep ⊥ r, π₁)] :=
    ⟨⟨isCliqueGraph_bot, rfl, fun _ ↦ isMinLA_clique_pair02, fun hr ↦ absurd hr hnr⟩, trivial⟩
  have hcost_off : (cliqueProblem 3).scheduleCost s₀ [r] [(cliqueMergeStep ⊥ r, π₁)] = 1 := by
    rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
    exact kendallDist_one_swap12
  have hcomp_app := hcomp s₀ hs₀ [r] [(cliqueMergeStep ⊥ r, π₁)] hv
  rw [hcost_off, Nat.cast_one, mul_one, add_zero] at hcomp_app
  have halg_ge : (1 : ℝ≥0∞) ≤ B.expectedCost s₀ [r] := by
    rw [BehavioralStrategy.expectedCost, BehavioralStrategy.expectedCostFrom_cons_eq_add,
      BehavioralStrategy.stepExpectedCost]
    have hvalid_init := B.valid_init hs₀
    have hstep_ge : ∀ m' ∈ (B.step (B.init s₀) r).support,
        (1 : ℝ≥0∞) ≤ ((cliqueProblem 3).stepCost (B.project (B.init s₀)) r (B.project m') :
          ℝ≥0∞) := by
      intro m' hm'
      have hvs := (B.valid_step r hvalid_init.1 m' hm').2
      rw [hvalid_init.2] at hvs ⊢
      have hmin : IsMinLA (cliqueMergeStep ⊥ r) (B.project m').2 := hvs.2.1 ▸ hvs.2.2.1 hnr
      have hne : (B.project m').2 ≠ 1 := by
        intro heq
        have hcontig : IsContiguous (1 : Equiv.Perm (Fin 3))
            (compFinset (cliqueMergeStep ⊥ r) r.1) := by
          rw [← heq]
          exact (isMinLA_cliqueGraph_iff (isCliqueGraph_cliqueMergeStep isCliqueGraph_bot r)
            (B.project m').2).mp hmin _ (compFinset_mem_components _ r.1)
        have h0 : r.1 ∈ compFinset (cliqueMergeStep ⊥ r) r.1 := self_mem_compFinset _ r.1
        have h2 : r.2 ∈ compFinset (cliqueMergeStep ⊥ r) r.1 := by
          rw [mem_compFinset, reachable_cliqueMergeStep_iff hnr]
          exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
        have h1 : (⟨1, by omega⟩ : Fin 3) ∈ compFinset (cliqueMergeStep ⊥ r) r.1 :=
          (isContiguous_iff.mp hcontig) r.1 h0 r.2 h2 ⟨1, by omega⟩ (by simp [r]) (by simp [r])
        rw [mem_compFinset, reachable_cliqueMergeStep_iff hnr] at h1
        rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [reachable_bot_iff] at h; simp [r] at h)
      have hpos : 1 ≤ kendallDist (1 : Equiv.Perm (Fin 3)) (B.project m').2 := by
        by_contra hlt
        have hz : kendallDist (1 : Equiv.Perm (Fin 3)) (B.project m').2 = 0 := by omega
        exact hne (kendallDist_eq_zero_iff.mp hz).symm
      exact_mod_cast hpos
    calc (1 : ℝ≥0∞) = ∑' m', (B.step (B.init s₀) r) m' * 1 := by
            rw [ENNReal.tsum_mul_right, (B.step (B.init s₀) r).tsum_coe, one_mul]
      _ ≤ ∑' m', (B.step (B.init s₀) r) m' *
            ((cliqueProblem 3).stepCost (B.project (B.init s₀)) r (B.project m') : ℝ≥0∞) := by
          refine tsum_le_tsum fun m' ↦ ?_
          by_cases hm' : m' ∈ (B.step (B.init s₀) r).support
          · exact mul_le_mul_of_nonneg_left (hstep_ge m' hm') zero_le
          · rw [(PMF.apply_eq_zero_iff _ m').mpr hm', zero_mul, zero_mul]
      _ ≤ _ := le_self_add
  have hc1 : (1 : ℝ) ≤ c := by
    have hle : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal c := by
      simpa only [ENNReal.ofReal_one] using halg_ge.trans hcomp_app
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle
  have hlog : Real.logb 2 (3 : ℝ) ≤ 16 := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
    calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) h3
      _ = 16 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  linarith

private theorem behavioral_lower_bound_lines_three (B : BehavioralStrategy (lineProblem 3))
    {c : ℝ} (hc : 0 ≤ c) (hcomp : B.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (3 : ℝ) ≤ c := by
  set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
  set s₀ : (lineProblem 3).State := (⊥, 1)
  have hs₀ : (lineProblem 3).ValidInit s₀ := rfl
  set π₁ : Equiv.Perm (Fin 3) := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
  have hval : IsValidLineMerge (⊥ : SimpleGraph (Fin 3)) r := by
    rw [isValidLineMerge_iff]
    refine ⟨fun hr ↦ ?_, by simp, by simp⟩
    rw [reachable_bot_iff] at hr; simp [r] at hr
  have hv : (lineProblem 3).ValidSchedule s₀ [r] [(lineMergeStep ⊥ r, π₁)] :=
    ⟨⟨isLineGraph_bot, rfl, fun _ ↦ isMinLA_line_pair02, fun hnv ↦ absurd hval hnv⟩, trivial⟩
  have hcost_off : (lineProblem 3).scheduleCost s₀ [r] [(lineMergeStep ⊥ r, π₁)] = 1 := by
    rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
    exact kendallDist_one_swap12
  have hcomp_app := hcomp s₀ hs₀ [r] [(lineMergeStep ⊥ r, π₁)] hv
  rw [hcost_off, Nat.cast_one, mul_one, add_zero] at hcomp_app
  have halg_ge : (1 : ℝ≥0∞) ≤ B.expectedCost s₀ [r] := by
    rw [BehavioralStrategy.expectedCost, BehavioralStrategy.expectedCostFrom_cons_eq_add,
      BehavioralStrategy.stepExpectedCost]
    have hvalid_init := B.valid_init hs₀
    have hstep_ge : ∀ m' ∈ (B.step (B.init s₀) r).support,
        (1 : ℝ≥0∞) ≤ ((lineProblem 3).stepCost (B.project (B.init s₀)) r (B.project m') :
          ℝ≥0∞) := by
      intro m' hm'
      have hvs := (B.valid_step r hvalid_init.1 m' hm').2
      rw [hvalid_init.2] at hvs ⊢
      have hmin : IsMinLA (lineMergeStep ⊥ r) (B.project m').2 := hvs.2.1 ▸ hvs.2.2.1 hval
      have hne : (B.project m').2 ≠ 1 := by
        intro heq
        have hadj : (lineMergeStep (⊥ : SimpleGraph (Fin 3)) r).Adj r.1 r.2 := by
          rw [adj_lineMergeStep_iff hval]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hst : edgeStretch (1 : Equiv.Perm (Fin 3)) r.1 r.2 = 1 := by
          rw [← heq]
          exact (isMinLA_lineGraph_iff (isLineGraph_lineMergeStep isLineGraph_bot r)
            (B.project m').2).mp hmin r.1 r.2 hadj
        rw [edgeStretch_eq_one_iff] at hst
        have h0 : ((1 : Equiv.Perm (Fin 3)) r.1).val = 0 := rfl
        have h2 : ((1 : Equiv.Perm (Fin 3)) r.2).val = 2 := rfl
        omega
      have hpos : 1 ≤ kendallDist (1 : Equiv.Perm (Fin 3)) (B.project m').2 := by
        by_contra hlt
        have hz : kendallDist (1 : Equiv.Perm (Fin 3)) (B.project m').2 = 0 := by omega
        exact hne (kendallDist_eq_zero_iff.mp hz).symm
      exact_mod_cast hpos
    calc (1 : ℝ≥0∞) = ∑' m', (B.step (B.init s₀) r) m' * 1 := by
            rw [ENNReal.tsum_mul_right, (B.step (B.init s₀) r).tsum_coe, one_mul]
      _ ≤ ∑' m', (B.step (B.init s₀) r) m' *
            ((lineProblem 3).stepCost (B.project (B.init s₀)) r (B.project m') : ℝ≥0∞) := by
          refine tsum_le_tsum fun m' ↦ ?_
          by_cases hm' : m' ∈ (B.step (B.init s₀) r).support
          · exact mul_le_mul_of_nonneg_left (hstep_ge m' hm') zero_le
          · rw [(PMF.apply_eq_zero_iff _ m').mpr hm', zero_mul, zero_mul]
      _ ≤ _ := le_self_add
  have hc1 : (1 : ℝ) ≤ c := by
    have hle : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal c := by
      simpa only [ENNReal.ofReal_one] using halg_ge.trans hcomp_app
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle
  have hlog : Real.logb 2 (3 : ℝ) ≤ 16 := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
    calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) h3
      _ = 16 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  linarith


/-! ### Behavioral-strategy average online cost lower bound for `n ≥ 4` -/

private theorem ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (zero_le (a := c⁻¹))
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, one_mul] at h1

private theorem ennreal_le_of_mul_le_mul_right {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : a * c ≤ b * c) : a ≤ b :=
  ennreal_le_of_mul_le_mul_left hc0 hct (by rwa [mul_comm c a, mul_comm c b])

private theorem ennreal_tsum_finset_sum {α β : Type*} (s : Finset β) (f : β → α → ℝ≥0∞) :
    (∑' a, ∑ b ∈ s, f b a) = ∑ b ∈ s, ∑' a, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp_rw [Finset.sum_insert hb, tsum_add, ih]

/-- Embedding `Equiv.Perm (Fin (M - k))` into `Equiv.Perm (Fin M)` fixing indices `< k`. -/
private def embedTailPerm (M k : ℕ) (hk : k ≤ M) (τ : Equiv.Perm (Fin (M - k))) :
    Equiv.Perm (Fin M) where
  toFun i := if h : i.val < k then i else ⟨k + (τ ⟨i.val - k, by omega⟩).val, by
    have := (τ ⟨i.val - k, by omega⟩).isLt; omega⟩
  invFun i := if h : i.val < k then i else ⟨k + (τ.symm ⟨i.val - k, by omega⟩).val, by
    have := (τ.symm ⟨i.val - k, by omega⟩).isLt; omega⟩
  left_inv i := by
    by_cases h : i.val < k
    · simp [h]
    · have h2 : ¬ k + (τ ⟨i.val - k, by omega⟩).val < k := by omega
      simp only [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h2)]
      ext; dsimp only
      have hsub : (⟨k + (τ ⟨i.val - k, by omega⟩).val - k, by
          have := (τ ⟨i.val - k, by omega⟩).isLt; omega⟩ : Fin (M - k)) =
          τ ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv i := by
    by_cases h : i.val < k
    · simp [h]
    · have h2 : ¬ k + (τ.symm ⟨i.val - k, by omega⟩).val < k := by omega
      simp only [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h2)]
      ext; dsimp only
      have hsub : (⟨k + (τ.symm ⟨i.val - k, by omega⟩).val - k, by
          have := (τ.symm ⟨i.val - k, by omega⟩).isLt; omega⟩ : Fin (M - k)) =
          τ.symm ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub, Equiv.apply_symm_apply]; dsimp only; omega

/-- Action of `τ : Equiv.Perm (Fin (2^(q - ℓ) - 2j))` on `TreeInput q` permuting only the
unmatched tail indices `≥ 2j` at level `ℓ`. -/
private def actTail {q : ℕ} (ℓ : Fin q) (j : Fin (2 ^ (q - (ℓ.val + 1))))
    (τ : Equiv.Perm (Fin (2 ^ (q - ℓ.val) - 2 * j.val))) :
    TreeInput q ≃ TreeInput q :=
  have hk : 2 * j.val ≤ 2 ^ (q - ℓ.val) := by
    have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega
  { toFun := fun input ℓ' ↦
      if h : ℓ' = ℓ then h ▸ (embedTailPerm _ _ hk τ).trans (input ℓ) else input ℓ'
    invFun := fun input ℓ' ↦
      if h : ℓ' = ℓ then h ▸ (embedTailPerm _ _ hk τ.symm).trans (input ℓ) else input ℓ'
    left_inv := fun input ↦ by
      funext ℓ'
      by_cases h : ℓ' = ℓ
      · subst h; simp only [↓reduceDIte]
        apply Equiv.ext; intro i; simp only [Equiv.trans_apply]
        congr 1
        exact (embedTailPerm _ _ hk τ).right_inv i
      · simp [h]
    right_inv := fun input ↦ by
      funext ℓ'
      by_cases h : ℓ' = ℓ
      · subst h; simp only [↓reduceDIte]
        apply Equiv.ext; intro i; simp only [Equiv.trans_apply]
        congr 1
        exact (embedTailPerm _ _ hk τ).left_inv i
      · simp [h] }

/-- `actTail ℓ j τ` leaves the entire request prefix `treePrefixStep hm input ℓ j` invariant! -/
private theorem treePrefixStep_actTail {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q)
    (ℓ : Fin q) (j : Fin (2 ^ (q - (ℓ.val + 1))))
    (τ : Equiv.Perm (Fin (2 ^ (q - ℓ.val) - 2 * j.val))) :
    treePrefixStep hm (actTail ℓ j τ input) ℓ j = treePrefixStep hm input ℓ j := by
  have hagree : ∀ ℓ' : Fin q, ℓ'.val < ℓ.val → actTail ℓ j τ input ℓ' = input ℓ' := fun ℓ' h ↦ by
    have hne : ℓ' ≠ ℓ := fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h
    simp [actTail, hne]
  have hpref_lvl : treePrefixLevels hm (actTail ℓ j τ input) ℓ.val =
      treePrefixLevels hm input ℓ.val :=
    treePrefixLevels_congr hm ℓ.val hagree
  have hblocks_ℓ : treeBlocks hm (actTail ℓ j τ input) ℓ.val (Nat.le_of_lt ℓ.isLt) =
      treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt) :=
    treeBlocks_congr_lt hm ℓ.val (Nat.le_of_lt ℓ.isLt) hagree
  have htake_eq : (treeLevelReqs hm (actTail ℓ j τ input) ℓ).take j.val =
      (treeLevelReqs hm input ℓ).take j.val := by
    refine List.ext_getElem (by simp [treeLevelReqs_length]) fun i hi₁ hi₂ ↦ ?_
    rw [List.length_take] at hi₁
    have hi_lt : i < j.val := lt_of_lt_of_le hi₁ (min_le_left _ _)
    rw [List.getElem_take, List.getElem_take, treeLevelReqs_getElem, treeLevelReqs_getElem]
    have hact : actTail ℓ j τ input ℓ =
        (embedTailPerm (2 ^ (q - ℓ.val)) (2 * j.val)
          (by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega) τ).trans (input ℓ) := by
      simp [actTail]
    have h0 : actTail ℓ j τ input ℓ ⟨2 * i, by
        have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩ =
        input ℓ ⟨2 * i, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩ := by
      rw [hact, Equiv.trans_apply]; congr 1
      simp [embedTailPerm, show 2 * i < 2 * j.val by omega]
    have h1 : actTail ℓ j τ input ℓ ⟨2 * i + 1, by
        have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩ =
        input ℓ ⟨2 * i + 1, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩ := by
      rw [hact, Equiv.trans_apply]; congr 1
      simp [embedTailPerm, show 2 * i + 1 < 2 * j.val by omega]
    exact treeReq_congr hm ℓ ⟨i, by have := j.isLt; omega⟩ hblocks_ℓ h0 h1
  rw [treePrefixStep_eq_append, treePrefixStep_eq_append, hpref_lvl, htake_eq]

/-- Decomposition of `expectedCostDist μ (treeReqs hm input)` into the sum of single-step expected
costs across all levels `ℓ` and merge indices `j`. -/
private theorem expectedCost_treeReqs_eq_sum {P : Problem} {n q : ℕ}
    (hreq : P.Req = (Fin n × Fin n)) (B : BehavioralStrategy P) (s₀ : P.State)
    (hm : 2 ^ q ≤ n) (input : TreeInput q) :
    B.expectedCost s₀ (hreq ▸ treeReqs hm input) =
      ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
        ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hreq ▸ treePrefixStep hm input ℓ j)) m *
          B.stepExpectedCost m (hreq ▸ treeReq hm input ℓ j) := by
  cases P
  dsimp only at hreq
  subst hreq
  rw [BehavioralStrategy.expectedCost, ← BehavioralStrategy.expectedCostDist_pure]
  -- General decomposition for `expectedCostDist μ (ls.flatMap f)`:
  have hstep_list : ∀ (μ : PMF B.Mem) (ls : List (Fin n × Fin n)),
      B.expectedCostDist μ ls =
        ∑ i : Fin ls.length,
          ∑' m, (B.runMemDist μ (ls.take i.val)) m * B.stepExpectedCost m (ls[i.val]'i.isLt) := by
    intro μ ls
    induction ls generalizing μ with
    | nil =>
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
      exact B.expectedCostDist_nil μ
    | cons r rs ih =>
      rw [BehavioralStrategy.expectedCostDist_cons, ih]
      change _ = ∑ i : Fin (rs.length + 1),
        ∑' m, (B.runMemDist μ ((r :: rs).take i.val)) m *
          B.stepExpectedCost m ((r :: rs)[i.val]'i.isLt)
      rw [Fin.sum_univ_succ]
      simp only [List.take_zero, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.take_succ_cons, List.getElem_cons_succ]
      rw [B.runMemDist_nil]
      simp_rw [B.runMemDist_cons]
  have hflat : ∀ (μ : PMF B.Mem) (k : ℕ) (hk : k ≤ q),
      B.expectedCostDist μ (treePrefixLevels hm input k) =
        ∑ ℓ ∈ (Finset.univ.filter fun ℓ : Fin q ↦ ℓ.val < k),
          ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
            ∑' m, (B.runMemDist μ (treePrefixStep hm input ℓ j)) m *
              B.stepExpectedCost m (treeReq hm input ℓ j) := by
    intro μ k
    induction k with
    | zero =>
      intro _
      simp only [treePrefixLevels_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      exact B.expectedCostDist_nil μ
    | succ k ih =>
      intro hk
      set ℓ₀ : Fin q := ⟨k, by omega⟩
      have hpref : treePrefixLevels hm input (k + 1) =
          treePrefixLevels hm input k ++ treeLevelReqs hm input ℓ₀ :=
        treePrefixLevels_succ hm input (by omega)
      rw [hpref, BehavioralStrategy.expectedCostDist_append, ih (by omega), hstep_list]
      have hfilt : (Finset.univ.filter fun ℓ : Fin q ↦ ℓ.val < k + 1) =
          insert ℓ₀ (Finset.univ.filter fun ℓ : Fin q ↦ ℓ.val < k) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ℓ₀]; omega
      have hnotmem : ℓ₀ ∉ (Finset.univ.filter fun ℓ : Fin q ↦ ℓ.val < k) := by simp [ℓ₀]
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
      congr 1
      have hlen : (treeLevelReqs hm input ℓ₀).length = 2 ^ (q - (ℓ₀.val + 1)) :=
        treeLevelReqs_length hm input ℓ₀
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, hlen ▸ i.isLt⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by
          have hv := congr_arg (Fin.val (n := 2 ^ (q - (ℓ₀.val + 1)))) h
          exact hv))
        (fun j _ ↦ ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ ↦ ?_
      rw [treePrefixStep_eq_append]
      congr 1; funext m
      rw [B.runMemDist_append]
      rw [treeLevelReqs_getElem hm input ℓ₀ i.val i.isLt]
  have hfull : treePrefixLevels hm input q = treeReqs hm input :=
    treePrefixLevels_full hm input
  rw [← hfull, hflat (PMF.pure (B.init s₀)) q le_rfl]
  refine Finset.sum_congr (by ext ℓ; simp) fun _ _ ↦ rfl

/-- Unified behavioral lower bound on the sum of expected costs across all `input : TreeInput q`
for BOTH `cliqueProblem n` and `lineProblem n`! -/
private theorem behavioral_treeInput_sum_ge {n q : ℕ} (hm : 2 ^ q ≤ n) (hq : 2 ≤ q)
    {P : Problem} (hSt : P.State = (SimpleGraph (Fin n) × Equiv.Perm (Fin n)))
    (hReq : P.Req = (Fin n × Fin n))
    (hstepCost : ∀ s r s', P.stepCost s r s' = kendallDist (hSt ▸ s).2 (hSt ▸ s').2)
    (hcontig_pre : ∀ (B : BehavioralStrategy P) (input : TreeInput q) (ℓ : Fin q)
        (j : Fin (2 ^ (q - (ℓ.val + 1))))
        (m : B.Mem), m ∈ (B.runMemDist (PMF.pure (B.init (hSt.symm ▸ (⊥, 1))))
          (hReq ▸ treePrefixStep hm input ℓ j)).support →
        ∀ u : Fin (2 ^ (q - ℓ.val)), 2 * j.val ≤ u.val →
          IsContiguous (hSt ▸ B.project m).2
            (treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt) (input ℓ u)).toFinset)
    (hcontig_post : ∀ (B : BehavioralStrategy P) (input : TreeInput q) (ℓ : Fin q)
        (j : Fin (2 ^ (q - (ℓ.val + 1))))
        (m : B.Mem), m ∈ (B.runMemDist (PMF.pure (B.init (hSt.symm ▸ (⊥, 1))))
          (hReq ▸ treePrefixStep hm input ℓ j)).support →
        ∀ m' ∈ (B.step m (hReq ▸ treeReq hm input ℓ j)).support,
          IsContiguous (hSt ▸ B.project m').2
            ((treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt)
                (input ℓ ⟨2 * j.val,
                  by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)).toFinset ∪
             (treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt)
                (input ℓ ⟨2 * j.val + 1,
                  by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)).toFinset))
    (B : BehavioralStrategy P) :
    ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
      12 * ∑ input : TreeInput q,
        B.expectedCost (hSt.symm ▸ ((⊥ : SimpleGraph (Fin n)), (1 : Equiv.Perm (Fin n))))
          (hReq ▸ treeReqs hm input) := by
  set s₀ : P.State := hSt.symm ▸ ((⊥ : SimpleGraph (Fin n)), (1 : Equiv.Perm (Fin n)))
  -- Step 1: For each `(ℓ, j)`, prove `3 * ∑ stepCost ≥ |TreeInput q| * (r - 2) * s^2`:
  have hstep_bound : ∀ (ℓ : Fin q) (j : Fin (2 ^ (q - (ℓ.val + 1)))),
      let r := 2 ^ (q - ℓ.val) - 2 * j.val
      let s := 2 ^ ℓ.val
      ((Fintype.card (TreeInput q) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞) ≤
        3 * ∑ input : TreeInput q,
          ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
            B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j) := by
    intro ℓ j
    dsimp only
    set M := 2 ^ (q - ℓ.val)
    set r := M - 2 * j.val
    set s := 2 ^ ℓ.val
    have hr2 : 2 ≤ r := by
      have := j.isLt; have hM := pow_sub_eq_two_mul ℓ.isLt; omega
    have hcard_r_pos : 0 < Fintype.card (Equiv.Perm (Fin r)) := Fintype.card_pos
    -- Multiply both sides by `r! = Fintype.card (Equiv.Perm (Fin r))`:
    suffices hmul : ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) *
        ((Fintype.card (TreeInput q) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞) ≤
        ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) *
          (3 * ∑ input : TreeInput q,
            ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
              B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j)) by
      have hne0 : ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_r_pos)
      have hnetop : ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      exact ennreal_le_of_mul_le_mul_left hne0 hnetop hmul
    -- Rewrite RHS by averaging over `actTail ℓ j τ` for `τ : Equiv.Perm (Fin r)`:
    have hrhs_eq :
        ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) *
          (∑ input : TreeInput q,
            ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
              B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j)) =
        ∑ input : TreeInput q,
          ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
            ∑ τ : Equiv.Perm (Fin r),
              B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
      calc ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) *
              ∑ input : TreeInput q,
                ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
                  B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j)
          = ∑ τ : Equiv.Perm (Fin r),
              ∑ input : TreeInput q,
                ∑' m, (B.runMemDist (PMF.pure (B.init s₀))
                    (hReq ▸ treePrefixStep hm (actTail ℓ j τ input) ℓ j)) m *
                  B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
            rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            exact (Fintype.sum_equiv (actTail ℓ j τ) _ _ fun _ ↦ rfl).symm
        _ = ∑ input : TreeInput q, ∑ τ : Equiv.Perm (Fin r),
              ∑' m, (B.runMemDist (PMF.pure (B.init s₀))
                  (hReq ▸ treePrefixStep hm input ℓ j)) m *
                B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun input _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [treePrefixStep_actTail hm input ℓ j τ]
        _ = _ := by
            refine Finset.sum_congr rfl fun input _ ↦ ?_
            rw [← ennreal_tsum_finset_sum]
            refine tsum_congr fun m ↦ ?_
            rw [← Finset.mul_sum]
    rw [mul_left_comm ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) 3, hrhs_eq, Finset.mul_sum]
    -- Now bound pointwise for each `input : TreeInput q` and each `m ∈ μ_pre.support`:
    have hinner : ∀ input : TreeInput q,
        ((Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞) ≤
          3 * ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
            ∑ τ : Equiv.Perm (Fin r),
              B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
      intro input
      set μ := B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)
      rw [← ENNReal.tsum_mul_left]
      calc ((Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞)
          = ∑' m, μ m * ((Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' m, 3 * (μ m * ∑ τ : Equiv.Perm (Fin r),
              B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j)) := by
            refine tsum_le_tsum fun m ↦ ?_
            by_cases hm_s : m ∈ μ.support
            · rw [mul_left_comm 3 (μ m)]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              -- Define the `r` remaining contiguous blocks `U k` of size `s` in `π`:
              set π := (hSt ▸ B.project m).2
              let U : Fin r → Finset (Fin n) := fun k ↦
                (treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt)
                  (input ℓ ⟨2 * j.val + k.val, by have := k.isLt; omega⟩)).toFinset
              have hU_nd := (treeBlocks_nodup_and_disjoint hm input ℓ.val (Nat.le_of_lt ℓ.isLt)).1
              have hU_disj_l :=
                (treeBlocks_nodup_and_disjoint hm input ℓ.val (Nat.le_of_lt ℓ.isLt)).2.1
              have hU_card : ∀ k : Fin r, (U k).card = s := fun k ↦ by
                dsimp only [U]
                rw [List.toFinset_card_of_nodup (hU_nd _), treeBlocks_length]
              have hU_ne : ∀ k : Fin r, (U k).Nonempty := fun k ↦
                Finset.card_pos.mp (by rw [hU_card k]; positivity)
              have hU_disj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (U k₁) (U k₂) :=
                fun k₁ k₂ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦
                  hU_disj_l _ _ (fun heq ↦ hne (Fin.ext (by
                    have := congr_arg Fin.val ((input ℓ).injective heq)
                    dsimp only at this; omega)))
                    x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
              have hU_contig : ∀ k : Fin r, IsContiguous π (U k) := fun k ↦
                hcontig_pre B input ℓ j m hm_s ⟨2 * j.val + k.val, by have := k.isLt; omega⟩
                  (by dsimp only; omega)
              obtain ⟨ord, hord⟩ := exists_sorted_blocks π U hU_contig hU_ne hU_disj
              -- Bound `stepExpectedCost` for each `τ` via `kendallDist_ge_intervening_blocks_ne`:
              have hτ_bound : ∀ τ : Equiv.Perm (Fin r),
                  (((Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
                      ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) * (s * s) : ℕ) : ℝ≥0∞) ≤
                    B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
                intro τ
                rw [BehavioralStrategy.stepExpectedCost]
                have hagree_lt : ∀ ℓ' : Fin q, ℓ'.val < ℓ.val →
                    actTail ℓ j τ input ℓ' = input ℓ' := fun ℓ' hlt ↦ by
                  have hne : ℓ' ≠ ℓ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
                  simp [actTail, hne]
                have hblocks_eq := treeBlocks_congr_lt hm ℓ.val (Nat.le_of_lt ℓ.isLt) hagree_lt
                have hact_idx : ∀ (b : ℕ) (hb : b < r),
                    actTail ℓ j τ input ℓ ⟨2 * j.val + b, by omega⟩ =
                      input ℓ ⟨2 * j.val + (τ ⟨b, hb⟩).val,
                        by have := (τ ⟨b, hb⟩).isLt; omega⟩ := by
                  intro b hb
                  have hact : actTail ℓ j τ input ℓ =
                      (embedTailPerm M (2 * j.val) (by omega) τ).trans (input ℓ) := by
                    simp [actTail, M]
                  rw [hact, Equiv.trans_apply]; congr 1
                  simp only [embedTailPerm, Equiv.coe_fn_mk,
                    dite_eq_right_of_eq_false (eq_false (by omega : ¬ 2 * j.val + b < 2 * j.val))]
                  ext; dsimp only
                  have hsub : (⟨2 * j.val + b - 2 * j.val, by omega⟩ : Fin r) = ⟨b, hb⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hsub]
                have hm_supp_τ : m ∈ (B.runMemDist (PMF.pure (B.init s₀))
                    (hReq ▸ treePrefixStep hm (actTail ℓ j τ input) ℓ j)).support := by
                  rwa [treePrefixStep_actTail hm input ℓ j τ]
                set p₁ := ord.symm (τ ⟨0, by omega⟩)
                set p₂ := ord.symm (τ ⟨1, by omega⟩)
                have hp_ne : p₁ ≠ p₂ := fun h ↦ by
                  have := τ.injective (ord.symm.injective h)
                  exact absurd (congr_arg Fin.val this) (by dsimp only; omega)
                calc (((Int.natAbs ((p₁.val : ℤ) - (p₂.val : ℤ)) - 1) * (s * s) : ℕ) : ℝ≥0∞)
                    = ∑' m', (B.step m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j)) m' *
                        (((Int.natAbs ((p₁.val : ℤ) - (p₂.val : ℤ)) - 1) *
                          (s * s) : ℕ) : ℝ≥0∞) := by
                      rw [ENNReal.tsum_mul_right, (B.step m _).tsum_coe, one_mul]
                  _ ≤ ∑' m', (B.step m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j)) m' *
                        (P.stepCost (B.project m) (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j)
                          (B.project m') : ℝ≥0∞) := by
                      refine tsum_le_tsum fun m' ↦ ?_
                      by_cases hm' :
                          m' ∈ (B.step m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j)).support
                      · refine mul_le_mul_of_nonneg_left ?_ zero_le
                        rw [hstepCost]
                        have hpost := hcontig_post B (actTail ℓ j τ input) ℓ j m hm_supp_τ m' hm'
                        have hU1 : (treeBlocks hm (actTail ℓ j τ input) ℓ.val (Nat.le_of_lt ℓ.isLt)
                            (actTail ℓ j τ input ℓ ⟨2 * j.val, by
                              have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)).toFinset =
                            U (ord p₁) := by
                          have h0 := hact_idx 0 (by omega)
                          simp only [add_zero] at h0
                          rw [hblocks_eq, h0]; simp [U, p₁]
                        have hU2 : (treeBlocks hm (actTail ℓ j τ input) ℓ.val (Nat.le_of_lt ℓ.isLt)
                            (actTail ℓ j τ input ℓ ⟨2 * j.val + 1, by
                              have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)).toFinset =
                            U (ord p₂) := by
                          have h1 := hact_idx 1 (by omega)
                          rw [hblocks_eq, h1]; simp [U, p₂]
                        rw [hU1, hU2] at hpost
                        exact_mod_cast kendallDist_ge_intervening_blocks_ne hU_card hU_disj hord
                          hp_ne hpost
                      · rw [(PMF.apply_eq_zero_iff _ m').mpr hm', zero_mul, zero_mul]
              -- Sum `hτ_bound` over all `τ : Equiv.Perm (Fin r)` and apply `sum_perm_gap`:
              have hgap := sum_perm_gap hr2 ord
              have hnat : Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) =
                  3 * ∑ τ : Equiv.Perm (Fin r),
                    (Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
                      ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) * (s * s) := by
                rw [← Finset.sum_mul, ← mul_assoc (3 : ℕ), hgap, mul_assoc]
              calc ((Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞)
                  = 3 * ∑ τ : Equiv.Perm (Fin r),
                      (((Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
                        ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) * (s * s) : ℕ) : ℝ≥0∞) := by
                    rw [hnat, Nat.cast_mul, Nat.cast_sum]; rfl
                _ ≤ 3 * ∑ τ : Equiv.Perm (Fin r),
                      B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) := by
                    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hτ_bound τ) zero_le
            · rw [(PMF.apply_eq_zero_iff μ m).mpr hm_s, zero_mul, zero_mul, mul_zero]
    calc ((Fintype.card (Equiv.Perm (Fin r)) : ℕ) : ℝ≥0∞) *
            ((Fintype.card (TreeInput q) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞)
        = ∑ _input : TreeInput q,
            ((Fintype.card (Equiv.Perm (Fin r)) * ((r - 2) * (s * s)) : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ input : TreeInput q,
            3 * ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
              ∑ τ : Equiv.Perm (Fin r),
                B.stepExpectedCost m (hReq ▸ treeReq hm (actTail ℓ j τ input) ℓ j) :=
          Finset.sum_le_sum fun input _ ↦ hinner input
  -- Step 2: Sum `hstep_bound` over all `ℓ : Fin q` and `j : Fin (2 ^ (q - (ℓ + 1)))`:
  have hsum_steps :
      ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
        ((Fintype.card (TreeInput q) *
          ((2 ^ (q - ℓ.val) - 2 * j.val - 2) * (2 ^ ℓ.val * 2 ^ ℓ.val)) : ℕ) : ℝ≥0∞) ≤
      3 * ∑ input : TreeInput q, B.expectedCost s₀ (hReq ▸ treeReqs hm input) := by
    calc ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
            ((Fintype.card (TreeInput q) *
              ((2 ^ (q - ℓ.val) - 2 * j.val - 2) * (2 ^ ℓ.val * 2 ^ ℓ.val)) : ℕ) : ℝ≥0∞)
        ≤ ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
            3 * ∑ input : TreeInput q,
              ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
                B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j) :=
          Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun j _ ↦ hstep_bound ℓ j
      _ = 3 * ∑ input : TreeInput q, ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
            ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
              B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          calc ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))), ∑ input : TreeInput q,
                ∑' m, (B.runMemDist (PMF.pure (B.init s₀)) (hReq ▸ treePrefixStep hm input ℓ j)) m *
                  B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j)
              = ∑ ℓ : Fin q, ∑ input : TreeInput q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
                  ∑' m, (B.runMemDist (PMF.pure (B.init s₀))
                    (hReq ▸ treePrefixStep hm input ℓ j)) m *
                    B.stepExpectedCost m (hReq ▸ treeReq hm input ℓ j) :=
                Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = 3 * ∑ input : TreeInput q, B.expectedCost s₀ (hReq ▸ treeReqs hm input) := by
          congr 1
          refine Finset.sum_congr rfl fun input _ ↦
            (expectedCost_treeReqs_eq_sum hReq B s₀ hm input).symm
  -- Step 3: Exact evaluation of `4 * ∑ ℓ, ∑ j, (M - 2j - 2) * s^2 = m * (m * q - 2 * m + 2)`:
  have halg_sum :
      4 * ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
        (2 ^ (q - ℓ.val) - 2 * j.val - 2) * (2 ^ ℓ.val * 2 ^ ℓ.val) =
      2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2) := by
    have hlevel : ∀ ℓ : Fin q,
        4 * ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
          (2 ^ (q - ℓ.val) - 2 * j.val - 2) * (2 ^ ℓ.val * 2 ^ ℓ.val) =
        2 ^ q * 2 ^ q - 2 * 2 ^ q * 2 ^ ℓ.val := by
      intro ℓ
      set h := 2 ^ (q - (ℓ.val + 1))
      set s := 2 ^ ℓ.val
      have hM : 2 ^ (q - ℓ.val) = 2 * h := pow_sub_eq_two_mul ℓ.isLt
      have h2hs : 2 * h * s = 2 ^ q := by
        rw [← hM, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ℓ.isLt)]
      have hj_sum : ∑ j : Fin h, (2 * h - 2 * j.val - 2) = h * (h - 1) := by
        have h1 : ∀ j : Fin h, 2 * h - 2 * j.val - 2 = 2 * (h - 1 - j.val) := fun j ↦ by
          have := j.isLt; omega
        simp_rw [h1, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
        have htri : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, (m - 1 - k) = m * (m - 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m' ihm =>
            rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_zero]
            have hshift : ∑ k ∈ Finset.range m', (m' - k) =
                (∑ k ∈ Finset.range m', (m' - 1 - k)) + m' := by
              have h2 : ∑ k ∈ Finset.range m', (m' - k) =
                  ∑ k ∈ Finset.range m', ((m' - 1 - k) + 1) :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have := Finset.mem_range.mp hk; omega
              rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                mul_one]
            rw [hshift, mul_add, ihm]
            cases m' with
            | zero => simp
            | succ m'' => simp only [Nat.add_sub_cancel]; ring
        exact htri h
      simp_rw [hM, ← Finset.sum_mul, hj_sum]
      have hh1 : 1 ≤ h := Nat.one_le_pow _ 2 (by omega)
      have hhs_le : s ≤ h * s := Nat.le_mul_of_pos_left s (by omega)
      have hle_q : 2 * 2 ^ q * s ≤ 2 ^ q * 2 ^ q := by
        have hs_le : 2 * s ≤ 2 ^ q := by
          have : ℓ.val + 1 ≤ q := ℓ.isLt
          calc 2 * s = 2 ^ (ℓ.val + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) this
        calc 2 * 2 ^ q * s = 2 ^ q * (2 * s) := by ring
          _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_left _ hs_le
      zify [hhs_le, hh1, hle_q] at h2hs ⊢
      nlinarith
    rw [Finset.mul_sum]
    simp_rw [hlevel]
    have hgeom : ∑ ℓ : Fin q, 2 ^ ℓ.val = 2 ^ q - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have haux : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k' ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by omega)
          omega
      exact haux q
    have hle_each : ∀ ℓ : Fin q, 2 * 2 ^ q * 2 ^ ℓ.val ≤ 2 ^ q * 2 ^ q := fun ℓ ↦ by
      have hs_le : 2 * 2 ^ ℓ.val ≤ 2 ^ q := by
        calc 2 * 2 ^ ℓ.val = 2 ^ (ℓ.val + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) ℓ.isLt
      calc 2 * 2 ^ q * 2 ^ ℓ.val = 2 ^ q * (2 * 2 ^ ℓ.val) := by ring
        _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_left _ hs_le
    have hsub_sum :
        (∑ ℓ : Fin q, (2 ^ q * 2 ^ q - 2 * 2 ^ q * 2 ^ ℓ.val)) +
          ∑ ℓ : Fin q, 2 * 2 ^ q * 2 ^ ℓ.val =
        ∑ _ℓ : Fin q, 2 ^ q * 2 ^ q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hle_each ℓ)
    rw [← Finset.mul_sum, hgeom] at hsub_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsub_sum
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have h2 : 2 * 2 ^ q ≤ 2 ^ q * q := by nlinarith
    zify [h1, h2] at hsub_sum ⊢
    linarith
  calc ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞)
      = 4 * ∑ ℓ : Fin q, ∑ j : Fin (2 ^ (q - (ℓ.val + 1))),
          ((Fintype.card (TreeInput q) *
            ((2 ^ (q - ℓ.val) - 2 * j.val - 2) * (2 ^ ℓ.val * 2 ^ ℓ.val)) : ℕ) : ℝ≥0∞) := by
        have hcast := congr_arg (Nat.cast : ℕ → ℝ≥0∞) halg_sum
        rw [Nat.cast_mul, Nat.cast_sum] at hcast
        simp_rw [Nat.cast_sum] at hcast
        rw [Nat.cast_mul, ← hcast, mul_left_comm]
        congr 1
        simp_rw [Nat.cast_mul, Finset.mul_sum]
    _ ≤ 4 * (3 * ∑ input : TreeInput q, B.expectedCost s₀ (hReq ▸ treeReqs hm input)) :=
        mul_le_mul_of_nonneg_left hsum_steps zero_le
    _ = 12 * ∑ input : TreeInput q, B.expectedCost s₀ (hReq ▸ treeReqs hm input) := by
        rw [← mul_assoc]; norm_num

/-- Arithmetic core for `q ≥ 2`, `m = 2 ^ q`: `16 · (m q - 2 m + 2) ≥ 3 · (m - 1) · (q + 1)`. -/
private theorem log_lower_bound_ratio_arith {q : ℕ} (hq : 2 ≤ q) :
    3 * (2 ^ q - 1) * (q + 1) ≤ 16 * (2 ^ q * q - 2 * 2 ^ q + 2) := by
  have hm4 : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
  have h1 : 2 * 2 ^ q ≤ 2 ^ q * q := by nlinarith
  zify [hm4, (show 1 ≤ 2 ^ q by omega), h1]
  by_cases hq2 : q = 2
  · subst hq2; norm_num
  · have hq3 : (3 : ℤ) ≤ (q : ℤ) := by omega
    have hm_pos : (4 : ℤ) ≤ (2 : ℤ) ^ q := by exact_mod_cast hm4
    nlinarith

private theorem behavioral_treeInput_sum_ge_cliques {n q : ℕ} (hm : 2 ^ q ≤ n) (hq : 2 ≤ q)
    (B : BehavioralStrategy (cliqueProblem n)) :
    ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
      12 * ∑ input : TreeInput q, B.expectedCost (⊥, 1) (treeReqs hm input) := by
  refine behavioral_treeInput_sum_ge hm hq rfl rfl (fun _ _ _ ↦ rfl) ?_ ?_ B
  · intro B' input ℓ j m hm_s u hu
    have haux_min : (B'.project m).1 = cliqueGraphAfter ⊥ (treePrefixStep hm input ℓ j) ∧
        IsMinLA (B'.project m).1 (B'.project m).2 := by
      have haux : ∀ (μ : PMF B'.Mem) (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          (∀ m ∈ μ.support, B'.ValidMem m ∧ (B'.project m).1 = G ∧ IsMinLA G (B'.project m).2) →
          ∀ m ∈ (B'.runMemDist μ ls).support,
            B'.ValidMem m ∧ (B'.project m).1 = cliqueGraphAfter G ls ∧
              IsMinLA (cliqueGraphAfter G ls) (B'.project m).2 := by
        intro μ G ls
        induction ls generalizing μ G with
        | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro hμ
          rw [BehavioralStrategy.runMemDist_cons, cliqueGraphAfter_cons]
          refine ih _ _ fun m' hm' ↦ ?_
          rw [PMF.mem_support_bind_iff] at hm'
          obtain ⟨m₀, hm₀, hm'_s⟩ := hm'
          obtain ⟨hvm, hG, hmin⟩ := hμ m₀ hm₀
          have hvs := B'.valid_step r hvm m' hm'_s
          refine ⟨hvs.1, hvs.2.2.1.trans (hG ▸ rfl), ?_⟩
          by_cases hnr : ¬ G.Reachable r.1 r.2
          · have h1 := hvs.2.2.2.1 (hG.symm ▸ hnr)
            rw [hvs.2.2.1, hG] at h1; exact h1
          · have hr : G.Reachable r.1 r.2 := not_not.mp hnr
            have h2 := hvs.2.2.2.2 (hG.symm ▸ hr)
            rw [cliqueMergeStep_of_reachable hr, h2]; exact hmin
      have hinit := B'.valid_init (s₀ := (⊥, 1)) rfl
      have h := haux (PMF.pure (B'.init (⊥, 1))) ⊥ _ (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha
        subst a; rw [hinit.2]; exact ⟨hinit.1, rfl, isMinLA_bot 1⟩) m hm_s
      exact ⟨h.2.1, h.2.1 ▸ h.2.2⟩
    have hcl : IsCliqueGraph (B'.project m).1 := by
      rw [haux_min.1]
      have : ∀ (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          IsCliqueGraph G → IsCliqueGraph (cliqueGraphAfter G ls) := fun G ls ↦ by
        induction ls generalizing G with
        | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro h; rw [cliqueGraphAfter_cons]; exact ih _ (isCliqueGraph_cliqueMergeStep h r)
      exact this ⊥ _ isCliqueGraph_bot
    set L := treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt) (input ℓ u)
    have hpos : 0 < L.length := by rw [treeBlocks_length]; positivity
    have hcomp := (treePrefixStep_components hm input ℓ j).1 u hu
    have hceq : L.toFinset = compFinset (B'.project m).1 (L[0]'hpos) := by
      rw [haux_min.1, (hcomp.2 (L[0]'hpos) (List.getElem_mem hpos))]
    rw [hceq]
    exact (isMinLA_cliqueGraph_iff hcl (B'.project m).2).mp haux_min.2 _
      (compFinset_mem_components _ _)
  · intro B' input ℓ j m hm_s m' hm'
    have hvm : B'.ValidMem m := B'.validMem_runMemDist
      (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha; subst a
        exact (B'.valid_init (s₀ := (⊥, 1)) rfl).1) _ m hm_s
    have hG_pre : (B'.project m).1 = cliqueGraphAfter ⊥ (treePrefixStep hm input ℓ j) := by
      have haux : ∀ (μ : PMF B'.Mem) (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          (∀ a ∈ μ.support, B'.ValidMem a ∧ (B'.project a).1 = G) →
          ∀ a ∈ (B'.runMemDist μ ls).support,
            B'.ValidMem a ∧ (B'.project a).1 = cliqueGraphAfter G ls := by
        intro μ G ls
        induction ls generalizing μ G with
        | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro hμ
          rw [BehavioralStrategy.runMemDist_cons, cliqueGraphAfter_cons]
          refine ih _ _ fun a' ha' ↦ ?_
          rw [PMF.mem_support_bind_iff] at ha'
          obtain ⟨a, ha, ha'_s⟩ := ha'
          have hvs := B'.valid_step r (hμ a ha).1 a' ha'_s
          exact ⟨hvs.1, hvs.2.2.1.trans ((hμ a ha).2 ▸ rfl)⟩
      have hinit := B'.valid_init (s₀ := (⊥, 1)) rfl
      exact (haux (PMF.pure (B'.init (⊥, 1))) ⊥ _ (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha; subst a
        exact ⟨hinit.1, by rw [hinit.2]⟩) m hm_s).2
    have hvs := B'.valid_step (treeReq hm input ℓ j) hvm m' hm'
    have hnr := (treePrefixStep_components hm input ℓ j).2.2.1
    have hmin' : IsMinLA (cliqueMergeStep (cliqueGraphAfter ⊥ (treePrefixStep hm input ℓ j))
        (treeReq hm input ℓ j)) (B'.project m').2 := by
      have h1 := hvs.2.2.2.1 (hG_pre.symm ▸ hnr)
      rwa [hvs.2.2.1, hG_pre] at h1
    have hcl' : IsCliqueGraph (cliqueMergeStep (cliqueGraphAfter ⊥ (treePrefixStep hm input ℓ j))
        (treeReq hm input ℓ j)) := by
      have : ∀ (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          IsCliqueGraph G → IsCliqueGraph (cliqueGraphAfter G ls) := fun G ls ↦ by
        induction ls generalizing G with
        | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro h; rw [cliqueGraphAfter_cons]; exact ih _ (isCliqueGraph_cliqueMergeStep h r)
      exact isCliqueGraph_cliqueMergeStep (this ⊥ _ isCliqueGraph_bot) _
    set LA := treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt)
      (input ℓ ⟨2 * j.val, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)
    have hpos : 0 < LA.length := by rw [treeBlocks_length]; positivity
    have hceq :=
      (treePrefixStep_components hm input ℓ j).2.2.2.2 (LA[0]'hpos) (List.getElem_mem hpos)
    rw [← hceq]
    exact (isMinLA_cliqueGraph_iff hcl' (B'.project m').2).mp hmin' _
      (compFinset_mem_components _ _)

private theorem behavioral_treeInput_sum_ge_lines {n q : ℕ} (hm : 2 ^ q ≤ n) (hq : 2 ≤ q)
    (B : BehavioralStrategy (lineProblem n)) :
    ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
      12 * ∑ input : TreeInput q, B.expectedCost (⊥, 1) (treeReqs hm input) := by
  refine behavioral_treeInput_sum_ge hm hq rfl rfl (fun _ _ _ ↦ rfl) ?_ ?_ B
  · intro B' input ℓ j m hm_s u hu
    have haux_min : (B'.project m).1 = lineGraphAfter ⊥ (treePrefixStep hm input ℓ j) ∧
        IsMinLA (B'.project m).1 (B'.project m).2 := by
      have haux : ∀ (μ : PMF B'.Mem) (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          (∀ a ∈ μ.support, B'.ValidMem a ∧ (B'.project a).1 = G ∧ IsMinLA G (B'.project a).2) →
          ∀ a ∈ (B'.runMemDist μ ls).support,
            B'.ValidMem a ∧ (B'.project a).1 = lineGraphAfter G ls ∧
              IsMinLA (lineGraphAfter G ls) (B'.project a).2 := by
        intro μ G ls
        induction ls generalizing μ G with
        | nil => intro h; rw [lineGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro hμ
          rw [BehavioralStrategy.runMemDist_cons, lineGraphAfter_cons]
          refine ih _ _ fun a' ha' ↦ ?_
          rw [PMF.mem_support_bind_iff] at ha'
          obtain ⟨a, ha, ha'_s⟩ := ha'
          obtain ⟨hvm, hG, hmin⟩ := hμ a ha
          have hvs := B'.valid_step r hvm a' ha'_s
          refine ⟨hvs.1, hvs.2.2.1.trans (hG ▸ rfl), ?_⟩
          by_cases hval : IsValidLineMerge G r
          · have h1 := hvs.2.2.2.1 (hG.symm ▸ hval)
            rw [hvs.2.2.1, hG] at h1; exact h1
          · have h2 := hvs.2.2.2.2 (hG.symm ▸ hval)
            rw [lineMergeStep_of_not_valid hval, h2]; exact hmin
      have hinit := B'.valid_init (s₀ := (⊥, 1)) rfl
      have h := haux (PMF.pure (B'.init (⊥, 1))) ⊥ _ (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha
        subst a; rw [hinit.2]; exact ⟨hinit.1, rfl, isMinLA_bot 1⟩) m hm_s
      exact ⟨h.2.1, h.2.1 ▸ h.2.2⟩
    have hln : IsLineGraph (B'.project m).1 := by
      rw [haux_min.1]
      have : ∀ (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          IsLineGraph G → IsLineGraph (lineGraphAfter G ls) := fun G ls ↦ by
        induction ls generalizing G with
        | nil => intro h; rw [lineGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
      exact this ⊥ _ isLineGraph_bot
    set L := treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt) (input ℓ u)
    have hpos : 0 < L.length := by rw [treeBlocks_length]; positivity
    have hcomp := (treePrefixStep_components hm input ℓ j).1 u hu
    have hceq : L.toFinset = compFinset (B'.project m).1 (L[0]'hpos) := by
      rw [haux_min.1, (hcomp.1 (L[0]'hpos) (List.getElem_mem hpos))]
    rw [hceq]
    exact isMinLA_lineGraph_contiguous hln haux_min.2 (compFinset_mem_components _ _)
  · intro B' input ℓ j m hm_s m' hm'
    have hvm : B'.ValidMem m := B'.validMem_runMemDist
      (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha; subst a
        exact (B'.valid_init (s₀ := (⊥, 1)) rfl).1) _ m hm_s
    have hG_pre : (B'.project m).1 = lineGraphAfter ⊥ (treePrefixStep hm input ℓ j) := by
      have haux : ∀ (μ : PMF B'.Mem) (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          (∀ a ∈ μ.support, B'.ValidMem a ∧ (B'.project a).1 = G) →
          ∀ a ∈ (B'.runMemDist μ ls).support,
            B'.ValidMem a ∧ (B'.project a).1 = lineGraphAfter G ls := by
        intro μ G ls
        induction ls generalizing μ G with
        | nil => intro h; rw [lineGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro hμ
          rw [BehavioralStrategy.runMemDist_cons, lineGraphAfter_cons]
          refine ih _ _ fun a' ha' ↦ ?_
          rw [PMF.mem_support_bind_iff] at ha'
          obtain ⟨a, ha, ha'_s⟩ := ha'
          have hvs := B'.valid_step r (hμ a ha).1 a' ha'_s
          exact ⟨hvs.1, hvs.2.2.1.trans ((hμ a ha).2 ▸ rfl)⟩
      have hinit := B'.valid_init (s₀ := (⊥, 1)) rfl
      exact (haux (PMF.pure (B'.init (⊥, 1))) ⊥ _ (fun a ha ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha; subst a
        exact ⟨hinit.1, by rw [hinit.2]⟩) m hm_s).2
    have hvs := B'.valid_step (treeReq hm input ℓ j) hvm m' hm'
    have hval := (treePrefixStep_components hm input ℓ j).2.1
    have hmin' : IsMinLA (lineMergeStep (lineGraphAfter ⊥ (treePrefixStep hm input ℓ j))
        (treeReq hm input ℓ j)) (B'.project m').2 := by
      have h1 := hvs.2.2.2.1 (hG_pre.symm ▸ hval)
      rwa [hvs.2.2.1, hG_pre] at h1
    have hln' : IsLineGraph (lineMergeStep (lineGraphAfter ⊥ (treePrefixStep hm input ℓ j))
        (treeReq hm input ℓ j)) := by
      have : ∀ (G : SimpleGraph (Fin n)) (ls : List (Fin n × Fin n)),
          IsLineGraph G → IsLineGraph (lineGraphAfter G ls) := fun G ls ↦ by
        induction ls generalizing G with
        | nil => intro h; rw [lineGraphAfter_nil]; exact h
        | cons r ls ih =>
          intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
      exact isLineGraph_lineMergeStep (this ⊥ _ isLineGraph_bot) _
    set LA := treeBlocks hm input ℓ.val (Nat.le_of_lt ℓ.isLt)
      (input ℓ ⟨2 * j.val, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩)
    have hpos : 0 < LA.length := by rw [treeBlocks_length]; positivity
    have hceq :=
      (treePrefixStep_components hm input ℓ j).2.2.2.1 (LA[0]'hpos) (List.getElem_mem hpos)
    rw [← hceq]
    exact isMinLA_lineGraph_contiguous hln' hmin' (compFinset_mem_components _ _)

/-! ### Main randomized lower bound theorems (Section 5.1, `main.tex:1039-1041`) -/

private theorem conclude_ratio_from_sums {n q : ℕ} (hn4 : 4 ≤ n) (hq_def : q = Nat.log 2 n)
    (hm : 2 ^ q ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hsum_le : ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
      12 * (ENNReal.ofReal c *
        ∑ input : TreeInput q,
          (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞))) :
    (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c := by
  have hq2 : 2 ≤ q := by
    rw [hq_def]
    exact Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ n)
  have hopt_sum := sum_offline_cost_treeInput hm (by omega : 1 ≤ q)
  have harith := log_lower_bound_ratio_arith hq2
  have hcard_pos : 0 < Fintype.card (TreeInput q) := Fintype.card_pos
  have hm4 : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq2
  -- Combine `hsum_le`, `hopt_sum`, and `harith` to get `(q + 1) ≤ 16 * c`:
  have hmul_ineq :
      ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) : ℕ) : ℝ≥0∞) ≤
      ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) *
        (16 * ENNReal.ofReal c) := by
    have h4opt : (4 : ℝ≥0∞) * ∑ input : TreeInput q,
        (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞) =
        ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) := by
      rw [← hopt_sum]; push_cast; rfl
    have h1 : ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) : ℕ) : ℝ≥0∞) * 3 ≤
        16 * ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) := by
      have hnat : Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) * 3 ≤
          16 * (Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2))) := by
        calc Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) * 3
            = Fintype.card (TreeInput q) * 2 ^ q * (3 * (2 ^ q - 1) * (q + 1)) := by ring
          _ ≤ Fintype.card (TreeInput q) * 2 ^ q * (16 * (2 ^ q * q - 2 * 2 ^ q + 2)) :=
              Nat.mul_le_mul_left _ harith
          _ = 16 * (Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2))) := by ring
      exact_mod_cast hnat
    have h2 : ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) : ℕ) : ℝ≥0∞) * 3 ≤
        ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) *
          (16 * ENNReal.ofReal c) * 3 := by
      calc ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) * (q + 1) : ℕ) : ℝ≥0∞) * 3
          ≤ 16 * ((Fintype.card (TreeInput q) *
              (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) := h1
        _ ≤ 16 * (12 * (ENNReal.ofReal c *
              ∑ input : TreeInput q,
                (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞))) :=
            mul_le_mul_of_nonneg_left hsum_le zero_le
        _ = (4 * ∑ input : TreeInput q,
              (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞)) *
              (16 * ENNReal.ofReal c) * 3 := by ring
        _ = ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) *
              (16 * ENNReal.ofReal c) * 3 := by rw [h4opt]
    exact ennreal_le_of_mul_le_mul_right (by norm_num) (by norm_num) h2
  have hpos_coef : 0 < Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) :=
    Nat.mul_pos hcard_pos (Nat.mul_pos (by omega) (by omega))
  have hcoef_ne0 : ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_coef)
  have hcoef_netop : ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hq1_le : ((q + 1 : ℕ) : ℝ≥0∞) ≤ 16 * ENNReal.ofReal c := by
    rw [Nat.cast_mul] at hmul_ineq
    exact ennreal_le_of_mul_le_mul_left hcoef_ne0 hcoef_netop hmul_ineq
  have hq1_real : ((q + 1 : ℕ) : ℝ) ≤ 16 * c := by
    have h1 : ENNReal.ofReal ((q + 1 : ℕ) : ℝ) ≤ ENNReal.ofReal (16 * c) := by
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num)]
      simpa using hq1_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hlt_pow : n < 2 ^ (q + 1) := hq_def ▸ Nat.lt_pow_succ_log_self (by omega) n
  have hlog_lt : Real.logb 2 (n : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by exact_mod_cast Nat.le_of_lt hlt_pow
    calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (q + 1)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hn_le
      _ = ((q + 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  linarith

/-- **Section 5.1 Theorem (`main.tex:1039-1041`) for behavioral randomized strategies on cliques**:
for every `n ≥ 3`, any `(c, 0)`-competitive `BehavioralStrategy (cliqueProblem n)` satisfies
`(1 / 16) · log₂ n ≤ c` and `(1 / 16) · ln n ≤ c`. -/
theorem behavioral_lower_bound_cliques {n : ℕ} (hn : 3 ≤ n)
    (B : BehavioralStrategy (cliqueProblem n)) {c : ℝ} (hc : 0 ≤ c)
    (hcomp : B.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c ∧ (1 / 16 : ℝ) * Real.log (n : ℝ) ≤ c := by
  suffices hlogb : (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c from
    ⟨hlogb, le_trans (by gcongr; exact log_le_logb_two (by omega)) hlogb⟩
  by_cases hn3 : n = 3
  · subst hn3; exact behavioral_lower_bound_cliques_three B hc hcomp
  · have hn4 : 4 ≤ n := by omega
    set q := Nat.log 2 n
    have hm : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hq2 : 2 ≤ q := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ n)
    have hsum_alg := behavioral_treeInput_sum_ge_cliques hm hq2 B
    have hsum_comp :
        ∑ input : TreeInput q, B.expectedCost (⊥, 1) (treeReqs hm input) ≤
          ENNReal.ofReal c * ∑ input : TreeInput q,
            (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun input _ ↦ ?_
      obtain ⟨hv, hcost⟩ := staticCliqueOffStates_valid_and_cost hm input (by omega)
      have h1 := hcomp (⊥, 1) rfl (treeReqs hm input)
        (staticCliqueOffStates ⊥ (treeFinalPerm hm input) (treeReqs hm input)) hv
      rwa [hcost, add_zero] at h1
    exact conclude_ratio_from_sums hn4 rfl hm hc
      (hsum_alg.trans (mul_le_mul_of_nonneg_left hsum_comp zero_le))

/-- **Section 5.1 Theorem (`main.tex:1039-1041`) for behavioral randomized strategies on lines**:
for every `n ≥ 3`, any `(c, 0)`-competitive `BehavioralStrategy (lineProblem n)` satisfies
`(1 / 16) · log₂ n ≤ c` and `(1 / 16) · ln n ≤ c`. -/
theorem behavioral_lower_bound_lines {n : ℕ} (hn : 3 ≤ n)
    (B : BehavioralStrategy (lineProblem n)) {c : ℝ} (hc : 0 ≤ c)
    (hcomp : B.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c ∧ (1 / 16 : ℝ) * Real.log (n : ℝ) ≤ c := by
  suffices hlogb : (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c from
    ⟨hlogb, le_trans (by gcongr; exact log_le_logb_two (by omega)) hlogb⟩
  by_cases hn3 : n = 3
  · subst hn3; exact behavioral_lower_bound_lines_three B hc hcomp
  · have hn4 : 4 ≤ n := by omega
    set q := Nat.log 2 n
    have hm : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hq2 : 2 ≤ q := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ n)
    have hsum_alg := behavioral_treeInput_sum_ge_lines hm hq2 B
    have hsum_comp :
        ∑ input : TreeInput q, B.expectedCost (⊥, 1) (treeReqs hm input) ≤
          ENNReal.ofReal c * ∑ input : TreeInput q,
            (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun input _ ↦ ?_
      obtain ⟨hv, hcost⟩ := staticLineOffStates_valid_and_cost hm input (by omega)
      have h1 := hcomp (⊥, 1) rfl (treeReqs hm input)
        (staticLineOffStates ⊥ (treeFinalPerm hm input) (treeReqs hm input)) hv
      rwa [hcost, add_zero] at h1
    exact conclude_ratio_from_sums hn4 rfl hm hc
      (hsum_alg.trans (mul_le_mul_of_nonneg_left hsum_comp zero_le))

/-- **Section 5.1 Theorem (`main.tex:1039-1041`) for mixed randomized strategies (`RandStrategy`) on
cliques**: for every `n ≥ 3`, any `(c, 0)`-competitive `RandStrategy (cliqueProblem n)` satisfies
`(1 / 16) · log₂ n ≤ c` and `(1 / 16) · ln n ≤ c`. -/
theorem rand_lower_bound_cliques {n : ℕ} (hn : 3 ≤ n)
    (μ : RandStrategy (cliqueProblem n)) {c : ℝ} (hc : 0 ≤ c)
    (hcomp : μ.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c ∧ (1 / 16 : ℝ) * Real.log (n : ℝ) ≤ c := by
  suffices hlogb : (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c from
    ⟨hlogb, le_trans (by gcongr; exact log_le_logb_two (by omega)) hlogb⟩
  by_cases hn3 : n = 3
  · subst hn3
    set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
    set π₁ : Equiv.Perm (Fin 3) := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
    have hnr : ¬ (⊥ : SimpleGraph (Fin 3)).Reachable r.1 r.2 := by
      intro hr; rw [reachable_bot_iff] at hr; simp [r] at hr
    have hv : (cliqueProblem 3).ValidSchedule (⊥, 1) [r] [(cliqueMergeStep ⊥ r, π₁)] :=
      ⟨⟨isCliqueGraph_bot, rfl, fun _ ↦ isMinLA_clique_pair02, fun hr ↦ absurd hr hnr⟩, trivial⟩
    have hcost_off : (cliqueProblem 3).scheduleCost (⊥, 1) [r] [(cliqueMergeStep ⊥ r, π₁)] = 1 := by
      rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
      exact kendallDist_one_swap12
    have hdet_ge : ∀ A : DetStrategy (cliqueProblem 3),
        (1 : ℝ≥0∞) ≤ (A.cost (⊥, 1) [r] : ℝ≥0∞) := by
      intro A
      by_contra hlt
      have h1 : A.cost (⊥, 1) [r] = 0 := by
        have : A.cost (⊥, 1) [r] < 1 := by exact_mod_cast (not_le.mp hlt)
        omega
      have hvalid_init := A.valid_init (s₀ := (⊥, 1)) rfl
      have hvs := (A.valid_step r hvalid_init.1).2
      rw [hvalid_init.2] at hvs
      have hstep0 :
          kendallDist (1 : Equiv.Perm (Fin 3)) (A.project (A.step (A.init (⊥, 1)) r)).2 = 0 := by
        rw [A.cost_eq_costFrom rfl, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil, add_zero,
          hvalid_init.2] at h1
        exact h1
      have heq1 : (A.project (A.step (A.init (⊥, 1)) r)).2 = 1 :=
        (kendallDist_eq_zero_iff.mp hstep0).symm
      have hmin : IsMinLA (cliqueMergeStep ⊥ r) (1 : Equiv.Perm (Fin 3)) := by
        rw [← heq1]; exact hvs.2.1 ▸ hvs.2.2.1 hnr
      have hcontig := (isMinLA_cliqueGraph_iff
        (isCliqueGraph_cliqueMergeStep isCliqueGraph_bot r) 1).mp hmin _
        (compFinset_mem_components _ r.1)
      have h0 : r.1 ∈ compFinset (cliqueMergeStep ⊥ r) r.1 := self_mem_compFinset _ r.1
      have h2 : r.2 ∈ compFinset (cliqueMergeStep ⊥ r) r.1 := by
        rw [mem_compFinset, reachable_cliqueMergeStep_iff hnr]
        exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
      have h1mem := (isContiguous_iff.mp hcontig) r.1 h0 r.2 h2 ⟨1, by omega⟩
        (by simp [r]) (by simp [r])
      rw [mem_compFinset, reachable_cliqueMergeStep_iff hnr] at h1mem
      rcases h1mem with h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [reachable_bot_iff] at h; simp [r] at h)
    have hμ_ge : (1 : ℝ≥0∞) ≤ μ.expectedCost (⊥, 1) [r] := by
      rw [RandStrategy.expectedCost]
      calc (1 : ℝ≥0∞) = ∑' A, μ A * 1 := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' A, μ A * (A.cost (⊥, 1) [r] : ℝ≥0∞) :=
            tsum_le_tsum fun A ↦ mul_le_mul_of_nonneg_left (hdet_ge A) zero_le
    have hcomp_r := hcomp (⊥, 1) rfl [r] [(cliqueMergeStep ⊥ r, π₁)] hv
    rw [hcost_off, Nat.cast_one, mul_one, add_zero] at hcomp_r
    have hc1 : (1 : ℝ) ≤ c := (ENNReal.ofReal_le_ofReal_iff hc).mp
      (by simpa only [ENNReal.ofReal_one] using hμ_ge.trans hcomp_r)
    have hlog : Real.logb 2 (3 : ℝ) ≤ 16 := by
      calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        _ = 16 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    linarith
  · have hn4 : 4 ≤ n := by omega
    set q := Nat.log 2 n
    have hm : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hq2 : 2 ≤ q := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ n)
    have hsum_alg :
        ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
        12 * ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) := by
      calc ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞)
          = ∑' A, μ A * ((Fintype.card (TreeInput q) *
              (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' A, μ A * (12 * ∑ input : TreeInput q,
              (A.cost (⊥, 1) (treeReqs hm input) : ℝ≥0∞)) := by
            refine tsum_le_tsum fun A ↦ mul_le_mul_of_nonneg_left ?_ zero_le
            have h :=
              behavioral_treeInput_sum_ge_cliques hm hq2 (BehavioralStrategy.ofDetStrategy A)
            simpa only [BehavioralStrategy.expectedCost_ofDetStrategy A (s₀ := (⊥, 1)) rfl] using h
        _ = 12 * ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) := by
            simp_rw [mul_left_comm _ (12 : ℝ≥0∞), ENNReal.tsum_mul_left]
            congr 1
            simp_rw [Finset.mul_sum, ennreal_tsum_finset_sum, RandStrategy.expectedCost]
    have hsum_comp :
        ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) ≤
          ENNReal.ofReal c * ∑ input : TreeInput q,
            (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun input _ ↦ ?_
      obtain ⟨hv, hcost⟩ := staticCliqueOffStates_valid_and_cost hm input (by omega)
      have h1 := hcomp (⊥, 1) rfl (treeReqs hm input)
        (staticCliqueOffStates ⊥ (treeFinalPerm hm input) (treeReqs hm input)) hv
      rwa [hcost, add_zero] at h1
    exact conclude_ratio_from_sums hn4 rfl hm hc
      (hsum_alg.trans (mul_le_mul_of_nonneg_left hsum_comp zero_le))

/-- **Section 5.1 Theorem (`main.tex:1039-1041`) for mixed randomized strategies (`RandStrategy`) on
lines**: for every `n ≥ 3`, any `(c, 0)`-competitive `RandStrategy (lineProblem n)` satisfies
`(1 / 16) · log₂ n ≤ c` and `(1 / 16) · ln n ≤ c`. -/
theorem rand_lower_bound_lines {n : ℕ} (hn : 3 ≤ n)
    (μ : RandStrategy (lineProblem n)) {c : ℝ} (hc : 0 ≤ c)
    (hcomp : μ.IsCompetitive (ENNReal.ofReal c) 0) :
    (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c ∧ (1 / 16 : ℝ) * Real.log (n : ℝ) ≤ c := by
  suffices hlogb : (1 / 16 : ℝ) * Real.logb 2 (n : ℝ) ≤ c from
    ⟨hlogb, le_trans (by gcongr; exact log_le_logb_two (by omega)) hlogb⟩
  by_cases hn3 : n = 3
  · subst hn3
    set r : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
    set π₁ : Equiv.Perm (Fin 3) := Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩
    have hval : IsValidLineMerge (⊥ : SimpleGraph (Fin 3)) r := by
      rw [isValidLineMerge_iff]
      refine ⟨fun hr ↦ ?_, by simp, by simp⟩
      rw [reachable_bot_iff] at hr; simp [r] at hr
    have hv : (lineProblem 3).ValidSchedule (⊥, 1) [r] [(lineMergeStep ⊥ r, π₁)] :=
      ⟨⟨isLineGraph_bot, rfl, fun _ ↦ isMinLA_line_pair02, fun hnv ↦ absurd hval hnv⟩, trivial⟩
    have hcost_off : (lineProblem 3).scheduleCost (⊥, 1) [r] [(lineMergeStep ⊥ r, π₁)] = 1 := by
      rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
      exact kendallDist_one_swap12
    have hdet_ge : ∀ A : DetStrategy (lineProblem 3),
        (1 : ℝ≥0∞) ≤ (A.cost (⊥, 1) [r] : ℝ≥0∞) := by
      intro A
      by_contra hlt
      have h1 : A.cost (⊥, 1) [r] = 0 := by
        have : A.cost (⊥, 1) [r] < 1 := by exact_mod_cast (not_le.mp hlt)
        omega
      have hvalid_init := A.valid_init (s₀ := (⊥, 1)) rfl
      have hvs := (A.valid_step r hvalid_init.1).2
      rw [hvalid_init.2] at hvs
      have hstep0 :
          kendallDist (1 : Equiv.Perm (Fin 3)) (A.project (A.step (A.init (⊥, 1)) r)).2 = 0 := by
        rw [A.cost_eq_costFrom rfl, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil, add_zero,
          hvalid_init.2] at h1
        exact h1
      have heq1 : (A.project (A.step (A.init (⊥, 1)) r)).2 = 1 :=
        (kendallDist_eq_zero_iff.mp hstep0).symm
      have hmin : IsMinLA (lineMergeStep ⊥ r) (1 : Equiv.Perm (Fin 3)) := by
        rw [← heq1]; exact hvs.2.1 ▸ hvs.2.2.1 hval
      have hadj : (lineMergeStep (⊥ : SimpleGraph (Fin 3)) r).Adj r.1 r.2 := by
        rw [adj_lineMergeStep_iff hval]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hst := (isMinLA_lineGraph_iff (isLineGraph_lineMergeStep isLineGraph_bot r) 1).mp
        hmin r.1 r.2 hadj
      rw [edgeStretch_eq_one_iff] at hst
      have h0 : ((1 : Equiv.Perm (Fin 3)) r.1).val = 0 := rfl
      have h2 : ((1 : Equiv.Perm (Fin 3)) r.2).val = 2 := rfl
      omega
    have hμ_ge : (1 : ℝ≥0∞) ≤ μ.expectedCost (⊥, 1) [r] := by
      rw [RandStrategy.expectedCost]
      calc (1 : ℝ≥0∞) = ∑' A, μ A * 1 := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' A, μ A * (A.cost (⊥, 1) [r] : ℝ≥0∞) :=
            tsum_le_tsum fun A ↦ mul_le_mul_of_nonneg_left (hdet_ge A) zero_le
    have hcomp_r := hcomp (⊥, 1) rfl [r] [(lineMergeStep ⊥ r, π₁)] hv
    rw [hcost_off, Nat.cast_one, mul_one, add_zero] at hcomp_r
    have hc1 : (1 : ℝ) ≤ c := (ENNReal.ofReal_le_ofReal_iff hc).mp
      (by simpa only [ENNReal.ofReal_one] using hμ_ge.trans hcomp_r)
    have hlog : Real.logb 2 (3 : ℝ) ≤ 16 := by
      calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        _ = 16 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    linarith
  · have hn4 : 4 ≤ n := by omega
    set q := Nat.log 2 n
    have hm : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hq2 : 2 ≤ q := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ n)
    have hsum_alg :
        ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) ≤
        12 * ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) := by
      calc ((Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞)
          = ∑' A, μ A * ((Fintype.card (TreeInput q) *
              (2 ^ q * (2 ^ q * q - 2 * 2 ^ q + 2)) : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' A, μ A * (12 * ∑ input : TreeInput q,
              (A.cost (⊥, 1) (treeReqs hm input) : ℝ≥0∞)) := by
            refine tsum_le_tsum fun A ↦ mul_le_mul_of_nonneg_left ?_ zero_le
            have h := behavioral_treeInput_sum_ge_lines hm hq2 (BehavioralStrategy.ofDetStrategy A)
            simpa only [BehavioralStrategy.expectedCost_ofDetStrategy A (s₀ := (⊥, 1)) rfl] using h
        _ = 12 * ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) := by
            simp_rw [mul_left_comm _ (12 : ℝ≥0∞), ENNReal.tsum_mul_left]
            congr 1
            simp_rw [Finset.mul_sum, ennreal_tsum_finset_sum, RandStrategy.expectedCost]
    have hsum_comp :
        ∑ input : TreeInput q, μ.expectedCost (⊥, 1) (treeReqs hm input) ≤
          ENNReal.ofReal c * ∑ input : TreeInput q,
            (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) : ℝ≥0∞) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun input _ ↦ ?_
      obtain ⟨hv, hcost⟩ := staticLineOffStates_valid_and_cost hm input (by omega)
      have h1 := hcomp (⊥, 1) rfl (treeReqs hm input)
        (staticLineOffStates ⊥ (treeFinalPerm hm input) (treeReqs hm input)) hv
      rwa [hcost, add_zero] at h1
    exact conclude_ratio_from_sums hn4 rfl hm hc
      (hsum_alg.trans (mul_le_mul_of_nonneg_left hsum_comp zero_le))

end Papers.arxiv_2405_15963
