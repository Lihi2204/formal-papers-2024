module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02959.BranchAndCut
public import Papers.arxiv_2407_02959.GeneticAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and End-to-End Intended-Domain Witnesses

This module supplies concrete metric counterexamples establishing the source discrepancies in
`FollowerPreprocessing` (`Algorithm 2`) and `FindHeuristicFolSoln` (`Algorithm 1`) of
Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış (`arXiv:2407.02959`), together with
non-vacuity and sharpness witnesses for fractional `(CC)` separation, depot-membership in `(CC)`,
local search, `GeneticAlgorithm`, and Section 4.1 TSPLIB/FST pseudorandom prize instances.

## Main declarations

- **Algorithm 2 (`FollowerPreprocessing`) metric counterexamples**: `depotPreprocInst`,
  `threeCycleMetricDist`, `threeCycleInst`, `alg2_depot_counterexample`,
  `alg2_nondepot_threeCycle_counterexample`.
- **Algorithm 1 (`FindHeuristicFolSoln`) counterexamples**: `alg1MetricInst`,
  `alg1_integer_threeCycle_counterexample`, `alg1_fractional_fourCycle_counterexample`.
- **`(CC)` separation and depot-sharpness witnesses**: `ccSepInst`, `ccFracX`, `ccFracY`,
  `exists_sec_logical_not_cc_witness`, `fin6MetricInst`, `cc_requires_depot_mem_witness`.
- **Algorithms and Section 4.1 end-to-end witnesses**: `exists_localSearch_and_ga_witness`,
  `exists_tsplib_fst_witness`.

## Source correspondence

Corresponds to Section 2.2 (separation hierarchy between `(Logical)`, `(SEC.2)`, and `(CC)`),
Section 2.3 (`FindHeuristicFolSoln` and `FollowerPreprocessing`), Section 3 (`GeneticAlgorithm`),
and Section 4.1 (`tsplibOIGInstance` and `fstRandomPrize`) of
`IOG.tex`.

## Formalization Notes

Documents and disproves on genuine metric `Fin 4` instances (1) the missing depot exemption and
3-cycle exception in `FollowerPreprocessing` (`IOG.tex`, lines 469–505), and (2) the unmasked raw
prize check $\pi' = \sum_{i \in V_{c'}} p_i$ in `FindHeuristicFolSoln` (`IOG.tex`, lines 449–465)
for both integer and fractional leader vectors.
-/

public section

namespace Papers.arxiv_2407_02959

/-! ### Common concrete Fin 4 cycles and helpers -/

section ConcreteFin4Cycles

/-- Concrete 3-cycle `0 - 1 - 2 - 0` in `K_4`. -/
@[expose] def cyc4012 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Concrete 3-cycle `0 - 1 - 3 - 0` in `K_4`. -/
@[expose] def cyc4013 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Concrete 3-cycle `0 - 2 - 3 - 0` in `K_4`. -/
@[expose] def cyc4023 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Concrete 4-cycle `0 - 1 - 2 - 3 - 0` in `K_4`. -/
@[expose] def cyc40123 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
          (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
            SimpleGraph.Walk.nil))))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Explicit edge set of `cyc4012`. -/
lemma edges_cyc4012 :
    cyc4012.edges = ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 4))) := by
  ext e; simp [cyc4012]

private lemma edges_cyc40123 :
    cyc40123.edges = ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
  ext e; simp [cyc40123]

private lemma tourVertSet_cyc4012 :
    tourVertSet cyc4012 = ({0, 1, 2} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cyc4012,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourVertSet_cyc4013 :
    tourVertSet cyc4013 = ({0, 1, 3} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cyc4013,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourVertSet_cyc4023 :
    tourVertSet cyc4023 = ({0, 2, 3} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cyc4023,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourVertSet_cyc40123 :
    tourVertSet cyc40123 = ({0, 1, 2, 3} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cyc40123,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

end ConcreteFin4Cycles

/-! ### Algorithm 2 (`FollowerPreprocessing`) metric counterexamples -/

section AlgorithmTwoErrata

/-- Uniform unit metric distance on `Sym2 (Fin 4)` (`0` on diagonal, `1` on distinct vertices).
-/
@[expose] def unitMetricDist4 (e : Sym2 (Fin 4)) : ℝ :=
  if e.IsDiag then 0 else 1

/-- 4-vertex metric `OIGInstance` with depot `0`, strictly positive prizes `[1, 2, 3, 4]`,
unit metric distances, `leaderBudget = 1`, and `distBudget = 3`. -/
@[expose] def depotPreprocInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist := unitMetricDist4
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

private lemma unitMetricDist4_non_diag {a b : Fin 4} (hab : a ≠ b) :
    unitMetricDist4 s(a, b) = 1 := by
  dsimp only [unitMetricDist4]
  simp [Sym2.mk_isDiag_iff, hab]

private lemma tourDist_depotPreprocInst (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))) :
    depotPreprocInst.tourDist γ = (γ.length : ℝ) := by
  rw [OIGInstance.tourDist_def, SimpleGraph.SimpleCycle.length_def]
  have hcongr : ∑ e ∈ γ.edges, depotPreprocInst.dist e = ∑ _ ∈ γ.edges, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    dsimp [depotPreprocInst, unitMetricDist4]
    simp only [γ.not_isDiag_of_mem_edges he, ↓reduceIte]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma feasibleTour_depotPreproc_012 : depotPreprocInst.FeasibleTour cyc4012 := by
  refine ⟨by rw [tourVertSet_cyc4012]; decide, ?_⟩
  rw [tourDist_depotPreprocInst]
  have hlen : cyc4012.length = 3 := by simp [cyc4012]
  rw [hlen]; dsimp [depotPreprocInst]; norm_num

private lemma feasibleTour_depotPreproc_023 : depotPreprocInst.FeasibleTour cyc4023 := by
  refine ⟨by rw [tourVertSet_cyc4023]; decide, ?_⟩
  rw [tourDist_depotPreprocInst]
  have hlen : cyc4023.length = 3 := by simp [cyc4023]
  rw [hlen]; dsimp [depotPreprocInst]; norm_num

/-- **Erratum 1(a) — Depot interdiction counterexample to `Algorithm 2`**: on the genuine metric
`Fin 4` instance `depotPreprocInst`, interdicting the depot `zBar = leaderSetInd {0}` is
`LeaderFeasible` with `alg2WSet depotPreprocInst 0 = ∅` and positive follower value `7`. Literal
`PreprocOriginalSpec` forces `y 0 ≤ 0`, contradicting `(SEC.3)` (`y 0 = 1`) so no feasible
`(SEP)` solution or tour satisfies `PreprocOriginalSpec`, whereas `PreprocRepairedSpec` holds on an
optimal `(SEP)` tour. -/
theorem alg2_depot_counterexample :
    (∀ v : Fin 4, depotPreprocInst.dist s(v, v) = 0) ∧
    (∀ u v : Fin 4, u ≠ v → 0 < depotPreprocInst.dist s(u, v)) ∧
    (∀ a b c : Fin 4,
      depotPreprocInst.dist s(a, c) ≤
        depotPreprocInst.dist s(a, b) + depotPreprocInst.dist s(b, c)) ∧
    depotPreprocInst.feasibleTourFinset.Nonempty ∧
    depotPreprocInst.LeaderFeasible (leaderSetInd ({0} : Finset (Fin 4))) ∧
    alg2WSet depotPreprocInst 0 = ∅ ∧
    (¬ ∃ x y, depotPreprocInst.SatisfiesSEPBinary x y ∧
      PreprocOriginalSpec depotPreprocInst (leaderSetInd ({0} : Finset (Fin 4))) x y) ∧
    (¬ ∃ γ, depotPreprocInst.FeasibleTour γ ∧
      PreprocOriginalSpec depotPreprocInst (leaderSetInd ({0} : Finset (Fin 4)))
        (tourEdgeInd γ) (tourVertInd γ)) ∧
    depotPreprocInst.valueFn (leaderSetInd ({0} : Finset (Fin 4))) = 7 ∧
    (∃ γStar, depotPreprocInst.IsOptimalSEP (leaderSetInd ({0} : Finset (Fin 4))) γStar ∧
      PreprocRepairedSpec depotPreprocInst (leaderSetInd ({0} : Finset (Fin 4)))
        (tourEdgeInd γStar) (tourVertInd γStar)) := by
  have hdiag : ∀ v : Fin 4, depotPreprocInst.dist s(v, v) = 0 := fun v ↦ by
    simp [depotPreprocInst, unitMetricDist4]
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < depotPreprocInst.dist s(u, v) := fun u v huv ↦ by
    dsimp [depotPreprocInst]; rw [unitMetricDist4_non_diag huv]; norm_num
  have htri : ∀ a b c : Fin 4,
      depotPreprocInst.dist s(a, c) ≤
        depotPreprocInst.dist s(a, b) + depotPreprocInst.dist s(b, c) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      dsimp [depotPreprocInst, unitMetricDist4] <;> norm_num
  have hft : depotPreprocInst.feasibleTourFinset.Nonempty :=
    ⟨cyc4012, (depotPreprocInst.mem_feasibleTourFinset_iff _).mpr feasibleTour_depotPreproc_012⟩
  have hlead : depotPreprocInst.LeaderFeasible (leaderSetInd ({0} : Finset (Fin 4))) := by
    rw [depotPreprocInst.leaderFeasible_leaderSetInd_iff,
      depotPreprocInst.mem_leaderFeasibleSubsets_iff]
    dsimp [depotPreprocInst]; norm_num
  have hW : alg2WSet depotPreprocInst 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_alg2WSet_iff] at hp
    rcases hp with ⟨hp12, hp10, hp20, hlt⟩
    dsimp [depotPreprocInst] at hlt
    rw [unitMetricDist4_non_diag hp10, unitMetricDist4_non_diag hp20.symm,
      unitMetricDist4_non_diag hp12] at hlt
    norm_num at hlt
  have hnsep : ¬ ∃ x y, depotPreprocInst.SatisfiesSEPBinary x y ∧
      PreprocOriginalSpec depotPreprocInst (leaderSetInd ({0} : Finset (Fin 4))) x y := by
    rintro ⟨x, y, hsep, hspec⟩
    have hz0 : leaderSetInd ({0} : Finset (Fin 4)) 0 = 1 :=
      leaderSetInd_of_mem (Finset.mem_singleton_self 0)
    have hy_le : y 0 ≤ 0 := ((hspec 0 hz0).1 hW)
    have hy_eq : y 0 = 1 := hsep.2.2.2.2.2.2
    linarith
  have hntour : ¬ ∃ γ, depotPreprocInst.FeasibleTour γ ∧
      PreprocOriginalSpec depotPreprocInst (leaderSetInd ({0} : Finset (Fin 4)))
        (tourEdgeInd γ) (tourVertInd γ) := by
    rintro ⟨γ, hγ, hspec⟩
    exact hnsep ⟨tourEdgeInd γ, tourVertInd γ, depotPreprocInst.satisfiesSEPBinary_tourInd hγ,
      hspec⟩
  have hval : depotPreprocInst.valueFn (leaderSetInd ({0} : Finset (Fin 4))) = 7 := by
    have hprof :
        depotPreprocInst.tourProfit (leaderSetInd ({0} : Finset (Fin 4))) cyc4023 = 7 := by
      rw [OIGInstance.tourProfit_def, tourVertSet_cyc4023]
      rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton]
      rw [leaderSetInd_of_mem (by decide), leaderSetInd_of_notMem (by decide),
        leaderSetInd_of_notMem (by decide)]
      dsimp [depotPreprocInst]; norm_num
    refine le_antisymm ?_ (hprof ▸ depotPreprocInst.tourProfit_le_valueFn
      feasibleTour_depotPreproc_023)
    rw [depotPreprocInst.valueFn_le_iff hft]
    intro γ hγ
    rw [OIGInstance.tourProfit_def]
    have hlen_le : γ.length ≤ 3 := by
      have hd : depotPreprocInst.tourDist γ ≤ 3 := hγ.2
      rw [tourDist_depotPreprocInst] at hd
      exact_mod_cast hd
    have hex : ∃ w : Fin 4, w ≠ 0 ∧ w ∉ tourVertSet γ := by
      by_contra h
      push Not at h
      have hall : (Finset.univ : Finset (Fin 4)) ⊆ tourVertSet γ := fun v _ ↦ by
        by_cases hv : v = 0
        · exact hv ▸ hγ.1
        · exact h v hv
      have hcard : 4 ≤ (tourVertSet γ).card := by
        simpa using Finset.card_le_card hall
      rw [card_tourVertSet_eq_length] at hcard
      omega
    rcases hex with ⟨w, hw0, hwnot⟩
    have hw123 : w = 1 ∨ w = 2 ∨ w = 3 := by
      fin_cases w
      · exact absurd rfl hw0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hsub_erase : tourVertSet γ ⊆ (Finset.univ : Finset (Fin 4)).erase w :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, hwnot⟩
    have hsub : ∑ v ∈ tourVertSet γ,
        depotPreprocInst.prize v * (1 - leaderSetInd ({0} : Finset (Fin 4)) v) ≤
        ∑ v ∈ (Finset.univ : Finset (Fin 4)).erase w,
          depotPreprocInst.prize v * (1 - leaderSetInd ({0} : Finset (Fin 4)) v) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun v _ _ ↦ ?_
      exact mul_nonneg (depotPreprocInst.prize_pos v).le
        (sub_nonneg.mpr (isBinaryVec_leaderSetInd _ v).le_one)
    have herase_le : ∑ v ∈ (Finset.univ : Finset (Fin 4)).erase w,
        depotPreprocInst.prize v * (1 - leaderSetInd ({0} : Finset (Fin 4)) v) ≤ 7 := by
      rcases hw123 with rfl | rfl | rfl
      · have hset :
            (Finset.univ : Finset (Fin 4)).erase 1 = ({0, 2, 3} : Finset (Fin 4)) := by decide
        rw [hset, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.sum_singleton, leaderSetInd_of_mem (by decide),
          leaderSetInd_of_notMem (by decide), leaderSetInd_of_notMem (by decide)]
        dsimp [depotPreprocInst]; norm_num
      · have hset :
            (Finset.univ : Finset (Fin 4)).erase 2 = ({0, 1, 3} : Finset (Fin 4)) := by decide
        rw [hset, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.sum_singleton, leaderSetInd_of_mem (by decide),
          leaderSetInd_of_notMem (by decide), leaderSetInd_of_notMem (by decide)]
        dsimp [depotPreprocInst]; norm_num
      · have hset :
            (Finset.univ : Finset (Fin 4)).erase 3 = ({0, 1, 2} : Finset (Fin 4)) := by decide
        rw [hset, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.sum_singleton, leaderSetInd_of_mem (by decide),
          leaderSetInd_of_notMem (by decide), leaderSetInd_of_notMem (by decide)]
        dsimp [depotPreprocInst]; norm_num
    exact hsub.trans herase_le
  exact ⟨hdiag, hpos, htri, hft, hlead, hW, hnsep, hntour, hval,
    exists_isOptimalSEP_preprocRepaired depotPreprocInst hft
      (leaderSetInd ({0} : Finset (Fin 4)))⟩

/-- Metric distance on `Fin 4` assigning `0` on the diagonal, `5` on edges incident to vertex `3`,
and `1` on edges within `{0, 1, 2}`. -/
@[expose] def threeCycleMetricDist (e : Sym2 (Fin 4)) : ℝ :=
  if e.IsDiag then 0 else if (3 : Fin 4) ∈ e then 5 else 1

/-- Metric 4-vertex `OIGInstance` where every feasible follower tour has length `3` and must visit
`{0, 1, 2}`, even when non-depot vertex `1` is interdicted and has `alg2WSet threeCycleInst 1 = ∅`.
-/
@[expose] def threeCycleInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist := threeCycleMetricDist
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

private lemma threeCycleMetricDist_mem3 {u : Fin 4} (hu : u ≠ 3) :
    threeCycleMetricDist s(u, 3) = 5 := by
  dsimp only [threeCycleMetricDist]
  split_ifs with h1 h2
  · exact absurd h1 (Sym2.mk_isDiag_iff.not.mpr hu)
  · rfl
  · exact absurd (Sym2.mem_mk_right u 3) h2

private lemma threeCycleMetricDist_notMem3 {a b : Fin 4} (hab : a ≠ b) (ha : a ≠ 3)
    (hb : b ≠ 3) : threeCycleMetricDist s(a, b) = 1 := by
  dsimp only [threeCycleMetricDist]
  split_ifs with h1 h2
  · exact absurd h1 (Sym2.mk_isDiag_iff.not.mpr hab)
  · rcases Sym2.mem_iff.mp h2 with h3a | h3b
    · exact absurd h3a.symm ha
    · exact absurd h3b.symm hb
  · rfl

private lemma mem_tourVertSet_cyc4012_of_feasible_threeCycle
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))}
    (hγ : threeCycleInst.FeasibleTour γ) : tourVertSet γ = ({0, 1, 2} : Finset (Fin 4)) := by
  classical
  have h3not : (3 : Fin 4) ∉ tourVertSet γ := by
    intro h3
    have hcard_inc : (γ.edges.filter fun e ↦ (3 : Fin 4) ∈ e).card = 2 :=
      γ.card_edges_incident_of_mem ((mem_tourVertSet_iff γ 3).mp h3)
    have hnonneg : ∀ e ∈ γ.edges, 0 ≤ threeCycleInst.dist e := fun e he ↦ by
      dsimp [threeCycleInst, threeCycleMetricDist]
      split_ifs <;> norm_num
    have hle_sum : ∑ e ∈ γ.edges.filter (fun e ↦ (3 : Fin 4) ∈ e), threeCycleInst.dist e ≤
        threeCycleInst.tourDist γ := by
      rw [OIGInstance.tourDist_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ ↦
        hnonneg e he
    have hge10 : 10 ≤ ∑ e ∈ γ.edges.filter (fun e ↦ (3 : Fin 4) ∈ e), threeCycleInst.dist e := by
      have hcongr : ∑ e ∈ γ.edges.filter (fun e ↦ (3 : Fin 4) ∈ e), threeCycleInst.dist e =
          ∑ _ ∈ γ.edges.filter (fun e ↦ (3 : Fin 4) ∈ e), (5 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        dsimp [threeCycleInst, threeCycleMetricDist]
        split_ifs with h1 h2
        · exact absurd h1 (γ.not_isDiag_of_mem_edges he.1)
        · rfl
        · exact absurd he.2 h2
      rw [hcongr, Finset.sum_const, hcard_inc]
      norm_num
    have hB : threeCycleInst.tourDist γ ≤ 3 := hγ.2
    linarith
  have hsub : tourVertSet γ ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
    intro v _
    fin_cases v
    · decide
    · decide
    · decide
    · exact absurd ‹(3 : Fin 4) ∈ tourVertSet γ› h3not
  have hcard3 : 3 ≤ (tourVertSet γ).card := by
    rw [card_tourVertSet_eq_length]
    exact γ.three_le_length
  exact Finset.eq_of_subset_of_card_le hsub (by simpa using hcard3)

private lemma feasibleTour_threeCycle_012 : threeCycleInst.FeasibleTour cyc4012 := by
  refine ⟨by rw [tourVertSet_cyc4012]; decide, ?_⟩
  rw [OIGInstance.tourDist_def, edges_cyc4012]
  have h1 : s((0 : Fin 4), 1) ∉ ({s((1 : Fin 4), 2), s(2, 0)} : Finset _) := by decide
  have h2 : s((1 : Fin 4), 2) ∉ ({s((2 : Fin 4), 0)} : Finset _) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  dsimp [threeCycleInst]
  rw [threeCycleMetricDist_notMem3 (by decide) (by decide) (by decide),
    threeCycleMetricDist_notMem3 (by decide) (by decide) (by decide),
    threeCycleMetricDist_notMem3 (by decide) (by decide) (by decide)]
  norm_num

/-- **Erratum 1(b) — Non-depot 3-cycle counterexample to `Algorithm 2`**: on the genuine metric
`Fin 4` instance `threeCycleInst`, non-depot vertex `1 ≠ 0` is interdicted (`zBar = leaderSetInd
{1}`, `LeaderFeasible zBar`) with `alg2WSet threeCycleInst 1 = ∅`. Because every feasible tour is
a 3-cycle on `{0, 1, 2}`, every feasible `(SEP)` solution and tour has `y 1 = 1` and positive
value `valueFn zBar = 4`. Thus `PreprocOriginalSpec` makes `(SEP)` infeasible even away from the
depot, while `PreprocRepairedSpec` holds on the unique optimal tour `cyc4012`. -/
theorem alg2_nondepot_threeCycle_counterexample :
    (1 : Fin 4) ≠ threeCycleInst.depot ∧
    (∀ v : Fin 4, threeCycleInst.dist s(v, v) = 0) ∧
    (∀ u v : Fin 4, u ≠ v → 0 < threeCycleInst.dist s(u, v)) ∧
    (∀ a b c : Fin 4,
      threeCycleInst.dist s(a, c) ≤
        threeCycleInst.dist s(a, b) + threeCycleInst.dist s(b, c)) ∧
    threeCycleInst.feasibleTourFinset.Nonempty ∧
    threeCycleInst.LeaderFeasible (leaderSetInd ({1} : Finset (Fin 4))) ∧
    alg2WSet threeCycleInst 1 = ∅ ∧
    (¬ ∃ x y, threeCycleInst.SatisfiesSEPBinary x y ∧
      PreprocOriginalSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4))) x y) ∧
    (¬ ∃ γ, threeCycleInst.FeasibleTour γ ∧
      PreprocOriginalSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4)))
        (tourEdgeInd γ) (tourVertInd γ)) ∧
    threeCycleInst.valueFn (leaderSetInd ({1} : Finset (Fin 4))) = 4 ∧
    threeCycleInst.IsOptimalSEP (leaderSetInd ({1} : Finset (Fin 4))) cyc4012 ∧
    PreprocRepairedSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4)))
      (tourEdgeInd cyc4012) (tourVertInd cyc4012) := by
  have hdep : (1 : Fin 4) ≠ threeCycleInst.depot := by decide
  have hdiag : ∀ v : Fin 4, threeCycleInst.dist s(v, v) = 0 := fun v ↦ by
    simp [threeCycleInst, threeCycleMetricDist]
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < threeCycleInst.dist s(u, v) := fun u v huv ↦ by
    dsimp [threeCycleInst, threeCycleMetricDist]
    split_ifs with hd
    · exact absurd hd (Sym2.mk_isDiag_iff.not.mpr huv)
    · norm_num
    · norm_num
  have htri : ∀ a b c : Fin 4,
      threeCycleInst.dist s(a, c) ≤
        threeCycleInst.dist s(a, b) + threeCycleInst.dist s(b, c) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      dsimp [threeCycleInst, threeCycleMetricDist] <;> norm_num
  have hft : threeCycleInst.feasibleTourFinset.Nonempty :=
    ⟨cyc4012, (threeCycleInst.mem_feasibleTourFinset_iff _).mpr feasibleTour_threeCycle_012⟩
  have hlead : threeCycleInst.LeaderFeasible (leaderSetInd ({1} : Finset (Fin 4))) := by
    rw [threeCycleInst.leaderFeasible_leaderSetInd_iff,
      threeCycleInst.mem_leaderFeasibleSubsets_iff]
    dsimp [threeCycleInst]; norm_num
  have hW : alg2WSet threeCycleInst 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_alg2WSet_iff] at hp
    rcases hp with ⟨hp12, hp11, hp21, hlt⟩
    rcases p with ⟨a, b⟩
    dsimp only at hp12 hp11 hp21 hlt
    fin_cases a <;> fin_cases b <;> dsimp [threeCycleInst, threeCycleMetricDist] at hlt <;>
      norm_num at *
  have hnsep : ¬ ∃ x y, threeCycleInst.SatisfiesSEPBinary x y ∧
      PreprocOriginalSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4))) x y := by
    rintro ⟨x, y, hsep, hspec⟩
    obtain ⟨γ, ⟨hγ_feas, _, hγ_y⟩, _⟩ :=
      threeCycleInst.existsUnique_feasibleTour_of_satisfiesSEPBinary hsep
    have hverts := mem_tourVertSet_cyc4012_of_feasible_threeCycle hγ_feas
    have hy1 : y 1 = 1 := by
      rw [← hγ_y]
      exact tourVertInd_of_mem (by rw [hverts]; decide)
    have hz1 : leaderSetInd ({1} : Finset (Fin 4)) 1 = 1 :=
      leaderSetInd_of_mem (Finset.mem_singleton_self 1)
    have hyle : y 1 ≤ 0 := (hspec 1 hz1).1 hW
    linarith
  have hntour : ¬ ∃ γ, threeCycleInst.FeasibleTour γ ∧
      PreprocOriginalSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4)))
        (tourEdgeInd γ) (tourVertInd γ) := by
    rintro ⟨γ, hγ, hspec⟩
    exact hnsep ⟨tourEdgeInd γ, tourVertInd γ, threeCycleInst.satisfiesSEPBinary_tourInd hγ,
      hspec⟩
  have hprof : threeCycleInst.tourProfit (leaderSetInd ({1} : Finset (Fin 4))) cyc4012 = 4 := by
    rw [OIGInstance.tourProfit_def, tourVertSet_cyc4012]
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    rw [leaderSetInd_of_notMem (by decide), leaderSetInd_of_mem (by decide),
      leaderSetInd_of_notMem (by decide)]
    dsimp [threeCycleInst]; norm_num
  have hval : threeCycleInst.valueFn (leaderSetInd ({1} : Finset (Fin 4))) = 4 := by
    refine le_antisymm ?_ (hprof ▸ threeCycleInst.tourProfit_le_valueFn feasibleTour_threeCycle_012)
    rw [threeCycleInst.valueFn_le_iff hft]
    intro γ hγ
    rw [OIGInstance.tourProfit_def, mem_tourVertSet_cyc4012_of_feasible_threeCycle hγ]
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    rw [leaderSetInd_of_notMem (by decide), leaderSetInd_of_mem (by decide),
      leaderSetInd_of_notMem (by decide)]
    dsimp [threeCycleInst]; norm_num
  have hopt : threeCycleInst.IsOptimalSEP (leaderSetInd ({1} : Finset (Fin 4))) cyc4012 := by
    rw [threeCycleInst.isOptimalSEP_iff_tourProfit_eq_valueFn hft]
    exact ⟨feasibleTour_threeCycle_012, hprof.trans hval.symm⟩
  have hrep : PreprocRepairedSpec threeCycleInst (leaderSetInd ({1} : Finset (Fin 4)))
      (tourEdgeInd cyc4012) (tourVertInd cyc4012) := by
    intro i _ _
    right; left
    have hsum : ∑ v : Fin 4, tourVertInd cyc4012 v = 3 := by
      rw [Fin.sum_univ_four]
      rw [tourVertInd_of_mem (by rw [tourVertSet_cyc4012]; decide),
        tourVertInd_of_mem (by rw [tourVertSet_cyc4012]; decide),
        tourVertInd_of_mem (by rw [tourVertSet_cyc4012]; decide),
        tourVertInd_of_notMem (by rw [tourVertSet_cyc4012]; decide)]
      norm_num
    linarith
  exact ⟨hdep, hdiag, hpos, htri, hft, hlead, hW, hnsep, hntour, hval, hopt, hrep⟩

end AlgorithmTwoErrata

/-! ### Algorithm 1 (`FindHeuristicFolSoln`) counterexamples -/

section AlgorithmOneErrata

/-- Uniform unit-distance metric 4-vertex `OIGInstance` with `distBudget = 4`, allowing both
3-cycles and 4-cycles as feasible tours. -/
@[expose] def alg1MetricInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist := unitMetricDist4
  leaderBudget := 1
  distBudget := 4
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

private lemma tourDist_alg1MetricInst (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))) :
    alg1MetricInst.tourDist γ = (γ.length : ℝ) := by
  rw [OIGInstance.tourDist_def, SimpleGraph.SimpleCycle.length_def]
  have hcongr : ∑ e ∈ γ.edges, alg1MetricInst.dist e = ∑ _ ∈ γ.edges, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    dsimp [alg1MetricInst, unitMetricDist4]
    simp only [γ.not_isDiag_of_mem_edges he, ↓reduceIte]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma feasibleTour_alg1_0123 : alg1MetricInst.FeasibleTour cyc40123 := by
  refine ⟨by rw [tourVertSet_cyc40123]; decide, ?_⟩
  rw [tourDist_alg1MetricInst]
  have hlen : cyc40123.length = 4 := by simp [cyc40123]
  rw [hlen]; dsimp [alg1MetricInst]; norm_num

private lemma heuristicRepairStep_eq_self_of_len_lt4 {V : Type*} [Fintype V]
    (inst : OIGInstance V) (zBar : V → ℝ) (i : V)
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (h3 : γ.length < 4) :
    heuristicRepairStep inst zBar i γ = γ := by
  classical
  change (if hcond : i ≠ inst.depot ∧ zBar i = 1 ∧ 4 ≤ γ.length ∧ i ∈ tourVertSet γ then _
    else γ) = γ
  split_ifs with hcond
  · omega
  · rfl

private lemma heuristicRepairStep_eq_self_of_ne_one {V : Type*} [Fintype V]
    (inst : OIGInstance V) {zBar : V → ℝ} (hz : ∀ v, zBar v ≠ 1) (i : V)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    heuristicRepairStep inst zBar i γ = γ := by
  classical
  change (if hcond : i ≠ inst.depot ∧ zBar i = 1 ∧ 4 ≤ γ.length ∧ i ∈ tourVertSet γ then _
    else γ) = γ
  split_ifs with hcond
  · exact absurd hcond.2.1 (hz i)
  · rfl

private lemma heuristicRepairStep_eq_shortcut {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (i : V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (hcond : i ≠ inst.depot ∧ zBar i = 1 ∧ 4 ≤ γ.length ∧ i ∈ tourVertSet γ) :
    let hex := exists_two_neighbors_in_cycle γ hcond.2.2.2
    let a := Classical.choose hex
    let b := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    inst.dist s(a, b) ≤ inst.dist s(a, i) + inst.dist s(i, b) →
    heuristicRepairStep inst zBar i γ =
      shortcutVertex γ hcond.2.2.1 i a b hspec.1 hspec.2.2.2.1 hspec.2.2.2.2 := by
  classical
  intro hex a b hspec hdist
  change (if hc : i ≠ inst.depot ∧ zBar i = 1 ∧ 4 ≤ γ.length ∧ i ∈ tourVertSet γ then
    let hex' := exists_two_neighbors_in_cycle γ hc.2.2.2
    let a' := Classical.choose hex'
    let b' := Classical.choose (Classical.choose_spec hex')
    let hspec' := Classical.choose_spec (Classical.choose_spec hex')
    if inst.dist s(a', b') ≤ inst.dist s(a', i) + inst.dist s(i, b') then
      shortcutVertex γ hc.2.2.1 i a' b' hspec'.1 hspec'.2.2.2.1 hspec'.2.2.2.2
    else γ else γ) = _
  rw [dite_eq_left hcond]
  exact dite_eq_left hdist

private lemma applyFolOp_insert_eq_self {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (a b w : V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (h1 : s(a, b) ∈ γ.edges) (h2 : w ∉ tourVertSet γ)
    (hgt : ¬ inst.tourDist (insertVertex γ h1 w h2) ≤ inst.distBudget) :
    applyFolOp inst zBar (.insert a b w) γ = γ := by
  classical
  change (if h : s(a, b) ∈ γ.edges ∧ w ∉ tourVertSet γ then
    let γ' := insertVertex γ h.1 w h.2
    if inst.tourDist γ' ≤ inst.distBudget then γ' else γ else γ) = γ
  rw [dite_eq_left ⟨h1, h2⟩]
  exact ite_eq_right hgt

/-- **Erratum 2(a) — Integer `zBar` 3-cycle counterexample to `Algorithm 1`**: on `threeCycleInst`
with `zBar = leaderSetInd {1}` (`LeaderFeasible zBar`) and `tBar = 4 = threeCycleInst.valueFn
zBar`, `(4, zBar)` satisfies every interdiction cut (`IsFeasibleOIGS 4 zBar`), yet literal
`findHeuristicFolSolnRaw` returns `some cyc4012` because `rawTourPrize = 6 > 4` and shortcutting
cannot shorten a 3-cycle, whereas repaired `findHeuristicFolSoln` returns `none`. -/
theorem alg1_integer_threeCycle_counterexample :
    let zBar := leaderSetInd ({1} : Finset (Fin 4))
    let order : List (Fin 4) := [0, 1, 2, 3]
    threeCycleInst.IsFeasibleOIGS 4 zBar ∧
    threeCycleInst.SatisfiesICUT 4 zBar ∧
    threeCycleInst.FeasibleTour cyc4012 ∧
    findHeuristicFolSolnRaw threeCycleInst 4 zBar [cyc4012] order [] = some cyc4012 ∧
    findHeuristicFolSoln threeCycleInst 4 zBar [cyc4012] order [] = none := by
  intro zBar order
  obtain ⟨_, _, _, _, hft, hlead, _, _, _, hval, _, _⟩ := alg2_nondepot_threeCycle_counterexample
  have hicut : threeCycleInst.SatisfiesICUT 4 zBar := by
    rw [threeCycleInst.satisfiesICUT_iff_valueFn_le hft, hval]
  have hoigs : threeCycleInst.IsFeasibleOIGS 4 zBar := ⟨hlead, hicut⟩
  have hlen3 : cyc4012.length < 4 := by simp [cyc4012]
  have hrep : heuristicRepairTour threeCycleInst zBar order cyc4012 = cyc4012 := by
    change order.foldl (fun c i ↦ heuristicRepairStep threeCycleInst zBar i c) cyc4012 = cyc4012
    simp only [order, List.foldl_cons, List.foldl_nil]
    rw [heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
      heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
      heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
      heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3]
  have hraw_val : rawTourPrize threeCycleInst cyc4012 = 6 := by
    change ∑ i ∈ tourVertSet cyc4012, threeCycleInst.prize i = 6
    rw [tourVertSet_cyc4012,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    dsimp [threeCycleInst]; norm_num
  have hprof_val : threeCycleInst.tourProfit zBar cyc4012 = 4 := by
    rw [OIGInstance.tourProfit_def, tourVertSet_cyc4012]
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    dsimp only [zBar]
    rw [leaderSetInd_of_notMem (by decide), leaderSetInd_of_mem (by decide),
      leaderSetInd_of_notMem (by decide)]
    dsimp [threeCycleInst]; norm_num
  have hraw : findHeuristicFolSolnRaw threeCycleInst 4 zBar [cyc4012] order [] =
      some cyc4012 := by
    change ([cyc4012] : List _).findSome? (fun c ↦
        let cFinal := runImproveWhile threeCycleInst zBar (rawTourPrize threeCycleInst) 4
          (heuristicRepairTour threeCycleInst zBar order c) 0 []
        if 4 < rawTourPrize threeCycleInst cFinal then some cFinal else none) =
      some cyc4012
    dsimp only [List.findSome?]
    have hcf : runImproveWhile threeCycleInst zBar (rawTourPrize threeCycleInst) 4
        (heuristicRepairTour threeCycleInst zBar order cyc4012) 0 [] = cyc4012 := hrep
    rw [hcf, hraw_val]
    split_ifs with hlt
    · rfl
    · norm_num at hlt
  have hfix : findHeuristicFolSoln threeCycleInst 4 zBar [cyc4012] order [] = none := by
    change ([cyc4012] : List _).findSome? (fun c ↦
        let cFinal := runImproveWhile threeCycleInst zBar (threeCycleInst.tourProfit zBar) 4
          (heuristicRepairTour threeCycleInst zBar order c) 0 []
        if 4 < threeCycleInst.tourProfit zBar cFinal then some cFinal else none) = none
    dsimp only [List.findSome?]
    have hcf : runImproveWhile threeCycleInst zBar (threeCycleInst.tourProfit zBar) 4
        (heuristicRepairTour threeCycleInst zBar order cyc4012) 0 [] = cyc4012 := hrep
    rw [hcf, hprof_val]
    split_ifs with hlt
    · norm_num at hlt
    · rfl
  exact ⟨hoigs, hicut, feasibleTour_threeCycle_012, hraw, hfix⟩

/-- **Erratum 2(b) — Fractional LP 4-cycle counterexample to `Algorithm 1`**: on the uniform metric
instance `alg1MetricInst`, let `zFrac = (0, 0, 1/2, 1/2)` (a fractional LP relaxation leader
vector with `∑ v, zFrac v = 1 ≤ 1`) and `tBar = 13 / 2 = alg1MetricInst.valueFn zFrac`. Then
`SatisfiesICUT (13 / 2) zFrac` holds (no violated cut exists), yet literal
`findHeuristicFolSolnRaw` on `pool = [cyc40123]` skips removal because `zFrac i ≠ 1` and returns
`some cyc40123` (`rawTourPrize = 10 > 13 / 2`), whereas repaired `findHeuristicFolSoln` returns
`none`. -/
theorem alg1_fractional_fourCycle_counterexample :
    let zFrac : Fin 4 → ℝ := fun v ↦ if v = 2 ∨ v = 3 then (1 / 2 : ℝ) else 0
    let order : List (Fin 4) := [0, 1, 2, 3]
    Optimization.IsUnitIntervalVec zFrac ∧
    ∑ v : Fin 4, zFrac v ≤ alg1MetricInst.leaderBudget ∧
    alg1MetricInst.SatisfiesICUT (13 / 2) zFrac ∧
    alg1MetricInst.FeasibleTour cyc40123 ∧
    findHeuristicFolSolnRaw alg1MetricInst (13 / 2) zFrac [cyc40123] order [] =
      some cyc40123 ∧
    findHeuristicFolSoln alg1MetricInst (13 / 2) zFrac [cyc40123] order [] = none := by
  intro zFrac order
  have hunit : Optimization.IsUnitIntervalVec zFrac := fun v ↦ by
    dsimp [zFrac]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbud : ∑ v : Fin 4, zFrac v ≤ alg1MetricInst.leaderBudget := by
    rw [Fin.sum_univ_four]
    dsimp [zFrac, alg1MetricInst]
    norm_num
  have hicut : alg1MetricInst.SatisfiesICUT (13 / 2) zFrac := by
    rw [alg1MetricInst.satisfiesICUT_iff_forall_tourProfit]
    intro γ _
    rw [OIGInstance.tourProfit_def]
    have hsub : ∑ v ∈ tourVertSet γ, alg1MetricInst.prize v * (1 - zFrac v) ≤
        ∑ v : Fin 4, alg1MetricInst.prize v * (1 - zFrac v) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ ?_
      exact mul_nonneg (alg1MetricInst.prize_pos v).le (sub_nonneg.mpr (hunit v).2)
    have huniv : ∑ v : Fin 4, alg1MetricInst.prize v * (1 - zFrac v) = 13 / 2 := by
      rw [Fin.sum_univ_four]
      dsimp [zFrac, alg1MetricInst]
      norm_num
    linarith
  have hne1 : ∀ v : Fin 4, zFrac v ≠ 1 := fun v ↦ by
    dsimp [zFrac]; split_ifs <;> norm_num
  have hrep : heuristicRepairTour alg1MetricInst zFrac order cyc40123 = cyc40123 := by
    change order.foldl (fun c i ↦ heuristicRepairStep alg1MetricInst zFrac i c) cyc40123 =
      cyc40123
    simp only [order, List.foldl_cons, List.foldl_nil]
    rw [heuristicRepairStep_eq_self_of_ne_one _ hne1,
      heuristicRepairStep_eq_self_of_ne_one _ hne1,
      heuristicRepairStep_eq_self_of_ne_one _ hne1,
      heuristicRepairStep_eq_self_of_ne_one _ hne1]
  have hraw_val : rawTourPrize alg1MetricInst cyc40123 = 10 := by
    change ∑ i ∈ tourVertSet cyc40123, alg1MetricInst.prize i = 10
    rw [tourVertSet_cyc40123,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
    dsimp [alg1MetricInst]; norm_num
  have hprof_val : alg1MetricInst.tourProfit zFrac cyc40123 = 13 / 2 := by
    rw [OIGInstance.tourProfit_def, tourVertSet_cyc40123,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
    dsimp [zFrac, alg1MetricInst]; norm_num
  have hraw : findHeuristicFolSolnRaw alg1MetricInst (13 / 2) zFrac [cyc40123] order [] =
      some cyc40123 := by
    change ([cyc40123] : List _).findSome? (fun c ↦
        let cFinal := runImproveWhile alg1MetricInst zFrac (rawTourPrize alg1MetricInst) (13 / 2)
          (heuristicRepairTour alg1MetricInst zFrac order c) 0 []
        if (13 / 2 : ℝ) < rawTourPrize alg1MetricInst cFinal then some cFinal else none) =
      some cyc40123
    dsimp only [List.findSome?]
    have hcf : runImproveWhile alg1MetricInst zFrac (rawTourPrize alg1MetricInst) (13 / 2)
        (heuristicRepairTour alg1MetricInst zFrac order cyc40123) 0 [] = cyc40123 := hrep
    rw [hcf, hraw_val]
    split_ifs with hlt
    · rfl
    · norm_num at hlt
  have hfix : findHeuristicFolSoln alg1MetricInst (13 / 2) zFrac [cyc40123] order [] =
      none := by
    change ([cyc40123] : List _).findSome? (fun c ↦
        let cFinal := runImproveWhile alg1MetricInst zFrac (alg1MetricInst.tourProfit zFrac)
          (13 / 2) (heuristicRepairTour alg1MetricInst zFrac order c) 0 []
        if (13 / 2 : ℝ) < alg1MetricInst.tourProfit zFrac cFinal then some cFinal else none) =
      none
    dsimp only [List.findSome?]
    have hcf : runImproveWhile alg1MetricInst zFrac (alg1MetricInst.tourProfit zFrac) (13 / 2)
        (heuristicRepairTour alg1MetricInst zFrac order cyc40123) 0 [] = cyc40123 := hrep
    rw [hcf, hprof_val]
    split_ifs with hlt
    · norm_num at hlt
    · rfl
  exact ⟨hunit, hbud, hicut, feasibleTour_alg1_0123, hraw, hfix⟩

end AlgorithmOneErrata

/-! ### Section 2.2 `(CC)` separation beyond `(SEC)` + `(Logical)`, and depot sharpness -/

section CycleCoverWitnesses

/-- Uniform metric 4-vertex `OIGInstance` with edge distances `2` and follower distance budget
`7`, separating `(SEC)` + `(Logical)` + `(DBUDGET)` from `(CC)`. -/
@[expose] def ccSepInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist e := if e.IsDiag then 0 else 2
  leaderBudget := 1
  distBudget := 7
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

/-- Fractional edge weights `x`: `3/4` on the 4-cycle `{0-1-2-3-0}`, `1/2` on chord `s(0, 2)`,
and `0` elsewhere. -/
@[expose] noncomputable def ccFracX (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) then 3 / 4
  else if e = s(0, 2) then 1 / 2
  else 0

/-- Fractional vertex indicator `y = (1, 3/4, 1, 3/4)` paired with `ccFracX`. -/
@[expose] noncomputable def ccFracY (v : Fin 4) : ℝ :=
  if v = 0 ∨ v = 2 then 1 else 3 / 4

private lemma pairCutCapacity_ccFracX_eq (S : Finset (Fin 4)) :
    TauCeti.pairCutCapacity ccFracX S =
      (if (0 : Fin 4) ∈ S ↔ (1 : Fin 4) ∉ S then 3 / 4 else 0) +
      (if (1 : Fin 4) ∈ S ↔ (2 : Fin 4) ∉ S then 3 / 4 else 0) +
      (if (2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∉ S then 3 / 4 else 0) +
      (if (3 : Fin 4) ∈ S ↔ (0 : Fin 4) ∉ S then 3 / 4 else 0) +
      (if (0 : Fin 4) ∈ S ↔ (2 : Fin 4) ∉ S then 1 / 2 else 0) := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  let P : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)}
  have hsum :
      (∑ p : Sym2 (Fin 4), if p.Crosses (S : Set (Fin 4)) then ccFracX p else 0) =
        ∑ p ∈ P, if p.Crosses (S : Set (Fin 4)) then ccFracX p else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ P) fun p _ hpP ↦ ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hpP
    have hp1 : ¬ (p = s(0, 1) ∨ p = s(1, 2) ∨ p = s(2, 3) ∨ p = s(3, 0)) :=
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all
    simp [ccFracX, hp1, hpP.2.2.2.2]
  have h01 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Finset _) := by decide
  have h12 : s((1 : Fin 4), 2) ∉ ({s(2, 3), s(3, 0), s(0, 2)} : Finset _) := by decide
  have h23 : s((2 : Fin 4), 3) ∉ ({s(3, 0), s(0, 2)} : Finset _) := by decide
  have h30 : s((3 : Fin 4), 0) ∉ ({s(0, 2)} : Finset _) := by decide
  rw [hsum]
  dsimp only [P]
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_insert h30, Finset.sum_singleton]
  have hx01 : ccFracX s(0, 1) = 3 / 4 := by simp [ccFracX]
  have hx12 : ccFracX s(1, 2) = 3 / 4 := by simp [ccFracX]
  have hx23 : ccFracX s(2, 3) = 3 / 4 := by simp [ccFracX]
  have hx30 : ccFracX s(3, 0) = 3 / 4 := by simp [ccFracX]
  have hx02 : ccFracX s(0, 2) = 1 / 2 := by simp [ccFracX]
  simp only [Sym2.crosses_mk_iff, Finset.mem_coe, hx01, hx12, hx23, hx30, hx02]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    simp [h0, h1, h2, h3] <;> ring

/-- `(ccFracX, ccFracY)` satisfies `[0, 1]` bounds, `(DBUDGET)`, `(SEC.1)`–`(SEC.3)`, and
`LogicalValid`, yet strictly violates the valid `(CC)` inequality of the over-budget 4-cycle
`cyc40123`. -/
theorem exists_sec_logical_not_cc_witness :
    Optimization.IsUnitIntervalVec ccFracX ∧
    Optimization.IsUnitIntervalVec ccFracY ∧
    ccSepInst.SatisfiesDBudget ccFracX ∧
    SatisfiesSEC ccSepInst.depot ccFracX ccFracY ∧
    LogicalValid ccFracX ccFracY ∧
    logicalViolations ccFracX ccFracY = ∅ ∧
    ccSeparationCheck ccSepInst ccFracX ccFracY cyc40123 ∧
    ¬ CycleCoverValid cyc40123 ccFracX ccFracY ∧
    (∀ γ, ccSepInst.FeasibleTour γ →
      CycleCoverValid cyc40123 (tourEdgeInd γ) (tourVertInd γ)) := by
  have hx_unit : Optimization.IsUnitIntervalVec ccFracX := fun e ↦ by
    dsimp [ccFracX]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hy_unit : Optimization.IsUnitIntervalVec ccFracY := fun v ↦ by
    dsimp [ccFracY]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbud : ccSepInst.SatisfiesDBudget ccFracX := by
    classical
    rw [ccSepInst.satisfiesDBudget_iff]
    have hed : (⊤ : SimpleGraph (Fin 4)).edgeFinset =
        {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2), s(1, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        fin_cases a <;> fin_cases b <;> decide
    rw [hed]
    have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 3), s(3, 0), s(0, 2), s(1, 3)} : Finset _) :=
      by decide
    have h2 : s((1 : Fin 4), 2) ∉ ({s(2, 3), s(3, 0), s(0, 2), s(1, 3)} : Finset _) := by decide
    have h3 : s((2 : Fin 4), 3) ∉ ({s(3, 0), s(0, 2), s(1, 3)} : Finset _) := by decide
    have h4 : s((3 : Fin 4), 0) ∉ ({s(0, 2), s(1, 3)} : Finset _) := by decide
    have h5 : s((0 : Fin 4), 2) ∉ ({s(1, 3)} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
    have hx01 : ccFracX s(0, 1) = 3 / 4 := by simp [ccFracX]
    have hx12 : ccFracX s(1, 2) = 3 / 4 := by simp [ccFracX]
    have hx23 : ccFracX s(2, 3) = 3 / 4 := by simp [ccFracX]
    have hx30 : ccFracX s(3, 0) = 3 / 4 := by simp [ccFracX]
    have hx02 : ccFracX s(0, 2) = 1 / 2 := by simp [ccFracX]
    have hx13 : ccFracX s(1, 3) = 0 := by
      have hne02 : s((1 : Fin 4), 3) ≠ s(0, 2) := by decide
      simp [ccFracX, hne02]
    dsimp [ccSepInst]
    rw [hx01, hx12, hx23, hx30, hx02, hx13]
    norm_num
  have hsec1 : SatisfiesSEC1 ccFracX ccFracY := fun j ↦ by
    fin_cases j <;> simp [pairCutCapacity_ccFracX_eq, ccFracY] <;> norm_num
  have hsec2 : SatisfiesSEC2 ccSepInst.depot ccFracX ccFracY := by
    intro S h0S j hjS
    change (0 : Fin 4) ∈ S at h0S
    rw [pairCutCapacity_ccFracX_eq]
    by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;>
      by_cases h3 : (3 : Fin 4) ∈ S <;> fin_cases j <;>
      dsimp [ccFracY] at * <;> simp [h0S, h1, h2, h3] at * <;> norm_num
  have hsec3 : SatisfiesSEC3 ccSepInst.depot ccFracY := by
    dsimp [ccSepInst]; simp [ccFracY]
  have hlog : LogicalValid ccFracX ccFracY := by
    intro j e _ hje
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp at hje <;> dsimp [ccFracX, ccFracY] <;> norm_num
  have hviol : logicalViolations ccFracX ccFracY = ∅ :=
    (logicalViolations_eq_empty_iff ccFracX ccFracY).mpr hlog
  have hchk : ccSeparationCheck ccSepInst ccFracX ccFracY cyc40123 := by
    rw [ccSeparationCheck_iff]
    refine ⟨by rw [tourVertSet_cyc40123]; decide, ?_, ?_⟩
    · rw [OIGInstance.tourDist_def, edges_cyc40123]
      have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 3), s(3, 0)} : Finset _) := by decide
      have h2 : s((1 : Fin 4), 2) ∉ ({s(2, 3), s(3, 0)} : Finset _) := by decide
      have h3 : s((2 : Fin 4), 3) ∉ ({s(3, 0)} : Finset _) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      dsimp [ccSepInst]; norm_num
    · rw [edges_cyc40123, tourVertSet_cyc40123]
      have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 3), s(3, 0)} : Finset _) := by decide
      have h2 : s((1 : Fin 4), 2) ∉ ({s(2, 3), s(3, 0)} : Finset _) := by decide
      have h3 : s((2 : Fin 4), 3) ∉ ({s(3, 0)} : Finset _) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      have hv1 : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
      have hv2 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
      have hv3 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
      rw [Finset.sum_insert hv1, Finset.sum_insert hv2, Finset.sum_insert hv3,
        Finset.sum_singleton]
      simp only [ccFracX, ccFracY, Fin.isValue, Sym2.eq_iff, Fin.reduceEq, or_self,
        ↓reduceIte, or_true, true_or, or_false]
      norm_num
  have hsound := ccSeparationCheck_sound hchk
  exact ⟨hx_unit, hy_unit, hbud, ⟨hsec1, hsec2, hsec3⟩, hlog, hviol, hchk, hsound.1, hsound.2.1⟩

/-- Metric 6-vertex `OIGInstance` with depot `0`, `distBudget = 3`, unit distances except `2` on
edges inside `{3, 4, 5}` (satisfying all metric properties). -/
@[expose] def fin6MetricInst : OIGInstance (Fin 6) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist e := if e.IsDiag then 0 else if ∀ v ∈ e, (3 : Fin 6) ≤ v then 2 else 1
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

/-- Concrete 3-cycle `0 - 1 - 2 - 0` in `K_6`. -/
@[expose] def cyc6012 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 6)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Concrete 3-cycle `3 - 4 - 5 - 3` in `K_6`. -/
@[expose] def cyc6345 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 6)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 4)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 5)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 5 3)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- **Sharpness of depot membership in `(CC)`**: on the metric 6-vertex instance `fin6MetricInst`,
the feasible tour `γ = 0-1-2-0` violates `CycleCoverValid τ` for the over-budget 3-cycle
`τ = 3-4-5-3` (`tourDist τ = 6 > 3`) because `0 ∉ tourVertSet τ`. -/
theorem cc_requires_depot_mem_witness :
    (∀ v : Fin 6, fin6MetricInst.dist s(v, v) = 0) ∧
    (∀ u v : Fin 6, u ≠ v → 0 < fin6MetricInst.dist s(u, v)) ∧
    (∀ a b c : Fin 6,
      fin6MetricInst.dist s(a, c) ≤ fin6MetricInst.dist s(a, b) + fin6MetricInst.dist s(b, c)) ∧
    fin6MetricInst.FeasibleTour cyc6012 ∧
    fin6MetricInst.depot ∉ tourVertSet cyc6345 ∧
    fin6MetricInst.distBudget < fin6MetricInst.tourDist cyc6345 ∧
    ¬ CycleCoverValid cyc6345 (tourEdgeInd cyc6012) (tourVertInd cyc6012) := by
  have hdiag : ∀ v : Fin 6, fin6MetricInst.dist s(v, v) = 0 := fun v ↦ by
    simp [fin6MetricInst]
  have hpos : ∀ u v : Fin 6, u ≠ v → 0 < fin6MetricInst.dist s(u, v) := fun u v huv ↦ by
    dsimp [fin6MetricInst]
    split_ifs with hd
    · exact absurd hd (Sym2.mk_isDiag_iff.not.mpr huv)
    · norm_num
    · norm_num
  have htri : ∀ a b c : Fin 6,
      fin6MetricInst.dist s(a, c) ≤
        fin6MetricInst.dist s(a, b) + fin6MetricInst.dist s(b, c) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [fin6MetricInst, Sym2.mem_iff] <;> norm_num
  have hvis012 : tourVertSet cyc6012 = ({0, 1, 2} : Finset (Fin 6)) := by
    ext v
    simp only [mem_tourVertSet_iff, cyc6012, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hvis345 : tourVertSet cyc6345 = ({3, 4, 5} : Finset (Fin 6)) := by
    ext v
    simp only [mem_tourVertSet_iff, cyc6345, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hfeas : fin6MetricInst.FeasibleTour cyc6012 := by
    refine ⟨by rw [hvis012]; decide, ?_⟩
    rw [OIGInstance.tourDist_def]
    have hed : cyc6012.edges = ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 6))) := by
      ext e; simp [cyc6012]
    rw [hed]
    have h1 : s((0 : Fin 6), 1) ∉ ({s(1, 2), s(2, 0)} : Finset _) := by decide
    have h2 : s((1 : Fin 6), 2) ∉ ({s(2, 0)} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    simp [fin6MetricInst, Sym2.mem_iff]; norm_num
  have hndep : fin6MetricInst.depot ∉ tourVertSet cyc6345 := by
    rw [hvis345]; dsimp [fin6MetricInst]; decide
  have hgt : fin6MetricInst.distBudget < fin6MetricInst.tourDist cyc6345 := by
    rw [OIGInstance.tourDist_def]
    have hed : cyc6345.edges = ({s(3, 4), s(4, 5), s(5, 3)} : Finset (Sym2 (Fin 6))) := by
      ext e; simp [cyc6345]
    rw [hed]
    have h1 : s((3 : Fin 6), 4) ∉ ({s(4, 5), s(5, 3)} : Finset _) := by decide
    have h2 : s((4 : Fin 6), 5) ∉ ({s(5, 3)} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    simp [fin6MetricInst, Sym2.mem_iff]; norm_num
  have hncc : ¬ CycleCoverValid cyc6345 (tourEdgeInd cyc6012) (tourVertInd cyc6012) := by
    rw [cycleCoverValid_iff]
    have hlhs : ∑ e ∈ cyc6345.edges, tourEdgeInd cyc6012 e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ tourEdgeInd_of_notMem ?_
      intro he'
      have hed345 : cyc6345.edges = ({s(3, 4), s(4, 5), s(5, 3)} : Finset _) := by
        ext x; simp [cyc6345]
      have hed012 : cyc6012.edges = ({s(0, 1), s(1, 2), s(2, 0)} : Finset _) := by
        ext x; simp [cyc6012]
      rw [hed345] at he; rw [hed012] at he'
      revert e he he'; decide
    have hrhs : ∑ j ∈ tourVertSet cyc6345, tourVertInd cyc6012 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ tourVertInd_of_notMem ?_
      rw [hvis345] at hj; rw [hvis012]
      revert j hj; decide
    rw [hlhs, hrhs]; norm_num
  exact ⟨hdiag, hpos, htri, hfeas, hndep, hgt, hncc⟩

end CycleCoverWitnesses

/-! ### Local search, `GeneticAlgorithm`, and Section 4.1 TSPLIB/FST witnesses -/

section AlgorithmsAndBenchmarks

/-- Intended-domain witnesses for local-search operations (`applyFolOp`, `heuristicRepairTour`),
smallest-prize `repairLeader` ordering, `GeneticAlgorithm` (with lazy `Greedy`, `0/1/2`-bit
mutation, dynamic pool, and periodic 10-iteration re-evaluation), and exact post-processing `(SEP)`
optimality on `Fin 4` metric instances. -/
theorem exists_localSearch_and_ga_witness :
    let pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))) :=
      [cyc4012, cyc4013, cyc4023]
    let gSpec : GreedySpec (Fin 4) := ⟨Equiv.refl _, [false]⟩
    let step : GAStepSpec (Fin 4) :=
      ⟨[0], [0], Equiv.refl _, 2, {3}, by decide⟩
    let res := geneticAlgorithm modelWitnessInst pool [0, 1, 2, 3]
      [[FolImprovementOp.insert 0 1 3]] 8 1 4 [gSpec] (List.replicate 10 step)
    let zOver : Fin 4 → ℝ := leaderSetInd ({1, 3} : Finset (Fin 4))
    (∃ h3 : 3 ∉ tourVertSet cyc4012,
      alg1MetricInst.FeasibleTour (applyFolOp alg1MetricInst 0 (.insert 0 1 3) cyc4012) ∧
      (insertVertex cyc4012 (a := 0) (b := 1) (by rw [edges_cyc4012]; decide) 3 h3).length =
        4 ∧
      alg1MetricInst.tourProfit 0
        (insertVertex cyc4012 (a := 0) (b := 1) (by rw [edges_cyc4012]; decide) 3 h3) = 10) ∧
    (alg1MetricInst.FeasibleTour
      (heuristicRepairTour alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4))) [2] cyc40123) ∧
      (heuristicRepairTour alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4))) [2]
        cyc40123).length = 3) ∧
    (repairLeader modelWitnessInst (Equiv.refl _) zOver 1 = 0 ∧
      repairLeader modelWitnessInst (Equiv.refl _) zOver 3 = 1) ∧
    (modelWitnessInst.LeaderFeasible res.1 ∧
      modelWitnessInst.optValOIGB ≤ modelWitnessInst.valueFn res.1 ∧
      res.2 ≤ modelWitnessInst.valueFn res.1 ∧
      0 < res.2 ∧
      ∃ γPost, modelWitnessInst.IsOptimalSEP res.1 γPost ∧
        modelWitnessInst.tourProfit res.1 γPost = modelWitnessInst.valueFn res.1) := by
  intro pool gSpec step res zOver
  have hmw_dep : modelWitnessInst.depot = (0 : Fin 4) := rfl
  have hmw_dist : ∀ e : Sym2 (Fin 4), modelWitnessInst.dist e = 1 := fun _ ↦ rfl
  have hmw_db : modelWitnessInst.distBudget = 3 := rfl
  have hmw_lb : modelWitnessInst.leaderBudget = 1 := rfl
  have hmw_prize : ∀ v : Fin 4, modelWitnessInst.prize v = (v.val : ℝ) + 1 := fun _ ↦ rfl
  have hpool_alg1 : ∀ c ∈ pool, modelWitnessInst.FeasibleTour c := by
    intro c hc
    have h012 : modelWitnessInst.FeasibleTour cyc4012 := by
      refine ⟨by rw [hmw_dep, tourVertSet_cyc4012]; decide, ?_⟩
      rw [OIGInstance.tourDist_def, edges_cyc4012]
      have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 0)} : Finset _) := by decide
      have h2 : s((1 : Fin 4), 2) ∉ ({s(2, 0)} : Finset _) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
        hmw_dist, hmw_dist, hmw_dist, hmw_db]
      norm_num
    have h013 : modelWitnessInst.FeasibleTour cyc4013 := by
      refine ⟨by rw [hmw_dep, tourVertSet_cyc4013]; decide, ?_⟩
      rw [OIGInstance.tourDist_def]
      have hed : cyc4013.edges = ({s(0, 1), s(1, 3), s(3, 0)} : Finset _) := by
        ext e; simp [cyc4013]
      rw [hed]
      have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 3), s(3, 0)} : Finset _) := by decide
      have h2 : s((1 : Fin 4), 3) ∉ ({s(3, 0)} : Finset _) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
        hmw_dist, hmw_dist, hmw_dist, hmw_db]
      norm_num
    have h023 : modelWitnessInst.FeasibleTour cyc4023 := by
      refine ⟨by rw [hmw_dep, tourVertSet_cyc4023]; decide, ?_⟩
      rw [OIGInstance.tourDist_def]
      have hed : cyc4023.edges = ({s(0, 2), s(2, 3), s(3, 0)} : Finset _) := by
        ext e; simp [cyc4023]
      rw [hed]
      have h1 : s((0 : Fin 4), 2) ∉ ({s(2, 3), s(3, 0)} : Finset _) := by decide
      have h2 : s((2 : Fin 4), 3) ∉ ({s(3, 0)} : Finset _) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
        hmw_dist, hmw_dist, hmw_dist, hmw_db]
      norm_num
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h012
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h013
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact h023
        · cases hc
  have hft_mw : modelWitnessInst.feasibleTourFinset.Nonempty :=
    ⟨cyc4012, (modelWitnessInst.mem_feasibleTourFinset_iff _).mpr
      (hpool_alg1 cyc4012 (List.mem_cons_self ..))⟩
  have h3_notMem : (3 : Fin 4) ∉ tourVertSet cyc4012 := by
    rw [tourVertSet_cyc4012]; decide
  have hfeas012_alg1 : alg1MetricInst.FeasibleTour cyc4012 := by
    refine ⟨by rw [tourVertSet_cyc4012]; decide, ?_⟩
    rw [tourDist_alg1MetricInst]
    have hlen : cyc4012.length = 3 := by simp [cyc4012]
    rw [hlen]; dsimp [alg1MetricInst]; norm_num
  have happly_ins :
      alg1MetricInst.FeasibleTour (applyFolOp alg1MetricInst 0 (.insert 0 1 3) cyc4012) :=
    applyFolOp_feasibleTour alg1MetricInst 0 (.insert 0 1 3) hfeas012_alg1
  have hlen_ins :
      (insertVertex cyc4012 (a := 0) (b := 1)
        (by rw [edges_cyc4012]; decide) 3 h3_notMem).length = 4 := by
    rw [length_insertVertex]
    simp [cyc4012]
  have hprof_ins : alg1MetricInst.tourProfit 0
      (insertVertex cyc4012 (a := 0) (b := 1) (by rw [edges_cyc4012]; decide) 3 h3_notMem) =
      10 := by
    rw [tourProfit_insertVertex, OIGInstance.tourProfit_def, tourVertSet_cyc4012,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    dsimp [alg1MetricInst]; norm_num
  have hrepair_feas : alg1MetricInst.FeasibleTour
      (heuristicRepairTour alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4))) [2] cyc40123) :=
    heuristicRepairTour_feasibleTour alg1MetricInst _ [2] feasibleTour_alg1_0123
  have hrepair_len :
      (heuristicRepairTour alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4))) [2]
        cyc40123).length = 3 := by
    change (heuristicRepairStep alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4))) 2
      cyc40123).length = 3
    have h4 : 4 ≤ cyc40123.length := by simp [cyc40123]
    have hmem2 : (2 : Fin 4) ∈ tourVertSet cyc40123 := by
      rw [tourVertSet_cyc40123]; decide
    have hz2 : leaderSetInd ({2} : Finset (Fin 4)) 2 = 1 :=
      leaderSetInd_of_mem (Finset.mem_singleton_self 2)
    have hcond : (2 : Fin 4) ≠ alg1MetricInst.depot ∧
        leaderSetInd ({2} : Finset (Fin 4)) 2 = 1 ∧
        4 ≤ cyc40123.length ∧ (2 : Fin 4) ∈ tourVertSet cyc40123 :=
      ⟨by dsimp [alg1MetricInst]; decide, hz2, h4, hmem2⟩
    have hdist_le : alg1MetricInst.dist
        s(Classical.choose (exists_two_neighbors_in_cycle cyc40123 hcond.2.2.2),
          Classical.choose (Classical.choose_spec
            (exists_two_neighbors_in_cycle cyc40123 hcond.2.2.2))) ≤
        alg1MetricInst.dist
          s(Classical.choose (exists_two_neighbors_in_cycle cyc40123 hcond.2.2.2), 2) +
        alg1MetricInst.dist
          s(2, Classical.choose (Classical.choose_spec
            (exists_two_neighbors_in_cycle cyc40123 hcond.2.2.2))) := by
      have hspec := Classical.choose_spec (Classical.choose_spec
        (exists_two_neighbors_in_cycle cyc40123 hcond.2.2.2))
      dsimp [alg1MetricInst]
      rw [unitMetricDist4_non_diag hspec.1, unitMetricDist4_non_diag hspec.2.1,
        unitMetricDist4_non_diag hspec.2.2.1.symm]
      norm_num
    rw [heuristicRepairStep_eq_shortcut alg1MetricInst (leaderSetInd ({2} : Finset (Fin 4)))
      2 cyc40123 hcond hdist_le, length_shortcutVertex]
    have hlen4 : cyc40123.length = 4 := by simp [cyc40123]
    omega
  have hzOver_bin : Optimization.IsBinaryVec zOver := isBinaryVec_leaderSetInd _
  have hzOver_rep_feas := repairLeader_leaderFeasible modelWitnessInst (Equiv.refl _) hzOver_bin
  have hrep_sum_ge1 : 1 ≤ ∑ u : Fin 4,
      repairLeader modelWitnessInst (Equiv.refl _) zOver u := by
    refine one_le_sum_repairLeader modelWitnessInst (by rw [hmw_lb]) (Equiv.refl _) hzOver_bin ?_
    have hz1 : zOver 1 = 1 := leaderSetInd_of_mem (by decide)
    have hz3 : zOver 3 = 1 := leaderSetInd_of_mem (by decide)
    have hle_sub : ∑ u ∈ ({1, 3} : Finset (Fin 4)), zOver u ≤ ∑ u : Fin 4, zOver u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun u _ _ ↦ (hzOver_bin u).nonneg
    rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), hz1, hz3] at hle_sub
    linarith
  have hrep_0 : repairLeader modelWitnessInst (Equiv.refl _) zOver 0 = 0 :=
    repairLeader_eq_zero_of_eq_zero modelWitnessInst (Equiv.refl _) zOver
      (leaderSetInd_of_notMem (by decide))
  have hrep_2 : repairLeader modelWitnessInst (Equiv.refl _) zOver 2 = 0 :=
    repairLeader_eq_zero_of_eq_zero modelWitnessInst (Equiv.refl _) zOver
      (leaderSetInd_of_notMem (by decide))
  have hrep_13 : repairLeader modelWitnessInst (Equiv.refl _) zOver 1 = 0 ∧
      repairLeader modelWitnessInst (Equiv.refl _) zOver 3 = 1 := by
    have hsum_eq : ∑ u : Fin 4, repairLeader modelWitnessInst (Equiv.refl _) zOver u =
        repairLeader modelWitnessInst (Equiv.refl _) zOver 1 +
          repairLeader modelWitnessInst (Equiv.refl _) zOver 3 := by
      rw [Fin.sum_univ_four, hrep_0, hrep_2]; ring
    have hsum_le1 : ∑ u : Fin 4, repairLeader modelWitnessInst (Equiv.refl _) zOver u ≤ 1 := by
      simpa [hmw_lb] using hzOver_rep_feas.2
    rcases hzOver_rep_feas.1 1 with h1_0 | h1_1
    · refine ⟨h1_0, ?_⟩
      rcases hzOver_rep_feas.1 3 with h3_0 | h3_1
      · linarith
      · exact h3_1
    · rcases hzOver_rep_feas.1 3 with h3_0 | h3_1
      · exfalso
        have hpr := repairLeader_drops_smallest_prize modelWitnessInst (Equiv.refl _) hzOver_bin
          (leaderSetInd_of_mem (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))))
          (leaderSetInd_of_mem (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)))) h3_0 h1_1
        rw [hmw_prize, hmw_prize] at hpr; norm_num at hpr
      · linarith
  have hga := geneticAlgorithm_bilevel_feasible_and_upper_bound modelWitnessInst hft_mw hpool_alg1
    [0, 1, 2, 3] [[FolImprovementOp.insert 0 1 3]] 8 1 4 [gSpec] (List.replicate 10 step)
  have hres_pos : 0 < res.2 := by
    refine lt_of_lt_of_le (b := (2 : ℝ)) (by norm_num) ?_
    refine geneticAlgorithm_lower_bound_of_mem_initPool modelWitnessInst hft_mw hpool_alg1
      [0, 1, 2, 3] [[FolImprovementOp.insert 0 1 3]] 8 1 4 [gSpec] (List.replicate 10 step)
      (c₀ := cyc4012) (List.mem_cons_self ..) fun z hz ↦ ?_
    have hlen3 : cyc4012.length < 4 := by simp [cyc4012]
    have hrep0 : heuristicRepairTour modelWitnessInst z [0, 1, 2, 3] cyc4012 = cyc4012 := by
      change ([0, 1, 2, 3] : List _).foldl
        (fun c i ↦ heuristicRepairStep modelWitnessInst z i c) cyc4012 = cyc4012
      simp only [List.foldl_cons, List.foldl_nil]
      rw [heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
        heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
        heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3,
        heuristicRepairStep_eq_self_of_len_lt4 _ _ _ hlen3]
    have himp0 : improveTourForEstimate modelWitnessInst z [[FolImprovementOp.insert 0 1 3]]
        cyc4012 = cyc4012 := by
      change [FolImprovementOp.insert (0 : Fin 4) 1 3].foldl
        (fun c' op ↦ applyFolOp modelWitnessInst z op c') cyc4012 = cyc4012
      simp only [List.foldl_cons, List.foldl_nil]
      have hmem_e : s((0 : Fin 4), 1) ∈ cyc4012.edges := by
        rw [edges_cyc4012]; decide
      have hdist4 : ¬ modelWitnessInst.tourDist
          (insertVertex cyc4012 hmem_e 3 h3_notMem) ≤ modelWitnessInst.distBudget := by
        have hlen4 : (insertVertex cyc4012 hmem_e 3 h3_notMem).length = 4 := by
          rw [length_insertVertex]; simp [cyc4012]
        have htd :
            modelWitnessInst.tourDist (insertVertex cyc4012 hmem_e 3 h3_notMem) = 4 := by
          rw [OIGInstance.tourDist_def]
          have hconst : ∑ e ∈ (insertVertex cyc4012 hmem_e 3 h3_notMem).edges,
              modelWitnessInst.dist e =
              ∑ _ ∈ (insertVertex cyc4012 hmem_e 3 h3_notMem).edges, (1 : ℝ) :=
            Finset.sum_congr rfl fun e _ ↦ hmw_dist e
          rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← SimpleGraph.SimpleCycle.length_def, hlen4]
          norm_num
        rw [htd, hmw_db]; norm_num
      exact applyFolOp_insert_eq_self modelWitnessInst z 0 1 3 cyc4012 hmem_e h3_notMem hdist4
    rw [hrep0, himp0, OIGInstance.tourProfit_def, tourVertSet_cyc4012]
    have hsum_z : z 0 + z 1 + z 2 ≤ 1 := by
      have hnonneg : ∀ v : Fin 4, 0 ≤ z v := fun v ↦ (hz.1 v).nonneg
      have hsub : ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)), z v ≤ ∑ v : Fin 4, z v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg v
      have hbud := hz.2
      rw [hmw_lb] at hbud
      have h012 : ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)), z v = z 0 + z 1 + z 2 := by
        rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.sum_singleton]
        ring
      linarith
    have hnonneg0 : 0 ≤ 1 - z 0 := sub_nonneg.mpr (hz.1 0).le_one
    have hnonneg1 : 0 ≤ 1 - z 1 := sub_nonneg.mpr (hz.1 1).le_one
    have hnonneg2 : 0 ≤ 1 - z 2 := sub_nonneg.mpr (hz.1 2).le_one
    have hexp : ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)),
        modelWitnessInst.prize v * (1 - z v) =
        1 * (1 - z 0) + 2 * (1 - z 1) + 3 * (1 - z 2) := by
      simp_rw [hmw_prize]
      rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.sum_singleton]
      norm_num; ring
    rw [hexp]
    linarith
  obtain ⟨γPost, hpost⟩ := modelWitnessInst.exists_isOptimalSEP hft_mw res.1
  have hpost_prof : modelWitnessInst.tourProfit res.1 γPost = modelWitnessInst.valueFn res.1 :=
    ((modelWitnessInst.isOptimalSEP_iff_tourProfit_eq_valueFn hft_mw res.1 γPost).mp hpost).2
  exact ⟨⟨h3_notMem, happly_ins, hlen_ins, hprof_ins⟩, ⟨hrepair_feas, hrepair_len⟩, hrep_13,
    ⟨hga.1, hga.2.1, hga.2.2, hres_pos, ⟨γPost, hpost, hpost_prof⟩⟩⟩

private def cyc5012 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 5)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- End-to-end Section 4.1 TSPLIB / FST pseudorandom-prize benchmark witness on `Fin 5`:
verifies explicit pseudorandom prizes `fstRandomPrize` (`74, 15, 56, 97, 38`), `distBudget = 5 =
0.5 * 10`, Proposition 1 (`oigs_models_oig`), and repaired `FollowerPreprocessing` optimality. -/
theorem exists_tsplib_fst_witness :
    let inst := tsplibOIGInstance (0 : Fin 5) fstRandomPrize fstRandomPrize_pos
      (fun e ↦ if e.IsDiag then 0 else 1) 10 5 (by norm_num)
    fstRandomPrize (0 : Fin 5) = 74 ∧
    fstRandomPrize (1 : Fin 5) = 15 ∧
    fstRandomPrize (2 : Fin 5) = 56 ∧
    fstRandomPrize (3 : Fin 5) = 97 ∧
    fstRandomPrize (4 : Fin 5) = 38 ∧
    inst.distBudget = 5 ∧
    inst.feasibleTourFinset.Nonempty ∧
    inst.optValOIGS = inst.optValOIGB ∧
    (∃ γStar, inst.IsOptimalSEP 0 γStar ∧
      PreprocRepairedSpec inst 0 (tourEdgeInd γStar) (tourVertInd γStar)) := by
  intro inst
  have hfst : ∀ i : Fin 5,
      fstRandomPrize i = 1 + (((7141 * i.val + 73) % 100 : ℕ) : ℝ) := fun _ ↦ rfl
  have hp0 : fstRandomPrize (0 : Fin 5) = 74 := by rw [hfst]; norm_num
  have hp1 : fstRandomPrize (1 : Fin 5) = 15 := by rw [hfst]; norm_num
  have hp2 : fstRandomPrize (2 : Fin 5) = 56 := by rw [hfst]; norm_num
  have hp3 : fstRandomPrize (3 : Fin 5) = 97 := by rw [hfst]; norm_num
  have hp4 : fstRandomPrize (4 : Fin 5) = 38 := by rw [hfst]; norm_num
  have hdb : inst.distBudget = 5 := by
    rw [show inst = tsplibOIGInstance (0 : Fin 5) fstRandomPrize fstRandomPrize_pos
      (fun e ↦ if e.IsDiag then 0 else 1) 10 5 (by norm_num) from rfl,
      tsplibOIGInstance_distBudget]
    norm_num
  have hdep_inst : inst.depot = (0 : Fin 5) := rfl
  have hdist_inst : ∀ e, inst.dist e = if e.IsDiag then 0 else 1 := fun _ ↦ rfl
  have hvis : tourVertSet cyc5012 = ({0, 1, 2} : Finset (Fin 5)) := by
    ext v
    simp only [mem_tourVertSet_iff, cyc5012, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hfeas : inst.FeasibleTour cyc5012 := by
    refine ⟨by rw [hdep_inst, hvis]; decide, ?_⟩
    rw [OIGInstance.tourDist_def]
    have hed : cyc5012.edges = ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 5))) := by
      ext e; simp [cyc5012]
    rw [hed]
    have h1 : s((0 : Fin 5), 1) ∉ ({s(1, 2), s(2, 0)} : Finset _) := by decide
    have h2 : s((1 : Fin 5), 2) ∉ ({s(2, 0)} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      hdist_inst, hdist_inst, hdist_inst, hdb]
    simp only [Sym2.mk_isDiag_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hft : inst.feasibleTourFinset.Nonempty :=
    ⟨cyc5012, (inst.mem_feasibleTourFinset_iff _).mpr hfeas⟩
  exact ⟨hp0, hp1, hp2, hp3, hp4, hdb, hft, (inst.oigs_models_oig hft).1,
    exists_isOptimalSEP_preprocRepaired inst hft 0⟩

end AlgorithmsAndBenchmarks

end Papers.arxiv_2407_02959
