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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2405_15963.AuxInequalities
public import Papers.arxiv_2405_15963.BlockMove

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Online Learning of Minimum Linear Arrangement of Cliques (Section 3)

This module formalizes Section 3 of Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk,
and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`):
Algorithm 1 (`alg:cliques`) as a `BehavioralStrategy (cliqueProblem n)`, its relative-order
invariant (`lem:proba_left_or_right`), the per-merge swap bound (`lem:expected_number_of_swaps`),
the moving-cost theorem (`th:ub_moving_cost`), and the `4 ln n` competitive ratio
(`thm:final_comp_ratio_cliques`).

## Main definitions

* `Papers.arxiv_2405_15963.randCliquePermStep`: one randomized moving step on a clique graph.
* `Papers.arxiv_2405_15963.randCliqueStrategy`: Algorithm 1 (`alg:cliques`) as a
  `BehavioralStrategy (cliqueProblem n)`.
* `Papers.arxiv_2405_15963.randCliquePermDist`: law of the permutation maintained by Algorithm 1.

## Main results

* `proba_left_or_right` (`lem:proba_left_or_right`): `P[X ≺ Y] = |X × Y ∩ L_{π₀}| / (|X| · |Y|)`.
* `expected_number_of_swaps` (`lem:expected_number_of_swaps`): per-merge expected swap bound.
* `ub_moving_cost_sharp`, `ub_moving_cost` (`th:ub_moving_cost`): `E[M] ≤ 4 (H_n - 1) |L₀ \ L_{π*}|`
  and `E[M] ≤ 4 H_n |L₀ \ L_{π*}|`.
* `final_comp_ratio_cliques` (`thm:final_comp_ratio_cliques`): `randCliqueStrategy n` is
  `4 ln n`-competitive for all `n ≥ 1`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### MinLA preservation under block moves for clique graphs -/

/-- Moving either component to the other preserves MinLA after a clique merge step. -/
theorem moveBlockTo_isMinLA_clique {n : ℕ} {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)}
    (hG : IsCliqueGraph G) (hπ : IsMinLA G π) {r : Fin n × Fin n}
    (hr : ¬ G.Reachable r.1 r.2) :
    let X := compFinset G r.1
    let Z := compFinset G r.2
    IsMinLA (cliqueMergeStep G r) (moveBlockTo π X Z) ∧
    IsMinLA (cliqueMergeStep G r) (moveBlockTo π Z X) := by
  dsimp only
  set X := compFinset G r.1
  set Z := compFinset G r.2
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have hXZ_ne : X ≠ Z := fun heq ↦ hr (compFinset_eq_iff.mp heq)
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
  have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
  have hcontig := (isMinLA_cliqueGraph_iff hG π).mp hπ
  have hG' := isCliqueGraph_cliqueMergeStep hG r
  have hcomps := (components_cliqueMergeStep hr).1
  constructor
  · rw [isMinLA_cliqueGraph_iff hG']
    intro C hC
    rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hC
    rcases hC with rfl | ⟨hCZ, hCX, hCG⟩
    · exact moveBlockTo_isContiguous_union (hcontig X hX_mem) (hcontig Z hZ_mem) hXZ hneX hneZ
    · exact moveBlockTo_isContiguous_other (hcontig X hX_mem) (hcontig Z hZ_mem) (hcontig C hCG)
        hXZ (disjoint_of_mem_components hCG hX_mem hCX)
        (disjoint_of_mem_components hCG hZ_mem hCZ) hneX hneZ
  · rw [isMinLA_cliqueGraph_iff hG']
    intro C hC
    rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hC
    rcases hC with rfl | ⟨hCZ, hCX, hCG⟩
    · rw [Finset.union_comm]
      exact moveBlockTo_isContiguous_union (hcontig Z hZ_mem) (hcontig X hX_mem) hXZ.symm hneZ hneX
    · exact moveBlockTo_isContiguous_other (hcontig Z hZ_mem) (hcontig X hX_mem) (hcontig C hCG)
        hXZ.symm (disjoint_of_mem_components hCG hZ_mem hCZ)
        (disjoint_of_mem_components hCG hX_mem hCX) hneZ hneX

/-! ### Algorithm 1 (`alg:cliques`) as a `BehavioralStrategy` -/

/-- One randomized moving step on a clique graph `G` and permutation `π` for request `r`:
if `r.1` and `r.2` are in distinct components `X, Z`, move `Z` to `X` with probability
`|X| / (|X| + |Z|)` and move `X` to `Z` with probability `|Z| / (|X| + |Z|)`. -/
noncomputable def randCliquePermStep {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (r : Fin n × Fin n) : PMF (Equiv.Perm (Fin n)) := by
  classical
  exact if ¬ G.Reachable r.1 r.2 then
    let X := compFinset G r.1
    let Z := compFinset G r.2
    have hpos : 0 < X.card + Z.card :=
      Nat.add_pos_left (Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩) _
    (coinPMF X.card Z.card hpos).map fun b ↦
      if b then moveBlockTo π Z X else moveBlockTo π X Z
  else
    PMF.pure π

private theorem randCliquePermStep_of_not_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hnr : ¬ G.Reachable r.1 r.2) :
    randCliquePermStep G π r =
      (coinPMF (compFinset G r.1).card (compFinset G r.2).card
        (Nat.add_pos_left (Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩) _)).map
        fun b ↦ if b then moveBlockTo π (compFinset G r.2) (compFinset G r.1)
          else moveBlockTo π (compFinset G r.1) (compFinset G r.2) := by
  classical
  unfold randCliquePermStep
  split_ifs
  rfl

private theorem randCliquePermStep_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hr : G.Reachable r.1 r.2) :
    randCliquePermStep G π r = PMF.pure π := by
  classical
  unfold randCliquePermStep
  split_ifs
  rfl

/-- **Algorithm 1 (`alg:cliques`, `main.tex:430-436`)**: randomized online algorithm for Minimum
Linear Arrangement of collections of cliques. -/
noncomputable abbrev randCliqueStrategy (n : ℕ) : BehavioralStrategy (cliqueProblem n) where
  Mem := (cliqueProblem n).State
  ValidMem s := IsCliqueGraph s.1 ∧ IsMinLA s.1 s.2
  project s := s
  init s₀ := s₀
  step s r := PMF.map (fun π' ↦ (cliqueMergeStep s.1 r, π')) (randCliquePermStep s.1 s.2 r)
  valid_init {s₀} hs₀ := by
    change s₀.1 = ⊥ at hs₀
    exact ⟨⟨hs₀ ▸ isCliqueGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩, rfl⟩
  valid_step {m} r hm m' hm' := by
    rw [PMF.mem_support_map_iff] at hm'
    obtain ⟨π', hπ'_supp, rfl⟩ := hm'
    have hG' : IsCliqueGraph (cliqueMergeStep m.1 r) := isCliqueGraph_cliqueMergeStep hm.1 r
    by_cases hnr : ¬ m.1.Reachable r.1 r.2
    · rw [randCliquePermStep_of_not_reachable hnr, PMF.mem_support_map_iff] at hπ'_supp
      obtain ⟨b, _, rfl⟩ := hπ'_supp
      have hmin := moveBlockTo_isMinLA_clique hm.1 hm.2 hnr
      have hmin_b : IsMinLA (cliqueMergeStep m.1 r)
          (if b then moveBlockTo m.2 (compFinset m.1 r.2) (compFinset m.1 r.1)
            else moveBlockTo m.2 (compFinset m.1 r.1) (compFinset m.1 r.2)) := by
        cases b <;> [exact hmin.1; exact hmin.2]
      exact ⟨⟨hG', hmin_b⟩, ⟨hm.1, rfl, fun _ ↦ hmin_b, fun hr ↦ absurd hr hnr⟩⟩
    · have hr : m.1.Reachable r.1 r.2 := not_not.mp hnr
      rw [randCliquePermStep_of_reachable hr, PMF.support_pure, Set.mem_singleton_iff] at hπ'_supp
      subst hπ'_supp
      have hnoop : cliqueMergeStep m.1 r = m.1 := cliqueMergeStep_of_reachable hr
      exact ⟨⟨hG', hnoop.symm ▸ hm.2⟩, ⟨hm.1, rfl, fun h ↦ absurd hr h, fun _ ↦ rfl⟩⟩

/-- Law of the permutation produced by `randCliqueStrategy n` after serving `reqs` from `s₀`. -/
noncomputable def randCliquePermDist {n : ℕ} (s₀ : (cliqueProblem n).State)
    (reqs : List (Fin n × Fin n)) : PMF (Equiv.Perm (Fin n)) :=
  ((randCliqueStrategy n).runMemDist (PMF.pure s₀) reqs).map Prod.snd

/-- Every state in the support of `runMemDist` of `randCliqueStrategy n` has deterministic graph
`cliqueGraphAfter s₀.1 reqs` and valid MinLA permutation. -/
theorem randClique_runMemDist_support {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) :
    ∀ s ∈ ((randCliqueStrategy n).runMemDist (PMF.pure s₀) reqs).support,
      s.1 = cliqueGraphAfter s₀.1 reqs ∧ IsCliqueGraph s.1 ∧ IsMinLA s.1 s.2 := by
  have haux : ∀ (μ : PMF (cliqueProblem n).State) (G : SimpleGraph (Fin n))
      (rs : List (Fin n × Fin n)),
      (∀ s ∈ μ.support, s.1 = G ∧ IsCliqueGraph s.1 ∧ IsMinLA s.1 s.2) →
      ∀ s ∈ ((randCliqueStrategy n).runMemDist μ rs).support,
        s.1 = cliqueGraphAfter G rs ∧ IsCliqueGraph s.1 ∧ IsMinLA s.1 s.2 := by
    intro μ G rs
    induction rs generalizing μ G with
    | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
    | cons r rs ih =>
      intro hμ
      rw [BehavioralStrategy.runMemDist_cons, cliqueGraphAfter_cons]
      refine ih _ _ fun s' hs' ↦ ?_
      rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s, hs, hs'_step⟩ := hs'
      obtain ⟨hsG, hs_cl, hs_min⟩ := hμ s hs
      have hval := (randCliqueStrategy n).valid_step r ⟨hs_cl, hs_min⟩ s' hs'_step
      exact ⟨hval.2.2.1.trans (hsG ▸ rfl), hval.1.1, hval.1.2⟩
  refine haux (PMF.pure s₀) s₀.1 reqs fun s hs ↦ ?_
  rw [PMF.support_pure, Set.mem_singleton_iff] at hs
  subst s
  change s₀.1 = ⊥ at hs₀
  exact ⟨rfl, hs₀ ▸ isCliqueGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩

/-- Snoc evolution of `randCliquePermDist`: appending request `r` binds with `randCliquePermStep`
on the deterministic graph `cliqueGraphAfter s₀.1 reqs`. -/
theorem randCliquePermDist_append_singleton {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n) :
    randCliquePermDist s₀ (reqs ++ [r]) =
      (randCliquePermDist s₀ reqs).bind
        (fun π ↦ randCliquePermStep (cliqueGraphAfter s₀.1 reqs) π r) := by
  set μ := (randCliqueStrategy n).runMemDist (PMF.pure s₀) reqs
  set G := cliqueGraphAfter s₀.1 reqs
  have hsupp : ∀ s ∈ μ.support, s.1 = G :=
    fun s hs ↦ (randClique_runMemDist_support hs₀ reqs s hs).1
  ext π'
  rw [randCliquePermDist, randCliquePermDist]
  rw [BehavioralStrategy.runMemDist_append (B := randCliqueStrategy n),
    BehavioralStrategy.runMemDist_cons (B := randCliqueStrategy n),
    BehavioralStrategy.runMemDist_nil (B := randCliqueStrategy n)]
  rw [PMF.map_bind, PMF.bind_map]
  simp only [PMF.bind_apply]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ μ.support
  · congr 1
    have hGs : s.1 = G := hsupp s hs
    change ((randCliquePermStep s.1 s.2 r).map
        (fun π ↦ (cliqueMergeStep s.1 r, π))).map Prod.snd π' =
      randCliquePermStep G s.2 r π'
    rw [PMF.map_comp, hGs]
    change (PMF.map id (randCliquePermStep G s.2 r)) π' = _
    rw [PMF.map_id]
  · have hz : ((randCliqueStrategy n).runMemDist (PMF.pure s₀) reqs) s = 0 :=
      (PMF.apply_eq_zero_iff μ s).mpr hs
    simp [hz]

/-! ### Lemma `lem:proba_left_or_right` (`main.tex:455-462`) -/

/-- **Lemma `lem:proba_left_or_right` (`main.tex:455-462`)**: after serving any request sequence
`reqs` from `s₀` (`s₀.1 = ⊥`), for any two distinct connected components `X, Y` of the revealed
clique graph `G = cliqueGraphAfter ⊥ reqs`, the probability that `X` lies to the left of `Y` equals
`|X × Y ∩ L_{π₀}| / (|X| · |Y|)`. -/
theorem proba_left_or_right {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {X Y : Finset (Fin n)} (hX : X ∈ components (cliqueGraphAfter s₀.1 reqs))
    (hY : Y ∈ components (cliqueGraphAfter s₀.1 reqs)) (hXY : X ≠ Y) :
    permProb (randCliquePermDist s₀ reqs) (fun π ↦ blockLeft π X Y) =
      (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) / ((X.card * Y.card : ℕ) : ℝ) := by
  classical
  induction reqs using List.reverseRecOn generalizing X Y with
  | nil =>
    have hs₀_bot : s₀.1 = ⊥ := hs₀
    rw [cliqueGraphAfter_nil, hs₀_bot] at hX hY
    obtain ⟨x, rfl⟩ := mem_components_iff.mp hX
    obtain ⟨y, rfl⟩ := mem_components_iff.mp hY
    rw [compFinset_bot, compFinset_bot] at hXY ⊢
    have hν : randCliquePermDist s₀ [] = PMF.pure s₀.2 := by
      rw [randCliquePermDist, BehavioralStrategy.runMemDist_nil (B := randCliqueStrategy n),
        PMF.map, PMF.pure_bind]
      rfl
    rw [hν, permProb_eq_sum_indicator]
    rw [Finset.sum_eq_single s₀.2]
    · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.card_singleton, mul_one,
        Nat.cast_one, div_one, Finset.singleton_product_singleton]
      by_cases hlt : s₀.2 x < s₀.2 y
      · have hbl : blockLeft s₀.2 {x} {y} := by
          intro a ha b hb
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hlt
        have hinter : ({(x, y)} ∩ leftOfSet s₀.2 : Finset (Fin n × Fin n)) = {(x, y)} := by
          ext p; simp only [Finset.mem_inter, Finset.mem_singleton, mem_leftOfSet]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hlt⟩⟩
        simp [hbl, hinter]
      · have hbl : ¬ blockLeft s₀.2 {x} {y} := fun h ↦ hlt (h x (Finset.mem_singleton_self x)
          y (Finset.mem_singleton_self y))
        have hinter : ({(x, y)} ∩ leftOfSet s₀.2 : Finset (Fin n × Fin n)) = ∅ := by
          ext p; simp only [Finset.mem_inter, Finset.mem_singleton, mem_leftOfSet,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl; exact hlt
        simp [hbl, hinter]
    · intro π _ hne; simp [PMF.pure_apply_of_ne _ _ hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | append_singleton rs r ih =>
    set G := cliqueGraphAfter s₀.1 rs
    set ν := randCliquePermDist s₀ rs
    have hG_app : cliqueGraphAfter s₀.1 (rs ++ [r]) = cliqueMergeStep G r := by
      rw [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil]
    rw [hG_app] at hX hY
    rw [randCliquePermDist_append_singleton hs₀ rs r]
    by_cases hnr : ¬ G.Reachable r.1 r.2
    · set A := compFinset G r.1
      set B := compFinset G r.2
      have hA_mem : A ∈ components G := compFinset_mem_components G r.1
      have hB_mem : B ∈ components G := compFinset_mem_components G r.2
      have hAB_ne : A ≠ B := fun heq ↦ hnr (compFinset_eq_iff.mp heq)
      have hAB_disj : Disjoint A B := disjoint_of_mem_components hA_mem hB_mem hAB_ne
      have hneA : A.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
      have hneB : B.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
      have hpos : 0 < A.card + B.card := Nat.add_pos_left (Finset.card_pos.mpr hneA) _
      have hsupp_min : ∀ π ∈ ν.support, ∀ C ∈ components G, IsContiguous π C := by
        intro π hπ
        rw [show ν = randCliquePermDist s₀ rs from rfl, randCliquePermDist,
          PMF.mem_support_map_iff] at hπ
        obtain ⟨s, hs, rfl⟩ := hπ
        obtain ⟨hsG, hs_cl, hs_min⟩ := randClique_runMemDist_support hs₀ rs s hs
        change s.1 = G at hsG
        rw [← hsG]
        exact (isMinLA_cliqueGraph_iff hs_cl s.2).mp hs_min
      have hprob_step : ∀ (Q : Equiv.Perm (Fin n) → Prop),
          permProb (ν.bind fun π ↦ randCliquePermStep G π r) Q =
            (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              permProb ν (fun π ↦ Q (moveBlockTo π B A)) +
            (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              permProb ν (fun π ↦ Q (moveBlockTo π A B)) := by
        intro Q
        rw [permProb_bind]
        have hinner : ∀ π : Equiv.Perm (Fin n), permProb (randCliquePermStep G π r) Q =
            (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              (if Q (moveBlockTo π B A) then (1 : ℝ) else 0) +
            (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              (if Q (moveBlockTo π A B) then (1 : ℝ) else 0) := by
          intro π
          rw [randCliquePermStep_of_not_reachable hnr, permProb_eq_sum_indicator,
            Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
          ring
        simp_rw [hinner, mul_add, Finset.sum_add_distrib]
        rw [permProb_eq_sum_indicator, permProb_eq_sum_indicator]
        simp only [Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun π _ ↦ ?_; ring)
      rw [hprob_step]
      have hcomps := (components_cliqueMergeStep hnr).1
      rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hX hY
      have hp_sum_one :
          (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) +
          (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) = 1 := by
        have hposR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        rw [← add_div, ← Nat.cast_add, div_self hposR]
      rcases hX with rfl | ⟨hXB, hXA, hXG⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYG⟩
      · exact absurd rfl hXY
      · have hYA_disj : Disjoint Y A := disjoint_of_mem_components hYG hA_mem hYA
        have hYB_disj : Disjoint Y B := disjoint_of_mem_components hYG hB_mem hYB
        have hneY : Y.Nonempty := nonempty_of_mem_components hYG
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) (A ∪ B) Y) =
            permProb ν (fun π ↦ blockLeft π A Y) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          rw [Finset.union_comm]
          exact (moveBlockTo_blockLeft_union_iff (hsupp_min π hπ B hB_mem)
            (hsupp_min π hπ A hA_mem) (hsupp_min π hπ Y hYG)
            hAB_disj.symm hYB_disj hYA_disj hneB hneA hneY).1
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) (A ∪ B) Y) =
            permProb ν (fun π ↦ blockLeft π B Y) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          exact (moveBlockTo_blockLeft_union_iff (hsupp_min π hπ A hA_mem)
            (hsupp_min π hπ B hB_mem) (hsupp_min π hπ Y hYG)
            hAB_disj hYA_disj hYB_disj hneA hneB hneY).1
        rw [h1, h2, ih hA_mem hYG hYA.symm, ih hB_mem hYG hYB.symm]
        have hcard_union : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        have hcard_inter : (((A ∪ B) ×ˢ Y) ∩ leftOfSet s₀.2).card =
            ((A ×ˢ Y) ∩ leftOfSet s₀.2).card + ((B ×ˢ Y) ∩ leftOfSet s₀.2).card := by
          rw [Finset.union_product, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]
          rintro ⟨u, v⟩ h1' h2'
          rw [Finset.mem_inter, Finset.mem_product] at h1' h2'
          exact Finset.disjoint_left.mp hAB_disj h1'.1.1 h2'.1.1
        rw [hcard_union, hcard_inter]
        have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneA).ne'
        have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneB).ne'
        have hY_ne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneY).ne'
        have hAB_neR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        push_cast
        field_simp
      · have hXA_disj : Disjoint X A := disjoint_of_mem_components hXG hA_mem hXA
        have hXB_disj : Disjoint X B := disjoint_of_mem_components hXG hB_mem hXB
        have hneX : X.Nonempty := nonempty_of_mem_components hXG
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) X (A ∪ B)) =
            permProb ν (fun π ↦ blockLeft π X A) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          rw [Finset.union_comm]
          exact (moveBlockTo_blockLeft_union_iff (hsupp_min π hπ B hB_mem)
            (hsupp_min π hπ A hA_mem) (hsupp_min π hπ X hXG)
            hAB_disj.symm hXB_disj hXA_disj hneB hneA hneX).2
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) X (A ∪ B)) =
            permProb ν (fun π ↦ blockLeft π X B) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          exact (moveBlockTo_blockLeft_union_iff (hsupp_min π hπ A hA_mem)
            (hsupp_min π hπ B hB_mem) (hsupp_min π hπ X hXG)
            hAB_disj hXA_disj hXB_disj hneA hneB hneX).2
        rw [h1, h2, ih hXG hA_mem hXA, ih hXG hB_mem hXB]
        have hcard_union : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        have hcard_inter : ((X ×ˢ (A ∪ B)) ∩ leftOfSet s₀.2).card =
            ((X ×ˢ A) ∩ leftOfSet s₀.2).card + ((X ×ˢ B) ∩ leftOfSet s₀.2).card := by
          rw [Finset.product_union, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]
          rintro ⟨u, v⟩ h1' h2'
          rw [Finset.mem_inter, Finset.mem_product] at h1' h2'
          exact Finset.disjoint_left.mp hAB_disj h1'.1.2 h2'.1.2
        rw [hcard_union, hcard_inter]
        have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneA).ne'
        have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneB).ne'
        have hX_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneX).ne'
        have hAB_neR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        push_cast
        field_simp
      · have hXA_disj : Disjoint X A := disjoint_of_mem_components hXG hA_mem hXA
        have hXB_disj : Disjoint X B := disjoint_of_mem_components hXG hB_mem hXB
        have hYA_disj : Disjoint Y A := disjoint_of_mem_components hYG hA_mem hYA
        have hYB_disj : Disjoint Y B := disjoint_of_mem_components hYG hB_mem hYB
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) X Y) =
            permProb ν (fun π ↦ blockLeft π X Y) :=
          permProb_congr_on_support fun π hπ ↦
            moveBlockTo_blockLeft_other_iff (hsupp_min π hπ B hB_mem)
              (hsupp_min π hπ A hA_mem) hAB_disj.symm hXB_disj hYB_disj hneB hneA
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) X Y) =
            permProb ν (fun π ↦ blockLeft π X Y) :=
          permProb_congr_on_support fun π hπ ↦
            moveBlockTo_blockLeft_other_iff (hsupp_min π hπ A hA_mem)
              (hsupp_min π hπ B hB_mem) hAB_disj hXA_disj hYA_disj hneA hneB
        rw [h1, h2, ← add_mul, hp_sum_one, one_mul, ih hXG hYG hXY]
    · have hr : G.Reachable r.1 r.2 := not_not.mp hnr
      have hnoop : cliqueMergeStep G r = G := cliqueMergeStep_of_reachable hr
      rw [hnoop] at hX hY
      have hbind : ν.bind (fun π ↦ randCliquePermStep G π r) = ν := by
        simp_rw [randCliquePermStep_of_reachable hr, PMF.bind_pure]
      rw [hbind]
      exact ih hX hY hXY

/-! ### Lemma `lem:expected_number_of_swaps` (`main.tex:496-505`) -/

/-- **Lemma `lem:expected_number_of_swaps` (`main.tex:496-505`)**: at a genuine merge step of
components `X` and `Z` in `G = cliqueGraphAfter ⊥ reqs`, for any third component `Y` and any
reference permutation `πStar` in which `X ∪ Z` and `Y` are contiguous, the expected number of swaps
between `Y` and `X ∪ Z` is bounded by
`(2 |X| / (|X| + |Z|)) · |L_{Z, Y} ∩ (L_{π₀} \ L_{π*})| +
 (2 |Z| / (|X| + |Z|)) · |L_{X, Y} ∩ (L_{π₀} \ L_{π*})|`. -/
theorem expected_number_of_swaps {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {r : Fin n × Fin n} (hnr : ¬ (cliqueGraphAfter s₀.1 reqs).Reachable r.1 r.2)
    {Y : Finset (Fin n)}
    (hY : Y ∈ (((components (cliqueGraphAfter s₀.1 reqs)).erase
      (compFinset (cliqueGraphAfter s₀.1 reqs) r.1)).erase
      (compFinset (cliqueGraphAfter s₀.1 reqs) r.2)))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : IsMinLA (cliqueMergeStep (cliqueGraphAfter s₀.1 reqs) r) πStar) :
    let G := cliqueGraphAfter s₀.1 reqs
    let X := compFinset G r.1
    let Z := compFinset G r.2
    ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
      permProb (randCliquePermDist s₀ reqs) (fun π ↦ blockBetween π X Y Z) ≤
      (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) +
      (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) := by
  classical
  dsimp only
  set G := cliqueGraphAfter s₀.1 reqs
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set ν := randCliquePermDist s₀ reqs
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  rw [Finset.mem_erase, Finset.mem_erase] at hY
  obtain ⟨hYZ_ne, hYX_ne, hY_mem⟩ := hY
  have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
  have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
  have hneY : Y.Nonempty := nonempty_of_mem_components hY_mem
  have hG_cl : IsCliqueGraph G := by
    have haux : ∀ (G₀ : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        IsCliqueGraph G₀ → IsCliqueGraph (cliqueGraphAfter G₀ rs) := by
      intro G₀ rs; induction rs generalizing G₀ with
      | nil => rw [cliqueGraphAfter_nil]; exact id
      | cons a as ih =>
        intro h; rw [cliqueGraphAfter_cons]; exact ih _ (isCliqueGraph_cliqueMergeStep h a)
    have hs₀_bot : s₀.1 = ⊥ := hs₀
    exact haux s₀.1 reqs (hs₀_bot ▸ isCliqueGraph_bot)
  have hG'_cl : IsCliqueGraph (cliqueMergeStep G r) := isCliqueGraph_cliqueMergeStep hG_cl r
  have hcomps := (components_cliqueMergeStep hnr).1
  have hXZ_contig : IsContiguous πStar (X ∪ Z) :=
    (isMinLA_cliqueGraph_iff hG'_cl πStar).mp hπStar (X ∪ Z)
      (by rw [hcomps]; exact Finset.mem_insert_self ..)
  have hY_contig : IsContiguous πStar Y :=
    (isMinLA_cliqueGraph_iff hG'_cl πStar).mp hπStar Y
      (by rw [hcomps]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hYZ_ne, Finset.mem_erase.mpr ⟨hYX_ne, hY_mem⟩⟩))
  have hUZY_disj : Disjoint (X ∪ Z) Y :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_of_mem_components hX_mem hY_mem hYX_ne.symm,
       disjoint_of_mem_components hZ_mem hY_mem hYZ_ne.symm⟩
  have hcoeff_nn : 0 ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by
    positivity
  have hX_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneX).ne'
  have hZ_ne : (Z.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneZ).ne'
  have hY_ne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneY).ne'
  have hXZ_neR : ((X.card + Z.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.add_pos_left (Finset.card_pos.mpr hneX) _).ne'
  rcases block_left_or_right hXZ_contig hY_contig hUZY_disj with hUZY | hYUZ
  · have hprob_le : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
        permProb ν (fun π ↦ blockLeft π Y Z) + permProb ν (fun π ↦ blockLeft π Y X) := by
      have h1 : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
          permProb ν (fun π ↦ blockLeft π Y Z ∨ blockLeft π Y X) :=
        permProb_mono_on_support fun π _ hbet ↦ by
          rcases hbet with ⟨_, hYZ⟩ | ⟨_, hYX⟩
          · exact Or.inl hYZ
          · exact Or.inr hYX
      exact h1.trans (permProb_or_le ν _ _)
    have hsub_YZ : (Y ×ˢ Z) ∩ leftOfSet s₀.2 ⊆
        pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨y, z⟩ hyz
      rw [Finset.mem_inter, Finset.mem_product] at hyz
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inr hyz.1, mem_leftOfSet.mp hyz.2,
        hUZY z (Finset.mem_union_right X hyz.1.2) y hyz.1.1⟩
    have hsub_YX : (Y ×ˢ X) ∩ leftOfSet s₀.2 ⊆
        pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨y, x⟩ hyx
      rw [Finset.mem_inter, Finset.mem_product] at hyx
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inr hyx.1, mem_leftOfSet.mp hyx.2,
        hUZY x (Finset.mem_union_left Z hyx.1.2) y hyx.1.1⟩
    have hc1 : (((Y ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_YZ)
    have hc2 : (((Y ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_YX)
    have hp1 := proba_left_or_right hs₀ reqs hY_mem hZ_mem hYZ_ne
    have hp2 := proba_left_or_right hs₀ reqs hY_mem hX_mem hYX_ne
    calc ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)
        ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            (permProb ν (fun π ↦ blockLeft π Y Z) + permProb ν (fun π ↦ blockLeft π Y X)) :=
          mul_le_mul_of_nonneg_left hprob_le hcoeff_nn
      _ = (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Y ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Y ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) := by
          rw [hp1, hp2]; push_cast; field_simp
      _ ≤ (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) := by
          gcongr
  · have hprob_le : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
        permProb ν (fun π ↦ blockLeft π Z Y) + permProb ν (fun π ↦ blockLeft π X Y) := by
      have h1 : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
          permProb ν (fun π ↦ blockLeft π Z Y ∨ blockLeft π X Y) :=
        permProb_mono_on_support fun π _ hbet ↦ by
          rcases hbet with ⟨hXY, _⟩ | ⟨hZY, _⟩
          · exact Or.inr hXY
          · exact Or.inl hZY
      exact h1.trans (permProb_or_le ν _ _)
    have hsub_ZY : (Z ×ˢ Y) ∩ leftOfSet s₀.2 ⊆
        pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨z, y⟩ hzy
      rw [Finset.mem_inter, Finset.mem_product] at hzy
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inl hzy.1, mem_leftOfSet.mp hzy.2,
        hYUZ y hzy.1.2 z (Finset.mem_union_right X hzy.1.1)⟩
    have hsub_XY : (X ×ˢ Y) ∩ leftOfSet s₀.2 ⊆
        pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_inter, Finset.mem_product] at hxy
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inl hxy.1, mem_leftOfSet.mp hxy.2,
        hYUZ y hxy.1.2 x (Finset.mem_union_left Z hxy.1.1)⟩
    have hc1 : (((Z ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_ZY)
    have hc2 : (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_XY)
    have hp1 := proba_left_or_right hs₀ reqs hZ_mem hY_mem hYZ_ne.symm
    have hp2 := proba_left_or_right hs₀ reqs hX_mem hY_mem hYX_ne.symm
    calc ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)
        ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            (permProb ν (fun π ↦ blockLeft π Z Y) + permProb ν (fun π ↦ blockLeft π X Y)) :=
          mul_le_mul_of_nonneg_left hprob_le hcoeff_nn
      _ = (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Z ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) := by
          rw [hp1, hp2]; push_cast; field_simp
      _ ≤ (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) := by
          gcongr

/-! ### Theorem `th:ub_moving_cost` (`main.tex:571-576`) and `thm:final_comp_ratio_cliques` -/

/-- Harmonic moving potential of a pair `(u, v)` at graph `G`:
`2 (H_{|C_G(u)|} - 1) + 2 (H_{|C_G(v)|} - 1)`. -/
private noncomputable def movingPotential {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    ℝ :=
  2 * ((harmonic (compFinset G p.1).card : ℝ) - 1) +
    2 * ((harmonic (compFinset G p.2).card : ℝ) - 1)

private theorem movingPotential_bot {n : ℕ} (p : Fin n × Fin n) :
    movingPotential (⊥ : SimpleGraph (Fin n)) p = 0 := by
  simp [movingPotential, compFinset_bot, harmonic_succ]

private theorem harmonic_mono_real {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  have hsub := sub_div_le_harmonic_sub_real h
  have hnn : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) := by positivity
  linarith

private theorem movingPotential_le {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    movingPotential G p ≤ 4 * ((harmonic n : ℝ) - 1) := by
  have h1 : (compFinset G p.1).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h2 : (compFinset G p.2).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hh1 : (harmonic (compFinset G p.1).card : ℝ) ≤ (harmonic n : ℝ) := harmonic_mono_real h1
  have hh2 : (harmonic (compFinset G p.2).card : ℝ) ≤ (harmonic n : ℝ) := harmonic_mono_real h2
  unfold movingPotential
  linarith

/-- One-step expected cost of `randCliqueStrategy n` on a request `r` from the distribution after
`pre` is bounded by the change in `∑ p ∈ L_{π₀} \ L_{π*}, movingPotential G p`. -/
private theorem randClique_step_cost_le_potential {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (pre : List (Fin n × Fin n)) (r : Fin n × Fin n)
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : IsMinLA (cliqueMergeStep (cliqueGraphAfter s₀.1 pre) r) πStar) :
    let G := cliqueGraphAfter s₀.1 pre
    let G' := cliqueMergeStep G r
    let μ := (randCliqueStrategy n).runMemDist (PMF.pure s₀) pre
    (∑' s, μ s * (randCliqueStrategy n).stepExpectedCost s r) ≤
      ENNReal.ofReal
        (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar, (movingPotential G' p - movingPotential G p)) := by
  classical
  dsimp only
  set G := cliqueGraphAfter s₀.1 pre
  set G' := cliqueMergeStep G r
  set μ := (randCliqueStrategy n).runMemDist (PMF.pure s₀) pre
  set ν := randCliquePermDist s₀ pre
  set I := leftOfSet s₀.2 \ leftOfSet πStar
  by_cases hnr : ¬ G.Reachable r.1 r.2
  · set X := compFinset G r.1
    set Z := compFinset G r.2
    set S := ((components G).erase X).erase Z
    have hX_mem : X ∈ components G := compFinset_mem_components G r.1
    have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
    have hXZ_ne : X ≠ Z := fun heq ↦ hnr (compFinset_eq_iff.mp heq)
    have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
    have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
    have hpos : 0 < X.card + Z.card := Nat.add_pos_left (Finset.card_pos.mpr hneX) _
    have hstep_eval : ∀ s ∈ μ.support,
        (randCliqueStrategy n).stepExpectedCost s r =
          ENNReal.ofReal (∑ Y ∈ S,
            if blockBetween s.2 X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) := by
      intro s hs
      obtain ⟨hsG, hs_cl, hs_min⟩ := randClique_runMemDist_support hs₀ pre s hs
      have hcontig : ∀ C ∈ components G, IsContiguous s.2 C := by
        change s.1 = G at hsG; rw [← hsG]
        exact (isMinLA_cliqueGraph_iff hs_cl s.2).mp hs_min
      have hstep_s : (randCliqueStrategy n).step s r =
          (coinPMF X.card Z.card hpos).map fun b ↦
            (G', if b then moveBlockTo s.2 Z X else moveBlockTo s.2 X Z) := by
        change PMF.map (fun π' ↦ (cliqueMergeStep s.1 r, π')) (randCliquePermStep s.1 s.2 r) = _
        change s.1 = G at hsG
        rw [hsG, randCliquePermStep_of_not_reachable hnr, PMF.map_comp]
        rfl
      rw [BehavioralStrategy.stepExpectedCost, hstep_s, Cslib.Probability.PMF.tsum_map_mul,
        tsum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true, coinPMF_false]
      change (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 X Z) : ℝ≥0∞) +
        (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 Z X) : ℝ≥0∞) = _
      rw [kendallDist_moveBlockTo hcontig hX_mem hZ_mem hXZ_ne,
        kendallDist_moveBlockTo hcontig hZ_mem hX_mem hXZ_ne.symm]
      have hS_sym : ((components G).erase Z).erase X = S := Finset.erase_right_comm
      have hbet_sym : ∀ Y, blockBetween s.2 Z Y X ↔ blockBetween s.2 X Y Z := fun Y ↦ by
        simp only [blockBetween_iff, or_comm]
      rw [hS_sym]
      simp_rw [hbet_sym]
      rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ ↦ by split_ifs <;> positivity)]
      rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hbet : blockBetween s.2 X Y Z
      · simp only [hbet, ↓reduceIte]
        rw [ENNReal.ofReal_div_of_pos (by positivity)]
        simp only [ENNReal.ofReal_natCast]
        have hEq :
            (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) * ((X.card * Y.card : ℕ) : ℝ≥0∞) +
            (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) * ((Z.card * Y.card : ℕ) : ℝ≥0∞) =
            ((2 * X.card * Z.card * Y.card : ℕ) : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) := by
          simp only [div_eq_mul_inv]
          rw [mul_right_comm (Z.card : ℝ≥0∞), mul_right_comm (X.card : ℝ≥0∞), ← add_mul]
          congr 1
          push_cast
          ring
        exact hEq
      · simp [hbet]
    have htsum_eq : (∑' s, μ s * (randCliqueStrategy n).stepExpectedCost s r) =
        ENNReal.ofReal (∑ Y ∈ S,
          ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)) := by
      have h1 : (∑' s, μ s * (randCliqueStrategy n).stepExpectedCost s r) =
          ∑' s, μ s * ENNReal.ofReal (∑ Y ∈ S,
            if blockBetween s.2 X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) := by
        refine tsum_congr fun s ↦ ?_
        by_cases hs : s ∈ μ.support
        · rw [hstep_eval s hs]
        · simp [(PMF.apply_eq_zero_iff μ s).mpr hs]
      rw [h1]
      have hmap := Cslib.Probability.PMF.tsum_map_mul μ Prod.snd (fun π ↦
        ENNReal.ofReal (∑ Y ∈ S,
          if blockBetween π X Y Z then
            ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
          else 0))
      rw [← hmap]
      change ∑' π : Equiv.Perm (Fin n), ν π * ENNReal.ofReal _ = _
      rw [tsum_fintype]
      have htoReal : ∀ π : Equiv.Perm (Fin n),
          ν π * ENNReal.ofReal (∑ Y ∈ S,
            if blockBetween π X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) =
          ENNReal.ofReal ((ν π).toReal * ∑ Y ∈ S,
            if blockBetween π X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) := fun π ↦ by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top ν π)]
      simp_rw [htoReal]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun Y _ ↦ by split_ifs <;> positivity))]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [permProb_eq_sum_indicator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      split_ifs <;> ring
    rw [htsum_eq]
    apply ENNReal.ofReal_le_ofReal
    have hswaps : (∑ Y ∈ S,
        ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
          permProb ν (fun π ↦ blockBetween π X Y Z)) ≤
        ∑ Y ∈ S,
          ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              ((pairSet Z Y ∩ I).card : ℝ) +
            (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              ((pairSet X Y ∩ I).card : ℝ)) :=
      Finset.sum_le_sum fun Y hY ↦ expected_number_of_swaps hs₀ pre hnr hY hπStar
    have hcard_as_sum : ∀ (A : Finset (Fin n)),
        (∑ Y ∈ S, ((pairSet A Y ∩ I).card : ℝ)) =
          ∑ p ∈ I, ∑ Y ∈ S, if p ∈ pairSet A Y then (1 : ℝ) else 0 := by
      intro A
      have h1 : ∀ Y ∈ S, ((pairSet A Y ∩ I).card : ℝ) =
          ∑ p ∈ I, if p ∈ pairSet A Y then (1 : ℝ) else 0 := by
        intro Y _
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hrewrite : (∑ Y ∈ S,
          ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet Z Y ∩ I).card : ℝ) +
            (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet X Y ∩ I).card : ℝ))) =
        ∑ p ∈ I,
          ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              (∑ Y ∈ S, if p ∈ pairSet Z Y then (1 : ℝ) else 0) +
            (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              (∑ Y ∈ S, if p ∈ pairSet X Y then (1 : ℝ) else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcard_as_sum Z, hcard_as_sum X, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine hswaps.trans (hrewrite ▸ Finset.sum_le_sum fun p _ ↦ ?_)
    rcases p with ⟨u, v⟩
    have hAB_disj : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
    have hcard_union : (X ∪ Z).card = X.card + Z.card := Finset.card_union_of_disjoint hAB_disj
    have hstep_X : 2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) ≤
        2 * ((harmonic (X ∪ Z).card : ℝ) - (harmonic X.card : ℝ)) := by
      rw [hcard_union, mul_div_assoc]
      have hsub := sub_div_le_harmonic_sub_real (Nat.le_add_right X.card Z.card)
      have hdiff : X.card + Z.card - X.card = Z.card := by omega
      rw [hdiff] at hsub
      linarith
    have hstep_Z : 2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) ≤
        2 * ((harmonic (X ∪ Z).card : ℝ) - (harmonic Z.card : ℝ)) := by
      rw [hcard_union, mul_div_assoc]
      have hsub := sub_div_le_harmonic_sub_real (Nat.le_add_left Z.card X.card)
      have hdiff : X.card + Z.card - Z.card = X.card := by omega
      rw [hdiff] at hsub
      linarith
    have hcomp_delta : ∀ w : Fin n,
        (0 : ℝ) ≤ (harmonic (compFinset G' w).card : ℝ) - (harmonic (compFinset G w).card : ℝ) ∧
        (w ∈ X → (compFinset G' w).card = (X ∪ Z).card ∧ (compFinset G w).card = X.card) ∧
        (w ∈ Z → (compFinset G' w).card = (X ∪ Z).card ∧ (compFinset G w).card = Z.card) := by
      intro w
      have hsub : compFinset G w ⊆ compFinset G' w := fun z hz ↦
        mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_cliqueMergeStep G r))
      have hmono : (harmonic (compFinset G w).card : ℝ) ≤ (harmonic (compFinset G' w).card : ℝ) :=
        harmonic_mono_real (Finset.card_le_card hsub)
      refine ⟨by linarith, fun hwX ↦ ?_, fun hwZ ↦ ?_⟩
      · have hr1 : G.Reachable r.1 w := mem_compFinset.mp hwX
        exact ⟨congr_arg Finset.card (compFinset_cliqueMergeStep_of_mem hnr (Or.inl hr1)),
          congr_arg Finset.card (compFinset_eq_iff.mpr hr1.symm)⟩
      · have hr2 : G.Reachable r.2 w := mem_compFinset.mp hwZ
        exact ⟨congr_arg Finset.card (compFinset_cliqueMergeStep_of_mem hnr (Or.inr hr2)),
          congr_arg Finset.card (compFinset_eq_iff.mpr hr2.symm)⟩
    have hcount_le : ∀ (A : Finset (Fin n)), (A = X ∨ A = Z) →
        (∑ Y ∈ S, if (u, v) ∈ pairSet A Y then (1 : ℝ) else 0) ≤
          if (u ∈ A ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ A ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0 := by
      intro A hA
      have hdisj_A : ∀ Y ∈ S, Disjoint A Y := fun Y hY ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hY
        rcases hA with rfl | rfl
        · exact disjoint_of_mem_components hX_mem hY.2.2 hY.2.1.symm
        · exact disjoint_of_mem_components hZ_mem hY.2.2 hY.1.symm
      have hmem_pair : ∀ Y ∈ S, (u, v) ∈ pairSet A Y →
          (u ∈ A ∧ v ∈ Y ∧ v ∉ X ∧ v ∉ Z ∧ Y = compFinset G v) ∨
          (v ∈ A ∧ u ∈ Y ∧ u ∉ X ∧ u ∉ Z ∧ Y = compFinset G u) := by
        intro Y hY hmem
        rw [Finset.mem_erase, Finset.mem_erase] at hY
        have hYX := disjoint_of_mem_components hY.2.2 hX_mem hY.2.1
        have hYZ := disjoint_of_mem_components hY.2.2 hZ_mem hY.1
        obtain ⟨z, rfl⟩ := mem_components_iff.mp hY.2.2
        rw [mem_pairSet] at hmem
        rcases hmem with ⟨huA, hvY⟩ | ⟨huY, hvA⟩
        · exact Or.inl ⟨huA, hvY, Finset.disjoint_left.mp hYX hvY,
            Finset.disjoint_left.mp hYZ hvY, compFinset_eq_iff.mpr (mem_compFinset.mp hvY)⟩
        · exact Or.inr ⟨hvA, huY, Finset.disjoint_left.mp hYX huY,
            Finset.disjoint_left.mp hYZ huY, compFinset_eq_iff.mpr (mem_compFinset.mp huY)⟩
      split_ifs with hcond
      · rcases hcond with ⟨huA, hvX, hvZ⟩ | ⟨hvA, huX, huZ⟩
        · have hle : (∑ Y ∈ S, if (u, v) ∈ pairSet A Y then (1 : ℝ) else 0) ≤
              ∑ Y ∈ S, if Y = compFinset G v then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun Y hY ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              rcases hmem_pair Y hY h1 with ⟨_, _, _, _, heq⟩ | ⟨_, huY, _, _, _⟩
              · exact h2 heq
              · exact Finset.disjoint_left.mp (hdisj_A Y hY) huA huY
            · positivity
            · exact le_rfl
          exact hle.trans (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
        · have hle : (∑ Y ∈ S, if (u, v) ∈ pairSet A Y then (1 : ℝ) else 0) ≤
              ∑ Y ∈ S, if Y = compFinset G u then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun Y hY ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              rcases hmem_pair Y hY h1 with ⟨_, hvY, _, _, _⟩ | ⟨_, _, _, _, heq⟩
              · exact Finset.disjoint_left.mp (hdisj_A Y hY) hvA hvY
              · exact h2 heq
            · positivity
            · exact le_rfl
          exact hle.trans (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
      · have hzero : ∀ Y ∈ S, (u, v) ∉ pairSet A Y := fun Y hY hmem ↦ by
          rcases hmem_pair Y hY hmem with ⟨huA, _, hvX, hvZ, _⟩ | ⟨hvA, _, huX, huZ, _⟩
          · exact hcond (Or.inl ⟨huA, hvX, hvZ⟩)
          · exact hcond (Or.inr ⟨hvA, huX, huZ⟩)
        rw [Finset.sum_eq_zero fun Y hY ↦ by simp [hzero Y hY]]
    have hcZ := hcount_le Z (Or.inr rfl)
    have hcX := hcount_le X (Or.inl rfl)
    have hd_u := hcomp_delta u
    have hd_v := hcomp_delta v
    have hΔΦ : movingPotential G' (u, v) - movingPotential G (u, v) =
        2 * ((harmonic (compFinset G' u).card : ℝ) - (harmonic (compFinset G u).card : ℝ)) +
        2 * ((harmonic (compFinset G' v).card : ℝ) - (harmonic (compFinset G v).card : ℝ)) := by
      unfold movingPotential; ring
    rw [hΔΦ]
    have hcoeffX_nn : 0 ≤ 2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by positivity
    have hcoeffZ_nn : 0 ≤ 2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by positivity
    have hle_both :
        (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (∑ Y ∈ S, if (u, v) ∈ pairSet Z Y then (1 : ℝ) else 0) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (∑ Y ∈ S, if (u, v) ∈ pairSet X Y then (1 : ℝ) else 0) ≤
        (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (if (u ∈ Z ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ Z ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (if (u ∈ X ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ X ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0) :=
      add_le_add (mul_le_mul_of_nonneg_left hcZ hcoeffX_nn)
        (mul_le_mul_of_nonneg_left hcX hcoeffZ_nn)
    refine hle_both.trans ?_
    by_cases huX : u ∈ X <;> by_cases huZ : u ∈ Z <;>
      by_cases hvX : v ∈ X <;> by_cases hvZ : v ∈ Z
    all_goals try exact absurd huZ (Finset.disjoint_left.mp hAB_disj huX)
    all_goals try exact absurd hvZ (Finset.disjoint_left.mp hAB_disj hvX)
    all_goals simp only [huX, huZ, hvX, hvZ, not_false_eq_true, not_true_eq_false, and_true,
      and_false, or_self, or_true, or_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · linarith [hd_u.1, hd_v.1]
    · linarith [hd_u.1, hd_v.1]
    · obtain ⟨h1, h2⟩ := hd_u.2.1 huX; rw [h1, h2]; linarith [hstep_X, hd_v.1]
    · linarith [hd_u.1, hd_v.1]
    · linarith [hd_u.1, hd_v.1]
    · obtain ⟨h1, h2⟩ := hd_u.2.2 huZ; rw [h1, h2]; linarith [hstep_Z, hd_v.1]
    · obtain ⟨h1, h2⟩ := hd_v.2.1 hvX; rw [h1, h2]; linarith [hstep_X, hd_u.1]
    · obtain ⟨h1, h2⟩ := hd_v.2.2 hvZ; rw [h1, h2]; linarith [hstep_Z, hd_u.1]
    · linarith [hd_u.1, hd_v.1]
  · have hr : G.Reachable r.1 r.2 := not_not.mp hnr
    have hG'_eq : G' = G := cliqueMergeStep_of_reachable hr
    have hzero : (∑' s, μ s * (randCliqueStrategy n).stepExpectedCost s r) = 0 := by
      refine tsum_eq_zero_iff.mpr fun s ↦ ?_
      by_cases hs : s ∈ μ.support
      · have hsG : s.1 = G := (randClique_runMemDist_support hs₀ pre s hs).1
        have hstep_s : (randCliqueStrategy n).step s r = PMF.pure s := by
          change PMF.map (fun π' ↦ (cliqueMergeStep s.1 r, π')) (randCliquePermStep s.1 s.2 r) = _
          rw [hsG, randCliquePermStep_of_reachable hr, PMF.map, PMF.pure_bind]
          change PMF.pure (G', s.2) = PMF.pure s
          rw [hG'_eq, ← hsG]
        rw [BehavioralStrategy.stepExpectedCost, hstep_s, tsum_eq_single s (fun s' hs' ↦ by
          simp [PMF.pure_apply_of_ne _ _ hs'])]
        simp [kendallDist_self]
      · simp [(PMF.apply_eq_zero_iff μ s).mpr hs]
    rw [hzero, hG'_eq]
    simp

/-- **Sharp form of Theorem `th:ub_moving_cost`**: for any request sequence `reqs` and any
permutation `πStar` that is a MinLA of every intermediate clique graph along `reqs`,
`E[M] ≤ 4 (H_n - 1) |L_{π₀} \ L_{π*}|`. -/
theorem ub_moving_cost_sharp {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : ∀ pre suf, pre ++ suf = reqs →
      IsMinLA (cliqueGraphAfter s₀.1 pre) πStar) :
    (randCliqueStrategy n).expectedCost s₀ reqs ≤
      ENNReal.ofReal (4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ)) := by
  have hmain : ∀ (pre : List (Fin n × Fin n)),
      (∀ p s, p ++ s = pre → IsMinLA (cliqueGraphAfter s₀.1 p) πStar) →
      (randCliqueStrategy n).expectedCost s₀ pre ≤
        ENNReal.ofReal
          (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
            movingPotential (cliqueGraphAfter s₀.1 pre) p) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _
      rw [BehavioralStrategy.expectedCost_nil, cliqueGraphAfter_nil]
      have hs₀_bot : s₀.1 = ⊥ := hs₀
      rw [hs₀_bot]
      simp [movingPotential_bot]
    | append_singleton rs r ih =>
      intro hall
      have hall_rs : ∀ p s, p ++ s = rs → IsMinLA (cliqueGraphAfter s₀.1 p) πStar := by
        intro p s hps
        exact hall p (s ++ [r]) (by rw [← List.append_assoc, hps])
      have hih := ih hall_rs
      have hmin_r : IsMinLA (cliqueMergeStep (cliqueGraphAfter s₀.1 rs) r) πStar := by
        have h := hall (rs ++ [r]) [] (List.append_nil _)
        rwa [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil] at h
      have hstep := randClique_step_cost_le_potential hs₀ rs r hmin_r
      rw [BehavioralStrategy.expectedCost, ← BehavioralStrategy.expectedCostDist_pure,
        BehavioralStrategy.expectedCostDist_append, BehavioralStrategy.expectedCostDist_cons,
        BehavioralStrategy.expectedCostDist_nil, add_zero]
      change (randCliqueStrategy n).expectedCostDist (PMF.pure s₀) rs +
        (∑' s, ((randCliqueStrategy n).runMemDist (PMF.pure s₀) rs) s *
          (randCliqueStrategy n).stepExpectedCost s r) ≤ _
      rw [BehavioralStrategy.expectedCostDist_pure]
      change (randCliqueStrategy n).expectedCost s₀ rs + _ ≤ _
      have hnn1 : 0 ≤ ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
          movingPotential (cliqueGraphAfter s₀.1 rs) p := by
        refine Finset.sum_nonneg fun p _ ↦ ?_
        have h1 : (1 : ℝ) ≤ (harmonic (compFinset (cliqueGraphAfter s₀.1 rs) p.1).card : ℝ) := by
          have hc : 1 ≤ (compFinset (cliqueGraphAfter s₀.1 rs) p.1).card :=
            Finset.card_pos.mpr ⟨p.1, self_mem_compFinset _ _⟩
          have := harmonic_mono_real hc
          rw [harmonic_succ, harmonic_zero] at this
          norm_num at this
          exact this
        have h2 : (1 : ℝ) ≤ (harmonic (compFinset (cliqueGraphAfter s₀.1 rs) p.2).card : ℝ) := by
          have hc : 1 ≤ (compFinset (cliqueGraphAfter s₀.1 rs) p.2).card :=
            Finset.card_pos.mpr ⟨p.2, self_mem_compFinset _ _⟩
          have := harmonic_mono_real hc
          rw [harmonic_succ, harmonic_zero] at this
          norm_num at this
          exact this
        unfold movingPotential; linarith
      have hnn2 : 0 ≤ ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
          (movingPotential (cliqueMergeStep (cliqueGraphAfter s₀.1 rs) r) p -
            movingPotential (cliqueGraphAfter s₀.1 rs) p) := by
        refine Finset.sum_nonneg fun p _ ↦ ?_
        have h1 : (harmonic (compFinset (cliqueGraphAfter s₀.1 rs) p.1).card : ℝ) ≤
            (harmonic (compFinset (cliqueMergeStep (cliqueGraphAfter s₀.1 rs) r) p.1).card : ℝ) :=
          harmonic_mono_real (Finset.card_le_card fun z hz ↦
            mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_cliqueMergeStep _ r)))
        have h2 : (harmonic (compFinset (cliqueGraphAfter s₀.1 rs) p.2).card : ℝ) ≤
            (harmonic (compFinset (cliqueMergeStep (cliqueGraphAfter s₀.1 rs) r) p.2).card : ℝ) :=
          harmonic_mono_real (Finset.card_le_card fun z hz ↦
            mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_cliqueMergeStep _ r)))
        unfold movingPotential; linarith
      calc (randCliqueStrategy n).expectedCost s₀ rs +
              (∑' s, ((randCliqueStrategy n).runMemDist (PMF.pure s₀) rs) s *
                (randCliqueStrategy n).stepExpectedCost s r)
          ≤ ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              movingPotential (cliqueGraphAfter s₀.1 rs) p) +
            ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              (movingPotential (cliqueMergeStep (cliqueGraphAfter s₀.1 rs) r) p -
                movingPotential (cliqueGraphAfter s₀.1 rs) p)) := add_le_add hih hstep
        _ = ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              movingPotential (cliqueGraphAfter s₀.1 (rs ++ [r])) p) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2, ← Finset.sum_add_distrib,
              cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ by ring
  refine (hmain reqs hπStar).trans (ENNReal.ofReal_le_ofReal ?_)
  calc ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar, movingPotential (cliqueGraphAfter s₀.1 reqs) p
      ≤ ∑ _p ∈ leftOfSet s₀.2 \ leftOfSet πStar, 4 * ((harmonic n : ℝ) - 1) :=
        Finset.sum_le_sum fun p _ ↦ movingPotential_le _ p
    _ = 4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← kendallDist_eq_card_sdiff, mul_comm]

/-- **Theorem `th:ub_moving_cost` (`main.tex:571-576`)**: for any request sequence `reqs` and any
permutation `πStar` that is a MinLA of every intermediate clique graph along `reqs`,
`E[M] ≤ 4 H_n |L_{π₀} \ L_{π*}|`. -/
theorem ub_moving_cost {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : ∀ pre suf, pre ++ suf = reqs →
      IsMinLA (cliqueGraphAfter s₀.1 pre) πStar) :
    (randCliqueStrategy n).expectedCost s₀ reqs ≤
      ENNReal.ofReal (4 * (harmonic n : ℝ) * (kendallDist s₀.2 πStar : ℝ)) := by
  refine (ub_moving_cost_sharp hs₀ reqs hπStar).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk : (0 : ℝ) ≤ (kendallDist s₀.2 πStar : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Helper: every prefix graph `cliqueGraphAfter s₀.1 pre` of a valid offline clique schedule
appears as `s₀.1` or `s.1` for some `s ∈ offStates`. -/
private theorem isMinLA_cliqueGraphAfter_of_schedule {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) {reqs : List (Fin n × Fin n)}
    {offStates : List (cliqueProblem n).State}
    (hv : (cliqueProblem n).ValidSchedule s₀ reqs offStates)
    {πStar : Equiv.Perm (Fin n)} (hπStar : ∀ s ∈ offStates, IsMinLA s.1 πStar) :
    ∀ pre suf, pre ++ suf = reqs → IsMinLA (cliqueGraphAfter s₀.1 pre) πStar := by
  have haux : ∀ (s : (cliqueProblem n).State) (rs : List (Fin n × Fin n))
      (st : List (cliqueProblem n).State),
      (cliqueProblem n).ValidSchedule s rs st →
      IsMinLA s.1 πStar → (∀ t ∈ st, IsMinLA t.1 πStar) →
      ∀ pre suf, pre ++ suf = rs → IsMinLA (cliqueGraphAfter s.1 pre) πStar := by
    intro s rs st hv'
    induction hv' using Problem.ValidSchedule.induction (P := cliqueProblem n) with
    | nil s =>
      intro hms _ pre suf hps
      have hpre : pre = [] := by cases pre <;> simp at hps ⊢
      subst hpre; rw [cliqueGraphAfter_nil]; exact hms
    | cons s r rs s' ss hstep _ ih =>
      intro hms hst pre suf hps
      cases pre with
      | nil => rw [cliqueGraphAfter_nil]; exact hms
      | cons r' pre' =>
        simp only [List.cons_append, List.cons.injEq] at hps
        obtain ⟨rfl, htail⟩ := hps
        rw [cliqueGraphAfter_cons, ← hstep.2.1]
        exact ih (hst s' (List.mem_cons_self ..))
          (fun t ht ↦ hst t (List.mem_cons_of_mem _ ht)) pre' suf htail
  have hs₀_bot : s₀.1 = ⊥ := hs₀
  exact haux s₀ reqs offStates hv (hs₀_bot ▸ isMinLA_bot πStar) hπStar

/-- **Theorem `thm:final_comp_ratio_cliques` (`main.tex:416-420`)**: for every `n ≥ 1`, Algorithm 1
(`randCliqueStrategy n`) is `4 ln n`-competitive (with additive constant `0`) against an oblivious
adversary for online learning of MinLA of cliques. -/
theorem final_comp_ratio_cliques {n : ℕ} (hn : 1 ≤ n) :
    (randCliqueStrategy n).IsCompetitive (ENNReal.ofReal (4 * Real.log (n : ℝ))) 0 := by
  intro s₀ hs₀ reqs offStates hv
  obtain ⟨πStar, hπStar_all, hπStar_cost, _⟩ := exists_static_opt_clique hs₀ hv
  have hpref := isMinLA_cliqueGraphAfter_of_schedule hs₀ hv hπStar_all
  have hub := ub_moving_cost_sharp hs₀ reqs hpref
  have hlog_nn : 0 ≤ 4 * Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hharm_log : 4 * ((harmonic n : ℝ) - 1) ≤ 4 * Real.log (n : ℝ) := by
    linarith [harmonic_sub_one_le_log n]
  have hcost_r : (kendallDist s₀.2 πStar : ℝ) ≤
      ((cliqueProblem n).scheduleCost s₀ reqs offStates : ℝ) := by exact_mod_cast hπStar_cost
  rw [add_zero]
  refine hub.trans ?_
  calc ENNReal.ofReal (4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ))
      ≤ ENNReal.ofReal ((4 * Real.log (n : ℝ)) *
          ((cliqueProblem n).scheduleCost s₀ reqs offStates : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        calc 4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ)
            ≤ 4 * Real.log (n : ℝ) * (kendallDist s₀.2 πStar : ℝ) :=
              mul_le_mul_of_nonneg_right hharm_log (Nat.cast_nonneg _)
          _ ≤ 4 * Real.log (n : ℝ) * ((cliqueProblem n).scheduleCost s₀ reqs offStates : ℝ) :=
              mul_le_mul_of_nonneg_left hcost_r hlog_nn
    _ = ENNReal.ofReal (4 * Real.log (n : ℝ)) *
          ((cliqueProblem n).scheduleCost s₀ reqs offStates : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul hlog_nn, ENNReal.ofReal_natCast]

end Papers.arxiv_2405_15963
