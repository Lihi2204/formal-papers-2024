module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Durvasula, Tim Roughgarden, "Robust
   Restaking Networks", arXiv:2407.21785, https://arxiv.org/abs/2407.21785. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21785.GlobalSecurity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Robust Security Conditions and Lower Bounds

This module formalizes Sections 6 and 7 of Naveen Durvasula and Tim Roughgarden,
*Robust Restaking Networks* (`arXiv:2407.21785`).

## Main results

- `stableCascade_exclusiveStake_lt_residualProfit` (Claim `claim:stubalance`, `main.tex:880-893`)
  and `stableCascade_residual_isCAttackHeader` (Claim `claim:istub`, `main.tex:895-914`), plus
  counterexample `stableCascade_exclusiveStake_not_lt_when_empty`.
- `literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack`,
  `stableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack`, and
  `cAttackHeaderSlack_isLocalSecurityCondition` (Theorem `thm:local`, `main.tex:861-926`), together
  with the literal `Γ(X)` attack-header corollary and comparison witness
  `localEigenLayer_not_implies_literalAttackHeaderSlack`.
- `literalStableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer` and
  `stableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer` (Corollary `cor:local`,
  `main.tex:932-944`), together with counterexample
  `satisfiesLocalEigenLayer_not_robust_of_nonpos_effectiveAlpha` when `α'_s ≤ 0`.
- `exists_localEigenLayer_stableLocalWorstCaseLoss_ge` (Corollary `cor:localtight`,
  `main.tex:950-959`).
- `exists_eigenLayerSlack_stableLocalWorstCaseLoss_zero_eq_one` (Theorem `thm:globalinsufficient`,
  `main.tex:961-980`).
-/

public section

namespace Papers.arxiv_2407_21785

open RestakingGraph

universe u v

section LocalUpperBounds

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- Maximal subset `A'_t ⊆ A_t` of services that can already be corrupted by the non-exclusive
validators `B_t \ (B_t ∩ Γ(C))` in `H` (`main.tex:875-878`). -/
noncomputable def nonExclusiveSupported (H : RestakingGraph ιS ιV) (Γ : Finset ιV)
    (A : Finset ιS) (B : Finset ιV) : Finset ιS :=
  A.filter fun s ↦ H.stake ((B \ (B ∩ Γ)) ∩ H.serviceNeighbors {s}) ≥ H.alpha s * H.serviceStake s

/-- Residual services `A_t \ A'_t` requiring exclusive validators in step `i` of cascade `c`
after initial shock `D` (`main.tex:875-878`). -/
noncomputable def stepResidualServices (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (D : Finset ιV) (c : List (Finset ιS × Finset ιV)) (i : ℕ) : Finset ιS :=
  if _hi : i < c.length then
    let H := (G.deleteValidators D).deleteValidators (cascadeValidators (c.take i))
    let p := c.getD i (∅, ∅)
    p.1 \ nonExclusiveSupported H (G.exclusiveValidators C) p.1 p.2
  else ∅

/-- Union `⋃_t (A_t \ A'_t)` of residual services across all steps of cascade `c`. -/
noncomputable def cascadeResidualServices (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (D : Finset ιV) (c : List (Finset ιS × Finset ιV)) : Finset ιS :=
  (Finset.range c.length).biUnion fun i ↦ stepResidualServices G C D c i

/-- Step-wise properties of `A_t \ A'_t` and `L_t = B_t ∩ Γ(C)` for a stable step `i`. -/
private theorem stepResidual_props (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (D : Finset ιV) {c : List (Finset ιS × Finset ιV)}
    (hc : (G.deleteValidators D).IsStableCascade c) {i : ℕ} (hi : i < c.length) :
    stepResidualServices G C D c i ⊆ C ∧
    stepResidualServices G C D c i ⊆ c[i].1 ∧
    G.stake (c[i].2 ∩ G.exclusiveValidators C) ≤ G.profit (stepResidualServices G C D c i) ∧
    ((c[i].2 ∩ G.exclusiveValidators C).Nonempty →
      G.stake (c[i].2 ∩ G.exclusiveValidators C) < G.profit (stepResidualServices G C D c i)) := by
  let H := (G.deleteValidators D).deleteValidators (cascadeValidators (c.take i))
  let Γ := G.exclusiveValidators C
  have hstep : H.IsStableAttack c[i].1 c[i].2 := hc.step_stable i hi
  have hget : c.getD i (∅, ∅) = c[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hres_eq : stepResidualServices G C D c i =
      c[i].1 \ nonExclusiveSupported H Γ c[i].1 c[i].2 := by
    simp [stepResidualServices, hi, H, Γ]
  let A' := nonExclusiveSupported H Γ c[i].1 c[i].2
  let L := c[i].2 ∩ Γ
  let B' := c[i].2 \ L
  have hA'_sub : A' ⊆ c[i].1 := Finset.filter_subset _ _
  have hB'_sub : B' ⊆ c[i].2 := Finset.sdiff_subset
  have hL_eq : c[i].2 \ B' = L := by
    dsimp [B', L]
    exact Finset.sdiff_sdiff_eq_self Finset.inter_subset_left
  -- Part 1: Every `s ∈ A_i \ A'_i` lies in `C`.
  have hsubC : c[i].1 \ A' ⊆ C := by
    intro s hs
    rcases Finset.mem_sdiff.1 hs with ⟨hsA, hs_not⟩
    have hlt : H.stake (B' ∩ H.serviceNeighbors {s}) < H.alpha s * H.serviceStake s := by
      dsimp [A', nonExclusiveSupported] at hs_not
      rw [Finset.mem_filter] at hs_not
      push Not at hs_not
      exact hs_not hsA
    have hth : H.alpha s * H.serviceStake s ≤ H.stake (c[i].2 ∩ H.serviceNeighbors {s}) :=
      hstep.valid.coalition.threshold hsA
    have hdiff_ne : (L ∩ H.serviceNeighbors {s}).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have heq : c[i].2 ∩ H.serviceNeighbors {s} = B' ∩ H.serviceNeighbors {s} := by
        ext v
        simp only [Finset.mem_inter, B', Finset.mem_sdiff]
        constructor
        · rintro ⟨hvB, hvN⟩
          refine ⟨⟨hvB, fun hvL ↦ ?_⟩, hvN⟩
          have : v ∈ L ∩ H.serviceNeighbors {s} := Finset.mem_inter.2 ⟨hvL, hvN⟩
          rw [hempty] at this
          exact Finset.notMem_empty v this
        · rintro ⟨⟨hvB, _⟩, hvN⟩
          exact ⟨hvB, hvN⟩
      rw [heq] at hth
      linarith
    rcases hdiff_ne with ⟨v, hv⟩
    rcases Finset.mem_inter.1 hv with ⟨hvL, hvN⟩
    have hvΓ : v ∈ Γ := (Finset.mem_inter.1 hvL).2
    have hvNG : v ∈ G.serviceNeighbors {s} := by
      dsimp [H] at hvN
      rw [serviceNeighbors_deleteValidators, serviceNeighbors_deleteValidators] at hvN
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hvN).1).1
    have hsNv : s ∈ G.validatorNeighbors {v} := (G.mem_validatorNeighbors_singleton_iff).2 hvNG
    exact ((G.mem_exclusiveValidators C).1 hvΓ).2 hsNv
  -- Part 2: `(A', B')` is an attacking coalition on `H`.
  have hcoal' : H.IsAttackingCoalition A' B' := by
    rw [isAttackingCoalition_iff]
    refine ⟨hA'_sub.trans hstep.valid.coalition.services_subset,
      hB'_sub.trans hstep.valid.coalition.validators_subset, fun s hs ↦ ?_⟩
    exact (Finset.mem_filter.1 hs).2
  -- Part 3: Strict inequality when `L.Nonempty`.
  have hstrict : L.Nonempty → G.stake L < G.profit (c[i].1 \ A') := by
    intro hLne
    have hne : (A', B') ≠ (c[i].1, c[i].2) := by
      intro heq
      have hBeq : B' = c[i].2 := congrArg Prod.snd heq
      rcases hLne with ⟨v, hvL⟩
      have hvB : v ∈ c[i].2 := (Finset.mem_inter.1 hvL).1
      have hvB' : v ∈ B' := hBeq.symm ▸ hvB
      exact (Finset.mem_sdiff.1 hvB').2 hvL
    by_cases hval' : H.IsValidAttack A' B'
    · have hst := hstep.subattack_lt hA'_sub hB'_sub hne hval'
      rw [hL_eq] at hst
      simpa [H] using hst
    · rw [isValidAttack_iff] at hval'
      push Not at hval'
      have hle' : H.profit A' ≤ H.stake B' := hval' hcoal'
      have hgt : H.stake c[i].2 < H.profit c[i].1 := hstep.valid.profit_gt_stake
      have hprof_split : H.profit (c[i].1 \ A') + H.profit A' = H.profit c[i].1 :=
        H.profit_sdiff_add_profit hA'_sub
      have hst_split : H.stake L + H.stake B' = H.stake c[i].2 := by
        rw [← hL_eq]
        exact H.stake_sdiff_add_stake hB'_sub
      have hltH : H.stake L < H.profit (c[i].1 \ A') := by linarith
      simpa [H] using hltH
  -- Part 4: Non-strict inequality unconditionally.
  have hle : G.stake L ≤ G.profit (c[i].1 \ A') := by
    by_cases hLne : L.Nonempty
    · exact (hstrict hLne).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hLne
      rw [hLne, stake_empty]
      exact G.profit_nonneg (Finset.sdiff_subset.trans
        (by simpa [H] using hstep.valid.coalition.services_subset))
  rw [hres_eq]
  exact ⟨hsubC, Finset.sdiff_subset, hle, hstrict⟩

omit [DecidableEq ιS] in
/-- Helper relating `G.stake (cascadeValidators c ∩ Γ)` to the sum of `G.stake (c[i].2 ∩ Γ)`. -/
private theorem stake_cascadeValidators_inter_eq_sum (G : RestakingGraph ιS ιV)
    (Γ : Finset ιV) {c : List (Finset ιS × Finset ιV)}
    (hdisj : c.Pairwise (fun p q ↦ Disjoint p.2 q.2)) :
    G.stake (cascadeValidators c ∩ Γ) =
      ∑ i ∈ Finset.range c.length, G.stake ((c.getD i (∅, ∅)).2 ∩ Γ) := by
  have hbi : cascadeValidators c ∩ Γ =
      (Finset.range c.length).biUnion fun i ↦ (c.getD i (∅, ∅)).2 ∩ Γ := by
    ext v
    simp only [Finset.mem_inter, mem_cascadeValidators, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨p, hp, hvp⟩, hvΓ⟩
      rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_, hvΓ⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hvp
    · rintro ⟨i, hi, hvp, hvΓ⟩
      have hvp' : v ∈ c[i].2 := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hvp
      exact ⟨⟨c[i], List.getElem_mem hi, hvp'⟩, hvΓ⟩
  rw [hbi, G.stake_eq_sum, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ (G.stake_eq_sum _).symm
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hd : Disjoint c[i].2 c[j].2 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.1 hdisj i j hi hj hlt
      · exact (List.pairwise_iff_getElem.1 hdisj j i hj hi hgt).symm
    have hgi : c.getD i (∅, ∅) = c[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hgj : c.getD j (∅, ∅) = c[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    change Disjoint ((c.getD i (∅, ∅)).2 ∩ Γ) ((c.getD j (∅, ∅)).2 ∩ Γ)
    rw [hgi, hgj]
    exact hd.mono Finset.inter_subset_left Finset.inter_subset_left

/-- Helper relating `G.profit (cascadeResidualServices G C D c)` to the sum over `i < c.length`. -/
private theorem profit_cascadeResidualServices_eq_sum (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (D : Finset ιV) {c : List (Finset ιS × Finset ιV)}
    (hc : (G.deleteValidators D).IsStableCascade c) :
    G.profit (cascadeResidualServices G C D c) =
      ∑ i ∈ Finset.range c.length, G.profit (stepResidualServices G C D c i) := by
  unfold cascadeResidualServices
  rw [G.profit_eq_sum, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ (G.profit_eq_sum _).symm
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hd : Disjoint c[i].1 c[j].1 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.1 hc.services_disjoint i j hi hj hlt
      · exact (List.pairwise_iff_getElem.1 hc.services_disjoint j i hj hi hgt).symm
    exact hd.mono (stepResidual_props G C D hc hi).2.1 (stepResidual_props G C D hc hj).2.1

/-- **Claim (`claim:stubalance`, `main.tex:880-893`, sharp form)**:
For any stable cascade `c` on `G ↘ D`, if at least one exclusive validator in `Γ(C)` participates
in `c` (`(cascadeValidators c ∩ Γ(C)).Nonempty`), then
`σ_{⋃_t B_t ∩ Γ(C)} < π_{⋃_t (A_t \ A'_t)}`. -/
theorem stableCascade_exclusiveStake_lt_residualProfit (G : RestakingGraph ιS ιV)
    (C : Finset ιS) (D : Finset ιV) {c : List (Finset ιS × Finset ιV)}
    (hc : (G.deleteValidators D).IsStableCascade c)
    (hne : (cascadeValidators c ∩ G.exclusiveValidators C).Nonempty) :
    G.stake (cascadeValidators c ∩ G.exclusiveValidators C) <
      G.profit (cascadeResidualServices G C D c) := by
  rw [stake_cascadeValidators_inter_eq_sum G (G.exclusiveValidators C) hc.validators_disjoint,
    profit_cascadeResidualServices_eq_sum G C D hc]
  rcases hne with ⟨v, hv⟩
  rcases Finset.mem_inter.1 hv with ⟨hvc, hvΓ⟩
  rcases mem_cascadeValidators.1 hvc with ⟨p, hp, hvp⟩
  rcases List.mem_iff_getElem.1 hp with ⟨i₀, hi₀, rfl⟩
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, Finset.mem_range.2 hi₀, ?_⟩
  · have hi' : i < c.length := Finset.mem_range.1 hi
    have hgi : c.getD i (∅, ∅) = c[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hgi]
    exact (stepResidual_props G C D hc hi').2.2.1
  · have hgi₀ : c.getD i₀ (∅, ∅) = c[i₀] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀]
    rw [hgi₀]
    exact (stepResidual_props G C D hc hi₀).2.2.2 ⟨v, Finset.mem_inter.2 ⟨hvp, hvΓ⟩⟩

/-- Formalization note counterexample for Claim `claim:stubalance` (`main.tex:880-883`):
if a stable attack on `G ↘ D` uses only validators outside `Γ(C)`, then both sides of
`claim:stubalance` are `0`, so the strict inequality fails. -/
theorem stableCascade_exclusiveStake_not_lt_when_empty :
    ∃ (G : RestakingGraph ℕ ℕ) (C D : Finset ℕ) (c : List (Finset ℕ × Finset ℕ)),
      C ⊆ G.services ∧
      (G.deleteValidators D).IsStableCascade c ∧
      c ≠ [] ∧
      ¬ (G.stake (cascadeValidators c ∩ G.exclusiveValidators C) <
          G.profit (cascadeResidualServices G C D c)) := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0, 1}
      edges := {(0, 0), (1, 1)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun s ↦ if s = 0 then 0 else 2
      sigma := fun _ ↦ 1
      alpha := fun _ ↦ 1
      pi_nonneg := by intro s _; split_ifs <;> norm_num
      sigma_nonneg := by intro _ _; norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hN1 : G.serviceNeighbors {1} = {1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hst : G.IsStableAttack {1} {1} := by
    have hcoal : G.IsAttackingCoalition {1} {1} :=
      isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ by
        have rfl_s : s = 1 := Finset.mem_singleton.1 hs
        subst rfl_s; rw [hN1]
    have hval : G.IsValidAttack {1} {1} :=
      (isValidAttack_iff _ _ _).2 ⟨hcoal, by norm_num [G]⟩
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    have hA'eq : A' = {1} := by
      rcases Finset.subset_singleton_iff.1 hA' with h0 | h1
      · exact absurd h0 hval'.services_nonempty.ne_empty
      · exact h1
    subst hA'eq
    rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
    · exfalso
      have hth := hval'.coalition.threshold (Finset.mem_singleton_self 1)
      rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN1, stake_singleton] at hth
      norm_num [G] at hth
    · exact absurd rfl hne
  have hcasc : (G.deleteValidators ∅).IsStableCascade [({1}, {1})] := by
    rw [deleteValidators_empty, isStableCascade_singleton_iff]
    exact hst
  have hΓ : G.exclusiveValidators {0} = {0} := by
    ext v
    simp only [mem_exclusiveValidators, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hsub⟩
      have hv' : v = 0 ∨ v = 1 := by simpa [G] using hv
      rcases hv' with rfl | rfl
      · rfl
      · exfalso
        have h1 : (1 : ℕ) ∈ G.validatorNeighbors {1} := by
          simp [G, mem_validatorNeighbors_singleton]
        have := hsub h1
        simp at this
    · rintro rfl
      refine ⟨by simp [G], fun s hs ↦ ?_⟩
      simpa [G, mem_validatorNeighbors_singleton] using hs
  refine ⟨G, {0}, ∅, [({1}, {1})], by simp [G], hcasc, List.cons_ne_nil _ _, ?_⟩
  have hres_empty : cascadeResidualServices G {0} ∅ [({1}, {1})] = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    unfold cascadeResidualServices at hs
    rcases Finset.mem_biUnion.1 hs with ⟨i, hi, hsi⟩
    have hi' : i < 1 := by simpa using hi
    have h1 := (stepResidual_props G {0} ∅ hcasc hi').1 hsi
    have h2 := (stepResidual_props G {0} ∅ hcasc hi').2.1 hsi
    have hi0 : i = 0 := Nat.lt_one_iff.1 hi'
    subst hi0
    simp only [List.getElem_cons_zero, Finset.mem_singleton] at h1 h2
    omega
  rw [hres_empty, profit_empty]
  have hnn : 0 ≤ G.stake (cascadeValidators [({1}, {1})] ∩ G.exclusiveValidators {0}) :=
    G.stake_nonneg (Finset.inter_subset_right.trans (G.exclusiveValidators_subset_validators {0}))
  linarith

/-- **Claim (`claim:istub`, `main.tex:895-914`)**:
For any `D ⊆ G.validators` and stable cascade `c` on `G ↘ D`, the pair
`(⋃_t (A_t \ A'_t), (⋃_t B_t ∪ D) ∩ Γ(C))` is a `C`-attack header on `G` (in particular,
`⋃_t (A_t \ A'_t) ⊆ C`). -/
theorem stableCascade_residual_isCAttackHeader (G : RestakingGraph ιS ιV)
    (C : Finset ιS) {D : Finset ιV} (hD : D ⊆ G.validators)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsStableCascade c) :
    G.IsCAttackHeader C (cascadeResidualServices G C D c)
      ((cascadeValidators c ∪ D) ∩ G.exclusiveValidators C) := by
  have hsubC : cascadeResidualServices G C D c ⊆ C := by
    intro s hs
    unfold cascadeResidualServices at hs
    rcases Finset.mem_biUnion.1 hs with ⟨i, hi, hsi⟩
    exact (stepResidual_props G C D hc (Finset.mem_range.1 hi)).1 hsi
  have hsubA : cascadeResidualServices G C D c ⊆ cascadeServices c := by
    intro s hs
    unfold cascadeResidualServices at hs
    rcases Finset.mem_biUnion.1 hs with ⟨i, hi, hsi⟩
    have hi' : i < c.length := Finset.mem_range.1 hi
    exact mem_cascadeServices.2 ⟨c[i], List.getElem_mem hi',
      (stepResidual_props G C D hc hi').2.1 hsi⟩
  have hcoal_del : (G.deleteValidators D).IsAttackingCoalition
      (cascadeResidualServices G C D c) (cascadeValidators c) :=
    (isAttackingCoalition_of_isValidCascade (G.deleteValidators D) hc.toValidCascade).mono_services
      hsubA
  have hcoal_G : G.IsAttackingCoalition (cascadeResidualServices G C D c)
      (cascadeValidators c ∪ D) :=
    isAttackingCoalition_union_of_deleteValidators G hD hcoal_del
  rw [isCAttackHeader_iff]
  refine ⟨hsubC, Finset.inter_subset_right,
    (cascadeValidators c ∪ D) \ G.exclusiveValidators C,
    Finset.sdiff_subset.trans hcoal_G.validators_subset,
    Finset.sdiff_disjoint, ?_⟩
  rwa [Finset.sdiff_union_inter]

/-- **Theorem (`thm:local`, `main.tex:861-926`, literal formula)**:
If all `C`-attack headers `(X, Y)` satisfy `(1 + γ) π_X ≤ σ_Y` (`γ > 0`) and `σ_{Γ(C)} > 0`,
then for any `ψ > 0`, `literalStableLocalWorstCaseLoss G C ψ < (1 + 1 / γ) * ψ`. -/
theorem literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack (G : RestakingGraph ιS ιV)
    {C : Finset ιS} {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ)
    (hΓ : 0 < G.stake (G.exclusiveValidators C))
    (hslack : G.IsCAttackHeaderSlack C γ) :
    G.literalStableLocalWorstCaseLoss C ψ < (1 + 1 / γ) * ψ := by
  refine G.literalStableLocalWorstCaseLoss_lt_of_forall hψ.le fun D hD c hc ↦ ?_
  by_cases hne : (cascadeValidators c ∩ G.exclusiveValidators C).Nonempty
  · have hDmem := (G.mem_localShockSet C ψ).1 hD
    have hDsub : D ⊆ G.validators := hDmem.1
    have hDψ : G.stake (D ∩ G.exclusiveValidators C) ≤
        ψ * G.stake (G.exclusiveValidators C) := (div_le_iff₀ hΓ).1 hDmem.2
    have hhdr := stableCascade_residual_isCAttackHeader G C hDsub hc
    have h1 : (1 + γ) * G.profit (cascadeResidualServices G C D c) ≤
        G.stake ((cascadeValidators c ∪ D) ∩ G.exclusiveValidators C) :=
      (isCAttackHeaderSlack_iff G C γ).1 hslack _ _ hhdr
    have hunion_inter : (cascadeValidators c ∪ D) ∩ G.exclusiveValidators C =
        (cascadeValidators c ∩ G.exclusiveValidators C) ∪ (D ∩ G.exclusiveValidators C) :=
      Finset.union_inter_distrib_right _ _ _
    have hsubadd : G.stake ((cascadeValidators c ∪ D) ∩ G.exclusiveValidators C) ≤
        G.stake (cascadeValidators c ∩ G.exclusiveValidators C) +
          G.stake (D ∩ G.exclusiveValidators C) := by
      rw [hunion_inter]
      exact G.stake_union_le
        (Finset.inter_subset_right.trans (G.exclusiveValidators_subset_validators C))
    have h2 : G.stake (cascadeValidators c ∩ G.exclusiveValidators C) <
        G.profit (cascadeResidualServices G C D c) :=
      stableCascade_exclusiveStake_lt_residualProfit G C D hc hne
    have h3 : (1 + γ) * G.stake (cascadeValidators c ∩ G.exclusiveValidators C) <
        (1 + γ) * G.profit (cascadeResidualServices G C D c) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    have h4 : γ * G.stake (cascadeValidators c ∩ G.exclusiveValidators C) <
        ψ * G.stake (G.exclusiveValidators C) := by linarith
    have h5 : G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
        G.stake (G.exclusiveValidators C) < ψ / γ := by
      rw [div_lt_div_iff₀ hΓ hγ]
      linarith
    have h6 : (1 + 1 / γ) * ψ = ψ + ψ / γ := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, stake_empty, zero_div, add_zero]
    have hpos : 0 < (1 / γ) * ψ := mul_pos (one_div_pos.2 hγ) hψ
    linarith

/-- **Theorem (`thm:local`, `main.tex:861-926`, actual total lost-stake formula)**:
If all `C`-attack headers `(X, Y)` satisfy `(1 + γ) π_X ≤ σ_Y` (`γ > 0`) and `σ_{Γ(C)} > 0`,
then for any `ψ > 0`, `stableLocalWorstCaseLoss G C ψ < (1 + 1 / γ) * ψ`. -/
theorem stableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack (G : RestakingGraph ιS ιV)
    {C : Finset ιS} {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ)
    (hΓ : 0 < G.stake (G.exclusiveValidators C))
    (hslack : G.IsCAttackHeaderSlack C γ) :
    G.stableLocalWorstCaseLoss C ψ < (1 + 1 / γ) * ψ :=
  (G.stableLocalWorstCaseLoss_le_literal hψ.le).trans_lt
    (literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack G hγ hψ hΓ hslack)

/-- Corollary of Theorem `thm:local` under the literal `Γ(X)` attack-header definition
(`main.tex:855-866`). -/
theorem literalStableLocalWorstCaseLoss_lt_of_literalAttackHeaderSlack (G : RestakingGraph ιS ιV)
    {C : Finset ιS} (hC : C ⊆ G.services) {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ)
    (hΓ : 0 < G.stake (G.exclusiveValidators C))
    (hslack : ∀ X Y, X ⊆ C → G.IsLiteralAttackHeader X Y → (1 + γ) * G.profit X ≤ G.stake Y) :
    G.literalStableLocalWorstCaseLoss C ψ < (1 + 1 / γ) * ψ :=
  literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack G hγ hψ hΓ
    (G.isCAttackHeaderSlack_of_literalAttackHeaderSlack hC hslack)

/-- Invariance of `C`-attack header `γ`-slack across `C`-local variants (`main.tex:925`). -/
theorem isCAttackHeaderSlack_iff_of_isLocalVariant {C : Finset ιS}
    {G G' : RestakingGraph ιS ιV} (hC : C ⊆ G.services) (hloc : IsLocalVariant C G G')
    (γ : ℝ) :
    G.IsCAttackHeaderSlack C γ ↔ G'.IsCAttackHeaderSlack C γ := by
  -- Helper proving one direction of the invariance.
  have hdir : ∀ (H₁ H₂ : RestakingGraph ιS ιV),
      C ⊆ H₁.services → IsLocalVariant C H₁ H₂ →
      H₁.IsCAttackHeaderSlack C γ → H₂.IsCAttackHeaderSlack C γ := by
    intro H₁ H₂ hC₁ hv hslack₁
    have hN_eq : ∀ s ∈ C, H₁.serviceNeighbors {s} = H₂.serviceNeighbors {s} := by
      intro s hs
      ext w
      constructor
      · intro hw
        have hwC : w ∈ H₁.serviceNeighbors C :=
          H₁.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hs) hw
        have hsNw : s ∈ H₁.validatorNeighbors {w} :=
          (H₁.mem_validatorNeighbors_singleton_iff).2 hw
        rw [hv.validatorNeighbors_eq w hwC] at hsNw
        exact (H₂.mem_validatorNeighbors_singleton_iff).1 hsNw
      · intro hw
        have hwC : w ∈ H₁.serviceNeighbors C := by
          rw [hv.serviceNeighbors_eq]
          exact H₂.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hs) hw
        have hsNw : s ∈ H₂.validatorNeighbors {w} :=
          (H₂.mem_validatorNeighbors_singleton_iff).2 hw
        rw [← hv.validatorNeighbors_eq w hwC] at hsNw
        exact (H₁.mem_validatorNeighbors_singleton_iff).1 hsNw
    have hΓ_inter : H₁.serviceNeighbors C ∩ H₁.exclusiveValidators C =
        H₂.serviceNeighbors C ∩ H₂.exclusiveValidators C := by
      ext w
      simp only [Finset.mem_inter, mem_exclusiveValidators]
      constructor
      · rintro ⟨hwC, _, hsub⟩
        have hwC₂ : w ∈ H₂.serviceNeighbors C := hv.serviceNeighbors_eq ▸ hwC
        exact ⟨hwC₂, H₂.serviceNeighbors_subset_validators C hwC₂,
          (hv.validatorNeighbors_eq w hwC) ▸ hsub⟩
      · rintro ⟨hwC₂, _, hsub⟩
        have hwC₁ : w ∈ H₁.serviceNeighbors C := hv.serviceNeighbors_eq.symm ▸ hwC₂
        exact ⟨hwC₁, H₁.serviceNeighbors_subset_validators C hwC₁,
          (hv.validatorNeighbors_eq w hwC₁).symm ▸ hsub⟩
    rw [isCAttackHeaderSlack_iff] at hslack₁ ⊢
    intro X Y hhdr₂
    rcases (isCAttackHeader_iff H₂ C X Y).1 hhdr₂ with ⟨hXC, hYΓ₂, B₂, _, hB₂disj, hcoal₂⟩
    let Y' : Finset ιV := Y ∩ H₂.serviceNeighbors C
    let B₁ : Finset ιV := H₁.serviceNeighbors C \ H₁.exclusiveValidators C
    have hY'_sub_Γ₁ : Y' ⊆ H₁.exclusiveValidators C := by
      intro w hw
      have hw' : w ∈ H₂.serviceNeighbors C ∩ H₂.exclusiveValidators C :=
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hw).2, hYΓ₂ (Finset.mem_inter.1 hw).1⟩
      rw [← hΓ_inter] at hw'
      exact (Finset.mem_inter.1 hw').2
    have hY'_sub_NC₁ : Y' ⊆ H₁.serviceNeighbors C := by
      rw [hv.serviceNeighbors_eq]
      exact Finset.inter_subset_right
    have hhdr₁ : H₁.IsCAttackHeader C X Y' := by
      rw [isCAttackHeader_iff]
      refine ⟨hXC, hY'_sub_Γ₁, B₁,
        Finset.sdiff_subset.trans (H₁.serviceNeighbors_subset_validators C),
        Finset.sdiff_disjoint, ?_⟩
      rw [isAttackingCoalition_iff]
      refine ⟨hXC.trans hC₁,
        Finset.union_subset (Finset.sdiff_subset.trans (H₁.serviceNeighbors_subset_validators C))
          (hY'_sub_Γ₁.trans (H₁.exclusiveValidators_subset_validators C)), fun s hs ↦ ?_⟩
      have hsC : s ∈ C := hXC hs
      have hth₂ := hcoal₂.threshold hs
      have hsub_inter : (B₂ ∪ Y) ∩ H₂.serviceNeighbors {s} ⊆
          (B₁ ∪ Y') ∩ H₁.serviceNeighbors {s} := by
        intro w hw
        rcases Finset.mem_inter.1 hw with ⟨hwBY, hws₂⟩
        have hws₁ : w ∈ H₁.serviceNeighbors {s} := (hN_eq s hsC).symm ▸ hws₂
        have hwNC₁ : w ∈ H₁.serviceNeighbors C :=
          H₁.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hsC) hws₁
        refine Finset.mem_inter.2 ⟨?_, hws₁⟩
        by_cases hwΓ₁ : w ∈ H₁.exclusiveValidators C
        · refine Finset.mem_union_right _ ?_
          have hwΓ₂ : w ∈ H₂.exclusiveValidators C := by
            have : w ∈ H₁.serviceNeighbors C ∩ H₁.exclusiveValidators C :=
              Finset.mem_inter.2 ⟨hwNC₁, hwΓ₁⟩
            rw [hΓ_inter] at this
            exact (Finset.mem_inter.1 this).2
          have hwY : w ∈ Y := by
            rcases Finset.mem_union.1 hwBY with hwB₂ | hwY
            · exact absurd hwΓ₂ (Finset.disjoint_left.1 hB₂disj hwB₂)
            · exact hwY
          exact Finset.mem_inter.2 ⟨hwY, hv.serviceNeighbors_eq ▸ hwNC₁⟩
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hwNC₁, hwΓ₁⟩)
      have hst_eq : ∀ S : Finset ιV, S ⊆ H₁.serviceNeighbors {s} → H₂.stake S = H₁.stake S := by
        intro S hS
        rw [H₂.stake_eq_sum, H₁.stake_eq_sum]
        exact Finset.sum_congr rfl fun w hw ↦
          (hv.sigma_eq w
            (H₁.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hsC) (hS hw))).symm
      rw [← hv.alpha_eq s hsC, serviceStake_eq, ← hN_eq s hsC,
        hst_eq _ (Finset.Subset.refl _),
        hst_eq _ (by rw [hN_eq s hsC]; exact Finset.inter_subset_right)] at hth₂
      rw [← hN_eq s hsC] at hsub_inter
      rw [serviceStake_eq]
      exact hth₂.trans (H₁.stake_mono hsub_inter
        (Finset.inter_subset_right.trans (H₁.serviceNeighbors_subset_validators {s})))
    have hle₁ := hslack₁ X Y' hhdr₁
    have hprof_eq : H₁.profit X = H₂.profit X := by
      rw [H₁.profit_eq_sum, H₂.profit_eq_sum]
      exact Finset.sum_congr rfl fun s hs ↦ hv.pi_eq s (hXC hs)
    have hstY'_eq : H₁.stake Y' = H₂.stake Y' := by
      rw [H₁.stake_eq_sum, H₂.stake_eq_sum]
      exact Finset.sum_congr rfl fun w hw ↦ hv.sigma_eq w (hY'_sub_NC₁ hw)
    have hstY'_le : H₂.stake Y' ≤ H₂.stake Y :=
      H₂.stake_mono Finset.inter_subset_left
        (hYΓ₂.trans (H₂.exclusiveValidators_subset_validators C))
    rw [hprof_eq, hstY'_eq] at hle₁
    linarith
  have hloc_symm : IsLocalVariant C G' G :=
    ⟨hC, hloc.serviceNeighbors_eq.symm, fun s hs ↦ (hloc.pi_eq s hs).symm,
      fun s hs ↦ (hloc.alpha_eq s hs).symm,
      fun v hv ↦ (hloc.sigma_eq v (hloc.serviceNeighbors_eq.symm ▸ hv)).symm,
      fun v hv ↦ (hloc.validatorNeighbors_eq v (hloc.serviceNeighbors_eq.symm ▸ hv)).symm⟩
  exact ⟨hdir G G' hC hloc, hdir G' G hloc.coalition_subset hloc_symm⟩

/-- Boolean decision function checking the `C`-attack header `γ`-slack condition
(`main.tex:866`). -/
noncomputable def cAttackHeaderSlackBool (γ : ℝ) (C : Finset ιS)
    (G : RestakingGraph ιS ιV) : Bool := by
  classical
  exact decide (G.IsCAttackHeaderSlack C γ)

/-- **Theorem (`thm:local`, second part, `main.tex:866,925`)**:
The Boolean function checking whether `eq:stubslack` holds for all `C`-attack headers is a local
security condition. -/
theorem cAttackHeaderSlack_isLocalSecurityCondition (γ : ℝ) :
    IsLocalSecurityCondition (cAttackHeaderSlackBool (ιS := ιS) (ιV := ιV) γ) := by
  rw [isLocalSecurityCondition_iff]
  intro C G G' hC hloc
  unfold cAttackHeaderSlackBool
  classical
  simp only [decide_eq_decide]
  exact isCAttackHeaderSlack_iff_of_isLocalVariant hC hloc γ

/-- Formalization note witness showing that `cor:local` (and global `γ`-slack with `C = S`)
implies `IsCAttackHeaderSlack` but does **not** imply the literal `Γ(X)` attack-header slack
condition from `main.tex:855-859` when a validator secures two services inside `C`. -/
theorem localEigenLayer_not_implies_literalAttackHeaderSlack :
    ∃ G : RestakingGraph ℕ ℕ,
      G.SatisfiesLocalEigenLayer G.services 1 ∧
      G.IsCAttackHeaderSlack G.services 1 ∧
      ¬ (∀ X Y, X ⊆ G.services → G.IsLiteralAttackHeader X Y → (1 + 1) * G.profit X ≤ G.stake Y) :=
  by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0}
      edges := {(0, 0), (1, 0)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun _ ↦ 1
      sigma := fun _ ↦ 4
      alpha := fun _ ↦ 1
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro _ _; norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hN0 : G.serviceNeighbors {0} = {0} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hN1 : G.serviceNeighbors {1} = {0} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNv0 : G.validatorNeighbors {0} = {0, 1} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hLoc : G.SatisfiesLocalEigenLayer G.services 1 := by
    rw [satisfiesLocalEigenLayer_iff]
    intro v hv _
    have hv0 : v = 0 := by
      have hvV := G.serviceNeighbors_subset_validators G.services hv
      simpa [G] using hvV
    subst hv0
    rw [hNv0, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      effectiveAlpha_services, effectiveAlpha_services, serviceStake_eq, serviceStake_eq,
      hN0, hN1]
    norm_num [G]
  have hCslack : G.IsCAttackHeaderSlack G.services 1 := by
    rw [isCAttackHeaderSlack_services_iff, isGammaSlackSecure_iff]
    intro A B hAB
    by_cases hAne : A.Nonempty
    · rcases hAne with ⟨s, hs⟩
      have h0B : (0 : ℕ) ∈ B := by
        by_contra h0
        have hBempty : B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hv0 : v = 0 := by simpa [G] using hAB.validators_subset hv
          exact h0 (hv0 ▸ hv)
        have hth := hAB.threshold hs
        rw [hBempty, Finset.empty_inter, stake_empty, serviceStake_eq] at hth
        have hs' : s = 0 ∨ s = 1 := by simpa [G] using hAB.services_subset hs
        rcases hs' with rfl | rfl
        · rw [hN0] at hth; norm_num [G] at hth
        · rw [hN1] at hth; norm_num [G] at hth
      have hB_eq : B = {0} :=
        Finset.Subset.antisymm (by simpa [G] using hAB.validators_subset)
          (Finset.singleton_subset_iff.2 h0B)
      have hprof_le : G.profit A ≤ G.profit {0, 1} :=
        G.profit_mono (by simpa [G] using hAB.services_subset) (by simp [G])
      have hp01 : G.profit {0, 1} = 2 := by
        rw [G.profit_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        norm_num [G]
      rw [hB_eq, stake_singleton]
      norm_num [G] at hp01 ⊢
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      rw [hAne, profit_empty, mul_zero]
      exact G.stake_nonneg hAB.validators_subset
  refine ⟨G, hLoc, hCslack, fun hlit ↦ ?_⟩
  have hΓ0 : G.exclusiveValidators {0} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases (G.mem_exclusiveValidators {0}).1 hv with ⟨hvV, hsub⟩
    have hv0 : v = 0 := by simpa [G] using hvV
    subst hv0
    rw [hNv0] at hsub
    have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := hsub (by simp)
    simp at h1
  have hhdr : G.IsLiteralAttackHeader {0} ∅ := by
    rw [isLiteralAttackHeader_iff]
    refine ⟨by simp [G], Finset.empty_subset _, {0}, by simp [G], by rw [hΓ0]; simp, ?_⟩
    rw [Finset.union_empty]
    refine isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ ?_
    have hs0 : s = 0 := Finset.mem_singleton.1 hs
    subst hs0
    rw [hN0]
  have hbad := hlit {0} ∅ (by simp [G]) hhdr
  simp only [profit_singleton, stake_empty, G] at hbad
  norm_num at hbad

/-- The local EigenLayer condition `eq:ELlocal` (with positive service stakes and positive
effective thresholds `α'_s > 0` on `C`) implies the `C`-attack header `γ`-slack condition
(`main.tex:943`). -/
theorem cAttackHeaderSlack_of_satisfiesLocalEigenLayer (G : RestakingGraph ιS ιV)
    {C : Finset ιS} (hC : C ⊆ G.services) {γ : ℝ} (hγ : 0 ≤ 1 + γ)
    (h_pos : ∀ s ∈ C, 0 < G.serviceStake s)
    (h_alpha' : ∀ s ∈ C, 0 < G.effectiveAlpha C s)
    (hLoc : G.SatisfiesLocalEigenLayer C γ) :
    G.IsCAttackHeaderSlack C γ := by
  rw [satisfiesLocalEigenLayer_iff] at hLoc
  rw [isCAttackHeaderSlack_iff]
  intro X Y hhdr
  rcases (isCAttackHeader_iff G C X Y).1 hhdr with ⟨hXC, hYΓ, B, _, hBdisj, hcoal⟩
  -- Step 1: Bound `(1 + γ) π_s` by the weighted stake sum over `Y ∩ N_G({s})` for each `s ∈ X`.
  have hterm : ∀ s ∈ X,
      (1 + γ) * G.pi s ≤ ∑ v ∈ Y ∩ G.serviceNeighbors {s},
        (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) := by
    intro s hs
    have hsC : s ∈ C := hXC hs
    have hsS : s ∈ G.services := hC hsC
    have hst : 0 < G.serviceStake s := h_pos s hsC
    have hal' : 0 < G.effectiveAlpha C s := h_alpha' s hsC
    have hpi : 0 ≤ (1 + γ) * G.pi s := mul_nonneg hγ (G.pi_nonneg hsS)
    have hth : G.alpha s * G.serviceStake s ≤ G.stake ((B ∪ Y) ∩ G.serviceNeighbors {s}) :=
      hcoal.threshold hs
    have hB_sub :
        B ∩ G.serviceNeighbors {s} ⊆ G.serviceNeighbors {s} \ G.exclusiveValidators C := by
      intro v hv
      rcases Finset.mem_inter.1 hv with ⟨hvB, hvN⟩
      exact Finset.mem_sdiff.2 ⟨hvN, Finset.disjoint_left.1 hBdisj hvB⟩
    have hB_le : G.stake (B ∩ G.serviceNeighbors {s}) ≤
        G.stake (G.serviceNeighbors {s} \ G.exclusiveValidators C) :=
      G.stake_mono hB_sub
        (Finset.sdiff_subset.trans (G.serviceNeighbors_subset_validators {s}))
    have hBY_le : G.stake ((B ∪ Y) ∩ G.serviceNeighbors {s}) ≤
        G.stake (B ∩ G.serviceNeighbors {s}) + G.stake (Y ∩ G.serviceNeighbors {s}) := by
      rw [Finset.union_inter_distrib_right]
      exact G.stake_union_le
        (Finset.inter_subset_right.trans (G.serviceNeighbors_subset_validators {s}))
    have hY_ge :
        G.effectiveAlpha C s * G.serviceStake s ≤ G.stake (Y ∩ G.serviceNeighbors {s}) := by
      rw [effectiveAlpha_eq, sub_mul, div_mul_cancel₀ _ hst.ne']
      linarith
    have hsum :
        ∑ v ∈ Y ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) =
        G.stake (Y ∩ G.serviceNeighbors {s}) *
          ((1 + γ) * G.pi s / (G.effectiveAlpha C s * G.serviceStake s)) := by
      rw [G.stake_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hsum]
    have hden : 0 < G.effectiveAlpha C s * G.serviceStake s := mul_pos hal' hst
    have h1 := mul_le_mul_of_nonneg_right hY_ge (div_nonneg hpi hden.le)
    rwa [mul_div_cancel₀ _ hden.ne'] at h1
  -- Step 2: Double-sum interchange over `(s, v) ∈ X × (Y ∩ N_G(C))`.
  have hY_inter : ∀ s ∈ X, Y ∩ G.serviceNeighbors {s} =
      (Y ∩ G.serviceNeighbors C) ∩ G.serviceNeighbors {s} := by
    intro s hs
    ext v
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨hvY, hvs⟩ ↦
      ⟨⟨hvY, G.serviceNeighbors_mono (Finset.singleton_subset_iff.2 (hXC hs)) hvs⟩, hvs⟩,
      fun ⟨⟨hvY, _⟩, hvs⟩ ↦ ⟨hvY, hvs⟩⟩
  have hdouble :
      ∑ s ∈ X, ∑ v ∈ Y ∩ G.serviceNeighbors {s},
        (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) =
      ∑ v ∈ Y ∩ G.serviceNeighbors C, ∑ s ∈ X ∩ G.validatorNeighbors {v},
        (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) := by
    have hL :
        ∑ s ∈ X, ∑ v ∈ Y ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) =
        ∑ s ∈ X, ∑ v ∈ Y ∩ G.serviceNeighbors C,
          if (s, v) ∈ G.edges then
            (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s)
          else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hY_inter s hs, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_serviceNeighbors_singleton, and_assoc]
    have hR :
        ∑ v ∈ Y ∩ G.serviceNeighbors C, ∑ s ∈ X ∩ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) =
        ∑ v ∈ Y ∩ G.serviceNeighbors C, ∑ s ∈ X,
          if (s, v) ∈ G.edges then
            (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp [mem_validatorNeighbors_singleton]
    rw [hL, hR, Finset.sum_comm]
  -- Step 3: Enlarge to `N_G({v})` and apply `hLoc`.
  calc
    (1 + γ) * G.profit X = ∑ s ∈ X, (1 + γ) * G.pi s := by
        rw [G.profit_eq_sum, Finset.mul_sum]
    _ ≤ ∑ s ∈ X, ∑ v ∈ Y ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) :=
        Finset.sum_le_sum hterm
    _ = ∑ v ∈ Y ∩ G.serviceNeighbors C, ∑ s ∈ X ∩ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) := hdouble
    _ ≤ ∑ v ∈ Y ∩ G.serviceNeighbors C, ∑ s ∈ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvΓ : v ∈ G.exclusiveValidators C := hYΓ (Finset.mem_inter.1 hv).1
        have hvNv : G.validatorNeighbors {v} ⊆ C := ((G.mem_exclusiveValidators C).1 hvΓ).2
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun s hs _ ↦ ?_
        have hsC : s ∈ C := hvNv hs
        exact mul_nonneg
          (div_nonneg (G.sigma_nonneg (G.exclusiveValidators_subset_validators C hvΓ))
            (h_pos s hsC).le)
          (div_nonneg (mul_nonneg hγ (G.pi_nonneg (hC hsC))) (h_alpha' s hsC).le)
    _ ≤ ∑ v ∈ Y ∩ G.serviceNeighbors C, G.sigma v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvΓ : v ∈ G.exclusiveValidators C := hYΓ (Finset.mem_inter.1 hv).1
        exact hLoc v (Finset.mem_inter.1 hv).2 ((G.mem_exclusiveValidators C).1 hvΓ).2
    _ = G.stake (Y ∩ G.serviceNeighbors C) := (G.stake_eq_sum _).symm
    _ ≤ G.stake Y :=
        G.stake_mono Finset.inter_subset_left
          (hYΓ.trans (G.exclusiveValidators_subset_validators C))

/-- **Corollary (`cor:local`, `main.tex:932-944`, literal formula)**:
If `C ⊆ G.services` satisfies `eq:ELlocal` (`γ > 0`) with positive exclusive stake `σ_{Γ(C)} > 0`,
positive service stakes on `C`, and positive effective thresholds `α'_s > 0` on `C`, then for any
`ψ > 0`, `literalStableLocalWorstCaseLoss G C ψ < (1 + 1 / γ) * ψ`. -/
theorem literalStableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer
    (G : RestakingGraph ιS ιV) {C : Finset ιS} (hC : C ⊆ G.services)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ)
    (hΓ : 0 < G.stake (G.exclusiveValidators C))
    (h_pos : ∀ s ∈ C, 0 < G.serviceStake s)
    (h_alpha' : ∀ s ∈ C, 0 < G.effectiveAlpha C s)
    (hLoc : G.SatisfiesLocalEigenLayer C γ) :
    G.literalStableLocalWorstCaseLoss C ψ < (1 + 1 / γ) * ψ :=
  literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack G hγ hψ hΓ
    (cAttackHeaderSlack_of_satisfiesLocalEigenLayer G hC (by linarith) h_pos h_alpha' hLoc)

/-- **Corollary (`cor:local`, `main.tex:932-944`, actual total lost-stake formula)**:
Under the hypotheses of Corollary `cor:local` (with `α'_s > 0`),
`stableLocalWorstCaseLoss G C ψ < (1 + 1 / γ) * ψ`. -/
theorem stableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer
    (G : RestakingGraph ιS ιV) {C : Finset ιS} (hC : C ⊆ G.services)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ)
    (hΓ : 0 < G.stake (G.exclusiveValidators C))
    (h_pos : ∀ s ∈ C, 0 < G.serviceStake s)
    (h_alpha' : ∀ s ∈ C, 0 < G.effectiveAlpha C s)
    (hLoc : G.SatisfiesLocalEigenLayer C γ) :
    G.stableLocalWorstCaseLoss C ψ < (1 + 1 / γ) * ψ :=
  (G.stableLocalWorstCaseLoss_le_literal hψ.le).trans_lt
    (literalStableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer G hC hγ hψ hΓ h_pos h_alpha'
      hLoc)

/-- Formalization note counterexample for Corollary `cor:local` (`main.tex:932-941`):
when `α'_s < 0`, every denominator in `eq:ELlocal` is nonzero and `eq:ELlocal` holds because the
LHS is negative, yet `R_ψ(C, G) = 1 ≥ (1 + 1 / γ) * ψ` for `γ = 1, ψ = 1 / 10`. -/
theorem satisfiesLocalEigenLayer_not_robust_of_nonpos_effectiveAlpha :
    ∃ (G : RestakingGraph ℕ ℕ) (C : Finset ℕ),
      C ⊆ G.services ∧
      0 < G.stake (G.exclusiveValidators C) ∧
      (∀ s ∈ C, 0 < G.serviceStake s ∧ G.effectiveAlpha C s < 0) ∧
      G.SatisfiesLocalEigenLayer C 1 ∧
      G.stableLocalWorstCaseLoss C (1 / 10) = 1 ∧
      ¬ (G.stableLocalWorstCaseLoss C (1 / 10) < (1 + 1 / (1 : ℝ)) * (1 / 10)) := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0, 1}
      edges := {(0, 0), (0, 1), (1, 1)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun s ↦ if s = 0 then 100 else 0
      sigma := fun v ↦ if v = 0 then 1 else 10
      alpha := fun s ↦ if s = 0 then 1 / 2 else 1
      pi_nonneg := by intro s _; split_ifs <;> norm_num
      sigma_nonneg := by intro v _; split_ifs <;> norm_num
      alpha_pos := by intro s _; split_ifs <;> norm_num
      alpha_le_one := by intro s _; split_ifs <;> norm_num }
  have hN0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNv0 : G.validatorNeighbors {0} = {0} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hNv1 : G.validatorNeighbors {1} = {0, 1} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hΓ : G.exclusiveValidators {0} = {0} := by
    ext v
    simp only [mem_exclusiveValidators, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hsub⟩
      have hv' : v = 0 ∨ v = 1 := by simpa [G] using hv
      rcases hv' with rfl | rfl
      · rfl
      · rw [hNv1] at hsub
        have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := hsub (by simp)
        simp at h1
    · rintro rfl
      exact ⟨by simp [G], by rw [hNv0]⟩
  have hS0 : G.serviceStake 0 = 11 := by
    rw [serviceStake_eq, hN0, G.stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [G]
  have hα' : G.effectiveAlpha {0} 0 = -(9 / 22) := by
    rw [effectiveAlpha_eq, hN0, hΓ, hS0]
    have hsdiff : ({0, 1} : Finset ℕ) \ {0} = {1} := by ext v; simp; omega
    rw [hsdiff, stake_singleton]
    norm_num [G]
  have hLoc : G.SatisfiesLocalEigenLayer {0} 1 := by
    rw [satisfiesLocalEigenLayer_iff]
    intro v hv hsub
    have hvΓ : v ∈ G.exclusiveValidators {0} :=
      (G.mem_exclusiveValidators {0}).2
        ⟨G.serviceNeighbors_subset_validators {0} hv, hsub⟩
    have hv0 : v = 0 := Finset.mem_singleton.1 (hΓ ▸ hvΓ)
    subst hv0
    rw [hNv0, Finset.sum_singleton, hS0, hα']
    norm_num [G]
  have hΓ_stake : G.stake (G.exclusiveValidators {0}) = 1 := by
    rw [hΓ, stake_singleton]; norm_num [G]
  have hD : ({1} : Finset ℕ) ∈ G.localShockSet {0} (1 / 10) := by
    rw [mem_localShockSet, hΓ]
    have hinter : ({1} : Finset ℕ) ∩ {0} = ∅ := by decide
    rw [hinter, stake_empty, zero_div]
    exact ⟨by simp [G], by norm_num⟩
  have hN0_del : (G.deleteValidators {1}).serviceNeighbors {0} = {0} := by
    rw [serviceNeighbors_deleteValidators, hN0]
    ext v; simp
  have hst : (G.deleteValidators {1}).IsStableAttack {0} {0} := by
    have hcoal : (G.deleteValidators {1}).IsAttackingCoalition {0} {0} :=
      isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ by
        have hs0 : s = 0 := Finset.mem_singleton.1 hs
        subst hs0; rw [hN0_del]
    have hval : (G.deleteValidators {1}).IsValidAttack {0} {0} := by
      rw [isValidAttack_iff]
      refine ⟨hcoal, ?_⟩
      rw [deleteValidators_profit, deleteValidators_stake, profit_singleton, stake_singleton]
      norm_num [G]
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    have hA'eq : A' = {0} := by
      rcases Finset.subset_singleton_iff.1 hA' with h0 | h1
      · exact absurd h0 hval'.services_nonempty.ne_empty
      · exact h1
    subst hA'eq
    rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
    · exfalso
      have hth := hval'.coalition.threshold (Finset.mem_singleton_self 0)
      rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN0_del, deleteValidators_stake,
        stake_singleton, deleteValidators_alpha] at hth
      norm_num [G] at hth
    · exact absurd rfl hne
  have hge : 1 ≤ G.stableLocalWorstCaseLoss {0} (1 / 10) := by
    have h := G.le_stableLocalWorstCaseLoss_of_cascade hD
      ((isStableCascade_singleton_iff _ _ _).2 hst)
    have hinter_d : ({1} : Finset ℕ) ∩ G.exclusiveValidators {0} = ∅ := by rw [hΓ]; decide
    have hinter_c : cascadeValidators [({0}, {0})] ∩ G.exclusiveValidators {0} = {0} := by
      rw [cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty, hΓ, Finset.inter_self]
    rw [hinter_d, stake_empty, zero_add, hinter_c, hΓ_stake] at h
    simpa [G] using h
  have hle : G.stableLocalWorstCaseLoss {0} (1 / 10) ≤ 1 :=
    G.stableLocalWorstCaseLoss_le_one (by norm_num) (by linarith)
  have heq1 : G.stableLocalWorstCaseLoss {0} (1 / 10) = 1 := le_antisymm hle hge
  refine ⟨G, {0}, by simp [G], by linarith, fun s hs ↦ ?_, hLoc, heq1, by rw [heq1]; norm_num⟩
  have hs0 : s = 0 := Finset.mem_singleton.1 hs
  subst hs0
  exact ⟨by linarith, by linarith⟩

end LocalUpperBounds

section LocalLowerBounds

/-- **Corollary (`cor:localtight`, `main.tex:950-959`)**:
For any `ψ, γ, ε > 0` with `(1 + 1 / γ) * ψ - ε ≤ 1` (generalizing `cor:localtight` by dropping
the redundant lower bound `0 ≤ (1 + 1 / γ) * ψ - ε`), there exists a restaking graph `G` and
coalition `C ⊆ G.services` (taking `C = G.services`) satisfying `eq:ELlocal` (with positive
exclusive stake, service stakes, and effective thresholds) such that
`R_ψ(C, G) ≥ (1 + 1 / γ) * ψ - ε` over stable cascades. -/
theorem exists_localEigenLayer_stableLocalWorstCaseLoss_ge {ψ γ ε : ℝ}
    (hψ : 0 < ψ) (hγ : 0 < γ) (hε : 0 < ε) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    ∃ (G : RestakingGraph ℕ ℕ) (C : Finset ℕ),
      C ⊆ G.services ∧
      0 < G.stake (G.exclusiveValidators C) ∧
      (∀ s ∈ C, 0 < G.serviceStake s ∧ 0 < G.effectiveAlpha C s) ∧
      G.SatisfiesLocalEigenLayer C γ ∧
      (1 + 1 / γ) * ψ - ε ≤ G.stableLocalWorstCaseLoss C ψ ∧
      (1 + 1 / γ) * ψ - ε ≤ G.literalStableLocalWorstCaseLoss C ψ := by
  by_cases hε_lt : ε < ψ / γ
  · let G := noSlackGraph ψ γ ε hψ hγ hε_lt h_ub
    have hV := noSlackGraph_stake_validators ψ γ ε hψ hγ hε_lt h_ub
    have hS0 := noSlackGraph_serviceStake_zero ψ γ ε hψ hγ hε_lt h_ub
    have hEL := noSlackGraph_satisfiesEigenLayerSlack ψ γ ε hψ hγ hε_lt h_ub
    have hst := noSlackGraph_attack_stable ψ γ ε hψ hγ hε hε_lt h_ub
    have hdiv : ε / ψ < 1 / γ := by
      rw [div_lt_div_iff₀ hψ hγ]
      have := (lt_div_iff₀ hγ).1 hε_lt
      linarith
    have hLoc : G.SatisfiesLocalEigenLayer G.services γ := by
      rw [satisfiesLocalEigenLayer_iff]
      intro v hv _
      have hvV : v ∈ G.validators := G.serviceNeighbors_subset_validators G.services hv
      have h := (satisfiesEigenLayerSlack_iff G γ).1 hEL v hvV
      simpa [effectiveAlpha_services] using h
    have hS_eq := noSlackGraph_services ψ γ ε hψ hγ hε_lt h_ub
    have hV_eq := noSlackGraph_validators ψ γ ε hψ hγ hε_lt h_ub
    have hσ0 := noSlackGraph_sigma_zero ψ γ ε hψ hγ hε_lt h_ub
    have hσ1 := noSlackGraph_sigma_one ψ γ ε hψ hγ hε_lt h_ub
    have hD : ({0} : Finset ℕ) ∈ G.localShockSet G.services ψ := by
      rw [localShockSet_services, mem_shockSet, hV]
      refine ⟨by rw [hV_eq]; simp, ?_⟩
      rw [stake_singleton, hσ0, one_div_one_div]
    have hge_act : (1 + 1 / γ) * ψ - ε ≤ G.stableLocalWorstCaseLoss G.services ψ := by
      have h := G.le_stableLocalWorstCaseLoss_of_cascade hD
        ((isStableCascade_singleton_iff _ _ _).2 hst)
      rw [exclusiveValidators_services,
        Finset.inter_eq_left.2 (by rw [hV_eq]; simp : ({0} : Finset ℕ) ⊆ G.validators),
        cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty,
        Finset.inter_eq_left.2 (by rw [hV_eq]; simp : ({1} : Finset ℕ) ⊆ G.validators),
        hV] at h
      have hnum : (G.stake {0} + G.stake {1}) / (1 / ψ) = (1 + 1 / γ) * ψ - ε := by
        rw [stake_singleton, stake_singleton, hσ0, hσ1]
        field_simp [hψ.ne', hγ.ne']
        ring
      rwa [hnum] at h
    refine ⟨G, G.services, Finset.Subset.refl _, ?_, fun s hs ↦ ?_, hLoc, hge_act,
      hge_act.trans (G.stableLocalWorstCaseLoss_le_literal hψ.le)⟩
    · rw [exclusiveValidators_services, hV]; positivity
    · have hs0 : s = 0 := by rw [hS_eq] at hs; exact Finset.mem_singleton.1 hs
      subst hs0
      rw [effectiveAlpha_services]
      exact ⟨by linarith, G.alpha_pos hs⟩
  · rcases zeroProfitGraph_props (γ := γ) hψ with ⟨hV, hpos, _, hLoc, hD, hmin⟩
    let G := zeroProfitGraph ψ hψ
    have hψ_ge : (1 + 1 / γ) * ψ - ε ≤ ψ := by
      have hle : ψ / γ ≤ ε := le_of_not_gt hε_lt
      have : (1 / γ) * ψ = ψ / γ := by ring
      linarith
    have hmin_ge : (1 + 1 / γ) * ψ - ε ≤ min 1 ψ := le_min h_ub hψ_ge
    have hDloc : ({0} : Finset ℕ) ∈ G.localShockSet G.services ψ := by
      rwa [localShockSet_services]
    have hge_act : (1 + 1 / γ) * ψ - ε ≤ G.stableLocalWorstCaseLoss G.services ψ := by
      have h := G.le_stableLocalWorstCaseLoss_of_cascade hDloc (isStableCascade_nil _)
      have h0sub : ({0} : Finset ℕ) ⊆ G.validators := ((G.mem_shockSet ψ).1 hD).1
      rw [exclusiveValidators_services, Finset.inter_eq_left.2 h0sub, cascadeValidators_nil,
        Finset.empty_inter, stake_empty, add_zero] at h
      exact hmin_ge.trans (hmin.trans h)
    refine ⟨G, G.services, Finset.Subset.refl _, ?_, fun s hs ↦ ?_, hLoc, hge_act,
      hge_act.trans (G.stableLocalWorstCaseLoss_le_literal hψ.le)⟩
    · rw [exclusiveValidators_services]; linarith
    · rw [effectiveAlpha_services]
      exact ⟨hpos s hs, G.alpha_pos hs⟩

/-- **Theorem (`thm:globalinsufficient`, `main.tex:961-980`)**:
For any `γ > 0`, there exists a restaking graph `G` satisfying the global scaled EigenLayer
condition `eq:ELslack` (with positive service and total stakes) and a coalition `C ⊆ G.services`
with positive exclusive stake such that `R_0(C, G) = 1` over stable cascades. -/
theorem exists_eigenLayerSlack_stableLocalWorstCaseLoss_zero_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∃ (G : RestakingGraph ℕ ℕ) (C : Finset ℕ),
      C ⊆ G.services ∧
      0 < G.stake G.validators ∧
      (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
      G.SatisfiesEigenLayerSlack γ ∧
      0 < G.stake (G.exclusiveValidators C) ∧
      G.stableLocalWorstCaseLoss C 0 = 1 ∧
      G.literalStableLocalWorstCaseLoss C 0 = 1 := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1, 2}
      validators := {0, 1, 2}
      edges := {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun _ ↦ 1
      sigma := fun v ↦ if v = 0 then 1 else 2 * (1 + γ)
      alpha := fun _ ↦ 1
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro v _; split_ifs <;> linarith
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hNs0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNs1 : G.serviceNeighbors {1} = {1, 2} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNs2 : G.serviceNeighbors {2} = {2, 0} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNv0 : G.validatorNeighbors {0} = {0, 2} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hNv1 : G.validatorNeighbors {1} = {0, 1} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hNv2 : G.validatorNeighbors {2} = {1, 2} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hS0 : G.serviceStake 0 = 1 + 2 * (1 + γ) := by
    rw [serviceStake_eq, hNs0, G.stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [G]
  have hS1 : G.serviceStake 1 = 4 * (1 + γ) := by
    rw [serviceStake_eq, hNs1, G.stake_eq_sum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [G, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    ring
  have hS2 : G.serviceStake 2 = 1 + 2 * (1 + γ) := by
    rw [serviceStake_eq, hNs2, G.stake_eq_sum, Finset.sum_pair (by decide : (2 : ℕ) ≠ 0)]
    simp only [G, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    ring
  have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
    intro s hs
    have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by simpa [G] using hs
    rcases hs' with rfl | rfl | rfl <;> linarith
  have hV_pos : 0 < G.stake G.validators := by
    have hle : G.stake {0} ≤ G.stake G.validators :=
      G.stake_mono (by simp [G]) (Finset.Subset.refl _)
    simp only [stake_singleton, G, ↓reduceIte] at hle
    linarith
  have hEL : G.SatisfiesEigenLayerSlack γ := by
    rw [satisfiesEigenLayerSlack_iff]
    intro v hv
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
    have hden1 : 0 < 1 + 2 * (1 + γ) := by linarith
    have hden2 : 0 < 4 * (1 + γ) := by linarith
    rcases hv' with rfl | rfl | rfl
    · rw [hNv0, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), hS0, hS2]
      simp only [G, ↓reduceIte, mul_one, div_one]
      have h1 : 1 / (1 + 2 * (1 + γ)) * (1 + γ) + 1 / (1 + 2 * (1 + γ)) * (1 + γ) =
          (2 * (1 + γ)) / (1 + 2 * (1 + γ)) := by ring
      rw [h1, div_le_one hden1]
      linarith
    · rw [hNv1, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hS0, hS1]
      simp only [G, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, div_one]
      have h1 : 2 * (1 + γ) / (1 + 2 * (1 + γ)) * (1 + γ) ≤ 1 * (1 + γ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [div_le_one hden1]; linarith
      have h2 : 2 * (1 + γ) / (4 * (1 + γ)) * (1 + γ) = (1 + γ) / 2 := by
        have h1g : (1 + γ) ≠ 0 := by linarith
        field_simp [h1g]
        ring
      linarith
    · rw [hNv2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hS1, hS2]
      simp only [G, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, div_one]
      have h1 : 2 * (1 + γ) / (1 + 2 * (1 + γ)) * (1 + γ) ≤ 1 * (1 + γ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [div_le_one hden1]; linarith
      have h2 : 2 * (1 + γ) / (4 * (1 + γ)) * (1 + γ) = (1 + γ) / 2 := by
        have h1g : (1 + γ) ≠ 0 := by linarith
        field_simp [h1g]
        ring
      linarith
  let C : Finset ℕ := {0, 2}
  have hΓ : G.exclusiveValidators C = {0} := by
    ext v
    simp only [mem_exclusiveValidators, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hsub⟩
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
      rcases hv' with rfl | rfl | rfl
      · rfl
      · rw [hNv1] at hsub
        have h1 : (1 : ℕ) ∈ C := hsub (by simp)
        simp [C] at h1
      · rw [hNv2] at hsub
        have h1 : (1 : ℕ) ∈ C := hsub (by simp)
        simp [C] at h1
    · rintro rfl
      exact ⟨by simp [G], by rw [hNv0]⟩
  have hΓ_stake : G.stake (G.exclusiveValidators C) = 1 := by
    rw [hΓ, stake_singleton]; simp [G]
  have hD : ({1, 2} : Finset ℕ) ∈ G.localShockSet C 0 := by
    rw [mem_localShockSet, hΓ]
    have hinter : ({1, 2} : Finset ℕ) ∩ {0} = ∅ := by decide
    rw [hinter, stake_empty, zero_div]
    exact ⟨by simp [G], le_rfl⟩
  have hN0_del : (G.deleteValidators {1, 2}).serviceNeighbors {0} = {0} := by
    rw [serviceNeighbors_deleteValidators, hNs0]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hN2_del : (G.deleteValidators {1, 2}).serviceNeighbors {2} = {0} := by
    rw [serviceNeighbors_deleteValidators, hNs2]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hst : (G.deleteValidators {1, 2}).IsStableAttack C {0} := by
    have hcoal : (G.deleteValidators {1, 2}).IsAttackingCoalition C {0} := by
      refine isAttackingCoalition_of_neighbors_subset (by simp [G, C]) (by simp [G]) fun s hs ↦ ?_
      have hs' : s = 0 ∨ s = 2 := by simpa [C] using hs
      rcases hs' with rfl | rfl
      · rw [hN0_del]
      · rw [hN2_del]
    have hval : (G.deleteValidators {1, 2}).IsValidAttack C {0} := by
      rw [isValidAttack_iff]
      refine ⟨hcoal, ?_⟩
      rw [deleteValidators_profit, deleteValidators_stake, G.profit_eq_sum,
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), stake_singleton]
      norm_num [G]
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
    · exfalso
      rcases hval'.services_nonempty with ⟨s, hs⟩
      have hth := hval'.coalition.threshold hs
      rw [Finset.empty_inter, stake_empty, serviceStake_eq, deleteValidators_alpha] at hth
      have hs' : s = 0 ∨ s = 2 := by simpa [C] using hA' hs
      rcases hs' with rfl | rfl
      · rw [hN0_del, deleteValidators_stake, stake_singleton] at hth; norm_num [G] at hth
      · rw [hN2_del, deleteValidators_stake, stake_singleton] at hth; norm_num [G] at hth
    · exfalso
      have hA'_ne : A' ≠ C := fun h ↦ hne (Prod.ext h rfl)
      have hA'_card : A'.card < C.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.2 ⟨hA', hA'_ne⟩)
      have hC_card : C.card = 2 := by decide
      have hprof_le : G.profit A' ≤ 1 := by
        have hsum : G.profit A' = (A'.card : ℝ) := by
          rw [G.profit_eq_sum]
          simp [G]
        rw [hsum]
        have hle1 : A'.card ≤ 1 := by omega
        exact_mod_cast hle1
      have hgt := hval'.profit_gt_stake
      rw [deleteValidators_profit, deleteValidators_stake, stake_singleton] at hgt
      simp only [G, ↓reduceIte] at hgt
      linarith
  have hcasc : (G.deleteValidators {1, 2}).IsStableCascade [(C, {0})] :=
    (isStableCascade_singleton_iff _ _ _).2 hst
  have hge_act : 1 ≤ G.stableLocalWorstCaseLoss C 0 := by
    have h := G.le_stableLocalWorstCaseLoss_of_cascade hD hcasc
    have hd_emp : ({1, 2} : Finset ℕ) ∩ G.exclusiveValidators C = ∅ := by rw [hΓ]; decide
    have hc_eq : cascadeValidators [(C, {0})] ∩ G.exclusiveValidators C = {0} := by
      rw [cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty, hΓ, Finset.inter_self]
    rw [hd_emp, stake_empty, zero_add, hc_eq, hΓ_stake] at h
    simpa [G] using h
  have hle_act : G.stableLocalWorstCaseLoss C 0 ≤ 1 :=
    G.stableLocalWorstCaseLoss_le_one le_rfl (by linarith)
  have hlit_eq : G.literalStableLocalWorstCaseLoss C 0 = 1 := by
    have hge_lit : 1 ≤ G.literalStableLocalWorstCaseLoss C 0 :=
      hge_act.trans (G.stableLocalWorstCaseLoss_le_literal le_rfl)
    exact le_antisymm (G.literalStableLocalWorstCaseLoss_zero_le_one (by linarith)) hge_lit
  exact ⟨G, C, by simp [G, C], hV_pos, hpos, hEL, by linarith,
    le_antisymm hle_act hge_act, hlit_eq⟩

end LocalLowerBounds

end Papers.arxiv_2407_21785
