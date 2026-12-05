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

public import Papers.arxiv_2407_21785.LocalDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Robust Security Upper and Lower Bounds

This module formalizes Sections 2, 3, and 4 of Naveen Durvasula and Tim Roughgarden,
*Robust Restaking Networks* (`arXiv:2407.21785`).

## Main results

- `eigenLayer_secure` (Claim `claim:EL`, `main.tex:608-616`): EigenLayer sufficient condition
  implies security (assuming positive restaked stake per service), together with counterexample
  `eigenLayer_not_secure_of_zero_serviceStake` when an isolated service has positive profit.
- `isAttackingCoalition_union_of_deleteValidators` (Lemma `lem:acombine`, `main.tex:638-653`).
- `isValidAttack_of_isValidCascade` (Corollary `cor:combine`, `main.tex:654-663`).
- `literalWorstCaseLoss_lt_of_isGammaSlackSecure` and `worstCaseLoss_lt_of_isGammaSlackSecure`
  (Theorem `thm:slack`, `main.tex:671-694`).
- `literalWorstCaseLoss_lt_of_satisfiesEigenLayerSlack` and
  `worstCaseLoss_lt_of_satisfiesEigenLayerSlack` (Corollary `cor:ELslack`, `main.tex:697-706`).
- `exists_eigenLayer_worstCaseLoss_eq_one` (Theorem `thm:gn`, `main.tex:713-723`), together with
  `not_exists_literalWorstCaseLoss_eq_one_for_ge` and
  `exists_eigenLayer_literalWorstCaseLoss_gt_one` documenting the uncapped formula discrepancy.
- `exists_eigenLayerSlack_worstCaseLoss_ge` (Theorem `thm:noslack`, `main.tex:727-779`).
-/

public section

namespace Papers.arxiv_2407_21785

open RestakingGraph

universe u v

section UpperBounds

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- **Claim (`claim:EL`, EigenLayer Sufficient Conditions, `main.tex:608-616`)**:
A restaking graph `G` in which every service has positive restaked stake is secure if it satisfies
the EigenLayer condition `eq:EL`. -/
theorem eigenLayer_secure (G : RestakingGraph ιS ιV)
    (h_pos : ∀ s ∈ G.services, 0 < G.serviceStake s)
    (hEL : G.SatisfiesEigenLayer) :
    G.IsSecure := by
  rw [satisfiesEigenLayer_iff] at hEL
  rw [isSecure_iff]
  intro A B hAB
  -- Step 1: Bound `π_s` by the weighted stake sum over `B ∩ N_G({s})` for each `s ∈ A`.
  have hterm : ∀ s ∈ A,
      G.pi s ≤ ∑ v ∈ B ∩ G.serviceNeighbors {s},
        (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) := by
    intro s hs
    have hsS : s ∈ G.services := hAB.services_subset hs
    have hst : 0 < G.serviceStake s := h_pos s hsS
    have hal : 0 < G.alpha s := G.alpha_pos hsS
    have hpi : 0 ≤ G.pi s := G.pi_nonneg hsS
    have hth : G.alpha s * G.serviceStake s ≤ G.stake (B ∩ G.serviceNeighbors {s}) :=
      hAB.threshold hs
    have hsum :
        ∑ v ∈ B ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) =
        G.stake (B ∩ G.serviceNeighbors {s}) * (G.pi s / (G.alpha s * G.serviceStake s)) := by
      rw [G.stake_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hsum]
    have hden : 0 < G.alpha s * G.serviceStake s := mul_pos hal hst
    have h1 : G.alpha s * G.serviceStake s * (G.pi s / (G.alpha s * G.serviceStake s)) ≤
        G.stake (B ∩ G.serviceNeighbors {s}) * (G.pi s / (G.alpha s * G.serviceStake s)) :=
      mul_le_mul_of_nonneg_right hth (div_nonneg hpi hden.le)
    rwa [mul_div_cancel₀ _ hden.ne'] at h1
  -- Step 2: Sum over `s ∈ A` and interchange the double sum over `(s, v) ∈ A × B`.
  have hdouble :
      ∑ s ∈ A, ∑ v ∈ B ∩ G.serviceNeighbors {s},
        (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) =
      ∑ v ∈ B, ∑ s ∈ A ∩ G.validatorNeighbors {v},
        (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) := by
    have hL :
        ∑ s ∈ A, ∑ v ∈ B ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) =
        ∑ s ∈ A, ∑ v ∈ B,
          if (s, v) ∈ G.edges then
            (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s)
          else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_serviceNeighbors_singleton]
    have hR :
        ∑ v ∈ B, ∑ s ∈ A ∩ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) =
        ∑ v ∈ B, ∑ s ∈ A,
          if (s, v) ∈ G.edges then
            (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp [mem_validatorNeighbors_singleton]
    rw [hL, hR, Finset.sum_comm]
  -- Step 3: Enlarge inner sums from `A ∩ N_G({v})` to `N_G({v})` and apply `hEL`.
  calc
    G.profit A = ∑ s ∈ A, G.pi s := G.profit_eq_sum A
    _ ≤ ∑ s ∈ A, ∑ v ∈ B ∩ G.serviceNeighbors {s},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) :=
        Finset.sum_le_sum hterm
    _ = ∑ v ∈ B, ∑ s ∈ A ∩ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) := hdouble
    _ ≤ ∑ v ∈ B, ∑ s ∈ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun s hs _ ↦ ?_
        have hsS : s ∈ G.services := G.validatorNeighbors_subset_services {v} hs
        exact mul_nonneg
          (div_nonneg (G.sigma_nonneg (hAB.validators_subset hv)) (h_pos s hsS).le)
          (div_nonneg (G.pi_nonneg hsS) (G.alpha_pos hsS).le)
    _ ≤ ∑ v ∈ B, G.sigma v :=
        Finset.sum_le_sum fun v hv ↦ hEL v (hAB.validators_subset hv)
    _ = G.stake B := (G.stake_eq_sum B).symm

/-- Formalization note counterexample for Claim `claim:EL` (`main.tex:608-613`): if an isolated
service has positive profit (`N_G({s}) = ∅`, so `σ_{N_G({s})} = 0`), then `eq:EL` holds vacuously
with no division by zero, yet `({s}, ∅)` is a valid attack and the graph is not secure. -/
theorem eigenLayer_not_secure_of_zero_serviceStake :
    ∃ G : RestakingGraph ℕ ℕ, G.SatisfiesEigenLayer ∧ ¬ G.IsSecure := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0}
      validators := {0}
      edges := ∅
      mem_services_of_mem_edges := by simp
      mem_validators_of_mem_edges := by simp
      pi := fun _ ↦ 1
      sigma := fun _ ↦ 1
      alpha := fun _ ↦ 1
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro _ _; norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  refine ⟨G, ?_, ?_⟩
  · rw [satisfiesEigenLayer_iff]
    intro v _
    have hN : G.validatorNeighbors {v} = ∅ := by
      ext s
      simp [G, mem_validatorNeighbors_singleton]
    rw [hN, Finset.sum_empty]
    norm_num [G]
  · intro hsec
    have hcoal : G.IsAttackingCoalition {0} ∅ := by
      rw [isAttackingCoalition_iff]
      refine ⟨Finset.Subset.refl _, Finset.empty_subset _, fun s hs ↦ ?_⟩
      have hN : G.serviceNeighbors {s} = ∅ := by
        ext v
        simp [G, mem_serviceNeighbors_singleton]
      simp [serviceStake_eq, hN]
    have hval : G.IsValidAttack {0} ∅ :=
      (isValidAttack_iff G {0} ∅).2 ⟨hcoal, by simp [G]⟩
    exact hsec.not_isValidAttack {0} ∅ hval

/-- Scaled EigenLayer condition `eq:ELslack` implies `γ`-slack security when every service has
positive restaked stake (`main.tex:705`). -/
theorem eigenLayerSlack_isGammaSlackSecure (G : RestakingGraph ιS ιV)
    {γ : ℝ} (hγ : 0 ≤ 1 + γ)
    (h_pos : ∀ s ∈ G.services, 0 < G.serviceStake s)
    (hEL : G.SatisfiesEigenLayerSlack γ) :
    G.IsGammaSlackSecure γ := by
  rw [G.isGammaSlackSecure_iff_scaleProfit_isSecure hγ]
  have hpos' : ∀ s ∈ (G.scaleProfit (1 + γ) hγ).services,
      0 < (G.scaleProfit (1 + γ) hγ).serviceStake s := by
    simpa [scaleProfit_services, scaleProfit_serviceStake] using h_pos
  exact eigenLayer_secure (G.scaleProfit (1 + γ) hγ) hpos'
    ((G.satisfiesEigenLayerSlack_iff_scaleProfit hγ).1 hEL)

/-- **Lemma (`lem:acombine`, `main.tex:638-653`)**:
If `(A, B)` is an attacking coalition on `G ↘ D` with `D ⊆ V`, then `(A, B ∪ D)` is an attacking
coalition on `G`. -/
theorem isAttackingCoalition_union_of_deleteValidators (G : RestakingGraph ιS ιV)
    {D : Finset ιV} (hD : D ⊆ G.validators) {A : Finset ιS} {B : Finset ιV}
    (hAB : (G.deleteValidators D).IsAttackingCoalition A B) :
    G.IsAttackingCoalition A (B ∪ D) := by
  have hBsub : B ⊆ G.validators \ D := by
    simpa [deleteValidators_validators] using hAB.validators_subset
  have hAsub : A ⊆ G.services := by
    simpa [deleteValidators_services] using hAB.services_subset
  have hBD : Disjoint B D :=
    Finset.disjoint_left.2 fun v hvB hvD ↦ (Finset.mem_sdiff.1 (hBsub hvB)).2 hvD
  rw [isAttackingCoalition_iff]
  refine ⟨hAsub, Finset.union_subset (hBsub.trans Finset.sdiff_subset) hD, fun s hs ↦ ?_⟩
  have hth := hAB.threshold hs
  rw [serviceStake_eq, serviceNeighbors_deleteValidators, deleteValidators_alpha,
    deleteValidators_stake, deleteValidators_stake] at hth
  have hBN : B ∩ (G.serviceNeighbors {s} \ D) = B ∩ G.serviceNeighbors {s} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvB, hvN, _⟩
      exact ⟨hvB, hvN⟩
    · rintro ⟨hvB, hvN⟩
      exact ⟨hvB, hvN, (Finset.mem_sdiff.1 (hBsub hvB)).2⟩
  rw [hBN] at hth
  have hdisj : Disjoint (B ∩ G.serviceNeighbors {s}) (D ∩ G.serviceNeighbors {s}) :=
    hBD.mono Finset.inter_subset_left Finset.inter_subset_left
  have hunion : (B ∪ D) ∩ G.serviceNeighbors {s} =
      (B ∩ G.serviceNeighbors {s}) ∪ (D ∩ G.serviceNeighbors {s}) :=
    Finset.union_inter_distrib_right B D (G.serviceNeighbors {s})
  have hpart : G.stake (G.serviceNeighbors {s} \ D) + G.stake (G.serviceNeighbors {s} ∩ D) =
      G.stake (G.serviceNeighbors {s}) :=
    G.stake_sdiff_add_stake_inter (G.serviceNeighbors {s}) D
  have hcomm : D ∩ G.serviceNeighbors {s} = G.serviceNeighbors {s} ∩ D := Finset.inter_comm _ _
  have hDnonneg : 0 ≤ G.stake (D ∩ G.serviceNeighbors {s}) :=
    G.stake_nonneg (Finset.inter_subset_left.trans hD)
  have hal : G.alpha s ≤ 1 := G.alpha_le_one (hAsub hs)
  rw [hunion, G.stake_union_of_disjoint hdisj, G.serviceStake_eq]
  rw [← hcomm] at hpart
  nlinarith

/-- Union of all steps of any valid cascade (including the empty cascade) forms an attacking
coalition on `G` (`main.tex:658`). -/
theorem isAttackingCoalition_of_isValidCascade (G : RestakingGraph ιS ιV)
    {c : List (Finset ιS × Finset ιV)} (hc : G.IsValidCascade c) :
    G.IsAttackingCoalition (cascadeServices c) (cascadeValidators c) := by
  have hVsub : cascadeValidators c ⊆ G.validators := hc.validators_subset
  rw [isAttackingCoalition_iff]
  refine ⟨hc.services_subset, hVsub, fun s hs ↦ ?_⟩
  rcases mem_cascadeServices.1 hs with ⟨p, hp, hsp⟩
  rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
  have hstep : (G.deleteValidators (cascadeValidators (c.take i))).IsAttackingCoalition
      c[i].1 c[i].2 := (hc.step_valid i hi).coalition
  have hpref_sub : cascadeValidators (c.take i) ⊆ G.validators := by
    intro v hv
    rcases mem_cascadeValidators.1 hv with ⟨q, hq, hvq⟩
    exact hVsub (mem_cascadeValidators.2 ⟨q, List.mem_of_mem_take hq, hvq⟩)
  have hcomb := isAttackingCoalition_union_of_deleteValidators G hpref_sub hstep
  have hunion_sub : c[i].2 ∪ cascadeValidators (c.take i) ⊆ cascadeValidators c := by
    refine Finset.union_subset ?_ ?_
    · intro v hv
      exact mem_cascadeValidators.2 ⟨c[i], List.getElem_mem hi, hv⟩
    · intro v hv
      rcases mem_cascadeValidators.1 hv with ⟨q, hq, hvq⟩
      exact mem_cascadeValidators.2 ⟨q, List.mem_of_mem_take hq, hvq⟩
  exact (hcomb.mono_validators hunion_sub hVsub).threshold hsp

/-- **Corollary (`cor:combine`, `main.tex:654-663`)**:
If `c = [(A_1, B_1), ..., (A_T, B_T)]` is a nonempty valid cascade on `G`, then
`(⋃_t A_t, ⋃_t B_t)` is a valid attack on `G`. -/
theorem isValidAttack_of_isValidCascade (G : RestakingGraph ιS ιV)
    {c : List (Finset ιS × Finset ιV)} (hc : G.IsValidCascade c) (hne : c ≠ []) :
    G.IsValidAttack (cascadeServices c) (cascadeValidators c) := by
  rw [isValidAttack_iff]
  refine ⟨isAttackingCoalition_of_isValidCascade G hc, ?_⟩
  rw [G.profit_cascadeServices_of_pairwise hc.services_disjoint,
    G.stake_cascadeValidators_of_pairwise hc.validators_disjoint]
  have hstep_gt : ∀ (i : ℕ) (hi : i < c.length), G.stake c[i].2 < G.profit c[i].1 := by
    intro i hi
    have hv := (hc.step_valid i hi).profit_gt_stake
    simpa using hv
  have hsum_gt : ∀ (l : List (Finset ιS × Finset ιV)), l ≠ [] →
      (∀ (i : ℕ) (hi : i < l.length), G.stake l[i].2 < G.profit l[i].1) →
      (l.map fun p ↦ G.stake p.2).sum < (l.map fun p ↦ G.profit p.1).sum := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons p l ih =>
      intro _ hlt
      have hp : G.stake p.2 < G.profit p.1 := hlt 0 (by simp)
      cases l with
      | nil => simpa using hp
      | cons q l' =>
        have htail : ((q :: l').map fun x ↦ G.stake x.2).sum <
            ((q :: l').map fun x ↦ G.profit x.1).sum :=
          ih (List.cons_ne_nil _ _) fun i hi ↦ hlt (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.map_cons, List.sum_cons] at htail ⊢
        linarith
  exact hsum_gt c hne hstep_gt

/-- **Theorem (`thm:slack`, `main.tex:671-694`, literal formula `eq:multiplier`)**:
If `G` is secure with `γ`-slack (`γ > 0`) and has positive total validator stake, then for any
`ψ > 0`, `literalWorstCaseLoss G ψ < (1 + 1 / γ) * ψ`. -/
theorem literalWorstCaseLoss_lt_of_isGammaSlackSecure (G : RestakingGraph ιS ιV)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hV : 0 < G.stake G.validators)
    (hslack : G.IsGammaSlackSecure γ) :
    G.literalWorstCaseLoss ψ < (1 + 1 / γ) * ψ := by
  refine G.literalWorstCaseLoss_lt_of_forall hψ.le fun D hD c hc ↦ ?_
  by_cases hne : c = []
  · subst hne
    rw [cascadeValidators_nil, G.stake_empty, zero_div, add_zero]
    have hpos : 0 < (1 / γ) * ψ := mul_pos (one_div_pos.2 hγ) hψ
    linarith
  · have hval : (G.deleteValidators D).IsValidAttack (cascadeServices c) (cascadeValidators c) :=
      isValidAttack_of_isValidCascade (G.deleteValidators D) hc hne
    have hDmem := (G.mem_shockSet ψ).1 hD
    have hDsub : D ⊆ G.validators := hDmem.1
    have hDψ : G.stake D ≤ ψ * G.stake G.validators := (div_le_iff₀ hV).1 hDmem.2
    have hBsub : cascadeValidators c ⊆ G.validators \ D := by
      simpa [deleteValidators_validators] using hval.coalition.validators_subset
    have hBD : Disjoint (cascadeValidators c) D :=
      Finset.disjoint_left.2 fun v hvB hvD ↦ (Finset.mem_sdiff.1 (hBsub hvB)).2 hvD
    have hcomb : G.IsAttackingCoalition (cascadeServices c) (cascadeValidators c ∪ D) :=
      isAttackingCoalition_union_of_deleteValidators G hDsub hval.coalition
    have h1 : (1 + γ) * G.profit (cascadeServices c) ≤ G.stake (cascadeValidators c) + G.stake D :=
      by
        rw [← G.stake_union_of_disjoint hBD]
        exact hslack.mul_profit_le_stake hcomb
    have h2 : G.stake (cascadeValidators c) < G.profit (cascadeServices c) := by
      simpa using hval.profit_gt_stake
    have h3 : (1 + γ) * G.stake (cascadeValidators c) <
        (1 + γ) * G.profit (cascadeServices c) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    have h4 : γ * G.stake (cascadeValidators c) < ψ * G.stake G.validators := by linarith
    have h5 : G.stake (cascadeValidators c) / G.stake G.validators < ψ / γ := by
      rw [div_lt_div_iff₀ hV hγ]
      linarith
    have h6 : (1 + 1 / γ) * ψ = ψ + ψ / γ := by ring
    linarith

/-- **Theorem (`thm:slack`, `main.tex:671-694`, actual total lost-stake formula)**:
If `G` is secure with `γ`-slack (`γ > 0`) and has positive total validator stake, then for any
`ψ > 0`, `worstCaseLoss G ψ < (1 + 1 / γ) * ψ`. -/
theorem worstCaseLoss_lt_of_isGammaSlackSecure (G : RestakingGraph ιS ιV)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hV : 0 < G.stake G.validators)
    (hslack : G.IsGammaSlackSecure γ) :
    G.worstCaseLoss ψ < (1 + 1 / γ) * ψ :=
  (G.worstCaseLoss_le_literalWorstCaseLoss hψ.le).trans_lt
    (literalWorstCaseLoss_lt_of_isGammaSlackSecure G hγ hψ hV hslack)

/-- **Corollary (`cor:ELslack`, `main.tex:697-706`, literal formula)**:
If `G` satisfies the scaled EigenLayer condition `eq:ELslack` (`γ > 0`) with positive service and
total stakes, then for any `ψ > 0`, `literalWorstCaseLoss G ψ < (1 + 1 / γ) * ψ`. -/
theorem literalWorstCaseLoss_lt_of_satisfiesEigenLayerSlack (G : RestakingGraph ιS ιV)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hV : 0 < G.stake G.validators)
    (h_pos : ∀ s ∈ G.services, 0 < G.serviceStake s)
    (hEL : G.SatisfiesEigenLayerSlack γ) :
    G.literalWorstCaseLoss ψ < (1 + 1 / γ) * ψ :=
  literalWorstCaseLoss_lt_of_isGammaSlackSecure G hγ hψ hV
    (eigenLayerSlack_isGammaSlackSecure G (by linarith) h_pos hEL)

/-- **Corollary (`cor:ELslack`, `main.tex:697-706`, actual lost-stake formula)**:
If `G` satisfies the scaled EigenLayer condition `eq:ELslack` (`γ > 0`) with positive service and
total stakes, then for any `ψ > 0`, `worstCaseLoss G ψ < (1 + 1 / γ) * ψ`. -/
theorem worstCaseLoss_lt_of_satisfiesEigenLayerSlack (G : RestakingGraph ιS ιV)
    {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hV : 0 < G.stake G.validators)
    (h_pos : ∀ s ∈ G.services, 0 < G.serviceStake s)
    (hEL : G.SatisfiesEigenLayerSlack γ) :
    G.worstCaseLoss ψ < (1 + 1 / γ) * ψ :=
  (G.worstCaseLoss_le_literalWorstCaseLoss hψ.le).trans_lt
    (literalWorstCaseLoss_lt_of_satisfiesEigenLayerSlack G hγ hψ hV h_pos hEL)

end UpperBounds

section LowerBounds

/-- Two-validator, one-service restaking graph used in Theorem `thm:gn` (`main.tex:713-723`):
`S = {0}`, `V = {0, 1}`, `E = {(0, 0), (0, 1)}`, `σ_0 = ε`, `σ_1 = 1 - ε`, `π_0 = 1`, `α_0 = 1`. -/
def zeroSlackGraph (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : RestakingGraph ℕ ℕ where
  services := {0}
  validators := {0, 1}
  edges := {(0, 0), (0, 1)}
  mem_services_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  mem_validators_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  pi := fun _ ↦ 1
  sigma := fun v ↦ if v = 0 then ε else 1 - ε
  alpha := fun _ ↦ 1
  pi_nonneg := by intro _ _; norm_num
  sigma_nonneg := by
    intro v _
    split_ifs <;> linarith
  alpha_pos := by intro _ _; norm_num
  alpha_le_one := by intro _ _; norm_num

private theorem zeroSlackGraph_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := zeroSlackGraph ε hε0 hε1
    G.stake G.validators = 1 ∧
    (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
    G.SatisfiesEigenLayer ∧
    G.IsSecure ∧
    (G.deleteValidators {0}).IsValidAttack {0} {1} := by
  let G := zeroSlackGraph ε hε0 hε1
  have hN0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v
    simp [G, zeroSlackGraph, mem_serviceNeighbors_singleton]
  have hV_stake : G.stake G.validators = 1 := by
    simp only [G, zeroSlackGraph, stake_eq_sum]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num
  have hS_stake : G.serviceStake 0 = 1 := by
    rw [serviceStake_eq, hN0]
    exact hV_stake
  have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
    intro s hs
    have hs0 : s = 0 := by simpa [G, zeroSlackGraph] using hs
    subst hs0
    linarith
  have hEL : G.SatisfiesEigenLayer := by
    rw [satisfiesEigenLayer_iff]
    intro v hv
    have hv' : v = 0 ∨ v = 1 := by simpa [G, zeroSlackGraph] using hv
    have hNv : G.validatorNeighbors {v} = {0} := by
      ext s
      rcases hv' with rfl | rfl <;> simp [G, zeroSlackGraph, mem_validatorNeighbors_singleton]
    rw [hNv, Finset.sum_singleton, hS_stake]
    rcases hv' with rfl | rfl <;> simp [G, zeroSlackGraph]
  have hsec : G.IsSecure := eigenLayer_secure G hpos hEL
  have hcoal : (G.deleteValidators {0}).IsAttackingCoalition {0} {1} := by
    refine isAttackingCoalition_of_neighbors_subset (by simp [G, zeroSlackGraph])
      (by simp [G, zeroSlackGraph]) fun s hs ↦ ?_
    have hs0 : s = 0 := Finset.mem_singleton.1 hs
    subst hs0
    rw [serviceNeighbors_deleteValidators, hN0]
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    omega
  have hval : (G.deleteValidators {0}).IsValidAttack {0} {1} := by
    rw [isValidAttack_iff]
    refine ⟨hcoal, ?_⟩
    rw [deleteValidators_profit, deleteValidators_stake, profit_singleton, stake_singleton]
    simp only [G, zeroSlackGraph, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    linarith
  exact ⟨hV_stake, hpos, hEL, hsec, hval⟩

/-- **Theorem (`thm:gn`, `main.tex:713-723`)**:
For any `0 < ε < 1`, there exists a restaking graph `G` with positive service and total stakes
that is secure and meets the EigenLayer condition `eq:EL`, yet satisfies `R_ψ(G) = 1` (and
`min 1 (literalWorstCaseLoss G ψ) = 1`) for every `ψ ≥ ε`. -/
theorem exists_eigenLayer_worstCaseLoss_eq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ G : RestakingGraph ℕ ℕ,
      0 < G.stake G.validators ∧
      (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
      G.IsSecure ∧
      G.SatisfiesEigenLayer ∧
      ∀ ψ, ε ≤ ψ → G.worstCaseLoss ψ = 1 ∧ min 1 (G.literalWorstCaseLoss ψ) = 1 := by
  let G := zeroSlackGraph ε hε0 hε1
  rcases zeroSlackGraph_props hε0 hε1 with ⟨hV_stake, hpos, hEL, hsec, hval⟩
  refine ⟨G, by linarith, hpos, hsec, hEL, fun ψ hψ ↦ ?_⟩
  have hψ0 : 0 ≤ ψ := hε0.le.trans hψ
  have hD : ({0} : Finset ℕ) ∈ G.shockSet ψ := by
    rw [mem_shockSet, hV_stake, div_one]
    refine ⟨by simp [G, zeroSlackGraph], ?_⟩
    simpa [G, zeroSlackGraph] using hψ
  have hcasc : (G.deleteValidators {0}).IsValidCascade [({0}, {1})] :=
    (isValidCascade_singleton_iff _ _ _).2 hval
  have hge_act : 1 ≤ G.worstCaseLoss ψ := by
    have h := G.le_worstCaseLoss_of_cascade hD hcasc
    have hsum : G.stake {0} + G.stake (cascadeValidators [({0}, {1})]) = 1 := by
      simp [G, zeroSlackGraph]
    rw [hsum, hV_stake, div_one] at h
    exact h
  have hle_act : G.worstCaseLoss ψ ≤ 1 := G.worstCaseLoss_le_one hψ0 (by linarith)
  have hge_lit : 1 ≤ G.literalWorstCaseLoss ψ :=
    hge_act.trans (G.worstCaseLoss_le_literalWorstCaseLoss hψ0)
  exact ⟨le_antisymm hle_act hge_act, min_eq_left hge_lit⟩

/-- Formalization note refutation for literal `eq:multiplier` (`main.tex:629,632,714,1069`):
because `literalWorstCaseLoss G ψ` is strictly increasing in `ψ ≥ 0`, no finite restaking graph
can satisfy `literalWorstCaseLoss G ψ = 1` for all `ψ ≥ ε`. -/
theorem not_exists_literalWorstCaseLoss_eq_one_for_ge {ιS : Type u} {ιV : Type v}
    [DecidableEq ιS] [DecidableEq ιV] {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ G : RestakingGraph ιS ιV, ∀ ψ, ε ≤ ψ → G.literalWorstCaseLoss ψ = 1 := by
  rintro ⟨G, hG⟩
  have h1 : G.literalWorstCaseLoss ε = 1 := hG ε le_rfl
  have h2 : G.literalWorstCaseLoss (ε + 1) = 1 := hG (ε + 1) (by linarith)
  have hlt : G.literalWorstCaseLoss ε < G.literalWorstCaseLoss (ε + 1) :=
    G.literalWorstCaseLoss_strictMono hε.le (by linarith)
  linarith

/-- Formalization note witness showing that for the paper's `thm:gn` graph (`main.tex:717-722`)
and any `ψ > ε`, the uncapped literal formula `eq:multiplier` strictly exceeds `1`. -/
theorem exists_eigenLayer_literalWorstCaseLoss_gt_one {ε ψ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hψ : ε < ψ) :
    ∃ G : RestakingGraph ℕ ℕ,
      G.IsSecure ∧ G.SatisfiesEigenLayer ∧ 1 < G.literalWorstCaseLoss ψ := by
  let G := zeroSlackGraph ε hε0 hε1
  rcases zeroSlackGraph_props hε0 hε1 with ⟨hV_stake, _, hEL, hsec, hval⟩
  have hD : ({0} : Finset ℕ) ∈ G.shockSet ψ := by
    rw [mem_shockSet, hV_stake, div_one]
    refine ⟨by simp [G, zeroSlackGraph], ?_⟩
    simpa [G, zeroSlackGraph] using hψ.le
  have hge := G.le_literalWorstCaseLoss_of_cascade hD
    ((isValidCascade_singleton_iff _ _ _).2 hval)
  have hB : G.stake (cascadeValidators [({0}, {1})]) = 1 - ε := by
    simp [G, zeroSlackGraph]
  rw [hB, hV_stake, div_one] at hge
  exact ⟨G, hsec, hEL, by linarith⟩

/-- Three-validator, one-service restaking graph from Theorem `thm:noslack` (`main.tex:735-741`)
with `σ_a = 1`, `σ_b = 1/γ - ε/ψ`, `σ_c = (1 - ψ + ε)/ψ - 1/γ`, and
`π_x = ((1 + 1/γ)ψ - ε) / ((1 + γ)ψ)`, valid when `0 < ψ`, `0 < γ`, `ε < ψ/γ`, and
`(1 + 1/γ)ψ - ε ≤ 1`. -/
noncomputable def noSlackGraph (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) : RestakingGraph ℕ ℕ where
  services := {0}
  validators := {0, 1, 2}
  edges := {(0, 0), (0, 1)}
  mem_services_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  mem_validators_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  pi := fun _ ↦ ((1 + 1 / γ) * ψ - ε) / (1 + γ) * (1 / ψ)
  sigma := fun v ↦
    if v = 0 then 1
    else if v = 1 then 1 / γ - ε / ψ
    else (1 - ψ + ε) / ψ - 1 / γ
  alpha := fun _ ↦ 1
  pi_nonneg := by
    intro _ _
    have hnum : 0 ≤ (1 + 1 / γ) * ψ - ε := by
      have : (1 / γ) * ψ = ψ / γ := by ring
      linarith
    positivity
  sigma_nonneg := by
    intro v _
    split_ifs with h0 h1
    · norm_num
    · have hdiv : ε / ψ < 1 / γ := by
        rw [div_lt_div_iff₀ hψ hγ]
        have := (lt_div_iff₀ hγ).1 hε_lt
        linarith
      linarith
    · have h1' : (1 - ψ + ε) / ψ - 1 / γ = (1 - ((1 + 1 / γ) * ψ - ε)) / ψ := by
        field_simp
        ring
      rw [h1']
      exact div_nonneg (by linarith) hψ.le
  alpha_pos := by intro _ _; norm_num
  alpha_le_one := by intro _ _; norm_num

/-- Services of `noSlackGraph` are `{0}`. -/
theorem noSlackGraph_services (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).services = {0} := by
  rfl

/-- Validators of `noSlackGraph` are `{0, 1, 2}`. -/
theorem noSlackGraph_validators (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).validators = {0, 1, 2} := by
  rfl

/-- Stake of validator `0` in `noSlackGraph` is `1`. -/
theorem noSlackGraph_sigma_zero (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).sigma 0 = 1 := by
  simp [noSlackGraph]

/-- Stake of validator `1` in `noSlackGraph` is `1 / γ - ε / ψ`. -/
theorem noSlackGraph_sigma_one (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).sigma 1 = 1 / γ - ε / ψ := by
  simp [noSlackGraph]

/-- Total stake of `noSlackGraph` equals `1 / ψ`. -/
theorem noSlackGraph_stake_validators (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).stake
      (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).validators = 1 / ψ := by
  simp only [noSlackGraph, stake_eq_sum]
  rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have h01 : (1 : ℕ) ≠ 0 := by decide
  have h02 : (2 : ℕ) ≠ 0 := by decide
  have h12 : (2 : ℕ) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h12]
  field_simp
  ring

/-- Service stake of service `0` in `noSlackGraph` equals `1 + 1 / γ - ε / ψ`. -/
theorem noSlackGraph_serviceStake_zero (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).serviceStake 0 = 1 + 1 / γ - ε / ψ := by
  let G := noSlackGraph ψ γ ε hψ hγ hε_lt h_ub
  have hN0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v
    simp [G, noSlackGraph, mem_serviceNeighbors_singleton]
  rw [serviceStake_eq, hN0, stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [noSlackGraph, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
  ring

/-- `noSlackGraph` satisfies the scaled EigenLayer condition `eq:ELslack`. -/
theorem noSlackGraph_satisfiesEigenLayerSlack (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    (noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).SatisfiesEigenLayerSlack γ := by
  let G := noSlackGraph ψ γ ε hψ hγ hε_lt h_ub
  have hS0 : G.serviceStake 0 = 1 + 1 / γ - ε / ψ :=
    noSlackGraph_serviceStake_zero ψ γ ε hψ hγ hε_lt h_ub
  have hdiv : ε / ψ < 1 / γ := by
    rw [div_lt_div_iff₀ hψ hγ]
    have := (lt_div_iff₀ hγ).1 hε_lt
    linarith
  have hS0_pos : 0 < 1 + 1 / γ - ε / ψ := by linarith
  rw [satisfiesEigenLayerSlack_iff]
  intro v hv
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G, noSlackGraph] using hv
  rcases hv' with rfl | rfl | rfl
  · have hN : G.validatorNeighbors {0} = {0} := by
      ext s; simp [G, noSlackGraph, mem_validatorNeighbors_singleton]
    rw [hN, Finset.sum_singleton, hS0]
    simp only [noSlackGraph, ↓reduceIte]
    have h1g : (1 + γ) ≠ 0 := by linarith
    have hnum_pos : 0 < (γ + 1) * ψ - γ * ε := by
      have := (lt_div_iff₀ hγ).1 hε_lt
      nlinarith
    have heq : (1 / (1 + 1 / γ - ε / ψ)) *
        ((1 + γ) * (((1 + 1 / γ) * ψ - ε) / (1 + γ) * (1 / ψ)) / 1) = 1 := by
      field_simp [hS0_pos.ne', h1g, hψ.ne', hγ.ne']
    linarith
  · have hN : G.validatorNeighbors {1} = {0} := by
      ext s; simp [G, noSlackGraph, mem_validatorNeighbors_singleton]
    rw [hN, Finset.sum_singleton, hS0]
    simp only [noSlackGraph, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    have h1g : (1 + γ) ≠ 0 := by linarith
    have hnum_pos : 0 < ψ * (γ + 1) - γ * ε := by
      have := (lt_div_iff₀ hγ).1 hε_lt
      nlinarith
    have heq : ((1 / γ - ε / ψ) / (1 + 1 / γ - ε / ψ)) *
        ((1 + γ) * (((1 + 1 / γ) * ψ - ε) / (1 + γ) * (1 / ψ)) / 1) = 1 / γ - ε / ψ := by
      field_simp [hS0_pos.ne', h1g, hψ.ne', hγ.ne']
    linarith
  · have hN : G.validatorNeighbors {2} = ∅ := by
      ext s; simp [G, noSlackGraph, mem_validatorNeighbors_singleton]
    rw [hN, Finset.sum_empty]
    exact G.sigma_nonneg hv

/-- After shock `D = {0}` in `noSlackGraph`, `({0}, {1})` is a stable (hence valid) attack
(`main.tex:765-774,958`). -/
theorem noSlackGraph_attack_stable (ψ γ ε : ℝ) (hψ : 0 < ψ) (hγ : 0 < γ) (hε : 0 < ε)
    (hε_lt : ε < ψ / γ) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    ((noSlackGraph ψ γ ε hψ hγ hε_lt h_ub).deleteValidators {0}).IsStableAttack {0} {1} := by
  let G := noSlackGraph ψ γ ε hψ hγ hε_lt h_ub
  have hN0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, noSlackGraph, mem_serviceNeighbors_singleton]
  have hN0_del : (G.deleteValidators {0}).serviceNeighbors {0} = {1} := by
    rw [serviceNeighbors_deleteValidators, hN0]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsb_pos : 0 < 1 / γ - ε / ψ := by
    have hdiv : ε / ψ < 1 / γ := by
      rw [div_lt_div_iff₀ hψ hγ]
      have := (lt_div_iff₀ hγ).1 hε_lt
      linarith
    linarith
  have hcoal : (G.deleteValidators {0}).IsAttackingCoalition {0} {1} := by
    refine isAttackingCoalition_of_neighbors_subset (by simp [G, noSlackGraph])
      (by simp [G, noSlackGraph]) fun s hs ↦ ?_
    have hs0 : s = 0 := Finset.mem_singleton.1 hs
    subst hs0
    rw [hN0_del]
  have hprof_gt : (G.deleteValidators {0}).stake {1} < (G.deleteValidators {0}).profit {0} := by
    rw [deleteValidators_stake, deleteValidators_profit, stake_singleton, profit_singleton]
    simp only [G, noSlackGraph, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hdiff : ((1 + 1 / γ) * ψ - ε) / (1 + γ) * (1 / ψ) - (1 / γ - ε / ψ) =
        γ * ε / ((1 + γ) * ψ) := by
      have h1g : (1 + γ) ≠ 0 := by linarith
      field_simp [h1g, hγ.ne', hψ.ne']
      ring
    have hpos : 0 < γ * ε / ((1 + γ) * ψ) := by positivity
    linarith
  have hval : (G.deleteValidators {0}).IsValidAttack {0} {1} :=
    (isValidAttack_iff _ _ _).2 ⟨hcoal, hprof_gt⟩
  rw [isStableAttack_iff]
  refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
  have hA'ne : A'.Nonempty := hval'.services_nonempty
  have hA'eq : A' = {0} := by
    rcases Finset.subset_singleton_iff.1 hA' with h0 | h1
    · exact absurd h0 hA'ne.ne_empty
    · exact h1
  subst hA'eq
  rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
  · exfalso
    have hth := hval'.coalition.threshold (Finset.mem_singleton_self 0)
    rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN0_del, deleteValidators_stake,
      stake_singleton, deleteValidators_alpha] at hth
    simp only [noSlackGraph, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, one_mul] at hth
    linarith
  · exact absurd rfl hne

/-- Zero-profit restaking graph achieving actual stake loss `min 1 ψ` via the empty cascade, used
for the degenerate branch `ψ / γ ≤ ε` in Theorem `thm:noslack` and Corollary `cor:localtight`. -/
noncomputable def zeroProfitGraph (ψ : ℝ) (hψ : 0 < ψ) : RestakingGraph ℕ ℕ where
  services := {0}
  validators := if ψ ≤ 1 then {0, 1} else {0}
  edges := {(0, 0)}
  mem_services_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    exact h.1
  mem_validators_of_mem_edges := by
    intro s v h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    split_ifs <;> simp
  pi := fun _ ↦ 0
  sigma := fun v ↦
    if ψ ≤ 1 then (if v = 0 then ψ else 1 - ψ) else 1
  alpha := fun _ ↦ 1
  pi_nonneg := by intro _ _; norm_num
  sigma_nonneg := by
    intro v _
    split_ifs <;> linarith
  alpha_pos := by intro _ _; norm_num
  alpha_le_one := by intro _ _; norm_num

/-- Properties of `zeroProfitGraph ψ`: total stake is `1`, service `0` has positive stake, both
global and full-coalition local EigenLayer conditions hold, and `{0} ∈ 𝔻_ψ(G)` has stake
`min 1 ψ`. -/
theorem zeroProfitGraph_props {ψ γ : ℝ} (hψ : 0 < ψ) :
    let G := zeroProfitGraph ψ hψ
    G.stake G.validators = 1 ∧
    (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
    G.SatisfiesEigenLayerSlack γ ∧
    G.SatisfiesLocalEigenLayer G.services γ ∧
    ({0} : Finset ℕ) ∈ G.shockSet ψ ∧
    min 1 ψ ≤ G.stake {0} / G.stake G.validators := by
  let G := zeroProfitGraph ψ hψ
  have hV : G.stake G.validators = 1 := by
    simp only [G, zeroProfitGraph, stake_eq_sum]
    split_ifs with hle
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      ring
    · simp
  have hN0 : G.serviceNeighbors {0} = {0} := by
    ext v
    simp [G, zeroProfitGraph, mem_serviceNeighbors_singleton]
  have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
    intro s hs
    have hs0 : s = 0 := by simpa [G, zeroProfitGraph] using hs
    subst hs0
    rw [serviceStake_eq, hN0, stake_singleton]
    simp only [G, zeroProfitGraph]
    split_ifs <;> linarith
  have hEL : G.SatisfiesEigenLayerSlack γ := by
    rw [satisfiesEigenLayerSlack_iff]
    intro v hv
    have hzero : ∀ s ∈ G.validatorNeighbors {v},
        (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.alpha s) = 0 := by
      intro s _
      simp [G, zeroProfitGraph]
    rw [Finset.sum_eq_zero hzero]
    exact G.sigma_nonneg hv
  have hLoc : G.SatisfiesLocalEigenLayer G.services γ := by
    rw [satisfiesLocalEigenLayer_iff]
    intro v hv _
    have hzero : ∀ s ∈ G.validatorNeighbors {v},
        (G.sigma v / G.serviceStake s) *
          ((1 + γ) * G.pi s / G.effectiveAlpha G.services s) = 0 := by
      intro s _
      simp [G, zeroProfitGraph]
    rw [Finset.sum_eq_zero hzero]
    exact G.sigma_nonneg (G.serviceNeighbors_subset_validators G.services hv)
  have hD : ({0} : Finset ℕ) ∈ G.shockSet ψ := by
    rw [mem_shockSet, hV, div_one]
    refine ⟨?_, ?_⟩
    · simp only [G, zeroProfitGraph]
      split_ifs <;> simp
    · simp only [stake_singleton, G, zeroProfitGraph]
      split_ifs with hle <;> linarith
  have hmin : min 1 ψ ≤ G.stake {0} / G.stake G.validators := by
    rw [hV, div_one, stake_singleton]
    simp only [G, zeroProfitGraph]
    split_ifs with hle
    · simp [min_eq_right hle]
    · simp [min_eq_left (le_of_not_ge hle)]
  exact ⟨hV, hpos, hEL, hLoc, hD, hmin⟩

/-- **Theorem (`thm:noslack`, `main.tex:727-779`)**:
For any `ψ, γ, ε > 0` with `(1 + 1 / γ) * ψ - ε ≤ 1` (generalizing `eq:nontrivial` by dropping
the redundant lower bound `0 ≤ (1 + 1 / γ) * ψ - ε`), there exists a restaking graph `G` with
positive service and total stakes satisfying `eq:ELslack` such that
`R_ψ(G) ≥ (1 + 1 / γ) * ψ - ε` (under both `worstCaseLoss` and `literalWorstCaseLoss`). -/
theorem exists_eigenLayerSlack_worstCaseLoss_ge {ψ γ ε : ℝ}
    (hψ : 0 < ψ) (hγ : 0 < γ) (hε : 0 < ε) (h_ub : (1 + 1 / γ) * ψ - ε ≤ 1) :
    ∃ G : RestakingGraph ℕ ℕ,
      0 < G.stake G.validators ∧
      (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
      G.SatisfiesEigenLayerSlack γ ∧
      (1 + 1 / γ) * ψ - ε ≤ G.worstCaseLoss ψ ∧
      (1 + 1 / γ) * ψ - ε ≤ G.literalWorstCaseLoss ψ := by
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
    have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
      intro s hs
      have hs0 : s = 0 := by simpa [G, noSlackGraph] using hs
      subst hs0
      linarith
    have hD : ({0} : Finset ℕ) ∈ G.shockSet ψ := by
      rw [mem_shockSet, hV]
      refine ⟨by simp [G, noSlackGraph], ?_⟩
      simp only [stake_singleton, G, noSlackGraph, ↓reduceIte, one_div_one_div, le_refl]
    have hcasc : (G.deleteValidators {0}).IsValidCascade [({0}, {1})] :=
      (isValidCascade_singleton_iff _ _ _).2 hst.valid
    have hge_act : (1 + 1 / γ) * ψ - ε ≤ G.worstCaseLoss ψ := by
      have h := G.le_worstCaseLoss_of_cascade hD hcasc
      have hnum : (G.stake {0} + G.stake (cascadeValidators [({0}, {1})])) /
          G.stake G.validators = (1 + 1 / γ) * ψ - ε := by
        rw [hV]
        simp only [cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty,
          stake_singleton, G, noSlackGraph, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        field_simp [hψ.ne', hγ.ne']
        ring
      rwa [hnum] at h
    exact ⟨G, by rw [hV]; positivity, hpos, hEL, hge_act,
      hge_act.trans (G.worstCaseLoss_le_literalWorstCaseLoss hψ.le)⟩
  · rcases zeroProfitGraph_props (γ := γ) hψ with ⟨hV, hpos, hEL, _, hD, hmin⟩
    let G := zeroProfitGraph ψ hψ
    have hψ_ge : (1 + 1 / γ) * ψ - ε ≤ ψ := by
      have hle : ψ / γ ≤ ε := le_of_not_gt hε_lt
      have : (1 / γ) * ψ = ψ / γ := by ring
      linarith
    have hmin_ge : (1 + 1 / γ) * ψ - ε ≤ min 1 ψ := le_min h_ub hψ_ge
    have hge_act : (1 + 1 / γ) * ψ - ε ≤ G.worstCaseLoss ψ := by
      have h := G.le_worstCaseLoss_of_cascade hD (isValidCascade_nil _)
      rw [cascadeValidators_nil, G.stake_empty, add_zero] at h
      exact hmin_ge.trans (hmin.trans h)
    exact ⟨G, by linarith, hpos, hEL, hge_act,
      hge_act.trans (G.worstCaseLoss_le_literalWorstCaseLoss hψ.le)⟩

end LowerBounds

end Papers.arxiv_2407_21785
