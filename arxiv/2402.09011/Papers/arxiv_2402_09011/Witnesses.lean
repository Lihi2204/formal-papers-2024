module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.ArboricityConsequences
public import Papers.arxiv_2402_09011.DirectedApprox
public import Papers.arxiv_2402_09011.CycleLowerBound

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate finite graphs (`K₄` with arboricity `2` and
distinct positive weights `1, 2, 3, 4`, and a 4-vertex tournament/digraph with out-degree `2`
whose underlying graph is `K₄`) verifying joint satisfiability of every main theorem's hypotheses
in `Papers.arxiv_2402_09011` without degenerate `0`/`∅`/`Subsingleton` inputs.

## Main definitions

* `witnessK4`, `witnessWeights`, `witnessDigraph`: concrete non-degenerate 4-vertex undirected and
  directed graph instances.

## Main results

* `witness_arboricity_theorems`: jointly satisfies and instantiates Theorems 4.1, 4.2, 4.3, 4.7,
  4.8, 4.9 (exact and general), and 4.10 on `K₄` with weights `v ↦ v + 1`.
* `witness_directed_theorem`: jointly satisfies and instantiates Theorem 5.1 on `witnessDigraph`
  with out-degree `2`.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section ConcreteWitnesses

/-- The complete graph `K₄` on `Fin 4` (6 edges, maximum degree `3`, arboricity `2`). -/
@[expose] def witnessK4 : SimpleGraph (Fin 4) := ⊤

instance instDecidableRelWitnessK4 : DecidableRel witnessK4.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- Strictly positive distinct vertex weights `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4`. -/
@[expose] def witnessWeights : Fin 4 → ℝ := fun v => (v.1 : ℝ) + 1

/-- A 4-vertex directed graph with 6 directed edges (`0→1, 0→2, 1→2, 1→3, 2→3, 3→0`), out-degrees
`(2, 2, 1, 1) ≤ 2`, and underlying undirected graph `K₄`. -/
@[expose] def witnessDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

instance instDecidableRelWitnessDigraph : DecidableRel witnessDigraph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

theorem witnessK4_maxDegree_le : witnessK4.maxDegree ≤ 3 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : witnessK4.neighborFinset v ⊆ Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_erase]
    exact ⟨((witnessK4.mem_neighborFinset v u).1 hu).ne', Finset.mem_univ u⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

theorem witnessK4_arboricity_le_two : arboricity witnessK4 ≤ 2 := by
  -- Decompose `K₄` into two edge-disjoint Hamiltonian paths: `0-1-2-3` and `1-3-0-2`.
  let P₁ : SimpleGraph (Fin 4) := pathGraph 4
  let P₂ : SimpleGraph (Fin 4) :=
    { Adj := fun u v =>
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun u v h => by rcases h with h | h | h | h | h | h <;> simp [h]⟩
      loopless := ⟨fun u h => by
        fin_cases u <;> simp at h⟩ }
  have hP₁ : arboricity P₁ ≤ 1 := arboricity_pathGraph_le_one 4
  have hP₂ : arboricity P₂ ≤ 1 := by
    let c₂ : Fin 4 → ℕ := ![2, 0, 3, 1]
    refine arboricity_le_of_acyclic_outdeg (c := c₂) (fun u v huv => by
      fin_cases u <;> fin_cases v <;> simp [P₂, c₂] at huv ⊢) fun v => ?_
    refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ => ?_
    obtain ⟨h1, hlt1⟩ := mem_largerNeighbors.1 hu₁
    obtain ⟨h2, hlt2⟩ := mem_largerNeighbors.1 hu₂
    fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp [P₂, c₂] at h1 h2 hlt1 hlt2 ⊢
  have hle : witnessK4 ≤ P₁ ⊔ P₂ := by
    intro u v huv
    change u ≠ v at huv
    fin_cases u <;> fin_cases v <;> simp [P₁, P₂, pathGraph_adj] at huv ⊢
  exact (arboricity_mono hle).trans ((arboricity_sup_le P₁ P₂).trans (Nat.add_le_add hP₁ hP₂))

theorem witnessDigraph_outDegree : HasOutDegreeBound witnessDigraph 2 :=
  ⟨fun v => by fin_cases v <;> decide, fun v => by fin_cases v <;> decide⟩

theorem witnessWeights_nonneg : ∀ v : Fin 4, 0 ≤ witnessWeights v := by
  intro v; dsimp only [witnessWeights]; positivity

/-- Joint non-vacuity witness instantiating every main Section 4 theorem (Theorems 4.1, 4.2, 4.3,
4.7, 4.8, 4.9 in both exact and general regimes, and Theorem 4.10) on the non-degenerate 4-vertex
complete graph `K₄` (`arboricity ≤ 2`, `maxDegree ≤ 3`, distinct weights `1, 2, 3, 4`). -/
theorem witness_arboricity_theorems :
    (∃ X₁ : Finset (Fin 4), IsApproxMWIS witnessK4 witnessWeights 4 X₁) ∧
    (∃ X₂ : Finset (Fin 4), IsApproxMWIS witnessK4 witnessWeights 32 X₂) ∧
    (∃ X₃ : Finset (Fin 4), IsApproxMWIS witnessK4 witnessWeights (8 ^ 2 * 2) X₃) ∧
    (∃ X₄ : Finset (Fin 4), IsApproxMWIS witnessK4 witnessWeights (3 * (1 + 1 / 2)) X₄) ∧
    (∃ X₅ : Finset (Fin 4), IsApproxMWIS witnessK4 witnessWeights ((2 : ℝ) ^ (1 + 3 : ℝ)) X₅) ∧
    (∃ X₆ : Finset (Fin 4),
      IsApproxMWIS witnessK4 witnessWeights (((256 ^ 4 : ℕ) : ℝ) ^ (1 - (3 / 4 : ℝ) / 2)) X₆) := by
  have h1 := theorem_simple_arboricity witnessK4 (α := 2) (N := 4) (by omega)
    witnessK4_arboricity_le_two (ε := 1 / 4) (by norm_num) id Function.injective_id witnessWeights
  have hfl : (Nat.floor ((2 + (1 / 4 : ℝ)) * (2 : ℕ)) : ℝ) = 4 := by
    have h4 : Nat.floor ((2 + (1 / 4 : ℝ)) * (2 : ℕ)) = 4 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    exact_mod_cast h4
  have h2 := tradeOffAlpha_linearColoring witnessK4 (α := 2) (N := 4) (by omega)
    witnessK4_arboricity_le_two (ε := 1 / 4) (by norm_num) id Function.injective_id witnessWeights
  have h3 := lemma_template witnessK4 (α := 2) (N := 4) (k := 2) (by omega)
    witnessK4_arboricity_le_two (by omega) id Function.injective_id witnessWeights
    witnessWeights_nonneg
  have h4 := theorem_delta_epsilon witnessK4 (α := 2) (Δ := 3) (N := 4) (by omega)
    witnessK4_arboricity_le_two witnessK4_maxDegree_le (by omega)
    (τ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num)
    id Function.injective_id witnessWeights witnessWeights_nonneg
  have h5 := theorem_one_plus_tau_exact witnessK4 (α := 2) (N := 4)
    witnessK4_arboricity_le_two (τ := 3) (by norm_num) (by norm_num)
    id Function.injective_id witnessWeights witnessWeights_nonneg
  have h6 := theorem_delta_conditional witnessK4 (α := 256) (Δ := 256 ^ 4) (N := 4) (by omega)
    (witnessK4_arboricity_le_two.trans (by omega))
    (c := 3 / 4) (by norm_num) (by norm_num)
    (by
      have hΔ : ((256 ^ 4 : ℕ) : ℝ) = (256 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [hΔ, ← Real.rpow_mul (by norm_num)]
      norm_num)
    id Function.injective_id witnessWeights witnessWeights_nonneg
  have h6_exact := h6.2.2 (by
    have h2 : (6 : ℝ) * (1 - 3 / 4) / (3 / 4) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
    norm_num)
  refine ⟨?_, ?_, ⟨_, h3.2.2.1⟩, ⟨_, h4.2⟩, ⟨_, h5.2.2.2⟩, ⟨_, h6_exact⟩⟩
  · have h1' := h1.2.2.1
    rw [hfl] at h1'
    exact ⟨_, h1'⟩
  · have h2_eq : 2 * ((beThreshold (2 : ℕ) (1 / 4) : ℕ) : ℝ) ^ 2 = 32 := by
      rw [beThreshold_eq_floor, hfl]
      norm_num
    have h2' := h2.2
    rw [h2_eq] at h2'
    exact ⟨_, h2'⟩

/-- Joint non-vacuity witness instantiating Theorem 5.1 (`theorem_directed_approximation`) on the
non-degenerate 4-vertex directed graph `witnessDigraph` (`HasOutDegreeBound witnessDigraph 2`). -/
theorem witness_directed_theorem :
    ∃ X' : Finset (Fin 4),
      IsApproxMWIS (digraphUndirected witnessDigraph) witnessWeights (2 * (2 : ℝ) ^ 2) X' := by
  have h := theorem_directed_approximation witnessDigraph (N := 4) (d := 2) (by omega)
    witnessDigraph_outDegree id Function.injective_id witnessWeights
  exact ⟨_, h.2.2⟩

/-- Witness that the `α = 1` impossibility theorem (`not_exists_exact_mwis_tree_local`) and the
`[CzygrinowHW08]` `Ω(log* n)` lower bound (`czygrinow_hw_lower_bound`) apply cleanly to concrete
non-degenerate instances. -/
theorem witness_lower_bounds :
    arboricity (pathGraph 9) ≤ 1 ∧
    (¬ ∃ (N₁ : ℕ) (A : ∀ _n : ℕ, Cslib.Distributed.OrientedCycle.Algorithm ℕ Unit Bool),
      ∀ n ≥ N₁, FindsCycleIndepSet (A n) n 1 (2 * Nat.logStar n)) := by
  refine ⟨arboricity_pathGraph_le_one 9, ?_⟩
  exact czygrinow_hw_lower_bound (S := fun _ => Unit) 2 (by omega) (fun _ => 1) (fun _ => le_rfl)
    ⟨Nat.twoTower (39 + 1), fun n hn => by
      have h40 : 40 ≤ Nat.logStar n := by
        by_contra hlt
        have hle : Nat.logStar n ≤ 39 := by omega
        have h1 : n ≤ Nat.twoTower 39 :=
          (Nat.le_twoTower_logStar n).trans (by
            have hmono : ∀ a b, a ≤ b → Nat.twoTower a ≤ Nat.twoTower b := by
              intro a b hab
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
              clear hab
              induction d with
              | zero => exact le_rfl
              | succ d ihd => exact ihd.trans Nat.lt_two_pow_self.le
            exact hmono _ _ hle)
        have h2 : ∀ k, Nat.twoTower k < Nat.twoTower (k + 1) := fun _ => Nat.lt_two_pow_self
        have := h2 39
        omega
      omega⟩

end ConcreteWitnesses

end Papers.arxiv_2402_09011
