module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yang Hung, Chih-Ya Shen, "Efficient
   Processing of Subsequent Densest Subgraph Query", arXiv:2402.18883,
   https://arxiv.org/abs/2402.18883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18883.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Disproofs of Lemmas 3–4 and Theorem 2 (`arXiv:2402.18883`)

This module constructs explicit finite heterogeneous similarity graphs (complete topology `E = ⊤`,
all similarity edge weights in `(0, 1]`) formally disproving Lemma 3 (`\label{positive_delta_s}`,
`main.tex:350-356`), Lemma 4 (`\label{negative_delta_s}`, `main.tex:358-363`), and Theorem 2
(`main.tex:365-370`) of Chia-Yang Hung and Chih-Ya Shen,
*Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`, `main.tex`).

## Main results

- `not_lemma_positive_delta_s`: refutation of Lemma 3 (`\label{positive_delta_s}`, `Δs > 0`).
- `not_lemma_negative_delta_s`: refutation of Lemma 4 (`\label{negative_delta_s}`, `Δs < 0`).
- `not_theorem_dynamic_similarity`: refutation of Theorem 2 (`main.tex:365-370`, arbitrary `Δs`).
-/

public section

open Finset

namespace Papers.arxiv_2402_18883

/-! ### 1. Disproof of Lemma 3 (`\label{positive_delta_s}`, `main.tex:350-356`) -/

section PosDeltaS

/-- Vertex type `Fin 4 ⊕ Fin 20 ⊕ Fin 10` (34 vertices) for the Lemma 3 counterexample. -/
abbrev PosSimV : Type := Fin 4 ⊕ Fin 20 ⊕ Fin 10

/-- The two disjoint matching edges `(0, 1)` and `(2, 3)` inside block `A` (`Fin 4`). -/
private def posSimPair (a b : Fin 4) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 2 && b == 3) || (a == 3 && b == 2)

private theorem posSimPair_symm (a b : Fin 4) : posSimPair a b = posSimPair b a := by
  revert a b; decide

private theorem posSimPair_self (a : Fin 4) : posSimPair a a = false := by
  revert a; decide

/-- Block `A` (4 vertices) of `posDeltaSGraph`. -/
def posBlockA : Finset PosSimV :=
  Finset.univ.map Function.Embedding.inl

/-- Block `B` (20 vertices) of `posDeltaSGraph`. -/
def posBlockB : Finset PosSimV :=
  Finset.univ.map (Function.Embedding.inl.trans Function.Embedding.inr)

/-- Block `C` (10 vertices) of `posDeltaSGraph`. -/
def posBlockC : Finset PosSimV :=
  Finset.univ.map (Function.Embedding.inr.trans Function.Embedding.inr)

/-- Explicit 34-vertex heterogeneous similarity graph (`E = ⊤`, all weights in `(0, 1]`) refuting
Lemma 3 (`\label{positive_delta_s}`, `main.tex:350-356`). -/
noncomputable def posDeltaSGraph : SimilarityGraph PosSimV where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl a₁, .inl a₂ => if posSimPair a₁ a₂ then 7 / 10 else 0
    | .inl _, .inr (.inl _) => 1 / 2
    | .inr (.inl _), .inl _ => 1 / 2
    | .inr (.inl b₁), .inr (.inl b₂) => if b₁ ≠ b₂ then 1 / 2 else 0
    | .inr (.inr c₁), .inr (.inr c₂) => if c₁ ≠ c₂ then 4 / 5 else 0
    | _, _ => 0
  weight_nonneg u v := by
    rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl a =>
      cases v with
      | inl a' => dsimp only; rw [posSimPair_symm]
      | inr v' => cases v' <;> rfl
    | inr u' =>
      cases u' with
      | inl b =>
        cases v with
        | inl a' => rfl
        | inr v' =>
          cases v' with
          | inl b' => dsimp only; by_cases hne : b = b' <;> simp [hne, ne_comm]
          | inr c' => rfl
      | inr c =>
        cases v with
        | inl a' => rfl
        | inr v' =>
          cases v' with
          | inl b' => rfl
          | inr c' => dsimp only; by_cases hne : c = c' <;> simp [hne, ne_comm]
  weight_self v := by
    rcases v with a | (b | c)
    · simp [posSimPair_self]
    · simp
    · simp

private theorem mem_posBlockA {x : PosSimV} : x ∈ posBlockA ↔ ∃ a : Fin 4, x = .inl a := by
  simp only [posBlockA, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
    eq_comm]

private theorem mem_posBlockB {x : PosSimV} :
    x ∈ posBlockB ↔ ∃ b : Fin 20, x = .inr (.inl b) := by
  simp only [posBlockB, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply, eq_comm]

private theorem mem_posBlockC {x : PosSimV} :
    x ∈ posBlockC ↔ ∃ c : Fin 10, x = .inr (.inr c) := by
  simp only [posBlockC, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, eq_comm]

private theorem card_posBlockA : posBlockA.card = 4 := by simp [posBlockA]
private theorem card_posBlockB : posBlockB.card = 20 := by simp [posBlockB]
private theorem card_posBlockC : posBlockC.card = 10 := by simp [posBlockC]

private theorem disjoint_posA_B : Disjoint posBlockA posBlockB := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨_, rfl⟩ := mem_posBlockA.mp hxA
  obtain ⟨_, h⟩ := mem_posBlockB.mp hxB
  cases h

private theorem disjoint_posA_C : Disjoint posBlockA posBlockC := by
  rw [Finset.disjoint_left]
  intro x hxA hxC
  obtain ⟨_, rfl⟩ := mem_posBlockA.mp hxA
  obtain ⟨_, h⟩ := mem_posBlockC.mp hxC
  cases h

private theorem disjoint_posB_C : Disjoint posBlockB posBlockC := by
  rw [Finset.disjoint_left]
  intro x hxB hxC
  obtain ⟨_, rfl⟩ := mem_posBlockB.mp hxB
  obtain ⟨_, h⟩ := mem_posBlockC.mp hxC
  cases h

private theorem union_posBlocks :
    posBlockA ∪ posBlockB ∪ posBlockC = (Finset.univ : Finset PosSimV) := by
  ext x
  simp only [Finset.mem_union, mem_posBlockA, mem_posBlockB, mem_posBlockC, Finset.mem_univ,
    iff_true]
  rcases x with a | (b | c)
  · exact Or.inl (Or.inl ⟨a, rfl⟩)
  · exact Or.inl (Or.inr ⟨b, rfl⟩)
  · exact Or.inr ⟨c, rfl⟩

private theorem posPartner (a : Fin 4) : ∃ a' : Fin 4, a' ≠ a ∧ posSimPair a' a = true := by
  fin_cases a
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

private theorem posGraph_simFiltered_univ :
    simFiltered posDeltaSGraph Finset.univ (1 / 10) = Finset.univ := by
  ext x
  simp only [mem_simFiltered, Finset.mem_univ, true_and, iff_true]
  rcases x with a | (b | c)
  · obtain ⟨a', hne, hp⟩ := posPartner a
    refine ⟨.inl a', by simp [hne], ?_⟩
    simp only [posDeltaSGraph, hp, ↓reduceIte]
    norm_num
  · refine ⟨.inl 0, by simp, ?_⟩
    simp only [posDeltaSGraph]
    norm_num
  · have hex : ∃ c' : Fin 10, c' ≠ c := by
      by_cases h0 : c = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun h ↦ h0 h.symm⟩
    obtain ⟨c', hne⟩ := hex
    refine ⟨.inr (.inr c'), by simp [hne], ?_⟩
    simp only [posDeltaSGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num

private theorem posGraph_lowSimNodes :
    lowSimNodes posDeltaSGraph Finset.univ (1 / 10 + 1 / 2) = posBlockB := by
  ext x
  rw [mem_lowSimNodes, mem_posBlockB]
  rcases x with a | (b | c)
  · constructor
    · rintro ⟨_, hall⟩
      obtain ⟨a', _, hp⟩ := posPartner a
      have hle := hall (.inl a') (Finset.mem_univ _)
      simp only [posDeltaSGraph, hp, ↓reduceIte] at hle
      linarith
    · rintro ⟨_, h⟩; cases h
  · constructor
    · intro _; exact ⟨b, rfl⟩
    · rintro _
      refine ⟨Finset.mem_univ _, fun u _ ↦ ?_⟩
      rcases u with a' | (b' | c') <;> dsimp only [posDeltaSGraph] <;> (try split_ifs) <;> norm_num
  · constructor
    · rintro ⟨_, hall⟩
      have hex : ∃ c' : Fin 10, c' ≠ c := by
        by_cases h0 : c = 0
        · exact ⟨1, by omega⟩
        · exact ⟨0, fun h ↦ h0 h.symm⟩
      obtain ⟨c', hne⟩ := hex
      have hle := hall (.inr (.inr c')) (Finset.mem_univ _)
      simp only [posDeltaSGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hle
      linarith
    · rintro ⟨_, h⟩; cases h

private theorem posGraph_weight_AB_C_zero {u v : PosSimV}
    (hu : u ∈ posBlockA ∪ posBlockB) (hv : v ∈ posBlockC) :
    posDeltaSGraph.weight u v = 0 := by
  rw [Finset.mem_union, mem_posBlockA, mem_posBlockB] at hu
  obtain ⟨c, rfl⟩ := mem_posBlockC.mp hv
  rcases hu with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

private theorem posGraph_weight_C {u v : PosSimV} (hu : u ∈ posBlockC) (hv : v ∈ posBlockC)
    (hne : u ≠ v) : posDeltaSGraph.weight u v = 4 / 5 := by
  obtain ⟨c, rfl⟩ := mem_posBlockC.mp hu
  obtain ⟨c', rfl⟩ := mem_posBlockC.mp hv
  have hc : c ≠ c' := fun h ↦ hne (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h)
  simp [posDeltaSGraph, hc]

private theorem posGraph_totalWeight_A :
    totalWeight posDeltaSGraph posBlockA = 7 / 5 := by
  have hcut : cutWeight posDeltaSGraph posBlockA posBlockA = 14 / 5 := by
    rw [cutWeight_eq_sum]
    simp only [posBlockA, Finset.sum_map, Function.Embedding.inl_apply, posDeltaSGraph,
      Fin.sum_univ_four, posSimPair]
    norm_num
  rw [totalWeight_eq_half_cutWeight, hcut]
  norm_num

private theorem posGraph_avg_A :
    avgSimilarity posDeltaSGraph posBlockA = 7 / 20 := by
  rw [avgSimilarity_eq_div, posGraph_totalWeight_A, card_posBlockA]
  norm_num

private theorem posGraph_totalWeight_B :
    totalWeight posDeltaSGraph posBlockB = 95 := by
  have hunif : ∀ u ∈ posBlockB, ∀ v ∈ posBlockB, u ≠ v → posDeltaSGraph.weight u v = 1 / 2 := by
    intro u hu v hv hne
    obtain ⟨b, rfl⟩ := mem_posBlockB.mp hu
    obtain ⟨b', rfl⟩ := mem_posBlockB.mp hv
    have hb : b ≠ b' := fun h ↦ hne (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h)
    simp [posDeltaSGraph, hb]
  rw [totalWeight_eq_of_uniform posDeltaSGraph hunif, card_posBlockB]
  norm_num

private theorem posGraph_cut_A_B :
    cutWeight posDeltaSGraph posBlockA posBlockB = 40 := by
  rw [cutWeight_eq_sum]
  have hinner : ∀ u ∈ posBlockA, ∑ v ∈ posBlockB, posDeltaSGraph.weight u v = 10 := by
    intro u hu
    obtain ⟨a, rfl⟩ := mem_posBlockA.mp hu
    have hcongr : ∑ v ∈ posBlockB, posDeltaSGraph.weight (.inl a) v =
        ∑ _v ∈ posBlockB, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨b, rfl⟩ := mem_posBlockB.mp hv
      rfl
    rw [hcongr, Finset.sum_const, card_posBlockB, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_posBlockA, nsmul_eq_mul]
  norm_num

private theorem posGraph_totalWeight_AB :
    totalWeight posDeltaSGraph (posBlockA ∪ posBlockB) = 682 / 5 := by
  rw [totalWeight_union_of_disjoint posDeltaSGraph disjoint_posA_B,
    posGraph_totalWeight_A, posGraph_totalWeight_B, posGraph_cut_A_B]
  norm_num

private theorem posGraph_avg_AB :
    avgSimilarity posDeltaSGraph (posBlockA ∪ posBlockB) = 341 / 60 := by
  have hcard : (posBlockA ∪ posBlockB).card = 24 := by
    rw [Finset.card_union_of_disjoint disjoint_posA_B, card_posBlockA, card_posBlockB]
  rw [avgSimilarity_eq_div, posGraph_totalWeight_AB, hcard]
  norm_num

private theorem posGraph_totalWeight_C :
    totalWeight posDeltaSGraph posBlockC = 36 := by
  rw [totalWeight_eq_of_uniform posDeltaSGraph (c := 4 / 5)
    (fun _ hu _ hv hne ↦ posGraph_weight_C hu hv hne), card_posBlockC]
  norm_num

private theorem posGraph_avg_C :
    avgSimilarity posDeltaSGraph posBlockC = 18 / 5 := by
  rw [avgSimilarity_eq_div, posGraph_totalWeight_C, card_posBlockC]
  norm_num

private theorem posGraph_feasible_A_new :
    IsDCMSPFeasible posDeltaSGraph (1 / 10 + 1 / 2) 3 posBlockA := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_posBlockA]; omega, fun v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_posBlockA.mp hv
  obtain ⟨a', hne, hp⟩ := posPartner a
  refine ⟨.inl a', mem_posBlockA.mpr ⟨a', rfl⟩, by simp [hne], ?_⟩
  simp only [posDeltaSGraph, hp, ↓reduceIte]
  norm_num

private theorem posGraph_feasible_AB_old :
    IsDCMSPFeasible posDeltaSGraph (1 / 10) 3 (posBlockA ∪ posBlockB) := by
  rw [isDCMSPFeasible_iff]
  have hcard : (posBlockA ∪ posBlockB).card = 24 := by
    rw [Finset.card_union_of_disjoint disjoint_posA_B, card_posBlockA, card_posBlockB]
  refine ⟨by omega, fun v hv ↦ ?_⟩
  rcases Finset.mem_union.mp hv with hvA | hvB
  · obtain ⟨a, rfl⟩ := mem_posBlockA.mp hvA
    obtain ⟨a', hne, hp⟩ := posPartner a
    refine ⟨.inl a', Finset.mem_union_left posBlockB (mem_posBlockA.mpr ⟨a', rfl⟩),
      by simp [hne], ?_⟩
    simp only [posDeltaSGraph, hp, ↓reduceIte]
    norm_num
  · obtain ⟨b, rfl⟩ := mem_posBlockB.mp hvB
    refine ⟨.inl 0, Finset.mem_union_left posBlockB (mem_posBlockA.mpr ⟨0, rfl⟩),
      by simp, ?_⟩
    simp only [posDeltaSGraph]
    norm_num

private theorem posGraph_feasible_C_new :
    IsDCMSPFeasible posDeltaSGraph (1 / 10 + 1 / 2) 3 posBlockC := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_posBlockC]; omega, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_posBlockC.mp hv
  have hex : ∃ c' : Fin 10, c' ≠ c := by
    by_cases h0 : c = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun h ↦ h0 h.symm⟩
  obtain ⟨c', hne⟩ := hex
  refine ⟨.inr (.inr c'), mem_posBlockC.mpr ⟨c', rfl⟩, by simp [hne], ?_⟩
  simp only [posDeltaSGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem posGraph_totalWeight_subAB_bound {S : Finset PosSimV}
    (hS : S ⊆ posBlockA ∪ posBlockB) :
    totalWeight posDeltaSGraph S ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / 4 + 2 / 5 := by
  let excess : PosSimV → PosSimV → ℝ := fun u v ↦
    match u, v with
    | .inl a₁, .inl a₂ => if posSimPair a₁ a₂ then 1 / 5 else 0
    | _, _ => 0
  have hexcess_nonneg : ∀ u v, 0 ≤ excess u v := by
    intro u v
    rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;>
      dsimp only [excess] <;> (try split_ifs) <;> norm_num
  have hpointwise : ∀ u ∈ S, ∀ v ∈ S,
      posDeltaSGraph.weight u v ≤ (if u ≠ v then (1 / 2 : ℝ) else 0) + excess u v := by
    intro u hu v hv
    have hu' := Finset.mem_union.mp (hS hu)
    have hv' := Finset.mem_union.mp (hS hv)
    rcases hu' with huA | huB <;> rcases hv' with hvA | hvB
    · obtain ⟨a, rfl⟩ := mem_posBlockA.mp huA
      obtain ⟨a', rfl⟩ := mem_posBlockA.mp hvA
      by_cases hp : posSimPair a a'
      · have hne : a ≠ a' := fun heq ↦ by subst heq; simp [posSimPair_self] at hp
        simp only [posDeltaSGraph, excess, hp, ↓reduceIte, ne_eq, Sum.inl.injEq, hne,
          not_false_eq_true]
        norm_num
      · simp only [posDeltaSGraph, excess, hp, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
    · obtain ⟨a, rfl⟩ := mem_posBlockA.mp huA
      obtain ⟨b, rfl⟩ := mem_posBlockB.mp hvB
      simp [posDeltaSGraph, excess]
    · obtain ⟨b, rfl⟩ := mem_posBlockB.mp huB
      obtain ⟨a, rfl⟩ := mem_posBlockA.mp hvA
      simp [posDeltaSGraph, excess]
    · obtain ⟨b, rfl⟩ := mem_posBlockB.mp huB
      obtain ⟨b', rfl⟩ := mem_posBlockB.mp hvB
      by_cases hne : b = b'
      · subst hne; simp [posDeltaSGraph, excess]
      · simp [posDeltaSGraph, excess, hne]
  have hbase : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then (1 / 2 : ℝ) else 0) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
    have hinner : ∀ u ∈ S, ∑ v ∈ S, (if u ≠ v then (1 / 2 : ℝ) else 0) =
        ((S.card : ℝ) - 1) / 2 := by
      intro u hu
      rw [← Finset.add_sum_erase S _ hu]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hcongr : ∑ v ∈ S.erase u, (if u ≠ v then (1 / 2 : ℝ) else 0) =
          ∑ _v ∈ S.erase u, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.ne_of_mem_erase hv).symm]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
        Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexcess_sum : ∑ u ∈ S, ∑ v ∈ S, excess u v ≤ 4 / 5 := by
    have hle1 : ∑ u ∈ S, ∑ v ∈ S, excess u v ≤
        ∑ u ∈ posBlockA ∪ posBlockB, ∑ v ∈ posBlockA ∪ posBlockB, excess u v := by
      calc
        ∑ u ∈ S, ∑ v ∈ S, excess u v
          ≤ ∑ u ∈ S, ∑ v ∈ posBlockA ∪ posBlockB, excess u v :=
            Finset.sum_le_sum fun u _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg hS fun v _ _ ↦ hexcess_nonneg u v
        _ ≤ ∑ u ∈ posBlockA ∪ posBlockB, ∑ v ∈ posBlockA ∪ posBlockB, excess u v :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun u _ _ ↦
              Finset.sum_nonneg fun v _ ↦ hexcess_nonneg u v
    have hzeroB : ∀ u ∈ posBlockB, ∀ v, excess u v = 0 := fun u hu v ↦ by
      obtain ⟨b, rfl⟩ := mem_posBlockB.mp hu; rfl
    have hzeroB' : ∀ u, ∀ v ∈ posBlockB, excess u v = 0 := fun u v hv ↦ by
      obtain ⟨b, rfl⟩ := mem_posBlockB.mp hv
      rcases u with a | (b' | c) <;> rfl
    have heqA : ∑ u ∈ posBlockA ∪ posBlockB, ∑ v ∈ posBlockA ∪ posBlockB, excess u v =
        ∑ u ∈ posBlockA, ∑ v ∈ posBlockA, excess u v := by
      rw [Finset.sum_union disjoint_posA_B]
      have hB0 : ∑ u ∈ posBlockB, ∑ v ∈ posBlockA ∪ posBlockB, excess u v = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ hzeroB u hu v
      rw [hB0, add_zero]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_union disjoint_posA_B,
        Finset.sum_eq_zero (fun v hv ↦ hzeroB' u v hv), add_zero]
    have hvalA : ∑ u ∈ posBlockA, ∑ v ∈ posBlockA, excess u v = 4 / 5 := by
      simp only [posBlockA, Finset.sum_map, Function.Embedding.inl_apply, excess,
        Fin.sum_univ_four, posSimPair]
      norm_num
    linarith
  have hcut : cutWeight posDeltaSGraph S S ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 + 4 / 5 := by
    rw [cutWeight_eq_sum]
    calc
      ∑ u ∈ S, ∑ v ∈ S, posDeltaSGraph.weight u v
        ≤ ∑ u ∈ S, ∑ v ∈ S, ((if u ≠ v then (1 / 2 : ℝ) else 0) + excess u v) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpointwise u hu v hv
      _ = (∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then (1 / 2 : ℝ) else 0)) +
          ∑ u ∈ S, ∑ v ∈ S, excess u v := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 + 4 / 5 := by linarith
  rw [totalWeight_eq_half_cutWeight]
  linarith

private theorem posGraph_strict_max_AB {F : Finset PosSimV} (hFne : F.Nonempty)
    (hF : F ≠ posBlockA ∪ posBlockB) :
    avgSimilarity posDeltaSGraph F < 341 / 60 := by
  let FAB := F ∩ (posBlockA ∪ posBlockB)
  let FC := F ∩ posBlockC
  have hFABsub : FAB ⊆ posBlockA ∪ posBlockB := Finset.inter_subset_right
  have hFCsub : FC ⊆ posBlockC := Finset.inter_subset_right
  have hdisjABC : Disjoint (posBlockA ∪ posBlockB) posBlockC :=
    Finset.disjoint_union_left.mpr ⟨disjoint_posA_C, disjoint_posB_C⟩
  have hdisj : Disjoint FAB FC := Disjoint.mono hFABsub hFCsub hdisjABC
  have hFdecomp : FAB ∪ FC = F := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (Finset.mem_inter.mp hx1).1
      · exact (Finset.mem_inter.mp hx2).1
    · intro hx
      have hmem : x ∈ posBlockA ∪ posBlockB ∪ posBlockC := by
        rw [union_posBlocks]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hmem with hAB | hC
      · exact Finset.mem_union_left FC (Finset.mem_inter.mpr ⟨hx, hAB⟩)
      · exact Finset.mem_union_right FAB (Finset.mem_inter.mpr ⟨hx, hC⟩)
  have hcard : (F.card : ℝ) = (FAB.card : ℝ) + (FC.card : ℝ) := by
    rw [← hFdecomp, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hcut : cutWeight posDeltaSGraph FAB FC = 0 :=
    cutWeight_eq_zero_of_forall_zero posDeltaSGraph fun _ hu _ hv ↦
      posGraph_weight_AB_C_zero (hFABsub hu) (hFCsub hv)
  have hW : totalWeight posDeltaSGraph F =
      totalWeight posDeltaSGraph FAB + totalWeight posDeltaSGraph FC := by
    rw [← hFdecomp, totalWeight_union_of_disjoint posDeltaSGraph hdisj, hcut, add_zero]
  have hWC : totalWeight posDeltaSGraph FC ≤ (18 / 5 : ℝ) * (FC.card : ℝ) := by
    have h1 := totalWeight_le_of_forall_le posDeltaSGraph (F := FC) (c := 4 / 5)
      fun _ hu _ hv hne ↦ (posGraph_weight_C (hFCsub hu) (hFCsub hv) hne).le
    have hcFC : FC.card ≤ 10 := (Finset.card_le_card hFCsub).trans_eq card_posBlockC
    have hcFC_r : (FC.card : ℝ) ≤ 10 := by exact_mod_cast hcFC
    have hc0 : (0 : ℝ) ≤ (FC.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcAB24 : (posBlockA ∪ posBlockB).card = 24 := by
    rw [Finset.card_union_of_disjoint disjoint_posA_B, card_posBlockA, card_posBlockB]
  have hcFAB : FAB.card ≤ 24 := (Finset.card_le_card hFABsub).trans_eq hcAB24
  have hWAB_le : totalWeight posDeltaSGraph FAB ≤ (341 / 60 : ℝ) * (FAB.card : ℝ) := by
    by_cases h0 : FAB.card = 0
    · have he : FAB = ∅ := Finset.card_eq_zero.mp h0
      simp [he]
    · by_cases h1 : FAB.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        rw [hv, totalWeight_singleton, Finset.card_singleton]
        norm_num
      · by_cases h24 : FAB.card = 24
        · have heq : FAB = posBlockA ∪ posBlockB :=
            Finset.eq_of_subset_of_card_le hFABsub (by omega)
          rw [heq, posGraph_totalWeight_AB, hcAB24]
          norm_num
        · have hbd := posGraph_totalWeight_subAB_bound hFABsub
          have h2 : 2 ≤ FAB.card := by omega
          by_cases h23 : FAB.card = 23
          · rw [h23] at hbd ⊢
            norm_num at hbd ⊢
            linarith
          · have hle22 : (FAB.card : ℝ) ≤ 22 := by exact_mod_cast (show FAB.card ≤ 22 by omega)
            have hge2 : (2 : ℝ) ≤ (FAB.card : ℝ) := by exact_mod_cast h2
            nlinarith
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos, hW, hcard]
  by_cases hCpos : 0 < FC.card
  · have hCpos_r : (0 : ℝ) < (FC.card : ℝ) := Nat.cast_pos.mpr hCpos
    nlinarith
  · have hFCe : FC = ∅ := Finset.card_eq_zero.mp (by omega)
    have hFABeqF : FAB = F := by rw [← hFdecomp, hFCe, Finset.union_empty]
    have hne24 : FAB.card ≠ 24 := by
      intro h24
      have heq : FAB = posBlockA ∪ posBlockB :=
        Finset.eq_of_subset_of_card_le hFABsub (by omega)
      exact hF (hFABeqF.symm.trans heq)
    have hWAB_lt : totalWeight posDeltaSGraph FAB < (341 / 60 : ℝ) * (FAB.card : ℝ) := by
      have hpos : 0 < FAB.card := by rw [hFABeqF]; exact Finset.card_pos.mpr hFne
      by_cases h1 : FAB.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        rw [hv, totalWeight_singleton, Finset.card_singleton]
        norm_num
      · have hbd := posGraph_totalWeight_subAB_bound hFABsub
        by_cases h23 : FAB.card = 23
        · rw [h23] at hbd ⊢
          norm_num at hbd ⊢
          linarith
        · have hle22 : (FAB.card : ℝ) ≤ 22 := by exact_mod_cast (show FAB.card ≤ 22 by omega)
          have hge2 : (2 : ℝ) ≤ (FAB.card : ℝ) := by exact_mod_cast (show 2 ≤ FAB.card by omega)
          nlinarith
    have hFC0 : (FC.card : ℝ) = 0 := by rw [hFCe]; simp
    have hWC0 : totalWeight posDeltaSGraph FC = 0 := by rw [hFCe]; simp
    linarith

private theorem posGraph_inc_C_in_univ {c : PosSimV} (hc : c ∈ posBlockC) :
    incidentWeight posDeltaSGraph Finset.univ c = 36 / 5 := by
  rw [← union_posBlocks,
    incidentWeight_union_of_disjoint posDeltaSGraph
      (Finset.disjoint_union_left.mpr ⟨disjoint_posA_C, disjoint_posB_C⟩)]
  have hAB0 : incidentWeight posDeltaSGraph (posBlockA ∪ posBlockB) c = 0 := by
    rw [incidentWeight_eq_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [posDeltaSGraph.weight_symm]
    exact posGraph_weight_AB_C_zero hu hc
  rw [hAB0, zero_add, incidentWeight_eq_sum, ← Finset.add_sum_erase posBlockC _ hc,
    posDeltaSGraph.weight_self, zero_add]
  have hcongr : ∑ t ∈ posBlockC.erase c, posDeltaSGraph.weight c t =
      ∑ _t ∈ posBlockC.erase c, (4 / 5 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦
      posGraph_weight_C hc (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hc, card_posBlockC, nsmul_eq_mul]
  norm_num

private theorem posGraph_inc_AB_ge {u : PosSimV} (hu : u ∈ posBlockA ∪ posBlockB) :
    10 ≤ incidentWeight posDeltaSGraph (posBlockA ∪ posBlockB) u := by
  rw [incidentWeight_union_of_disjoint posDeltaSGraph disjoint_posA_B]
  rcases Finset.mem_union.mp hu with huA | huB
  · obtain ⟨a, rfl⟩ := mem_posBlockA.mp huA
    have hA : 0 ≤ incidentWeight posDeltaSGraph posBlockA (.inl a) :=
      incidentWeight_nonneg posDeltaSGraph posBlockA _
    have hB : incidentWeight posDeltaSGraph posBlockB (.inl a) = 10 := by
      rw [incidentWeight_eq_sum]
      have hcongr : ∑ t ∈ posBlockB, posDeltaSGraph.weight (.inl a) t =
          ∑ _t ∈ posBlockB, (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        obtain ⟨b, rfl⟩ := mem_posBlockB.mp ht
        rfl
      rw [hcongr, Finset.sum_const, card_posBlockB, nsmul_eq_mul]
      norm_num
    linarith
  · obtain ⟨b, rfl⟩ := mem_posBlockB.mp huB
    have hA : incidentWeight posDeltaSGraph posBlockA (.inr (.inl b)) = 2 := by
      rw [incidentWeight_eq_sum]
      have hcongr : ∑ t ∈ posBlockA, posDeltaSGraph.weight (.inr (.inl b)) t =
          ∑ _t ∈ posBlockA, (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        obtain ⟨a, rfl⟩ := mem_posBlockA.mp ht
        rfl
      rw [hcongr, Finset.sum_const, card_posBlockA, nsmul_eq_mul]
      norm_num
    have hB : incidentWeight posDeltaSGraph posBlockB (.inr (.inl b)) = 19 / 2 := by
      rw [incidentWeight_eq_sum,
        ← Finset.add_sum_erase posBlockB _ (mem_posBlockB.mpr ⟨b, rfl⟩),
        posDeltaSGraph.weight_self, zero_add]
      have hcongr : ∑ t ∈ posBlockB.erase (.inr (.inl b)),
          posDeltaSGraph.weight (.inr (.inl b)) t =
          ∑ _t ∈ posBlockB.erase (.inr (.inl b)), (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        obtain ⟨b', rfl⟩ := mem_posBlockB.mp (Finset.mem_of_mem_erase ht)
        have hne : b ≠ b' := fun heq ↦ (Finset.ne_of_mem_erase ht) (by simp [heq])
        simp [posDeltaSGraph, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_posBlockB.mpr ⟨b, rfl⟩),
        card_posBlockB, nsmul_eq_mul]
      norm_num
    linarith

/-- **Refutation of Lemma 3 (`\label{positive_delta_s}`, `main.tex:350-356`)**:
On `posDeltaSGraph` with `s = 1/10`, `Δs = 1/2 > 0`, and `p = 3`:
- `F₁ = posBlockA ∪ posBlockB` is both the exact optimal solution and the unique Modified SGSEL
  output for `(s, p)` (for both `includeInit = false` and `true`);
- removing `U = lowSimNodes G V (s + Δs) = posBlockB` yields `F₁ \ U = posBlockA`, which satisfies
  `|F₁ \ U| = 4 > 3 = p` (so Lemma 3's `|F₁ \ U| ≥ p` reuse branch returns `F₁ \ U` unmodified),
  is DCMSP-feasible for `(s + Δs, p)`, and is a fixed point of DCSEL's greedy loop in `V \ U`;
- yet `F₁ \ U` fails to be a `1/3`-approximation for `(s + Δs, p)` (`7/20 < 6/5 = α(C) / 3`). -/
theorem not_lemma_positive_delta_s (includeInit : Bool) :
    ∃ (F₁ F_out : Finset PosSimV),
      (0 : ℝ) < 1 / 2 ∧
      IsOptimalDCMSP posDeltaSGraph Finset.univ (1 / 10) 3 F₁ ∧
      IsModifiedSGSELOutput posDeltaSGraph Finset.univ (1 / 10) 3 includeInit F₁ ∧
      IsPosDeltaSReuseOutput posDeltaSGraph Finset.univ (1 / 10) (1 / 2) 3 F₁ F_out ∧
      IsDCMSPFeasible posDeltaSGraph (1 / 10 + 1 / 2) 3 F_out ∧
      (∀ F_g, IsGreedyClosure posDeltaSGraph
        (Finset.univ \ lowSimNodes posDeltaSGraph Finset.univ (1 / 10 + 1 / 2)) F_out F_g →
        F_g = F_out) ∧
      ¬ IsThirdApproxDCMSP posDeltaSGraph Finset.univ (1 / 10 + 1 / 2) 3 F_out := by
  have hopt : IsOptimalDCMSP posDeltaSGraph Finset.univ (1 / 10) 3 (posBlockA ∪ posBlockB) := by
    rw [isOptimalDCMSP_iff]
    refine ⟨Finset.subset_univ _, posGraph_feasible_AB_old, fun F _ hF ↦ ?_⟩
    by_cases hAB : F = posBlockA ∪ posBlockB
    · subst hAB; exact le_rfl
    · rw [posGraph_avg_AB]; exact (posGraph_strict_max_AB hF.nonempty hAB).le
  have hsgsel : IsModifiedSGSELOutput posDeltaSGraph Finset.univ (1 / 10) 3 includeInit
      (posBlockA ∪ posBlockB) := by
    refine (isModifiedSGSELOutput_iff_eq_of_strict_unique_opt includeInit posGraph_feasible_AB_old
      (fun F _ hF hne ↦ by rw [posGraph_avg_AB]; exact posGraph_strict_max_AB hF.nonempty hne)
      (fun seq htrace ↦ ?_) (posBlockA ∪ posBlockB)).mpr rfl
    rw [posGraph_simFiltered_univ] at htrace
    have hdisj : Disjoint posBlockC (posBlockA ∪ posBlockB) :=
      Finset.disjoint_union_right.mpr ⟨disjoint_posA_C.symm, disjoint_posB_C.symm⟩
    have hun : posBlockC ∪ (posBlockA ∪ posBlockB) = Finset.univ := by
      rw [Finset.union_comm, union_posBlocks]
    have htrace' : IsPeelingTrace posDeltaSGraph (posBlockC ∪ (posBlockA ∪ posBlockB)) seq := by
      rwa [hun]
    have hCne : posBlockC.Nonempty := ⟨.inr (.inr 0), mem_posBlockC.mpr ⟨0, rfl⟩⟩
    refine mem_tail_of_isPeelingTrace_dom hdisj hCne (fun v hv u hu ↦ ?_) htrace'
    rw [hun, posGraph_inc_C_in_univ hv]
    linarith [posGraph_inc_AB_ge hu]
  have hsdiff : (posBlockA ∪ posBlockB) \ posBlockB = posBlockA :=
    Finset.union_sdiff_cancel_right disjoint_posA_B
  refine ⟨posBlockA ∪ posBlockB, posBlockA, by norm_num, hopt, hsgsel, ?_,
    posGraph_feasible_A_new, ?_, ?_⟩
  · rw [isPosDeltaSReuseOutput_iff, posGraph_lowSimNodes, hsdiff, card_posBlockA]
    exact ⟨by omega, rfl⟩
  · intro F_g hcl
    refine isGreedyClosure_eq_self (fun u huD huA ↦ ?_) hcl
    rw [posGraph_lowSimNodes] at huD
    have huC : u ∈ posBlockC := by
      have hmem : u ∈ posBlockA ∪ posBlockB ∪ posBlockC := by
        rw [union_posBlocks]; exact Finset.mem_univ u
      have huNotB : u ∉ posBlockB := (Finset.mem_sdiff.mp huD).2
      rcases Finset.mem_union.mp hmem with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact absurd hA huA
        · exact absurd hB huNotB
      · exact hC
    have hinc0 : incidentWeight posDeltaSGraph posBlockA u = 0 := by
      rw [incidentWeight_eq_sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [posDeltaSGraph.weight_symm]
      exact posGraph_weight_AB_C_zero (Finset.mem_union_left posBlockB ht) huC
    rw [hinc0, posGraph_avg_A]
    norm_num
  · intro happrox
    rw [isThirdApproxDCMSP_iff] at happrox
    have hlb := happrox.2.2 posBlockC (Finset.subset_univ _) posGraph_feasible_C_new
    rw [posGraph_avg_A, posGraph_avg_C] at hlb
    linarith

end PosDeltaS

/-! ### 2. Disproof of Lemma 4 (`\label{negative_delta_s}`, `main.tex:358-363`) and Theorem 2 -/

section NegDeltaS

/-- Vertex type `Fin 120 ⊕ Unit ⊕ Fin 20` (141 vertices) for the Lemma 4 counterexample. -/
abbrev NegSimV : Type := Fin 120 ⊕ Unit ⊕ Fin 20

/-- Matching partner involution on `Fin 120` pairing `2k` with `2k + 1`. -/
private def negPartner (a : Fin 120) : Fin 120 :=
  ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩

private theorem negPartner_ne (a : Fin 120) : negPartner a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [negPartner] at hv
  split_ifs at hv <;> omega

private theorem negPartner_div_two (a : Fin 120) : (negPartner a).val / 2 = a.val / 2 := by
  simp only [negPartner]
  split_ifs <;> omega

private theorem eq_negPartner_of_div_two {a b : Fin 120} (hd : a.val / 2 = b.val / 2)
    (hne : a ≠ b) : b = negPartner a := by
  apply Fin.ext
  have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  simp only [negPartner]
  split_ifs <;> omega

/-- Block `A` (120 vertices, 60 matched pairs) of `negDeltaSGraph`. -/
def negBlockA : Finset NegSimV :=
  Finset.univ.map Function.Embedding.inl

/-- Pendant vertex `{z}` of `negDeltaSGraph`. -/
def negBlockZ : Finset NegSimV :=
  {.inr (.inl ())}

/-- Newly eligible clique `C` (20 vertices) of `negDeltaSGraph`. -/
def negBlockC : Finset NegSimV :=
  Finset.univ.map (Function.Embedding.inr.trans Function.Embedding.inr)

/-- Explicit 141-vertex heterogeneous similarity graph (`E = ⊤`, all weights in `(0, 1]`) refuting
Lemma 4 (`\label{negative_delta_s}`, `main.tex:358-363`) and Theorem 2 (`main.tex:365-370`). -/
noncomputable def negDeltaSGraph : SimilarityGraph NegSimV where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl a, .inl b =>
      if a.val / 2 = b.val / 2 ∧ a ≠ b then 9 / 10
      else if a ≠ b then 1 / 150 else 0
    | .inl a, .inr (.inl ()) => if a = 0 then 81 / 100 else 0
    | .inr (.inl ()), .inl a => if a = 0 then 81 / 100 else 0
    | .inr (.inr c₁), .inr (.inr c₂) => if c₁ ≠ c₂ then 3 / 4 else 0
    | _, _ => 0
  weight_nonneg u v := by
    rcases u with a | (⟨⟩ | c) <;> rcases v with b | (⟨⟩ | c') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    rcases u with a | (⟨⟩ | c) <;> rcases v with b | (⟨⟩ | c') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        dsimp only
        by_cases h1 : a.val / 2 = b.val / 2 ∧ a ≠ b
        · have h2 : b.val / 2 = a.val / 2 ∧ b ≠ a := ⟨h1.1.symm, h1.2.symm⟩
          split_ifs; rfl
        · have h2 : ¬ (b.val / 2 = a.val / 2 ∧ b ≠ a) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
          by_cases hab : a = b
          · subst hab; simp
          · have hba : b ≠ a := Ne.symm hab
            split_ifs; rfl
      | inr v' => cases v' with | inl u' => cases u'; rfl | inr c' => rfl
    | inr u' =>
      cases u' with
      | inl w =>
        cases w
        cases v with
        | inl b => rfl
        | inr v' => cases v' with | inl w' => cases w'; rfl | inr c' => rfl
      | inr c =>
        cases v with
        | inl b => rfl
        | inr v' =>
          cases v' with
          | inl w' => cases w'; rfl
          | inr c' => dsimp only; by_cases hne : c = c' <;> simp [hne, ne_comm]
  weight_self v := by
    rcases v with a | (⟨⟩ | c) <;> simp

private theorem mem_negBlockA {x : NegSimV} : x ∈ negBlockA ↔ ∃ a : Fin 120, x = .inl a := by
  simp only [negBlockA, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
    eq_comm]

private theorem mem_negBlockZ {x : NegSimV} : x ∈ negBlockZ ↔ x = .inr (.inl ()) := by
  simp [negBlockZ]

private theorem mem_negBlockC {x : NegSimV} :
    x ∈ negBlockC ↔ ∃ c : Fin 20, x = .inr (.inr c) := by
  simp only [negBlockC, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, eq_comm]

private theorem card_negBlockA : negBlockA.card = 120 := by
  rw [negBlockA, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_negBlockC : negBlockC.card = 20 := by
  rw [negBlockC, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem disjoint_negA_Z : Disjoint negBlockA negBlockZ := by
  rw [Finset.disjoint_left]
  intro x hxA hxZ
  obtain ⟨_, rfl⟩ := mem_negBlockA.mp hxA
  rw [mem_negBlockZ] at hxZ
  cases hxZ

private theorem disjoint_negA_C : Disjoint negBlockA negBlockC := by
  rw [Finset.disjoint_left]
  intro x hxA hxC
  obtain ⟨_, rfl⟩ := mem_negBlockA.mp hxA
  obtain ⟨_, h⟩ := mem_negBlockC.mp hxC
  cases h

private theorem disjoint_negZ_C : Disjoint negBlockZ negBlockC := by
  rw [Finset.disjoint_left]
  intro x hxZ hxC
  rw [mem_negBlockZ] at hxZ
  subst hxZ
  obtain ⟨_, h⟩ := mem_negBlockC.mp hxC
  cases h

private theorem union_negBlocks :
    negBlockA ∪ negBlockZ ∪ negBlockC = (Finset.univ : Finset NegSimV) := by
  ext x
  simp only [Finset.mem_union, mem_negBlockA, mem_negBlockZ, mem_negBlockC, Finset.mem_univ,
    iff_true]
  rcases x with a | (⟨⟩ | c)
  · exact Or.inl (Or.inl ⟨a, rfl⟩)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨c, rfl⟩

private theorem negGraph_weight_AZ_C_zero {u v : NegSimV}
    (hu : u ∈ negBlockA ∪ negBlockZ) (hv : v ∈ negBlockC) :
    negDeltaSGraph.weight u v = 0 := by
  rw [Finset.mem_union, mem_negBlockA, mem_negBlockZ] at hu
  obtain ⟨c, rfl⟩ := mem_negBlockC.mp hv
  rcases hu with ⟨a, rfl⟩ | rfl <;> rfl

private theorem negGraph_weight_C {u v : NegSimV} (hu : u ∈ negBlockC) (hv : v ∈ negBlockC)
    (hne : u ≠ v) : negDeltaSGraph.weight u v = 3 / 4 := by
  obtain ⟨c, rfl⟩ := mem_negBlockC.mp hu
  obtain ⟨c', rfl⟩ := mem_negBlockC.mp hv
  have hc : c ≠ c' := fun h ↦ hne (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h)
  simp [negDeltaSGraph, hc]

private theorem negGraph_simFiltered_old :
    simFiltered negDeltaSGraph Finset.univ (4 / 5) = negBlockA ∪ negBlockZ := by
  ext x
  rw [mem_simFiltered, Finset.mem_union, mem_negBlockA, mem_negBlockZ]
  rcases x with a | (⟨⟩ | c)
  · refine ⟨fun _ ↦ Or.inl ⟨a, rfl⟩, fun _ ↦ ⟨Finset.mem_univ _, .inl (negPartner a),
      Finset.mem_univ _, by simp [negPartner_ne a], ?_⟩⟩
    have hmatch : (negPartner a).val / 2 = a.val / 2 ∧ negPartner a ≠ a :=
      ⟨negPartner_div_two a, negPartner_ne a⟩
    dsimp only [negDeltaSGraph]
    split_ifs
    norm_num
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨Finset.mem_univ _, .inl 0, Finset.mem_univ _,
      by simp, ?_⟩⟩
    simp only [negDeltaSGraph, ↓reduceIte]
    norm_num
  · constructor
    · rintro ⟨_, u, _, _, hw⟩
      rcases u with a | (⟨⟩ | c') <;> dsimp only [negDeltaSGraph] at hw <;>
        (try split_ifs at hw) <;> linarith
    · rintro (⟨_, h⟩ | h) <;> cases h

private theorem negGraph_inc_subA_le {S : Finset NegSimV} (hS : S ⊆ negBlockA)
    (hcard : 2 ≤ S.card) {u : NegSimV} (hu : u ∈ S) :
    incidentWeight negDeltaSGraph S u ≤ 9 / 10 + ((S.card : ℝ) - 2) * (1 / 150) := by
  obtain ⟨a, rfl⟩ := mem_negBlockA.mp (hS hu)
  let partner : NegSimV := .inl (negPartner a)
  have hweight_other : ∀ t ∈ (S.erase (.inl a)).erase partner,
      negDeltaSGraph.weight (.inl a) t = 1 / 150 := by
    intro t ht
    have htne_partner : t ≠ partner := Finset.ne_of_mem_erase ht
    have ht' := Finset.mem_of_mem_erase ht
    have htne_a : t ≠ .inl a := Finset.ne_of_mem_erase ht'
    obtain ⟨b, rfl⟩ := mem_negBlockA.mp (hS (Finset.mem_of_mem_erase ht'))
    have hab : a ≠ b := fun h ↦ htne_a (congrArg Sum.inl h.symm)
    have hnotmatch : ¬ (a.val / 2 = b.val / 2 ∧ a ≠ b) := by
      rintro ⟨hd, hne⟩
      exact htne_partner (congrArg Sum.inl (eq_negPartner_of_div_two hd hne))
    dsimp only [negDeltaSGraph]
    split_ifs
    rfl
  rw [incidentWeight_eq_sum, ← Finset.add_sum_erase S _ hu, negDeltaSGraph.weight_self, zero_add]
  by_cases hpmem : partner ∈ S.erase (.inl a)
  · rw [← Finset.add_sum_erase (S.erase (.inl a)) _ hpmem]
    have hwp : negDeltaSGraph.weight (.inl a) partner = 9 / 10 := by
      have hmatch : a.val / 2 = (negPartner a).val / 2 ∧ a ≠ negPartner a :=
        ⟨(negPartner_div_two a).symm, (negPartner_ne a).symm⟩
      dsimp only [negDeltaSGraph, partner]
      split_ifs
      rfl
    have hrest : ∑ t ∈ (S.erase (.inl a)).erase partner, negDeltaSGraph.weight (.inl a) t =
        ((S.card : ℝ) - 2) * (1 / 150) := by
      rw [Finset.sum_congr rfl hweight_other, Finset.sum_const,
        Finset.card_erase_of_mem hpmem, Finset.card_erase_of_mem hu, nsmul_eq_mul]
      have hsub : ((S.card - 1 - 1 : ℕ) : ℝ) = (S.card : ℝ) - 2 := by
        have h1 : S.card - 1 - 1 = S.card - 2 := by omega
        rw [h1, Nat.cast_sub hcard]
        norm_num
      rw [hsub]
    linarith
  · have her : (S.erase (.inl a)).erase partner = S.erase (.inl a) :=
      Finset.erase_eq_of_notMem hpmem
    have hall : ∑ t ∈ S.erase (.inl a), negDeltaSGraph.weight (.inl a) t =
        ((S.card : ℝ) - 1) * (1 / 150) := by
      have hcongr : ∑ t ∈ S.erase (.inl a), negDeltaSGraph.weight (.inl a) t =
          ∑ _t ∈ S.erase (.inl a), (1 / 150 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ hweight_other t (her.symm ▸ ht)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    linarith

private theorem negGraph_inc_A_in_A {u : NegSimV} (hu : u ∈ negBlockA) :
    incidentWeight negDeltaSGraph negBlockA u = 253 / 150 := by
  obtain ⟨a, rfl⟩ := mem_negBlockA.mp hu
  let partner : NegSimV := .inl (negPartner a)
  have hpartner_ne : partner ≠ .inl a := by
    intro h
    exact negPartner_ne a (Sum.inl.inj h)
  have hpmem : partner ∈ negBlockA.erase (.inl a) :=
    Finset.mem_erase.mpr ⟨hpartner_ne, mem_negBlockA.mpr ⟨negPartner a, rfl⟩⟩
  rw [incidentWeight_eq_sum, ← Finset.add_sum_erase negBlockA _ (mem_negBlockA.mpr ⟨a, rfl⟩),
    negDeltaSGraph.weight_self, zero_add, ← Finset.add_sum_erase _ _ hpmem]
  have hwp : negDeltaSGraph.weight (.inl a) partner = 9 / 10 := by
    have hmatch : a.val / 2 = (negPartner a).val / 2 ∧ a ≠ negPartner a :=
      ⟨(negPartner_div_two a).symm, (negPartner_ne a).symm⟩
    dsimp only [negDeltaSGraph, partner]
    split_ifs
    rfl
  have hcongr : ∑ t ∈ (negBlockA.erase (.inl a)).erase partner,
      negDeltaSGraph.weight (.inl a) t =
      ∑ _t ∈ (negBlockA.erase (.inl a)).erase partner, (1 / 150 : ℝ) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htne_partner : t ≠ partner := Finset.ne_of_mem_erase ht
    have ht' := Finset.mem_of_mem_erase ht
    have htne_a : t ≠ .inl a := Finset.ne_of_mem_erase ht'
    obtain ⟨b, rfl⟩ := mem_negBlockA.mp (Finset.mem_of_mem_erase ht')
    have hab : a ≠ b := fun h ↦ htne_a (congrArg Sum.inl h.symm)
    have hnotmatch : ¬ (a.val / 2 = b.val / 2 ∧ a ≠ b) := by
      rintro ⟨hd, hne⟩
      exact htne_partner (congrArg Sum.inl (eq_negPartner_of_div_two hd hne))
    dsimp only [negDeltaSGraph]
    split_ifs
    rfl
  rw [hwp, hcongr, Finset.sum_const, Finset.card_erase_of_mem hpmem,
    Finset.card_erase_of_mem (mem_negBlockA.mpr ⟨a, rfl⟩), card_negBlockA, nsmul_eq_mul]
  norm_num

private theorem negGraph_totalWeight_A :
    totalWeight negDeltaSGraph negBlockA = 506 / 5 := by
  have hsum := sum_incidentWeight negDeltaSGraph negBlockA
  have hcongr : ∑ u ∈ negBlockA, incidentWeight negDeltaSGraph negBlockA u =
      ∑ _u ∈ negBlockA, (253 / 150 : ℝ) :=
    Finset.sum_congr rfl fun u hu ↦ negGraph_inc_A_in_A hu
  rw [hcongr, Finset.sum_const, card_negBlockA, nsmul_eq_mul] at hsum
  linarith

private theorem negGraph_avg_A :
    avgSimilarity negDeltaSGraph negBlockA = 253 / 300 := by
  rw [avgSimilarity_eq_div, negGraph_totalWeight_A, card_negBlockA]
  norm_num

private theorem negGraph_inc_Z_in_A :
    incidentWeight negDeltaSGraph negBlockA (.inr (.inl ())) = 81 / 100 := by
  rw [incidentWeight_eq_sum, ← Finset.add_sum_erase negBlockA _ (mem_negBlockA.mpr ⟨0, rfl⟩)]
  have h0 : negDeltaSGraph.weight (.inr (.inl ())) (.inl 0) = 81 / 100 := by
    simp [negDeltaSGraph]
  have hrest : ∑ t ∈ negBlockA.erase (.inl 0),
      negDeltaSGraph.weight (.inr (.inl ())) t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : t ≠ .inl 0 := Finset.ne_of_mem_erase ht
    obtain ⟨a, rfl⟩ := mem_negBlockA.mp (Finset.mem_of_mem_erase ht)
    have ha : a ≠ 0 := fun h ↦ hne (congrArg Sum.inl h)
    simp [negDeltaSGraph, ha]
  linarith

private theorem negGraph_totalWeight_C :
    totalWeight negDeltaSGraph negBlockC = 285 / 2 := by
  rw [totalWeight_eq_of_uniform negDeltaSGraph (c := 3 / 4)
    (fun _ hu _ hv hne ↦ negGraph_weight_C hu hv hne), card_negBlockC]
  norm_num

private theorem negGraph_avg_C :
    avgSimilarity negDeltaSGraph negBlockC = 57 / 8 := by
  rw [avgSimilarity_eq_div, negGraph_totalWeight_C, card_negBlockC]
  norm_num

private theorem negGraph_totalWeight_univ :
    totalWeight negDeltaSGraph Finset.univ = 24451 / 100 := by
  rw [← union_negBlocks]
  have hdisj1 : Disjoint (negBlockA ∪ negBlockZ) negBlockC :=
    Finset.disjoint_union_left.mpr ⟨disjoint_negA_C, disjoint_negZ_C⟩
  have hcut1 : cutWeight negDeltaSGraph (negBlockA ∪ negBlockZ) negBlockC = 0 :=
    cutWeight_eq_zero_of_forall_zero negDeltaSGraph fun _ hu _ hv ↦
      negGraph_weight_AZ_C_zero hu hv
  have hcutAZ : cutWeight negDeltaSGraph negBlockA negBlockZ = 81 / 100 := by
    rw [cutWeight_symm, cutWeight_eq_sum]
    simpa [negBlockZ, incidentWeight_eq_sum] using negGraph_inc_Z_in_A
  have hWZ : totalWeight negDeltaSGraph negBlockZ = 0 := by
    rw [negBlockZ, totalWeight_singleton]
  rw [totalWeight_union_of_disjoint negDeltaSGraph hdisj1, hcut1,
    totalWeight_union_of_disjoint negDeltaSGraph disjoint_negA_Z,
    negGraph_totalWeight_A, hWZ, hcutAZ, negGraph_totalWeight_C]
  norm_num

private theorem negGraph_feasible_A_old :
    IsDCMSPFeasible negDeltaSGraph (4 / 5) 3 negBlockA := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_negBlockA]; omega, fun v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_negBlockA.mp hv
  have hmatch : (negPartner a).val / 2 = a.val / 2 ∧ negPartner a ≠ a :=
    ⟨negPartner_div_two a, negPartner_ne a⟩
  refine ⟨.inl (negPartner a), mem_negBlockA.mpr ⟨negPartner a, rfl⟩,
    by simp [negPartner_ne a], ?_⟩
  dsimp only [negDeltaSGraph]
  split_ifs
  norm_num

private theorem negGraph_feasible_C_new :
    IsDCMSPFeasible negDeltaSGraph (4 / 5 + (-1 / 2)) 3 negBlockC := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_negBlockC]; omega, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_negBlockC.mp hv
  have hex : ∃ c' : Fin 20, c' ≠ c := by
    by_cases h0 : c = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun h ↦ h0 h.symm⟩
  obtain ⟨c', hne⟩ := hex
  refine ⟨.inr (.inr c'), mem_negBlockC.mpr ⟨c', rfl⟩, by simp [hne], ?_⟩
  simp only [negDeltaSGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem negGraph_strict_max_A_old {F : Finset NegSimV}
    (hFfeas : IsDCMSPFeasible negDeltaSGraph (4 / 5) 3 F) (hF : F ≠ negBlockA) :
    avgSimilarity negDeltaSGraph F < 253 / 300 := by
  have hFsub : F ⊆ negBlockA ∪ negBlockZ := by
    rw [← negGraph_simFiltered_old]
    exact subset_simFiltered_of_isDCMSPFeasible (Finset.subset_univ F) hFfeas
  have hW_subA_le : ∀ S : Finset NegSimV, S ⊆ negBlockA →
      totalWeight negDeltaSGraph S ≤ (253 / 300 : ℝ) * (S.card : ℝ) := by
    intro S hSA
    by_cases h2 : 2 ≤ S.card
    · have h2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      have havg := avgSimilarity_le_of_forall_incidentWeight_le negDeltaSGraph
        (M := 9 / 10 + ((S.card : ℝ) - 2) * (1 / 150)) (by linarith)
        (fun u hu ↦ negGraph_inc_subA_le hSA h2 hu)
      have hcS : S.card ≤ 120 := (Finset.card_le_card hSA).trans_eq card_negBlockA
      have hcS_r : (S.card : ℝ) ≤ 120 := by exact_mod_cast hcS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [← avgSimilarity_mul_card negDeltaSGraph hSne]
      have h0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · interval_cases hc : S.card
      · have he : S = ∅ := Finset.card_eq_zero.mp hc
        simp [he]
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
        rw [hv, totalWeight_singleton]
        norm_num
  by_cases hz : (.inr (.inl ()) : NegSimV) ∈ F
  · let SA := F.erase (.inr (.inl ()))
    have hSAsub : SA ⊆ negBlockA := by
      intro x hx
      have hxne : x ≠ .inr (.inl ()) := Finset.ne_of_mem_erase hx
      rcases Finset.mem_union.mp (hFsub (Finset.mem_of_mem_erase hx)) with hA | hZ
      · exact hA
      · exact absurd (mem_negBlockZ.mp hZ) hxne
    have hWF : totalWeight negDeltaSGraph F =
        totalWeight negDeltaSGraph SA + incidentWeight negDeltaSGraph SA (.inr (.inl ())) := by
      have h := totalWeight_insert negDeltaSGraph (F := SA) (u := .inr (.inl ()))
        (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hz] at h
    have hinc_le : incidentWeight negDeltaSGraph SA (.inr (.inl ())) ≤ 81 / 100 := by
      calc
        incidentWeight negDeltaSGraph SA (.inr (.inl ()))
          ≤ incidentWeight negDeltaSGraph negBlockA (.inr (.inl ())) :=
            incidentWeight_mono negDeltaSGraph hSAsub _
        _ = 81 / 100 := negGraph_inc_Z_in_A
    have hcard : (F.card : ℝ) = (SA.card : ℝ) + 1 := by
      have h1 : SA.card + 1 = F.card := Finset.card_erase_add_one hz
      exact_mod_cast h1.symm
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFfeas.nonempty)
    rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos, hWF, hcard]
    linarith [hW_subA_le SA hSAsub]
  · have hFA : F ⊆ negBlockA := by
      intro x hx
      rcases Finset.mem_union.mp (hFsub hx) with hA | hZ
      · exact hA
      · rw [mem_negBlockZ] at hZ; exact absurd (hZ ▸ hx) hz
    have hcFlt : F.card < 120 := by
      by_contra hge
      exact hF (Finset.eq_of_subset_of_card_le hFA (by rw [card_negBlockA]; omega))
    have h2 : 2 ≤ F.card := by
      have h := (isDCMSPFeasible_iff.mp hFfeas).1
      omega
    have h2r : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h2
    have havg := avgSimilarity_le_of_forall_incidentWeight_le negDeltaSGraph
      (M := 9 / 10 + ((F.card : ℝ) - 2) * (1 / 150)) (by linarith)
      (fun u hu ↦ negGraph_inc_subA_le hFA h2 hu)
    have hcF_r : (F.card : ℝ) ≤ 119 := by exact_mod_cast (Nat.lt_succ_iff.mp hcFlt)
    linarith

/-- On `negDeltaSGraph`, the set `U` of newly eligible nodes unlocked when lowering the similarity
threshold from `4/5` to `4/5 + (-1/2) = 3/10` (`main.tex:362`) is exactly `negBlockC`. -/
theorem negDeltaSGraph_newlyEligible :
    newlyEligibleNodes negDeltaSGraph Finset.univ (4 / 5) (4 / 5 + (-1 / 2)) = negBlockC := by
  ext x
  rw [mem_newlyEligibleNodes, mem_negBlockC]
  rcases x with a | (⟨⟩ | c)
  · constructor
    · rintro ⟨_, hall, _⟩
      have hle := hall (.inl (negPartner a)) (Finset.mem_univ _)
      have hmatch : (negPartner a).val / 2 = a.val / 2 ∧ negPartner a ≠ a :=
        ⟨negPartner_div_two a, negPartner_ne a⟩
      dsimp only [negDeltaSGraph] at hle
      split_ifs at hle
      linarith
    · rintro ⟨_, h⟩; cases h
  · constructor
    · rintro ⟨_, hall, _⟩
      have hle := hall (.inl 0) (Finset.mem_univ _)
      simp only [negDeltaSGraph, ↓reduceIte] at hle
      linarith
    · rintro ⟨_, h⟩; cases h
  · constructor
    · intro _; exact ⟨c, rfl⟩
    · intro _
      refine ⟨Finset.mem_univ _, fun u _ ↦ ?_, ?_⟩
      · rcases u with a | (⟨⟩ | c') <;> dsimp only [negDeltaSGraph] <;>
          (try split_ifs) <;> norm_num
      · have hex : ∃ c' : Fin 20, c' ≠ c := by
          by_cases h0 : c = 0
          · exact ⟨1, by omega⟩
          · exact ⟨0, fun h ↦ h0 h.symm⟩
        obtain ⟨c', hne⟩ := hex
        refine ⟨.inr (.inr c'), Finset.mem_univ _, by simp [hne], ?_⟩
        simp only [negDeltaSGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        norm_num

/-- **Refutation of Lemma 4 (`\label{negative_delta_s}`, `main.tex:358-363`)**:
On `negDeltaSGraph` with `s = 4/5`, `Δs = -1/2 < 0`, and `p = 3`:
- `F₁ = negBlockA` (`|F₁| = 120`) is both the exact optimal solution and the unique Modified SGSEL
  output for `(s, p)` (for both `includeInit = false` and `true`);
- **every** superset `F_out ⊇ F₁` in `G` (regardless of which vertices from `(G \ F₁) ∪ U` are
  added to `F₁`) fails to be a `1/3`-approximation for `(s + Δs, p)`. -/
theorem not_lemma_negative_delta_s (includeInit : Bool) :
    ∃ (F₁ : Finset NegSimV),
      (-1 / 2 : ℝ) < 0 ∧
      IsOptimalDCMSP negDeltaSGraph Finset.univ (4 / 5) 3 F₁ ∧
      IsModifiedSGSELOutput negDeltaSGraph Finset.univ (4 / 5) 3 includeInit F₁ ∧
      (∃ F_out, IsSupersetUpdate Finset.univ F₁ F_out) ∧
      ∀ F_out, IsSupersetUpdate Finset.univ F₁ F_out →
        ¬ IsThirdApproxDCMSP negDeltaSGraph Finset.univ (4 / 5 + (-1 / 2)) 3 F_out := by
  have hopt : IsOptimalDCMSP negDeltaSGraph Finset.univ (4 / 5) 3 negBlockA := by
    rw [isOptimalDCMSP_iff]
    refine ⟨Finset.subset_univ _, negGraph_feasible_A_old, fun F _ hF ↦ ?_⟩
    by_cases hFA : F = negBlockA
    · subst hFA; exact le_rfl
    · rw [negGraph_avg_A]; exact (negGraph_strict_max_A_old hF hFA).le
  have hsgsel : IsModifiedSGSELOutput negDeltaSGraph Finset.univ (4 / 5) 3 includeInit
      negBlockA := by
    refine (isModifiedSGSELOutput_iff_eq_of_strict_unique_opt includeInit negGraph_feasible_A_old
      (fun F _ hF hne ↦ by rw [negGraph_avg_A]; exact negGraph_strict_max_A_old hF hne)
      (fun seq htrace ↦ ?_) negBlockA).mpr rfl
    rw [negGraph_simFiltered_old] at htrace
    have htrace' : IsPeelingTrace negDeltaSGraph (negBlockZ ∪ negBlockA) seq := by
      rwa [Finset.union_comm]
    have hZne : negBlockZ.Nonempty := Finset.singleton_nonempty _
    refine mem_tail_of_isPeelingTrace_dom disjoint_negA_Z.symm hZne (fun v hv u hu ↦ ?_) htrace'
    rw [mem_negBlockZ.mp hv, Finset.union_comm,
      incidentWeight_union_of_disjoint negDeltaSGraph disjoint_negA_Z,
      negGraph_inc_Z_in_A, negGraph_inc_A_in_A hu]
    have hzz : incidentWeight negDeltaSGraph negBlockZ (.inr (.inl ())) = 0 := by
      simp [negBlockZ, incidentWeight_eq_sum, negDeltaSGraph.weight_self]
    linarith
  refine ⟨negBlockA, by norm_num, hopt, hsgsel,
    ⟨negBlockA, isSupersetUpdate_iff.mpr ⟨Finset.Subset.rfl, Finset.subset_univ _⟩⟩, ?_⟩
  intro F_out hsup happrox
  rw [isSupersetUpdate_iff] at hsup
  rw [isThirdApproxDCMSP_iff] at happrox
  have hlb := happrox.2.2 negBlockC (Finset.subset_univ _) negGraph_feasible_C_new
  rw [negGraph_avg_C] at hlb
  have hcard_ge : 120 ≤ F_out.card := by
    have h := Finset.card_le_card hsup.1
    rwa [card_negBlockA] at h
  have hcard_r : (120 : ℝ) ≤ (F_out.card : ℝ) := by exact_mod_cast hcard_ge
  have hFpos : (0 : ℝ) < (F_out.card : ℝ) := by linarith
  have hW_le : totalWeight negDeltaSGraph F_out ≤ 24451 / 100 := by
    have h := totalWeight_mono negDeltaSGraph (Finset.subset_univ F_out)
    rwa [negGraph_totalWeight_univ] at h
  have hα_le : avgSimilarity negDeltaSGraph F_out ≤ (24451 / 100 : ℝ) / 120 := by
    rw [avgSimilarity_eq_div, div_le_iff₀ hFpos]
    nlinarith
  linarith

/-- **Refutation of Theorem 2 (`main.tex:365-370`, dynamic similarity constraint `Δs`)**:
Theorem 2 fails in both the positive (`Δs > 0`, Lemma 3) and negative (`Δs < 0`, Lemma 4)
regimes. -/
theorem not_theorem_dynamic_similarity (includeInit : Bool) :
    (∃ (F₁ F_out : Finset PosSimV),
      (0 : ℝ) < 1 / 2 ∧
      IsOptimalDCMSP posDeltaSGraph Finset.univ (1 / 10) 3 F₁ ∧
      IsModifiedSGSELOutput posDeltaSGraph Finset.univ (1 / 10) 3 includeInit F₁ ∧
      IsPosDeltaSReuseOutput posDeltaSGraph Finset.univ (1 / 10) (1 / 2) 3 F₁ F_out ∧
      ¬ IsThirdApproxDCMSP posDeltaSGraph Finset.univ (1 / 10 + 1 / 2) 3 F_out) ∧
    (∃ (F₁ : Finset NegSimV),
      (-1 / 2 : ℝ) < 0 ∧
      IsOptimalDCMSP negDeltaSGraph Finset.univ (4 / 5) 3 F₁ ∧
      IsModifiedSGSELOutput negDeltaSGraph Finset.univ (4 / 5) 3 includeInit F₁ ∧
      ∀ F_out, IsSupersetUpdate Finset.univ F₁ F_out →
        ¬ IsThirdApproxDCMSP negDeltaSGraph Finset.univ (4 / 5 + (-1 / 2)) 3 F_out) := by
  obtain ⟨F₁p, Fp_out, hpos, hoptp, hsgp, hreuse, _, _, hnotp⟩ :=
    not_lemma_positive_delta_s includeInit
  obtain ⟨F₁n, hneg, hoptn, hsgn, _, hnotn⟩ := not_lemma_negative_delta_s includeInit
  exact ⟨⟨F₁p, Fp_out, hpos, hoptp, hsgp, hreuse, hnotp⟩,
    ⟨F₁n, hneg, hoptn, hsgn, hnotn⟩⟩

end NegDeltaS

end Papers.arxiv_2402_18883
