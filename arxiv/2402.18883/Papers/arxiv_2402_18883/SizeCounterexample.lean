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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample and Disproof of Theorem 1 (Dynamic Size Constraint) in `arXiv:2402.18883`

This module constructs an explicit 67-vertex heterogeneous similarity graph
`sizeCounterexampleGraph` (`Fin 4 ⊕ Fin 2 ⊕ Fin 61`, complete topology `E = ⊤`, all similarity
edge weights in `(0, 1]`) and formally disproves Theorem 1 (`main.tex:337-349`) of Chia-Yang Hung
and Chih-Ya Shen, *Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`),
together with the unconstrained EDCMSP union claim (`main.tex:223-229, 341-349`).

## Construction

On vertex set `A ⊔ B ⊔ H` (`|A| = 4`, `|B| = 2`, `|H| = 61`) with similarity threshold
`s = 1/200`, initial size constraint `p₁ = 3`, and increased size constraint `p₂ = 5` (`Δp = 2`):
- `A` is a `4`-clique of weight `1` (`W(A) = 6`, `α(A) = 3/2`).
- `B` is a single edge of weight `1/2`, with each vertex of `B` connected to vertex `0 ∈ A` by an
  edge of weight `1` (`W(A ∪ B) = 17/2`, `α(A ∪ B) = 17/12`).
- `H` is a disjoint `61`-clique of weight `1/100` (`W(H) = 183/10`, `α(H) = 3/10`).

Then:
1. `F₁ = A` is both the strict unique optimal feasible solution and the unique output of
   Modified SGSEL on `(G, s, p₁ = 3)` (regardless of tie-breaking or `includeInit`).
2. Since `p₂ = 5 > 4 = |F₁|`, DCSEL does not early-return `F₁`, and invokes Modified SGSEL on
   `(G \ F₁, s, p₂ - p₁ = 2)`, whose unique optimal solution and unique Modified SGSEL output is
   `F₂ = H`.
3. Every subset `F` containing `F₁ ∪ F₂ = A ∪ H` (hence `F₁ ∪ F₂` itself and every output `F_out`
   of DCSEL's greedy `while I_F(u) > α(F)` loop) has `|F| ≥ 65` and `W(F) ≤ W(V) = 134/5`, so
   `α(F) ≤ 134/325 < 17/36 = α(A ∪ B) / 3 ≤ α(OPT(p₂)) / 3`.

## Main results

- `sizeCounterexample_unique_opt_p1`, `sizeCounterexample_unique_sgsel_p1`: `A` is the unique
  optimal solution and unique Modified SGSEL output for `(s = 1/200, p₁ = 3)`.
- `sizeCounterexample_unique_opt_rem`, `sizeCounterexample_unique_sgsel_rem`: `H` is the unique
  optimal solution and unique Modified SGSEL output on `V \ A` for `(s = 1/200, p₂ - p₁ = 2)`.
- `not_theorem_dcsel_dynamic_size`: refutation of Theorem 1 (`main.tex:337-349`).
- `not_edcmsp_union_thirdApprox`: refutation of the EDCMSP union `1/3`-approximation without
  Lemma 1's hypothesis `α(𝔽) ≤ α(OPT₂)` (also establishing sharpness of `easiest_case`).
-/

public section

open Finset

namespace Papers.arxiv_2402_18883

section SizeCounterexample

/-- Vertex type `Fin 4 ⊕ Fin 2 ⊕ Fin 61` (67 vertices) for the Theorem 1 counterexample. -/
abbrev SizeV : Type := Fin 4 ⊕ Fin 2 ⊕ Fin 61

/-- Block `A` (4 vertices) of `sizeCounterexampleGraph`. -/
def sizeBlockA : Finset SizeV :=
  Finset.univ.map Function.Embedding.inl

/-- Block `B` (2 vertices) of `sizeCounterexampleGraph`. -/
def sizeBlockB : Finset SizeV :=
  Finset.univ.map (Function.Embedding.inl.trans Function.Embedding.inr)

/-- Block `H` (61 vertices) of `sizeCounterexampleGraph`. -/
def sizeBlockH : Finset SizeV :=
  Finset.univ.map (Function.Embedding.inr.trans Function.Embedding.inr)

/-- Explicit 67-vertex heterogeneous similarity graph (`E = ⊤`, all similarity weights in `(0, 1]`)
refuting Theorem 1 (`main.tex:337-349`). -/
noncomputable def sizeCounterexampleGraph : SimilarityGraph SizeV where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl a₁, .inl a₂ => if a₁ ≠ a₂ then 1 else 0
    | .inl a, .inr (.inl _) => if a = 0 then 1 else 0
    | .inr (.inl _), .inl a => if a = 0 then 1 else 0
    | .inr (.inl b₁), .inr (.inl b₂) => if b₁ ≠ b₂ then 1 / 2 else 0
    | .inr (.inr h₁), .inr (.inr h₂) => if h₁ ≠ h₂ then 1 / 100 else 0
    | _, _ => 0
  weight_nonneg u v := by
    rcases u with a | (b | h) <;> rcases v with a' | (b' | h') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    rcases u with a | (b | h) <;> rcases v with a' | (b' | h') <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl a =>
      cases v with
      | inl a' => dsimp only; by_cases hne : a = a' <;> simp [hne, ne_comm]
      | inr v' => cases v' <;> rfl
    | inr u' =>
      cases u' with
      | inl b =>
        cases v with
        | inl a' => rfl
        | inr v' =>
          cases v' with
          | inl b' => dsimp only; by_cases hne : b = b' <;> simp [hne, ne_comm]
          | inr h' => rfl
      | inr h =>
        cases v with
        | inl a' => rfl
        | inr v' =>
          cases v' with
          | inl b' => rfl
          | inr h' => dsimp only; by_cases hne : h = h' <;> simp [hne, ne_comm]
  weight_self v := by
    rcases v with a | (b | h) <;> simp

private theorem mem_sizeBlockA {x : SizeV} : x ∈ sizeBlockA ↔ ∃ a : Fin 4, x = .inl a := by
  simp only [sizeBlockA, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
    eq_comm]

private theorem mem_sizeBlockB {x : SizeV} :
    x ∈ sizeBlockB ↔ ∃ b : Fin 2, x = .inr (.inl b) := by
  simp only [sizeBlockB, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply, eq_comm]

private theorem mem_sizeBlockH {x : SizeV} :
    x ∈ sizeBlockH ↔ ∃ h : Fin 61, x = .inr (.inr h) := by
  simp only [sizeBlockH, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, eq_comm]

private theorem card_sizeBlockA : sizeBlockA.card = 4 := by
  simp [sizeBlockA]

private theorem card_sizeBlockB : sizeBlockB.card = 2 := by
  simp [sizeBlockB]

private theorem card_sizeBlockH : sizeBlockH.card = 61 := by
  simp [sizeBlockH]

private theorem disjoint_sizeBlockA_B : Disjoint sizeBlockA sizeBlockB := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rw [mem_sizeBlockA] at hxA
  rw [mem_sizeBlockB] at hxB
  obtain ⟨_, rfl⟩ := hxA
  obtain ⟨_, h⟩ := hxB
  cases h

private theorem disjoint_sizeBlockA_H : Disjoint sizeBlockA sizeBlockH := by
  rw [Finset.disjoint_left]
  intro x hxA hxH
  rw [mem_sizeBlockA] at hxA
  rw [mem_sizeBlockH] at hxH
  obtain ⟨_, rfl⟩ := hxA
  obtain ⟨_, h⟩ := hxH
  cases h

private theorem disjoint_sizeBlockB_H : Disjoint sizeBlockB sizeBlockH := by
  rw [Finset.disjoint_left]
  intro x hxB hxH
  rw [mem_sizeBlockB] at hxB
  rw [mem_sizeBlockH] at hxH
  obtain ⟨_, rfl⟩ := hxB
  obtain ⟨_, h⟩ := hxH
  cases h

private theorem union_sizeBlocks :
    sizeBlockA ∪ sizeBlockB ∪ sizeBlockH = (Finset.univ : Finset SizeV) := by
  ext x
  simp only [Finset.mem_union, mem_sizeBlockA, mem_sizeBlockB, mem_sizeBlockH, Finset.mem_univ,
    iff_true]
  rcases x with a | (b | h)
  · exact Or.inl (Or.inl ⟨a, rfl⟩)
  · exact Or.inl (Or.inr ⟨b, rfl⟩)
  · exact Or.inr ⟨h, rfl⟩

private theorem univ_sdiff_sizeBlockA :
    (Finset.univ : Finset SizeV) \ sizeBlockA = sizeBlockB ∪ sizeBlockH := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_sizeBlockA, mem_sizeBlockB, mem_sizeBlockH]
  rcases x with a | (b | h)
  · simp
  · simp
  · simp

private theorem sizeGraph_simFiltered_univ :
    simFiltered sizeCounterexampleGraph Finset.univ (1 / 200) = Finset.univ := by
  ext x
  simp only [mem_simFiltered, Finset.mem_univ, true_and, iff_true]
  rcases x with a | (b | h)
  · have hex : ∃ a' : Fin 4, a' ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun heq ↦ h0 heq.symm⟩
    obtain ⟨a', hne⟩ := hex
    refine ⟨.inl a', by simp [hne], ?_⟩
    simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num
  · have hex : ∃ b' : Fin 2, b' ≠ b := by
      by_cases h0 : b = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun heq ↦ h0 heq.symm⟩
    obtain ⟨b', hne⟩ := hex
    refine ⟨.inr (.inl b'), by simp [hne], ?_⟩
    simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num
  · have hex : ∃ h' : Fin 61, h' ≠ h := by
      by_cases h0 : h = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun heq ↦ h0 heq.symm⟩
    obtain ⟨h', hne⟩ := hex
    refine ⟨.inr (.inr h'), by simp [hne], ?_⟩
    simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num

private theorem sizeGraph_simFiltered_rem :
    simFiltered sizeCounterexampleGraph (Finset.univ \ sizeBlockA) (1 / 200) =
      sizeBlockB ∪ sizeBlockH := by
  rw [univ_sdiff_sizeBlockA]
  ext x
  simp only [mem_simFiltered, Finset.mem_union, mem_sizeBlockB, mem_sizeBlockH,
    and_iff_left_iff_imp]
  rintro (⟨b, rfl⟩ | ⟨h, rfl⟩)
  · have hex : ∃ b' : Fin 2, b' ≠ b := by
      by_cases h0 : b = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun heq ↦ h0 heq.symm⟩
    obtain ⟨b', hne⟩ := hex
    refine ⟨.inr (.inl b'), Or.inl ⟨b', rfl⟩, by simp [hne], ?_⟩
    simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num
  · have hex : ∃ h' : Fin 61, h' ≠ h := by
      by_cases h0 : h = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun heq ↦ h0 heq.symm⟩
    obtain ⟨h', hne⟩ := hex
    refine ⟨.inr (.inr h'), Or.inr ⟨h', rfl⟩, by simp [hne], ?_⟩
    simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num

private theorem sizeGraph_weight_A {u v : SizeV} (hu : u ∈ sizeBlockA) (hv : v ∈ sizeBlockA)
    (hne : u ≠ v) : sizeCounterexampleGraph.weight u v = 1 := by
  rw [mem_sizeBlockA] at hu hv
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨a', rfl⟩ := hv
  have ha : a ≠ a' := fun h ↦ hne (congrArg Sum.inl h)
  simp [sizeCounterexampleGraph, ha]

private theorem sizeGraph_weight_B {u v : SizeV} (hu : u ∈ sizeBlockB) (hv : v ∈ sizeBlockB)
    (hne : u ≠ v) : sizeCounterexampleGraph.weight u v = 1 / 2 := by
  rw [mem_sizeBlockB] at hu hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨b', rfl⟩ := hv
  have hb : b ≠ b' := fun h ↦ hne (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h)
  simp [sizeCounterexampleGraph, hb]

private theorem sizeGraph_weight_H {u v : SizeV} (hu : u ∈ sizeBlockH) (hv : v ∈ sizeBlockH)
    (hne : u ≠ v) : sizeCounterexampleGraph.weight u v = 1 / 100 := by
  rw [mem_sizeBlockH] at hu hv
  obtain ⟨h, rfl⟩ := hu
  obtain ⟨h', rfl⟩ := hv
  have hh : h ≠ h' := fun heq ↦ hne (congrArg (fun x ↦ Sum.inr (Sum.inr x)) heq)
  simp [sizeCounterexampleGraph, hh]

private theorem sizeGraph_weight_AB_H_zero {u v : SizeV}
    (hu : u ∈ sizeBlockA ∪ sizeBlockB) (hv : v ∈ sizeBlockH) :
    sizeCounterexampleGraph.weight u v = 0 := by
  rw [Finset.mem_union, mem_sizeBlockA, mem_sizeBlockB] at hu
  rw [mem_sizeBlockH] at hv
  obtain ⟨h, rfl⟩ := hv
  rcases hu with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

private theorem sizeGraph_totalWeight_A :
    totalWeight sizeCounterexampleGraph sizeBlockA = 6 := by
  rw [totalWeight_eq_of_uniform sizeCounterexampleGraph (c := 1)
    (fun _ hu _ hv hne ↦ sizeGraph_weight_A hu hv hne), card_sizeBlockA]
  norm_num

private theorem sizeGraph_avg_A :
    avgSimilarity sizeCounterexampleGraph sizeBlockA = 3 / 2 := by
  rw [avgSimilarity_eq_div, sizeGraph_totalWeight_A, card_sizeBlockA]
  norm_num

private theorem sizeGraph_totalWeight_B :
    totalWeight sizeCounterexampleGraph sizeBlockB = 1 / 2 := by
  rw [totalWeight_eq_of_uniform sizeCounterexampleGraph (c := 1 / 2)
    (fun _ hu _ hv hne ↦ sizeGraph_weight_B hu hv hne), card_sizeBlockB]
  norm_num

private theorem sizeGraph_totalWeight_H :
    totalWeight sizeCounterexampleGraph sizeBlockH = 183 / 10 := by
  rw [totalWeight_eq_of_uniform sizeCounterexampleGraph (c := 1 / 100)
    (fun _ hu _ hv hne ↦ sizeGraph_weight_H hu hv hne), card_sizeBlockH]
  norm_num

private theorem sizeGraph_avg_H :
    avgSimilarity sizeCounterexampleGraph sizeBlockH = 3 / 10 := by
  rw [avgSimilarity_eq_div, sizeGraph_totalWeight_H, card_sizeBlockH]
  norm_num

private theorem sizeGraph_cut_A_B :
    cutWeight sizeCounterexampleGraph sizeBlockA sizeBlockB = 2 := by
  rw [cutWeight_eq_sum]
  simp only [sizeBlockA, sizeBlockB, Finset.sum_map, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    sizeCounterexampleGraph, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num

private theorem sizeGraph_totalWeight_univ :
    totalWeight sizeCounterexampleGraph Finset.univ = 134 / 5 := by
  rw [← union_sizeBlocks]
  have hdisj1 : Disjoint (sizeBlockA ∪ sizeBlockB) sizeBlockH :=
    Finset.disjoint_union_left.mpr ⟨disjoint_sizeBlockA_H, disjoint_sizeBlockB_H⟩
  have hcut1 : cutWeight sizeCounterexampleGraph (sizeBlockA ∪ sizeBlockB) sizeBlockH = 0 :=
    cutWeight_eq_zero_of_forall_zero sizeCounterexampleGraph fun _ hu _ hv ↦
      sizeGraph_weight_AB_H_zero hu hv
  rw [totalWeight_union_of_disjoint sizeCounterexampleGraph hdisj1, hcut1,
    totalWeight_union_of_disjoint sizeCounterexampleGraph disjoint_sizeBlockA_B,
    sizeGraph_totalWeight_A, sizeGraph_totalWeight_B, sizeGraph_cut_A_B,
    sizeGraph_totalWeight_H]
  norm_num

private theorem sizeGraph_cut_subA_subB {SA SB : Finset SizeV}
    (hSA : SA ⊆ sizeBlockA) (hSB : SB ⊆ sizeBlockB) :
    cutWeight sizeCounterexampleGraph SA SB ≤ (SB.card : ℝ) := by
  rw [cutWeight_symm, cutWeight_eq_sum]
  calc
    ∑ b ∈ SB, ∑ a ∈ SA, sizeCounterexampleGraph.weight b a
      ≤ ∑ _b ∈ SB, (1 : ℝ) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hb' := mem_sizeBlockB.mp (hSB hb)
        obtain ⟨b₀, rfl⟩ := hb'
        have hle_all : ∑ a ∈ SA, sizeCounterexampleGraph.weight (.inr (.inl b₀)) a ≤
            ∑ a ∈ sizeBlockA, sizeCounterexampleGraph.weight (.inr (.inl b₀)) a :=
          Finset.sum_le_sum_of_subset_of_nonneg hSA fun _ _ _ ↦
            sizeCounterexampleGraph.weight_nonneg _ _
        have hall : ∑ a ∈ sizeBlockA, sizeCounterexampleGraph.weight (.inr (.inl b₀)) a = 1 := by
          simp only [sizeBlockA, Finset.sum_map, Function.Embedding.inl_apply,
            sizeCounterexampleGraph, Fin.sum_univ_four]
          norm_num
        linarith
    _ = (SB.card : ℝ) := by simp

private theorem sizeGraph_feasible_A :
    IsDCMSPFeasible sizeCounterexampleGraph (1 / 200) 3 sizeBlockA := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_sizeBlockA]; omega, fun v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_sizeBlockA.mp hv
  have hex : ∃ a' : Fin 4, a' ≠ a := by
    by_cases h0 : a = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun heq ↦ h0 heq.symm⟩
  obtain ⟨a', hne⟩ := hex
  refine ⟨.inl a', mem_sizeBlockA.mpr ⟨a', rfl⟩, by simp [hne], ?_⟩
  simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem sizeGraph_feasible_AB_p2 :
    IsDCMSPFeasible sizeCounterexampleGraph (1 / 200) 5 (sizeBlockA ∪ sizeBlockB) := by
  rw [isDCMSPFeasible_iff]
  have hcard : (sizeBlockA ∪ sizeBlockB).card = 6 := by
    rw [Finset.card_union_of_disjoint disjoint_sizeBlockA_B, card_sizeBlockA, card_sizeBlockB]
  refine ⟨by omega, fun v hv ↦ ?_⟩
  rcases Finset.mem_union.mp hv with hvA | hvB
  · obtain ⟨u, hu, hne, hw⟩ := (isDCMSPFeasible_iff.mp sizeGraph_feasible_A).2 v hvA
    exact ⟨u, Finset.mem_union_left sizeBlockB hu, hne, hw⟩
  · obtain ⟨b, rfl⟩ := mem_sizeBlockB.mp hvB
    refine ⟨.inl 0, Finset.mem_union_left sizeBlockB (mem_sizeBlockA.mpr ⟨0, rfl⟩),
      by simp, ?_⟩
    simp only [sizeCounterexampleGraph, ↓reduceIte]
    norm_num

private theorem sizeGraph_avg_AB :
    avgSimilarity sizeCounterexampleGraph (sizeBlockA ∪ sizeBlockB) = 17 / 12 := by
  have hcard : (sizeBlockA ∪ sizeBlockB).card = 6 := by
    rw [Finset.card_union_of_disjoint disjoint_sizeBlockA_B, card_sizeBlockA, card_sizeBlockB]
  rw [avgSimilarity_eq_div,
    totalWeight_union_of_disjoint sizeCounterexampleGraph disjoint_sizeBlockA_B,
    sizeGraph_totalWeight_A, sizeGraph_totalWeight_B, sizeGraph_cut_A_B, hcard]
  norm_num

private theorem sizeGraph_feasible_H_rem :
    IsDCMSPFeasible sizeCounterexampleGraph (1 / 200) 2 sizeBlockH := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_sizeBlockH]; omega, fun v hv ↦ ?_⟩
  obtain ⟨h, rfl⟩ := mem_sizeBlockH.mp hv
  have hex : ∃ h' : Fin 61, h' ≠ h := by
    by_cases h0 : h = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun heq ↦ h0 heq.symm⟩
  obtain ⟨h', hne⟩ := hex
  refine ⟨.inr (.inr h'), mem_sizeBlockH.mpr ⟨h', rfl⟩, by simp [hne], ?_⟩
  simp only [sizeCounterexampleGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem sizeGraph_strict_max_A {F : Finset SizeV} (hFne : F.Nonempty)
    (hF : F ≠ sizeBlockA) :
    avgSimilarity sizeCounterexampleGraph F < 3 / 2 := by
  let FA := F ∩ sizeBlockA
  let FB := F ∩ sizeBlockB
  let FH := F ∩ sizeBlockH
  have hFAsub : FA ⊆ sizeBlockA := Finset.inter_subset_right
  have hFBsub : FB ⊆ sizeBlockB := Finset.inter_subset_right
  have hFHsub : FH ⊆ sizeBlockH := Finset.inter_subset_right
  have hdisjAB : Disjoint FA FB :=
    Disjoint.mono hFAsub hFBsub disjoint_sizeBlockA_B
  have hdisjAB_H : Disjoint (FA ∪ FB) FH :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono hFAsub hFHsub disjoint_sizeBlockA_H,
       Disjoint.mono hFBsub hFHsub disjoint_sizeBlockB_H⟩
  have hFdecomp : FA ∪ FB ∪ FH = F := by
    ext x
    simp only [FA, FB, FH, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hmem : x ∈ sizeBlockA ∪ sizeBlockB ∪ sizeBlockH := by
        rw [union_sizeBlocks]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hmem with hAB | hH
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact Or.inl (Or.inl ⟨hx, hA⟩)
        · exact Or.inl (Or.inr ⟨hx, hB⟩)
      · exact Or.inr ⟨hx, hH⟩
  have hcard : (F.card : ℝ) = (FA.card : ℝ) + (FB.card : ℝ) + (FH.card : ℝ) := by
    rw [← hFdecomp, Finset.card_union_of_disjoint hdisjAB_H,
      Finset.card_union_of_disjoint hdisjAB, Nat.cast_add, Nat.cast_add]
  have hcutH : cutWeight sizeCounterexampleGraph (FA ∪ FB) FH = 0 :=
    cutWeight_eq_zero_of_forall_zero sizeCounterexampleGraph fun u hu v hv ↦
      sizeGraph_weight_AB_H_zero (Finset.union_subset_union hFAsub hFBsub hu) (hFHsub hv)
  have hW : totalWeight sizeCounterexampleGraph F =
      totalWeight sizeCounterexampleGraph FA + totalWeight sizeCounterexampleGraph FB +
      cutWeight sizeCounterexampleGraph FA FB + totalWeight sizeCounterexampleGraph FH := by
    rw [← hFdecomp, totalWeight_union_of_disjoint sizeCounterexampleGraph hdisjAB_H,
      totalWeight_union_of_disjoint sizeCounterexampleGraph hdisjAB, hcutH, add_zero]
  have hWA : totalWeight sizeCounterexampleGraph FA ≤
      (FA.card : ℝ) * ((FA.card : ℝ) - 1) / 2 := by
    have h := totalWeight_le_of_forall_le sizeCounterexampleGraph (F := FA) (c := 1)
      fun _ hu _ hv hne ↦ (sizeGraph_weight_A (hFAsub hu) (hFAsub hv) hne).le
    linarith
  have hWB : totalWeight sizeCounterexampleGraph FB ≤
      (FB.card : ℝ) * ((FB.card : ℝ) - 1) / 4 := by
    have h := totalWeight_le_of_forall_le sizeCounterexampleGraph (F := FB) (c := 1 / 2)
      fun _ hu _ hv hne ↦ (sizeGraph_weight_B (hFBsub hu) (hFBsub hv) hne).le
    linarith
  have hWH : totalWeight sizeCounterexampleGraph FH ≤
      (FH.card : ℝ) * ((FH.card : ℝ) - 1) / 200 := by
    have h := totalWeight_le_of_forall_le sizeCounterexampleGraph (F := FH) (c := 1 / 100)
      fun _ hu _ hv hne ↦ (sizeGraph_weight_H (hFHsub hu) (hFHsub hv) hne).le
    linarith
  have hcutAB : cutWeight sizeCounterexampleGraph FA FB ≤ (FB.card : ℝ) :=
    sizeGraph_cut_subA_subB hFAsub hFBsub
  have hcFA : FA.card ≤ 4 := (Finset.card_le_card hFAsub).trans_eq card_sizeBlockA
  have hcFB : FB.card ≤ 2 := (Finset.card_le_card hFBsub).trans_eq card_sizeBlockB
  have hcFH : FH.card ≤ 61 := (Finset.card_le_card hFHsub).trans_eq card_sizeBlockH
  have hcFA_r : (FA.card : ℝ) ≤ 4 := by exact_mod_cast hcFA
  have hcFB_r : (FB.card : ℝ) ≤ 2 := by exact_mod_cast hcFB
  have hcFH_r : (FH.card : ℝ) ≤ 61 := by exact_mod_cast hcFH
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos, hW, hcard]
  have hpartA : totalWeight sizeCounterexampleGraph FA ≤ (3 / 2 : ℝ) * (FA.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ (FA.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpartB : totalWeight sizeCounterexampleGraph FB + cutWeight sizeCounterexampleGraph FA FB ≤
      (5 / 4 : ℝ) * (FB.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ (FB.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpartH : totalWeight sizeCounterexampleGraph FH ≤ (3 / 10 : ℝ) * (FH.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ (FH.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_cases hBpos : 0 < FB.card
  · have hBpos_r : (0 : ℝ) < (FB.card : ℝ) := Nat.cast_pos.mpr hBpos
    nlinarith
  · by_cases hHpos : 0 < FH.card
    · have hHpos_r : (0 : ℝ) < (FH.card : ℝ) := Nat.cast_pos.mpr hHpos
      nlinarith
    · have hFBe : FB = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFHe : FH = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFAeqF : FA = F := by
        rw [← hFdecomp, hFBe, hFHe, Finset.union_empty, Finset.union_empty]
      have hcFAlt : FA.card < 4 := by
        by_contra hge
        have heq_card : FA.card = sizeBlockA.card := by rw [card_sizeBlockA]; omega
        have hFAeqA : FA = sizeBlockA := Finset.eq_of_subset_of_card_le hFAsub (by omega)
        exact hF (hFAeqF.symm.trans hFAeqA)
      have hcFA_le3 : (FA.card : ℝ) ≤ 3 := by exact_mod_cast (Nat.lt_succ_iff.mp hcFAlt)
      have hcFA_pos : (0 : ℝ) < (FA.card : ℝ) := by
        rw [hFAeqF]; exact hFpos
      nlinarith

private theorem sizeGraph_strict_max_H_rem {F : Finset SizeV}
    (hFsub : F ⊆ Finset.univ \ sizeBlockA) (hFne : F.Nonempty) (hF : F ≠ sizeBlockH) :
    avgSimilarity sizeCounterexampleGraph F < 3 / 10 := by
  rw [univ_sdiff_sizeBlockA] at hFsub
  let FB := F ∩ sizeBlockB
  let FH := F ∩ sizeBlockH
  have hFBsub : FB ⊆ sizeBlockB := Finset.inter_subset_right
  have hFHsub : FH ⊆ sizeBlockH := Finset.inter_subset_right
  have hdisj : Disjoint FB FH := Disjoint.mono hFBsub hFHsub disjoint_sizeBlockB_H
  have hFdecomp : FB ∪ FH = F := by
    ext x
    simp only [FB, FH, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hFsub hx) with hB | hH
      · exact Or.inl ⟨hx, hB⟩
      · exact Or.inr ⟨hx, hH⟩
  have hcard : (F.card : ℝ) = (FB.card : ℝ) + (FH.card : ℝ) := by
    rw [← hFdecomp, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hcut : cutWeight sizeCounterexampleGraph FB FH = 0 :=
    cutWeight_eq_zero_of_forall_zero sizeCounterexampleGraph fun u hu v hv ↦
      sizeGraph_weight_AB_H_zero (Finset.mem_union_right sizeBlockA (hFBsub hu)) (hFHsub hv)
  have hW : totalWeight sizeCounterexampleGraph F =
      totalWeight sizeCounterexampleGraph FB + totalWeight sizeCounterexampleGraph FH := by
    rw [← hFdecomp, totalWeight_union_of_disjoint sizeCounterexampleGraph hdisj, hcut, add_zero]
  have hWB : totalWeight sizeCounterexampleGraph FB ≤
      (FB.card : ℝ) * ((FB.card : ℝ) - 1) / 4 := by
    have h := totalWeight_le_of_forall_le sizeCounterexampleGraph (F := FB) (c := 1 / 2)
      fun _ hu _ hv hne ↦ (sizeGraph_weight_B (hFBsub hu) (hFBsub hv) hne).le
    linarith
  have hWH : totalWeight sizeCounterexampleGraph FH ≤
      (FH.card : ℝ) * ((FH.card : ℝ) - 1) / 200 := by
    have h := totalWeight_le_of_forall_le sizeCounterexampleGraph (F := FH) (c := 1 / 100)
      fun _ hu _ hv hne ↦ (sizeGraph_weight_H (hFHsub hu) (hFHsub hv) hne).le
    linarith
  have hcFB : FB.card ≤ 2 := (Finset.card_le_card hFBsub).trans_eq card_sizeBlockB
  have hcFH : FH.card ≤ 61 := (Finset.card_le_card hFHsub).trans_eq card_sizeBlockH
  have hcFB_r : (FB.card : ℝ) ≤ 2 := by exact_mod_cast hcFB
  have hcFH_r : (FH.card : ℝ) ≤ 61 := by exact_mod_cast hcFH
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos, hW, hcard]
  have hpartB : totalWeight sizeCounterexampleGraph FB ≤ (1 / 4 : ℝ) * (FB.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ (FB.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpartH : totalWeight sizeCounterexampleGraph FH ≤ (3 / 10 : ℝ) * (FH.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ (FH.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_cases hBpos : 0 < FB.card
  · have hBpos_r : (0 : ℝ) < (FB.card : ℝ) := Nat.cast_pos.mpr hBpos
    nlinarith
  · have hFBe : FB = ∅ := Finset.card_eq_zero.mp (by omega)
    have hFHeqF : FH = F := by
      rw [← hFdecomp, hFBe, Finset.empty_union]
    have hcFHlt : FH.card < 61 := by
      by_contra hge
      have hFHeqH : FH = sizeBlockH :=
        Finset.eq_of_subset_of_card_le hFHsub (by rw [card_sizeBlockH]; omega)
      exact hF (hFHeqF.symm.trans hFHeqH)
    have hcFH_le60 : (FH.card : ℝ) ≤ 60 := by exact_mod_cast (Nat.lt_succ_iff.mp hcFHlt)
    have hcFH_pos : (0 : ℝ) < (FH.card : ℝ) := by
      rw [hFHeqF]; exact hFpos
    nlinarith

private theorem sizeGraph_inc_H_in_univ {h : SizeV} (hh : h ∈ sizeBlockH) :
    incidentWeight sizeCounterexampleGraph Finset.univ h = 3 / 5 := by
  obtain ⟨k, rfl⟩ := mem_sizeBlockH.mp hh
  rw [← union_sizeBlocks,
    incidentWeight_union_of_disjoint sizeCounterexampleGraph
      (Finset.disjoint_union_left.mpr ⟨disjoint_sizeBlockA_H, disjoint_sizeBlockB_H⟩)]
  have hAB0 : incidentWeight sizeCounterexampleGraph (sizeBlockA ∪ sizeBlockB) (.inr (.inr k)) =
      0 := by
    rw [incidentWeight_eq_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [sizeCounterexampleGraph.weight_symm]
    exact sizeGraph_weight_AB_H_zero hu (mem_sizeBlockH.mpr ⟨k, rfl⟩)
  rw [hAB0, zero_add, incidentWeight_eq_sum]
  rw [← Finset.add_sum_erase sizeBlockH _ (mem_sizeBlockH.mpr ⟨k, rfl⟩),
    sizeCounterexampleGraph.weight_self, zero_add]
  have hcongr : ∑ t ∈ sizeBlockH.erase (.inr (.inr k)),
      sizeCounterexampleGraph.weight (.inr (.inr k)) t =
      ∑ _t ∈ sizeBlockH.erase (.inr (.inr k)), (1 / 100 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦
      sizeGraph_weight_H (mem_sizeBlockH.mpr ⟨k, rfl⟩) (Finset.mem_of_mem_erase ht)
        (Finset.ne_of_mem_erase ht).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_sizeBlockH.mpr ⟨k, rfl⟩),
    card_sizeBlockH, nsmul_eq_mul]
  norm_num

private theorem sizeGraph_inc_A_in_A {a : SizeV} (ha : a ∈ sizeBlockA) :
    incidentWeight sizeCounterexampleGraph sizeBlockA a = 3 := by
  rw [incidentWeight_eq_sum, ← Finset.add_sum_erase sizeBlockA _ ha,
    sizeCounterexampleGraph.weight_self, zero_add]
  have hcongr : ∑ t ∈ sizeBlockA.erase a, sizeCounterexampleGraph.weight a t =
      ∑ _t ∈ sizeBlockA.erase a, (1 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦
      sizeGraph_weight_A ha (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem ha, card_sizeBlockA, nsmul_eq_mul]
  norm_num

private theorem sizeGraph_inc_B_in_AB {b : SizeV} (hb : b ∈ sizeBlockB) :
    incidentWeight sizeCounterexampleGraph (sizeBlockA ∪ sizeBlockB) b = 3 / 2 := by
  obtain ⟨b₀, rfl⟩ := mem_sizeBlockB.mp hb
  rw [incidentWeight_union_of_disjoint sizeCounterexampleGraph disjoint_sizeBlockA_B]
  have hA : incidentWeight sizeCounterexampleGraph sizeBlockA (.inr (.inl b₀)) = 1 := by
    rw [incidentWeight_eq_sum]
    simp only [sizeBlockA, Finset.sum_map, Function.Embedding.inl_apply,
      sizeCounterexampleGraph, Fin.sum_univ_four]
    norm_num
  have hB : incidentWeight sizeCounterexampleGraph sizeBlockB (.inr (.inl b₀)) = 1 / 2 := by
    rw [incidentWeight_eq_sum, ← Finset.add_sum_erase sizeBlockB _ (mem_sizeBlockB.mpr ⟨b₀, rfl⟩),
      sizeCounterexampleGraph.weight_self, zero_add]
    have hcongr : ∑ t ∈ sizeBlockB.erase (.inr (.inl b₀)),
        sizeCounterexampleGraph.weight (.inr (.inl b₀)) t =
        ∑ _t ∈ sizeBlockB.erase (.inr (.inl b₀)), (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun t ht ↦
        sizeGraph_weight_B (mem_sizeBlockB.mpr ⟨b₀, rfl⟩) (Finset.mem_of_mem_erase ht)
          (Finset.ne_of_mem_erase ht).symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_sizeBlockB.mpr ⟨b₀, rfl⟩),
      card_sizeBlockB, nsmul_eq_mul]
    norm_num
  linarith

private theorem sizeGraph_inc_B_in_BH {b : SizeV} (hb : b ∈ sizeBlockB) :
    incidentWeight sizeCounterexampleGraph (sizeBlockB ∪ sizeBlockH) b = 1 / 2 := by
  obtain ⟨b₀, rfl⟩ := mem_sizeBlockB.mp hb
  rw [incidentWeight_union_of_disjoint sizeCounterexampleGraph disjoint_sizeBlockB_H]
  have hH0 : incidentWeight sizeCounterexampleGraph sizeBlockH (.inr (.inl b₀)) = 0 := by
    rw [incidentWeight_eq_sum]
    refine Finset.sum_eq_zero fun t ht ↦
      sizeGraph_weight_AB_H_zero (Finset.mem_union_right sizeBlockA (mem_sizeBlockB.mpr ⟨b₀, rfl⟩))
        ht
  have hB : incidentWeight sizeCounterexampleGraph sizeBlockB (.inr (.inl b₀)) = 1 / 2 := by
    rw [incidentWeight_eq_sum, ← Finset.add_sum_erase sizeBlockB _ (mem_sizeBlockB.mpr ⟨b₀, rfl⟩),
      sizeCounterexampleGraph.weight_self, zero_add]
    have hcongr : ∑ t ∈ sizeBlockB.erase (.inr (.inl b₀)),
        sizeCounterexampleGraph.weight (.inr (.inl b₀)) t =
        ∑ _t ∈ sizeBlockB.erase (.inr (.inl b₀)), (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun t ht ↦
        sizeGraph_weight_B (mem_sizeBlockB.mpr ⟨b₀, rfl⟩) (Finset.mem_of_mem_erase ht)
          (Finset.ne_of_mem_erase ht).symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_sizeBlockB.mpr ⟨b₀, rfl⟩),
      card_sizeBlockB, nsmul_eq_mul]
    norm_num
  linarith

private theorem sizeGraph_inc_H_in_H {h : SizeV} (hh : h ∈ sizeBlockH) :
    incidentWeight sizeCounterexampleGraph sizeBlockH h = 3 / 5 := by
  have huniv := sizeGraph_inc_H_in_univ hh
  rw [← union_sizeBlocks,
    incidentWeight_union_of_disjoint sizeCounterexampleGraph
      (Finset.disjoint_union_left.mpr ⟨disjoint_sizeBlockA_H, disjoint_sizeBlockB_H⟩)] at huniv
  have hAB0 : incidentWeight sizeCounterexampleGraph (sizeBlockA ∪ sizeBlockB) h = 0 := by
    rw [incidentWeight_eq_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [sizeCounterexampleGraph.weight_symm]
    exact sizeGraph_weight_AB_H_zero hu hh
  linarith

/-- On `sizeCounterexampleGraph` with `(s = 1/200, p₁ = 3)`, `sizeBlockA` is the exact optimal
DCMSP solution. -/
theorem sizeCounterexample_opt_p1 :
    IsOptimalDCMSP sizeCounterexampleGraph Finset.univ (1 / 200) 3 sizeBlockA := by
  rw [isOptimalDCMSP_iff]
  refine ⟨Finset.subset_univ _, sizeGraph_feasible_A, fun F _ hF ↦ ?_⟩
  by_cases hFA : F = sizeBlockA
  · subst hFA; exact le_rfl
  · rw [sizeGraph_avg_A]
    exact (sizeGraph_strict_max_A hF.nonempty hFA).le

/-- On `sizeCounterexampleGraph` with `(s = 1/200, p₁ = 3)`, `sizeBlockA` is the unique output of
Algorithm 2 (Modified SGSEL) under any tie-breaking and for both `includeInit = false` and
`true`. -/
theorem sizeCounterexample_unique_sgsel_p1 (includeInit : Bool) (F₁ : Finset SizeV) :
    IsModifiedSGSELOutput sizeCounterexampleGraph Finset.univ (1 / 200) 3 includeInit F₁ ↔
      F₁ = sizeBlockA := by
  refine isModifiedSGSELOutput_iff_eq_of_strict_unique_opt includeInit sizeGraph_feasible_A
    (fun F _ hF hne ↦ by rw [sizeGraph_avg_A]; exact sizeGraph_strict_max_A hF.nonempty hne)
    (fun seq htrace ↦ ?_) F₁
  rw [sizeGraph_simFiltered_univ] at htrace
  have htrace1 : IsPeelingTrace sizeCounterexampleGraph
      (sizeBlockH ∪ (sizeBlockA ∪ sizeBlockB)) seq := by
    have hun : sizeBlockH ∪ (sizeBlockA ∪ sizeBlockB) = Finset.univ := by
      rw [Finset.union_comm, union_sizeBlocks]
    rwa [hun]
  have hdisj1 : Disjoint sizeBlockH (sizeBlockA ∪ sizeBlockB) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_sizeBlockA_H.symm, disjoint_sizeBlockB_H.symm⟩
  have hHne : sizeBlockH.Nonempty := ⟨.inr (.inr 0), mem_sizeBlockH.mpr ⟨0, rfl⟩⟩
  have hAB_tail : sizeBlockA ∪ sizeBlockB ∈ seq.tail := by
    refine mem_tail_of_isPeelingTrace_dom hdisj1 hHne (fun v hv u hu ↦ ?_) htrace1
    have hun : sizeBlockH ∪ (sizeBlockA ∪ sizeBlockB) = Finset.univ := by
      rw [Finset.union_comm, union_sizeBlocks]
    rw [hun, sizeGraph_inc_H_in_univ hv]
    rcases Finset.mem_union.mp hu with huA | huB
    · have hge := incidentWeight_mono sizeCounterexampleGraph
        (Finset.subset_union_left (s₁ := sizeBlockA) (s₂ := sizeBlockB)) u
      rw [sizeGraph_inc_A_in_A huA] at hge
      linarith
    · rw [sizeGraph_inc_B_in_AB huB]
      norm_num
  refine mem_tail_of_isPeelingTrace_trans htrace hAB_tail fun s hs ↦ ?_
  have hs' : IsPeelingTrace sizeCounterexampleGraph (sizeBlockB ∪ sizeBlockA) s := by
    rwa [Finset.union_comm]
  have hBne : sizeBlockB.Nonempty := ⟨.inr (.inl 0), mem_sizeBlockB.mpr ⟨0, rfl⟩⟩
  refine mem_tail_of_isPeelingTrace_dom disjoint_sizeBlockA_B.symm hBne (fun v hv u hu ↦ ?_) hs'
  rw [Finset.union_comm, sizeGraph_inc_B_in_AB hv, sizeGraph_inc_A_in_A hu]
  norm_num

/-- On `V \ sizeBlockA` with `(s = 1/200, p₂ - p₁ = 2)`, `sizeBlockH` is the exact optimal
DCMSP solution. -/
theorem sizeCounterexample_opt_rem :
    IsOptimalDCMSP sizeCounterexampleGraph (Finset.univ \ sizeBlockA) (1 / 200) 2 sizeBlockH := by
  rw [isOptimalDCMSP_iff]
  refine ⟨by rw [univ_sdiff_sizeBlockA]; exact Finset.subset_union_right,
    sizeGraph_feasible_H_rem, fun F hFsub hF ↦ ?_⟩
  by_cases hFH : F = sizeBlockH
  · subst hFH; exact le_rfl
  · rw [sizeGraph_avg_H]
    exact (sizeGraph_strict_max_H_rem hFsub hF.nonempty hFH).le

/-- On `V \ sizeBlockA` with `(s = 1/200, p₂ - p₁ = 2)`, `sizeBlockH` is the unique output of
Algorithm 2 (Modified SGSEL) under any tie-breaking and for both `includeInit = false` and
`true`. -/
theorem sizeCounterexample_unique_sgsel_rem (includeInit : Bool) (F₂ : Finset SizeV) :
    IsModifiedSGSELOutput sizeCounterexampleGraph (Finset.univ \ sizeBlockA)
      (1 / 200) 2 includeInit F₂ ↔ F₂ = sizeBlockH := by
  refine isModifiedSGSELOutput_iff_eq_of_strict_unique_opt includeInit sizeGraph_feasible_H_rem
    (fun F hFsub hF hne ↦ by
      rw [sizeGraph_avg_H]; exact sizeGraph_strict_max_H_rem hFsub hF.nonempty hne)
    (fun seq htrace ↦ ?_) F₂
  rw [sizeGraph_simFiltered_rem] at htrace
  have hBne : sizeBlockB.Nonempty := ⟨.inr (.inl 0), mem_sizeBlockB.mpr ⟨0, rfl⟩⟩
  refine mem_tail_of_isPeelingTrace_dom disjoint_sizeBlockB_H hBne (fun v hv u hu ↦ ?_) htrace
  rw [sizeGraph_inc_B_in_BH hv, sizeGraph_inc_H_in_H hu]
  norm_num

/-- Any subset `F` containing `sizeBlockA ∪ sizeBlockH` fails the `1/3`-approximation bound on
`(sizeCounterexampleGraph, 1/200, 5)` because `α(F) ≤ 134/325 < 17/36 = α(A ∪ B) / 3`. -/
theorem sizeCounterexample_not_thirdApprox_of_superset {F : Finset SizeV}
    (hsub : sizeBlockA ∪ sizeBlockH ⊆ F) :
    ¬ IsThirdApproxDCMSP sizeCounterexampleGraph Finset.univ (1 / 200) 5 F := by
  intro happrox
  rw [isThirdApproxDCMSP_iff] at happrox
  have hlb := happrox.2.2 (sizeBlockA ∪ sizeBlockB) (Finset.subset_univ _) sizeGraph_feasible_AB_p2
  rw [sizeGraph_avg_AB] at hlb
  have hcard_ge : 65 ≤ F.card := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint disjoint_sizeBlockA_H, card_sizeBlockA, card_sizeBlockH] at h
    omega
  have hcard_r : (65 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard_ge
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by linarith
  have hW_le : totalWeight sizeCounterexampleGraph F ≤ 134 / 5 := by
    have h := totalWeight_mono sizeCounterexampleGraph (Finset.subset_univ F)
    rwa [sizeGraph_totalWeight_univ] at h
  have hα_le : avgSimilarity sizeCounterexampleGraph F ≤ (134 / 5 : ℝ) / 65 := by
    rw [avgSimilarity_eq_div, div_le_iff₀ hFpos]
    nlinarith
  linarith

/-- **Refutation of Theorem 1 (`main.tex:337-349`)**:
On `sizeCounterexampleGraph` (`s = 1/200`, `p₁ = 3`, `p₂ = 5`, `Δp = 2 > 0`), there exists a
unique optimal and Modified-SGSEL solution `F₁ = sizeBlockA` for `(G, s, p₁)` (with `p₂ > |F₁|`,
so DCSEL enters the size-increase branch), DCSEL's size-increase step is inhabited for every
`includeInit : Bool`, and **every** output `F_out` of DCSEL fails to be a `1/3`-approximation for
`(G, s, p₂)`. -/
theorem not_theorem_dcsel_dynamic_size (includeInit : Bool) :
    ∃ (F₁ : Finset SizeV),
      IsOptimalDCMSP sizeCounterexampleGraph Finset.univ (1 / 200) 3 F₁ ∧
      IsModifiedSGSELOutput sizeCounterexampleGraph Finset.univ (1 / 200) 3 includeInit F₁ ∧
      F₁.card < 5 ∧
      (∃ F_out, IsDCSELSizeIncreaseOutput sizeCounterexampleGraph Finset.univ
        (1 / 200) 3 5 includeInit F₁ F_out) ∧
      ∀ F_out, IsDCSELSizeIncreaseOutput sizeCounterexampleGraph Finset.univ
        (1 / 200) 3 5 includeInit F₁ F_out →
        ¬ IsThirdApproxDCMSP sizeCounterexampleGraph Finset.univ (1 / 200) 5 F_out := by
  refine ⟨sizeBlockA, sizeCounterexample_opt_p1,
    (sizeCounterexample_unique_sgsel_p1 includeInit sizeBlockA).mpr rfl,
    by rw [card_sizeBlockA]; omega, ?_, ?_⟩
  · obtain ⟨F_out, hcl⟩ := exists_isGreedyClosure sizeCounterexampleGraph
      (Finset.subset_univ (sizeBlockA ∪ sizeBlockH))
    refine ⟨F_out, ?_⟩
    rw [isDCSELSizeIncreaseOutput_iff]
    exact ⟨sizeBlockH, (sizeCounterexample_unique_sgsel_rem includeInit sizeBlockH).mpr rfl, hcl⟩
  · intro F_out hdcsel
    rw [isDCSELSizeIncreaseOutput_iff] at hdcsel
    obtain ⟨F₂, hF₂, hcl⟩ := hdcsel
    have hF₂eq : F₂ = sizeBlockH :=
      (sizeCounterexample_unique_sgsel_rem includeInit F₂).mp hF₂
    subst hF₂eq
    have hsub := (subset_of_isGreedyClosure (Finset.subset_univ _) hcl).1
    exact sizeCounterexample_not_thirdApprox_of_superset hsub

/-- **Refutation of the unconstrained EDCMSP union claim (`main.tex:223-229, 341-349`) and
sharpness of Lemma 1 (`easiest_case`)**:
On the disjoint partition `G₁ = sizeBlockA`, `G₂ = sizeBlockB ∪ sizeBlockH` with `s = 1/200`,
`p₁ = 3`, `p₂ = 2`, the exact optimal solutions `F₁ = OPT₁ = sizeBlockA` on `G₁` and
`F₂ = OPT₂ = sizeBlockH` on `G₂` satisfy `α(𝔽) ≤ α(OPT₁)` (since `17/12 ≤ 3/2`) yet violate
`α(𝔽) ≤ α(OPT₂)` (`17/12 > 3/10`), and their union `F₁ ∪ F₂` fails to be a `1/3`-approximation
for EDCMSP on `G₁ ∪ G₂` with size constraint `p₁ + p₂ = 5`. -/
theorem not_edcmsp_union_thirdApprox :
    ∃ (G₁ G₂ F₁ F₂ : Finset SizeV),
      Disjoint G₁ G₂ ∧
      IsOptimalDCMSP sizeCounterexampleGraph G₁ (1 / 200) 3 F₁ ∧
      IsOptimalDCMSP sizeCounterexampleGraph G₂ (1 / 200) 2 F₂ ∧
      ¬ IsThirdApproxDCMSP sizeCounterexampleGraph (G₁ ∪ G₂) (1 / 200) (3 + 2) (F₁ ∪ F₂) := by
  let G₁ := sizeBlockA
  let G₂ := sizeBlockB ∪ sizeBlockH
  have hdisj : Disjoint G₁ G₂ :=
    Finset.disjoint_union_right.mpr ⟨disjoint_sizeBlockA_B, disjoint_sizeBlockA_H⟩
  have hun : G₁ ∪ G₂ = Finset.univ := by
    rw [← Finset.union_assoc]
    exact union_sizeBlocks
  refine ⟨G₁, G₂, sizeBlockA, sizeBlockH, hdisj, ?_, ?_, ?_⟩
  · rw [isOptimalDCMSP_iff]
    refine ⟨Finset.Subset.rfl, sizeGraph_feasible_A, fun F _ hF ↦ ?_⟩
    by_cases hFA : F = sizeBlockA
    · subst hFA; exact le_rfl
    · rw [sizeGraph_avg_A]; exact (sizeGraph_strict_max_A hF.nonempty hFA).le
  · have h := sizeCounterexample_opt_rem
    rwa [univ_sdiff_sizeBlockA] at h
  · rw [hun]
    exact sizeCounterexample_not_thirdApprox_of_superset Finset.Subset.rfl

end SizeCounterexample

end Papers.arxiv_2402_18883
