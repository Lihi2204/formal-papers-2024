module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.MatchingsBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Winning Strategies, Repairs, and Refutations on Matchings

This module completes the Section 4.1 (*Matchings*) formalization of *A Little Aggression Goes a
Long Way* (`arXiv:2406.05742`), excluding the 6-edge counterexample to Theorem Part (b) (proved in
`MatchingsCounterexample.lean`).

## Main results

* `Papers.arxiv_2406_05742.raj_winningStrategy_matching_of_three_le_of_two_le` and
  `Papers.arxiv_2406_05742.raj_winningStrategy_of_isPerfectMatching_of_three_le_of_two_le`: Raj
  wins on any matching with `m ≥ 3` edges and equal budget `T ≥ 2`.
* `Papers.arxiv_2406_05742.not_lata_drawingStrategy_matching_of_two_le` and
  `Papers.arxiv_2406_05742.not_lata_drawingStrategy_matching_four_two`: Case-2 refutation of
  the unlabeled Lemma (`main.tex:356`) asserting that Lata draws whenever `m ≥ 2 * T`.
* `Papers.arxiv_2406_05742.raj_winningStrategy_two_edges_two_troops`,
  `Papers.arxiv_2406_05742.not_lata_drawingStrategy_two_edges_two_troops`,
  `Papers.arxiv_2406_05742.lata_drawingStrategy_one_edge`,
  `Papers.arxiv_2406_05742.lata_drawingStrategy_two_edges_of_ne_two`, and
  `Papers.arxiv_2406_05742.lata_territoryDrawingStrategy_two_edges`: Case-1 counterexample at
  `m = 2, T = 2` and sharp repair of **Observation `lem:2edges-draw`**.
* `Papers.arxiv_2406_05742.raj_territoryWinningStrategy_three_edges` and
  `Papers.arxiv_2406_05742.raj_winningStrategy_three_edges_nine`: **Lemma
  `lem:3edges9troops-win`** (generalized to `T ≥ 7`, strictly by territories).
* `Papers.arxiv_2406_05742.raj_territoryWinningStrategy_four_edges` and
  `Papers.arxiv_2406_05742.raj_winningStrategy_four_edges_ten`: **Lemma
  `lem:4edges10troops-win`** (strictly by territories).
* `Papers.arxiv_2406_05742.raj_strongWinningStrategy_four_edges` and
  `Papers.arxiv_2406_05742.raj_strongWinningStrategy_four_edges_le_nine`: **Lemma
  `lem:4edges10troops-strongwin`** (generalized to `T_R ≥ 10, T_L < T_R`).
* `Papers.arxiv_2406_05742.raj_winningStrategy_matching_of_ge_four`: Section 4.1 **Theorem
  Part (a)** (`N ≥ 4, T ≥ N + 6`).

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

/-! ### Reusable single-vertex and empty-edge matching helpers -/

private theorem edgeSums_update_empty {m : ℕ} {f₁ f₂ f₁' f₂' : Fin m × Bool → ℕ} {i : Fin m}
    (he : IsEmptyEdge f₁ f₂ i)
    (hne : ∀ j, j ≠ i →
      edgeSurvL f₁' f₂' j = edgeSurvL f₁ f₂ j ∧
      edgeSurvR f₁' f₂' j = edgeSurvR f₁ f₂ j ∧
      edgeTroopsL f₁' f₂' j = edgeTroopsL f₁ f₂ j ∧
      edgeTroopsR f₁' f₂' j = edgeTroopsR f₁ f₂ j) :
    matchingSurvL f₁' f₂' = matchingSurvL f₁ f₂ + edgeSurvL f₁' f₂' i ∧
    matchingSurvR f₁' f₂' = matchingSurvR f₁ f₂ + edgeSurvR f₁' f₂' i ∧
    matchingTroopsL f₁' f₂' = matchingTroopsL f₁ f₂ + edgeTroopsL f₁' f₂' i ∧
    matchingTroopsR f₁' f₂' = matchingTroopsR f₁ f₂ + edgeTroopsR f₁' f₂' i := by
  have hs1 := sum_update_single (edgeSurvL f₁ f₂) (edgeSurvL f₁' f₂') i (fun j hj => (hne j hj).1)
  have hs2 := sum_update_single (edgeSurvR f₁ f₂) (edgeSurvR f₁' f₂') i (fun j hj => (hne j hj).2.1)
  have hs3 := sum_update_single (edgeTroopsL f₁ f₂) (edgeTroopsL f₁' f₂') i
    (fun j hj => (hne j hj).2.2.1)
  have hs4 := sum_update_single (edgeTroopsR f₁ f₂) (edgeTroopsR f₁' f₂') i
    (fun j hj => (hne j hj).2.2.2)
  have hz1 := edgeSurvL_zero_of_empty he
  have hz2 := edgeSurvR_zero_of_empty he
  have hz3 := edgeTroopsL_zero_of_empty he
  have hz4 := edgeTroopsR_zero_of_empty he
  simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
    matchingTroopsR_eq_sum]
  omega

private theorem edgeSums_place_lata_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} {b : Bool}
    {a : ℕ} (he : IsEmptyEdge f₁ f₂ i) (ha : 0 < a) :
    let f₁' := placeAt f₁ (i, b) a
    matchingSurvL f₁' f₂ = matchingSurvL f₁ f₂ + 1 ∧
    matchingSurvR f₁' f₂ = matchingSurvR f₁ f₂ ∧
    matchingTroopsL f₁' f₂ = matchingTroopsL f₁ f₂ + a ∧
    matchingTroopsR f₁' f₂ = matchingTroopsR f₁ f₂ := by
  intro f₁'
  have hupd := edgeSums_update_empty (f₁' := f₁') (f₂' := f₂) he fun j hj => by
    have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    simp [f₁', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq,
      placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  rcases he with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hev : edgeSurvL f₁' f₂ i = 1 ∧ edgeSurvR f₁' f₂ i = 0 ∧
      edgeTroopsL f₁' f₂ i = a ∧ edgeTroopsR f₁' f₂ i = 0 := by
    cases b <;>
      simp [f₁', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply,
        h1, h2, h3, h4, ha]
  omega

private theorem edgeSums_place_raj_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} {b : Bool}
    {c : ℕ} (he : IsEmptyEdge f₁ f₂ i) (hc : 0 < c) :
    let f₂' := placeAt f₂ (i, b) c
    matchingSurvL f₁ f₂' = matchingSurvL f₁ f₂ ∧
    matchingSurvR f₁ f₂' = matchingSurvR f₁ f₂ + 1 ∧
    matchingTroopsL f₁ f₂' = matchingTroopsL f₁ f₂ ∧
    matchingTroopsR f₁ f₂' = matchingTroopsR f₁ f₂ + c := by
  intro f₂'
  have hupd := edgeSums_update_empty (f₁' := f₁) (f₂' := f₂') he fun j hj => by
    have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    simp [f₂', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq,
      placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  rcases he with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hev : edgeSurvL f₁ f₂' i = 0 ∧ edgeSurvR f₁ f₂' i = 1 ∧
      edgeTroopsL f₁ f₂' i = 0 ∧ edgeTroopsR f₁ f₂' i = c := by
    cases b <;>
      simp [f₂', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply,
        h1, h2, h3, h4, hc]
  omega

private theorem edgeSums_place_raj_both_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    {c₁ c₂ : ℕ} (he : IsEmptyEdge f₁ f₂ i) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let f₂' := placeAt (placeAt f₂ (i, false) c₁) (i, true) c₂
    matchingSurvL f₁ f₂' = matchingSurvL f₁ f₂ ∧
    matchingSurvR f₁ f₂' = matchingSurvR f₁ f₂ + 2 ∧
    matchingTroopsL f₁ f₂' = matchingTroopsL f₁ f₂ ∧
    matchingTroopsR f₁ f₂' = matchingTroopsR f₁ f₂ + c₁ + c₂ := by
  intro f₂'
  have hupd := edgeSums_update_empty (f₁' := f₁) (f₂' := f₂') he fun j hj => by
    have h1 : (j, false) ≠ (i, true) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (i, true) := fun h => hj (congrArg Prod.fst h)
    have h3 : (j, false) ≠ (i, false) := fun h => hj (congrArg Prod.fst h)
    have h4 : (j, true) ≠ (i, false) := fun h => hj (congrArg Prod.fst h)
    simp [f₂', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq,
      placeAt_of_ne _ h1, placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]
  rcases he with ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
  have hev : edgeSurvL f₁ f₂' i = 0 ∧ edgeSurvR f₁ f₂' i = 2 ∧
      edgeTroopsL f₁ f₂' i = 0 ∧ edgeTroopsR f₁ f₂' i = c₁ + c₂ := by
    simp [f₂', edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply,
      h1, h3, hc₁, hc₂]
  omega

private theorem edgeSums_place_lata_one_bound {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    {j₀ : Fin m} {c₀ : Bool} (hw : IsEmptyVertex f₁ f₂ (j₀, c₀)) :
    matchingSurvL (placeAt f₁ (j₀, c₀) 1) f₂ ≤ matchingSurvL f₁ f₂ + 1 ∧
    matchingSurvR f₁ f₂ ≤ matchingSurvR (placeAt f₁ (j₀, c₀) 1) f₂ := by
  have hne : ∀ j, j ≠ j₀ →
      edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeSurvL f₁ f₂ j ∧
      edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeSurvR f₁ f₂ j := by
    intro j hj
    have h1 : (j, false) ≠ (j₀, c₀) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (j₀, c₀) := fun h => hj (congrArg Prod.fst h)
    simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  have hu1 := sum_update_single (edgeSurvL f₁ f₂) (edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).1)
  have hu2 := sum_update_single (edgeSurvR f₁ f₂) (edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).2)
  have hw1 := hw.1; have hw2 := hw.2
  have hloc :
      edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂ j₀ ≤ edgeSurvL f₁ f₂ j₀ + 1 ∧
      edgeSurvR f₁ f₂ j₀ ≤ edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂ j₀ := by
    cases c₀ <;> simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply, hw1, hw2] <;> split_ifs <;> omega
  simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum]
  omega

private theorem edgeSums_place_lata_safe_one {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    {j₀ : Fin m} {c₀ : Bool} (hw : IsEmptyVertex f₁ f₂ (j₀, c₀)) (hmate : f₂ (j₀, !c₀) = 0) :
    matchingSurvL (placeAt f₁ (j₀, c₀) 1) f₂ ≤ matchingSurvL f₁ f₂ + 1 ∧
    matchingSurvR (placeAt f₁ (j₀, c₀) 1) f₂ = matchingSurvR f₁ f₂ ∧
    matchingTroopsL (placeAt f₁ (j₀, c₀) 1) f₂ ≤ matchingTroopsL f₁ f₂ + 1 ∧
    matchingTroopsR (placeAt f₁ (j₀, c₀) 1) f₂ = matchingTroopsR f₁ f₂ := by
  have hne : ∀ j, j ≠ j₀ →
      edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeSurvL f₁ f₂ j ∧
      edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeSurvR f₁ f₂ j ∧
      edgeTroopsL (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeTroopsL f₁ f₂ j ∧
      edgeTroopsR (placeAt f₁ (j₀, c₀) 1) f₂ j = edgeTroopsR f₁ f₂ j := by
    intro j hj
    have h1 : (j, false) ≠ (j₀, c₀) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (j₀, c₀) := fun h => hj (congrArg Prod.fst h)
    simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_of_ne _ h1,
      placeAt_of_ne _ h2]
  have hu1 := sum_update_single (edgeSurvL f₁ f₂) (edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).1)
  have hu2 := sum_update_single (edgeSurvR f₁ f₂) (edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).2.1)
  have hu3 := sum_update_single (edgeTroopsL f₁ f₂) (edgeTroopsL (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).2.2.1)
  have hu4 := sum_update_single (edgeTroopsR f₁ f₂) (edgeTroopsR (placeAt f₁ (j₀, c₀) 1) f₂) j₀
    (fun j hj => (hne j hj).2.2.2)
  have hw1 := hw.1; have hw2 := hw.2
  have hloc :
      edgeSurvL (placeAt f₁ (j₀, c₀) 1) f₂ j₀ ≤ edgeSurvL f₁ f₂ j₀ + 1 ∧
      edgeSurvR (placeAt f₁ (j₀, c₀) 1) f₂ j₀ = edgeSurvR f₁ f₂ j₀ ∧
      edgeTroopsL (placeAt f₁ (j₀, c₀) 1) f₂ j₀ ≤ edgeTroopsL f₁ f₂ j₀ + 1 ∧
      edgeTroopsR (placeAt f₁ (j₀, c₀) 1) f₂ j₀ = edgeTroopsR f₁ f₂ j₀ := by
    cases c₀
    · simp only [Bool.not_false] at hmate
      simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply, hw1, hw2,
        hmate]
      omega
    · simp only [Bool.not_true] at hmate
      simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply, hw1, hw2,
        hmate]
  simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
    matchingTroopsR_eq_sum]
  omega

private theorem isEmptyEdge_of_paired_vertex {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    (hp : PairedBoard f₁ f₂) {i : Fin m} {b : Bool} (hv : IsEmptyVertex f₁ f₂ (i, b)) :
    IsEmptyEdge f₁ f₂ i := by
  rcases hp i with h | ⟨h1, h2⟩
  · exact h
  · cases b
    · exact (h1 hv).elim
    · exact (h2 hv).elim

private theorem no_emptyVertex_of_paired_zero {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    (hp : PairedBoard f₁ f₂) (hE : (emptyEdges f₁ f₂).card = 0) :
    ∀ v : Fin m × Bool, ¬ IsEmptyVertex f₁ f₂ v := by
  intro ⟨i, b⟩ hv
  have hi := isEmptyEdge_of_paired_vertex hp hv
  have hmem : i ∈ emptyEdges f₁ f₂ := mem_emptyEdges_iff.mpr hi
  have := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private theorem mate_empty_after_lata {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} {b : Bool}
    {a : ℕ} (he : IsEmptyEdge f₁ f₂ i) :
    IsEmptyVertex (placeAt f₁ (i, b) a) f₂ (i, !b) := by
  cases b <;> simp [isEmptyVertex_iff, placeAt_apply, he.1.1, he.1.2, he.2.1, he.2.2]

private theorem exists_other_emptyEdge {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hi : IsEmptyEdge f₁ f₂ i) (hcard : 2 ≤ (emptyEdges f₁ f₂).card) :
    ∃ i' : Fin m, i' ≠ i ∧ IsEmptyEdge f₁ f₂ i' := by
  have hmem : i ∈ emptyEdges f₁ f₂ := mem_emptyEdges_iff.mpr hi
  have hne : ((emptyEdges f₁ f₂).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmem]; omega
  obtain ⟨i', hi'⟩ := hne
  exact ⟨i', Finset.ne_of_mem_erase hi', mem_emptyEdges_iff.mp (Finset.mem_of_mem_erase hi')⟩

private theorem isEmptyEdge_of_place_lata_ne {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    {i j : Fin m} {b : Bool} {a : ℕ} (hij : j ≠ i) (hj : IsEmptyEdge f₁ f₂ j) :
    IsEmptyEdge (placeAt f₁ (i, b) a) f₂ j := by
  have h1 : (j, false) ≠ (i, b) := fun h => hij (congrArg Prod.fst h)
  have h2 : (j, true) ≠ (i, b) := fun h => hij (congrArg Prod.fst h)
  exact ⟨⟨by rw [placeAt_of_ne _ h1]; exact hj.1.1, hj.1.2⟩,
    ⟨by rw [placeAt_of_ne _ h2]; exact hj.2.1, hj.2.2⟩⟩

/-! ### Uniform Raj Winning Theorem (`m ≥ 3, T ≥ 2`) and Unlabeled Lemma Refutation -/

private theorem raj_phase3_win {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {tr : ℕ}
    (hp : PairedBoard f₁ f₂)
    (hS : matchingSurvL f₁ f₂ + 2 ≤ matchingSurvR f₁ f₂)
    (hT : matchingTroopsL f₁ f₂ + 4 ≤ matchingTroopsR f₁ f₂)
    {fp : Option Player} {pp : Bool}
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf .raj (tr + 2) tr)) :
    PlacementGoal (matchingGraph m) false (fun g₁ g₂ => boardOutcome g₁ g₂ = .rajWin)
      .raj .lata fp pp f₁ f₂ (tr + 2) tr := by
  suffices ∀ E : ℕ, ∀ (f₁ f₂ : Fin m × Bool → ℕ) (tr : ℕ) (fp : Option Player) (pp : Bool),
      (emptyEdges f₁ f₂).card = E → PairedBoard f₁ f₂ →
      matchingSurvL f₁ f₂ + 2 ≤ matchingSurvR f₁ f₂ →
      matchingTroopsL f₁ f₂ + 4 ≤ matchingTroopsR f₁ f₂ →
      (pp = true → ¬ CanPlace f₁ f₂ tr) →
      PlacementGoal (matchingGraph m) false (fun g₁ g₂ => boardOutcome g₁ g₂ = .rajWin)
        .raj .lata fp pp f₁ f₂ (tr + 2) tr from this _ f₁ f₂ tr fp pp rfl hp hS hT hpp
  intro E
  induction E with
  | zero =>
      intro f₁ f₂ tr fp pp hE hp hS hT _
      have hnoE := no_emptyVertex_of_paired_zero hp hE
      have hnoL : ¬ CanPlace f₁ f₂ (budgetOf .lata (tr + 2) tr) := fun ⟨_, v, hv⟩ => hnoE v hv
      have hnoR : ¬ CanPlace f₁ f₂ (budgetOf .raj (tr + 2) tr) := fun ⟨_, v, hv⟩ => hnoE v hv
      have hwin : ∀ fa, AttackGoal (matchingGraph m) (fun g₁ g₂ => boardOutcome g₁ g₂ = .rajWin)
          .raj fa f₁ f₂ := fun fa =>
        attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
          (by split_ifs <;> first | rfl | omega)
      cases pp
      · exact .pass hnoL (.toAttack hnoR (hwin _))
      · exact .toAttack hnoL (hwin _)
  | succ E' ih =>
      intro f₁ f₂ tr fp pp hE hp hS hT _
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁ f₂).card)
      have hi₀_e := mem_emptyEdges_iff.mp hi₀
      refine .moveOpp ⟨by simp, (i₀, false), hi₀_e.1⟩ fun v a hv ha => ?_
      simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
      rcases v with ⟨i, b⟩
      have hi_e := isEmptyEdge_of_paired_vertex hp hv
      have ha1 : 0 < a := ha.1
      have ha2 : a ≤ tr + 2 := ha.2
      simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata]
      by_cases htr0 : tr = 0
      · subst htr0
        have hnoR : ¬ CanPlace (placeAt f₁ (i, b) a) f₂ (budgetOf .raj (0 + 2 - a) 0) :=
          fun ⟨h, _⟩ => by simp at h
        refine .pass hnoR ?_
        have h1 := edgeSums_place_lata_empty (b := b) hi_e ha1
        by_cases ha_eq : a = 2
        · subst ha_eq
          refine .toAttack (fun ⟨h, _⟩ => by simp at h) ?_
          exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
            (by split_ifs <;> first | rfl | omega)
        · have ha_1 : a = 1 := by omega
          subst ha_1
          have hnb := mate_empty_after_lata (a := 1) (b := b) hi_e
          refine .moveOpp ⟨by simp, (i, !b), hnb⟩ fun w c hw hc => ?_
          simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
          have hc1 : c = 1 := by omega
          subst hc1
          simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          refine .pass (fun ⟨h, _⟩ => by simp at h)
            (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          rcases w with ⟨j₀, c₀⟩
          have hmate0 : f₂ (j₀, !c₀) = 0 := by
            by_cases hji : j₀ = i
            · subst j₀; cases c₀ <;> simp [hi_e.1.2, hi_e.2.2]
            · have hne_v : (j₀, c₀) ≠ (i, b) := fun h => hji (congrArg Prod.fst h)
              have hj_v : IsEmptyVertex f₁ f₂ (j₀, c₀) := by
                simpa [isEmptyVertex_iff, placeAt_of_ne _ hne_v] using hw
              have hj_e := isEmptyEdge_of_paired_vertex hp hj_v
              cases c₀ <;> simp [hj_e.1.2, hj_e.2.2]
          have h2 := edgeSums_place_lata_safe_one hw hmate0
          exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
            (by split_ifs <;> first | rfl | omega)
      · have htr_pos : 0 < tr := Nat.pos_of_ne_zero htr0
        by_cases hle : a ≤ tr
        · have hnb := mate_empty_after_lata (a := a) (b := b) hi_e
          refine .moveOwn (i, !b) a hnb (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          have hpair := edgeSums_place_pair (b := b) hi_e ha1 ha1
          have hpb := pairedBoard_place_pair (b := b) hp hi_e ha1 ha1
          have hsub : tr + 2 - a = tr - a + 2 := by omega
          rw [hsub]
          refine ih (placeAt f₁ (i, b) a) (placeAt f₂ (i, !b) a) (tr - a) fp false
            (by omega) hpb.1 ?_ ?_ (by simp)
          · simp only [le_refl, ↓reduceIte] at hpair; omega
          · simp only [le_refl, ↓reduceIte] at hpair; omega
        · cases E' with
          | zero =>
              have hnb := mate_empty_after_lata (a := a) (b := b) hi_e
              refine .moveOwn (i, !b) tr hnb (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                applyBudgetLata_raj, applyBudgetRaj_raj]
              have hpair := edgeSums_place_pair (b := b) hi_e ha1 htr_pos
              have hpb := pairedBoard_place_pair (b := b) hp hi_e ha1 htr_pos
              have hnoE := no_emptyVertex_of_paired_zero hpb.1 (by omega)
              refine .pass (fun ⟨_, w, hw⟩ => hnoE w hw)
                (.toAttack (fun ⟨_, w, hw⟩ => hnoE w hw) ?_)
              refine attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin) ?_
              split_ifs at hpair ⊢ <;> first | rfl | omega
          | succ E'' =>
              obtain ⟨i', hii', hi'_e⟩ := exists_other_emptyEdge hi_e (by omega)
              have hi'_e' := isEmptyEdge_of_place_lata_ne (b := b) (a := a) hii' hi'_e
              refine .moveOwn (i', false) tr hi'_e'.1 (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
              have h1 := edgeSums_place_lata_empty (b := b) hi_e ha1
              have h2 := edgeSums_place_raj_empty (b := false) hi'_e' htr_pos
              by_cases htl0 : tr + 2 - a = 0
              · rw [htl0]
                refine .pass (fun ⟨h, _⟩ => by simp at h)
                  (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
                  (by split_ifs <;> first | rfl | omega)
              · have htl1 : tr + 2 - a = 1 := by omega
                rw [htl1]
                have hnb : IsEmptyVertex (placeAt f₁ (i, b) a) (placeAt f₂ (i', false) tr)
                    (i, !b) := by
                  have hne2 : (i, !b) ≠ (i', false) := fun h => hii' (congrArg Prod.fst h).symm
                  exact ⟨(mate_empty_after_lata (a := a) (b := b) hi_e).1, by
                    rw [placeAt_of_ne _ hne2]
                    cases b <;> simp [hi_e.1.2, hi_e.2.2]⟩
                refine .moveOpp ⟨by simp, (i, !b), hnb⟩
                  fun w c hw hc => ?_
                simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
                have hc1 : c = 1 := by omega
                subst hc1
                simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
                refine .pass (fun ⟨h, _⟩ => by simp at h)
                  (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                rcases w with ⟨j₀, c₀⟩
                have h3 := edgeSums_place_lata_one_bound hw
                exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
                  (by split_ifs <;> first | rfl | omega)

/-- **Uniform Raj Winning Theorem on Matchings**: on `matchingGraph m` with `m ≥ 3` edges and
equal budget `T ≥ 2`, Raj has a winning strategy under Section 2 rules (combining territory wins
with the troop-count tie-breaker). -/
theorem raj_winningStrategy_matching_of_three_le_of_two_le {m T : ℕ} (hm : 3 ≤ m) (hT : 2 ≤ T) :
    HasWinningStrategy (matchingGraph m) T T .raj := by
  have h0e : ∀ i : Fin m, IsEmptyEdge (fun _ => 0) (fun _ => 0) i := fun _ =>
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have h0p : PairedBoard (fun _ => 0) (fun _ => 0) := fun i => Or.inl (h0e i)
  have h0card : (emptyEdges (fun _ => 0) (fun _ => 0) : Finset (Fin m)).card = m := by
    simp [emptyEdges_eq_filter]
  have h0sums : matchingSurvL (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 ∧
      matchingSurvR (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 ∧
      matchingTroopsL (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 ∧
      matchingTroopsR (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
    simp [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
      matchingTroopsR_eq_sum, edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq]
  -- Turn 1: Lata places a₁ ∈ [1, T] on (i₁, b₁)
  refine .moveOpp ⟨by simp; omega, (⟨0, by omega⟩, false), rfl, rfl⟩
    fun v₁ a₁ _ ha₁ => ?_
  simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha₁
  rcases v₁ with ⟨i₁, b₁⟩
  simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  by_cases ha1T : a₁ = T
  · -- Case 1a: Lata spent all T troops; Raj takes both endpoints of another edge i₂ ≠ i₁ (2-1 win)
    subst a₁
    rw [Nat.sub_self]
    obtain ⟨i₂, hi21, _⟩ := exists_other_emptyEdge (h0e i₁) (by omega)
    have hi2_e := isEmptyEdge_of_place_lata_ne (b := b₁) (a := T) hi21 (h0e i₂)
    refine .moveOwn (i₂, false) 1 hi2_e.1 (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
    have hi2t : IsEmptyVertex (placeAt (fun _ => 0) (i₁, b₁) T)
        (placeAt (fun _ => 0) (i₂, false) 1) (i₂, true) := by
      have hne : (i₂, true) ≠ (i₂, false) := fun h => by cases h
      exact ⟨hi2_e.2.1, by rw [placeAt_of_ne _ hne]⟩
    refine .moveOwn (i₂, true) (T - 1) hi2t (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj, Nat.sub_self]
    refine .pass (fun ⟨h, _⟩ => by simp at h)
      (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
    have h1 := edgeSums_place_lata_empty (b := b₁) (h0e i₁) (by omega : 0 < T)
    have h2 := edgeSums_place_raj_both_empty hi2_e (by omega : 0 < 1) (by omega : 0 < T - 1)
    exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
      (by split_ifs <;> first | rfl | omega)
  · -- Case 1b: a₁ < T; Raj places a₁ + 1 on (i₁, !b₁)
    have hnb1 := mate_empty_after_lata (a := a₁) (b := b₁) (h0e i₁)
    refine .moveOwn (i₁, !b₁) (a₁ + 1) hnb1 (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hp1 := edgeSums_place_pair (b := b₁) (h0e i₁) ha₁.1 (by omega : 0 < a₁ + 1)
    have hpb1 := pairedBoard_place_pair (b := b₁) h0p (h0e i₁) ha₁.1 (by omega : 0 < a₁ + 1)
    set f₁' := placeAt (fun _ : Fin m × Bool => 0) (i₁, b₁) a₁
    set f₂' := placeAt (fun _ : Fin m × Bool => 0) (i₁, !b₁) (a₁ + 1)
    have hs1 : matchingSurvL f₁' f₂' = 0 ∧ matchingSurvR f₁' f₂' = 1 ∧
        matchingTroopsL f₁' f₂' = 0 ∧ matchingTroopsR f₁' f₂' = a₁ + 1 := by
      simp only [show ¬ a₁ + 1 ≤ a₁ by omega, show a₁ ≤ a₁ + 1 by omega, ↓reduceIte] at hp1
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁' f₂').card)
    have hj₀_e := mem_emptyEdges_iff.mp hj₀
    -- Turn 2: Lata places a₂ ∈ [1, T - a₁] on (i₂, b₂)
    refine .moveOpp ⟨by simp; omega, (j₀, false), hj₀_e.1⟩
      fun v₂ a₂ hv₂ ha₂ => ?_
    simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha₂
    rcases v₂ with ⟨i₂, b₂⟩
    have hi2_e := isEmptyEdge_of_paired_vertex hpb1.1 hv₂
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    by_cases htr0 : T - (a₁ + 1) = 0
    · -- Raj has 0 troops left; Lata just placed 1 on (i₂, b₂); Raj wins on troop tie-breaker
      have ha2_1 : a₂ = 1 := by omega
      subst ha2_1
      rw [htr0, show T - a₁ - 1 = 0 by omega]
      refine .pass (fun ⟨h, _⟩ => by simp at h)
        (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
      have h2 := edgeSums_place_lata_empty (b := b₂) hi2_e (by omega : 0 < 1)
      exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
        (by split_ifs <;> first | rfl | omega)
    · -- Raj has tr = T - (a₁ + 1) ≥ 1 troops left
      by_cases ha2_all : a₂ = T - a₁
      · -- Lata spent all remaining troops; Raj takes an empty edge i₃ ≠ i₂ (2-1 win)
        subst ha2_all
        rw [Nat.sub_self]
        obtain ⟨i₃, hi32, hi3_e⟩ := exists_other_emptyEdge hi2_e (by omega)
        have hi3_e' := isEmptyEdge_of_place_lata_ne (b := b₂) (a := T - a₁) hi32 hi3_e
        refine .moveOwn (i₃, false) (T - (a₁ + 1)) hi3_e'.1
          (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        have h2 := edgeSums_place_lata_empty (b := b₂) hi2_e ha₂.1
        have h3 := edgeSums_place_raj_empty (b := false) hi3_e' (by omega : 0 < T - (a₁ + 1))
        exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
          (by split_ifs <;> first | rfl | omega)
      · by_cases ha2_eq : a₂ = T - (a₁ + 1)
        · -- Lata left herself 1 troop; Raj mirrors a₂ on (i₂, !b₂) and wins on troop tie-breaker
          have hnb2 := mate_empty_after_lata (a := a₂) (b := b₂) hi2_e
          refine .moveOwn (i₂, !b₂) a₂ hnb2 (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          have hp2 := edgeSums_place_pair (b := b₂) hi2_e ha₂.1 ha₂.1
          have hpb2 := pairedBoard_place_pair (b := b₂) hpb1.1 hi2_e ha₂.1 ha₂.1
          rw [show T - a₁ - a₂ = 1 by omega, show T - (a₁ + 1) - a₂ = 0 by omega]
          obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp
            (by omega : 0 < (emptyEdges (placeAt f₁' (i₂, b₂) a₂) (placeAt f₂' (i₂, !b₂) a₂)).card)
          have hk₀_e := mem_emptyEdges_iff.mp hk₀
          refine .moveOpp ⟨by simp, (k₀, false), hk₀_e.1⟩
            fun v₃ a₃ hv₃ ha₃ => ?_
          simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha₃
          have ha3_1 : a₃ = 1 := by omega
          subst ha3_1
          rcases v₃ with ⟨i₃, b₃⟩
          have hi3_e := isEmptyEdge_of_paired_vertex hpb2.1 hv₃
          simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          refine .pass (fun ⟨h, _⟩ => by simp at h)
            (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          have h3 := edgeSums_place_lata_empty (b := b₃) hi3_e (by omega : 0 < 1)
          simp only [le_refl, ↓reduceIte] at hp2
          exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
            (by split_ifs <;> first | rfl | omega)
        · -- a₂ < T - (a₁ + 1): Raj places a₂ + 1 on (i₂, !b₂) and enters Phase 3!
          have hnb2 := mate_empty_after_lata (a := a₂) (b := b₂) hi2_e
          refine .moveOwn (i₂, !b₂) (a₂ + 1) hnb2 (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          have hp2 := edgeSums_place_pair (b := b₂) hi2_e ha₂.1 (by omega : 0 < a₂ + 1)
          have hpb2 := pairedBoard_place_pair (b := b₂) hpb1.1 hi2_e ha₂.1 (by omega : 0 < a₂ + 1)
          simp only [show ¬ a₂ + 1 ≤ a₂ by omega, show a₂ ≤ a₂ + 1 by omega, ↓reduceIte] at hp2
          rw [show T - a₁ - a₂ = (T - (a₁ + 1) - (a₂ + 1)) + 2 by omega]
          exact raj_phase3_win hpb2.1 (by omega) (by omega) (by simp)

/-- Uniform Raj winning strategy transferred to any finite perfect matching with `m ≥ 3` edges and
equal budget `T ≥ 2`. -/
theorem raj_winningStrategy_of_isPerfectMatching_of_three_le_of_two_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 2 * m) (hm : 3 ≤ m) (hT : 2 ≤ T) :
    HasWinningStrategy G T T .raj := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G m hpm hcard
  exact (raj_winningStrategy_matching_of_three_le_of_two_le hm hT).iso_transfer e.symm

/-- **Case-2 Refutation of Unlabeled Lemma (`main.tex:356`)**: on any matching `matchingGraph m`
with `m ≥ 3` edges and equal budget `T ≥ 2` (in particular whenever `2 * T ≤ m` and `T ≥ 2`), Lata
does *not* have a drawing strategy under Section 2 rules. -/
theorem not_lata_drawingStrategy_matching_of_two_le {m T : ℕ} (hm : 3 ≤ m) (hT : 2 ≤ T) :
    ¬ HasDrawingStrategy (matchingGraph m) T T .lata :=
  not_hasDrawingStrategy_of_opp_winning (p := .lata)
    (raj_winningStrategy_matching_of_three_le_of_two_le hm hT)

/-- Concrete ground witness refuting the unlabeled Lemma (`main.tex:356`) at `m = 4` edges and
`T = 2` troops (`2 * T = 4 ≤ m`). -/
theorem not_lata_drawingStrategy_matching_four_two :
    ¬ HasDrawingStrategy (matchingGraph 4) 2 2 .lata :=
  not_lata_drawingStrategy_matching_of_two_le (by omega) (by omega)

/-- **Section 4.1 Theorem, Part (a)** (`main.tex:620-626`): on `matchingGraph N` with `N ≥ 4` edges
and equal budget `T ≥ N + 6`, Raj has a winning strategy. -/
theorem raj_winningStrategy_matching_of_ge_four {N T : ℕ} (hN : 4 ≤ N) (hT : N + 6 ≤ T) :
    HasWinningStrategy (matchingGraph N) T T .raj :=
  raj_winningStrategy_matching_of_three_le_of_two_le (by omega) (by omega)

/-- **Section 4.1 Theorem, Part (a)** transferred to any finite perfect matching with `N ≥ 4` edges
and equal budget `T ≥ N + 6`. -/
theorem raj_winningStrategy_of_isPerfectMatching_of_ge_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 2 * N) (hN : 4 ≤ N) (hT : N + 6 ≤ T) :
    HasWinningStrategy G T T .raj :=
  raj_winningStrategy_of_isPerfectMatching_of_three_le_of_two_le G N T hpm hcard
    (by omega) (by omega)

/-! ### Observation `lem:2edges-draw`: counterexample at `(2, 2)` and sharp repair -/

/-- **Counterexample to Observation `lem:2edges-draw`** (`main.tex:389-403`): on `matchingGraph 2`
with equal budget `T = 2`, Raj has a winning strategy. -/
theorem raj_winningStrategy_two_edges_two_troops :
    HasWinningStrategy (matchingGraph 2) 2 2 .raj := by
  have h0e : ∀ i : Fin 2, IsEmptyEdge (fun _ => 0) (fun _ => 0) i := fun _ =>
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have h0p : PairedBoard (fun _ => 0) (fun _ => 0) := fun i => Or.inl (h0e i)
  have h0card : (emptyEdges (fun _ => 0) (fun _ => 0) : Finset (Fin 2)).card = 2 := by
    simp [emptyEdges_eq_filter]
  have h0sums : matchingSurvL (fun _ : Fin 2 × Bool => 0) (fun _ => 0) = 0 ∧
      matchingSurvR (fun _ : Fin 2 × Bool => 0) (fun _ => 0) = 0 ∧
      matchingTroopsL (fun _ : Fin 2 × Bool => 0) (fun _ => 0) = 0 ∧
      matchingTroopsR (fun _ : Fin 2 × Bool => 0) (fun _ => 0) = 0 := by
    simp [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
      matchingTroopsR_eq_sum, edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq]
  refine .moveOpp ⟨by simp, (⟨0, by omega⟩, false), rfl, rfl⟩
    fun v₁ a₁ _ ha₁ => ?_
  simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha₁
  rcases v₁ with ⟨i₁, b₁⟩
  simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  by_cases ha1 : a₁ = 2
  · subst ha1
    obtain ⟨i₂, hi21, _⟩ := exists_other_emptyEdge (h0e i₁) (by omega)
    have hi2_e := isEmptyEdge_of_place_lata_ne (b := b₁) (a := 2) hi21 (h0e i₂)
    refine .moveOwn (i₂, false) 1 hi2_e.1 (by simp [legalTroops_false_iff]) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
    have hi2t : IsEmptyVertex (placeAt (fun _ => 0) (i₁, b₁) 2)
        (placeAt (fun _ => 0) (i₂, false) 1) (i₂, true) := by
      have hne : (i₂, true) ≠ (i₂, false) := fun h => by cases h
      exact ⟨hi2_e.2.1, by rw [placeAt_of_ne _ hne]⟩
    refine .moveOwn (i₂, true) 1 hi2t (by simp [legalTroops_false_iff]) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    refine .pass (fun ⟨h, _⟩ => by simp at h)
      (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
    have h1 := edgeSums_place_lata_empty (b := b₁) (h0e i₁) (by omega : 0 < 2)
    have h2 := edgeSums_place_raj_both_empty hi2_e (by omega : 0 < 1) (by omega : 0 < 1)
    exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
      (by split_ifs <;> first | rfl | omega)
  · have ha1_1 : a₁ = 1 := by omega
    subst ha1_1
    have hnb1 := mate_empty_after_lata (a := 1) (b := b₁) (h0e i₁)
    refine .moveOwn (i₁, !b₁) 2 hnb1 (by simp [legalTroops_false_iff]) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hp1 := edgeSums_place_pair (b := b₁) (h0e i₁) (by omega : 0 < 1) (by omega : 0 < 2)
    have hpb1 := pairedBoard_place_pair (b := b₁) h0p (h0e i₁) (by omega : 0 < 1) (by omega : 0 < 2)
    simp only [show ¬ (2 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte] at hp1
    set f₁' := placeAt (fun _ : Fin 2 × Bool => 0) (i₁, b₁) 1
    set f₂' := placeAt (fun _ : Fin 2 × Bool => 0) (i₁, !b₁) 2
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁' f₂').card)
    have hj₀_e := mem_emptyEdges_iff.mp hj₀
    refine .moveOpp ⟨by simp, (j₀, false), hj₀_e.1⟩ fun v₂ a₂ hv₂ ha₂ => ?_
    simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha₂
    have ha2_1 : a₂ = 1 := by omega
    subst ha2_1
    rcases v₂ with ⟨i₂, b₂⟩
    have hi2_e := isEmptyEdge_of_paired_vertex hpb1.1 hv₂
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    refine .pass (fun ⟨h, _⟩ => by simp at h)
      (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
    have h2 := edgeSums_place_lata_empty (b := b₂) hi2_e (by omega : 0 < 1)
    exact attackGoal_matchingGraph_outcome (R := fun o => o = .rajWin)
      (by split_ifs <;> first | rfl | omega)

/-- Lata does *not* have a drawing strategy on `matchingGraph 2` at `T = 2`. -/
theorem not_lata_drawingStrategy_two_edges_two_troops :
    ¬ HasDrawingStrategy (matchingGraph 2) 2 2 .lata :=
  not_hasDrawingStrategy_of_opp_winning (p := .lata) raj_winningStrategy_two_edges_two_troops

/-- **Observation `lem:2edges-draw` (`m = 1` case)**: on a single edge `matchingGraph 1`, Lata has
a drawing strategy for every budget `T`. -/
theorem lata_drawingStrategy_one_edge (T : ℕ) :
    HasDrawingStrategy (matchingGraph 1) T T .lata := by
  by_cases hT : T = 0
  · subst hT
    exact lata_drawingStrategy_matching_of_le_one (by omega) (by omega)
  · refine .moveOwn (0, false) T ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    refine .moveOpp ⟨by simp; omega, (0, true), by simp [isEmptyVertex_iff,
      placeAt_apply]⟩
      fun v k hv hk => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
    have hv_eq : v = (0, true) := by
      rcases v with ⟨i, b⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      cases b
      · simp [isEmptyVertex_iff] at hv; omega
      · rfl
    subst hv_eq
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hnoE : ∀ u : Fin 1 × Bool, ¬ IsEmptyVertex (placeAt (fun _ => 0) (0, false) T)
        (placeAt (fun _ => 0) (0, true) k) u := by
      intro ⟨i, b⟩ hu
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      cases b <;> simp [isEmptyVertex_iff, placeAt_apply] at hu <;> omega
    refine .pass (fun ⟨_, u, hu⟩ => hnoE u hu) (.toAttack (fun ⟨_, u, hu⟩ => hnoE u hu) ?_)
    refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
    have hsums : matchingSurvL (placeAt (fun _ : Fin 1 × Bool => 0) (0, false) T)
        (placeAt (fun _ : Fin 1 × Bool => 0) (0, true) k) = 1 ∧
        matchingSurvR (placeAt (fun _ : Fin 1 × Bool => 0) (0, false) T)
          (placeAt (fun _ : Fin 1 × Bool => 0) (0, true) k) = (if T ≤ k then 1 else 0) ∧
        matchingTroopsL (placeAt (fun _ : Fin 1 × Bool => 0) (0, false) T)
          (placeAt (fun _ : Fin 1 × Bool => 0) (0, true) k) = T ∧
        matchingTroopsR (placeAt (fun _ : Fin 1 × Bool => 0) (0, false) T)
          (placeAt (fun _ : Fin 1 × Bool => 0) (0, true) k) = (if T ≤ k then k else 0) := by
      simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
        matchingTroopsR_eq_sum, Fin.sum_univ_one]
      simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply, hk.2,
        show 0 < T by omega, show 0 < k by omega]
    rw [hsums.1, hsums.2.1, hsums.2.2.1, hsums.2.2.2]
    split_ifs <;> first | omega | decide

private theorem fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- **Sharp repair of Observation `lem:2edges-draw`** (`main.tex:389-403`): on `matchingGraph 2`,
Lata has a drawing strategy for every equal budget `T ≠ 2`. -/
theorem lata_drawingStrategy_two_edges_of_ne_two {T : ℕ} (hT : T ≠ 2) :
    HasDrawingStrategy (matchingGraph 2) T T .lata := by
  by_cases hT1 : T ≤ 1
  · exact lata_drawingStrategy_matching_of_le_one (by omega) hT1
  · have hT3 : 3 ≤ T := by omega
    -- Turn 1: Lata places 1 on (0, false)
    refine .moveOwn (0, false) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    refine .moveOpp ⟨by simp; omega, (0, true), by simp [isEmptyVertex_iff,
      placeAt_apply]⟩
      fun v₁ r₁ hv₁ hr₁ => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₁
    rcases v₁ with ⟨i₁, b₁⟩
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    rcases fin2_eq_zero_or_one i₁ with rfl | rfl
    · -- Raj played on edge 0, necessarily (0, true)
      have hb1 : b₁ = true := by
        cases b₁
        · simp [isEmptyVertex_iff] at hv₁
        · rfl
      subst hb1
      by_cases hr1T : r₁ = T
      · -- Raj spent all T on (0, true); Lata takes both endpoints of edge 1 (2-1 win)
        subst r₁
        rw [Nat.sub_self]
        refine .moveOwn (1, false) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
        refine .moveOwn (1, true) (T - 2) (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, show T - 1 - 1 - (T - 2) = 0 by omega]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
        have hS : matchingSurvL (placeAt (placeAt (placeAt (fun _ : Fin 2 × Bool => 0)
            (0, false) 1) (1, false) 1) (1, true) (T - 2))
            (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) T) = 2 ∧
            matchingSurvR (placeAt (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1)
              (1, false) 1) (1, true) (T - 2))
              (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) T) = 1 := by
          simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
          simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply, show 0 < T by omega, show T ≠ 0 by omega,
            show 0 < T - 2 by omega, show ¬ T ≤ 1 by omega]
        rw [hS.1, hS.2]; simp
      · -- r₁ < T: Lata puts all T - 1 on (1, false); Raj puts r₂ ≤ T - r₁ on (1, true)
        refine .moveOwn (1, false) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .moveOpp ⟨by simp; omega, (1, true), by simp [isEmptyVertex_iff,
          placeAt_apply]⟩
          fun v₂ r₂ hv₂ hr₂ => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₂
        have hv2_eq : v₂ = (1, true) := by
          rcases v₂ with ⟨i₂, b₂⟩
          rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;> cases b₂
          · simp [isEmptyVertex_iff, placeAt_apply] at hv₂
          · simp [isEmptyVertex_iff, placeAt_apply] at hv₂; omega
          · simp [isEmptyVertex_iff, placeAt_apply] at hv₂; omega
          · rfl
        subst hv2_eq
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        have hnoE : ∀ u : Fin 2 × Bool,
            ¬ IsEmptyVertex (placeAt (placeAt (fun _ => 0) (0, false) 1) (1, false) (T - 1))
              (placeAt (placeAt (fun _ => 0) (0, true) r₁) (1, true) r₂) u := by
          intro ⟨i, b⟩ hu
          rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases b <;>
            simp [isEmptyVertex_iff, placeAt_apply] at hu <;> omega
        refine .pass (fun ⟨_, u, hu⟩ => hnoE u hu) (.toAttack (fun ⟨_, u, hu⟩ => hnoE u hu) ?_)
        refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
        have hsums : matchingSurvL
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, false) (T - 1))
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) r₁) (1, true) r₂) =
            (if r₁ ≤ 1 then 1 else 0) + 1 ∧
            matchingSurvR
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, false) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) r₁) (1, true) r₂) =
              1 + (if T - 1 ≤ r₂ then 1 else 0) ∧
            matchingTroopsL
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, false) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) r₁) (1, true) r₂) =
              (if r₁ ≤ 1 then 1 else 0) + (T - 1) ∧
            matchingTroopsR
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, false) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, true) r₁) (1, true) r₂) =
              r₁ + (if T - 1 ≤ r₂ then r₂ else 0) := by
          simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
            matchingTroopsR_eq_sum, Fin.sum_univ_two]
          simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply,
            show 0 < r₁ by omega, show 0 < r₂ by omega, show 1 ≤ r₁ by omega,
            show 0 < T - 1 by omega, show r₂ ≤ T - 1 by omega]
        rw [hsums.1, hsums.2.1, hsums.2.2.1, hsums.2.2.2]
        split_ifs <;> first | omega | decide
    · -- Raj played on edge 1: (1, b₁)
      by_cases hr1T : r₁ = T
      · -- Raj spent all T on (1, b₁); Lata puts T - 1 on (0, true) (2-1 win)
        subst r₁
        rw [Nat.sub_self]
        refine .moveOwn (0, true) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
        have hS : matchingSurvL
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (0, true) (T - 1))
            (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) T) = 2 ∧
            matchingSurvR
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (0, true) (T - 1))
              (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) T) = 1 := by
          cases b₁ <;>
            (simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
             simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply, show 0 < T by omega,
               show 0 < T - 1 by omega])
        rw [hS.1, hS.2]; simp
      · -- r₁ < T: Lata puts all T - 1 on (1, !b₁); Raj puts r₂ ≤ T - r₁ on (0, true)
        have hnb1 : IsEmptyVertex (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1)
            (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (1, !b₁) := by
          cases b₁ <;> simp [isEmptyVertex_iff, placeAt_apply]
        refine .moveOwn (1, !b₁) (T - 1) hnb1 (by simp [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        have h0t : IsEmptyVertex
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) (T - 1))
            (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (0, true) := by
          cases b₁ <;> simp [isEmptyVertex_iff, placeAt_apply]
        refine .moveOpp ⟨by simp; omega, (0, true), h0t⟩ fun v₂ r₂ hv₂ hr₂ => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₂
        have hv2_eq : v₂ = (0, true) := by
          rcases v₂ with ⟨i₂, b₂⟩
          rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;> cases b₁ <;> cases b₂ <;>
            first | rfl | (simp [isEmptyVertex_iff, placeAt_apply] at hv₂; omega) |
              simp [isEmptyVertex_iff, placeAt_apply] at hv₂
        subst hv2_eq
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        have hnoE : ∀ u : Fin 2 × Bool,
            ¬ IsEmptyVertex (placeAt (placeAt (fun _ => 0) (0, false) 1) (1, !b₁) (T - 1))
              (placeAt (placeAt (fun _ => 0) (1, b₁) r₁) (0, true) r₂) u := by
          intro ⟨i, b⟩ hu
          rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases b₁ <;> cases b <;>
            simp [isEmptyVertex_iff, placeAt_apply] at hu <;> omega
        refine .pass (fun ⟨_, u, hu⟩ => hnoE u hu) (.toAttack (fun ⟨_, u, hu⟩ => hnoE u hu) ?_)
        refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
        have hsums : matchingSurvL
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) (T - 1))
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (0, true) r₂) =
            (if r₂ ≤ 1 then 1 else 0) + 1 ∧
            matchingSurvR
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (0, true) r₂) =
              1 + (if T - 1 ≤ r₁ then 1 else 0) ∧
            matchingTroopsL
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (0, true) r₂) =
              (if r₂ ≤ 1 then 1 else 0) + (T - 1) ∧
            matchingTroopsR
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) (T - 1))
              (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) r₁) (0, true) r₂) =
              r₂ + (if T - 1 ≤ r₁ then r₁ else 0) := by
          cases b₁ <;>
            (simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, matchingTroopsL_eq_sum,
              matchingTroopsR_eq_sum, Fin.sum_univ_two]
             simp [edgeSurvL_eq, edgeSurvR_eq, edgeTroopsL_eq, edgeTroopsR_eq, placeAt_apply,
               show 0 < r₁ by omega, show 0 < r₂ by omega, show 1 ≤ r₂ by omega,
               show 0 < T - 1 by omega, show r₁ ≤ T - 1 by omega])
        rw [hsums.1, hsums.2.1, hsums.2.2.1, hsums.2.2.2]
        split_ifs <;> first | omega | decide

/-- Territory-only companion to **Observation `lem:2edges-draw`**: on `matchingGraph 2`, Lata
guarantees at least as many surviving territories as Raj for *every* equal budget `T` (including
`T = 2`). -/
theorem lata_territoryDrawingStrategy_two_edges (T : ℕ) :
    HasTerritoryDrawingStrategy (matchingGraph 2) T T .lata := by
  by_cases hT : T = 2
  · subst hT
    -- For T = 2, Lata places 1 on (0, false) and achieves TerritoryDraw against every Raj reply
    refine .moveOwn (0, false) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    refine .moveOpp ⟨by simp, (0, true), by simp [isEmptyVertex_iff, placeAt_apply]⟩
      fun v₁ r₁ hv₁ hr₁ => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₁
    rcases v₁ with ⟨i₁, b₁⟩
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    rcases fin2_eq_zero_or_one i₁ with rfl | rfl
    · have hb1 : b₁ = true := by
        cases b₁
        · simp [isEmptyVertex_iff] at hv₁
        · rfl
      subst hb1
      refine .moveOwn (1, false) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]) ?_
      simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata]
      by_cases hr1 : r₁ = 2
      · subst hr1
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sR ≤ sL) ?_
        simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
        simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply]
      · have hr1_1 : r₁ = 1 := by omega
        subst hr1_1
        refine .moveOpp ⟨by simp, (1, true), by simp [isEmptyVertex_iff, placeAt_apply]⟩
          fun v₂ r₂ hv₂ hr₂ => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₂
        have hr2_1 : r₂ = 1 := by omega
        subst hr2_1
        have hv2_eq : v₂ = (1, true) := by
          rcases v₂ with ⟨i₂, b₂⟩
          rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;> cases b₂ <;>
            first | rfl | simp [isEmptyVertex_iff, placeAt_apply] at hv₂
        subst hv2_eq
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sR ≤ sL) ?_
        simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
        simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply]
    · by_cases hr1 : r₁ = 2
      · subst hr1
        refine .moveOwn (0, true) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sR ≤ sL) ?_
        cases b₁ <;>
          (simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
           simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply])
      · have hr1_1 : r₁ = 1 := by omega
        subst hr1_1
        have hnb1 : IsEmptyVertex (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1)
            (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) 1) (1, !b₁) := by
          cases b₁ <;> simp [isEmptyVertex_iff, placeAt_apply]
        refine .moveOwn (1, !b₁) 1 hnb1 (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        have h0t : IsEmptyVertex
            (placeAt (placeAt (fun _ : Fin 2 × Bool => 0) (0, false) 1) (1, !b₁) 1)
            (placeAt (fun _ : Fin 2 × Bool => 0) (1, b₁) 1) (0, true) := by
          cases b₁ <;> simp [isEmptyVertex_iff, placeAt_apply]
        refine .moveOpp ⟨by simp, (0, true), h0t⟩ fun v₂ r₂ hv₂ hr₂ => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₂
        have hr2_1 : r₂ = 1 := by omega
        subst hr2_1
        have hv2_eq : v₂ = (0, true) := by
          rcases v₂ with ⟨i₂, b₂⟩
          rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;> cases b₁ <;> cases b₂ <;>
            first | rfl | simp [isEmptyVertex_iff, placeAt_apply] at hv₂
        subst hv2_eq
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sR ≤ sL) ?_
        cases b₁ <;>
          (simp only [matchingSurvL_eq_sum, matchingSurvR_eq_sum, Fin.sum_univ_two]
           simp [edgeSurvL_eq, edgeSurvR_eq, placeAt_apply])
  · refine (lata_drawingStrategy_two_edges_of_ne_two hT).mono fun f₁ f₂ h => ?_
    have hiff := boardOutcome_ne_rajWin_iff.mp h
    simp only [territoryDraw_lata_iff]
    omega

/-! ### Territory-surplus induction: Lemmas `lem:3edges9troops-win`, `lem:4edges10troops-win`,
and `lem:4edges10troops-strongwin` -/

private theorem raj_matching_adv_of_surplus {m : ℕ} :
    ∀ E : ℕ, ∀ (f₁ f₂ : Fin m × Bool → ℕ) (tl tr k : ℕ) (fp : Option Player) (pp : Bool),
    (emptyEdges f₁ f₂).card = E → PairedBoard f₁ f₂ →
    k ≤ E → tl + k ≤ tr →
    (pp = true → ¬ CanPlace f₁ f₂ tr) →
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => territories g₁ + matchingSurvR f₁ f₂ + k ≤
        territories g₂ + matchingSurvL f₁ f₂)
      .raj .lata fp pp f₁ f₂ tl tr := by
  intro E
  induction E with
  | zero =>
      intro f₁ f₂ tl tr k fp pp hE hp hkE _ _
      have hk0 : k = 0 := by omega
      subst hk0
      have hnoE := no_emptyVertex_of_paired_zero hp hE
      have hnoL : ¬ CanPlace f₁ f₂ (budgetOf .lata tl tr) := fun ⟨_, v, hv⟩ => hnoE v hv
      have hnoR : ¬ CanPlace f₁ f₂ (budgetOf .raj tl tr) := fun ⟨_, v, hv⟩ => hnoE v hv
      have hwin : ∀ fa, AttackGoal (matchingGraph m)
          (fun g₁ g₂ => territories g₁ + matchingSurvR f₁ f₂ + 0 ≤
            territories g₂ + matchingSurvL f₁ f₂) .raj fa f₁ f₂ := fun fa =>
        attackGoal_matchingGraph_of_edgeSum
          (Q := fun sL sR _ _ => sL + matchingSurvR f₁ f₂ + 0 ≤ sR + matchingSurvL f₁ f₂)
          (by omega)
      cases pp
      · exact .pass hnoL (.toAttack hnoR (hwin _))
      · exact .toAttack hnoL (hwin _)
  | succ E' ih =>
      intro f₁ f₂ tl tr k fp pp hE hp hkE hsurp hpp
      by_cases htl0 : tl = 0
      · subst htl0
        have hsafe : ∀ v : Fin m × Bool, IsEmptyVertex f₁ f₂ v → f₁ (v.1, !v.2) = 0 := by
          intro ⟨i, b⟩ hv
          have hi := isEmptyEdge_of_paired_vertex hp hv
          cases b <;> simp [hi.1.1, hi.2.1]
        have hcnt := emptyVertexCount_eq_two_mul_emptyEdges hp
        exact raj_solo_gain (Q := fun sL sR _ _ =>
          sL + matchingSurvR f₁ f₂ + k ≤ sR + matchingSurvL f₁ f₂) hsafe hpp
          (fun d hd => by omega)
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁ f₂).card)
        have hi₀_e := mem_emptyEdges_iff.mp hi₀
        refine .moveOpp ⟨by simp; omega, (i₀, false), hi₀_e.1⟩
          fun v a hv ha => ?_
        simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
        rcases v with ⟨i, b⟩
        have hi_e := isEmptyEdge_of_paired_vertex hp hv
        have hnb := mate_empty_after_lata (a := a) (b := b) hi_e
        simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        cases k with
        | zero =>
            refine .moveOwn (i, !b) a hnb (by simp [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            have hpair := edgeSums_place_pair (b := b) hi_e ha.1 ha.1
            have hpb := pairedBoard_place_pair (b := b) hp hi_e ha.1 ha.1
            simp only [le_refl, ↓reduceIte] at hpair
            refine (ih _ _ (tl - a) (tr - a) 0 fp false (by omega) hpb.1 (by omega) (by omega)
              (by simp)).mono fun g₁ g₂ hg => by omega
        | succ k' =>
            refine .moveOwn (i, !b) (a + 1) hnb (by simp [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            have hpair := edgeSums_place_pair (b := b) hi_e ha.1 (by omega : 0 < a + 1)
            have hpb := pairedBoard_place_pair (b := b) hp hi_e ha.1 (by omega : 0 < a + 1)
            simp only [show ¬ a + 1 ≤ a by omega, show a ≤ a + 1 by omega, ↓reduceIte] at hpair
            refine (ih _ _ (tl - a) (tr - (a + 1)) k' fp false (by omega) hpb.1 (by omega)
              (by omega) (by simp)).mono fun g₁ g₂ hg => by omega

private theorem raj_matching_territory_margin {m : ℕ} :
    ∀ E : ℕ, ∀ (f₁ f₂ : Fin m × Bool → ℕ) (tl tr gap : ℕ) (fp : Option Player) (pp : Bool),
    (emptyEdges f₁ f₂).card = E → PairedBoard f₁ f₂ →
    1 ≤ E →
    matchingSurvL f₁ f₂ + gap + 2 ≤ matchingSurvR f₁ f₂ + E →
    tl + matchingSurvL f₁ f₂ + gap ≤ tr + matchingSurvR f₁ f₂ + 1 →
    3 * E ≤ tr + 2 →
    (pp = true → ¬ CanPlace f₁ f₂ tr) →
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => territories g₁ + gap ≤ territories g₂)
      .raj .lata fp pp f₁ f₂ tl tr := by
  intro E
  induction E with
  | zero => intro _ _ _ _ _ _ _ _ _ h1; omega
  | succ E' ih =>
      intro f₁ f₂ tl tr gap fp pp hE hp _ hmargin hbud htr hpp
      by_cases htl0 : tl = 0
      · subst htl0
        have hsafe : ∀ v : Fin m × Bool, IsEmptyVertex f₁ f₂ v → f₁ (v.1, !v.2) = 0 := by
          intro ⟨i, b⟩ hv
          have hi := isEmptyEdge_of_paired_vertex hp hv
          cases b <;> simp [hi.1.1, hi.2.1]
        have hcnt := emptyVertexCount_eq_two_mul_emptyEdges hp
        exact raj_solo_gain (Q := fun sL sR _ _ => sL + gap ≤ sR) hsafe hpp
          (fun d hd => by omega)
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁ f₂).card)
        have hi₀_e := mem_emptyEdges_iff.mp hi₀
        refine .moveOpp ⟨by simp; omega, (i₀, false), hi₀_e.1⟩
          fun v a hv ha => ?_
        simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
        rcases v with ⟨i, b⟩
        have hi_e := isEmptyEdge_of_paired_vertex hp hv
        have hnb := mate_empty_after_lata (a := a) (b := b) hi_e
        simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        cases E' with
        | zero =>
            -- Last empty edge: Raj places 1 on (i, !b), filling the board
            refine .moveOwn (i, !b) 1 hnb (by simp [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            have hpair := edgeSums_place_pair (b := b) hi_e ha.1 (by omega : 0 < 1)
            have hpb := pairedBoard_place_pair (b := b) hp hi_e ha.1 (by omega : 0 < 1)
            have hnoE := no_emptyVertex_of_paired_zero hpb.1 (by omega)
            refine .pass (fun ⟨_, w, hw⟩ => hnoE w hw)
              (.toAttack (fun ⟨_, w, hw⟩ => hnoE w hw) ?_)
            refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sL + gap ≤ sR) ?_
            split_ifs at hpair <;> omega
        | succ E'' =>
            by_cases ha3 : 3 ≤ a
            · -- Lata over-invested (a ≥ 3): Raj gives up this edge for 1 troop
              refine .moveOwn (i, !b) 1 hnb (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                applyBudgetLata_raj, applyBudgetRaj_raj]
              have hpair := edgeSums_place_pair (b := b) hi_e ha.1 (by omega : 0 < 1)
              have hpb := pairedBoard_place_pair (b := b) hp hi_e ha.1 (by omega : 0 < 1)
              simp only [show 1 ≤ a by omega, show ¬ a ≤ 1 by omega, ↓reduceIte] at hpair
              by_cases hdom : matchingSurvR f₁ f₂ ≤ matchingSurvL f₁ f₂ + 1 + gap
              · refine (raj_matching_adv_of_surplus (E'' + 1) _ _ (tl - a) (tr - 1)
                  (matchingSurvL f₁ f₂ + 1 + gap - matchingSurvR f₁ f₂) fp false
                  (by omega) hpb.1 (by omega) (by omega) (by simp)).mono fun g₁ g₂ hg => by omega
              · exact ih _ _ (tl - a) (tr - 1) gap fp false (by omega) hpb.1 (by omega)
                  (by omega) (by omega) (by omega) (by simp)
            · -- Lata placed a ≤ 2: Raj beats her with a + 1 ≤ 3
              refine .moveOwn (i, !b) (a + 1) hnb (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                applyBudgetLata_raj, applyBudgetRaj_raj]
              have hpair := edgeSums_place_pair (b := b) hi_e ha.1 (by omega : 0 < a + 1)
              have hpb := pairedBoard_place_pair (b := b) hp hi_e ha.1 (by omega : 0 < a + 1)
              simp only [show ¬ a + 1 ≤ a by omega, show a ≤ a + 1 by omega, ↓reduceIte] at hpair
              exact ih _ _ (tl - a) (tr - (a + 1)) gap fp false (by omega) hpb.1 (by omega)
                (by omega) (by omega) (by omega) (by simp)

private theorem matching_init_margin {m tl tr gap : ℕ} (hm : 1 ≤ m) (hgap : gap + 2 ≤ m)
    (hbud : tl + gap ≤ tr + 1) (htr : 3 * m ≤ tr + 2) :
    HasStrategy (matchingGraph m) tl tr .raj
      (fun g₁ g₂ => territories g₁ + gap ≤ territories g₂) := by
  have h0e : ∀ i : Fin m, IsEmptyEdge (fun _ => 0) (fun _ => 0) i := fun _ =>
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have h0p : PairedBoard (fun _ => 0) (fun _ => 0) := fun i => Or.inl (h0e i)
  have h0card : (emptyEdges (fun _ => 0) (fun _ => 0) : Finset (Fin m)).card = m := by
    simp [emptyEdges_eq_filter]
  have h0s : matchingSurvL (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 ∧
      matchingSurvR (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
    simp [matchingSurvL_eq_sum, matchingSurvR_eq_sum, edgeSurvL_eq, edgeSurvR_eq]
  exact raj_matching_territory_margin m (fun _ => 0) (fun _ => 0) tl tr gap none false
    h0card h0p hm (by omega) (by omega) htr (by simp)

/-- Stronger territory-only form of **Lemma `lem:3edges9troops-win`** (`main.tex:405-452`): on
`matchingGraph 3`, Raj wins strictly by territories for every equal budget `T ≥ 7`. -/
theorem raj_territoryWinningStrategy_three_edges {T : ℕ} (hT : 7 ≤ T) :
    HasTerritoryWinningStrategy (matchingGraph 3) T T .raj :=
  (matching_init_margin (m := 3) (tl := T) (tr := T) (gap := 1)
    (by omega) (by omega) (by omega) (by omega)).mono fun _ _ h => by
      simp only [territoryWin_raj_iff]; omega

/-- **Lemma `lem:3edges9troops-win`** (`main.tex:405-452`): on `matchingGraph 3` with equal budget
`T ≥ 9`, Raj has a winning strategy. -/
theorem raj_winningStrategy_three_edges_nine {T : ℕ} (hT : 9 ≤ T) :
    HasWinningStrategy (matchingGraph 3) T T .raj :=
  (raj_territoryWinningStrategy_three_edges (by omega)).hasWinningStrategy

/-- **Lemma `lem:3edges9troops-win`** transferred to any finite perfect matching on 6 vertices. -/
theorem raj_winningStrategy_three_edges_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 6) (hT : 9 ≤ T) :
    HasWinningStrategy G T T .raj := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G 3 hpm hcard
  exact (raj_winningStrategy_three_edges_nine hT).iso_transfer e.symm

/-- Territory-only form of **Lemma `lem:4edges10troops-win`** (`main.tex:454-608`): on
`matchingGraph 4` with equal budget `T ≥ 10`, Raj wins strictly by territories. -/
theorem raj_territoryWinningStrategy_four_edges {T : ℕ} (hT : 10 ≤ T) :
    HasTerritoryWinningStrategy (matchingGraph 4) T T .raj :=
  (matching_init_margin (m := 4) (tl := T) (tr := T) (gap := 1)
    (by omega) (by omega) (by omega) (by omega)).mono fun _ _ h => by
      simp only [territoryWin_raj_iff]; omega

/-- **Lemma `lem:4edges10troops-win`** (`main.tex:454-608`): on `matchingGraph 4` with equal budget
`T ≥ 10`, Raj has a winning strategy. -/
theorem raj_winningStrategy_four_edges_ten {T : ℕ} (hT : 10 ≤ T) :
    HasWinningStrategy (matchingGraph 4) T T .raj :=
  (raj_territoryWinningStrategy_four_edges hT).hasWinningStrategy

/-- **Lemma `lem:4edges10troops-win`** transferred to any finite perfect matching on 8 vertices. -/
theorem raj_winningStrategy_four_edges_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 8) (hT : 10 ≤ T) :
    HasWinningStrategy G T T .raj := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G 4 hpm hcard
  exact (raj_winningStrategy_four_edges_ten hT).iso_transfer e.symm

/-- Generalized **Lemma `lem:4edges10troops-strongwin`** (`main.tex:610-618`): on `matchingGraph 4`,
whenever Raj has `T_R ≥ 10` troops and Lata has strictly fewer (`T_L < T_R`), Raj has a strongly
winning strategy. -/
theorem raj_strongWinningStrategy_four_edges {T_L T_R : ℕ} (hR : 10 ≤ T_R) (hLt : T_L < T_R) :
    HasStrongWinningStrategy (matchingGraph 4) T_L T_R .raj :=
  (matching_init_margin (m := 4) (tl := T_L) (tr := T_R) (gap := 2)
    (by omega) (by omega) (by omega) (by omega)).mono fun _ _ h => by
      simp only [isStrongWin_raj_iff]; omega

/-- Direct statement of **Lemma `lem:4edges10troops-strongwin`** (`main.tex:610-618`, with the
intended Section 2 convention that Lata has `T_L ≤ 9` troops and Raj has `T_R ≥ 10` troops). -/
theorem raj_strongWinningStrategy_four_edges_le_nine {T_L T_R : ℕ}
    (hR : 10 ≤ T_R) (hL : T_L ≤ 9) :
    HasStrongWinningStrategy (matchingGraph 4) T_L T_R .raj :=
  raj_strongWinningStrategy_four_edges hR (by omega)

/-- **Lemma `lem:4edges10troops-strongwin`** transferred to any finite perfect matching on 8
vertices. -/
theorem raj_strongWinningStrategy_four_edges_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T_L T_R : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 8) (hR : 10 ≤ T_R) (hLt : T_L < T_R) :
    HasStrongWinningStrategy G T_L T_R .raj := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G 4 hpm hcard
  exact (raj_strongWinningStrategy_four_edges hR hLt).iso_transfer e.symm

end Papers.arxiv_2406_05742
