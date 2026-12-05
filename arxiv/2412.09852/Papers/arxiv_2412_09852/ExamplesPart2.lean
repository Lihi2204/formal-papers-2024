module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.SmallDomains

/-!
# Four-Alternative Examples `D_{4,11}`, `D_{4,16}`, `D_{4,17}`, `D_{4,2}`, `D_{4,3}`

This module formalizes Examples 5–9 and Figures 5–9 of Section 2 together with the converse
failure of Theorem 1 under standard Lean axioms:

1. **Boring I (`D_{4,11}`)**: maximality, four-never characterization, `nl`-join decomposition
   `D_{3,3}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)`, and Figure 5 covering graph.
2. **Boring VI (`D_{4,16}`)**: maximality, four-never characterization, repaired `nl`-join
   `D_{3,2}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)`, explicit refutation of literal `L510`, and Figure 6
   covering graph.
3. **Boring VII (`D_{4,17}`)**: maximality, four-never characterization, `nl`-join decomposition
   `D_{3,1}(2, 1, 3) ◇ D_{3,2}(4, 2, 3)`, and Figure 7 covering graph.
4. **The snake (`D_{4,2}`) and converse failure**: maximality, single-crossingness,
   copiousness, non-maximal left factor `E = {123, 213, 231}`, right obstruction `4` in
   `D_{3,1}(2, 3, 4)`, non-Condorcet extensions, Figure 8 covering graph, `thm1_converse_failure`,
   and refutation of the `D_{4,2}` typo in Example 2 (`L240`, `L242`).
5. **The broken snake (`D_{4,3}`)**: maximality, non-maximal left factor `E = {132, 312, 321}`,
   right obstruction `4` in `D_{3,2}(3, 2, 4)`, non-Condorcet extensions, Figure 9 covering graph,
   and erratum at `L659` (`312 ∉ D_{3,2}`) with repaired supersets `D_{3,1}(1, 2, 3)` and
   `D_{3,3}(1, 3, 2)`.

## Main declarations

- `listD4_11`, `D4_11`, `D4_11_isMaximal`, `D4_11_eq_fourNever`, `D4_11_eq_nlJoin`, `edgesFig5`,
  `coveringGraph_D4_11_adj_iff`
- `listD4_16`, `D4_16`, `D4_16_isMaximal`, `D4_16_eq_fourNever`, `D4_16_eq_nlJoin`,
  `D4_16_ne_literal_L510`, `edgesFig6`, `coveringGraph_D4_16_adj_iff`
- `listD4_17`, `D4_17`, `D4_17_isMaximal`, `D4_17_eq_fourNever`, `D4_17_eq_nlJoin`, `edgesFig7`,
  `coveringGraph_D4_17_adj_iff`
- `listD4_2`, `D4_2`, `listSnakeE`, `snakeE`, `D4_2_isMaximal`, `D4_2_isSingleCrossing`,
  `D4_2_isCopious`, `snakeE_subset`, `snakeE_not_isMaximal`, `D4_2_eq_nlJoin`,
  `snake_rightObstruction`, `snake_insert_321_not_isCondorcet`,
  `snake_insert_132_not_isCondorcet`, `edgesFig8`, `coveringGraph_D4_2_adj_iff`,
  `thm1_converse_failure`, `D4_2_not_never_2_234_3`, `D4_2_ne_crab_fourNever`
- `listD4_3`, `D4_3`, `listBrokenE`, `brokenE`, `D4_3_isMaximal`, `brokenE_not_isMaximal`,
  `D4_3_eq_nlJoin`, `brokenSnake_rightObstruction`, `brokenSnake_insert_123_not_isCondorcet`,
  `brokenSnake_insert_231_not_isCondorcet`, `brokenE_not_subset_list32`,
  `brokenE_subset_triple31`, `brokenE_subset_triple33_132`, `edgesFig9`,
  `coveringGraph_D4_3_adj_iff`

## Source correspondence

Corresponds to Section 2 of `NLjoins.tex` (`arXiv:2412.09852v1`,
`L379–L689`), ignoring the commented-out `\iffalse...\fi` block (`L442–L507`), and refutes the
`D_{4,2}` reference in Example 2 (`L240–L244`).

## Formalization Notes

1. `NLjoins.tex:510` writes `D_{4,16} = D_{3,3}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)` (which equals
   `D_{4,11}`); the repaired decomposition uses `D_{3,2}(1, 2, 3)` on the left.
2. `NLjoins.tex:659` asserts `{132, 312, 321} ⊆ D_{3,2}`, which fails at `312`; the repaired
   maximal supersets are `D_{3,1}(1, 2, 3)` and `D_{3,3}(1, 3, 2)`.
3. `NLjoins.tex:240,242` write `D_{4,2}` for `D_{4,5}`; `D_{4,2}` fails `2N_{\{2,3,4\}}3`
   (though it is copious).
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section Helpers

private theorem coveringGraph_adj_congr {α : Type*} {D₁ D₂ : Set (LinearOrdering α)}
    (h : D₁ = D₂) (u v : D₁) :
    (coveringGraph D₁).Adj u v ↔
      (coveringGraph D₂).Adj ⟨u.1, h ▸ u.2⟩ ⟨v.1, h ▸ v.2⟩ := by
  subst h; rfl

private theorem domainAlt3_cons (t : PermTuple3) (L : List PermTuple3) :
    domainAlt3 (t :: L) = insert (mkAlt3 t) (domainAlt3 L) := by
  ext w
  simp only [mem_domainAlt3_exists, List.mem_cons, Set.mem_insert_iff]
  exact ⟨fun ⟨t', h, heq⟩ ↦ h.elim (fun h1 ↦ Or.inl (heq ▸ h1 ▸ rfl))
      (fun h2 ↦ Or.inr ⟨t', h2, heq⟩),
    fun h ↦ h.elim (fun h1 ↦ ⟨t, Or.inl rfl, h1.symm⟩) (fun ⟨t', h2, heq⟩ ↦ ⟨t', Or.inr h2, heq⟩)⟩

private theorem domainAlt3_subset_of_bool {L₁ L₂ : List PermTuple3}
    (h : L₁.all (fun t ↦ L₂.any (beqTuple3 · t)) = true) :
    domainAlt3 L₁ ⊆ domainAlt3 L₂ := by
  intro w hw
  rw [mem_domainAlt3_exists] at hw ⊢
  rcases hw with ⟨t, ht, rfl⟩
  simp only [List.all_eq_true, List.any_eq_true, beqTuple3_eq_true_iff] at h
  obtain ⟨t', ht', rfl⟩ := h t ht
  exact ⟨t', ht', rfl⟩

private theorem mem_of_any_beqTuple3 {t : PermTuple3} {L : List PermTuple3}
    (h : L.any (beqTuple3 · t) = true) : t ∈ L := by
  rw [List.any_eq_true] at h
  rcases h with ⟨t', ht', heq⟩
  rw [beqTuple3_eq_true_iff] at heq
  exact heq ▸ ht'

private theorem not_mem_of_any_beqTuple3_false {t : PermTuple3} {L : List PermTuple3}
    (h : L.any (beqTuple3 · t) = false) : t ∉ L := by
  intro ht
  have ht' : L.any (beqTuple3 · t) = true :=
    List.any_eq_true.mpr ⟨t, ht, (beqTuple3_eq_true_iff t t).mpr rfl⟩
  rw [h] at ht'
  exact Bool.false_ne_true ht'

private theorem mem_of_any_beqTuple4 {t : PermTuple4} {L : List PermTuple4}
    (h : L.any (beqTuple4 · t) = true) : t ∈ L := by
  rw [List.any_eq_true] at h
  rcases h with ⟨t', ht', heq⟩
  rw [beqTuple4_eq_true_iff] at heq
  exact heq ▸ ht'

private theorem not_mem_of_any_beqTuple4_false {t : PermTuple4} {L : List PermTuple4}
    (h : L.any (beqTuple4 · t) = false) : t ∉ L := by
  intro ht
  have ht' : L.any (beqTuple4 · t) = true :=
    List.any_eq_true.mpr ⟨t, ht, (beqTuple4_eq_true_iff t t).mpr rfl⟩
  rw [h] at ht'
  exact Bool.false_ne_true ht'

private def listTail32_423 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨2, 1, 0, by decide⟩]

private theorem domainTail4_listTail32_423_eq_triple32 :
    domainTail4 listTail32_423 =
      triple32 (⟨4, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  rw [triple32_def]
  exact domainTail4_eq_neverTripleDomain_of_bool listTail32_423 2 2 0 1 .second (by decide)

private def list31_213 : List PermTuple3 :=
  [⟨1, 0, 2, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨2, 1, 0, by decide⟩]

private theorem domainAlt3_list31_213_eq_triple31 :
    domainAlt3 list31_213 = triple31 (alt 3 2) (alt 3 1) (alt 3 3) := by
  rw [triple31_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list31_213 0 1 0 2 .first (by decide)

private def list31_231 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨1, 2, 0, by decide⟩]

private theorem domainAlt3_list31_231_eq_triple31 :
    domainAlt3 list31_231 = triple31 (alt 3 2) (alt 3 3) (alt 3 1) := by
  rw [triple31_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list31_231 2 1 2 0 .first (by decide)

private theorem domainTail4_list31_eq_triple31 :
    domainTail4 list31 =
      triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩ := by
  rw [triple31_def]
  exact domainTail4_eq_neverTripleDomain_of_bool list31 1 0 1 2 .first (by decide)

private def listTail32_324 : List PermTuple3 :=
  [⟨1, 0, 2, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨2, 0, 1, by decide⟩]

private theorem domainTail4_listTail32_324_eq_triple32 :
    domainTail4 listTail32_324 =
      triple32 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩ := by
  rw [triple32_def]
  exact domainTail4_eq_neverTripleDomain_of_bool listTail32_324 1 1 0 2 .second (by decide)

private def list33_132 : List PermTuple3 :=
  [⟨0, 2, 1, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨2, 1, 0, by decide⟩]

private theorem domainAlt3_list33_132_eq_triple33 :
    domainAlt3 list33_132 = triple33 (alt 3 1) (alt 3 3) (alt 3 2) := by
  rw [triple33_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list33_132 2 0 2 1 .third (by decide)

private def listCrab : List PermTuple4 :=
  [ ⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩,
    ⟨2, 1, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
    ⟨1, 3, 2, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩ ]

end Helpers

section Example5

/-- Explicit tuple list for the eight-element maximal Condorcet domain `D_{4,11}` on `Fin 4`. -/
@[expose] def listD4_11 : List PermTuple4 :=
  [ ⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩,
    ⟨2, 1, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
    ⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩ ]

/-- The four-alternative maximal Condorcet domain `D_{4,11}` on `{1, 2, 3, 4}`. -/
def D4_11 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_11

/-- Definitional unfolding of `D4_11`. -/
theorem D4_11_def : D4_11 = domainAlt4 listD4_11 := by
  unfold D4_11; rfl

/-- `D_{4,11}` is a maximal Condorcet domain. -/
theorem D4_11_isMaximal : IsMaximal D4_11 := by
  rw [D4_11_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,11}` is defined by `2N_{\{1,2,3\}}3`, `2N_{\{1,2,4\}}3`, `3N_{\{1,3,4\}}3`, and
`4N_{\{2,3,4\}}2`. -/
theorem D4_11_eq_fourNever :
    D4_11 =
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (3, 1, 2, 3, .second) := by
  rw [D4_11_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_11
    (1, 0, 1, 2, .third) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (3, 1, 2, 3, .second)
    (by decide)

/-- `D_{4,11}` equals the never-last composition `D_{3,3}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)`. -/
theorem D4_11_eq_nlJoin :
    D4_11 = nlJoinNat (by decide : 2 ≤ 4)
      (triple33 (alt 3 1) (alt 3 2) (alt 3 3))
      (triple32 (⟨4, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  rw [D4_11_def, ← domainAlt3_list33_eq_triple33, ← domainTail4_listTail32_423_eq_triple32,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- The nine covering-graph edges of `D_{4,11}`. -/
@[expose] def edgesFig5 : List (PermTuple4 × PermTuple4) :=
  [ (⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩),
    (⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
    (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩),
    (⟨2, 1, 3, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩),
    (⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩) ]

/-- Exact adjacency characterization for the covering graph of `D_{4,11}`. -/
theorem coveringGraph_D4_11_adj_iff (u v : D4_11) :
    (coveringGraph D4_11).Adj u v ↔
      ∃ p ∈ edgesFig5, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  rw [coveringGraph_adj_congr D4_11_def u v]
  exact coveringGraph_domainAlt4_exact_edges_of_bool' listD4_11 edgesFig5 (by decide) _ _

end Example5

section Example6

/-- Explicit tuple list for the eight-element maximal Condorcet domain `D_{4,16}` on `Fin 4`. -/
@[expose] def listD4_16 : List PermTuple4 :=
  [ ⟨0, 1, 2, 3, by decide⟩, ⟨0, 2, 1, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩,
    ⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩, ⟨1, 2, 3, 0, by decide⟩,
    ⟨3, 2, 1, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩ ]

/-- The four-alternative maximal Condorcet domain `D_{4,16}` on `{1, 2, 3, 4}`. -/
def D4_16 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_16

/-- Definitional unfolding of `D4_16`. -/
theorem D4_16_def : D4_16 = domainAlt4 listD4_16 := by
  unfold D4_16; rfl

/-- `D_{4,16}` is a maximal Condorcet domain. -/
theorem D4_16_isMaximal : IsMaximal D4_16 := by
  rw [D4_16_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,16}` is defined by `1N_{\{1,2,3\}}2`, `2N_{\{1,2,4\}}3`, `3N_{\{1,3,4\}}3`, and
`4N_{\{2,3,4\}}2`. -/
theorem D4_16_eq_fourNever :
    D4_16 =
      neverDomainAlt4 (0, 0, 1, 2, .second) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (3, 1, 2, 3, .second) := by
  rw [D4_16_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_16
    (0, 0, 1, 2, .second) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (3, 1, 2, 3, .second)
    (by decide)

/-- Repaired never-last decomposition `D_{4,16} = D_{3,2}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)`. -/
theorem D4_16_eq_nlJoin :
    D4_16 = nlJoinNat (by decide : 2 ≤ 4)
      (triple32 (alt 3 1) (alt 3 2) (alt 3 3))
      (triple32 (⟨4, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  rw [D4_16_def, ← domainAlt3_list32_eq_triple32, ← domainTail4_listTail32_423_eq_triple32,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- Counterexample witnessing `D_{4,16} ≠ D_{3,3}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)`: the
ordering `1324` lies in `D_{4,16}` but not in `D_{4,11}`. -/
theorem D4_16_witness_not_in_literal_L510 :
    mkAlt4 ⟨0, 2, 1, 3, by decide⟩ ∈ D4_16 ∧ mkAlt4 ⟨0, 2, 1, 3, by decide⟩ ∉ D4_11 := by
  rw [D4_16_def, D4_11_def, mem_domainAlt4_iff, mem_domainAlt4_iff]
  exact ⟨mem_of_any_beqTuple4 (by decide), not_mem_of_any_beqTuple4_false (by decide)⟩

/-- `D_{4,16}` does not equal `D_{3,3}(1, 2, 3) ◇ D_{3,2}(4, 2, 3)` (which equals `D_{4,11}`). -/
theorem D4_16_ne_literal_L510 :
    D4_16 ≠ nlJoinNat (by decide : 2 ≤ 4)
      (triple33 (alt 3 1) (alt 3 2) (alt 3 3))
      (triple32 (⟨4, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  rw [← D4_11_eq_nlJoin]
  intro heq
  have hw := D4_16_witness_not_in_literal_L510
  exact hw.2 (heq ▸ hw.1)

/-- The ten covering-graph edges of `D_{4,16}`. -/
@[expose] def edgesFig6 : List (PermTuple4 × PermTuple4) :=
  [ (⟨0, 1, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩),
    (⟨0, 1, 2, 3, by decide⟩, ⟨0, 2, 1, 3, by decide⟩),
    (⟨0, 2, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
    (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨2, 1, 3, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩) ]

/-- Exact adjacency characterization for the covering graph of `D_{4,16}`. -/
theorem coveringGraph_D4_16_adj_iff (u v : D4_16) :
    (coveringGraph D4_16).Adj u v ↔
      ∃ p ∈ edgesFig6, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  rw [coveringGraph_adj_congr D4_16_def u v]
  exact coveringGraph_domainAlt4_exact_edges_of_bool' listD4_16 edgesFig6 (by decide) _ _

end Example6

section Example7

/-- Explicit tuple list for the eight-element maximal Condorcet domain `D_{4,17}` on `Fin 4`. -/
@[expose] def listD4_17 : List PermTuple4 :=
  [ ⟨1, 0, 2, 3, by decide⟩, ⟨2, 0, 1, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩,
    ⟨2, 1, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩,
    ⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩ ]

/-- The four-alternative maximal Condorcet domain `D_{4,17}` on `{1, 2, 3, 4}`. -/
def D4_17 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_17

/-- Definitional unfolding of `D4_17`. -/
theorem D4_17_def : D4_17 = domainAlt4 listD4_17 := by
  unfold D4_17; rfl

/-- `D_{4,17}` is a maximal Condorcet domain. -/
theorem D4_17_isMaximal : IsMaximal D4_17 := by
  rw [D4_17_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,17}` is defined by `1N_{\{1,2,3\}}1`, `2N_{\{1,2,4\}}3`, `3N_{\{1,3,4\}}3`, and
`4N_{\{2,3,4\}}2`. -/
theorem D4_17_eq_fourNever :
    D4_17 =
      neverDomainAlt4 (0, 0, 1, 2, .first) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (3, 1, 2, 3, .second) := by
  rw [D4_17_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_17
    (0, 0, 1, 2, .first) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (3, 1, 2, 3, .second)
    (by decide)

/-- `D_{4,17}` equals the never-last composition `D_{3,1}(2, 1, 3) ◇ D_{3,2}(4, 2, 3)`. -/
theorem D4_17_eq_nlJoin :
    D4_17 = nlJoinNat (by decide : 2 ≤ 4)
      (triple31 (alt 3 2) (alt 3 1) (alt 3 3))
      (triple32 (⟨4, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  rw [D4_17_def, ← domainAlt3_list31_213_eq_triple31, ← domainTail4_listTail32_423_eq_triple32,
    nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- The nine covering-graph edges of `D_{4,17}`. -/
@[expose] def edgesFig7 : List (PermTuple4 × PermTuple4) :=
  [ (⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩),
    (⟨2, 1, 0, 3, by decide⟩, ⟨2, 0, 1, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
    (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩),
    (⟨2, 1, 3, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩),
    (⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩) ]

/-- Exact adjacency characterization for the covering graph of `D_{4,17}`. -/
theorem coveringGraph_D4_17_adj_iff (u v : D4_17) :
    (coveringGraph D4_17).Adj u v ↔
      ∃ p ∈ edgesFig7, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  rw [coveringGraph_adj_congr D4_17_def u v]
  exact coveringGraph_domainAlt4_exact_edges_of_bool' listD4_17 edgesFig7 (by decide) _ _

end Example7

section Example8

/-- Explicit tuple list for the seven-element single-crossing maximal domain `D_{4,2}`
("the snake") on `Fin 4`. -/
@[expose] def listD4_2 : List PermTuple4 :=
  [ ⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩,
    ⟨1, 2, 3, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩,
    ⟨3, 2, 1, 0, by decide⟩ ]

/-- The four-alternative maximal Condorcet domain `D_{4,2}` ("the snake") on `{1, 2, 3, 4}`. -/
def D4_2 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_2

/-- Definitional unfolding of `D4_2`. -/
theorem D4_2_def : D4_2 = domainAlt4 listD4_2 := by
  unfold D4_2; rfl

/-- Explicit tuple list `{123, 213, 231}` for the non-maximal left factor `E` of `D_{4,2}`. -/
@[expose] def listSnakeE : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨1, 2, 0, by decide⟩]

/-- The three-element Condorcet domain `E = {123, 213, 231}` on `{1, 2, 3}`. -/
def snakeE : Set (LinearOrdering (Alt 3)) := domainAlt3 listSnakeE

/-- Definitional unfolding of `snakeE`. -/
theorem snakeE_def : snakeE = domainAlt3 listSnakeE := by
  unfold snakeE; rfl

/-- `D_{4,2}` is a maximal Condorcet domain. -/
theorem D4_2_isMaximal : IsMaximal D4_2 := by
  rw [D4_2_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,2}` is single-crossing. -/
theorem D4_2_isSingleCrossing : IsSingleCrossing D4_2 := by
  rw [D4_2_def]
  exact isSingleCrossing_of_domainAlt4 (by decide)

/-- `D_{4,2}` is copious (each triple restriction has size `4`). -/
theorem D4_2_isCopious : IsCopious D4_2 := by
  rw [D4_2_def, isCopious_domainAlt4_iff]
  decide

/-- `D_{4,2}` is defined by `2N_{\{1,2,3\}}3`, `2N_{\{1,2,4\}}3`, `3N_{\{1,3,4\}}3`, and
`3N_{\{2,3,4\}}1`. -/
theorem D4_2_eq_fourNever :
    D4_2 =
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (2, 1, 2, 3, .first) := by
  rw [D4_2_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_2
    (1, 0, 1, 2, .third) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (2, 1, 2, 3, .first)
    (by decide)

/-- `snakeE` is a Condorcet domain. -/
theorem snakeE_isCondorcet : IsCondorcet snakeE := by
  rw [snakeE_def, isCondorcet_domainAlt3_iff]
  decide

/-- `snakeE` lies in the intersection `D_{3,3}(1, 2, 3) ∩ D_{3,1}(2, 3, 1)`. -/
theorem snakeE_subset :
    snakeE ⊆ triple33 (alt 3 1) (alt 3 2) (alt 3 3) ∩ triple31 (alt 3 2) (alt 3 3) (alt 3 1) := by
  rw [snakeE_def, ← domainAlt3_list33_eq_triple33, ← domainAlt3_list31_231_eq_triple31]
  exact Set.subset_inter (domainAlt3_subset_of_bool (by decide))
    (domainAlt3_subset_of_bool (by decide))

/-- `snakeE` is not a maximal Condorcet domain. -/
theorem snakeE_not_isMaximal : ¬IsMaximal snakeE := by
  rw [snakeE_def, isMaximal_domainAlt3_iff']
  decide

/-- `snakeE` is not copious (it contains only three orderings on `{1, 2, 3}`). -/
theorem snakeE_not_isCopious : ¬IsCopious snakeE := by
  intro hcop
  have h4 := (isCopious_def _).mp hcop (alt 3 1) (alt 3 2) (alt 3 3)
    (by decide) (by decide) (by decide)
  have hsub : snakeE ⊆
      ({mkAlt3 ⟨0, 1, 2, by decide⟩, mkAlt3 ⟨1, 0, 2, by decide⟩,
        mkAlt3 ⟨1, 2, 0, by decide⟩} : Set (LinearOrdering (Alt 3))) := by
    intro w hw
    rw [snakeE_def, mem_domainAlt3_exists] at hw
    rcases hw with ⟨t, ht, rfl⟩
    simp only [listSnakeE, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  have hcardE : snakeE.encard ≤ 3 := by
    calc snakeE.encard
        ≤ ({mkAlt3 ⟨0, 1, 2, by decide⟩, mkAlt3 ⟨1, 0, 2, by decide⟩,
            mkAlt3 ⟨1, 2, 0, by decide⟩} : Set (LinearOrdering (Alt 3))).encard :=
          Set.encard_le_encard hsub
      _ ≤ ({mkAlt3 ⟨1, 0, 2, by decide⟩, mkAlt3 ⟨1, 2, 0, by decide⟩} :
            Set (LinearOrdering (Alt 3))).encard + 1 := Set.encard_insert_le _ _
      _ ≤ (({mkAlt3 ⟨1, 2, 0, by decide⟩} : Set (LinearOrdering (Alt 3))).encard + 1) + 1 :=
        add_le_add (Set.encard_insert_le _ _) le_rfl
      _ = 3 := by rw [Set.encard_singleton]; decide
  have hcard_res :
      (restrictSet ({alt 3 1, alt 3 2, alt 3 3} : Set (Alt 3)) snakeE).encard ≤ snakeE.encard := by
    rw [restrictSet_def]
    exact Set.encard_image_le _ _
  have hbad : (4 : ℕ∞) ≤ 3 := by
    rw [← h4]
    exact hcard_res.trans hcardE
  exact absurd hbad (by decide)

/-- `D_{4,2}` equals the never-last composition `snakeE ◇ D_{3,1}(2, 3, 4)`. -/
theorem D4_2_eq_nlJoin :
    D4_2 = nlJoinNat (by decide : 2 ≤ 4) snakeE
      (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩) := by
  rw [D4_2_def, snakeE_def, ← domainTail4_list31_eq_triple31, nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- Alternative `4` is a right obstruction to the swap `2 3 → 3 2` in `D_{3,1}(2, 3, 4)`. -/
theorem snake_rightObstruction :
    IsRightObstruction
      (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩)
      ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  rw [← domainTail4_list31_eq_triple31]
  change IsRightObstruction (domainTail4 list31)
    (tail4Equiv 2) (tail4Equiv 0) (tail4Equiv 1)
  rw [isRightObstruction_domainTail4_iff (by decide : isCondorcet3Bool list31 = true)]
  decide

/-- Inserting `321` into `snakeE` yields a non-Condorcet never-last composition with
`D_{3,1}(2, 3, 4)`. -/
theorem snake_insert_321_not_isCondorcet :
    ¬IsCondorcet (nlJoinNat (by decide : 2 ≤ 4)
      (insert (mkAlt3 ⟨2, 1, 0, by decide⟩) snakeE)
      (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩)) := by
  rw [snakeE_def, ← domainAlt3_cons, ← domainTail4_list31_eq_triple31, nlJoinNat4_eq_domainAlt4,
    isCondorcet_domainAlt4_iff]
  decide

/-- Inserting `132` into `snakeE` yields a non-Condorcet never-last composition with
`D_{3,1}(2, 3, 4)`. -/
theorem snake_insert_132_not_isCondorcet :
    ¬IsCondorcet (nlJoinNat (by decide : 2 ≤ 4)
      (insert (mkAlt3 ⟨0, 2, 1, by decide⟩) snakeE)
      (triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩)) := by
  rw [snakeE_def, ← domainAlt3_cons, ← domainTail4_list31_eq_triple31, nlJoinNat4_eq_domainAlt4,
    isCondorcet_domainAlt4_iff]
  decide

/-- The six covering-graph edges of the path graph of `D_{4,2}`. -/
@[expose] def edgesFig8 : List (PermTuple4 × PermTuple4) :=
  [ (⟨0, 1, 2, 3, by decide⟩, ⟨1, 0, 2, 3, by decide⟩),
    (⟨1, 0, 2, 3, by decide⟩, ⟨1, 2, 0, 3, by decide⟩),
    (⟨1, 2, 0, 3, by decide⟩, ⟨1, 2, 3, 0, by decide⟩),
    (⟨1, 2, 3, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩),
    (⟨1, 3, 2, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩),
    (⟨3, 1, 2, 0, by decide⟩, ⟨3, 2, 1, 0, by decide⟩) ]

/-- Exact adjacency characterization for the covering graph of `D_{4,2}`. -/
theorem coveringGraph_D4_2_adj_iff (u v : D4_2) :
    (coveringGraph D4_2).Adj u v ↔
      ∃ p ∈ edgesFig8, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  rw [coveringGraph_adj_congr D4_2_def u v]
  exact coveringGraph_domainAlt4_exact_edges_of_bool' listD4_2 edgesFig8 (by decide) _ _

/-- Converse failure for sufficient maximality conditions: `D₁ ◇ D₂` can be a maximal Condorcet
domain even when `D₁` is not maximal and `n = 4` is a right obstruction in `D₂`. -/
theorem thm1_converse_failure :
    ∃ (D₁ : Set (LinearOrdering (Alt 3))) (D₂ : Set (LinearOrdering (Finset.Icc 2 4))),
      IsCondorcet D₁ ∧ IsCondorcet D₂ ∧ ¬IsMaximal D₁ ∧ IsMaximal D₂ ∧
      (∃ i j : Finset.Icc 2 4, i ≠ j ∧ i ≠ ⟨4, by decide⟩ ∧ j ≠ ⟨4, by decide⟩ ∧
        IsRightObstruction D₂ ⟨4, by decide⟩ i j) ∧
      IsMaximal (nlJoinNat (by decide : 2 ≤ 4) D₁ D₂) := by
  refine ⟨snakeE, triple31 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨3, by decide⟩ ⟨4, by decide⟩,
    snakeE_isCondorcet, ?_, snakeE_not_isMaximal, ?_, ?_, ?_⟩
  · exact isCondorcet_triple31 fun y ↦ by
      rcases y with ⟨k, hk⟩
      rw [Finset.mem_Icc] at hk
      have h : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases h with rfl | rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  · exact isMaximal_triple31 (by decide) (by decide) (by decide) fun y ↦ by
      rcases y with ⟨k, hk⟩
      rw [Finset.mem_Icc] at hk
      have h : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases h with rfl | rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide, snake_rightObstruction⟩
  · rw [← D4_2_eq_nlJoin]
    exact D4_2_isMaximal

/-- `D_{4,2}` violates `2N_{\{2,3,4\}}3` (since `4 ≺ 3 ≺ 2 ≺ 1` lies in `D_{4,2}`), refuting
the misprinted identification of `D_{4,2}` with the never-condition domain of `D_{4,5}`. -/
theorem D4_2_not_never_2_234_3 :
    ¬SatisfiesNever D4_2 (alt 4 2) (alt 4 2) (alt 4 3) (alt 4 4) .third := by
  rw [D4_2_def]
  change ¬SatisfiesNever (domainAlt4 listD4_2) ((altEquivFin 4).symm 1)
    ((altEquivFin 4).symm 1) ((altEquivFin 4).symm 2) ((altEquivFin 4).symm 3) .third
  rw [satisfiesNever_domainAlt4_iff]
  decide

/-- `D_{4,2}` does not equal the intersection of the four never-conditions defining `D_{4,5}`. -/
theorem D4_2_ne_crab_fourNever :
    D4_2 ≠
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (1, 1, 2, 3, .third) := by
  have hcrab : domainAlt4 listCrab =
      neverDomainAlt4 (1, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (1, 1, 2, 3, .third) :=
    domainAlt4_eq_inter_four_never_of_bool' listCrab
      (1, 0, 1, 2, .third) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (1, 1, 2, 3, .third)
      (by decide)
  intro heq
  rw [← hcrab, D4_2_def, ← sameSet4Bool_iff] at heq
  have hfalse : sameSet4Bool listD4_2 listCrab = false := by decide
  rw [hfalse] at heq
  exact Bool.false_ne_true heq

end Example8

section Example9

/-- Explicit tuple list for the seven-element maximal Condorcet domain `D_{4,3}` ("the broken
snake") on `Fin 4`. -/
@[expose] def listD4_3 : List PermTuple4 :=
  [ ⟨0, 2, 1, 3, by decide⟩, ⟨2, 0, 1, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩,
    ⟨2, 1, 3, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩,
    ⟨3, 1, 2, 0, by decide⟩ ]

/-- The four-alternative maximal Condorcet domain `D_{4,3}` ("the broken snake") on
`{1, 2, 3, 4}`. -/
def D4_3 : Set (LinearOrdering (Alt 4)) := domainAlt4 listD4_3

/-- Definitional unfolding of `D4_3`. -/
theorem D4_3_def : D4_3 = domainAlt4 listD4_3 := by
  unfold D4_3; rfl

/-- Explicit tuple list `{132, 312, 321}` for the non-maximal left factor `E` of `D_{4,3}`. -/
@[expose] def listBrokenE : List PermTuple3 :=
  [⟨0, 2, 1, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨2, 1, 0, by decide⟩]

/-- The three-element Condorcet domain `E = {132, 312, 321}` on `{1, 2, 3}`. -/
def brokenE : Set (LinearOrdering (Alt 3)) := domainAlt3 listBrokenE

/-- Definitional unfolding of `brokenE`. -/
theorem brokenE_def : brokenE = domainAlt3 listBrokenE := by
  unfold brokenE; rfl

/-- `D_{4,3}` is a maximal Condorcet domain. -/
theorem D4_3_isMaximal : IsMaximal D4_3 := by
  rw [D4_3_def, ← isMaximal_domainAlt4_iff']
  decide

/-- `D_{4,3}` is defined by `3N_{\{1,2,3\}}3`, `2N_{\{1,2,4\}}3`, `3N_{\{1,3,4\}}3`, and
`3N_{\{2,3,4\}}2`. -/
theorem D4_3_eq_fourNever :
    D4_3 =
      neverDomainAlt4 (2, 0, 1, 2, .third) ∩ neverDomainAlt4 (1, 0, 1, 3, .third) ∩
        neverDomainAlt4 (2, 0, 2, 3, .third) ∩ neverDomainAlt4 (2, 1, 2, 3, .second) := by
  rw [D4_3_def]
  exact domainAlt4_eq_inter_four_never_of_bool' listD4_3
    (2, 0, 1, 2, .third) (1, 0, 1, 3, .third) (2, 0, 2, 3, .third) (2, 1, 2, 3, .second)
    (by decide)

/-- `brokenE` is a Condorcet domain. -/
theorem brokenE_isCondorcet : IsCondorcet brokenE := by
  rw [brokenE_def, isCondorcet_domainAlt3_iff]
  decide

/-- `brokenE` is not a maximal Condorcet domain. -/
theorem brokenE_not_isMaximal : ¬IsMaximal brokenE := by
  rw [brokenE_def, isMaximal_domainAlt3_iff']
  decide

/-- `D_{4,3}` equals the never-last composition `brokenE ◇ D_{3,2}(3, 2, 4)`. -/
theorem D4_3_eq_nlJoin :
    D4_3 = nlJoinNat (by decide : 2 ≤ 4) brokenE
      (triple32 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩) := by
  rw [D4_3_def, brokenE_def, ← domainTail4_listTail32_324_eq_triple32, nlJoinNat4_eq_domainAlt4]
  exact domainAlt4_eq_of_sameSet4Bool (by decide)

/-- Alternative `4` is a right obstruction to the swap `3 2 → 2 3` in `D_{3,2}(3, 2, 4)`. -/
theorem brokenSnake_rightObstruction :
    IsRightObstruction
      (triple32 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩)
      ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ := by
  rw [← domainTail4_listTail32_324_eq_triple32]
  change IsRightObstruction (domainTail4 listTail32_324)
    (tail4Equiv 2) (tail4Equiv 1) (tail4Equiv 0)
  rw [isRightObstruction_domainTail4_iff
    (by decide : isCondorcet3Bool listTail32_324 = true)]
  decide

/-- Inserting `123` into `brokenE` yields a non-Condorcet never-last composition with
`D_{3,2}(3, 2, 4)`. -/
theorem brokenSnake_insert_123_not_isCondorcet :
    ¬IsCondorcet (nlJoinNat (by decide : 2 ≤ 4)
      (insert (mkAlt3 ⟨0, 1, 2, by decide⟩) brokenE)
      (triple32 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩)) := by
  rw [brokenE_def, ← domainAlt3_cons, ← domainTail4_listTail32_324_eq_triple32,
    nlJoinNat4_eq_domainAlt4, isCondorcet_domainAlt4_iff]
  decide

/-- Inserting `231` into `brokenE` yields a non-Condorcet never-last composition with
`D_{3,2}(3, 2, 4)`. -/
theorem brokenSnake_insert_231_not_isCondorcet :
    ¬IsCondorcet (nlJoinNat (by decide : 2 ≤ 4)
      (insert (mkAlt3 ⟨1, 2, 0, by decide⟩) brokenE)
      (triple32 (⟨3, by decide⟩ : Finset.Icc 2 4) ⟨2, by decide⟩ ⟨4, by decide⟩)) := by
  rw [brokenE_def, ← domainAlt3_cons, ← domainTail4_listTail32_324_eq_triple32,
    nlJoinNat4_eq_domainAlt4, isCondorcet_domainAlt4_iff]
  decide

/-- Counterexample witnessing `¬(brokenE ⊆ D_{3,2})`: the ordering `312` lies in `brokenE`
but not in `D_{3,2} = {123, 231, 132, 321}`. -/
theorem brokenE_witness_not_in_list32 :
    mkAlt3 ⟨2, 0, 1, by decide⟩ ∈ brokenE ∧ mkAlt3 ⟨2, 0, 1, by decide⟩ ∉ domainAlt3 list32 := by
  rw [brokenE_def, mem_domainAlt3_iff, mem_domainAlt3_iff]
  exact ⟨mem_of_any_beqTuple3 (by decide), not_mem_of_any_beqTuple3_false (by decide)⟩

/-- Refutation of the inclusion `E ⊆ D_{3,2}` claimed for the broken snake. -/
theorem brokenE_not_subset_list32 : ¬(brokenE ⊆ domainAlt3 list32) := by
  intro hsub
  have hw := brokenE_witness_not_in_list32
  exact hw.2 (hsub hw.1)

/-- Repaired maximal superset of `brokenE`: `brokenE ⊆ D_{3,1}(1, 2, 3)`. -/
theorem brokenE_subset_triple31 :
    brokenE ⊆ triple31 (alt 3 1) (alt 3 2) (alt 3 3) := by
  rw [brokenE_def, ← domainAlt3_list31_eq_triple31]
  exact domainAlt3_subset_of_bool (by decide)

/-- Repaired maximal superset of `brokenE`: `brokenE ⊆ D_{3,3}(1, 3, 2)`. -/
theorem brokenE_subset_triple33_132 :
    brokenE ⊆ triple33 (alt 3 1) (alt 3 3) (alt 3 2) := by
  rw [brokenE_def, ← domainAlt3_list33_132_eq_triple33]
  exact domainAlt3_subset_of_bool (by decide)

/-- The seven covering-graph edges of `D_{4,3}`. -/
@[expose] def edgesFig9 : List (PermTuple4 × PermTuple4) :=
  [ (⟨2, 1, 0, 3, by decide⟩, ⟨2, 0, 1, 3, by decide⟩),
    (⟨2, 0, 1, 3, by decide⟩, ⟨0, 2, 1, 3, by decide⟩),
    (⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 3, 0, by decide⟩),
    (⟨2, 1, 3, 0, by decide⟩, ⟨2, 3, 1, 0, by decide⟩),
    (⟨2, 1, 3, 0, by decide⟩, ⟨1, 3, 2, 0, by decide⟩),
    (⟨2, 3, 1, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩),
    (⟨1, 3, 2, 0, by decide⟩, ⟨3, 1, 2, 0, by decide⟩) ]

/-- Exact adjacency characterization for the covering graph of `D_{4,3}`. -/
theorem coveringGraph_D4_3_adj_iff (u v : D4_3) :
    (coveringGraph D4_3).Adj u v ↔
      ∃ p ∈ edgesFig9, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  rw [coveringGraph_adj_congr D4_3_def u v]
  exact coveringGraph_domainAlt4_exact_edges_of_bool' listD4_3 edgesFig9 (by decide) _ _

end Example9

end Papers.arxiv_2412_09852

end
