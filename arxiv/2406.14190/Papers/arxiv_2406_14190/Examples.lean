module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Jonathan Chung, Vijay Ganesh,
   Albert Oliveras, "Extended Resolution Clause Learning via Dual Implication Points",
   arXiv:2406.14190, https://arxiv.org/abs/2406.14190, DOI:
   https://doi.org/10.46298/lmcs-22(2:23)2026. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14190.ConflictGraph

/-!
# Worked Examples and Formalization Note Witnesses

This module formalizes all worked examples and figures from Sections 3–4 of *Extended Resolution
Clause Learning via Dual Implication Points* (`arXiv:2406.14190`):

1. **Example `\ref{ex:conflict}`**, **Figure `\ref{fig:imp-graph}`**, **Figure
   `\ref{fig:allDIPsAndLearned}`**, and **Example 3** (`main.tex:190-287, 343-381, 660-689`),
   together with compiling witnesses for three minor source discrepancies documented in
   `README.md` (`## Formalization Notes`):
   - Clause (11) as printed (`¬x₁₁ ∨ x₁₂`, `main.tex:194`) yields no conflict on clause (13)
     (`ex1_printed_formula_satisfiable_with_assignment`); repairing it to `¬x₁₁ ∨ ¬x₁₂`
     reproduces Figure `\ref{fig:imp-graph}` (`ex1ConflictGraph`).
   - The printed third extension clause (`x₁₀ ∨ ¬x₁₁ ∨ ¬z`, `main.tex:373`) forces `z = false`
     rather than encoding `z ↔ ¬x₁₀ ∧ x₁₁` (`ex1_printed_extClauses_force_false`); repairing it
     to `x₁₀ ∨ ¬x₁₁ ∨ z` matches `extAndClauses` (`ex1_repaired_extClauses_iff`).
   - Adding the extra edge `x₇ → ¬x₁₀` in Example 3 (`main.tex:683-688`) eliminates `x₈` and
     `¬x₉` purely by crossing separators while leaving `x₁₁` in the TVDs `{x₁₁, ¬x₁₀}` and
     `{x₁₁, x₁₃}` (`ex3_extraEdge_x11_still_tvd`, `ex3_extraEdge_x8_x9_eliminated`).
2. **Example `\ref{ex:failed-naive-dip}`** and **Figure `\ref{fig:failed-naive-dip}`**
   (`main.tex:440-524`): uniqueness of the DIP `{x₂, x₅}` and verification that backward-trail
   1UIP resolution on the stated trail never detects `{x₂, x₅}`.
3. **Figure `\ref{fig:DIPalgorithm}`** (`main.tex:566-611`): exact characterization of bypassed
   nodes `{a₄, b₃, b₄}`, crossing separator `b₂ → c → d → a₄`, and all 9 valid TVD pairs.
-/

public section

namespace Papers.arxiv_2406_14190

open Cslib.Logic.PL

private theorem list_disjoint_of_all_not_mem {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h : l₁.all (fun x => decide (x ∉ l₂)) = true) :
    l₁.Disjoint l₂ := fun _ hx1 hx2 =>
  (of_decide_eq_true (List.all_eq_true.mp h _ hx1)) hx2

section Example1And3

/-! ### Example `\ref{ex:conflict}`, Figure `\ref{fig:imp-graph}`, Figure
`\ref{fig:allDIPsAndLearned}`, and Example 3 (`main.tex:190-287, 343-381, 660-689`) -/

/-- The 13 clauses printed in Example `\ref{ex:conflict}` (`main.tex:194-199`), with `x_i ↦ i`
(`1 ≤ i ≤ 13`) and `y_j ↦ 100 + j` (`1 ≤ j ≤ 6`), using printed clause (11) `¬x₁₁ ∨ x₁₂`. -/
@[expose] def ex1PrintedFormula : CNF ℕ :=
  [ [(101, true), (1, false), (2, true)],
    [(1, false), (3, false)],
    [(102, true), (1, false), (4, true)],
    [(103, false), (2, false), (3, true), (4, false), (5, true)],
    [(101, true), (5, false), (6, false)],
    [(5, false), (7, true)],
    [(6, true), (7, false), (8, true)],
    [(103, false), (104, false), (5, false), (9, false)],
    [(104, false), (9, true), (10, false)],
    [(105, false), (106, true), (8, false), (9, true), (11, true)],
    [(11, false), (12, true)],
    [(10, true), (11, false), (13, true)],
    [(12, true), (13, false)] ]

/-- Previous-level literals `{¬y₁, ¬y₂, y₃, y₄, y₅, ¬y₆}` of Example `\ref{ex:conflict}`
(`main.tex:203`). -/
@[expose] def ex1PrevLits : List (Literal ℕ) :=
  [(101, false), (102, false), (103, true), (104, true), (105, true), (106, false)]

/-- **Formalization Note 1 (compiling witness)**: under clause (11) as printed in
`main.tex:194` (`¬x₁₁ ∨ x₁₂`), the previous-level assignment `ex1PrevLits` together with decision
`x₁ = true` extends to a total satisfying assignment of all 13 printed clauses, producing no
conflict on clause (13). -/
theorem ex1_printed_formula_satisfiable_with_assignment :
    ∃ σ : ℕ → Bool,
      (∀ l ∈ ex1PrevLits, Literal.eval σ l = true) ∧
      σ 1 = true ∧
      ex1PrintedFormula.eval σ = true := by
  let σ : ℕ → Bool := fun v =>
    match v with
    | 1 | 2 | 4 | 5 | 7 | 8 | 11 | 12 | 13 | 103 | 104 | 105 => true
    | _ => false
  refine ⟨σ, by decide, rfl, by decide⟩

/-- The repaired 13 clauses of Example `\ref{ex:conflict}`, with clause (11) repaired to
`¬x₁₁ ∨ ¬x₁₂` so that `x₁₁` unit-propagates `¬x₁₂` and falsifies clause (13) `x₁₂ ∨ ¬x₁₃`,
matching Figure `\ref{fig:imp-graph}` and `main.tex:203`. -/
@[expose] def ex1Formula : CNF ℕ :=
  [ [(101, true), (1, false), (2, true)],
    [(1, false), (3, false)],
    [(102, true), (1, false), (4, true)],
    [(103, false), (2, false), (3, true), (4, false), (5, true)],
    [(101, true), (5, false), (6, false)],
    [(5, false), (7, true)],
    [(6, true), (7, false), (8, true)],
    [(103, false), (104, false), (5, false), (9, false)],
    [(104, false), (9, true), (10, false)],
    [(105, false), (106, true), (8, false), (9, true), (11, true)],
    [(11, false), (12, false)],
    [(10, true), (11, false), (13, true)],
    [(12, true), (13, false)] ]

/-- Unit-propagation trail for Example `\ref{ex:conflict}` matching Figure `\ref{fig:imp-graph}`. -/
@[expose] def ex1PropTrail : List (Literal ℕ × Clause ℕ) :=
  [ ((2, true),  [(101, true), (1, false), (2, true)]),
    ((3, false), [(1, false), (3, false)]),
    ((4, true),  [(102, true), (1, false), (4, true)]),
    ((5, true),  [(103, false), (2, false), (3, true), (4, false), (5, true)]),
    ((6, false), [(101, true), (5, false), (6, false)]),
    ((7, true),  [(5, false), (7, true)]),
    ((8, true),  [(6, true), (7, false), (8, true)]),
    ((9, false), [(103, false), (104, false), (5, false), (9, false)]),
    ((10, false), [(104, false), (9, true), (10, false)]),
    ((11, true), [(105, false), (106, true), (8, false), (9, true), (11, true)]),
    ((12, false), [(11, false), (12, false)]),
    ((13, true), [(10, true), (11, false), (13, true)]) ]

/-- The conflict graph of Example `\ref{ex:conflict}` / Figure `\ref{fig:imp-graph}`
(`main.tex:190-281`). -/
@[expose] def ex1ConflictGraph : ConflictGraph ℕ where
  formula := ex1Formula
  prevLits := ex1PrevLits
  decisionLit := (1, true)
  propTrail := ex1PropTrail
  conflictClause := [(12, true), (13, false)]
  prev_nodup := by decide
  curr_nodup := by decide
  prev_curr_disjoint := by intro a; revert a; decide
  reason_mem := by decide
  reason_unit := by
    intro i hi
    match i, hi with
    | 0, _ => decide +revert
    | 1, _ => decide +revert
    | 2, _ => decide +revert
    | 3, _ => decide +revert
    | 4, _ => decide +revert
    | 5, _ => decide +revert
    | 6, _ => decide +revert
    | 7, _ => decide +revert
    | 8, _ => decide +revert
    | 9, _ => decide +revert
    | 10, _ => decide +revert
    | 11, _ => decide +revert
  conflict_mem := by decide
  conflict_falsified := by decide

/-- **Formalization Note 2 (compiling witness)**: the three extension clauses printed at
`main.tex:372-374` (`¬z ∨ ¬x₁₀`, `¬z ∨ x₁₁`, `x₁₀ ∨ ¬x₁₁ ∨ ¬z`) force `z = false` under every
satisfying assignment, failing to encode `z ↔ ¬x₁₀ ∧ x₁₁` when `x₁₀ = false, x₁₁ = true`. -/
theorem ex1_printed_extClauses_force_false :
    let printed : CNF ℕ :=
      [[(200, false), (10, false)], [(200, false), (11, true)],
        [(10, true), (11, false), (200, false)]]
    (∀ σ : ℕ → Bool, printed.eval σ = true → σ 200 = false) ∧
    (∃ σ : ℕ → Bool, σ 200 = (!σ 10 && σ 11) ∧ printed.eval σ = false) := by
  intro printed
  constructor
  · intro σ hσ
    simp only [printed, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hσ
    cases h10 : σ 10 <;> cases h11 : σ 11 <;> cases h200 : σ 200 <;> simp_all
  · exact ⟨fun v => if v = 11 || v = 200 then true else false, by decide, by decide⟩

/-- Repairing the third clause of `main.tex:373` to `x₁₀ ∨ ¬x₁₁ ∨ z` gives exact equivalence
with `z ↔ ¬x₁₀ ∧ x₁₁`. -/
theorem ex1_repaired_extClauses_iff (σ : ℕ → Bool) :
    (extAndClauses 200 (10, false) (11, true)).eval σ = true ↔
      σ 200 = (!σ 10 && σ 11) := by
  simpa [Literal.eval] using eval_extAndClauses_eq_true_iff σ 200 (10, false) (11, true)

/-- Helper: concrete closed-set certificate for `ex1ConflictGraph.digraph` separating `s` from
`none` across a cut set `T`. -/
private theorem ex1_cut_of_sourceSet {s : Option (Literal ℕ)} {S T : List (Option (Literal ℕ))}
    (hs : s ∈ S) (hnone : none ∉ S)
    (hstep : ∀ u ∈ S, ∀ v ∈ (ex1ConflictGraph.currentLits.map some ++ [none]),
      ex1ConflictGraph.digraph.Adj u v → v ∉ T → v ∈ S) :
    ∀ p, ex1ConflictGraph.digraph.IsDipath s none p → ∃ v ∈ p, v ∈ T := by
  have hsep : ex1ConflictGraph.digraph.IsSeparator {s} {none} {v | v ∈ T} := by
    refine Digraph.isSeparator_of_forall_adj (fun v => v ∈ S) ?_ ?_ ?_
    · intro u v huv hu hvT
      exact hstep u hu v (ex1ConflictGraph.digraph_adj_mem_target huv) huv hvT
    · intro a ha _; rw [Set.mem_singleton_iff.mp ha]; exact hs
    · intro b hb _; rw [Set.mem_singleton_iff.mp hb]; exact hnone
  intro p hp
  exact hsep rfl rfl p hp

/-- Decidability of adjacency in `ex1ConflictGraph.digraph`. -/
local instance instDecidableRelEx1Digraph :
    DecidableRel ex1ConflictGraph.digraph.Adj := fun u v => by
  unfold ConflictGraph.digraph
  rcases u with _ | l₁ <;> rcases v with _ | l₂ <;> infer_instance

/-- Exact characterization of all UIPs in Example `\ref{ex:conflict}` (`main.tex:283`):
only `x₁` and `x₅` are UIPs, and `x₅` is the 1UIP. -/
theorem ex1_uip_characterization :
    ex1ConflictGraph.IsFirstUIP (5, true) ∧
    ∀ u, ex1ConflictGraph.IsUIP u ↔ u = (1, true) ∨ u = (5, true) := by
  have h5_uip : ex1ConflictGraph.IsUIP (5, true) := by
    refine ⟨by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (1, true), some (2, true), some (3, false), some (4, true)])
      (T := [some (5, true)]) (by decide) (by decide) (by decide) p hp
    exact List.mem_singleton.mp hvT ▸ hvp
  have h1_uip : ex1ConflictGraph.IsUIP (1, true) := ex1ConflictGraph.isUIP_decisionLit
  -- Concrete dipaths witnessing that no literal other than `x₁, x₅` is a UIP:
  have hpA : ex1ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (2, true), some (5, true), some (6, false), some (8, true),
       some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hpB : ex1ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (3, false), some (5, true), some (7, true), some (8, true),
       some (11, true), some (13, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hpC : ex1ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (4, true), some (5, true), some (9, false), some (10, false),
       some (13, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hiff : ∀ u, ex1ConflictGraph.IsUIP u ↔ u = (1, true) ∨ u = (5, true) := by
    intro u
    constructor
    · rintro ⟨hu_curr, hdom⟩
      have hA := hdom _ hpA
      have hB := hdom _ hpB
      have hC := hdom _ hpC
      simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hA hB hC
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
        simp_all
    · rintro (rfl | rfl)
      · exact h1_uip
      · exact h5_uip
  refine ⟨⟨h5_uip, fun u hu => ?_⟩, hiff⟩
  rcases (hiff u).mp hu with rfl | rfl
  · have hp15 : ex1ConflictGraph.digraph.IsDipath (some (1, true)) (some (5, true))
        [some (1, true), some (2, true), some (5, true)] :=
      ⟨by decide, rfl, rfl, by decide⟩
    exact (ex1ConflictGraph.digraph_rank_le_of_isDipath hp15).1
  · exact le_rfl

/-- **LBD of the 1UIP learned clause in Example `\ref{ex:conflict}`** (`main.tex:284-286`):
when `x₅` is at level 5, `y₃, y₄, y₆` at level 2, and `y₁, y₅` at level 4, the LBD of
`y₁ ∨ ¬y₃ ∨ ¬y₄ ∨ ¬y₅ ∨ y₆ ∨ ¬x₅` is `3`. -/
theorem ex1_uipClause_lbd_eq_three :
    let levelOf : ℕ → ℕ := fun v =>
      match v with
      | 103 | 104 | 106 => 2
      | 101 | 105 => 4
      | _ => 5
    let learned : Clause ℕ :=
      [(101, true), (103, false), (104, false), (105, false), (106, true), (5, false)]
    lbd levelOf learned = 3 := by
  decide

/-- The two internally vertex-disjoint paths `πₐ` and `π_b` between `x₅` and `⊥` in Example 3
(`main.tex:663-665`). -/
@[expose] def ex3PathA : List (Option (Literal ℕ)) :=
  [some (5, true), some (7, true), some (8, true), some (11, true), some (12, false), none]

/-- Path `π_b` of Example 3 (`main.tex:664-665`). -/
@[expose] def ex3PathB : List (Option (Literal ℕ)) :=
  [some (5, true), some (9, false), some (10, false), some (13, true), none]

/-- **Complete list of all 5 TVD/DIP pairs between `x₅` and `⊥`** (Figure
`\ref{fig:allDIPsAndLearned}` and Example 3, `main.tex:343-367, 660-680`), together with the
bypassed node `x₇` and the two crossing separators `¬x₉ → x₁₁` and `x₁₁ → x₁₃`. -/
theorem ex1_and_ex3_complete_tvd_table :
    ex1ConflictGraph.digraph.IsDipath (some (5, true)) none ex3PathA ∧
    ex1ConflictGraph.digraph.IsDipath (some (5, true)) none ex3PathB ∧
    PathsVertexDisjoint ex3PathA ex3PathB ∧
    IsBypassed ex1ConflictGraph.digraph ex3PathA ex3PathB 1 ∧
    HasCrossingSeparator ex1ConflictGraph.digraph ex3PathA ex3PathB 2 2 ∧
    HasCrossingSeparator ex1ConflictGraph.digraph ex3PathA ex3PathB 4 1 ∧
    (∀ i j, 0 < i → ∀ (hi1 : i + 1 < ex3PathA.length),
        0 < j → ∀ (hj1 : j + 1 < ex3PathB.length),
      IsTVD ex1ConflictGraph.digraph (some (5, true)) none
        (ex3PathA[i]'(by omega)) (ex3PathB[j]'(by omega)) ↔
        (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨
        (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 3)) := by
  have hπₐ : ex1ConflictGraph.digraph.IsDipath (some (5, true)) none ex3PathA :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hπ_b : ex1ConflictGraph.digraph.IsDipath (some (5, true)) none ex3PathB :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hdisj : PathsVertexDisjoint ex3PathA ex3PathB :=
    list_disjoint_of_all_not_mem (by decide)
  have hbyp7 : IsBypassed ex1ConflictGraph.digraph ex3PathA ex3PathB 1 := by
    refine ⟨0, 2, by decide, by decide, by decide, by decide,
      [some (5, true), some (6, false), some (8, true)], ⟨by decide, rfl, rfl, by decide⟩,
      ⟨list_disjoint_of_all_not_mem (by decide), list_disjoint_of_all_not_mem (by decide)⟩⟩
  have hcross1 : HasCrossingSeparator ex1ConflictGraph.digraph ex3PathA ex3PathB 2 2 := by
    right
    refine ⟨3, 1, by decide, by decide, by decide, by decide,
      [some (9, false), some (11, true)], ⟨by decide, rfl, rfl, by decide⟩,
      pathAvoids_pair _ _ _ _⟩
  have hcross2 : HasCrossingSeparator ex1ConflictGraph.digraph ex3PathA ex3PathB 4 1 := by
    left
    refine ⟨3, 3, by decide, by decide, by decide, by decide,
      [some (11, true), some (13, true)], ⟨by decide, rfl, rfl, by decide⟩,
      pathAvoids_pair _ _ _ _⟩
  -- Five positive TVD certificates using `ex1_cut_of_sourceSet`:
  have h21 : IsTVD ex1ConflictGraph.digraph (some (5, true)) none
      (some (8, true)) (some (9, false)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (5, true), some (6, false), some (7, true)])
      (T := [some (8, true), some (9, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have h31 : IsTVD ex1ConflictGraph.digraph (some (5, true)) none
      (some (11, true)) (some (9, false)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (5, true), some (6, false), some (7, true), some (8, true)])
      (T := [some (11, true), some (9, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have h32 : IsTVD ex1ConflictGraph.digraph (some (5, true)) none
      (some (11, true)) (some (10, false)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (5, true), some (6, false), some (7, true), some (8, true), some (9, false)])
      (T := [some (11, true), some (10, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have h33 : IsTVD ex1ConflictGraph.digraph (some (5, true)) none
      (some (11, true)) (some (13, true)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (5, true), some (6, false), some (7, true), some (8, true),
        some (9, false), some (10, false)])
      (T := [some (11, true), some (13, true)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have h43 : IsTVD ex1ConflictGraph.digraph (some (5, true)) none
      (some (12, false)) (some (13, true)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := ex1_cut_of_sourceSet
      (S := [some (5, true), some (6, false), some (7, true), some (8, true),
        some (9, false), some (10, false), some (11, true)])
      (T := [some (12, false), some (13, true)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  -- Witness paths ruling out the remaining 7 pairs of `(i, j) ∈ {1..4} × {1..3}`:
  have hp_byp7 : ex1ConflictGraph.digraph.IsDipath (some (5, true)) none
      [some (5, true), some (6, false), some (8, true), some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_9_11 : ex1ConflictGraph.digraph.IsDipath (some (5, true)) none
      [some (5, true), some (9, false), some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_11_13 : ex1ConflictGraph.digraph.IsDipath (some (5, true)) none
      [some (5, true), some (6, false), some (8, true), some (11, true), some (13, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  refine ⟨hπₐ, hπ_b, hdisj, hbyp7, hcross1, hcross2, fun i j hi0 hi1 hj0 hj1 => ?_⟩
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    simp [ex3PathA] at hi1; omega
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by
    simp [ex3PathB] at hj1; omega
  have hneg : ∀ (a b : Option (Literal ℕ)) (p : List (Option (Literal ℕ))),
      ex1ConflictGraph.digraph.IsDipath (some (5, true)) none p → a ∉ p → b ∉ p →
      ¬ IsTVD ex1ConflictGraph.digraph (some (5, true)) none a b :=
    fun _ _ p hp ha hb h => (h.2.2.2.2.2 p hp).elim ha hb
  rcases hi_cases with rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
  · exact ⟨fun h => absurd h (hneg (some (7, true)) (some (9, false)) _ hp_byp7
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg (some (7, true)) (some (10, false)) _ hp_byp7
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg (some (7, true)) (some (13, true)) _ hp_byp7
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => h21⟩
  · exact ⟨fun h => absurd h (hneg (some (8, true)) (some (10, false)) _ hp_9_11
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg (some (8, true)) (some (13, true)) _ hp_9_11
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ => h31⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun _ => h32⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), fun _ => h33⟩
  · exact ⟨fun h => absurd h (hneg (some (12, false)) (some (9, false)) _ hp_11_13
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg (some (12, false)) (some (10, false)) _ hp_11_13
      (by decide) (by decide)), fun h => by simp at h⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), fun _ => h43⟩

/-- **Formalization Note 3 (compiling witness)** (`main.tex:683-688`): adding the extra edge
`x₇ → ¬x₁₀` to Example 3's digraph eliminates `x₈` and `¬x₉` purely via crossing separators
(neither is bypassed), whereas `x₁₁` **still** participates in valid TVDs `{x₁₁, ¬x₁₀}` and
`{x₁₁, x₁₃}` (contrary to the remark that `x₈` and `x₁₁` are eliminated). -/
theorem ex3_extraEdge_witness :
    let G_ext : Digraph (Option (Literal ℕ)) :=
      { Adj := fun u v => ex1ConflictGraph.digraph.Adj u v ∨
          (u = some (7, true) ∧ v = some (10, false)) }
    IsTVD G_ext (some (5, true)) none (some (11, true)) (some (10, false)) ∧
    IsTVD G_ext (some (5, true)) none (some (11, true)) (some (13, true)) ∧
    (∀ b, ¬ IsTVD G_ext (some (5, true)) none (some (8, true)) b) ∧
    (∀ a, ¬ IsTVD G_ext (some (5, true)) none a (some (9, false))) := by
  intro G_ext
  let _ : DecidableRel G_ext.Adj := fun u v => by
    dsimp only [G_ext]; infer_instance
  have hcut_ext : ∀ {S T : List (Option (Literal ℕ))},
      some (5, true) ∈ S → none ∉ S →
      (∀ u ∈ S, ∀ v ∈ (ex1ConflictGraph.currentLits.map some ++ [none]),
        G_ext.Adj u v → v ∉ T → v ∈ S) →
      ∀ p, G_ext.IsDipath (some (5, true)) none p → ∃ v ∈ p, v ∈ T := by
    intro S T hs hnone hstep p hp
    have hsep : G_ext.IsSeparator {some (5, true)} {none} {v | v ∈ T} := by
      refine Digraph.isSeparator_of_forall_adj (fun v => v ∈ S) ?_ ?_ ?_
      · intro u v huv hu hvT
        have hv_mem : v ∈ ex1ConflictGraph.currentLits.map some ++ [none] := by
          rcases huv with h0 | ⟨-, rfl⟩
          · exact ex1ConflictGraph.digraph_adj_mem_target h0
          · decide
        exact hstep u hu v hv_mem huv hvT
      · intro a ha _; rw [Set.mem_singleton_iff.mp ha]; exact hs
      · intro b hb _; rw [Set.mem_singleton_iff.mp hb]; exact hnone
    exact hsep rfl rfl p hp
  have h11_10 : IsTVD G_ext (some (5, true)) none (some (11, true)) (some (10, false)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut_ext
      (S := [some (5, true), some (6, false), some (7, true), some (8, true), some (9, false)])
      (T := [some (11, true), some (10, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have h11_13 : IsTVD G_ext (some (5, true)) none (some (11, true)) (some (13, true)) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut_ext
      (S := [some (5, true), some (6, false), some (7, true), some (8, true),
        some (9, false), some (10, false)])
      (T := [some (11, true), some (13, true)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  -- Three paths in `G_ext`:
  -- `p_new` uses `x₇ → ¬x₁₀`, avoiding `{x₈, ¬x₉, x₁₁, ¬x₁₂}`;
  -- `p_9_11` avoids `{x₇, x₈, ¬x₁₀, x₁₃}`;
  -- `p_6_13` avoids `{x₇, ¬x₉, ¬x₁₀, ¬x₁₂}`.
  have hp_new : G_ext.IsDipath (some (5, true)) none
      [some (5, true), some (7, true), some (10, false), some (13, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_9_11 : G_ext.IsDipath (some (5, true)) none
      [some (5, true), some (9, false), some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_6_13 : G_ext.IsDipath (some (5, true)) none
      [some (5, true), some (6, false), some (8, true), some (11, true), some (13, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_6_12 : G_ext.IsDipath (some (5, true)) none
      [some (5, true), some (6, false), some (8, true), some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  refine ⟨h11_10, h11_13, fun b htvd => ?_, fun a htvd => ?_⟩
  · -- `b` must hit both `hp_new` and `hp_9_11` (neither contains `some (8, true)`).
    have hb1 : b ∈ [some (5, true), some (7, true), some (10, false), some (13, true), none] :=
      (htvd.2.2.2.2.2 _ hp_new).resolve_left (by decide)
    have hb2 : b ∈ [some (5, true), some (9, false), some (11, true), some (12, false), none] :=
      (htvd.2.2.2.2.2 _ hp_9_11).resolve_left (by decide)
    have hbs := htvd.2.2.1
    have hbt := htvd.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1 hb2
    rcases hb1 with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · -- `a` must hit both `hp_new` and `hp_6_12` (neither contains `some (9, false)`).
    have ha1 : a ∈ [some (5, true), some (7, true), some (10, false), some (13, true), none] :=
      (htvd.2.2.2.2.2 _ hp_new).resolve_right (by decide)
    have ha2 : a ∈ [some (5, true), some (6, false), some (8, true),
        some (11, true), some (12, false), none] :=
      (htvd.2.2.2.2.2 _ hp_6_12).resolve_right (by decide)
    have has := htvd.1
    have hat := htvd.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 ha2
    rcases ha1 with rfl | rfl | rfl | rfl | rfl <;> simp_all

end Example1And3

section Example2FailedNaiveDIP

/-! ### Example `\ref{ex:failed-naive-dip}` and Figure `\ref{fig:failed-naive-dip}`
(`main.tex:440-524`) -/

/-- The 7 clauses of Example `\ref{ex:failed-naive-dip}` (`main.tex:508-516`). -/
@[expose] def ex2Formula : CNF ℕ :=
  [ [(1, false), (2, true)],
    [(1, false), (3, true)],
    [(1, false), (4, true)],
    [(3, false), (4, false), (5, true)],
    [(2, false), (6, true)],
    [(2, false), (7, true)],
    [(5, false), (6, false), (7, false)] ]

/-- Chronological unit-propagation trail `x₂, x₃, x₄, x₆, x₇, x₅` matching the reverse trail
column of Figure `\ref{fig:failed-naive-dip}` (`main.tex:473-481`). -/
@[expose] def ex2PropTrail : List (Literal ℕ × Clause ℕ) :=
  [ ((2, true), [(1, false), (2, true)]),
    ((3, true), [(1, false), (3, true)]),
    ((4, true), [(1, false), (4, true)]),
    ((6, true), [(2, false), (6, true)]),
    ((7, true), [(2, false), (7, true)]),
    ((5, true), [(3, false), (4, false), (5, true)]) ]

/-- Conflict graph of Example `\ref{ex:failed-naive-dip}` (`main.tex:504-524`). -/
@[expose] def ex2ConflictGraph : ConflictGraph ℕ where
  formula := ex2Formula
  prevLits := []
  decisionLit := (1, true)
  propTrail := ex2PropTrail
  conflictClause := [(5, false), (6, false), (7, false)]
  prev_nodup := by decide
  curr_nodup := by decide
  prev_curr_disjoint := by intro a; revert a; decide
  reason_mem := by decide
  reason_unit := by
    intro i hi
    match i, hi with
    | 0, _ => decide +revert
    | 1, _ => decide +revert
    | 2, _ => decide +revert
    | 3, _ => decide +revert
    | 4, _ => decide +revert
    | 5, _ => decide +revert
  conflict_mem := by decide
  conflict_falsified := by decide

/-- Decidability of adjacency in `ex2ConflictGraph.digraph`. -/
local instance instDecidableRelEx2Digraph :
    DecidableRel ex2ConflictGraph.digraph.Adj := fun u v => by
  unfold ConflictGraph.digraph
  rcases u with _ | l₁ <;> rcases v with _ | l₂ <;> infer_instance

/-- **Uniqueness of the DIP `{x₂, x₅}` in Example `\ref{ex:failed-naive-dip}`**
(`main.tex:520-521`). -/
theorem ex2_unique_dip (a b : Literal ℕ) :
    ex2ConflictGraph.IsDIP a b ↔
      (a = (2, true) ∧ b = (5, true)) ∨ (a = (5, true) ∧ b = (2, true)) := by
  have hp1 : ex2ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (3, true), some (5, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp2 : ex2ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (4, true), some (5, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp3 : ex2ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (2, true), some (6, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp4 : ex2ConflictGraph.digraph.IsDipath (some (1, true)) none
      [some (1, true), some (2, true), some (7, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have h1_uip : ex2ConflictGraph.IsUIP (1, true) := ex2ConflictGraph.isUIP_decisionLit
  have hcut25 : ∀ p, ex2ConflictGraph.digraph.IsDipath (some (1, true)) none p →
      some (2, true) ∈ p ∨ some (5, true) ∈ p := by
    intro p hp
    have hsep : ex2ConflictGraph.digraph.IsSeparator {some (1, true)} {none}
        {v | v ∈ ([some (2, true), some (5, true)] : List (Option (Literal ℕ)))} := by
      refine Digraph.isSeparator_of_forall_adj
        (fun v => v ∈ ([some (1, true), some (3, true), some (4, true)] :
          List (Option (Literal ℕ))))
        ?_ (by simp) (by simp)
      intro u v huv hu hvT
      have hcheck : ∀ u ∈ ([some (1, true), some (3, true), some (4, true)] :
          List (Option (Literal ℕ))),
          ∀ v ∈ ex2ConflictGraph.currentLits.map some ++ [none],
            ex2ConflictGraph.digraph.Adj u v →
            v ∉ ([some (2, true), some (5, true)] : List (Option (Literal ℕ))) →
            v ∈ ([some (1, true), some (3, true), some (4, true)] : List (Option (Literal ℕ))) := by
        decide
      exact hcheck u hu v (ex2ConflictGraph.digraph_adj_mem_target huv) huv hvT
    obtain ⟨v, hvp, hvT⟩ := hsep rfl rfl p hp
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  constructor
  · rintro ⟨ha_curr, hb_curr, hab, hna, hnb, hcut⟩
    have ha_ne1 : a ≠ (1, true) := fun h => hna (h ▸ h1_uip)
    have hb_ne1 : b ≠ (1, true) := fun h => hnb (h ▸ h1_uip)
    have h1 := hcut _ hp1
    have h2 := hcut _ hp2
    have h3 := hcut _ hp3
    have h4 := hcut _ hp4
    simp only [List.mem_cons, Option.some.injEq, Option.some_ne_none, List.not_mem_nil, or_false,
      ha_ne1, hb_ne1, false_or] at h1 h2 h3 h4
    rcases h1 with (rfl | rfl) | (rfl | rfl) <;>
      rcases h2 with (h | h) | (h | h) <;>
      rcases h3 with (h' | h') | (h' | h') <;>
      rcases h4 with (h'' | h'') | (h'' | h'') <;>
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by decide, by decide, by decide, ?_, ?_, hcut25⟩
      · intro h; have := h.2 _ hp1; simp at this
      · intro h; have := h.2 _ hp3; simp at this
    · refine ⟨by decide, by decide, by decide, ?_, ?_, fun p hp => (hcut25 p hp).symm⟩
      · intro h; have := h.2 _ hp3; simp at this
      · intro h; have := h.2 _ hp1; simp at this

/-- One backward-trail resolution step of the naive 1UIP-style procedure (resolving the current
clause with the reason of `l` if `l.negate` occurs in it, and deduplicating literals). -/
@[expose] def naiveResolveStep (c : Clause ℕ) (step : Literal ℕ × Clause ℕ) : Clause ℕ :=
  if step.1.negate ∈ c then
    if step.1.2 then (step.2.resolvent c step.1.1).dedup
    else (c.resolvent step.2 step.1.1).dedup
  else c

/-- **Incompleteness of naive backward-trail DIP detection** (Example `\ref{ex:failed-naive-dip}`,
Figure `\ref{fig:failed-naive-dip}`, `main.tex:472-524`): executing backward resolution along the
trail `[x₅, x₇, x₆, x₄, x₃, x₂]` starting from `¬x₅ ∨ ¬x₆ ∨ ¬x₇` produces the exact 7-clause
sequence of Figure `\ref{fig:failed-naive-dip}` and never encounters a clause with the two DIP
literals `{¬x₂, ¬x₅}` (the sole 2-literal clause encountered is `¬x₁ ∨ ¬x₂`, which contains the
UIP `x₁`). -/
theorem ex2_naive_backward_misses_dip :
    let c0 : Clause ℕ := [(5, false), (6, false), (7, false)]
    let c1 := naiveResolveStep c0 ((5, true), [(3, false), (4, false), (5, true)])
    let c2 := naiveResolveStep c1 ((7, true), [(2, false), (7, true)])
    let c3 := naiveResolveStep c2 ((6, true), [(2, false), (6, true)])
    let c4 := naiveResolveStep c3 ((4, true), [(1, false), (4, true)])
    let c5 := naiveResolveStep c4 ((3, true), [(1, false), (3, true)])
    let c6 := naiveResolveStep c5 ((2, true), [(1, false), (2, true)])
    let trace := [c0, c1, c2, c3, c4, c5, c6]
    c0.length = 3 ∧ c1.length = 4 ∧ c2.length = 4 ∧ c3.length = 3 ∧
    c4.length = 3 ∧ c5.length = 2 ∧ c6.length = 1 ∧
    (∀ l, l ∈ c5 ↔ l = (1, false) ∨ l = (2, false)) ∧
    (∀ c ∈ trace, ¬ (c.length = 2 ∧ (2, false) ∈ c ∧ (5, false) ∈ c)) := by
  intro c0 c1 c2 c3 c4 c5 c6 trace
  have hc5_sub : ∀ l ∈ c5, l = (1, false) ∨ l = (2, false) := by decide
  have hc5_1 : (1, false) ∈ c5 := by decide
  have hc5_2 : (2, false) ∈ c5 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun l => ⟨hc5_sub l, fun h => h.elim (fun he => he ▸ hc5_1) (fun he => he ▸ hc5_2)⟩,
    by decide⟩

end Example2FailedNaiveDIP

section Figure4DIPAlgorithm

/-! ### Figure `\ref{fig:DIPalgorithm}` (`main.tex:566-611`) -/

/-- The 14-vertex digraph of Figure `\ref{fig:DIPalgorithm}` (`main.tex:566-611`):
`0 = s`, `1..5 = a₁..a₅`, `6..10 = b₁..b₅`, `11 = t`, `12 = c`, `13 = d`. -/
@[expose] def fig4Digraph : Digraph (Fin 14) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 11) ∨
    (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) ∨
    (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11) ∨
    (u = 3 ∧ v = 5) ∨ (u = 7 ∧ v = 12) ∨ (u = 12 ∧ v = 13) ∨
    (u = 13 ∧ v = 4) ∨ (u = 13 ∧ v = 10)

/-- Decidability of adjacency in `fig4Digraph`. -/
local instance instDecidableRelFig4 : DecidableRel fig4Digraph.Adj := fun u v => by
  unfold fig4Digraph; infer_instance

/-- Path `πₐ = (s, a₁, a₂, a₃, a₄, a₅, t)` of Figure `\ref{fig:DIPalgorithm}`. -/
@[expose] def fig4PathA : List (Fin 14) := [0, 1, 2, 3, 4, 5, 11]

/-- Path `π_b = (s, b₁, b₂, b₃, b₄, b₅, t)` of Figure `\ref{fig:DIPalgorithm}`. -/
@[expose] def fig4PathB : List (Fin 14) := [0, 6, 7, 8, 9, 10, 11]

/-- **Complete verification of Figure `\ref{fig:DIPalgorithm}`** (`main.tex:605-609`):
`a₄` (index 4 on `πₐ`) and `b₃, b₄` (indices 3, 4 on `π_b`) are bypassed; `b₂ → c → d → a₄` is a
crossing separator blocking `(a₁, b₅)`, `(a₂, b₅)`, `(a₃, b₅)`; and all other 9 pairs
`{a'_i, b'_j}` from `{a₁, a₂, a₃, a₅} × {b₁, b₂, b₅}` are valid TVDs. -/
theorem fig4_complete_tvd_classification :
    fig4Digraph.IsDipath 0 11 fig4PathA ∧
    fig4Digraph.IsDipath 0 11 fig4PathB ∧
    PathsVertexDisjoint fig4PathA fig4PathB ∧
    IsBypassed fig4Digraph fig4PathA fig4PathB 4 ∧
    IsBypassed fig4Digraph fig4PathB fig4PathA 3 ∧
    IsBypassed fig4Digraph fig4PathB fig4PathA 4 ∧
    (∀ i ∈ ([1, 2, 3] : List ℕ), HasCrossingSeparator fig4Digraph fig4PathA fig4PathB i 5) ∧
    (∀ i j, 0 < i → ∀ (hi1 : i + 1 < fig4PathA.length),
        0 < j → ∀ (hj1 : j + 1 < fig4PathB.length),
      IsTVD fig4Digraph 0 11 (fig4PathA[i]'(by omega)) (fig4PathB[j]'(by omega)) ↔
        i ≠ 4 ∧ j ≠ 3 ∧ j ≠ 4 ∧ ¬ (i ≤ 3 ∧ j = 5)) := by
  have hπₐ : fig4Digraph.IsDipath 0 11 fig4PathA := ⟨by decide, rfl, rfl, by decide⟩
  have hπ_b : fig4Digraph.IsDipath 0 11 fig4PathB := ⟨by decide, rfl, rfl, by decide⟩
  have hdisj : PathsVertexDisjoint fig4PathA fig4PathB :=
    list_disjoint_of_all_not_mem (by decide)
  have hbyp_a4 : IsBypassed fig4Digraph fig4PathA fig4PathB 4 := by
    refine ⟨3, 5, by decide, by decide, by decide, by decide, [3, 5],
      ⟨by decide, rfl, rfl, by decide⟩,
      ⟨list_disjoint_of_all_not_mem (by decide), list_disjoint_of_all_not_mem (by decide)⟩⟩
  have hav_7_10 : PathAvoids fig4PathB fig4PathA [7, 12, 13, 10] :=
    ⟨list_disjoint_of_all_not_mem (by decide), list_disjoint_of_all_not_mem (by decide)⟩
  have hbyp_b3 : IsBypassed fig4Digraph fig4PathB fig4PathA 3 :=
    ⟨2, 5, by decide, by decide, by decide, by decide, [7, 12, 13, 10],
      ⟨by decide, rfl, rfl, by decide⟩, hav_7_10⟩
  have hbyp_b4 : IsBypassed fig4Digraph fig4PathB fig4PathA 4 :=
    ⟨2, 5, by decide, by decide, by decide, by decide, [7, 12, 13, 10],
      ⟨by decide, rfl, rfl, by decide⟩, hav_7_10⟩
  have hcross_b5 : ∀ i ∈ ([1, 2, 3] : List ℕ),
      HasCrossingSeparator fig4Digraph fig4PathA fig4PathB i 5 := by
    intro i hi
    right
    refine ⟨4, 2, by decide, by decide, ?_, by decide, [7, 12, 13, 4],
      ⟨by decide, rfl, rfl, by decide⟩,
      ⟨list_disjoint_of_all_not_mem (by decide), list_disjoint_of_all_not_mem (by decide)⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  -- Generic finite vertex-cut certificate via `Digraph.isVertexCut_of_forall_adj`.
  have mk_tvd : ∀ (a b : Fin 14) (S : Finset (Fin 14)),
      a ≠ b → (0 : Fin 14) ∈ S → (11 : Fin 14) ∉ S →
      (0 : Fin 14) ∉ ({a, b} : Finset (Fin 14)) → (11 : Fin 14) ∉ ({a, b} : Finset (Fin 14)) →
      (∀ u ∈ S, ∀ v, fig4Digraph.Adj u v → v ∉ S → v ∈ ({a, b} : Finset (Fin 14))) →
      IsTVD fig4Digraph 0 11 a b := fun a b S hab h0S h11S h0T h11T hST =>
    isTVD_iff_isVertexCut_pair.mpr ⟨hab,
      Digraph.isVertexCut_of_forall_adj h0S h11S h0T h11T hST⟩
  have hp_byp_a4 : fig4Digraph.IsDipath 0 11 [0, 1, 2, 3, 5, 11] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_byp_b34 : fig4Digraph.IsDipath 0 11 [0, 6, 7, 12, 13, 10, 11] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_cross : fig4Digraph.IsDipath 0 11 [0, 6, 7, 12, 13, 4, 5, 11] :=
    ⟨by decide, rfl, rfl, by decide⟩
  refine ⟨hπₐ, hπ_b, hdisj, hbyp_a4, hbyp_b3, hbyp_b4, hcross_b5, fun i j hi0 hi1 hj0 hj1 => ?_⟩
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [fig4PathA] at hi1; omega
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by simp [fig4PathB] at hj1; omega
  have hneg : ∀ (a b : Fin 14) (p : List (Fin 14)),
      fig4Digraph.IsDipath 0 11 p → a ∉ p → b ∉ p → ¬ IsTVD fig4Digraph 0 11 a b :=
    fun _ _ p hp ha hb h => (h.2.2.2.2.2 p hp).elim ha hb
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 1 6 {0} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 1 7 {0, 6} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · exact ⟨fun h => absurd h (hneg 1 8 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 1 9 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 1 10 _ hp_cross (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 2 6 {0, 1} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 2 7 {0, 1, 6} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · exact ⟨fun h => absurd h (hneg 2 8 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 2 9 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 2 10 _ hp_cross (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 3 6 {0, 1, 2} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 3 7 {0, 1, 2, 6} (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨fun h => absurd h (hneg 3 8 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 3 9 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 3 10 _ hp_cross (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 4 6 _ hp_byp_a4 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 4 7 _ hp_byp_a4 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 4 8 _ hp_byp_a4 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 4 9 _ hp_byp_a4 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 4 10 _ hp_byp_a4 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 5 6 {0, 1, 2, 3, 4} (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => mk_tvd 5 7 {0, 1, 2, 3, 4, 6} (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨fun h => absurd h (hneg 5 8 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun h => absurd h (hneg 5 9 _ hp_byp_b34 (by decide) (by decide)),
      fun h => by simp at h⟩
  · exact ⟨fun _ => by decide, fun _ =>
      mk_tvd 5 10 {0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13} (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)⟩

end Figure4DIPAlgorithm

end Papers.arxiv_2406_14190
