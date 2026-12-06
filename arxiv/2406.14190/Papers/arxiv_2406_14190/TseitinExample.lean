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

public import CslibFrontier.Logics.Propositional.Tseitin
public import Papers.arxiv_2406_14190.ConflictGraph
import Mathlib.Tactic.FinCases

/-!
# Tseitin Unsatisfiability and the `3 × 3`-Grid Tseitin ERCL Example

This module formalizes Section 5.1 (`sec:TseitinExample`, `main.tex:708-944`, Figures 5 and 6) of
*Extended Resolution Clause Learning via Dual Implication Points* (`arXiv:2406.14190`).

## Main definitions

* `Papers.arxiv_2406_14190.grid3x3Ends`, `Papers.arxiv_2406_14190.grid3x3Charge`: the
  `3 × 3`-grid multigraph and odd-charge assignment of Figure 5.
* `Papers.arxiv_2406_14190.tseitinConflict1`, `Papers.arxiv_2406_14190.tseitinConflict2`:
  the two conflict graphs of Figure 6(a)–(b).
* `Papers.arxiv_2406_14190.tseitin2PathA`, `Papers.arxiv_2406_14190.tseitin2PathB`:
  the two internally vertex-disjoint paths in Figure 6(b)
  (`main.tex:931-933`).

## Main results

* `Papers.arxiv_2406_14190.tseitin_unsat_iff_odd_charge`,
  `Papers.arxiv_2406_14190.tseitin_unsat_of_odd_charge`: on a connected multigraph, a Tseitin
  formula is unsatisfiable iff the total charge is odd (`main.tex:722-725`), recalling
  `Cslib.Logic.PL.CNF.satisfiable_tseitinFormula_iff` and
  `Cslib.Logic.PL.CNF.not_satisfiable_tseitinFormula`.
* `Papers.arxiv_2406_14190.grid3x3_tseitin_unsat`: the `3 × 3`-grid Tseitin formula of
  Figure 5 is unsatisfiable (`main.tex:724-725`).
* `Papers.arxiv_2406_14190.grid3x3_conflict1_clauses_mem_tseitinFormula`,
  `Papers.arxiv_2406_14190.grid3x3_conflict1_clauses_entailed`: every clause used in Conflict 1
  appears syntactically in `CNF.tseitinFormula grid3x3Ends grid3x3Charge` (up to variable
  reindexing and literal order) and is semantically entailed by the four satisfiable local vertex
  parity constraints at vertices `e, f, h, i`.
* `Papers.arxiv_2406_14190.tseitinConflict1_analysis`: Conflict 1 has 1UIP `e₇`, exact DIPs
  `{¬e₉, ¬e₁₀}` and `{e₁₂, ¬e₁₀}`, and entails the pre-DIP clause `e₄ ∨ ¬e₅ ∨ ¬e₆ ∨ ¬e₇ ∨ x` and
  post-DIP clause `¬x ∨ ¬e₁₁` (`main.tex:786-794`).
* `Papers.arxiv_2406_14190.tseitinConflict2_analysis`: Conflict 2 has 1UIP `e₆`, exact DIPs
  `{¬e₇, ¬e₁₂}` and `{e₁₀, ¬e₁₂}`, matches the TVD property theorem (Section 4.1) bypass and
  crossing-separator decomposition of `main.tex:928-938`, and entails the pre-DIP clause
  `e₃ ∨ e₄ ∨ ¬e₅ ∨ ¬e₆ ∨ y` and post-DIP clause `¬e₅ ∨ ¬y` (`main.tex:805-814`).
-/

public section

namespace Papers.arxiv_2406_14190

open Cslib Cslib.Logic.PL

private theorem list_disjoint_of_all_not_mem {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h : l₁.all (fun x => decide (x ∉ l₂)) = true) :
    l₁.Disjoint l₂ := fun _ hx1 hx2 =>
  (of_decide_eq_true (List.all_eq_true.mp h _ hx1)) hx2

private theorem parityOn_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (σ : ι → Bool) : parityOn ({a, b} : Finset ι) σ = (σ a ^^ σ b) := by
  rw [parityOn_insert (by simp [hab]), parityOn_singleton]

private theorem parityOn_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : ι → Bool) :
    parityOn ({a, b, c} : Finset ι) σ = (σ a ^^ σ b ^^ σ c) := by
  rw [parityOn_insert (by simp [hab, hac]), parityOn_pair hbc, Bool.xor_assoc]

private theorem parityOn_quad {ι : Type*} [DecidableEq ι] {a b c d : ι}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (σ : ι → Bool) :
    parityOn ({a, b, c, d} : Finset ι) σ = (σ a ^^ σ b ^^ σ c ^^ σ d) := by
  rw [parityOn_insert (by simp [h1, h2, h3]), parityOn_triple h4 h5 h6]
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ d <;> rfl

section GeneralTseitin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Tseitin unsatisfiability characterization** (`main.tex:722-723`): on a connected finite
multigraph, the CNF Tseitin formula is unsatisfiable if and only if the sum of all vertex charges
modulo 2 is odd (`parityOn Finset.univ χ = true`). Directly recalls
`Cslib.Logic.PL.CNF.satisfiable_tseitinFormula_iff`. -/
theorem tseitin_unsat_iff_odd_charge {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (χ : V → Bool) :
    ¬ (CNF.tseitinFormula ends χ).Satisfiable ↔ parityOn Finset.univ χ = true := by
  rw [CNF.satisfiable_tseitinFormula_iff hG]
  cases parityOn Finset.univ χ <;> decide

/-- **Odd-charge Tseitin formulas are unsatisfiable** (`main.tex:722-725`), recalling
`Cslib.Logic.PL.CNF.not_satisfiable_tseitinFormula`. -/
theorem tseitin_unsat_of_odd_charge {ends : E → Sym2 V} {χ : V → Bool}
    (h : parityOn Finset.univ χ = true) :
    ¬ (CNF.tseitinFormula ends χ).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula h

end GeneralTseitin

section Grid3x3Instance

/-- Edge endpoints of the `3 × 3`-grid graph of Figure 5
(`main.tex:727-773`), with vertices `0..8 = a..i` and edges `0..11 = e₁..e₁₂`. -/
@[expose, nolint defsWithUnderscore] def grid3x3Ends : Fin 12 → Sym2 (Fin 9)
  | 0  => s(0, 1)  -- e₁: a-b
  | 1  => s(1, 2)  -- e₂: b-c
  | 2  => s(0, 3)  -- e₃: a-d
  | 3  => s(1, 4)  -- e₄: b-e
  | 4  => s(2, 5)  -- e₅: c-f
  | 5  => s(3, 4)  -- e₆: d-e
  | 6  => s(4, 5)  -- e₇: e-f
  | 7  => s(3, 6)  -- e₈: d-g
  | 8  => s(4, 7)  -- e₉: e-h
  | 9  => s(5, 8)  -- e₁₀: f-i
  | 10 => s(6, 7)  -- e₁₁: g-h
  | 11 => s(7, 8)  -- e₁₂: h-i

/-- Vertex charge assignment of Figure 5: only vertex `a = 0` has
charge `1` (`true`), all other vertices have charge `0` (`false`). -/
@[expose, nolint defsWithUnderscore] def grid3x3Charge : Fin 9 → Bool
  | 0 => true
  | _ => false

/-- The `3 × 3`-grid Tseitin formula of Figure 5 is unsatisfiable
(`main.tex:724-725`). -/
theorem grid3x3_tseitin_unsat :
    ¬ (CNF.tseitinFormula grid3x3Ends grid3x3Charge).Satisfiable := by
  apply tseitin_unsat_of_odd_charge
  decide

/-- The parity constraints of Figure 5 (`main.tex:757-767`) match the
vertex incidence parities of `grid3x3Ends` and `grid3x3Charge`. -/
theorem grid3x3_parity_equations (σ : Fin 12 → Bool) :
    (∀ v : Fin 9, parityOn (Multigraph.incidence grid3x3Ends v) σ = grid3x3Charge v) ↔
      (σ 0 ^^ σ 2) = true ∧
      (σ 0 ^^ σ 1 ^^ σ 3) = false ∧
      (σ 1 ^^ σ 4) = false ∧
      (σ 2 ^^ σ 5 ^^ σ 7) = false ∧
      (σ 3 ^^ σ 5 ^^ σ 6 ^^ σ 8) = false ∧
      (σ 4 ^^ σ 6 ^^ σ 9) = false ∧
      (σ 7 ^^ σ 10) = false ∧
      (σ 8 ^^ σ 10 ^^ σ 11) = false ∧
      (σ 9 ^^ σ 11) = false := by
  have hinc : ∀ v : Fin 9, Multigraph.incidence grid3x3Ends v =
      match v with
      | 0 => {0, 2}
      | 1 => {0, 1, 3}
      | 2 => {1, 4}
      | 3 => {2, 5, 7}
      | 4 => {3, 5, 6, 8}
      | 5 => {4, 6, 9}
      | 6 => {7, 10}
      | 7 => {8, 10, 11}
      | 8 => {9, 11} := by
    intro v
    fin_cases v <;> decide
  have hpar : ∀ v : Fin 9, parityOn (Multigraph.incidence grid3x3Ends v) σ =
      match v with
      | 0 => σ 0 ^^ σ 2
      | 1 => σ 0 ^^ σ 1 ^^ σ 3
      | 2 => σ 1 ^^ σ 4
      | 3 => σ 2 ^^ σ 5 ^^ σ 7
      | 4 => σ 3 ^^ σ 5 ^^ σ 6 ^^ σ 8
      | 5 => σ 4 ^^ σ 6 ^^ σ 9
      | 6 => σ 7 ^^ σ 10
      | 7 => σ 8 ^^ σ 10 ^^ σ 11
      | 8 => σ 9 ^^ σ 11 := by
    intro v
    rw [hinc v]
    fin_cases v
    · exact parityOn_pair (by decide) σ
    · exact parityOn_triple (by decide) (by decide) (by decide) σ
    · exact parityOn_pair (by decide) σ
    · exact parityOn_triple (by decide) (by decide) (by decide) σ
    · exact parityOn_quad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) σ
    · exact parityOn_triple (by decide) (by decide) (by decide) σ
    · exact parityOn_pair (by decide) σ
    · exact parityOn_triple (by decide) (by decide) (by decide) σ
    · exact parityOn_pair (by decide) σ
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hpar 0, grid3x3Charge] using h 0
    · simpa [hpar 1, grid3x3Charge] using h 1
    · simpa [hpar 2, grid3x3Charge] using h 2
    · simpa [hpar 3, grid3x3Charge] using h 3
    · simpa [hpar 4, grid3x3Charge] using h 4
    · simpa [hpar 5, grid3x3Charge] using h 5
    · simpa [hpar 6, grid3x3Charge] using h 6
    · simpa [hpar 7, grid3x3Charge] using h 7
    · simpa [hpar 8, grid3x3Charge] using h 8
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ v
    rw [hpar v]
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8

/-! ### Conflict 1 (Decision Level 4, Figure 6(a), `main.tex:775-794`) -/

/-- Clauses from the `3 × 3`-grid Tseitin encoding (`e_i ↦ i` for `1 ≤ i ≤ 12`) active during
the first conflict at decision level 4 (`main.tex:775-784`). -/
@[expose, nolint defsWithUnderscore] def tseitinConflict1Formula : CNF ℕ :=
  [ [(4, true), (6, false), (7, false), (9, false)],   -- from e₄ ⊕ e₆ ⊕ e₇ ⊕ e₉ = 0
    [(5, false), (7, false), (10, false)],              -- from e₅ ⊕ e₇ ⊕ e₁₀ = 0
    [(9, true), (11, false), (12, true)],               -- from e₉ ⊕ e₁₁ ⊕ e₁₂ = 0
    [(10, true), (12, false)] ]                         -- from e₁₀ ⊕ e₁₂ = 0

private theorem mem_parityOnEq_of_parityOn_ne {ι : Type*} [DecidableEq ι]
    {B : Finset ι} {χ : Bool} (y : ι → Bool) (hy : parityOn B y ≠ χ) :
    Clause.exclude B y ∈ CNF.parityOnEq B χ := by
  let A : Finset ι := B.filter (fun i => y i = true)
  have hcongr : ∀ j ∈ B, decide (j ∈ A) = y j := by
    intro j hj
    simp [A, hj]
  have hpar : parityOn B (fun i => decide (i ∈ A)) ≠ χ := by
    rwa [parityOn_congr hcongr]
  have hA : A ∈ B.powerset.filter (fun A => parityOn B (fun i => decide (i ∈ A)) ≠ χ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hpar⟩
  have hcl : Clause.exclude B (fun i => decide (i ∈ A)) = Clause.exclude B y := by
    simp only [Clause.exclude, List.map_inj_left]
    intro i hi
    rw [Finset.mem_toList] at hi
    rw [hcongr i hi]
  rw [← hcl]
  exact List.mem_map_of_mem (Finset.mem_toList.mpr hA)

private theorem exclude_map_perm_of {B : Finset (Fin 12)} {y : Fin 12 → Bool} {c : Clause ℕ}
    (hc_nodup : c.Nodup)
    (hiff : ∀ l : Literal ℕ, (∃ i ∈ B, (i.1 + 1, !y i) = l) ↔ l ∈ c) :
    ((Clause.exclude B y).map fun l => (l.1.1 + 1, l.2)).Perm c := by
  refine (List.perm_ext_iff_of_nodup ?_ hc_nodup).mpr ?_
  · refine (B.nodup_toList.map ?_).map ?_
    · intro i j hij
      simpa using (Prod.mk.inj hij).1
    · intro l₁ l₂ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Fin.ext (by omega)) h2
  · intro l
    simp only [List.mem_map, Clause.mem_exclude]
    constructor
    · rintro ⟨⟨i, b⟩, ⟨hiB, hb⟩, rfl⟩
      dsimp only at hiB hb
      rw [hb]
      exact (hiff _).mp ⟨i, hiB, rfl⟩
    · intro hl
      obtain ⟨i, hiB, rfl⟩ := (hiff l).mpr hl
      exact ⟨(i, !y i), ⟨hiB, rfl⟩, rfl⟩

/-- Every clause of `tseitinConflict1Formula` is syntactically a clause of
`CNF.tseitinFormula grid3x3Ends grid3x3Charge` (coming from the four local vertex parity
constraints at vertices `4, 5, 7, 8`, i.e., `e, f, h, i` of Figure 5, up
to variable reindexing `i ↦ i.1 + 1` and literal ordering). -/
theorem grid3x3_conflict1_clauses_mem_tseitinFormula :
    ∀ c ∈ tseitinConflict1Formula,
      ∃ v ∈ ({4, 5, 7, 8} : Finset (Fin 9)),
        ∃ c' ∈ CNF.parityOnEq (Multigraph.incidence grid3x3Ends v) (grid3x3Charge v),
          c' ∈ CNF.tseitinFormula grid3x3Ends grid3x3Charge ∧
          (c'.map fun l => (l.1.1 + 1, l.2)).Perm c := by
  intro c hc
  simp only [tseitinConflict1Formula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨4, by decide, Clause.exclude (Multigraph.incidence grid3x3Ends 4)
      (fun i => decide (i = 5 ∨ i = 6 ∨ i = 8)), ?_, ?_, ?_⟩
    · apply mem_parityOnEq_of_parityOn_ne
      have hinc : Multigraph.incidence grid3x3Ends 4 = {3, 5, 6, 8} := by decide
      rw [hinc, parityOn_quad (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      decide
    · exact CNF.mem_tseitinFormula.mpr ⟨4, by
        apply mem_parityOnEq_of_parityOn_ne
        have hinc : Multigraph.incidence grid3x3Ends 4 = {3, 5, 6, 8} := by decide
        rw [hinc, parityOn_quad (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]
        decide⟩
    · apply exclude_map_perm_of (by decide)
      intro l
      have hinc : Multigraph.incidence grid3x3Ends 4 = {3, 5, 6, 8} := by decide
      rw [hinc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;> simp_all
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨5, by decide, by decide⟩
        · exact ⟨6, by decide, by decide⟩
        · exact ⟨8, by decide, by decide⟩
  · refine ⟨5, by decide, Clause.exclude (Multigraph.incidence grid3x3Ends 5)
      (fun i => decide (i = 4 ∨ i = 6 ∨ i = 9)), ?_, ?_, ?_⟩
    · apply mem_parityOnEq_of_parityOn_ne
      have hinc : Multigraph.incidence grid3x3Ends 5 = {4, 6, 9} := by decide
      rw [hinc, parityOn_triple (by decide) (by decide) (by decide)]
      decide
    · exact CNF.mem_tseitinFormula.mpr ⟨5, by
        apply mem_parityOnEq_of_parityOn_ne
        have hinc : Multigraph.incidence grid3x3Ends 5 = {4, 6, 9} := by decide
        rw [hinc, parityOn_triple (by decide) (by decide) (by decide)]
        decide⟩
    · apply exclude_map_perm_of (by decide)
      intro l
      have hinc : Multigraph.incidence grid3x3Ends 5 = {4, 6, 9} := by decide
      rw [hinc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;> simp_all
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact ⟨4, by decide, by decide⟩
        · exact ⟨6, by decide, by decide⟩
        · exact ⟨9, by decide, by decide⟩
  · refine ⟨7, by decide, Clause.exclude (Multigraph.incidence grid3x3Ends 7)
      (fun i => decide (i = 10)), ?_, ?_, ?_⟩
    · apply mem_parityOnEq_of_parityOn_ne
      have hinc : Multigraph.incidence grid3x3Ends 7 = {8, 10, 11} := by decide
      rw [hinc, parityOn_triple (by decide) (by decide) (by decide)]
      decide
    · exact CNF.mem_tseitinFormula.mpr ⟨7, by
        apply mem_parityOnEq_of_parityOn_ne
        have hinc : Multigraph.incidence grid3x3Ends 7 = {8, 10, 11} := by decide
        rw [hinc, parityOn_triple (by decide) (by decide) (by decide)]
        decide⟩
    · apply exclude_map_perm_of (by decide)
      intro l
      have hinc : Multigraph.incidence grid3x3Ends 7 = {8, 10, 11} := by decide
      rw [hinc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;> simp_all
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact ⟨8, by decide, by decide⟩
        · exact ⟨10, by decide, by decide⟩
        · exact ⟨11, by decide, by decide⟩
  · refine ⟨8, by decide, Clause.exclude (Multigraph.incidence grid3x3Ends 8)
      (fun i => decide (i = 11)), ?_, ?_, ?_⟩
    · apply mem_parityOnEq_of_parityOn_ne
      have hinc : Multigraph.incidence grid3x3Ends 8 = {9, 11} := by decide
      rw [hinc, parityOn_pair (by decide)]
      decide
    · exact CNF.mem_tseitinFormula.mpr ⟨8, by
        apply mem_parityOnEq_of_parityOn_ne
        have hinc : Multigraph.incidence grid3x3Ends 8 = {9, 11} := by decide
        rw [hinc, parityOn_pair (by decide)]
        decide⟩
    · apply exclude_map_perm_of (by decide)
      intro l
      have hinc : Multigraph.incidence grid3x3Ends 8 = {9, 11} := by decide
      rw [hinc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;> simp_all
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨9, by decide, by decide⟩
        · exact ⟨11, by decide, by decide⟩

/-- Every clause of `tseitinConflict1Formula` is semantically entailed by the four satisfiable
local vertex parity constraints of `grid3x3Ends` and `grid3x3Charge` at vertices `4, 5, 7, 8`
(`e, f, h, i` of Figure 5). -/
theorem grid3x3_conflict1_clauses_entailed (σ : ℕ → Bool)
    (hσ : ∀ v ∈ ({4, 5, 7, 8} : Finset (Fin 9)),
      (CNF.parityOnEq (Multigraph.incidence grid3x3Ends v) (grid3x3Charge v)).eval
        (fun i : Fin 12 => σ (i.1 + 1)) = true) :
    tseitinConflict1Formula.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨v, hv, c', hc', -, hperm⟩ := grid3x3_conflict1_clauses_mem_tseitinFormula c hc
  have hc'_eval : Clause.eval (fun i : Fin 12 => σ (i.1 + 1)) c' = true :=
    (CNF.eval_eq_true_iff _ _).mp (hσ v hv) c' hc'
  rw [Clause.eval_eq_true_iff] at hc'_eval ⊢
  obtain ⟨l, hl, hval⟩ := hc'_eval
  refine ⟨(l.1.1 + 1, l.2), hperm.mem_iff.mp (List.mem_map_of_mem hl), ?_⟩
  simpa [Literal.eval] using hval

/-- Non-vacuity witness: the four local vertex parity constraints assumed in
`grid3x3_conflict1_clauses_entailed` are simultaneously satisfiable. -/
example : ∃ σ : ℕ → Bool,
    ∀ v ∈ ({4, 5, 7, 8} : Finset (Fin 9)),
      (CNF.parityOnEq (Multigraph.incidence grid3x3Ends v) (grid3x3Charge v)).eval
        (fun i : Fin 12 => σ (i.1 + 1)) = true := by
  refine ⟨fun k => decide (k = 4 ∨ k = 6), fun v hv => ?_⟩
  rw [CNF.eval_parityOnEq_eq_true_iff]
  have hinc4 : Multigraph.incidence grid3x3Ends 4 = {3, 5, 6, 8} := by decide
  have hinc5 : Multigraph.incidence grid3x3Ends 5 = {4, 6, 9} := by decide
  have hinc7 : Multigraph.incidence grid3x3Ends 7 = {8, 10, 11} := by decide
  have hinc8 : Multigraph.incidence grid3x3Ends 8 = {9, 11} := by decide
  fin_cases hv
  · rw [hinc4, parityOn_quad (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    decide
  · rw [hinc5, parityOn_triple (by decide) (by decide) (by decide)]
    decide
  · rw [hinc7, parityOn_triple (by decide) (by decide) (by decide)]
    decide
  · rw [hinc8, parityOn_pair (by decide)]
    decide

/-- Conflict graph at the first conflict (decision level 4, Figure 6(a),
`main.tex:775-794`). -/
@[expose, nolint defsWithUnderscore] def tseitinConflict1 : ConflictGraph ℕ where
  formula := tseitinConflict1Formula
  prevLits := [(1, true), (3, false), (2, true), (4, false), (5, true), (6, true),
    (8, true), (11, true)]
  decisionLit := (7, true)
  propTrail :=
    [ ((9, false),  [(4, true), (6, false), (7, false), (9, false)]),
      ((10, false), [(5, false), (7, false), (10, false)]),
      ((12, true),  [(9, true), (11, false), (12, true)]) ]
  conflictClause := [(10, true), (12, false)]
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
  conflict_mem := by decide
  conflict_falsified := by decide

/-- Decidability of adjacency in `tseitinConflict1.digraph`. -/
@[nolint defsWithUnderscore]
local instance instDecidableRelTseitin1 :
    DecidableRel tseitinConflict1.digraph.Adj := fun u v => by
  unfold ConflictGraph.digraph
  rcases u with _ | l₁ <;> rcases v with _ | l₂ <;> infer_instance

/-- **Analysis of Conflict 1** (Figure 6(a), `main.tex:786-794`):
- `e₇` is the 1UIP;
- the exact DIPs are `{¬e₉, ¬e₁₀}` and `{e₁₂, ¬e₁₀}`;
- selecting `{¬e₉, ¬e₁₀}` with extension variable `x = 13` (`x ↔ ¬e₉ ∧ ¬e₁₀`), the pre-DIP
  clause `e₄ ∨ ¬e₅ ∨ ¬e₆ ∨ ¬e₇ ∨ x` and post-DIP clause `¬x ∨ ¬e₁₁` are both entailed by
  `tseitinConflict1.formula ++ extAndClauses 13 (9, false) (10, false)`. -/
theorem tseitinConflict1_analysis :
    tseitinConflict1.IsFirstUIP (7, true) ∧
    (∀ a b, tseitinConflict1.IsDIP a b ↔
      (a = (9, false) ∧ b = (10, false)) ∨ (a = (10, false) ∧ b = (9, false)) ∨
      (a = (12, true) ∧ b = (10, false)) ∨ (a = (10, false) ∧ b = (12, true))) ∧
    (∀ σ, (tseitinConflict1.formula ++ extAndClauses 13 (9, false) (10, false)).eval σ = true →
      Clause.eval σ [(4, true), (5, false), (6, false), (7, false), (13, true)] = true ∧
      Clause.eval σ [(13, false), (11, false)] = true) := by
  have hp1 : tseitinConflict1.digraph.IsDipath (some (7, true)) none
      [some (7, true), some (9, false), some (12, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp2 : tseitinConflict1.digraph.IsDipath (some (7, true)) none
      [some (7, true), some (10, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have h7_uip : tseitinConflict1.IsUIP (7, true) := tseitinConflict1.isUIP_decisionLit
  have honly7 : ∀ u, tseitinConflict1.IsUIP u → u = (7, true) := by
    intro u hu
    have h1 := hu.2 _ hp1
    have h2 := hu.2 _ hp2
    simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | h <;> simp_all
  have hcut : ∀ {S T : List (Option (Literal ℕ))},
      some (7, true) ∈ S → none ∉ S →
      (∀ u ∈ S, ∀ v ∈ (tseitinConflict1.currentLits.map some ++ [none]),
        tseitinConflict1.digraph.Adj u v → v ∉ T → v ∈ S) →
      ∀ p, tseitinConflict1.digraph.IsDipath (some (7, true)) none p → ∃ v ∈ p, v ∈ T := by
    intro S T hs hnone hstep p hp
    have hsep : tseitinConflict1.digraph.IsSeparator {some (7, true)} {none} {v | v ∈ T} := by
      refine Digraph.isSeparator_of_forall_adj (fun v => v ∈ S) ?_ ?_ ?_
      · intro u v huv hu hvT
        exact hstep u hu v (tseitinConflict1.digraph_adj_mem_target huv) huv hvT
      · intro a ha _; rw [Set.mem_singleton_iff.mp ha]; exact hs
      · intro b hb _; rw [Set.mem_singleton_iff.mp hb]; exact hnone
    exact hsep rfl rfl p hp
  have hdip9_10 : tseitinConflict1.IsDIP (9, false) (10, false) := by
    refine ⟨by decide, by decide, by decide,
      fun h => by have := honly7 _ h; simp at this,
      fun h => by have := honly7 _ h; simp at this, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut (S := [some (7, true)])
      (T := [some (9, false), some (10, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have hdip12_10 : tseitinConflict1.IsDIP (12, true) (10, false) := by
    refine ⟨by decide, by decide, by decide,
      fun h => by have := honly7 _ h; simp at this,
      fun h => by have := honly7 _ h; simp at this, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut (S := [some (7, true), some (9, false)])
      (T := [some (12, true), some (10, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  refine ⟨⟨h7_uip, fun u hu => by rw [honly7 u hu]⟩, fun a b => ?_, fun σ hσ => ?_⟩
  · constructor
    · rintro ⟨ha, hb, hab, hna, hnb, hdom⟩
      have h1 := hdom _ hp1
      have h2 := hdom _ hp2
      have ha7 : a ≠ (7, true) := fun h => hna (h ▸ h7_uip)
      have hb7 : b ≠ (7, true) := fun h => hnb (h ▸ h7_uip)
      simp only [List.mem_cons, Option.some.injEq, Option.some_ne_none, List.not_mem_nil, or_false,
        ha7, hb7, false_or] at h1 h2
      rcases h1 with (rfl | rfl) | (rfl | rfl) <;>
        rcases h2 with h | h <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hdip9_10
      · exact ⟨hdip9_10.2.1, hdip9_10.1, hdip9_10.2.2.1.symm, hdip9_10.2.2.2.2.1,
          hdip9_10.2.2.2.1, fun p hp => (hdip9_10.2.2.2.2.2 p hp).symm⟩
      · exact hdip12_10
      · exact ⟨hdip12_10.2.1, hdip12_10.1, hdip12_10.2.2.1.symm, hdip12_10.2.2.2.2.1,
          hdip12_10.2.2.2.1, fun p hp => (hdip12_10.2.2.2.2.2 p hp).symm⟩
  · -- Derive both pre-DIP and post-DIP clauses via our general `ConflictGraph` theorems!
    have hpre := tseitinConflict1.preDIPClause_entailed (f := (7, true)) (a := (9, false))
      (b := (10, false)) 13 h7_uip (by decide) (by decide) (by decide) (by decide)
      ⟨[some (9, false), some (12, true), none], ⟨by decide, rfl, rfl, by decide⟩, by decide⟩
      ⟨[some (10, false), none], ⟨by decide, rfl, rfl, by decide⟩, by decide⟩ hσ
    have hpost := tseitinConflict1.postDIPClause_entailed (a := (9, false)) (b := (10, false)) 13
      hdip9_10.2.2.2.2.2 hσ
    -- Check the exact clause literals match `e₄ ∨ ¬e₅ ∨ ¬e₆ ∨ ¬e₇ ∨ x` and `¬x ∨ ¬e₁₁`:
    have hpre_sub : ∀ l ∈ tseitinConflict1.preDIPClause (7, true) (9, false) (10, false) 13,
        l ∈ ([(4, true), (5, false), (6, false), (7, false), (13, true)] : Clause ℕ) := by
      intro l hl
      rw [ConflictGraph.mem_preDIPClause] at hl
      rcases hl with rfl | rfl | ⟨y, hy, rfl⟩
      · decide
      · decide
      · rw [ConflictGraph.mem_prePrevLits] at hy
        rcases hy with ⟨hy_prev, v, hv_pre, -, hant⟩
        simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hy_prev
        rcases hy_prev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · decide
        · decide
        · decide
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso
          rcases v with _ | lv
          · simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hmem⟩ := hant
            simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl
            · simp [Std.Sat.Literal.negate] at hmem
            · simp [Std.Sat.Literal.negate] at hmem
            · -- `v = some (12, true)` cannot reach `some (9, false)` or `some (10, false)`!
              rcases hv_pre.2 with ⟨p, hp, -⟩ | ⟨p, hp, -⟩
              · have hle := (tseitinConflict1.digraph_rank_le_of_isDipath hp).1
                dsimp only at hle
                have hlt : tseitinConflict1.rank (some (9, false)) <
                    tseitinConflict1.rank (some (12, true)) :=
                  tseitinConflict1.digraph_rank_lt (by decide)
                omega
              · rcases p with _ | ⟨x, _ | ⟨y, ys⟩⟩
                · simp [Digraph.IsDipath] at hp
                · obtain ⟨-, hh, hlast, -⟩ := hp
                  simp only [List.head?_cons, Option.some.injEq,
                    List.getLast?_singleton] at hh hlast
                  exact absurd (hh.symm.trans hlast) (by decide)
                · obtain ⟨-, hh, hlast, hc⟩ := hp
                  obtain rfl : x = some (12, true) := by simpa using hh
                  have hadj := (List.isChain_cons_cons.mp hc).1
                  rcases y with _ | ly
                  · cases ys with
                    | nil => simp at hlast
                    | cons z zs =>
                      have hadj2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
                      exact tseitinConflict1.not_digraph_adj_none z hadj2
                  · rw [ConflictGraph.digraph_adj_some_iff] at hadj
                    simp [tseitinConflict1, Std.Sat.Literal.negate] at hadj
    have hpost_sub : ∀ l ∈ tseitinConflict1.postDIPClause (9, false) (10, false) 13,
        l ∈ ([(13, false), (11, false)] : Clause ℕ) := by
      intro l hl
      rw [ConflictGraph.mem_postDIPClause] at hl
      rcases hl with rfl | ⟨y, hy, rfl⟩
      · decide
      · rw [ConflictGraph.mem_postPrevLits] at hy
        rcases hy with ⟨hy_prev, v, ⟨p, hp, hna, hnb⟩, -, hant⟩
        simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hy_prev
        rcases hy_prev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · exfalso
          rcases v with _ | lv
          · simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hmem⟩ := hant
            simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl
            · exact hna (List.mem_of_head? hp.2.1)
            · simp [Std.Sat.Literal.negate] at hmem
            · simp [Std.Sat.Literal.negate] at hmem
        · exfalso
          rcases v with _ | lv
          · simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hmem⟩ := hant
            simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl
            · simp [Std.Sat.Literal.negate] at hmem
            · exact hnb (List.mem_of_head? hp.2.1)
            · simp [Std.Sat.Literal.negate] at hmem
        · exfalso
          rcases v with _ | lv
          · simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hmem⟩ := hant
            simp only [tseitinConflict1, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl
            · exact hna (List.mem_of_head? hp.2.1)
            · simp [Std.Sat.Literal.negate] at hmem
            · simp [Std.Sat.Literal.negate] at hmem
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict1, Std.Sat.Literal.negate] at hant
        · decide
    constructor
    · rw [Clause.eval_eq_true_iff] at hpre ⊢
      obtain ⟨l, hlm, hlσ⟩ := hpre
      exact ⟨l, hpre_sub l hlm, hlσ⟩
    · rw [Clause.eval_eq_true_iff] at hpost ⊢
      obtain ⟨l, hlm, hlσ⟩ := hpost
      exact ⟨l, hpost_sub l hlm, hlσ⟩

/-! ### Conflict 2 (Level 3, Figure 6(b), `main.tex:800-814, 928-938`) -/

/-- Clauses active during Conflict 2 at decision level 3 (Tseitin clauses plus the pre- and
post-DIP clauses learned at Conflict 1 for `x = 13`, `main.tex:800-804`). -/
@[expose, nolint defsWithUnderscore] def tseitinConflict2Formula : CNF ℕ :=
  [ [(3, true), (6, false), (8, true)],                   -- from e₃ ⊕ e₆ ⊕ e₈ = 0
    [(8, false), (11, true)],                              -- from e₈ ⊕ e₁₁ = 0
    [(13, false), (11, false)],                            -- post-DIP clause from Conflict 1
    [(4, true), (5, false), (6, false), (7, false), (13, true)], -- pre-DIP clause from Conflict 1
    [(4, true), (6, false), (7, true), (9, true)],         -- from e₄ ⊕ e₆ ⊕ e₇ ⊕ e₉ = 0
    [(5, false), (7, true), (10, true)],                   -- from e₅ ⊕ e₇ ⊕ e₁₀ = 0
    [(9, false), (11, false), (12, false)],                -- from e₉ ⊕ e₁₁ ⊕ e₁₂ = 0
    [(10, false), (12, true)] ]                            -- from e₁₀ ⊕ e₁₂ = 0

/-- Conflict graph at the second conflict (decision level 3, Figure 6(b),
`main.tex:800-926`). -/
@[expose, nolint defsWithUnderscore] def tseitinConflict2 : ConflictGraph ℕ where
  formula := tseitinConflict2Formula
  prevLits := [(1, true), (3, false), (2, true), (4, false), (5, true)]
  decisionLit := (6, true)
  propTrail :=
    [ ((8, true),   [(3, true), (6, false), (8, true)]),
      ((11, true),  [(8, false), (11, true)]),
      ((13, false), [(13, false), (11, false)]),
      ((7, false),  [(4, true), (5, false), (6, false), (7, false), (13, true)]),
      ((9, true),   [(4, true), (6, false), (7, true), (9, true)]),
      ((10, true),  [(5, false), (7, true), (10, true)]),
      ((12, false), [(9, false), (11, false), (12, false)]) ]
  conflictClause := [(10, false), (12, true)]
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
  conflict_mem := by decide
  conflict_falsified := by decide

/-- Decidability of adjacency in `tseitinConflict2.digraph`. -/
@[nolint defsWithUnderscore]
local instance instDecidableRelTseitin2 :
    DecidableRel tseitinConflict2.digraph.Adj := fun u v => by
  unfold ConflictGraph.digraph
  rcases u with _ | l₁ <;> rcases v with _ | l₂ <;> infer_instance

/-- Path `πₐ = (e₆, e₈, e₁₁, ¬x, ¬e₇, e₁₀, ⊥)` of Figure 6(b)
(`main.tex:931-932`). -/
@[expose, nolint defsWithUnderscore] def tseitin2PathA : List (Option (Literal ℕ)) :=
  [some (6, true), some (8, true), some (11, true), some (13, false),
   some (7, false), some (10, true), none]

/-- Path `π_b = (e₆, e₉, ¬e₁₂, ⊥)` of Figure 6(b)
(`main.tex:933`). -/
@[expose, nolint defsWithUnderscore] def tseitin2PathB : List (Option (Literal ℕ)) :=
  [some (6, true), some (9, true), some (12, false), none]

/-- **Analysis of Conflict 2** (Figure 6(b), `main.tex:805-814, 928-938`):
- `e₆` is the 1UIP;
- `πₐ` and `π_b` are internally vertex-disjoint `e₆`–`⊥` dipaths;
- `e₆ → ¬e₇` bypasses `e₈, e₁₁, ¬x` (indices `1, 2, 3` on `πₐ`), `e₁₁ → ¬e₁₂` is a crossing
  separator eliminating `(¬e₇, e₉)` and `(e₁₀, e₉)`, and `¬e₇ → e₉` is a vacuous crossing
  separator for already-bypassed indices `1, 2, 3` with `¬e₁₂`;
- the exact DIPs are `{¬e₇, ¬e₁₂}` and `{e₁₀, ¬e₁₂}`;
- selecting `{¬e₇, ¬e₁₂}` with extension variable `y = 14` (`y ↔ ¬e₇ ∧ ¬e₁₂`), the pre-DIP clause
  `e₃ ∨ e₄ ∨ ¬e₅ ∨ ¬e₆ ∨ y` and post-DIP clause `¬e₅ ∨ ¬y` are both entailed by
  `tseitinConflict2.formula ++ extAndClauses 14 (7, false) (12, false)`. -/
theorem tseitinConflict2_analysis :
    tseitinConflict2.IsFirstUIP (6, true) ∧
    tseitinConflict2.digraph.IsDipath (some (6, true)) none tseitin2PathA ∧
    tseitinConflict2.digraph.IsDipath (some (6, true)) none tseitin2PathB ∧
    PathsVertexDisjoint tseitin2PathA tseitin2PathB ∧
    (∀ i ∈ ([1, 2, 3] : List ℕ),
      IsBypassed tseitinConflict2.digraph tseitin2PathA tseitin2PathB i) ∧
    HasCrossingSeparator tseitinConflict2.digraph tseitin2PathA tseitin2PathB 4 1 ∧
    HasCrossingSeparator tseitinConflict2.digraph tseitin2PathA tseitin2PathB 5 1 ∧
    (tseitinConflict2.digraph.Adj (some (7, false)) (some (9, true)) ∧
      ∀ (i j : ℕ), 0 < i → i + 1 < tseitin2PathA.length →
        0 < j → j + 1 < tseitin2PathB.length → ¬ (4 < i ∧ j < 1)) ∧
    (∀ a b, tseitinConflict2.IsDIP a b ↔
      (a = (7, false) ∧ b = (12, false)) ∨ (a = (12, false) ∧ b = (7, false)) ∨
      (a = (10, true) ∧ b = (12, false)) ∨ (a = (12, false) ∧ b = (10, true))) ∧
    (∀ σ, (tseitinConflict2.formula ++ extAndClauses 14 (7, false) (12, false)).eval σ = true →
      Clause.eval σ [(3, true), (4, true), (5, false), (6, false), (14, true)] = true ∧
      Clause.eval σ [(5, false), (14, false)] = true) := by
  have hπₐ : tseitinConflict2.digraph.IsDipath (some (6, true)) none tseitin2PathA :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hπ_b : tseitinConflict2.digraph.IsDipath (some (6, true)) none tseitin2PathB :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hdisj : PathsVertexDisjoint tseitin2PathA tseitin2PathB :=
    list_disjoint_of_all_not_mem (by decide)
  have h6_uip : tseitinConflict2.IsUIP (6, true) := tseitinConflict2.isUIP_decisionLit
  have honly6 : ∀ u, tseitinConflict2.IsUIP u → u = (6, true) := by
    intro u hu
    have h1 := hu.2 _ hπₐ
    have h2 := hu.2 _ hπ_b
    simp only [tseitin2PathA, tseitin2PathB, List.mem_cons, Option.some.injEq,
      List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all
  have hbyp : ∀ i ∈ ([1, 2, 3] : List ℕ),
      IsBypassed tseitinConflict2.digraph tseitin2PathA tseitin2PathB i := by
    intro i hi
    refine ⟨0, 4, by decide, by decide, ?_, ?_, [some (6, true), some (7, false)],
      ⟨by decide, rfl, rfl, by decide⟩, pathAvoids_pair _ _ _ _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
  have hcross_4_1 :
      HasCrossingSeparator tseitinConflict2.digraph tseitin2PathA tseitin2PathB 4 1 := by
    left
    refine ⟨2, 2, by decide, by decide, by decide, by decide,
      [some (11, true), some (12, false)], ⟨by decide, rfl, rfl, by decide⟩,
      pathAvoids_pair _ _ _ _⟩
  have hcross_5_1 :
      HasCrossingSeparator tseitinConflict2.digraph tseitin2PathA tseitin2PathB 5 1 := by
    left
    refine ⟨2, 2, by decide, by decide, by decide, by decide,
      [some (11, true), some (12, false)], ⟨by decide, rfl, rfl, by decide⟩,
      pathAvoids_pair _ _ _ _⟩
  have hcut2 : ∀ {S T : List (Option (Literal ℕ))},
      some (6, true) ∈ S → none ∉ S →
      (∀ u ∈ S, ∀ v ∈ (tseitinConflict2.currentLits.map some ++ [none]),
        tseitinConflict2.digraph.Adj u v → v ∉ T → v ∈ S) →
      ∀ p, tseitinConflict2.digraph.IsDipath (some (6, true)) none p → ∃ v ∈ p, v ∈ T := by
    intro S T hs hnone hstep p hp
    have hsep : tseitinConflict2.digraph.IsSeparator {some (6, true)} {none} {v | v ∈ T} := by
      refine Digraph.isSeparator_of_forall_adj (fun v => v ∈ S) ?_ ?_ ?_
      · intro u v huv hu hvT
        exact hstep u hu v (tseitinConflict2.digraph_adj_mem_target huv) huv hvT
      · intro a ha _; rw [Set.mem_singleton_iff.mp ha]; exact hs
      · intro b hb _; rw [Set.mem_singleton_iff.mp hb]; exact hnone
    exact hsep rfl rfl p hp
  have hdip7_12 : tseitinConflict2.IsDIP (7, false) (12, false) := by
    refine ⟨by decide, by decide, by decide,
      fun h => by have := honly6 _ h; simp at this,
      fun h => by have := honly6 _ h; simp at this, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut2
      (S := [some (6, true), some (8, true), some (11, true), some (13, false), some (9, true)])
      (T := [some (7, false), some (12, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have hdip10_12 : tseitinConflict2.IsDIP (10, true) (12, false) := by
    refine ⟨by decide, by decide, by decide,
      fun h => by have := honly6 _ h; simp at this,
      fun h => by have := honly6 _ h; simp at this, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvT⟩ := hcut2
      (S := [some (6, true), some (8, true), some (11, true), some (13, false),
        some (7, false), some (9, true)])
      (T := [some (10, true), some (12, false)]) (by decide) (by decide) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT
    rcases hvT with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp
  have hp_byp : tseitinConflict2.digraph.IsDipath (some (6, true)) none
      [some (6, true), some (7, false), some (10, true), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hp_cross : tseitinConflict2.digraph.IsDipath (some (6, true)) none
      [some (6, true), some (8, true), some (11, true), some (12, false), none] :=
    ⟨by decide, rfl, rfl, by decide⟩
  refine ⟨⟨h6_uip, fun u hu => by rw [honly6 u hu]⟩, hπₐ, hπ_b, hdisj, hbyp,
    hcross_4_1, hcross_5_1, ⟨by decide, fun _ _ _ _ hj0 _ h => by omega⟩, fun a b => ?_,
    fun σ hσ => ?_⟩
  · constructor
    · rintro ⟨ha, hb, hab, hna, hnb, hdom⟩
      have ha6 : a ≠ (6, true) := fun h => hna (h ▸ h6_uip)
      have hb6 : b ≠ (6, true) := fun h => hnb (h ▸ h6_uip)
      have h1 := hdom _ hp_byp
      have h2 := hdom _ hπ_b
      have h3 := hdom _ hp_cross
      simp only [tseitin2PathB, List.mem_cons, Option.some.injEq, Option.some_ne_none,
        List.not_mem_nil, or_false, ha6, hb6, false_or] at h1 h2 h3
      clear ha hb hna hnb hdom ha6 hb6 hπₐ hπ_b hdisj h6_uip honly6 hbyp hcross_4_1 hcross_5_1
        hcut2 hdip7_12 hdip10_12 hp_byp hp_cross
      rcases h1 with (rfl | rfl) | (rfl | rfl)
      · rcases h2 with (h | h) | (rfl | rfl)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp at h3
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with (h | h) | (rfl | rfl)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp at h3
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases h2 with (rfl | rfl) | (h | h)
        · simp at h3
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rcases h2 with (rfl | rfl) | (h | h)
        · simp at h3
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hdip7_12
      · exact ⟨hdip7_12.2.1, hdip7_12.1, hdip7_12.2.2.1.symm, hdip7_12.2.2.2.2.1,
          hdip7_12.2.2.2.1, fun p hp => (hdip7_12.2.2.2.2.2 p hp).symm⟩
      · exact hdip10_12
      · exact ⟨hdip10_12.2.1, hdip10_12.1, hdip10_12.2.2.1.symm, hdip10_12.2.2.2.2.1,
          hdip10_12.2.2.2.1, fun p hp => (hdip10_12.2.2.2.2.2 p hp).symm⟩
  · -- Verify pre-DIP and post-DIP clauses via our general `ConflictGraph` entailment theorems!
    have hpre := tseitinConflict2.preDIPClause_entailed (f := (6, true)) (a := (7, false))
      (b := (12, false)) 14 h6_uip (by decide) (by decide) (by decide) (by decide)
      ⟨[some (7, false), some (10, true), none], ⟨by decide, rfl, rfl, by decide⟩, by decide⟩
      ⟨[some (12, false), none], ⟨by decide, rfl, rfl, by decide⟩, by decide⟩ hσ
    have hpost := tseitinConflict2.postDIPClause_entailed (a := (7, false)) (b := (12, false)) 14
      hdip7_12.2.2.2.2.2 hσ
    have hpre_sub : ∀ l ∈ tseitinConflict2.preDIPClause (6, true) (7, false) (12, false) 14,
        l ∈ ([(3, true), (4, true), (5, false), (6, false), (14, true)] : Clause ℕ) := by
      intro l hl
      rw [ConflictGraph.mem_preDIPClause] at hl
      rcases hl with rfl | rfl | ⟨y, hy, rfl⟩
      · decide
      · decide
      · rw [ConflictGraph.mem_prePrevLits] at hy
        rcases hy with ⟨hy_prev, v, -, -, hant⟩
        simp only [tseitinConflict2, List.mem_cons, List.not_mem_nil, or_false] at hy_prev
        rcases hy_prev with rfl | rfl | rfl | rfl | rfl
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
        · decide
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
        · decide
        · decide
    have hpost_sub : ∀ l ∈ tseitinConflict2.postDIPClause (7, false) (12, false) 14,
        l ∈ ([(5, false), (14, false)] : Clause ℕ) := by
      intro l hl
      rw [ConflictGraph.mem_postDIPClause] at hl
      rcases hl with rfl | ⟨y, hy, rfl⟩
      · decide
      · rw [ConflictGraph.mem_postPrevLits] at hy
        rcases hy with ⟨hy_prev, v, ⟨p, hp, hna, hnb⟩, -, hant⟩
        simp only [tseitinConflict2, List.mem_cons, List.not_mem_nil, or_false] at hy_prev
        rcases hy_prev with rfl | rfl | rfl | rfl | rfl
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
        · -- `¬e₃` only enters `e₈`; any path from `e₈` to `⊥` hits `¬e₇` or `¬e₁₂`!
          exfalso
          rcases v with _ | lv
          · simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hm⟩ := hant
            simp only [tseitinConflict2, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hp' : tseitinConflict2.digraph.IsDipath (some (6, true)) none
                  (some (6, true) :: p) :=
                tseitinConflict2.isDipath_cons_of_adj (by decide) hp
              rcases hdip7_12.2.2.2.2.2 _ hp' with h7 | h12
              · simp only [List.mem_cons] at h7
                exact h7.elim (by decide) hna
              · simp only [List.mem_cons] at h12
                exact h12.elim (by decide) hnb
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
        · exfalso; rcases v with _ | lv <;>
            simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
        · -- `¬e₄` only enters `¬e₇` or `e₉`; neither can reach `⊥` avoiding `{¬e₇, ¬e₁₂}`!
          exfalso
          rcases v with _ | lv
          · simp [tseitinConflict2, Std.Sat.Literal.negate] at hant
          · obtain ⟨q, hq_mem, rfl, hm⟩ := hant
            simp only [tseitinConflict2, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
            rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
            · exact hna (List.mem_of_head? hp.2.1)
            · have hp' : tseitinConflict2.digraph.IsDipath (some (6, true)) none
                  (some (6, true) :: p) :=
                tseitinConflict2.isDipath_cons_of_adj (by decide) hp
              rcases hdip7_12.2.2.2.2.2 _ hp' with h7 | h12
              · simp only [List.mem_cons] at h7
                exact h7.elim (by decide) hna
              · simp only [List.mem_cons] at h12
                exact h12.elim (by decide) hnb
            · simp [Std.Sat.Literal.negate] at hm
            · simp [Std.Sat.Literal.negate] at hm
        · decide
    constructor
    · rw [Clause.eval_eq_true_iff] at hpre ⊢
      obtain ⟨l, hlm, hlσ⟩ := hpre
      exact ⟨l, hpre_sub l hlm, hlσ⟩
    · rw [Clause.eval_eq_true_iff] at hpost ⊢
      obtain ⟨l, hlm, hlσ⟩ := hpost
      exact ⟨l, hpost_sub l hlm, hlσ⟩

end Grid3x3Instance

end Papers.arxiv_2406_14190
