module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2403_02198.ThreeSatThreePrep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Dimensional Matching NP-Hardness

Formalizes NP-hardness of unary-coordinate **3-Dimensional Matching** (`ThreeDM`) via a
polynomial-time reduction from `ThreeSatThreeReg` using the Garey–Johnson 6-tip variable gadget.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. 3-Dimensional Matching (`ThreeDM`) -/

/-- A 3-Dimensional Matching instance on `W = X = Y = {0, …, numElts - 1}`. -/
@[ext]
structure ThreeDMInstance where
  /-- Common cardinality `q ≥ 1` of `W, X, Y`. -/
  numElts : ℕ
  /-- List of triples `(w, x, y) ∈ [0, q)³`. -/
  triples : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Unary-coordinate encoding of `ThreeDMInstance`. -/
enc_structure encThreeDM : ThreeDMInstance where
  numElts : encUnary, triples : (encList (encPair encUnary (encPair encUnary encUnary)))

namespace ThreeDMInstance

/-- Well-formedness: `1 ≤ q`, all triple coordinates `< q`, and every `i < q` occurs at least once
in each of the three coordinates `W, X, Y`. -/
@[expose] def IsValid (I : ThreeDMInstance) : Prop :=
  1 ≤ I.numElts ∧
  (∀ t ∈ I.triples, t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts) ∧
  (∀ i < I.numElts,
    1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
    1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
    1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length)

/-- Existence of an exact 3-dimensional matching of indices into `I.triples`. -/
@[expose] def HasMatching (I : ThreeDMInstance) : Prop :=
  ∃ S : Finset (Fin I.triples.length),
    (∀ i < I.numElts, (S.filter fun r => I.triples[r].1 = i).card = 1) ∧
    (∀ i < I.numElts, (S.filter fun r => I.triples[r].2.1 = i).card = 1) ∧
    (∀ i < I.numElts, (S.filter fun r => I.triples[r].2.2 = i).card = 1)

end ThreeDMInstance

/-- **3-Dimensional Matching** (`ThreeDM`). -/
@[expose] def ThreeDM : Set ThreeDMInstance :=
  {I | I.IsValid ∧ I.HasMatching}

theorem ThreeDM_eq : ThreeDM = {I | I.IsValid ∧ I.HasMatching} := rfl

/-! ### 2. Polynomial-Time Reduction `ThreeSatThreeReg → ThreeDM` -/

/-- Number of occurrences of variable `v` in clauses `0, …, j - 1` of `φ`. -/
@[expose] def occBeforeClause (φ : CNF ℕ) (v j : ℕ) : ℕ :=
  ((φ.take j).flatten.filter fun l => decide (l.1 = v)).length

/-- Garey–Johnson 6-tip reduction from `ThreeSatThreeReg` to `ThreeDM`.
On a valid `Φ` with `n` variables and `m` clauses (so `3n = ∑ |c_j| ≥ 2m`, hence `3n ≥ m`):
- `q = 6n` elements in each of `W, X, Y`:
  - `W`: 6 tips `6v + s` (`s ∈ {0..5}`) per variable `v < n`.
  - `X` and `Y`: `3n` variable cores `3v + k` (`k ∈ {0,1,2}`), `m` clause nodes `3n + j`,
    and `3n - m` garbage nodes `3n + m + g`.
- Variable triples:
  - even (`v = false`, covers even tips `6v + 2k`): `(6v + 2k, 3v + k, 3v + k)`
  - odd (`v = true`, covers odd tips `6v + 2k + 1`): `(6v + 2k + 1, 3v + (k + 1) % 3, 3v + k)`
- Clause triples: for clause `j` and literal `(v, pol)` with occurrence rank `r = occBeforeClause`:
  - `pol = true`: `(6v + 2r, 3n + j, 3n + j)` (free iff `v = true`)
  - `pol = false`: `(6v + 2r + 1, 3n + j, 3n + j)` (free iff `v = false`)
- Garbage triples: `(w, 3n + m + g, 3n + m + g)` for all `w < 6n`, `g < 3n - m`. -/
@[expose] def cnf3RegToThreeDM (Φ : CNF3Reg) : ThreeDMInstance :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let q := 6 * n
  let varTriples : List (ℕ × ℕ × ℕ) :=
    (List.range n).flatMap fun v =>
      [ (6 * v, 3 * v, 3 * v),
        (6 * v + 2, 3 * v + 1, 3 * v + 1),
        (6 * v + 4, 3 * v + 2, 3 * v + 2),
        (6 * v + 1, 3 * v + 1, 3 * v),
        (6 * v + 3, 3 * v + 2, 3 * v + 1),
        (6 * v + 5, 3 * v, 3 * v + 2) ]
  let clauseTriples : List (ℕ × ℕ × ℕ) :=
    (List.range m).flatMap fun j =>
      let c := Φ.clauses.getD j []
      c.map fun l =>
        let r := occBeforeClause Φ.clauses l.1 j
        let tip := if l.2 then 6 * l.1 + 2 * r else 6 * l.1 + 2 * r + 1
        (tip, 3 * n + j, 3 * n + j)
  let garbTriples : List (ℕ × ℕ × ℕ) :=
    (List.range (3 * n - m)).flatMap fun g =>
      (List.range q).map fun w => (w, 3 * n + m + g, 3 * n + m + g)
  ⟨q, varTriples ++ clauseTriples ++ garbTriples⟩

/-- Total polynomial-time reduction `ThreeSatThreeReg → ThreeDM` (invalid instances map to a fixed
valid no-instance). -/
@[expose] def cnf3RegToThreeDMTotal (Φ : CNF3Reg) : ThreeDMInstance :=
  if Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
     !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
       (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
     !((List.range Φ.numVars).all fun v =>
       decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
         1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
     !(Φ.clauses.all fun c =>
       (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) then
    ⟨2, [(0, 0, 0), (0, 1, 1), (1, 0, 1)]⟩
  else
    cnf3RegToThreeDM Φ

private lemma cnf3Reg_varCount_eq_three {Φ : CNF3Reg} (hΦ : Φ.IsValid) {v : ℕ}
    (hv : v < Φ.numVars) :
    (Φ.clauses.flatten.filter fun l => decide (l.1 = v)).length = 3 := by
  have hreg := hΦ.2.2.2 v hv
  have hsplit : ∀ L : List (Literal ℕ),
      (L.filter fun l => decide (l.1 = v)).length =
        (L.filter fun l => l == (v, true)).length +
        (L.filter fun l => l == (v, false)).length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      rcases a with ⟨w, b⟩
      cases b <;> by_cases h : w = v <;> simp [h, ih] <;> omega
  have h := hsplit Φ.clauses.flatten
  dsimp only [CNF3Reg.posCount_eq, CNF3Reg.negCount_eq] at hreg
  omega

private lemma cnf3Reg_two_mul_m_le_three_mul_n {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    2 * Φ.clauses.length ≤ 3 * Φ.numVars := by
  have hsum_var :
      (∑ v ∈ Finset.range Φ.numVars,
        (Φ.clauses.flatten.filter fun l => decide (l.1 = v)).length) =
      Φ.clauses.flatten.length := by
    suffices ∀ L : List (Literal ℕ), (∀ l ∈ L, l.1 < Φ.numVars) →
        (∑ v ∈ Finset.range Φ.numVars, (L.filter fun l => decide (l.1 = v)).length) = L.length by
      refine this Φ.clauses.flatten fun l hl => ?_
      obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
      exact (hΦ.2.2.1 c hc).2.2 l hlc
    intro L hall
    induction L with
    | nil => simp
    | cons a as ih =>
      have ha : a.1 < Φ.numVars := hall a List.mem_cons_self
      have has : ∀ l ∈ as, l.1 < Φ.numVars := fun l hl => hall l (List.mem_cons_of_mem _ hl)
      simp only [List.filter_cons, List.length_cons]
      rw [← ih has]
      have hstep : ∀ v ∈ Finset.range Φ.numVars,
          (if decide (a.1 = v) = true then a :: as.filter (fun l => decide (l.1 = v))
            else as.filter (fun l => decide (l.1 = v))).length =
          (as.filter fun l => decide (l.1 = v)).length + if v = a.1 then 1 else 0 := by
        intro v _
        by_cases hv : v = a.1
        · subst hv; simp
        · have : a.1 ≠ v := Ne.symm hv; simp [hv, this]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_range, ha]
  have h3n : Φ.clauses.flatten.length = 3 * Φ.numVars := by
    rw [← hsum_var]
    calc ∑ v ∈ Finset.range Φ.numVars,
          (Φ.clauses.flatten.filter fun l => decide (l.1 = v)).length
        = ∑ _v ∈ Finset.range Φ.numVars, 3 :=
          Finset.sum_congr rfl fun v hv => cnf3Reg_varCount_eq_three hΦ (Finset.mem_range.mp hv)
      _ = 3 * Φ.numVars := by simp [Nat.mul_comm]
  have h2m : 2 * Φ.clauses.length ≤ Φ.clauses.flatten.length := by
    rw [List.length_flatten]
    suffices ∀ cs : List (Clause ℕ), (∀ c ∈ cs, 2 ≤ c.length) →
        2 * cs.length ≤ (cs.map List.length).sum by
      exact this Φ.clauses fun c hc => by rcases (hΦ.2.2.1 c hc).1 with h | h <;> omega
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h1 := hcs c List.mem_cons_self
      have h2 := ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      simp; omega
  omega

private lemma occBeforeClause_lt_three {Φ : CNF3Reg} (hΦ : Φ.IsValid) {j : ℕ}
    (hj : j < Φ.clauses.length) {l : Literal ℕ} (hl : l ∈ Φ.clauses[j]) :
    occBeforeClause Φ.clauses l.1 j < 3 := by
  have hv : l.1 < Φ.numVars := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
  have htot := cnf3Reg_varCount_eq_three hΦ hv
  have hsplit : Φ.clauses = Φ.clauses.take j ++ Φ.clauses[j] :: Φ.clauses.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j Φ.clauses, List.drop_eq_getElem_cons hj]
  have hcnt :
      (Φ.clauses.flatten.filter fun x => decide (x.1 = l.1)).length =
        occBeforeClause Φ.clauses l.1 j +
        (Φ.clauses[j].filter fun x => decide (x.1 = l.1)).length +
        ((Φ.clauses.drop (j + 1)).flatten.filter fun x => decide (x.1 = l.1)).length := by
    unfold occBeforeClause
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, List.filter_append, List.filter_append,
      List.length_append, List.length_append, Nat.add_assoc]
  have hpos : 1 ≤ (Φ.clauses[j].filter fun x => decide (x.1 = l.1)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl, by simp⟩)
  omega

private lemma cnf3RegToThreeDM_isValid {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (cnf3RegToThreeDM Φ).IsValid := by
  have hn1 : 1 ≤ Φ.numVars := hΦ.2.1
  have hm3n : Φ.clauses.length ≤ 3 * Φ.numVars := by
    have := cnf3Reg_two_mul_m_le_three_mul_n hΦ; omega
  refine ⟨by simp [cnf3RegToThreeDM]; omega, ?_, ?_⟩
  · intro t ht
    simp only [cnf3RegToThreeDM, List.mem_append] at ht ⊢
    rcases ht with (hv | hcl) | hg
    · simp only [List.mem_flatMap, List.mem_range] at hv
      rcases hv with ⟨v, hv, ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcl
      rcases hcl with ⟨j, hj, l, hl, rfl⟩
      rw [List.getD_eq_getElem _ _ hj] at hl
      have hv := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
      have hr := occBeforeClause_lt_three hΦ hj hl
      cases l.2 <;> simp <;> omega
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
      rcases hg with ⟨g, hg, w, hw, rfl⟩
      simp; omega
  · intro i hi
    simp only [cnf3RegToThreeDM] at hi ⊢
    refine ⟨?_, ?_, ?_⟩
    · -- i occurs in W (from varTriples)
      have hv : i / 6 < Φ.numVars := by omega
      have hmem : ∃ t ∈ (cnf3RegToThreeDM Φ).triples, t.1 = i := by
        have hmod : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by
          omega
        rcases hmod with h | h | h | h | h | h
        · refine ⟨(6 * (i / 6), 3 * (i / 6), 3 * (i / 6)), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
        · refine ⟨(6 * (i / 6) + 1, 3 * (i / 6) + 1, 3 * (i / 6)), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
        · refine ⟨(6 * (i / 6) + 2, 3 * (i / 6) + 1, 3 * (i / 6) + 1), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
        · refine ⟨(6 * (i / 6) + 3, 3 * (i / 6) + 2, 3 * (i / 6) + 1), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
        · refine ⟨(6 * (i / 6) + 4, 3 * (i / 6) + 2, 3 * (i / 6) + 2), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
        · refine ⟨(6 * (i / 6) + 5, 3 * (i / 6), 3 * (i / 6) + 2), ?_, by omega⟩
          apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i / 6, List.mem_range.mpr hv, by simp⟩
      obtain ⟨t, ht, hti⟩ := hmem
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hti⟩)
    · -- i occurs in X
      have hmem : ∃ t ∈ (cnf3RegToThreeDM Φ).triples, t.2.1 = i := by
        by_cases h1 : i < 3 * Φ.numVars
        · have hv : i / 3 < Φ.numVars := by omega
          have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
          rcases hmod with h | h | h
          · refine ⟨(6 * (i / 3), 3 * (i / 3), 3 * (i / 3)), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
          · refine ⟨(6 * (i / 3) + 2, 3 * (i / 3) + 1, 3 * (i / 3) + 1), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
          · refine ⟨(6 * (i / 3) + 4, 3 * (i / 3) + 2, 3 * (i / 3) + 2), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
        · by_cases h2 : i < 3 * Φ.numVars + Φ.clauses.length
          · set j := i - 3 * Φ.numVars
            have hj : j < Φ.clauses.length := by omega
            have hcne : Φ.clauses[j] ≠ [] := by
              intro hemp
              have hlen := (hΦ.2.2.1 _ (List.getElem_mem hj)).1
              simp [hemp] at hlen
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hcne
            let r := occBeforeClause Φ.clauses l.1 j
            let tip := if l.2 then 6 * l.1 + 2 * r else 6 * l.1 + 2 * r + 1
            refine ⟨(tip, 3 * Φ.numVars + j, 3 * Φ.numVars + j), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
            rw [List.getD_eq_getElem _ _ hj]
            exact List.mem_map.mpr ⟨l, hl, rfl⟩
          · set g := i - (3 * Φ.numVars + Φ.clauses.length)
            have hg : g < 3 * Φ.numVars - Φ.clauses.length := by omega
            refine ⟨(0, 3 * Φ.numVars + Φ.clauses.length + g,
              3 * Φ.numVars + Φ.clauses.length + g), ?_, by simp; omega⟩
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
            exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      obtain ⟨t, ht, hti⟩ := hmem
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hti⟩)
    · -- i occurs in Y
      have hmem : ∃ t ∈ (cnf3RegToThreeDM Φ).triples, t.2.2 = i := by
        by_cases h1 : i < 3 * Φ.numVars
        · have hv : i / 3 < Φ.numVars := by omega
          have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
          rcases hmod with h | h | h
          · refine ⟨(6 * (i / 3), 3 * (i / 3), 3 * (i / 3)), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
          · refine ⟨(6 * (i / 3) + 2, 3 * (i / 3) + 1, 3 * (i / 3) + 1), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
          · refine ⟨(6 * (i / 3) + 4, 3 * (i / 3) + 2, 3 * (i / 3) + 2), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨i / 3, List.mem_range.mpr hv, by simp⟩
        · by_cases h2 : i < 3 * Φ.numVars + Φ.clauses.length
          · set j := i - 3 * Φ.numVars
            have hj : j < Φ.clauses.length := by omega
            have hcne : Φ.clauses[j] ≠ [] := by
              intro hemp
              have hlen := (hΦ.2.2.1 _ (List.getElem_mem hj)).1
              simp [hemp] at hlen
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hcne
            let r := occBeforeClause Φ.clauses l.1 j
            let tip := if l.2 then 6 * l.1 + 2 * r else 6 * l.1 + 2 * r + 1
            refine ⟨(tip, 3 * Φ.numVars + j, 3 * Φ.numVars + j), ?_, by simp; omega⟩
            apply List.mem_append_left; apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
            rw [List.getD_eq_getElem _ _ hj]
            exact List.mem_map.mpr ⟨l, hl, rfl⟩
          · set g := i - (3 * Φ.numVars + Φ.clauses.length)
            have hg : g < 3 * Φ.numVars - Φ.clauses.length := by omega
            refine ⟨(0, 3 * Φ.numVars + Φ.clauses.length + g,
              3 * Φ.numVars + Φ.clauses.length + g), ?_, by simp; omega⟩
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
            exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      obtain ⟨t, ht, hti⟩ := hmem
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hti⟩)

private lemma occBeforeClause_inj {Φ : CNF3Reg} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < Φ.clauses.length) (hj₂ : j₂ < Φ.clauses.length)
    {l₁ l₂ : Literal ℕ} (hl₁ : l₁ ∈ Φ.clauses[j₁]) (hl₂ : l₂ ∈ Φ.clauses[j₂])
    (hvar : l₁.1 = l₂.1)
    (heq : occBeforeClause Φ.clauses l₁.1 j₁ = occBeforeClause Φ.clauses l₂.1 j₂) :
    j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂ l₁ l₂
  · exact this hj₂ hj₁ hl₂ hl₁ hvar.symm heq.symm (Ne.symm hne) (by omega)
  have htake : Φ.clauses.take j₂ =
      Φ.clauses.take j₁ ++ Φ.clauses[j₁] :: (Φ.clauses.drop (j₁ + 1)).take (j₂ - j₁ - 1) := by
    have h1 : Φ.clauses.take j₂ = (Φ.clauses.take j₂).take j₁ ++ (Φ.clauses.take j₂).drop j₁ :=
      (List.take_append_drop j₁ _).symm
    rw [List.take_take, Nat.min_eq_left hlt.le] at h1
    have h2 : (Φ.clauses.take j₂).drop j₁ =
        Φ.clauses[j₁] :: (Φ.clauses.drop (j₁ + 1)).take (j₂ - j₁ - 1) := by
      rw [List.drop_take]
      cases h : j₂ - j₁ with
      | zero => omega
      | succ k =>
        rw [List.drop_eq_getElem_cons hj₁, List.take_succ_cons]
        simp
    rwa [h2] at h1
  have hpos : 1 ≤ (Φ.clauses[j₁].filter fun x => decide (x.1 = l₁.1)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl₁, by simp⟩)
  unfold occBeforeClause at heq
  rw [← hvar, htake, List.flatten_append, List.flatten_cons, List.filter_append,
    List.filter_append, List.length_append, List.length_append] at heq
  omega

private lemma cnf3RegToThreeDM_mp {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    cnf3RegToThreeDM Φ ∈ ThreeDM → Φ ∈ ThreeSatThreeReg := by
  have hval := cnf3RegToThreeDM_isValid hΦ
  have hm3n : Φ.clauses.length ≤ 3 * Φ.numVars := by
    have := cnf3Reg_two_mul_m_le_three_mul_n hΦ; omega
  set I := cnf3RegToThreeDM Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  rintro ⟨_, S, hW, hX, hY⟩
  refine ⟨hΦ, ?_⟩
  -- Define truth assignment σ v := true iff some odd triple (6v + 1, 3v + 1, 3v) is in S.
  let σ : ℕ → Bool := fun v =>
    decide (∃ r ∈ S, I.triples[r] = (6 * v + 1, 3 * v + 1, 3 * v))
  -- Core dichotomy: for every v < n, the 3 Y-cores `3v, 3v+1, 3v+2` force either all 3 odd
  -- triples (if σ v = true) or all 3 even triples (if σ v = false) to lie in S.
  have hvar_core : ∀ v < n,
      (σ v = true →
        (∃ r ∈ S, I.triples[r] = (6 * v + 1, 3 * v + 1, 3 * v)) ∧
        (∃ r ∈ S, I.triples[r] = (6 * v + 3, 3 * v + 2, 3 * v + 1)) ∧
        (∃ r ∈ S, I.triples[r] = (6 * v + 5, 3 * v, 3 * v + 2))) ∧
      (σ v = false →
        (∃ r ∈ S, I.triples[r] = (6 * v, 3 * v, 3 * v)) ∧
        (∃ r ∈ S, I.triples[r] = (6 * v + 2, 3 * v + 1, 3 * v + 1)) ∧
        (∃ r ∈ S, I.triples[r] = (6 * v + 4, 3 * v + 2, 3 * v + 2))) := by
    intro v hv
    have honly : ∀ (k : ℕ), k < 3 → ∀ r ∈ S, I.triples[r].2.2 = 3 * v + k →
        (I.triples[r] = (6 * v + 2 * k, 3 * v + k, 3 * v + k)) ∨
        (I.triples[r] = (6 * v + 2 * k + 1, 3 * v + (k + 1) % 3, 3 * v + k)) := by
      intro k hk r _ hy
      have hmem : I.triples[r] ∈ (cnf3RegToThreeDM Φ).triples := List.getElem_mem r.2
      generalize htr : I.triples[r] = tr at hmem hy ⊢
      simp only [cnf3RegToThreeDM, List.mem_append] at hmem
      rcases hmem with (hvar | hcl) | hg
      · simp only [List.mem_flatMap, List.mem_range] at hvar
        rcases hvar with ⟨v', hv', ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hy <;>
          (have : v' = v := by omega) <;> subst this <;>
          (have : k = 0 ∨ k = 1 ∨ k = 2 := by omega) <;>
          rcases this with rfl | rfl | rfl <;> simp at hy ⊢
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcl
        rcases hcl with ⟨j, _, l, _, rfl⟩
        dsimp at hy; omega
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
        rcases hg with ⟨g, _, w, _, rfl⟩
        dsimp at hy; omega
    obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp (hY (3 * v) (by simp [I, cnf3RegToThreeDM]; omega))
    obtain ⟨r1, hr1⟩ :=
      Finset.card_eq_one.mp (hY (3 * v + 1) (by simp [I, cnf3RegToThreeDM]; omega))
    obtain ⟨r2, hr2⟩ :=
      Finset.card_eq_one.mp (hY (3 * v + 2) (by simp [I, cnf3RegToThreeDM]; omega))
    have hr0m : r0 ∈ S ∧ I.triples[r0].2.2 = 3 * v := by
      have : r0 ∈ S.filter fun r => I.triples[r].2.2 = 3 * v := by rw [hr0]; simp
      simpa using this
    have hr1m : r1 ∈ S ∧ I.triples[r1].2.2 = 3 * v + 1 := by
      have : r1 ∈ S.filter fun r => I.triples[r].2.2 = 3 * v + 1 := by rw [hr1]; simp
      simpa using this
    have hr2m : r2 ∈ S ∧ I.triples[r2].2.2 = 3 * v + 2 := by
      have : r2 ∈ S.filter fun r => I.triples[r].2.2 = 3 * v + 2 := by rw [hr2]; simp
      simpa using this
    have h0 := honly 0 (by omega) r0 hr0m.1 hr0m.2
    have h1 := honly 1 (by omega) r1 hr1m.1 hr1m.2
    have h2 := honly 2 (by omega) r2 hr2m.1 hr2m.2
    -- Note r0, r1, r2 have distinct Y-coordinates so they are distinct indices.
    have h01 : r0 ≠ r1 := fun h => by rw [h] at hr0m; omega
    have h12 : r1 ≠ r2 := fun h => by rw [h] at hr1m; omega
    have h20 : r2 ≠ r0 := fun h => by rw [h] at hr2m; omega
    -- X-uniqueness forces all three to share the same parity!
    have hx_ne : ∀ {a b : Fin I.triples.length}, a ∈ S → b ∈ S → a ≠ b →
        I.triples[a].2.1 ≠ I.triples[b].2.1 := by
      intro a b ha hb hab heq
      have hlt : I.triples[a].2.1 < I.numElts :=
        (hval.2.1 _ (List.getElem_mem a.2)).2.1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hX _ hlt)
      have ha' : a = u := by
        have : a ∈ S.filter fun r => I.triples[r].2.1 = I.triples[a].2.1 := by simp [ha]
        rw [hu, Finset.mem_singleton] at this; exact this
      have hb' : b = u := by
        have : b ∈ S.filter fun r => I.triples[r].2.1 = I.triples[a].2.1 :=
          Finset.mem_filter.mpr ⟨hb, heq.symm⟩
        rw [hu, Finset.mem_singleton] at this; exact this
      exact hab (ha'.trans hb'.symm)
    rcases h0 with h0e | h0o <;> rcases h1 with h1e | h1o <;> rcases h2 with h2e | h2o
    · -- all even
      have hσf : σ v = false := by
        dsimp only [σ]; rw [decide_eq_false_iff_not]
        rintro ⟨r, hrS, hreq⟩
        have hr_mem : r ∈ S.filter fun x => I.triples[x].2.2 = 3 * v :=
          Finset.mem_filter.mpr ⟨hrS, by rw [hreq]⟩
        rw [hr0, Finset.mem_singleton] at hr_mem
        subst hr_mem; rw [h0e] at hreq; simp at hreq
      exact ⟨fun ht => by simp [hσf] at ht,
        fun _ => ⟨⟨r0, hr0m.1, by simpa using h0e⟩, ⟨r1, hr1m.1, by simpa using h1e⟩,
          ⟨r2, hr2m.1, by simpa using h2e⟩⟩⟩
    · exfalso; exact hx_ne hr2m.1 hr0m.1 h20 (by rw [h2o, h0e])
    · exfalso; exact hx_ne hr1m.1 hr2m.1 h12 (by rw [h1o, h2e])
    · exfalso; exact hx_ne hr2m.1 hr0m.1 h20 (by rw [h2o, h0e])
    · exfalso; exact hx_ne hr0m.1 hr1m.1 h01 (by rw [h0o, h1e])
    · exfalso; exact hx_ne hr0m.1 hr1m.1 h01 (by rw [h0o, h1e])
    · exfalso; exact hx_ne hr1m.1 hr2m.1 h12 (by rw [h1o, h2e])
    · -- all odd
      have hσt : σ v = true := by
        dsimp only [σ]; rw [decide_eq_true_eq]
        exact ⟨r0, hr0m.1, by simpa using h0o⟩
      exact ⟨fun _ => ⟨⟨r0, hr0m.1, by simpa using h0o⟩, ⟨r1, hr1m.1, by simpa using h1o⟩,
          ⟨r2, hr2m.1, by simpa using h2o⟩⟩,
        fun hf => by simp [hσt] at hf⟩
  refine ⟨σ, (CNF.eval_eq_true_iff σ Φ.clauses).mpr ?_⟩
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hX (3 * n + j) (by simp [I, cnf3RegToThreeDM]; omega))
  have hrm : r ∈ S ∧ I.triples[r].2.1 = 3 * n + j := by
    have : r ∈ S.filter fun x => I.triples[x].2.1 = 3 * n + j := by rw [hr]; simp
    simpa using this
  have hmem : I.triples[r] ∈ (cnf3RegToThreeDM Φ).triples := List.getElem_mem r.2
  have htr_eq : I.triples[r] = I.triples[r] := rfl
  generalize htr : I.triples[r] = tr at hmem htr_eq
  have hrm_tr : tr.2.1 = 3 * n + j := htr ▸ hrm.2
  simp only [cnf3RegToThreeDM, List.mem_append] at hmem
  rcases hmem with (hvar | hcl) | hg
  · simp only [List.mem_flatMap, List.mem_range] at hvar
    rcases hvar with ⟨v', hv', ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hrm_tr <;> omega
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨j', hj', l, hl, rfl⟩
    dsimp at hrm_tr
    obtain rfl : j = j' := by omega
    rw [List.getD_eq_getElem _ _ hj] at hl
    have hlv : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
    have hocc := occBeforeClause_lt_three hΦ hj hl
    rw [Clause.eval_eq_true_iff]
    refine ⟨l, hl, ?_⟩
    -- If `σ l.1 ≠ l.2`, then `r`'s W-tip is ALREADY covered by `v`'s variable core triple,
    -- contradicting W-uniqueness!
    have hw_ne : ∀ r' ∈ S, r' ≠ r → I.triples[r'].1 ≠ I.triples[r].1 := by
      intro r' hr' hne heq
      have hlt : I.triples[r].1 < I.numElts := (hval.2.1 _ (List.getElem_mem r.2)).1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hW _ hlt)
      have h1 : r = u := by
        have : r ∈ S.filter fun x => I.triples[x].1 = I.triples[r].1 := by simp [hrm.1]
        rw [hu, Finset.mem_singleton] at this; exact this
      have h2 : r' = u := by
        have : r' ∈ S.filter fun x => I.triples[x].1 = I.triples[r].1 :=
          Finset.mem_filter.mpr ⟨hr', heq⟩
        rw [hu, Finset.mem_singleton] at this; exact this
      exact hne (h2.trans h1.symm)
    by_contra hfalse
    cases hl2 : l.2 with
    | true =>
      have hσf : σ l.1 = false := by
        cases hσ : σ l.1 <;> simp [hl2, hσ] at hfalse ⊢
      obtain ⟨⟨c0, hc0S, hc0⟩, ⟨c1, hc1S, hc1⟩, ⟨c2, hc2S, hc2⟩⟩ := (hvar_core l.1 hlv).2 hσf
      have hcase : occBeforeClause Φ.clauses l.1 j = 0 ∨
          occBeforeClause Φ.clauses l.1 j = 1 ∨ occBeforeClause Φ.clauses l.1 j = 2 := by omega
      rcases hcase with h | h | h
      · have hne : c0 ≠ r := fun heq => by rw [heq, htr] at hc0; simp at hc0; omega
        exact hw_ne c0 hc0S hne (by rw [hc0, htr, hl2, h]; simp)
      · have hne : c1 ≠ r := fun heq => by rw [heq, htr] at hc1; simp at hc1; omega
        exact hw_ne c1 hc1S hne (by rw [hc1, htr, hl2, h]; simp)
      · have hne : c2 ≠ r := fun heq => by rw [heq, htr] at hc2; simp at hc2; omega
        exact hw_ne c2 hc2S hne (by rw [hc2, htr, hl2, h]; simp)
    | false =>
      have hσt : σ l.1 = true := by
        cases hσ : σ l.1 <;> simp [hl2, hσ] at hfalse ⊢
      obtain ⟨⟨c0, hc0S, hc0⟩, ⟨c1, hc1S, hc1⟩, ⟨c2, hc2S, hc2⟩⟩ := (hvar_core l.1 hlv).1 hσt
      have hcase : occBeforeClause Φ.clauses l.1 j = 0 ∨
          occBeforeClause Φ.clauses l.1 j = 1 ∨ occBeforeClause Φ.clauses l.1 j = 2 := by omega
      rcases hcase with h | h | h
      · have hne : c0 ≠ r := fun heq => by rw [heq, htr] at hc0; simp at hc0; omega
        exact hw_ne c0 hc0S hne (by rw [hc0, htr, hl2, h]; simp)
      · have hne : c1 ≠ r := fun heq => by rw [heq, htr] at hc1; simp at hc1; omega
        exact hw_ne c1 hc1S hne (by rw [hc1, htr, hl2, h]; simp)
      · have hne : c2 ≠ r := fun heq => by rw [heq, htr] at hc2; simp at hc2; omega
        exact hw_ne c2 hc2S hne (by rw [hc2, htr, hl2, h]; simp)
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨g, _, w, _, rfl⟩
    dsimp at hrm_tr; omega

private lemma cnf3RegToThreeDM_mpr {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    Φ ∈ ThreeSatThreeReg → cnf3RegToThreeDM Φ ∈ ThreeDM := by
  have hval := cnf3RegToThreeDM_isValid hΦ
  have hm3n : Φ.clauses.length ≤ 3 * Φ.numVars := by
    have := cnf3Reg_two_mul_m_le_three_mul_n hΦ; omega
  set I := cnf3RegToThreeDM Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  rintro ⟨_, σ, hσ⟩
  refine ⟨hval, ?_⟩
  -- Build the exact 3DM matching from σ:
  -- 1. 3n variable core triples: odd if σ v = true, even if σ v = false.
  -- 2. m clause triples: pick one true literal l_j per clause j.
  -- 3. 3n - m garbage triples: match remaining 3n - m free tips bijectively with garbage nodes.
  have hpick : ∀ j : Fin m, ∃ l ∈ Φ.clauses[j.1], σ l.1 = l.2 := by
    intro j
    exact (Clause.eval_eq_true_iff σ Φ.clauses[j.1]).mp
      ((CNF.eval_eq_true_iff σ Φ.clauses).mp hσ Φ.clauses[j.1] (List.getElem_mem j.2))
  choose lpick hlpick_mem hlpick_true using hpick
  let varTip : Fin n × Fin 3 → ℕ × ℕ × ℕ := fun ⟨v, k⟩ =>
    if σ v.1 then
      match k.1 with
      | 0 => (6 * v.1 + 1, 3 * v.1 + 1, 3 * v.1)
      | 1 => (6 * v.1 + 3, 3 * v.1 + 2, 3 * v.1 + 1)
      | _ => (6 * v.1 + 5, 3 * v.1, 3 * v.1 + 2)
    else
      match k.1 with
      | 0 => (6 * v.1, 3 * v.1, 3 * v.1)
      | 1 => (6 * v.1 + 2, 3 * v.1 + 1, 3 * v.1 + 1)
      | _ => (6 * v.1 + 4, 3 * v.1 + 2, 3 * v.1 + 2)
  let clTrip : Fin m → ℕ × ℕ × ℕ := fun j =>
    let l := lpick j
    let r := occBeforeClause Φ.clauses l.1 j.1
    let tip := if l.2 then 6 * l.1 + 2 * r else 6 * l.1 + 2 * r + 1
    (tip, 3 * n + j.1, 3 * n + j.1)
  let usedW : Finset ℕ :=
    (Finset.univ.image fun p : Fin n × Fin 3 => (varTip p).1) ∪
    (Finset.univ.image fun j : Fin m => (clTrip j).1)
  have husedW_sub : usedW ⊆ Finset.range (6 * n) := by
    intro w hw
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hw with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨⟨v, k⟩, _, rfl⟩
      have hv := v.2
      rcases k with ⟨k, hk⟩
      cases hσv : σ v.1 <;> interval_cases k <;> simp [varTip, hσv] <;> omega
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hv := (hΦ.2.2.1 _ (List.getElem_mem j.2)).2.2 _ (hlpick_mem j)
      have hr := occBeforeClause_lt_three hΦ j.2 (hlpick_mem j)
      dsimp only [clTrip]
      cases (lpick j).2 <;> simp <;> omega
  have hvarW_card : (Finset.univ.image fun p : Fin n × Fin 3 => (varTip p).1).card = 3 * n := by
    rw [Finset.card_image_of_injOn]
    · simp [Nat.mul_comm]
    · rintro ⟨v₁, k₁⟩ _ ⟨v₂, k₂⟩ _ heq
      cases h1 : σ v₁.1 <;> cases h2 : σ v₂.1 <;>
        fin_cases k₁ <;> fin_cases k₂ <;> simp [varTip, h1, h2] at heq <;>
        (try omega) <;>
        (have hv : v₁ = v₂ := Fin.ext (by omega); subst hv; simp [h1] at h2; rfl)
  have hclW_card : (Finset.univ.image fun j : Fin m => (clTrip j).1).card = m := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro j₁ _ j₂ _ heq
      dsimp only [clTrip] at heq
      have hr1 := occBeforeClause_lt_three hΦ j₁.2 (hlpick_mem j₁)
      have hr2 := occBeforeClause_lt_three hΦ j₂.2 (hlpick_mem j₂)
      have hvar : (lpick j₁).1 = (lpick j₂).1 := by
        cases h1 : (lpick j₁).2 <;> cases h2 : (lpick j₂).2 <;> simp [h1, h2] at heq <;> omega
      have hocc : occBeforeClause Φ.clauses (lpick j₁).1 j₁.1 =
          occBeforeClause Φ.clauses (lpick j₂).1 j₂.1 := by
        cases h1 : (lpick j₁).2 <;> cases h2 : (lpick j₂).2 <;> simp [h1, h2] at heq <;> omega
      exact Fin.ext (occBeforeClause_inj j₁.2 j₂.2 (hlpick_mem j₁) (hlpick_mem j₂) hvar hocc)
  have hdisj : Disjoint
      (Finset.univ.image fun p : Fin n × Fin 3 => (varTip p).1)
      (Finset.univ.image fun j : Fin m => (clTrip j).1) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨v, k⟩, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
    have htrue := hlpick_true j
    have hr := occBeforeClause_lt_three hΦ j.2 (hlpick_mem j)
    dsimp only [clTrip] at heq
    cases hσv : σ v.1 <;> cases hl2 : (lpick j).2 <;> fin_cases k <;>
      (simp [varTip, hσv, hl2] at heq; rw [hl2] at htrue) <;>
      (try omega) <;>
      (have hv_eq : (lpick j).1 = v.1 := by omega) <;>
      rw [hv_eq, hσv] at htrue <;> simp at htrue
  have hused_card : usedW.card = 3 * n + m := by
    rw [Finset.card_union_of_disjoint hdisj, hvarW_card, hclW_card]
  let freeW : Finset ℕ := Finset.range (6 * n) \ usedW
  have hfree_card : freeW.card = 3 * n - m := by
    rw [Finset.card_sdiff_of_subset husedW_sub, Finset.card_range, hused_card]; omega
  let freeList : List ℕ := freeW.toList
  have hfreeList_len : freeList.length = 3 * n - m := by
    rw [Finset.length_toList, hfree_card]
  have hfreeList_nd : freeList.Nodup := Finset.nodup_toList freeW
  let garbTrip : Fin (3 * n - m) → ℕ × ℕ × ℕ := fun g =>
    (freeList.getD g.1 0, 3 * n + m + g.1, 3 * n + m + g.1)
  -- Locate each chosen triple in `I.triples`.
  have hvar_in :
      ∀ p : Fin n × Fin 3, ∃ idx : Fin I.triples.length, I.triples[idx] = varTip p := by
    intro ⟨v, k⟩
    suffices h : varTip (v, k) ∈ I.triples by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h; exact ⟨⟨i, hi⟩, heq⟩
    apply List.mem_append_left; apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2, ?_⟩
    rcases k with ⟨k, hk⟩
    cases hσv : σ v.1 <;> interval_cases k <;> simp [varTip, hσv]
  have hcl_in : ∀ j : Fin m, ∃ idx : Fin I.triples.length, I.triples[idx] = clTrip j := by
    intro j
    suffices h : clTrip j ∈ I.triples by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h; exact ⟨⟨i, hi⟩, heq⟩
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, ?_⟩
    rw [List.getD_eq_getElem _ _ j.2]
    exact List.mem_map.mpr ⟨lpick j, hlpick_mem j, rfl⟩
  have hgarb_in :
      ∀ g : Fin (3 * n - m), ∃ idx : Fin I.triples.length, I.triples[idx] = garbTrip g := by
    intro g
    suffices h : garbTrip g ∈ I.triples by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h; exact ⟨⟨i, hi⟩, heq⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨g.1, List.mem_range.mpr g.2, ?_⟩
    have hmem : freeList.getD g.1 0 ∈ freeW := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    have hlt : freeList.getD g.1 0 < 6 * n :=
      Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
    exact List.mem_map.mpr ⟨freeList.getD g.1 0, List.mem_range.mpr hlt, rfl⟩
  choose ivar hivar using hvar_in
  choose icl hicl using hcl_in
  choose igarb higarb using hgarb_in
  let S : Finset (Fin I.triples.length) :=
    (Finset.univ.image ivar) ∪ (Finset.univ.image icl) ∪ (Finset.univ.image igarb)
  -- Every coordinate W, X, Y is covered uniquely!
  -- Show S.card = 6 * n and every coordinate W, X, Y maps S surjectively onto Finset.range (6*n)!
  have hcard_S : S.card ≤ 6 * n := by
    calc S.card ≤ (Finset.univ.image ivar ∪ Finset.univ.image icl).card +
          (Finset.univ.image igarb).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ.image ivar).card + (Finset.univ.image icl).card +
          (Finset.univ.image igarb).card := by
          have := Finset.card_union_le (Finset.univ.image ivar) (Finset.univ.image icl); omega
      _ ≤ (Finset.univ : Finset (Fin n × Fin 3)).card + (Finset.univ : Finset (Fin m)).card +
          (Finset.univ : Finset (Fin (3 * n - m))).card := by
          have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin 3))) (f := ivar)
          have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := icl)
          have h3 :=
            Finset.card_image_le (s := (Finset.univ : Finset (Fin (3 * n - m)))) (f := igarb)
          omega
      _ = 6 * n := by simp; omega
  have hsurj_of_card : ∀ (f : Fin I.triples.length → ℕ),
      (∀ r ∈ S, f r < 6 * n) →
      (∀ i < 6 * n, ∃ r ∈ S, f r = i) →
      ∀ i < 6 * n, (S.filter fun r => f r = i).card = 1 := by
    intro f hlt hsurj i hi
    have hge1 : ∀ j < 6 * n, 1 ≤ (S.filter fun r => f r = j).card := by
      intro j hj
      obtain ⟨r, hr, hfr⟩ := hsurj j hj
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hfr⟩⟩
    have hsum : ∑ j ∈ Finset.range (6 * n), (S.filter fun r => f r = j).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext r
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hr, _⟩ => hr, fun hr => ⟨f r, hlt r hr, hr, rfl⟩⟩
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro r h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hab (h1.2.symm.trans h2.2)
    have hsum_ge : 6 * n ≤ ∑ j ∈ Finset.range (6 * n), (S.filter fun r => f r = j).card := by
      calc 6 * n = ∑ _j ∈ Finset.range (6 * n), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => hge1 j (Finset.mem_range.mp hj)
    have hsum_eq : ∑ j ∈ Finset.range (6 * n), (S.filter fun r => f r = j).card =
        ∑ _j ∈ Finset.range (6 * n), 1 := by simp; omega
    have hall1 := (Finset.sum_eq_sum_iff_of_le
      (fun j hj => hge1 j (Finset.mem_range.mp hj))).mp hsum_eq.symm
    exact (hall1 i (Finset.mem_range.mpr hi)).symm
  refine ⟨S, ?_, ?_, ?_⟩
  · apply hsurj_of_card (fun r => I.triples[r].1)
      (fun r _ => (hval.2.1 _ (List.getElem_mem r.2)).1)
    intro w hw
    by_cases hu : w ∈ usedW
    · rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
        exact ⟨ivar p, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by rw [hivar p]⟩
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        exact ⟨icl j, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by rw [hicl j]⟩
    · have hfw : w ∈ freeList :=
        Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hw, hu⟩)
      obtain ⟨g, hg, hgeq⟩ := List.getElem_of_mem hfw
      refine ⟨igarb ⟨g, by omega⟩, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      rw [higarb ⟨g, by omega⟩]
      simp only [garbTrip, List.getD_eq_getElem _ _ hg, hgeq]
  · apply hsurj_of_card (fun r => I.triples[r].2.1)
      (fun r _ => (hval.2.1 _ (List.getElem_mem r.2)).2.1)
    intro x hx
    by_cases h1 : x < 3 * n
    · let v : Fin n := ⟨x / 3, by omega⟩
      have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      cases hσv : σ v.1 with
      | true =>
        rcases hmod with hm | hm | hm
        · exact ⟨ivar (v, 2), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) = x; omega⟩
        · exact ⟨ivar (v, 0), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) + 1 = x; omega⟩
        · exact ⟨ivar (v, 1), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) + 2 = x; omega⟩
      | false =>
        rcases hmod with hm | hm | hm
        · exact ⟨ivar (v, 0), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) = x; omega⟩
        · exact ⟨ivar (v, 1), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) + 1 = x; omega⟩
        · exact ⟨ivar (v, 2), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
              rw [hivar]; dsimp only [varTip, v]; rw [hσv]; change 3 * (x / 3) + 2 = x; omega⟩
    · by_cases h2 : x < 3 * n + m
      · let j : Fin m := ⟨x - 3 * n, by omega⟩
        exact ⟨icl j, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
            rw [hicl j]; dsimp only [clTrip, j]; omega⟩
      · let g : Fin (3 * n - m) := ⟨x - (3 * n + m), by omega⟩
        exact ⟨igarb g, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), by
            rw [higarb g]; dsimp only [garbTrip, g]; omega⟩
  · apply hsurj_of_card (fun r => I.triples[r].2.2)
      (fun r _ => (hval.2.1 _ (List.getElem_mem r.2)).2.2)
    intro y hy
    by_cases h1 : y < 3 * n
    · let v : Fin n := ⟨y / 3, by omega⟩
      have hmod : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · exact ⟨ivar (v, 0), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
            rw [hivar]; dsimp only [varTip, v]
            cases σ (y / 3) <;> (change 3 * (y / 3) = y; omega)⟩
      · exact ⟨ivar (v, 1), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
            rw [hivar]; dsimp only [varTip, v]
            cases σ (y / 3) <;> (change 3 * (y / 3) + 1 = y; omega)⟩
      · exact ⟨ivar (v, 2), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
            rw [hivar]; dsimp only [varTip, v]
            cases σ (y / 3) <;> (change 3 * (y / 3) + 2 = y; omega)⟩
    · by_cases h2 : y < 3 * n + m
      · let j : Fin m := ⟨y - 3 * n, by omega⟩
        exact ⟨icl j, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by
            rw [hicl j]; dsimp only [clTrip, j]; omega⟩
      · let g : Fin (3 * n - m) := ⟨y - (3 * n + m), by omega⟩
        exact ⟨igarb g, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), by
            rw [higarb g]; dsimp only [garbTrip, g]; omega⟩

private lemma cnf3RegToThreeDM_mem_iff {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    cnf3RegToThreeDM Φ ∈ ThreeDM ↔ Φ ∈ ThreeSatThreeReg :=
  ⟨cnf3RegToThreeDM_mp hΦ, cnf3RegToThreeDM_mpr hΦ⟩

private lemma cnf3RegToThreeDMTotal_mem_iff (Φ : CNF3Reg) :
    cnf3RegToThreeDMTotal Φ ∈ ThreeDM ↔ Φ ∈ ThreeSatThreeReg := by
  let J : ThreeDMInstance := ⟨2, [(0, 0, 0), (0, 1, 1), (1, 0, 1)]⟩
  have hno : J ∉ ThreeDM := by
    rintro ⟨_, S, hW, hX, hY⟩
    have h0 := hY 0 (by decide)
    have hW1 := hW 1 (by decide)
    obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp h0
    have hr0_mem : r0 ∈ S.filter fun r : Fin J.triples.length => J.triples[r].2.2 = 0 := by
      rw [hr0]; simp
    have hr0_val : r0 = ⟨0, by decide⟩ := by
      simp only [Finset.mem_filter] at hr0_mem
      fin_cases r0 <;> simp [J] at hr0_mem ⊢
    obtain ⟨rw1, hrw1⟩ := Finset.card_eq_one.mp hW1
    have hrw1_mem : rw1 ∈ S.filter fun r : Fin J.triples.length => J.triples[r].1 = 1 := by
      rw [hrw1]; simp
    have hrw1_val : rw1 = ⟨2, by decide⟩ := by
      simp only [Finset.mem_filter] at hrw1_mem
      fin_cases rw1 <;> simp [J] at hrw1_mem ⊢
    have hm0 : (⟨0, by decide⟩ : Fin J.triples.length) ∈ S := by
      rw [hr0_val] at hr0_mem; exact (Finset.mem_filter.mp hr0_mem).1
    have hm2 : (⟨2, by decide⟩ : Fin J.triples.length) ∈ S := by
      rw [hrw1_val] at hrw1_mem; exact (Finset.mem_filter.mp hrw1_mem).1
    have hx0 := hX 0 (by decide)
    have hge2 : 2 ≤ (S.filter fun r : Fin J.triples.length => J.triples[r].2.1 = 0).card := by
      have hsub : ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin J.triples.length)) ⊆
          S.filter fun r : Fin J.triples.length => J.triples[r].2.1 = 0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hm0, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hm2, rfl⟩
      have hcard2 :
          2 = ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin J.triples.length)).card := by decide
      exact hcard2 ▸ Finset.card_le_card hsub
    omega
  have hnodup_iff : ∀ l : List ℕ, l.Nodup ↔ ∀ x ∈ l, l.count x = 1 := by
    intro l; constructor
    · intro h x hx
      have := List.nodup_iff_count_le_one.mp h x
      have := List.count_pos_iff.mpr hx; omega
    · intro h; rw [List.nodup_iff_count_le_one]; intro x
      by_cases hx : x ∈ l
      · exact le_of_eq (h x hx)
      · rw [List.count_eq_zero_of_not_mem hx]; omega
  by_cases hval : Φ.IsValid
  · have hcond :
        (Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
          !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
            (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
          !((List.range Φ.numVars).all fun v =>
            decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
              1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
          !(Φ.clauses.all fun c =>
            (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))) = false := by
      rcases hval with ⟨hne, h1, hcl, hreg⟩
      have b1 : Φ.clauses.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      have b2 : decide (Φ.numVars = 0) = false := by simp; omega
      have b3 : (Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) = true := by
        rw [List.all_eq_true]; intro c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨(hcl c hc).1, fun v hv => ?_⟩
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        exact (hcl c hc).2.2 l hl
      have b4 : ((List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) = true := by
        rw [List.all_eq_true]; intro v hv
        simp only [decide_eq_true_eq]; exact hreg v (List.mem_range.mp hv)
      have b5 : (Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) = true := by
        rw [List.all_eq_true]; intro c hc
        rw [List.all_eq_true]; intro v hv
        exact decide_eq_true ((hnodup_iff _).mp (hcl c hc).2.1 v hv)
      rw [b1, b2, b3, b4, b5]; rfl
    unfold cnf3RegToThreeDMTotal
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact cnf3RegToThreeDM_mem_iff hval
  · have hcond :
        (Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
          !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
            (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
          !((List.range Φ.numVars).all fun v =>
            decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
              1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
          !(Φ.clauses.all fun c =>
            (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))) = true := by
      by_contra hne
      rw [Bool.not_eq_true] at hne
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_eq_false_iff,
        decide_eq_false_iff_not, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_map, List.mem_range] at hne
      apply hval
      refine ⟨hne.1.1.1.1, by omega, ?_, ?_⟩
      · intro c hc
        obtain ⟨hlen, hvlt⟩ := hne.1.1.2 c hc
        refine ⟨hlen, (hnodup_iff _).mpr fun v hv => hne.2 c hc v (List.mem_map.mp hv),
          fun l hl => hvlt l.1 ⟨l, hl, rfl⟩⟩
      · exact fun v hv => hne.1.2 v hv
    unfold cnf3RegToThreeDMTotal
    rw [hcond]
    simp [hno, J, ThreeSatThreeReg_eq, hval]


private lemma list_count_eq_filter_len {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    l.count x = (l.filter fun y => y == x).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases h : a = x
    · subst h; simp [ih]
    · have hne : (a == x) = false := beq_false_of_ne h
      simp [hne, ih]

theorem computableInPolyTime_cnf3RegToThreeDMTotal :
    ComputableInPolyTime cnf3RegToThreeDMTotal encCNF3Reg encThreeDM := by
  have hnumVarsU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary := by
    fun_prop
  have hnumVarsB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
    unary_to_binary.comp hnumVarsU
  have hclauses : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses) encCNF3Reg encCNF := by
    fun_prop
  have hposU : ComputableInPolyTime
      (fun p : CNF3Reg × ℕ => CNF3Reg.posCount p.1.clauses p.2)
      (encPair encCNF3Reg encUnary) encUnary := by
    dsimp only [CNF3Reg.posCount_eq]
    have hf : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, true))
        (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have h2B : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hrhs : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, true))
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
          (encPair encNat encBool) := h2B.prod (const true)
      exact ComputableInPolyTime.beq (snd _ _) hrhs
    exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
  have hnegU : ComputableInPolyTime
      (fun p : CNF3Reg × ℕ => CNF3Reg.negCount p.1.clauses p.2)
      (encPair encCNF3Reg encUnary) encUnary := by
    dsimp only [CNF3Reg.negCount_eq]
    have hf : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, false))
        (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have h2B : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hrhs : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, false))
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
          (encPair encNat encBool) := h2B.prod (const false)
      exact ComputableInPolyTime.beq (snd _ _) hrhs
    exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
  have hcond : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
        !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
        !((List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
        !(Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)))
      encCNF3Reg encBool := by
    have hb3 : ComputableInPolyTime
        (fun Φ : CNF3Reg => Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput hclauses ?_
      have hvars : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ => p.2.map Prod.fst)
          (encPair encCNF3Reg (encList (encPair encNat encBool))) (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (snd _ _) ?_
        fun_prop
      have hlt : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ =>
            (p.2.map Prod.fst).all fun v => decide (v < p.1.numVars))
          (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by
        refine ComputableInPolyTime.allWithInput hvars ?_
        have hnvB : ComputableInPolyTime
            (fun q : (CNF3Reg × Clause ℕ) × ℕ => q.1.1.numVars)
            (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encNat :=
          hnumVarsB.comp (by fun_prop)
        fun_prop
      fun_prop
    have hb4 : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      fun_prop
    have hb5 : ComputableInPolyTime
        (fun Φ : CNF3Reg => Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput hclauses ?_
      have hvars : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ => p.2.map Prod.fst)
          (encPair encCNF3Reg (encList (encPair encNat encBool))) (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (snd _ _) ?_
        fun_prop
      refine ComputableInPolyTime.allWithInput hvars ?_
      have hcnt : ComputableInPolyTime
          (fun q : (CNF3Reg × Clause ℕ) × ℕ => (q.1.2.map Prod.fst).count q.2)
          (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encUnary := by
        have hflt : ComputableInPolyTime
            (fun q : (CNF3Reg × Clause ℕ) × ℕ =>
              (q.1.2.map Prod.fst).filter fun y => y == q.2)
            (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat)
            (encList encNat) := by
          refine ComputableInPolyTime.filterWithInput (hvars.comp (fst _ _)) ?_
          exact ComputableInPolyTime.beq (snd _ _) ((snd _ _).comp (fst _ _))
        rw [show (fun q : (CNF3Reg × Clause ℕ) × ℕ => (q.1.2.map Prod.fst).count q.2) =
            (fun q => ((q.1.2.map Prod.fst).filter fun y => y == q.2).length) from
          funext fun q => list_count_eq_filter_len (q.1.2.map Prod.fst) q.2]
        exact (ComputableInPolyTime.length_list encNat).comp hflt
      fun_prop
    fun_prop
  let cnf3RegToThreeDMClamped (Φ : CNF3Reg) : ThreeDMInstance :=
    let n := Φ.numVars
    let m := Φ.clauses.length
    let q := 6 * n
    let varTriples : List (ℕ × ℕ × ℕ) :=
      (List.range n).flatMap fun v =>
        [ (6 * v, 3 * v, 3 * v),
          (6 * v + 2, 3 * v + 1, 3 * v + 1),
          (6 * v + 4, 3 * v + 2, 3 * v + 2),
          (6 * v + 1, 3 * v + 1, 3 * v),
          (6 * v + 3, 3 * v + 2, 3 * v + 1),
          (6 * v + 5, 3 * v, 3 * v + 2) ]
    let clauseTriples : List (ℕ × ℕ × ℕ) :=
      (List.range m).flatMap fun j =>
        let c := Φ.clauses.getD j []
        c.map fun l =>
          let v := min l.1 n
          let r := occBeforeClause Φ.clauses l.1 j
          let tip := if l.2 then 6 * v + 2 * r else 6 * v + 2 * r + 1
          (tip, 3 * n + j, 3 * n + j)
    let garbTriples : List (ℕ × ℕ × ℕ) :=
      (List.range (3 * n - m)).flatMap fun g =>
        (List.range q).map fun w => (w, 3 * n + m + g, 3 * n + m + g)
    ⟨q, varTriples ++ clauseTriples ++ garbTriples⟩
  have hclamped_pt : ComputableInPolyTime cnf3RegToThreeDMClamped encCNF3Reg encThreeDM := by
    have hocc : ComputableInPolyTime
        (fun p : (CNF3Reg × ℕ) × Literal ℕ => occBeforeClause p.1.1.clauses p.2.1 p.1.2)
        (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary := by
      unfold occBeforeClause
      have hf : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ =>
            (p.1.1.clauses.take p.1.2).flatten.filter fun l => decide (l.1 = p.2.1))
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
          (encList (encPair encNat encBool)) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
        fun_prop
      exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
    have hvarT : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.numVars).flatMap fun v =>
          [ (6 * v, 3 * v, 3 * v),
            (6 * v + 2, 3 * v + 1, 3 * v + 1),
            (6 * v + 4, 3 * v + 2, 3 * v + 2),
            (6 * v + 1, 3 * v + 1, 3 * v),
            (6 * v + 3, 3 * v + 2, 3 * v + 1),
            (6 * v + 5, 3 * v, 3 * v + 2) ])
        encCNF3Reg (encList (encPair encUnary (encPair encUnary encUnary))) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      fun_prop
    have hclT : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          (List.range Φ.clauses.length).flatMap fun j =>
            (Φ.clauses.getD j []).map fun l =>
              let v := min l.1 Φ.numVars
              let r := occBeforeClause Φ.clauses l.1 j
              let tip := if l.2 then 6 * v + 2 * r else 6 * v + 2 * r + 1
              (tip, 3 * Φ.numVars + j, 3 * Φ.numVars + j))
        encCNF3Reg (encList (encPair encUnary (encPair encUnary encUnary))) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hvU : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ => min p.2.1 p.1.1.numVars)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary := by
        have hnvB : ComputableInPolyTime
            (fun p : (CNF3Reg × ℕ) × Literal ℕ => p.1.1.numVars)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
          hnumVarsB.comp ((fst _ _).comp (fst _ _))
        have hvB : ComputableInPolyTime
            (fun p : (CNF3Reg × ℕ) × Literal ℕ => p.2.1)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
          (fst _ _).comp (snd _ _)
        have hleB : ComputableInPolyTime
            (fun p : (CNF3Reg × ℕ) × Literal ℕ => decide (p.2.1 ≤ p.1.1.numVars))
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encBool :=
          (show ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 ≤ q.2))
            (encPair encNat encNat) encBool by fun_prop).comp (hvB.prod hnvB)
        have hminB : ComputableInPolyTime
            (fun p : (CNF3Reg × ℕ) × Literal ℕ => min p.2.1 p.1.1.numVars)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat := by
          have hite := ComputableInPolyTime.ite hleB hvB hnvB
          rwa [show (fun p : (CNF3Reg × ℕ) × Literal ℕ =>
                if decide (p.2.1 ≤ p.1.1.numVars) = true then p.2.1 else p.1.1.numVars) =
              (fun p => min p.2.1 p.1.1.numVars) from
            funext fun p => by simp [Nat.min_def]] at hite
        exact binary_to_unary_bounded hminB (by fun_prop) (fun p => Nat.min_le_right _ _)
      have hpol : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ => p.2.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encBool := by fun_prop
      have htip0 : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ =>
            6 * min p.2.1 p.1.1.numVars + 2 * occBeforeClause p.1.1.clauses p.2.1 p.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary :=
        (show ComputableInPolyTime (fun q : ℕ × ℕ => 6 * q.1 + 2 * q.2)
          (encPair encUnary encUnary) encUnary by fun_prop).comp (hvU.prod hocc)
      have htip1 : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ =>
            6 * min p.2.1 p.1.1.numVars + 2 * occBeforeClause p.1.1.clauses p.2.1 p.1.2 + 1)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary :=
        (show ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary by fun_prop).comp htip0
      have htip : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ =>
            let v := min p.2.1 p.1.1.numVars
            let r := occBeforeClause p.1.1.clauses p.2.1 p.1.2
            if p.2.2 then 6 * v + 2 * r else 6 * v + 2 * r + 1)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary :=
        ComputableInPolyTime.ite hpol htip0 htip1
      have hclY : ComputableInPolyTime
          (fun p : (CNF3Reg × ℕ) × Literal ℕ => 3 * p.1.1.numVars + p.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encUnary :=
        (show ComputableInPolyTime (fun q : ℕ × ℕ => 3 * q.1 + q.2)
          (encPair encUnary encUnary) encUnary by fun_prop).comp
          ((hnumVarsU.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _)))
      exact htip.prod (hclY.prod hclY)
    have hgarbT : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          (List.range (3 * Φ.numVars - Φ.clauses.length)).flatMap fun g =>
            (List.range (6 * Φ.numVars)).map fun w =>
              (w, 3 * Φ.numVars + Φ.clauses.length + g, 3 * Φ.numVars + Φ.clauses.length + g))
        encCNF3Reg (encList (encPair encUnary (encPair encUnary encUnary))) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      fun_prop
    exact encThreeDM_mk_polyTime (by fun_prop)
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hvarT hclT) hgarbT)
  have htot : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        if Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
           !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
             (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
           !((List.range Φ.numVars).all fun v =>
             decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
               1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
           !(Φ.clauses.all fun c =>
             (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) then
          (⟨2, [(0, 0, 0), (0, 1, 1), (1, 0, 1)]⟩ : ThreeDMInstance)
        else
          cnf3RegToThreeDMClamped Φ)
      encCNF3Reg encThreeDM :=
    ComputableInPolyTime.ite hcond
      (const (⟨2, [(0, 0, 0), (0, 1, 1), (1, 0, 1)]⟩ : ThreeDMInstance)) hclamped_pt
  have heq : cnf3RegToThreeDMTotal = (fun Φ : CNF3Reg =>
      if Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
         !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
           (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
         !((List.range Φ.numVars).all fun v =>
           decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
             1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
         !(Φ.clauses.all fun c =>
           (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) then
        (⟨2, [(0, 0, 0), (0, 1, 1), (1, 0, 1)]⟩ : ThreeDMInstance)
      else
        cnf3RegToThreeDMClamped Φ) := by
    funext Φ
    unfold cnf3RegToThreeDMTotal
    split_ifs with hc
    · rfl
    · rw [Bool.not_eq_true] at hc
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_map] at hc
      dsimp only [cnf3RegToThreeDMClamped, cnf3RegToThreeDM]
      congr 1; congr 1; congr 1
      apply List.flatMap_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [List.getD_eq_getElem _ _ hj']
      apply List.map_congr_left
      intro l hl
      have hlt : l.1 < Φ.numVars := (hc.1.1.2 _ (List.getElem_mem hj')).2 l.1 ⟨l, hl, rfl⟩
      simp [Nat.min_eq_left hlt.le]
  rw [heq]
  exact htot

theorem threeDM_npHard : NPHard encThreeDM ThreeDM :=
  threeSatThreeReg_npHard.trans
    ⟨cnf3RegToThreeDMTotal, computableInPolyTime_cnf3RegToThreeDMTotal,
      fun Φ => (cnf3RegToThreeDMTotal_mem_iff Φ).symm⟩


end Papers.arxiv_2403_02198
