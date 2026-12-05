module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.Prelims
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# 3-CNF normalization, sparse-polynomial builders, and approximation-hardness bridge

This module supplies the shared complexity-theoretic and constructive sparse-polynomial
infrastructure reused by all four main reductions (`ETSparseNonHomog`, `ETSparseHomog`,
`GapETSparse`, `ETSupport`, `SETsparse`):

- **3-CNF normalization (`normalize3CNF`)**: polynomial-time reduction from `EUThreeSAT`
  (`Cslib.Complexity.EUThreeSAT`, via `npHard_of_polyTimeReducible_EUThreeSAT`) to well-formed
  `Norm3CNF` instances with `numVars ≥ max pad 3`,
  strictly sorted distinct 3-clauses, and an all-complemented first clause.
- **Polynomial-time sparse-polynomial term builders**: `cleanExps`, `binomTwoVarTerms`,
  `binomOneVarTerms`, `mulExtraExpsTerms`, and their algebraic evaluation and canonicality lemmas.
- **Direct ring-encoding lift (`SparsePoly.map`)**: lifts `SparsePoly ℤ` reductions to direct
  `SparsePoly R` reductions for any ring `(R, encR)` with polynomial-time `Int.cast`.
- **Approximation-to-decision bridge (`P_eq_NP_of_isMinApprox_of_canonicalGapReduction`)**:
  derives `∀ enc, P enc = NP enc` from any polynomial-time `s^(1/3 - ε)`-approximation algorithm
  given a canonical gap reduction (used for Corollaries 1.1 and 1.2).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### 3-CNF normalization from `EUThreeSAT` -/

section Normalization

/-- Canonical unsatisfiable well-formed `Norm3CNF` on `max pad 3` variables, used as the fallback
when the input `CNF ℕ` fails `EUThreeSAT.syntaxCheck`. Its first clause is all complemented. -/
def unsatNorm3CNF (pad : ℕ) : Norm3CNF :=
  { numVars := max pad 3
    clauses :=
      [ ⟨(0, true),  (1, true),  (2, true)⟩,
        ⟨(0, true),  (1, true),  (2, false)⟩,
        ⟨(0, true),  (1, false), (2, true)⟩,
        ⟨(0, true),  (1, false), (2, false)⟩,
        ⟨(0, false), (1, true),  (2, true)⟩,
        ⟨(0, false), (1, true),  (2, false)⟩,
        ⟨(0, false), (1, false), (2, true)⟩,
        ⟨(0, false), (1, false), (2, false)⟩ ] }

theorem unsatNorm3CNF_wellFormed (pad : ℕ) : (unsatNorm3CNF pad).WellFormed pad := by
  refine ⟨le_max_left pad 3, by simp [unsatNorm3CNF], ?_, ?_, ?_⟩
  · intro c hc
    have h3 : 3 ≤ max pad 3 := le_max_right pad 3
    simp only [unsatNorm3CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by dsimp only [unsatNorm3CNF]; omega⟩
  · simp [unsatNorm3CNF]
  · exact ⟨⟨(0, true), (1, true), (2, true)⟩, _, rfl, ⟨rfl, rfl, rfl⟩⟩

private theorem mem_unsatNorm3CNF_clauses (pad : ℕ) (b0 b1 b2 : Bool) :
    (⟨(0, b0), (1, b1), (2, b2)⟩ : Norm3Clause) ∈ (unsatNorm3CNF pad).clauses := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [unsatNorm3CNF]

theorem unsatNorm3CNF_not_satisfiable (pad : ℕ) : ¬ (unsatNorm3CNF pad).Satisfiable := by
  rintro ⟨u, hu⟩
  have h0 : 0 < (unsatNorm3CNF pad).numVars := by
    change 0 < max pad 3; omega
  have h1 : 1 < (unsatNorm3CNF pad).numVars := by
    change 1 < max pad 3; omega
  have h2 : 2 < (unsatNorm3CNF pad).numVars := by
    change 2 < max pad 3; omega
  let c : Norm3Clause := ⟨(0, u ⟨0, h0⟩), (1, u ⟨1, h1⟩), (2, u ⟨2, h2⟩)⟩
  have hmem : c ∈ (unsatNorm3CNF pad).clauses :=
    mem_unsatNorm3CNF_clauses pad (u ⟨0, h0⟩) (u ⟨1, h1⟩) (u ⟨2, h2⟩)
  have hev := hu c hmem
  rcases hev with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl

/-- Sort three literals `(varIdx, compBit)` by variable index using a 3-comparator network. -/
def sort3Lit (a b c : ℕ × Bool) : Norm3Clause :=
  let p1 := if b.1 < a.1 then (b, a) else (a, b)
  let p2 := if c.1 < p1.2.1 then (c, p1.2) else (p1.2, c)
  let p3 := if p2.1.1 < p1.1.1 then (p2.1, p1.1) else (p1.1, p2.1)
  ⟨p3.1, p3.2, p2.2⟩

theorem sort3Lit_wellFormed {n : ℕ} {a b c : ℕ × Bool}
    (ha : a.1 < n) (hb : b.1 < n) (hc : c.1 < n)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    (sort3Lit a b c).WellFormed n := by
  rw [Norm3Clause.wellFormed_iff]
  dsimp only [sort3Lit]
  split_ifs <;> dsimp only [Prod.fst, Prod.snd] at * <;> exact ⟨by omega, by omega, by omega⟩

theorem sort3Lit_eval_iff {n : ℕ} (u : Fin n → Bool) (a b c : ℕ × Bool) :
    (sort3Lit a b c).eval u ↔
      (∃ h : a.1 < n, u ⟨a.1, h⟩ ≠ a.2) ∨
      (∃ h : b.1 < n, u ⟨b.1, h⟩ ≠ b.2) ∨
      (∃ h : c.1 < n, u ⟨c.1, h⟩ ≠ c.2) := by
  rw [Norm3Clause.eval_iff]
  dsimp only [sort3Lit]
  split_ifs <;> tauto

@[fun_prop]
theorem computableInPolyTime_sort3Lit :
    ComputableInPolyTime (fun x : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) =>
      sort3Lit x.1 x.2.1 x.2.2)
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool)))
      encNorm3Clause := by
  unfold sort3Lit
  fun_prop

/-- Deduplicated list of variable labels appearing in a CNF formula. -/
def cnfVarList (φ : CNF ℕ) : List ℕ :=
  (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))

theorem mem_cnfVarList_iff {φ : CNF ℕ} {v : ℕ} :
    v ∈ cnfVarList φ ↔ ∃ c ∈ φ, ∃ b, (v, b) ∈ c := by
  dsimp only [cnfVarList]
  rw [List.mem_eraseDupsBy_eq, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨⟨v', b⟩, hmem, rfl⟩ := List.mem_map.1 hv
    exact ⟨c, hc, b, hmem⟩
  · rintro ⟨c, hc, b, hmem⟩
    exact ⟨c, hc, List.mem_map.2 ⟨(v, b), hmem, rfl⟩⟩

theorem nodup_cnfVarList (φ : CNF ℕ) : (cnfVarList φ).Nodup :=
  List.nodup_eraseDupsBy_eq _

@[fun_prop]
theorem computableInPolyTime_cnfVarList :
    ComputableInPolyTime cnfVarList encCNF (encList encNat) := by
  unfold cnfVarList encCNF
  have hflat : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.flatMap fun c => c.map Prod.fst)
      (encList (encList (encPair encNat encBool))) (encList encNat) := by
    fun_prop
  exact ComputableInPolyTime.eraseDupsByWithInput hflat
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))

/-- Remap one exact-3 clause `c` to a strictly sorted `Norm3Clause` using `vars.idxOf`, flipping
polarity so `Norm3Clause.eval` matches `Clause.eval`. -/
def remapClause (vars : List ℕ) (c : Clause ℕ) : Norm3Clause :=
  let l0 := c.getD 0 (0, false)
  let l1 := c.getD 1 (0, false)
  let l2 := c.getD 2 (0, false)
  sort3Lit (vars.idxOf l0.1, !l0.2) (vars.idxOf l1.1, !l1.2) (vars.idxOf l2.1, !l2.2)

@[fun_prop]
theorem computableInPolyTime_remapClause :
    ComputableInPolyTime (fun p : List ℕ × Clause ℕ => remapClause p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      encNorm3Clause := by
  unfold remapClause
  have hl0 : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.2.getD 0 (0, false))
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encPair encNat encBool) :=
    (EUThreeSAT.computableInPolyTime_literalAt 0).comp (ComputableInPolyTime.snd _ _)
  have hl1 : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.2.getD 1 (0, false))
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encPair encNat encBool) :=
    (EUThreeSAT.computableInPolyTime_literalAt 1).comp (ComputableInPolyTime.snd _ _)
  have hl2 : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.2.getD 2 (0, false))
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encPair encNat encBool) :=
    (EUThreeSAT.computableInPolyTime_literalAt 2).comp (ComputableInPolyTime.snd _ _)
  fun_prop

/-- Normalize an arbitrary `CNF ℕ` into a well-formed `Norm3CNF` with at least `max pad 3`
variables, pairwise distinct strictly-sorted 3-clauses, and an all-complemented first clause. -/
def normalize3CNF (pad : ℕ) (φ : CNF ℕ) : Norm3CNF :=
  if EUThreeSAT.syntaxCheck φ then
    let vars := cnfVarList φ
    let k := vars.length
    let p := max pad 3
    let dummy : Norm3Clause := ⟨(k, true), (k + 1, true), (k + 2, true)⟩
    let mapped := (φ.map (remapClause vars)).eraseDupsBy (fun a b => decide (a = b))
    { numVars := k + p, clauses := dummy :: mapped }
  else
    unsatNorm3CNF pad

@[fun_prop]
theorem computableInPolyTime_normalize3CNF (pad : ℕ) :
    ComputableInPolyTime (normalize3CNF pad) encCNF encNorm3CNF := by
  unfold normalize3CNF
  have hmapped : ComputableInPolyTime
      (fun φ : CNF ℕ => (φ.map (remapClause (cnfVarList φ))).eraseDupsBy
        (fun a b => decide (a = b)))
      encCNF (encList encNorm3Clause) := by
    have hmap : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.map (remapClause (cnfVarList φ)))
        encCNF (encList encNorm3Clause) :=
      ComputableInPolyTime.mapWith computableInPolyTime_remapClause
        computableInPolyTime_cnfVarList
        (ComputableInPolyTime.id' (encIn := encCNF))
    exact ComputableInPolyTime.eraseDupsByWithInput hmap
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hthen : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let k := (cnfVarList φ).length
        let dummy : Norm3Clause := ⟨(k, true), (k + 1, true), (k + 2, true)⟩
        let mapped := (φ.map (remapClause (cnfVarList φ))).eraseDupsBy
          (fun a b => decide (a = b))
        Norm3CNF.mk (k + max pad 3) (dummy :: mapped))
      encCNF encNorm3CNF := by
    fun_prop
  exact ComputableInPolyTime.ite EUThreeSAT.computableInPolyTime_syntaxCheck hthen
    (ComputableInPolyTime.const (unsatNorm3CNF pad))

private theorem idxOf_lt_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (hx : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_of_mem hx

private theorem idxOf_ne_of_ne {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : l.idxOf x ≠ l.idxOf y := by
  intro heq
  have hx' : l[l.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := List.getElem_idxOf _
  have hy' : l[l.idxOf y]'(List.idxOf_lt_length_of_mem hy) = y := List.getElem_idxOf _
  apply hne
  rw [← hx', ← hy']
  congr 1

theorem normalize3CNF_wellFormed (pad : ℕ) (φ : CNF ℕ) :
    (normalize3CNF pad φ).WellFormed pad := by
  unfold normalize3CNF
  split_ifs with hsyn
  · have hex : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).1 hsyn
    let vars := cnfVarList φ
    let k := vars.length
    let p := max pad 3
    let dummy : Norm3Clause := ⟨(k, true), (k + 1, true), (k + 2, true)⟩
    let mapped := (φ.map (remapClause vars)).eraseDupsBy (fun a b => decide (a = b))
    have hmap_wf : ∀ c ∈ mapped, c.WellFormed k := by
      intro c hc
      rw [List.mem_eraseDupsBy_eq, List.mem_map] at hc
      obtain ⟨cl, hcl, rfl⟩ := hc
      obtain ⟨a, b, d, rfl, hab, hac, hbc⟩ := Clause.isExactThreeDistinct_iff.1 (hex cl hcl)
      have ha : a.1 ∈ vars := mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, a.2, by simp⟩
      have hb : b.1 ∈ vars := mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, b.2, by simp⟩
      have hd : d.1 ∈ vars := mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, d.2, by simp⟩
      dsimp only [remapClause]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact sort3Lit_wellFormed
        (idxOf_lt_of_mem ha) (idxOf_lt_of_mem hb) (idxOf_lt_of_mem hd)
        (idxOf_ne_of_ne ha hb hab) (idxOf_ne_of_ne ha hd hac) (idxOf_ne_of_ne hb hd hbc)
    have hdummy_notin : dummy ∉ mapped := by
      intro hmem
      have hwf := hmap_wf dummy hmem
      have : k < k := hwf.1.trans (hwf.2.1.trans hwf.2.2)
      omega
    refine ⟨by dsimp only [p, k]; omega, by simp, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · rw [Norm3Clause.wellFormed_iff]
        dsimp only [dummy, p, k]
        exact ⟨by omega, by omega, by omega⟩
      · have hwf := hmap_wf c hc'
        exact ⟨hwf.1, hwf.2.1, Nat.lt_add_right p hwf.2.2⟩
    · rw [List.nodup_cons]
      exact ⟨hdummy_notin, List.nodup_eraseDupsBy_eq _⟩
    · exact ⟨dummy, mapped, rfl, ⟨rfl, rfl, rfl⟩⟩
  · exact unsatNorm3CNF_wellFormed pad

theorem normalize3CNF_satisfiable_iff (pad : ℕ) (φ : CNF ℕ) :
    (normalize3CNF pad φ).Satisfiable ↔ φ ∈ EUThreeSAT := by
  unfold normalize3CNF
  split_ifs with hsyn
  · have hex : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).1 hsyn
    let vars := cnfVarList φ
    let k := vars.length
    let p := max pad 3
    let dummy : Norm3Clause := ⟨(k, true), (k + 1, true), (k + 2, true)⟩
    let mapped := (φ.map (remapClause vars)).eraseDupsBy (fun a b => decide (a = b))
    change Norm3CNF.Satisfiable ⟨k + p, dummy :: mapped⟩ ↔ φ.IsExactThreeDistinct ∧ φ.Satisfiable
    rw [and_iff_right hex]
    constructor
    · rintro ⟨u, hu⟩
      let σ : ℕ → Bool := fun v =>
        if h : vars.idxOf v < k then u ⟨vars.idxOf v, Nat.lt_add_right p h⟩ else false
      refine ⟨σ, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro cl hcl
      obtain ⟨a, b, d, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.1 (hex cl hcl)
      have hrem_mem : remapClause vars [a, b, d] ∈ dummy :: mapped :=
        List.mem_cons_of_mem _ (List.mem_eraseDupsBy_eq.2 (List.mem_map.2 ⟨[a, b, d], hcl, rfl⟩))
      have hev := hu _ hrem_mem
      dsimp only [remapClause] at hev
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hev
      rw [sort3Lit_eval_iff] at hev
      have ha : vars.idxOf a.1 < k :=
        idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, a.2, by simp⟩)
      have hb : vars.idxOf b.1 < k :=
        idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, b.2, by simp⟩)
      have hd : vars.idxOf d.1 < k :=
        idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, d.2, by simp⟩)
      rw [Clause.eval_eq_true_iff]
      rcases hev with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · refine ⟨a, by simp, ?_⟩
        dsimp only [σ]
        rw [dite_eq_left ha]
        cases ha2 : a.2 <;> cases hu1 : u ⟨vars.idxOf a.1, Nat.lt_add_right p ha⟩ <;> simp_all
      · refine ⟨b, by simp, ?_⟩
        dsimp only [σ]
        rw [dite_eq_left hb]
        cases hb2 : b.2 <;> cases hu1 : u ⟨vars.idxOf b.1, Nat.lt_add_right p hb⟩ <;> simp_all
      · refine ⟨d, by simp, ?_⟩
        dsimp only [σ]
        rw [dite_eq_left hd]
        cases hd2 : d.2 <;> cases hu1 : u ⟨vars.idxOf d.1, Nat.lt_add_right p hd⟩ <;> simp_all
    · rintro ⟨σ, hσ⟩
      let u : Fin (k + p) → Bool := fun i =>
        if h : i.1 < k then σ (vars[i.1]'h) else false
      refine ⟨u, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · left
        refine ⟨by dsimp only [dummy, p, k]; omega, ?_⟩
        dsimp only [u, dummy]
        simp
      · rw [List.mem_eraseDupsBy_eq, List.mem_map] at hc'
        obtain ⟨cl, hcl, rfl⟩ := hc'
        obtain ⟨a, b, d, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.1 (hex cl hcl)
        have hcl_eval := (CNF.eval_eq_true_iff σ φ).1 hσ [a, b, d] hcl
        rw [Clause.eval_eq_true_iff] at hcl_eval
        obtain ⟨lit, hlit_mem, hlit_ev⟩ := hcl_eval
        dsimp only [remapClause]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [sort3Lit_eval_iff]
        have ha : vars.idxOf a.1 < k :=
          idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, a.2, by simp⟩)
        have hb : vars.idxOf b.1 < k :=
          idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, b.2, by simp⟩)
        have hd : vars.idxOf d.1 < k :=
          idxOf_lt_of_mem (mem_cnfVarList_iff.2 ⟨[a, b, d], hcl, d.2, by simp⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit_mem
        rcases hlit_mem with rfl | rfl | rfl
        · left
          refine ⟨Nat.lt_add_right p ha, ?_⟩
          dsimp only [u]
          rw [dite_eq_left ha, List.getElem_idxOf, hlit_ev]
          cases lit.2 <;> decide
        · right; left
          refine ⟨Nat.lt_add_right p hb, ?_⟩
          dsimp only [u]
          rw [dite_eq_left hb, List.getElem_idxOf, hlit_ev]
          cases lit.2 <;> decide
        · right; right
          refine ⟨Nat.lt_add_right p hd, ?_⟩
          dsimp only [u]
          rw [dite_eq_left hd, List.getElem_idxOf, hlit_ev]
          cases lit.2 <;> decide
  · refine iff_of_false (unsatNorm3CNF_not_satisfiable pad) ?_
    intro hmem
    have htrue := (EUThreeSAT.syntaxCheck_iff φ).2 hmem.1
    exact hsyn htrue

/-- Convenience helper: any reduction from `EUThreeSAT` yields `PolyTimeReducible` from `ThreeSAT`
and `NPHard`. -/
theorem npHard_of_polyTimeReducible_EUThreeSAT {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (h : PolyTimeReducible encCNF enc EUThreeSAT L) : NPHard enc L :=
  EUThreeSAT_npHard.trans h

/-- Convenience helper: any reduction from `EUThreeSAT` yields `PolyTimeReducible` from `ThreeSAT`
(`ThreeSAT_npComplete`). -/
theorem polyTimeReducible_ThreeSAT_of_EUThreeSAT {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (h : PolyTimeReducible encCNF enc EUThreeSAT L) :
    PolyTimeReducible encCNF enc ThreeSAT L :=
  (EUThreeSAT_npHard encCNF ThreeSAT ThreeSAT_npComplete.1).trans h

/-- Convenience helper for promise problems: a promise reduction from `ofSet EUThreeSAT` yields
`PromiseProblem.NPHard`. -/
theorem promiseNPHard_of_EUThreeSAT {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α}
    (h : PromiseProblem.PolyTimeReducible encCNF enc (PromiseProblem.ofSet EUThreeSAT) Q) :
    PromiseProblem.NPHard enc Q :=
  (PromiseProblem.npHard_ofSet_iff.2 EUThreeSAT_npHard).trans h

end Normalization

/-! ### Reusable polynomial-time sparse-polynomial builders -/

section SparsePolyBuilders

/-- Drop zero-exponent entries from a variable-exponent list. -/
def cleanExps (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter fun p => decide (0 < p.2)

@[fun_prop]
theorem computableInPolyTime_cleanExps_unary :
    ComputableInPolyTime cleanExps (encList (encPair encUnary encUnary))
      (encList (encPair encUnary encUnary)) := by
  unfold cleanExps
  fun_prop

@[fun_prop]
theorem computableInPolyTime_cleanExps_binary :
    ComputableInPolyTime cleanExps (encList (encPair encUnary encNat))
      (encList (encPair encUnary encNat)) := by
  unfold cleanExps
  fun_prop

private theorem list_sum_map_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem expsToFinsupp_cleanExps (n : ℕ) (l : List (ℕ × ℕ)) :
    SparsePoly.expsToFinsupp n (cleanExps l) = SparsePoly.expsToFinsupp n l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    dsimp only [cleanExps]
    rw [List.filter_cons]
    by_cases hpos : 0 < e.2
    · simp only [hpos, decide_true, ↓reduceIte]
      rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons]
      exact congrArg _ ih
    · have he0 : e.2 = 0 := Nat.eq_zero_of_not_pos hpos
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [SparsePoly.expsToFinsupp_cons, he0]
      split_ifs
      · rw [Finsupp.single_zero, zero_add]
        exact ih
      · rw [zero_add]
        exact ih

theorem cleanExps_mem_pos {l : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ cleanExps l) :
    e ∈ l ∧ 0 < e.2 := by
  simpa [cleanExps] using he

theorem cleanExps_pairwise_lt {l : List (ℕ × ℕ)} (h : (l.map Prod.fst).Pairwise (· < ·)) :
    ((cleanExps l).map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => simp [cleanExps]
  | cons e es ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    dsimp only [cleanExps] at ih ⊢
    rw [List.filter_cons]
    split_ifs
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact h.1 p.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
    · exact ih h.2

/-- Terms of `(X a + X b) ^ d` (`sign = false`) or `(X a - X b) ^ d` (`sign = true`), where `a < b`,
indexed by `r ∈ {0, ..., d}`. -/
def binomTwoVarTerms (sign : Bool) (a b d : ℕ) : List (ℤ × List (ℕ × ℕ)) :=
  (List.range (d + 1)).map fun r =>
    let coeff : ℤ := if sign && decide (r % 2 = 1) then -(d.choose r : ℤ) else (d.choose r : ℤ)
    (coeff, cleanExps [(a, d - r), (b, r)])

@[fun_prop]
theorem computableInPolyTime_binomTwoVarTerms :
    ComputableInPolyTime
      (fun x : (Bool × ℕ) × (ℕ × ℕ) => binomTwoVarTerms x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encBool encUnary) (encPair encUnary encUnary))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold binomTwoVarTerms
  have hbody : ComputableInPolyTime
      (fun p : ((Bool × ℕ) × (ℕ × ℕ)) × ℕ =>
        let coeff : ℤ :=
          if p.1.1.1 && decide (p.2 % 2 = 1) then
            -(p.1.2.2.choose p.2 : ℤ)
          else
            (p.1.2.2.choose p.2 : ℤ)
        (coeff, cleanExps [(p.1.1.2, p.1.2.2 - p.2), (p.1.2.1, p.2)]))
      (encPair (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) encUnary)
      (encPair encIntBin (encList (encPair encUnary encUnary))) := by
    have hch : ComputableInPolyTime
        (fun p : ((Bool × ℕ) × (ℕ × ℕ)) × ℕ => (p.1.2.2.choose p.2 : ℤ))
        (encPair (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) encUnary)
        encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop))
    have hmod : ComputableInPolyTime
        (fun p : ((Bool × ℕ) × (ℕ × ℕ)) × ℕ => decide (p.2 % 2 = 1))
        (encPair (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) encUnary)
        encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_mod' (by fun_prop) (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const 1)
    fun_prop
  exact ComputableInPolyTime.mapWith hbody
    (ComputableInPolyTime.id' (encIn := encPair (encPair encBool encUnary)
      (encPair encUnary encUnary)))
    (by fun_prop)

theorem length_binomTwoVarTerms (sign : Bool) (a b d : ℕ) :
    (binomTwoVarTerms sign a b d).length = d + 1 := by
  simp [binomTwoVarTerms]

theorem mem_binomTwoVarTerms_vars {sign : Bool} {a b d : ℕ}
    {t : ℤ × List (ℕ × ℕ)} (ht : t ∈ binomTwoVarTerms sign a b d)
    {e : ℕ × ℕ} (he : e ∈ t.2) : e.1 = a ∨ e.1 = b := by
  rw [binomTwoVarTerms, List.mem_map] at ht
  obtain ⟨r, _, rfl⟩ := ht
  have hmem := (cleanExps_mem_pos he).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem toMvPolynomial_binomTwoVarTerms {R : Type*} [CommRing R]
    {n a b d : ℕ} (ha : a < n) (hb : b < n) (sign : Bool) :
    (⟨n, binomTwoVarTerms sign a b d⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
      (X ⟨a, ha⟩ + (if sign then -1 else 1) * X ⟨b, hb⟩ : MvPolynomial (Fin n) R) ^ d := by
  have hsum : (⟨n, binomTwoVarTerms sign a b d⟩ : SparsePoly ℤ).toMvPolynomial
      (Int.cast : ℤ → R) =
      ∑ r ∈ Finset.range (d + 1),
        (X ⟨a, ha⟩ : MvPolynomial (Fin n) R) ^ (d - r) *
          (((if sign then -1 else 1) * X ⟨b, hb⟩) ^ r) * (d.choose r : MvPolynomial (Fin n) R) := by
    have hlist : ∀ l : List ℕ,
        (⟨n, l.map fun r =>
          (if sign && decide (r % 2 = 1) then -(d.choose r : ℤ) else (d.choose r : ℤ),
            cleanExps [(a, d - r), (b, r)])⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
          (l.map fun r =>
            (X ⟨a, ha⟩ : MvPolynomial (Fin n) R) ^ (d - r) *
              (((if sign then -1 else 1) * X ⟨b, hb⟩) ^ r) *
              (d.choose r : MvPolynomial (Fin n) R)).sum := by
      intro l
      induction l with
      | nil =>
        rw [List.map_nil, List.map_nil, SparsePoly.toMvPolynomial_nil, List.sum_nil]
      | cons r rs ih =>
        rw [List.map_cons, SparsePoly.toMvPolynomial_cons, ih, List.map_cons, List.sum_cons]
        congr 1
        rw [SparsePoly.termToMvPolynomial_eq_monomial, expsToFinsupp_cleanExps,
          SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
          SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left ha, dite_eq_left hb]
        rw [← mul_one (Int.cast _ : R), ← MvPolynomial.C_mul_monomial,
          ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
        have hsign_pow : ((if sign then (-1 : MvPolynomial (Fin n) R) else 1) ^ r) =
            if sign && decide (r % 2 = 1) then -1 else 1 := by
          cases sign
          · simp
          · simp only [↓reduceIte, Bool.true_and]
            rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
            · have hm : (2 * k) % 2 = 0 := by omega
              simp [hm, pow_mul]
            · have hm : (2 * k + 1) % 2 = 1 := by omega
              simp [hm, pow_add, pow_mul]
        rw [mul_pow, hsign_pow]
        by_cases hs : sign && decide (r % 2 = 1)
        · simp only [hs, ↓reduceIte, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
          ring
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, map_natCast]
          ring
    rw [binomTwoVarTerms, hlist, list_sum_map_range]
  rw [hsum, add_comm (X ⟨a, ha⟩ : MvPolynomial (Fin n) R), add_pow]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Terms of `(X a + 1) ^ d` (`sign = false`) or `(X a - 1) ^ d` (`sign = true`), indexed by
`r ∈ {0, ..., d}` (where `r` is the exponent of `X a`). -/
def binomOneVarTerms (sign : Bool) (a d : ℕ) : List (ℤ × List (ℕ × ℕ)) :=
  (List.range (d + 1)).map fun r =>
    let coeff : ℤ :=
      if sign && decide ((d - r) % 2 = 1) then -(d.choose r : ℤ) else (d.choose r : ℤ)
    (coeff, cleanExps [(a, r)])

@[fun_prop]
theorem computableInPolyTime_binomOneVarTerms :
    ComputableInPolyTime
      (fun x : Bool × (ℕ × ℕ) => binomOneVarTerms x.1 x.2.1 x.2.2)
      (encPair encBool (encPair encUnary encUnary))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold binomOneVarTerms
  have hbody : ComputableInPolyTime
      (fun p : (Bool × (ℕ × ℕ)) × ℕ =>
        let coeff : ℤ :=
          if p.1.1 && decide ((p.1.2.2 - p.2) % 2 = 1) then
            -(p.1.2.2.choose p.2 : ℤ)
          else
            (p.1.2.2.choose p.2 : ℤ)
        (coeff, cleanExps [(p.1.2.1, p.2)]))
      (encPair (encPair encBool (encPair encUnary encUnary)) encUnary)
      (encPair encIntBin (encList (encPair encUnary encUnary))) := by
    have hch : ComputableInPolyTime
        (fun p : (Bool × (ℕ × ℕ)) × ℕ => (p.1.2.2.choose p.2 : ℤ))
        (encPair (encPair encBool (encPair encUnary encUnary)) encUnary)
        encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop))
    have hmod : ComputableInPolyTime
        (fun p : (Bool × (ℕ × ℕ)) × ℕ => decide ((p.1.2.2 - p.2) % 2 = 1))
        (encPair (encPair encBool (encPair encUnary encUnary)) encUnary)
        encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_mod' (by fun_prop) (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const 1)
    fun_prop
  exact ComputableInPolyTime.mapWith hbody
    (ComputableInPolyTime.id' (encIn := encPair encBool (encPair encUnary encUnary)))
    (by fun_prop)

theorem length_binomOneVarTerms (sign : Bool) (a d : ℕ) :
    (binomOneVarTerms sign a d).length = d + 1 := by
  simp [binomOneVarTerms]

theorem mem_binomOneVarTerms_vars {sign : Bool} {a d : ℕ}
    {t : ℤ × List (ℕ × ℕ)} (ht : t ∈ binomOneVarTerms sign a d)
    {e : ℕ × ℕ} (he : e ∈ t.2) : e.1 = a := by
  rw [binomOneVarTerms, List.mem_map] at ht
  obtain ⟨r, _, rfl⟩ := ht
  have hmem := (cleanExps_mem_pos he).1
  simp only [List.mem_singleton] at hmem
  rw [hmem]

theorem toMvPolynomial_binomOneVarTerms {R : Type*} [CommRing R]
    {n a d : ℕ} (ha : a < n) (sign : Bool) :
    (⟨n, binomOneVarTerms sign a d⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
      (X ⟨a, ha⟩ + (if sign then -1 else 1) : MvPolynomial (Fin n) R) ^ d := by
  have hlist : ∀ l : List ℕ,
      (⟨n, l.map fun r =>
        (if sign && decide ((d - r) % 2 = 1) then -(d.choose r : ℤ) else (d.choose r : ℤ),
          cleanExps [(a, r)])⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        (l.map fun r =>
          (X ⟨a, ha⟩ : MvPolynomial (Fin n) R) ^ r *
            ((if sign then (-1 : MvPolynomial (Fin n) R) else 1) ^ (d - r)) *
            (d.choose r : MvPolynomial (Fin n) R)).sum := by
    intro l
    induction l with
    | nil =>
      rw [List.map_nil, List.map_nil, SparsePoly.toMvPolynomial_nil, List.sum_nil]
    | cons r rs ih =>
      rw [List.map_cons, SparsePoly.toMvPolynomial_cons, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [SparsePoly.termToMvPolynomial_eq_monomial, expsToFinsupp_cleanExps,
        SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left ha]
      rw [← mul_one (Int.cast _ : R), ← MvPolynomial.C_mul_monomial,
        ← MvPolynomial.X_pow_eq_monomial]
      have hsign_pow : ((if sign then (-1 : MvPolynomial (Fin n) R) else 1) ^ (d - r)) =
          if sign && decide ((d - r) % 2 = 1) then -1 else 1 := by
        cases sign
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          rcases Nat.even_or_odd' (d - r) with ⟨k, hk | hk⟩
          · rw [hk]
            have hm : (2 * k) % 2 = 0 := by omega
            simp [hm, pow_mul]
          · rw [hk]
            have hm : (2 * k + 1) % 2 = 1 := by omega
            simp [hm, pow_add, pow_mul]
      rw [hsign_pow]
      by_cases hs : sign && decide ((d - r) % 2 = 1)
      · simp only [hs, ↓reduceIte, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
        ring
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, map_natCast]
        ring
  rw [binomOneVarTerms, hlist, list_sum_map_range, add_pow]

/-- Multiply every term in a list by an extra monomial factor `extra` (whose variable indices are
placed after each term's existing exponents). -/
def mulRightExpsTerms (extra : List (ℕ × ℕ)) (ts : List (ℤ × List (ℕ × ℕ))) :
    List (ℤ × List (ℕ × ℕ)) :=
  ts.map fun t => (t.1, t.2 ++ cleanExps extra)

@[fun_prop]
theorem computableInPolyTime_mulRightExpsTerms_unary :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℤ × List (ℕ × ℕ)) => mulRightExpsTerms p.1 p.2)
      (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold mulRightExpsTerms
  have hbody : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × (ℤ × List (ℕ × ℕ)) => (q.2.1, q.2.2 ++ cleanExps q.1))
      (encPair (encList (encPair encUnary encUnary))
        (encPair encIntBin (encList (encPair encUnary encUnary))))
      (encPair encIntBin (encList (encPair encUnary encUnary))) := by
    fun_prop
  exact ComputableInPolyTime.mapWith hbody
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

theorem toMvPolynomial_mulRightExpsTerms {R : Type*} [CommRing R]
    (n : ℕ) (extra : List (ℕ × ℕ)) (ts : List (ℤ × List (ℕ × ℕ))) :
    (⟨n, mulRightExpsTerms extra ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
      (⟨n, ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) *
        monomial (SparsePoly.expsToFinsupp n extra) (1 : R) := by
  have hexps_append : ∀ l₁ l₂ : List (ℕ × ℕ),
      SparsePoly.expsToFinsupp n (l₁ ++ l₂) =
        SparsePoly.expsToFinsupp n l₁ + SparsePoly.expsToFinsupp n l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [SparsePoly.expsToFinsupp_nil]
    | cons e es ih =>
      rw [List.cons_append, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons, ih,
        add_assoc]
  induction ts with
  | nil =>
    rw [mulRightExpsTerms, List.map_nil, SparsePoly.toMvPolynomial_nil, zero_mul]
  | cons t rest ih =>
    rw [mulRightExpsTerms, List.map_cons, SparsePoly.toMvPolynomial_cons,
      SparsePoly.toMvPolynomial_cons, add_mul]
    rw [show (⟨n, rest.map fun t => (t.1, t.2 ++ cleanExps extra)⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) =
        (⟨n, rest⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) *
          monomial (SparsePoly.expsToFinsupp n extra) 1 from ih]
    congr 1
    rw [SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.termToMvPolynomial_eq_monomial,
      hexps_append, expsToFinsupp_cleanExps, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Multiply every term in a list on the left by an extra monomial factor `extra` (whose variable
indices are placed before each term's existing exponents). -/
def mulLeftExpsTerms (extra : List (ℕ × ℕ)) (ts : List (ℤ × List (ℕ × ℕ))) :
    List (ℤ × List (ℕ × ℕ)) :=
  ts.map fun t => (t.1, cleanExps extra ++ t.2)

@[fun_prop]
theorem computableInPolyTime_mulLeftExpsTerms_unary :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℤ × List (ℕ × ℕ)) => mulLeftExpsTerms p.1 p.2)
      (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold mulLeftExpsTerms
  have hbody : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × (ℤ × List (ℕ × ℕ)) => (q.2.1, cleanExps q.1 ++ q.2.2))
      (encPair (encList (encPair encUnary encUnary))
        (encPair encIntBin (encList (encPair encUnary encUnary))))
      (encPair encIntBin (encList (encPair encUnary encUnary))) := by
    fun_prop
  exact ComputableInPolyTime.mapWith hbody
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

theorem length_mulLeftExpsTerms (extra : List (ℕ × ℕ)) (ts : List (ℤ × List (ℕ × ℕ))) :
    (mulLeftExpsTerms extra ts).length = ts.length := by
  simp [mulLeftExpsTerms]

theorem mem_mulLeftExpsTerms_iff {extra : List (ℕ × ℕ)} {ts : List (ℤ × List (ℕ × ℕ))}
    {t : ℤ × List (ℕ × ℕ)} :
    t ∈ mulLeftExpsTerms extra ts ↔ ∃ u ∈ ts, (u.1, cleanExps extra ++ u.2) = t := by
  simp [mulLeftExpsTerms]

theorem toMvPolynomial_mulLeftExpsTerms {R : Type*} [CommRing R]
    (n : ℕ) (extra : List (ℕ × ℕ)) (ts : List (ℤ × List (ℕ × ℕ))) :
    (⟨n, mulLeftExpsTerms extra ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
      monomial (SparsePoly.expsToFinsupp n extra) (1 : R) *
        (⟨n, ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) := by
  induction ts with
  | nil =>
    rw [mulLeftExpsTerms, List.map_nil, SparsePoly.toMvPolynomial_nil, mul_zero]
  | cons t rest ih =>
    rw [mulLeftExpsTerms, List.map_cons, SparsePoly.toMvPolynomial_cons,
      SparsePoly.toMvPolynomial_cons, mul_add]
    rw [show (⟨n, rest.map fun t => (t.1, cleanExps extra ++ t.2)⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) =
        monomial (SparsePoly.expsToFinsupp n extra) 1 *
          (⟨n, rest⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) from ih]
    congr 1
    rw [SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.termToMvPolynomial_eq_monomial,
      SparsePoly.expsToFinsupp_append, expsToFinsupp_cleanExps,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Multiply two term lists by taking their Cartesian product of coefficients and concatenating
their exponent lists. -/
def prodTerms (ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))) : List (ℤ × List (ℕ × ℕ)) :=
  ts₁.flatMap fun t₁ => ts₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

@[fun_prop]
theorem computableInPolyTime_prodTerms_unary :
    ComputableInPolyTime
      (fun p : List (ℤ × List (ℕ × ℕ)) × List (ℤ × List (ℕ × ℕ)) => prodTerms p.1 p.2)
      (encPair (encList (encPair encIntBin (encList (encPair encUnary encUnary))))
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold prodTerms
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hinner : ComputableInPolyTime
      (fun q : (ℤ × List (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) => (q.1.1 * q.2.1, q.1.2 ++ q.2.2))
      (encPair encT encT) encT := by
    have hmul : ComputableInPolyTime
        (fun q : (ℤ × List (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) => q.1.1 * q.2.1)
        (encPair encT encT) encIntBin :=
      ComputableInPolyTime.intBin_mul'
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have happ : ComputableInPolyTime
        (fun q : (ℤ × List (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) => q.1.2 ++ q.2.2)
        (encPair encT encT) (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.listAppend _).comp
        (ComputableInPolyTime.pair
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.pair hmul happ
  have hrow : ComputableInPolyTime
      (fun q : List (ℤ × List (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) =>
        q.1.map fun t₂ => (q.2.1 * t₂.1, q.2.2 ++ t₂.2))
      (encPair (encList encT) encT) (encList encT) :=
    ComputableInPolyTime.mapWith hinner
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.flatMapWith hrow
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

theorem length_prodTerms (ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))) :
    (prodTerms ts₁ ts₂).length = ts₁.length * ts₂.length := by
  induction ts₁ with
  | nil => simp [prodTerms]
  | cons a as ih =>
    rw [prodTerms, List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, add_comm]
    exact congrArg (· + ts₂.length) ih

theorem mem_prodTerms_iff {ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))} {t : ℤ × List (ℕ × ℕ)} :
    t ∈ prodTerms ts₁ ts₂ ↔ ∃ t₁ ∈ ts₁, ∃ t₂ ∈ ts₂, (t₁.1 * t₂.1, t₁.2 ++ t₂.2) = t := by
  simp [prodTerms]

theorem toMvPolynomial_prodTerms {R : Type*} [CommRing R]
    (n : ℕ) (ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))) :
    (⟨n, prodTerms ts₁ ts₂⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
      (⟨n, ts₁⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) *
        (⟨n, ts₂⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) := by
  induction ts₁ with
  | nil =>
    rw [prodTerms, List.flatMap_nil, SparsePoly.toMvPolynomial_nil, zero_mul]
  | cons t₁ rest₁ ih =>
    rw [prodTerms, List.flatMap_cons, SparsePoly.toMvPolynomial_append,
      SparsePoly.toMvPolynomial_cons, add_mul]
    rw [show (⟨n, rest₁.flatMap fun t₁ => ts₂.map fun t₂ =>
        (t₁.1 * t₂.1, t₁.2 ++ t₂.2)⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        (⟨n, rest₁⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) *
          (⟨n, ts₂⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) from ih]
    congr 1
    clear ih
    induction ts₂ with
    | nil =>
      rw [List.map_nil, SparsePoly.toMvPolynomial_nil, mul_zero]
    | cons t₂ rest₂ ih₂ =>
      rw [List.map_cons, SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_cons, mul_add,
        ih₂]
      congr 1
      rw [SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.termToMvPolynomial_eq_monomial,
        SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.expsToFinsupp_append,
        MvPolynomial.monomial_mul_monomial, Int.cast_mul]

/-- Evaluate `expsToFinsupp n l` at a variable index not appearing in `l`. -/
theorem expsToFinsupp_apply_of_not_mem (n : ℕ) {l : List (ℕ × ℕ)} {i : Fin n}
    (hi : ∀ e ∈ l, e.1 ≠ i.1) :
    SparsePoly.expsToFinsupp n l i = 0 := by
  induction l with
  | nil => simp [SparsePoly.expsToFinsupp_nil]
  | cons e es ih =>
    rw [SparsePoly.expsToFinsupp_cons, Finsupp.add_apply,
      ih (fun x hx => hi x (List.mem_cons_of_mem _ hx)), add_zero]
    have hne : e.1 ≠ i.1 := hi e (by simp)
    split_ifs with hlt
    · have hfin : i ≠ (⟨e.1, hlt⟩ : Fin n) := fun h => hne (congrArg Fin.val h).symm
      exact Finsupp.single_eq_of_ne hfin
    · rfl

/-- Evaluate `expsToFinsupp n l` at a variable index appearing in a strictly-sorted list `l`. -/
theorem expsToFinsupp_apply_of_mem (n : ℕ) {l : List (ℕ × ℕ)}
    (hsort : (l.map Prod.fst).Pairwise (· < ·)) {i : Fin n} {e : ℕ}
    (hmem : (i.1, e) ∈ l) :
    SparsePoly.expsToFinsupp n l i = e := by
  induction l with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hsort
    rw [SparsePoly.expsToFinsupp_cons, Finsupp.add_apply]
    rcases List.mem_cons.1 hmem with hpeq | htail
    · subst hpeq
      have hnot : ∀ q ∈ ps, q.1 ≠ i.1 := by
        intro q hq heq
        have hlt := hsort.1 q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)
        omega
      rw [dite_eq_left i.2, Finsupp.single_eq_same,
        expsToFinsupp_apply_of_not_mem n hnot, add_zero]
    · have hlt_head : p.1 < i.1 := hsort.1 i.1 (List.mem_map.2 ⟨(i.1, e), htail, rfl⟩)
      have hhead : (if h : p.1 < n then Finsupp.single ⟨p.1, h⟩ p.2 else 0) i = 0 := by
        split_ifs with hlt
        · exact Finsupp.single_eq_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega)
        · rfl
      rw [hhead, zero_add]
      exact ih hsort.2 htail

/-- Concatenate two canonical term lists whose monomial sets are disjoint. -/
theorem isCanonicalSparseRep_append {R : Type*} [CommSemiring R] {ι : ℤ → R} {n : ℕ}
    {ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))}
    (h₁ : (⟨n, ts₁⟩ : SparsePoly ℤ).IsCanonicalSparseRep R ι)
    (h₂ : (⟨n, ts₂⟩ : SparsePoly ℤ).IsCanonicalSparseRep R ι)
    (hdisj : ∀ t₁ ∈ ts₁, ∀ t₂ ∈ ts₂,
      SparsePoly.expsToFinsupp n t₁.2 ≠ SparsePoly.expsToFinsupp n t₂.2) :
    (⟨n, ts₁ ++ ts₂⟩ : SparsePoly ℤ).IsCanonicalSparseRep R ι := by
  rw [SparsePoly.isCanonicalSparseRep_iff] at h₁ h₂ ⊢
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases List.mem_append.1 ht with ht₁ | ht₂
    · exact h₁.1 t ht₁
    · exact h₂.1 t ht₂
  · rw [List.map_append, List.nodup_append]
    refine ⟨h₁.2, h₂.2, ?_⟩
    intro m₁ hm₁ m₂ hm₂ hEq
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 hm₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 hm₂
    exact hdisj t₁ ht₁ t₂ ht₂ hEq

/-- Canonicality of `prodTerms ts₁ ts₂` over an integral domain when all variables in `ts₁` lie
strictly below `cut` and all variables in `ts₂` lie in `[cut, n)`. -/
theorem isCanonicalSparseRep_prodTerms {R : Type*} [CommRing R] [IsDomain R] {n cut : ℕ}
    {ts₁ ts₂ : List (ℤ × List (ℕ × ℕ))}
    (h₁ : (⟨n, ts₁⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R))
    (h₂ : (⟨n, ts₂⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R))
    (hb₁ : ∀ t ∈ ts₁, ∀ e ∈ t.2, e.1 < cut)
    (hb₂ : ∀ t ∈ ts₂, ∀ e ∈ t.2, cut ≤ e.1) :
    (⟨n, prodTerms ts₁ ts₂⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
  rw [SparsePoly.isCanonicalSparseRep_iff] at h₁ h₂ ⊢
  have hpart : ∀ t₁ ∈ ts₁, ∀ t₂ ∈ ts₂, ∀ s₁ ∈ ts₁, ∀ s₂ ∈ ts₂,
      SparsePoly.expsToFinsupp n (t₁.2 ++ t₂.2) = SparsePoly.expsToFinsupp n (s₁.2 ++ s₂.2) →
      SparsePoly.expsToFinsupp n t₁.2 = SparsePoly.expsToFinsupp n s₁.2 ∧
      SparsePoly.expsToFinsupp n t₂.2 = SparsePoly.expsToFinsupp n s₂.2 := by
    intro t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq
    rw [SparsePoly.expsToFinsupp_append, SparsePoly.expsToFinsupp_append] at hEq
    constructor
    · ext i
      by_cases hi : i.1 < cut
      · have h0t := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₂ t₂ ht₂ e he; omega)
        have h0s := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₂ s₂ hs₂ e he; omega)
        have hAt := congrArg (fun f : Fin n →₀ ℕ => f i) hEq
        simp only [Finsupp.add_apply, h0t, h0s, add_zero] at hAt
        exact hAt
      · have h0t := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₁ t₁ ht₁ e he; omega)
        have h0s := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₁ s₁ hs₁ e he; omega)
        rw [h0t, h0s]
    · ext i
      by_cases hi : i.1 < cut
      · have h0t := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₂ t₂ ht₂ e he; omega)
        have h0s := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₂ s₂ hs₂ e he; omega)
        rw [h0t, h0s]
      · have h0t := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₁ t₁ ht₁ e he; omega)
        have h0s := expsToFinsupp_apply_of_not_mem n (i := i)
          (fun e he => by have := hb₁ s₁ hs₁ e he; omega)
        have hAt := congrArg (fun f : Fin n →₀ ℕ => f i) hEq
        simp only [Finsupp.add_apply, h0t, h0s, zero_add] at hAt
        exact hAt
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [prodTerms, List.mem_flatMap] at ht
    obtain ⟨t₁, ht₁, ht₂_mem⟩ := ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht₂_mem
    obtain ⟨hc₁, hbd₁, hp₁⟩ := h₁.1 t₁ ht₁
    obtain ⟨hc₂, hbd₂, hp₂⟩ := h₂.1 t₂ ht₂
    refine ⟨by rw [Int.cast_mul]; exact mul_ne_zero hc₁ hc₂, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hbd₁ e h
      · exact hbd₂ e h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨hp₁, hp₂, fun a ha b hb => ?_⟩
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 ha
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hb
      have := hb₁ t₁ ht₁ e₁ he₁
      have := hb₂ t₂ ht₂ e₂ he₂
      omega
  · dsimp only [prodTerms]
    have hnd₁ := h₁.2
    have hnd₂ := h₂.2
    clear h₁ h₂
    revert hpart
    induction ts₁ with
    | nil =>
      intro _
      simp
    | cons t₁ rest₁ ih =>
      intro hpart
      rw [List.map_cons, List.nodup_cons] at hnd₁
      rw [List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_map]
        have hfun : (fun x : ℤ × List (ℕ × ℕ) =>
            SparsePoly.expsToFinsupp n (t₁.2 ++ x.2)) =
            (fun m : Fin n →₀ ℕ => SparsePoly.expsToFinsupp n t₁.2 + m) ∘
              (fun x : ℤ × List (ℕ × ℕ) => SparsePoly.expsToFinsupp n x.2) := by
          ext x i
          simp [SparsePoly.expsToFinsupp_append]
        change (List.map (fun x : ℤ × List (ℕ × ℕ) =>
            SparsePoly.expsToFinsupp n (t₁.2 ++ x.2)) ts₂).Nodup
        rw [hfun, ← List.map_map]
        exact hnd₂.map (add_right_injective _)
      · exact ih (fun t ht => hb₁ t (List.mem_cons_of_mem _ ht)) hnd₁.2
          (fun a ha b hb c hc d hd =>
            hpart a (List.mem_cons_of_mem _ ha) b hb c (List.mem_cons_of_mem _ hc) d hd)
      · intro m₁ hm₁ m₂ hm₂ hEq
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm₁
        obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm₂
        obtain ⟨s₁, hs₁, hs₂_mem⟩ := List.mem_flatMap.1 hv
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.1 hs₂_mem
        have h1eq := (hpart t₁ (by simp) t₂ ht₂ s₁ (List.mem_cons_of_mem _ hs₁) s₂ hs₂ hEq).1
        exact hnd₁.1 (h1eq ▸ List.mem_map.2 ⟨s₁, hs₁, rfl⟩)

/-- Canonicality of `binomTwoVarTerms sign a b d` when `GoodBinomDeg R d` and `a < b < n`. -/
theorem isCanonicalSparseRep_binomTwoVarTerms {R : Type*} [CommRing R]
    {n a b d : ℕ} (ha : a < n) (hb : b < n) (hab : a < b) (hgood : GoodBinomDeg R d)
    (sign : Bool) :
    (⟨n, binomTwoVarTerms sign a b d⟩ : SparsePoly ℤ).IsCanonicalSparseRep R
      (Int.cast : ℤ → R) := by
  rw [SparsePoly.isCanonicalSparseRep_iff]
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [binomTwoVarTerms, List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    have hrle : r ≤ d := Nat.lt_succ_iff.1 (List.mem_range.1 hr)
    have hch : ((d.choose r : ℕ) : R) ≠ 0 := natCast_choose_ne_zero_of_goodBinomDeg hgood hrle
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · simpa using neg_ne_zero.2 hch
      · simpa using hch
    · intro e he
      have ⟨hmem, hpos⟩ := cleanExps_mem_pos he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨by omega, hpos⟩
    · exact cleanExps_pairwise_lt (by simp [hab])
  · rw [binomTwoVarTerms, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro r₁ hr₁ r₂ hr₂ hEq
    dsimp only [Function.comp_apply] at hEq
    rw [expsToFinsupp_cleanExps, expsToFinsupp_cleanExps] at hEq
    have hAt := congrArg (fun f : Fin n →₀ ℕ => f ⟨b, hb⟩) hEq
    simp only [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left ha, dite_eq_left hb, Finsupp.add_apply, Finsupp.single_eq_same] at hAt
    have hne : (⟨b, hb⟩ : Fin n) ≠ ⟨a, ha⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp only [Finsupp.single_eq_of_ne hne, zero_add] at hAt
    exact hAt

/-- Canonicality of `binomOneVarTerms sign a d` when `GoodBinomDeg R d` and `a < n`. -/
theorem isCanonicalSparseRep_binomOneVarTerms {R : Type*} [CommRing R]
    {n a d : ℕ} (ha : a < n) (hgood : GoodBinomDeg R d) (sign : Bool) :
    (⟨n, binomOneVarTerms sign a d⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
  rw [SparsePoly.isCanonicalSparseRep_iff]
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [binomOneVarTerms, List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    have hrle : r ≤ d := Nat.lt_succ_iff.1 (List.mem_range.1 hr)
    have hch : ((d.choose r : ℕ) : R) ≠ 0 := natCast_choose_ne_zero_of_goodBinomDeg hgood hrle
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · simpa using neg_ne_zero.2 hch
      · simpa using hch
    · intro e he
      have ⟨hmem, hpos⟩ := cleanExps_mem_pos he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      exact ⟨ha, hpos⟩
    · exact cleanExps_pairwise_lt (by simp)
  · rw [binomOneVarTerms, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro r₁ hr₁ r₂ hr₂ hEq
    dsimp only [Function.comp_apply] at hEq
    rw [expsToFinsupp_cleanExps, expsToFinsupp_cleanExps] at hEq
    have hAt := congrArg (fun f : Fin n →₀ ℕ => f ⟨a, ha⟩) hEq
    simp only [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left ha, Finsupp.single_eq_same] at hAt
    exact hAt

/-- Canonicality of `mulLeftExpsTerms extra ts` when `extra` is strictly sorted with all indices
strictly below every index in `ts`. -/
theorem isCanonicalSparseRep_mulLeftExpsTerms {R : Type*} [CommSemiring R] {ι : ℤ → R}
    {n cut : ℕ} {extra : List (ℕ × ℕ)} {ts : List (ℤ × List (ℕ × ℕ))}
    (hts : (⟨n, ts⟩ : SparsePoly ℤ).IsCanonicalSparseRep R ι)
    (hextra_lt : ∀ e ∈ extra, e.1 < cut ∧ e.1 < n)
    (hextra_sort : (extra.map Prod.fst).Pairwise (· < ·))
    (hts_ge : ∀ t ∈ ts, ∀ e ∈ t.2, cut ≤ e.1) :
    (⟨n, mulLeftExpsTerms extra ts⟩ : SparsePoly ℤ).IsCanonicalSparseRep R ι := by
  rw [SparsePoly.isCanonicalSparseRep_iff] at hts ⊢
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [mulLeftExpsTerms, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨hc, hbd, hp⟩ := hts.1 u hu
    refine ⟨hc, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · have ⟨hmem, hpos⟩ := cleanExps_mem_pos h
        exact ⟨(hextra_lt e hmem).2, hpos⟩
      · exact hbd e h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨cleanExps_pairwise_lt hextra_sort, hp, fun a ha b hb => ?_⟩
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 ha
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hb
      have := (hextra_lt e₁ (cleanExps_mem_pos he₁).1).1
      have := hts_ge u hu e₂ he₂
      omega
  · rw [mulLeftExpsTerms, List.map_map]
    have hfun : (fun t : ℤ × List (ℕ × ℕ) =>
        SparsePoly.expsToFinsupp n (cleanExps extra ++ t.2)) =
        (fun m : Fin n →₀ ℕ => SparsePoly.expsToFinsupp n extra + m) ∘
          (fun t : ℤ × List (ℕ × ℕ) => SparsePoly.expsToFinsupp n t.2) := by
      ext t i
      simp [SparsePoly.expsToFinsupp_append, expsToFinsupp_cleanExps]
    change (List.map (fun t : ℤ × List (ℕ × ℕ) =>
        SparsePoly.expsToFinsupp n (cleanExps extra ++ t.2)) ts).Nodup
    rw [hfun, ← List.map_map]
    exact hts.2.map (add_right_injective _)

/-- Exact binomial expansion in prime characteristic `p` for `d = p ^ k - 1`:
`((p ^ k - 1).choose r : R) = (-1) ^ r` for every `r ≤ p ^ k - 1`. -/
theorem natCast_choose_pow_sub_one_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (k : ℕ) {r : ℕ} (hr : r ≤ p ^ k - 1) :
    (((p ^ k - 1).choose r : ℕ) : R) = (-1 : R) ^ r := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpoly : ((Polynomial.X + 1 : Polynomial R) ^ (p ^ k - 1)) =
      ∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i := by
    have hmul : (Polynomial.X + 1 : Polynomial R) *
        (∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i) =
        (Polynomial.X + 1 : Polynomial R) ^ (p ^ k) := by
      have hgeom : (Polynomial.X + 1 : Polynomial R) *
          (∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i) =
          1 + Polynomial.C ((-1 : R) ^ (p ^ k - 1)) * Polynomial.X ^ (p ^ k) := by
        have hstep : ∀ m : ℕ, (Polynomial.X + 1 : Polynomial R) *
            (∑ i ∈ Finset.range (m + 1), Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i) =
            1 + Polynomial.C ((-1 : R) ^ m) * Polynomial.X ^ (m + 1) := by
          intro m
          induction m with
          | zero => simp [add_comm]
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            simp only [pow_succ, map_mul, map_neg, map_one]
            ring
        have hsub : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel hpk
        simpa [hsub] using hstep (p ^ k - 1)
      have hsign : ((-1 : R) ^ (p ^ k - 1)) = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · have hneg1 : (-1 : R) = 1 := by
            have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
            have : (1 : R) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
            exact eq_of_sub_eq_zero (by linear_combination -this)
          rw [hneg1, one_pow]
        · have heven : Even (p ^ k - 1) := by
            have hp_odd : Odd p := Nat.odd_iff.2 hodd
            have hpk_odd : Odd (p ^ k) := hp_odd.pow
            obtain ⟨t, ht⟩ := hpk_odd
            exact ⟨t, by omega⟩
          exact heven.neg_one_pow
      rw [hgeom, hsign, map_one, one_mul, add_comm]
      have : Fact p.Prime := ⟨hp⟩
      simpa [one_pow] using (add_pow_char_pow (Polynomial.X : Polynomial R) 1 p k).symm
    have hmul' : (Polynomial.X + 1 : Polynomial R) *
        (Polynomial.X + 1 : Polynomial R) ^ (p ^ k - 1) =
        (Polynomial.X + 1 : Polynomial R) *
          (∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i) := by
      rw [hmul, ← pow_succ', Nat.sub_add_cancel hpk]
    have hmonic : (Polynomial.X + 1 : Polynomial R).Monic := Polynomial.monic_X_add_C 1
    exact hmonic.isRegular.left hmul'
  have hcoeff := congrArg (fun f : Polynomial R => f.coeff r) hpoly
  have hlhs : ((Polynomial.X + 1 : Polynomial R) ^ (p ^ k - 1)).coeff r =
      (((p ^ k - 1).choose r : ℕ) : R) := by
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r]
    · simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_X_pow_mul', le_refl,
        Nat.sub_self, ↓reduceIte, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_zero]
    · intro i _ hir
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
      simp [Ne.symm hir]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hrhs : (∑ i ∈ Finset.range (p ^ k),
      Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i).coeff r = (-1 : R) ^ r := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro i _ hir
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [Ne.symm hir]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

end SparsePolyBuilders

/-! ### Lifting `SparsePoly ℤ` reductions to direct ring encodings `SparsePoly R` -/

section RingEncodingLift

/-- Mapping `SparsePoly ℤ → SparsePoly R` via a polynomial-time `Int.cast` is polynomial-time under
unary-exponent encodings. -/
@[fun_prop]
theorem computableInPolyTime_sparsePoly_map_unary {R : Type} {encR : R ↪ List Bool}
    [CommRing R] (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    ComputableInPolyTime (SparsePoly.map (Int.cast : ℤ → R))
      (encSparsePolyUnary ℤ encIntBin) (encSparsePolyUnary R encR) := by
  have hvars : ComputableInPolyTime (fun p : SparsePoly ℤ => p.numVars)
      (encSparsePolyUnary ℤ encIntBin) encUnary :=
    encSparsePolyUnary_numVars_polyTime ℤ encIntBin ComputableInPolyTime.id'
  have hterms0 : ComputableInPolyTime (fun p : SparsePoly ℤ => p.terms)
      (encSparsePolyUnary ℤ encIntBin)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) :=
    encSparsePolyUnary_terms_polyTime ℤ encIntBin ComputableInPolyTime.id'
  have hterm : ComputableInPolyTime
      (fun q : Unit × (ℤ × List (ℕ × ℕ)) => ((q.2.1 : R), q.2.2))
      (encPair encUnit (encPair encIntBin (encList (encPair encUnary encUnary))))
      (encPair encR (encList (encPair encUnary encUnary))) :=
    ComputableInPolyTime.pair
      (hcast.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hterms : ComputableInPolyTime
      (fun p : SparsePoly ℤ => p.terms.map fun t => ((t.1 : R), t.2))
      (encSparsePolyUnary ℤ encIntBin)
      (encList (encPair encR (encList (encPair encUnary encUnary)))) :=
    ComputableInPolyTime.mapWith hterm (ComputableInPolyTime.const ()) hterms0
  exact encSparsePolyUnary_mk_polyTime R encR hvars hterms

/-- Mapping `SparsePoly ℤ → SparsePoly R` via a polynomial-time `Int.cast` is polynomial-time under
binary-exponent encodings. -/
@[fun_prop]
theorem computableInPolyTime_sparsePoly_map_binary {R : Type} {encR : R ↪ List Bool}
    [CommRing R] (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    ComputableInPolyTime (SparsePoly.map (Int.cast : ℤ → R))
      (encSparsePolyBinary ℤ encIntBin) (encSparsePolyBinary R encR) := by
  have hvars : ComputableInPolyTime (fun p : SparsePoly ℤ => p.numVars)
      (encSparsePolyBinary ℤ encIntBin) encUnary :=
    encSparsePolyBinary_numVars_polyTime ℤ encIntBin ComputableInPolyTime.id'
  have hterms0 : ComputableInPolyTime (fun p : SparsePoly ℤ => p.terms)
      (encSparsePolyBinary ℤ encIntBin)
      (encList (encPair encIntBin (encList (encPair encUnary encNat)))) :=
    encSparsePolyBinary_terms_polyTime ℤ encIntBin ComputableInPolyTime.id'
  have hterm : ComputableInPolyTime
      (fun q : Unit × (ℤ × List (ℕ × ℕ)) => ((q.2.1 : R), q.2.2))
      (encPair encUnit (encPair encIntBin (encList (encPair encUnary encNat))))
      (encPair encR (encList (encPair encUnary encNat))) :=
    ComputableInPolyTime.pair
      (hcast.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hterms : ComputableInPolyTime
      (fun p : SparsePoly ℤ => p.terms.map fun t => ((t.1 : R), t.2))
      (encSparsePolyBinary ℤ encIntBin)
      (encList (encPair encR (encList (encPair encUnary encNat)))) :=
    ComputableInPolyTime.mapWith hterm (ComputableInPolyTime.const ()) hterms0
  exact encSparsePolyBinary_mk_polyTime R encR hvars hterms

/-- Lift any `PolyTimeReducible` target on `ETsparseSet R Int.cast` to direct `ETsparseSet R id`. -/
theorem polyTimeReducible_ETsparseSet_direct {R : Type} {encR : R ↪ List Bool} [CommRing R]
    (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible (encPolyNatUnary ℤ encIntBin) (encPolyNatUnary R encR)
      (ETsparseSet R (Int.cast : ℤ → R)) (ETsparseSet R id) := by
  refine ⟨fun x => (x.1.map Int.cast, x.2), by fun_prop, fun x => ?_⟩
  rw [mem_ETsparseSet_iff, mem_ETsparseSet_iff, SparsePoly.map_toMvPolynomial]
  rfl

/-- Lift `HomogeneousETsparseSet R Int.cast` to direct `HomogeneousETsparseSet R id`. -/
theorem polyTimeReducible_HomogeneousETsparseSet_direct {R : Type} {encR : R ↪ List Bool}
    [CommRing R] (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible (encPolyNatUnary ℤ encIntBin) (encPolyNatUnary R encR)
      (HomogeneousETsparseSet R (Int.cast : ℤ → R)) (HomogeneousETsparseSet R id) := by
  refine ⟨fun x => (x.1.map Int.cast, x.2), by fun_prop, fun x => ?_⟩
  rw [mem_HomogeneousETsparseSet_iff, mem_HomogeneousETsparseSet_iff,
    mem_ETsparseSet_iff, mem_ETsparseSet_iff, SparsePoly.map_toMvPolynomial]
  rfl

/-- Lift `SETsparseSet R Int.cast` to direct `SETsparseSet R id`. -/
theorem polyTimeReducible_SETsparseSet_direct {R : Type} {encR : R ↪ List Bool} [CommRing R]
    (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible (encPolyNatUnary ℤ encIntBin) (encPolyNatUnary R encR)
      (SETsparseSet R (Int.cast : ℤ → R)) (SETsparseSet R id) := by
  refine ⟨fun x => (x.1.map Int.cast, x.2), by fun_prop, fun x => ?_⟩
  rw [mem_SETsparseSet_iff, mem_SETsparseSet_iff, SparsePoly.map_toMvPolynomial]
  rfl

/-- Lift `ETsupportSet R Int.cast` to direct `ETsupportSet R id` (binary exponents). -/
theorem polyTimeReducible_ETsupportSet_direct_binary {R : Type} {encR : R ↪ List Bool}
    [CommRing R] (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible (encPolyNatBinary ℤ encIntBin) (encPolyNatBinary R encR)
      (ETsupportSet R (Int.cast : ℤ → R)) (ETsupportSet R id) := by
  refine ⟨fun x => (x.1.map Int.cast, x.2), by fun_prop, fun x => ?_⟩
  rw [mem_ETsupportSet_iff, mem_ETsupportSet_iff]
  change (∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
      IsUnit A.det ∧ polySupport (linearSubst A (x.1.toMvPolynomial Int.cast)) ≤ x.2) ↔
    ∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
      IsUnit A.det ∧ polySupport (linearSubst A ((x.1.map Int.cast).toMvPolynomial id)) ≤ x.2
  rw [SparsePoly.map_toMvPolynomial]
  rfl

/-- Lift `ETsupportSet R Int.cast` to direct `ETsupportSet R id` (unary exponents). -/
theorem polyTimeReducible_ETsupportSet_direct_unary {R : Type} {encR : R ↪ List Bool}
    [CommRing R] (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible (encPolyNatUnary ℤ encIntBin) (encPolyNatUnary R encR)
      (ETsupportSet R (Int.cast : ℤ → R)) (ETsupportSet R id) := by
  refine ⟨fun x => (x.1.map Int.cast, x.2), by fun_prop, fun x => ?_⟩
  rw [mem_ETsupportSet_iff, mem_ETsupportSet_iff]
  change (∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
      IsUnit A.det ∧ polySupport (linearSubst A (x.1.toMvPolynomial Int.cast)) ≤ x.2) ↔
    ∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
      IsUnit A.det ∧ polySupport (linearSubst A ((x.1.map Int.cast).toMvPolynomial id)) ≤ x.2
  rw [SparsePoly.map_toMvPolynomial]
  rfl

end RingEncodingLift

/-! ### Approximation-to-decision bridge (for Corollaries 1.1 and 1.2) -/

section ApproxHardnessBridge

/-- **Approximation-to-decision bridge (Corollaries 1.1 & 1.2)**: if for a smaller parameter
`ε' ∈ (0, ε)` there is a polynomial-time canonical gap reduction from `EUThreeSAT` producing
instances `(p, s₀)` with `s := S(p) = p.terms.length ≥ 2`, `s₀ ≥ 1`, `opt p ≤ s₀` on yes-instances,
and `opt p ≥ s^(1/3 - ε') * s₀` on no-instances, then any polynomial-time
`s^(1/3 - ε)`-approximation algorithm for `opt` implies `P = NP` for every encoding. -/
theorem P_eq_NP_of_isMinApprox_of_canonicalGapReduction
    {R : Type*} [CommRing R] (ι : ℤ → R)
    (opt : SparsePoly ℤ → ℕ) {ε ε' : ℝ}
    (hε'lt : ε' < ε) (hε : ε < (1 : ℝ) / 3)
    (red : CNF ℕ → SparsePoly ℤ × ℕ)
    (hred_pt : ComputableInPolyTime red encCNF (encPolyNatUnary ℤ encIntBin))
    (hred_canon : ∀ φ, (red φ).1.IsCanonicalSparseRep R ι)
    (hred_s : ∀ φ, 2 ≤ polySparsity ((red φ).1.toMvPolynomial ι))
    (hred_s0 : ∀ φ, 1 ≤ (red φ).2)
    (hred_yes : ∀ φ, φ ∈ EUThreeSAT → opt (red φ).1 ≤ (red φ).2)
    (hred_no : ∀ φ, φ ∉ EUThreeSAT →
      ((polySparsity ((red φ).1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε')) * ((red φ).2 : ℝ) ≤
        (opt (red φ).1 : ℝ))
    (alg : SparsePoly ℤ → ℕ)
    (halg_pt : ComputableInPolyTime alg encIntSparsePolyUnary encNat)
    (halg_approx : IsMinApprox opt
      (fun p => (polySparsity (p.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) alg) :
    ∀ (α : Type) (enc : α ↪ List Bool), P enc = NP enc := by
  have hlo : (1 : ℝ) / 3 - ε < (1 : ℝ) / 3 - ε' := by linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast this
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.2 hq_pos
    have ha_cast : (a : ℝ) = (q.num : ℝ) := by
      dsimp only [a]
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [Rat.cast_def, ha_cast]
  have hab1 : (1 : ℝ) / 3 - ε < (a : ℝ) / (b : ℝ) := hq_eq ▸ hq1
  have hab2 : (a : ℝ) / (b : ℝ) < (1 : ℝ) / 3 - ε' := hq_eq ▸ hq2
  let decider : CNF ℕ → Bool := fun φ =>
    let inst := red φ
    let s := inst.1.terms.length
    decide ((alg inst.1) ^ b < s ^ a * inst.2 ^ b)
  have hdec_pt : ComputableInPolyTime decider encCNF encBool := by
    unfold decider
    have hred1 : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).1) encCNF
        (encSparsePolyUnary ℤ encIntBin) :=
      (ComputableInPolyTime.fst _ _).comp hred_pt
    have hterms0 : ComputableInPolyTime (fun p : SparsePoly ℤ => p.terms)
        (encSparsePolyUnary ℤ encIntBin)
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by fun_prop
    have hterms : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).1.terms) encCNF
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) :=
      hterms0.comp hred1
    have hlen0 : ComputableInPolyTime (List.length : List (ℤ × List (ℕ × ℕ)) → ℕ)
        (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) encUnary := by fun_prop
    have hs_bin : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).1.terms.length) encCNF encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hlen0.comp hterms)
    have halg_comp : ComputableInPolyTime (fun φ : CNF ℕ => alg (red φ).1) encCNF encNat :=
      halg_pt.comp hred1
    have hs0_comp : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).2) encCNF encNat :=
      (ComputableInPolyTime.snd _ _).comp hred_pt
    have hlhs : ComputableInPolyTime (fun φ : CNF ℕ => (alg (red φ).1) ^ b) encCNF encNat :=
      ComputableInPolyTime.binary_pow' halg_comp (ComputableInPolyTime.const b)
    have hrhs1 : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).1.terms.length ^ a)
        encCNF encNat :=
      ComputableInPolyTime.binary_pow' hs_bin (ComputableInPolyTime.const a)
    have hrhs2 : ComputableInPolyTime (fun φ : CNF ℕ => (red φ).2 ^ b) encCNF encNat :=
      ComputableInPolyTime.binary_pow' hs0_comp (ComputableInPolyTime.const b)
    exact ComputableInPolyTime.binary_lt' hlhs (ComputableInPolyTime.binary_mul' hrhs1 hrhs2)
  have hdec_spec : ∀ φ : CNF ℕ, decider φ = true ↔ φ ∈ EUThreeSAT := by
    intro φ
    dsimp only [decider]
    rw [decide_eq_true_eq]
    set p := (red φ).1
    set s₀ := (red φ).2
    have hs_eq : polySparsity (p.toMvPolynomial ι) = p.terms.length :=
      (hred_canon φ).card_support_eq_length
    set s := p.terms.length
    have hs_ge2 : 2 ≤ s := hs_eq ▸ hred_s φ
    have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hs0_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (hred_s0 φ)
    have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hpow_rpow : ((s : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b = (s : ℝ) ^ a := by
      rw [← Real.rpow_natCast _ b, ← Real.rpow_mul hs_pos.le, div_mul_cancel₀ _ hb_real.ne',
        Real.rpow_natCast]
    constructor
    · intro hlt
      by_contra hno
      have hge_opt : ((s : ℝ) ^ ((1 : ℝ) / 3 - ε')) * (s₀ : ℝ) ≤ (opt p : ℝ) := by
        have h0 := hred_no φ hno
        change ((polySparsity (p.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε')) * (s₀ : ℝ) ≤
          (opt p : ℝ) at h0
        rwa [hs_eq] at h0
      have hge_alg : (opt p : ℝ) ≤ (alg p : ℝ) := (isMinApprox_iff.1 halg_approx p).1
      have hstrict : (s : ℝ) ^ ((a : ℝ) / (b : ℝ)) < (s : ℝ) ^ ((1 : ℝ) / 3 - ε') :=
        Real.rpow_lt_rpow_of_exponent_lt hs_gt1 hab2
      have hmul_strict : (s : ℝ) ^ ((a : ℝ) / (b : ℝ)) * (s₀ : ℝ) < (alg p : ℝ) :=
        (mul_lt_mul_of_pos_right hstrict hs0_pos).trans_le (hge_opt.trans hge_alg)
      have hpow_strict : ((s : ℝ) ^ ((a : ℝ) / (b : ℝ)) * (s₀ : ℝ)) ^ b < (alg p : ℝ) ^ b :=
        pow_lt_pow_left₀ hmul_strict (by positivity) hb_pos.ne'
      rw [mul_pow, hpow_rpow] at hpow_strict
      have hlt_real : ((alg p : ℝ) ^ b) < (s : ℝ) ^ a * (s₀ : ℝ) ^ b := by exact_mod_cast hlt
      linarith
    · intro hyes
      have hle_opt : (opt p : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hred_yes φ hyes
      have hle_alg : (alg p : ℝ) ≤ ((s : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (opt p : ℝ) := by
        have h0 := (isMinApprox_iff.1 halg_approx p).2
        rwa [hs_eq] at h0
      have hstrict : (s : ℝ) ^ ((1 : ℝ) / 3 - ε) < (s : ℝ) ^ ((a : ℝ) / (b : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hs_gt1 hab1
      have hmul_strict : (alg p : ℝ) < (s : ℝ) ^ ((a : ℝ) / (b : ℝ)) * (s₀ : ℝ) := by
        calc (alg p : ℝ)
            ≤ (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (opt p : ℝ) := hle_alg
          _ ≤ (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hle_opt (by positivity)
          _ < (s : ℝ) ^ ((a : ℝ) / (b : ℝ)) * (s₀ : ℝ) :=
              mul_lt_mul_of_pos_right hstrict hs0_pos
      have hpow_strict : (alg p : ℝ) ^ b < ((s : ℝ) ^ ((a : ℝ) / (b : ℝ)) * (s₀ : ℝ)) ^ b :=
        pow_lt_pow_left₀ hmul_strict (by positivity) hb_pos.ne'
      rw [mul_pow, hpow_rpow] at hpow_strict
      exact_mod_cast hpow_strict
  have hmemP : EUThreeSAT ∈ P encCNF := ⟨decider, hdec_pt, fun φ => (hdec_spec φ).symm⟩
  intro α enc
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P hmemP enc

end ApproxHardnessBridge

end Papers.arxiv_2410_12251
