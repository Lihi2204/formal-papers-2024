module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.QBF.Blocks
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Membership
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Tableau
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# $\Sigma_{2n+1}$-3SAT and Its $\Sigma_{2n+1}^P$-Completeness

This module defines prenex quantified 3-CNF Boolean formulas (`Prenex3CNF`) with `2 * n + 1`
alternating quantifier blocks starting existentially ($\exists \vec{x}_0 \forall \vec{x}_1 \cdots
\exists \vec{x}_{2n} \, \varphi$, where $\varphi$ is a 3-CNF) and proves that `SigmaThreeSAT n`
is $\Sigma_{2n+1}^P$-complete (Stockmeyer 1976; Wrathall 1976), used as the source problem in the
hardness reduction of Section 4.2 of `arXiv:2401.05585`.

## Main definitions

* `Papers.arxiv_2401_05585.Prenex3CNF`: prenex quantifier blocks paired with a CNF matrix.
* `Papers.arxiv_2401_05585.encPrenex3CNF`: binary encoding of `Prenex3CNF`.
* `Papers.arxiv_2401_05585.Prenex3CNF.WellFormed`: `k` pairwise-disjoint variable blocks binding
  all variables of a 3-CNF matrix.
* `Papers.arxiv_2401_05585.Prenex3CNF.eval`: Boolean truth evaluation under alternating
  quantifiers starting existentially.
* `Papers.arxiv_2401_05585.SigmaThreeSAT`: the language of true well-formed `2 * n + 1`-block
  prenex 3-CNF formulas.

## Main results

* `Papers.arxiv_2401_05585.sigmaThreeSAT_mem_SigmaP`:
  `SigmaThreeSAT n ∈ SigmaP (2 * n + 1) encPrenex3CNF`.
* `Papers.arxiv_2401_05585.sigmaThreeSAT_sigmaPHard`:
  `SigmaPHard (2 * n + 1) encPrenex3CNF (SigmaThreeSAT n)`.
* `Papers.arxiv_2401_05585.sigmaThreeSAT_sigmaPComplete`:
  `SigmaPComplete (2 * n + 1) encPrenex3CNF (SigmaThreeSAT n)`.

## References

* L. J. Stockmeyer, *The polynomial-time hierarchy*, Theoretical Computer Science 3 (1976), 1–22.
* C. Wrathall, *Complete sets and the polynomial-time hierarchy*, Theoretical Computer Science 3
  (1976), 23–33.
* T. Ban Kirigin, J. Comer, M. Kanovich, A. Scedrov, C. Talcott, *Technical Report: Time-Bounded
  Resilience*, arXiv:2401.05585 (2024), Section 4.2.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Complexity Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM
open ComputableInPolyTime TQBF QuantifiedSAT

/-! ### Prenex 3-CNF formulas -/

/-- A prenex Boolean formula with variable blocks `blocks` (outermost first) and a CNF matrix
`clauses`. -/
@[ext]
structure Prenex3CNF where
  /-- Alternating variable blocks in outermost-first order. -/
  blocks : List (List ℕ)
  /-- Conjunctive normal form matrix over `ℕ` variables. -/
  clauses : CNF ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of a `Prenex3CNF`: framed list of framed blocks of binary variable IDs,
paired with `encCNF` for the matrix. -/
enc_structure encPrenex3CNF : Prenex3CNF where
  blocks : (encList (encList encNat)),
  clauses : encCNF

attribute [scoped fun_prop] encPrenex3CNF_blocks_polyTime encPrenex3CNF_clauses_polyTime
  encPrenex3CNF_mk_polyTime

/-- Well-formedness of a `k`-block prenex 3-CNF formula: exact block count `k`, no repeated
variables across blocks, every clause has at most three literals, and every literal variable is
bound by some block. -/
@[expose] def Prenex3CNF.WellFormed (k : ℕ) (ψ : Prenex3CNF) : Prop :=
  ψ.blocks.length = k ∧
  ψ.blocks.flatten.Nodup ∧
  (∀ c ∈ ψ.clauses, c.length ≤ 3) ∧
  (∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1 ∈ ψ.blocks.flatten)

/-- Executable Boolean decider for `Prenex3CNF.WellFormed k`. -/
@[expose] def Prenex3CNF.wellFormedBool (k : ℕ) (ψ : Prenex3CNF) : Bool :=
  let allVars := ψ.blocks.flatten
  (ψ.blocks.length == k) &&
  (allVars.zipIdx.all fun p => !(allVars.take p.2).any (· == p.1)) &&
  (ψ.clauses.all fun c => decide (c.length ≤ 3)) &&
  (ψ.clauses.all fun c => c.all fun l => allVars.any (· == l.1))

/-- Alternating Boolean evaluation of a `Prenex3CNF`, starting existentially on the outermost
block. -/
@[expose] def Prenex3CNF.eval (ψ : Prenex3CNF) : Bool :=
  (QBF.blocks true ψ.blocks (QBF.ofCNF ψ.clauses)).eval (fun _ => false)

/-- The language `Σ_{2n+1}-3SAT`: well-formed `(2 * n + 1)`-block prenex 3-CNF formulas that
evaluate to `true` under alternating quantifiers `∃ ∀ ⋯ ∃`. -/
@[expose] def SigmaThreeSAT (n : ℕ) : Set Prenex3CNF :=
  {ψ | ψ.WellFormed (2 * n + 1) ∧ ψ.eval = true}

/-! ### Well-formedness decider and membership in `Σ_{2n+1}^P` -/

private theorem nodup_iff_zipIdx_all (l : List ℕ) :
    l.Nodup ↔ (l.zipIdx.all fun p => !(l.take p.2).any (· == p.1)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro hnd p hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hi : p.2 < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hp
      cases hp
    rw [List.getElem?_eq_getElem hi] at hp
    injection hp with hp_eq
    rw [← hp_eq]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq]
    rintro ⟨y, hmem, rfl⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj_lt
    have hj_lt_p : j < p.2 := lt_of_lt_of_le hj_lt (Nat.min_le_left ..)
    have hj_lt_l : j < l.length := lt_trans hj_lt_p hi
    rw [List.getElem_take] at hj_eq
    exact (Nat.ne_of_lt hj_lt_p) ((List.Nodup.getElem_inj_iff hnd).mp hj_eq)
  · intro hall
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem_zip : (l[j], j) ∈ l.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [hj]
      have hbad := hall (l[j], j) hmem_zip
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq] at hbad
      have hin : l[j] ∈ l.take j := by
        rw [← heq]
        have hi' : i < (l.take j).length := by rw [List.length_take]; omega
        have := List.getElem_mem hi'
        rwa [List.getElem_take] at this
      exact absurd ⟨l[j], hin, rfl⟩ hbad
    · rfl
    · have hmem_zip : (l[i], i) ∈ l.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [hi]
      have hbad := hall (l[i], i) hmem_zip
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq] at hbad
      have hin : l[i] ∈ l.take i := by
        rw [heq]
        have hj' : j < (l.take i).length := by rw [List.length_take]; omega
        have := List.getElem_mem hj'
        rwa [List.getElem_take] at this
      exact absurd ⟨l[i], hin, rfl⟩ hbad

/-- `Prenex3CNF.wellFormedBool k` exactly decides `Prenex3CNF.WellFormed k`. -/
theorem Prenex3CNF.wellFormedBool_eq_true_iff (k : ℕ) (ψ : Prenex3CNF) :
    ψ.wellFormedBool k = true ↔ ψ.WellFormed k := by
  unfold Prenex3CNF.wellFormedBool Prenex3CNF.WellFormed
  simp only [Bool.and_eq_true, and_assoc]
  rw [← nodup_iff_zipIdx_all]
  simp only [beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, exists_eq_right]

/-- `Prenex3CNF.wellFormedBool k` is computable in polynomial time. -/
theorem computableInPolyTime_wellFormedBool (k : ℕ) :
    ComputableInPolyTime (Prenex3CNF.wellFormedBool k) encPrenex3CNF encBool := by
  unfold Prenex3CNF.wellFormedBool
  have h1 : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.length == k)
      encPrenex3CNF encBool := by
    have hlen : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.length)
        encPrenex3CNF encUnary := by fun_prop
    have hbeq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
        (encPair encUnary encUnary) encBool := by fun_prop
    exact hbeq.comp (hlen.prod (const k))
  have h2 : ComputableInPolyTime
      (fun ψ : Prenex3CNF =>
        ψ.blocks.flatten.zipIdx.all fun p => !(ψ.blocks.flatten.take p.2).any (· == p.1))
      encPrenex3CNF encBool := by
    have hzip : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.flatten.zipIdx)
        encPrenex3CNF (encList (encPair encNat encUnary)) := by fun_prop
    refine allWithInput hzip ?_
    have htake : ComputableInPolyTime
        (fun q : Prenex3CNF × (ℕ × ℕ) => q.1.blocks.flatten.take q.2.2)
        (encPair encPrenex3CNF (encPair encNat encUnary)) (encList encNat) :=
      listTakeWithInput (by fun_prop) (by fun_prop)
    have hany : ComputableInPolyTime
        (fun q : Prenex3CNF × (ℕ × ℕ) => (q.1.blocks.flatten.take q.2.2).any (· == q.2.1))
        (encPair encPrenex3CNF (encPair encNat encUnary)) encBool :=
      anyWithInput htake (by fun_prop)
    exact bool_not.comp hany
  have h3 : ComputableInPolyTime
      (fun ψ : Prenex3CNF => ψ.clauses.all fun c => decide (c.length ≤ 3))
      encPrenex3CNF encBool := by
    have hcl : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.clauses)
        encPrenex3CNF encCNF := by fun_prop
    refine allWithInput hcl ?_
    have hlen : ComputableInPolyTime (fun q : Prenex3CNF × Clause ℕ => q.2.length)
        (encPair encPrenex3CNF (encClause encNat)) encUnary := by fun_prop
    fun_prop
  have h4 : ComputableInPolyTime
      (fun ψ : Prenex3CNF => ψ.clauses.all fun c => c.all fun l =>
        ψ.blocks.flatten.any (· == l.1))
      encPrenex3CNF encBool := by
    have hcl : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.clauses)
        encPrenex3CNF encCNF := by fun_prop
    refine allWithInput hcl ?_
    refine allWithInput (by fun_prop :
        ComputableInPolyTime (fun q : Prenex3CNF × Clause ℕ => q.2)
          (encPair encPrenex3CNF (encClause encNat)) (encClause encNat)) ?_
    refine anyWithInput (by fun_prop :
        ComputableInPolyTime
          (fun r : (Prenex3CNF × Clause ℕ) × Literal ℕ => r.1.1.blocks.flatten)
          (encPair (encPair encPrenex3CNF (encClause encNat)) (encPair encNat encBool))
          (encList encNat)) (by fun_prop)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-- `SigmaThreeSAT n` belongs to `Σ_{2n+1}^P`. -/
theorem sigmaThreeSAT_mem_SigmaP (n : ℕ) :
    SigmaThreeSAT n ∈ SigmaP (2 * n + 1) encPrenex3CNF := by
  let toQBF (ψ : Prenex3CNF) : PrenexQBF :=
    if ψ.wellFormedBool (2 * n + 1) then ⟨ψ.blocks, QBF.ofCNF ψ.clauses⟩ else ⟨[], .bot⟩
  have hred : PolyTimeReducible encPrenex3CNF encPrenexQBF
      (SigmaThreeSAT n) (PrenexQBF.SigmaSAT (2 * n + 1)) := by
    refine ⟨toQBF, ?_, fun ψ => ?_⟩
    · unfold toQBF
      have hw := computableInPolyTime_wellFormedBool (2 * n + 1)
      have hpos : ComputableInPolyTime (fun ψ : Prenex3CNF =>
          (⟨ψ.blocks, QBF.ofCNF ψ.clauses⟩ : PrenexQBF)) encPrenex3CNF encPrenexQBF := by
        have hcl : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.clauses)
            encPrenex3CNF encCNF := by fun_prop
        have hof := TQBF.computableInPolyTime_ofCNF hcl
        fun_prop
      exact hw.ite hpos (const (⟨[], .bot⟩ : PrenexQBF))
    · by_cases hwf : ψ.WellFormed (2 * n + 1)
      · have hb : ψ.wellFormedBool (2 * n + 1) = true :=
          (Prenex3CNF.wellFormedBool_eq_true_iff _ _).mpr hwf
        simp only [toQBF, hb, ↓reduceIte, SigmaThreeSAT, PrenexQBF.SigmaSAT,
          Set.mem_ofPred_eq, Prenex3CNF.eval, PrenexQBF.formula]
        have hqwf : PrenexQBF.WellFormed (2 * n + 1) ⟨ψ.blocks, QBF.ofCNF ψ.clauses⟩ := by
          refine ⟨hwf.1, QBF.quantifierFree_ofCNF _, fun v hv => ?_⟩
          rw [QBF.mem_freeVars_ofCNF] at hv
          simp only [CNF.vars, List.mem_map, List.mem_flatten] at hv
          obtain ⟨l, ⟨c, hc, hl⟩, rfl⟩ := hv
          exact List.mem_toFinset.mpr (hwf.2.2.2 c hc l hl)
        exact ⟨fun h => ⟨hqwf, h.2⟩, fun h => ⟨hwf, h.2⟩⟩
      · have hb : ψ.wellFormedBool (2 * n + 1) = false :=
          Bool.eq_false_iff.mpr fun h => hwf ((Prenex3CNF.wellFormedBool_eq_true_iff _ _).mp h)
        simp only [toQBF, hb, Bool.false_eq_true, ↓reduceIte, SigmaThreeSAT, PrenexQBF.SigmaSAT,
          Set.mem_ofPred_eq, PrenexQBF.WellFormed, List.length_nil]
        exact ⟨fun h => absurd h.1 hwf, fun h => by omega⟩
  exact hred.mem_SigmaP (PrenexQBF.mem_SigmaP (2 * n + 1))

/-! ### Deduplication, tableau CNF, and auxiliary 3-CNF variables -/

private def dedupList (l : List ℕ) : List ℕ :=
  (l.zipIdx.filter fun p => !(l.take p.2).any (· == p.1)).map Prod.fst

private theorem notMem_take_idxOf (l : List ℕ) (x : ℕ) : x ∉ l.take (l.idxOf x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; simp
    · rw [List.idxOf_cons_ne _ (by simp [hax]), List.take_succ_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hax, ih⟩

private theorem mem_dedupList_iff {l : List ℕ} {x : ℕ} : x ∈ dedupList l ↔ x ∈ l := by
  unfold dedupList
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have hpz := (List.mem_filter.mp hp).1
    rw [List.mem_zipIdx_iff_getElem?] at hpz
    exact List.mem_of_getElem? (by simpa using hpz)
  · intro hx
    let i := l.idxOf x
    have hi : i < l.length := List.idxOf_lt_length_iff.mpr hx
    have hget : l[i] = x := List.getElem_idxOf hi
    refine List.mem_map.mpr ⟨(x, i), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [hi, hget]
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq]
      rintro ⟨y, hmem, rfl⟩
      exact notMem_take_idxOf l y hmem

private theorem nodup_dedupList (l : List ℕ) : (dedupList l).Nodup := by
  unfold dedupList
  have hzip_pw : l.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_zipIdx] at hi hj
    simp only [List.getElem_zipIdx]
    omega
  have hflt := hzip_pw.filter (fun p => !(l.take p.2).any (· == p.1))
  rw [List.nodup_map_iff_inj_on (List.Pairwise.imp (fun h heq =>
      Nat.ne_of_lt h (congrArg Prod.snd heq)) hflt)]
  intro a ha b hb heq
  have ha_f := List.mem_filter.mp ha
  have hb_f := List.mem_filter.mp hb
  have haz := List.mem_zipIdx_iff_getElem?.mp ha_f.1
  have hbz := List.mem_zipIdx_iff_getElem?.mp hb_f.1
  rcases lt_trichotomy a.2 b.2 with hlt | hidx | hgt
  · have ha_lt : a.2 < l.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at haz; cases haz
    have hb_lt : b.2 < l.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hbz; cases hbz
    rw [List.getElem?_eq_getElem ha_lt] at haz
    injection haz with haz'
    have hin : b.1 ∈ l.take b.2 := by
      rw [← heq, ← haz']
      have ha' : a.2 < (l.take b.2).length := by rw [List.length_take]; omega
      have := List.getElem_mem ha'
      rwa [List.getElem_take] at this
    have hnb := hb_f.2
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq] at hnb
    exact absurd ⟨b.1, hin, rfl⟩ hnb
  · exact Prod.ext heq hidx
  · have ha_lt : a.2 < l.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at haz; cases haz
    have hb_lt : b.2 < l.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hbz; cases hbz
    rw [List.getElem?_eq_getElem hb_lt] at hbz
    injection hbz with hbz'
    have hin : a.1 ∈ l.take a.2 := by
      rw [heq, ← hbz']
      have hb' : b.2 < (l.take a.2).length := by rw [List.length_take]; omega
      have := List.getElem_mem hb'
      rwa [List.getElem_take] at this
    have hna := ha_f.2
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq] at hna
    exact absurd ⟨a.1, hin, rfl⟩ hna

private theorem computableInPolyTime_dedupList :
    ComputableInPolyTime dedupList (encList encNat) (encList encNat) := by
  unfold dedupList
  have hzip : ComputableInPolyTime (fun l : List ℕ => l.zipIdx)
      (encList encNat) (encList (encPair encNat encUnary)) := by fun_prop
  have hflt : ComputableInPolyTime
      (fun l : List ℕ => l.zipIdx.filter fun p => !(l.take p.2).any (· == p.1))
      (encList encNat) (encList (encPair encNat encUnary)) := by
    refine filterWithInput hzip ?_
    have htake : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1.take q.2.2)
        (encPair (encList encNat) (encPair encNat encUnary)) (encList encNat) :=
      listTakeWithInput (by fun_prop) (by fun_prop)
    have hany : ComputableInPolyTime
        (fun q : List ℕ × (ℕ × ℕ) => (q.1.take q.2.2).any (· == q.2.1))
        (encPair (encList encNat) (encPair encNat encUnary)) encBool :=
      anyWithInput htake (by fun_prop)
    exact bool_not.comp hany
  exact mapWithInput hflt (by fun_prop)

private theorem computableInPolyTime_mulTwo :
    ComputableInPolyTime (fun v : ℕ => 2 * v) encNat encNat := by
  have h := computableInPolyTime_splitVarToNat.comp (sumInl encNat (encPair encUnary encUnary))
  exact h.of_enc_eq fun v => rfl

private theorem computableInPolyTime_splitAuxCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => splitVarToNat (.inr p))
      (encPair encUnary encUnary) encNat :=
  computableInPolyTime_splitVarToNat.comp (sumInr encNat (encPair encUnary encUnary))

private def linkClausesPair (u v : ℕ) : CNF ℕ :=
  [[(u, false), (v, true)], [(u, true), (v, false)]]

private theorem computableInPolyTime_linkClausesPair :
    ComputableInPolyTime (fun p : ℕ × ℕ => linkClausesPair p.1 p.2)
      (encPair encNat encNat) (encList (encClause encNat)) := by
  unfold linkClausesPair
  fun_prop

/-- CNF version of `TQBF.baseMatrix`: biconditionals linking certificate variables encoded directly
as pairs of 2-clauses, concatenated with the relabeled Cook–Levin tableau. -/
private noncomputable def tabCNF {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (w : ℕ) : CNF ℕ :=
  ((List.range (2 * w)).flatMap fun j =>
    linkClausesPair (tabVar (CookLevin.Var.cert (k := k) (State := State) j)) (certVar w j)) ++
  tab.relabel tabVar

private theorem eval_tabCNF {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (w : ℕ) (σ : ℕ → Bool) :
    (tabCNF tab w).eval σ = (baseMatrix tab w).eval σ := by
  rw [Bool.eq_iff_iff]
  simp only [tabCNF, linkClausesPair, baseMatrix, certLinks, CNF.eval_append,
    CNF.eval_flatMap_eq_true_iff, QBF.eval_and, Bool.and_eq_true, QBF.eval_conj, List.all_map,
    List.all_eq_true, List.mem_range, Function.comp_apply, QBF.eval_iff, QBF.eval_var, beq_iff_eq,
    QBF.eval_ofCNF]
  refine and_congr_left' (forall_congr' fun j => imp_congr_right fun _ => ?_)
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval,
    Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  cases σ (tabVar (CookLevin.Var.cert (k := k) (State := State) j)) <;>
    cases σ (certVar w j) <;> decide

private theorem tabCNF_polyTime {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] {tab : α → CNF (CookLevin.Var k State)} {w : α → ℕ}
    (htab : ComputableInPolyTime tab enc
      (encList (encList (encPair CookLevin.encVar encBool))))
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => tabCNF (tab a) (w a)) enc encCNF := by
  have hc := CookLevin.computableInPolyTime_cert (k := k) (State := State)
  have htv := computableInPolyTime_tabVar (k := k) (State := State)
  have hrel : ComputableInPolyTime (fun a => (tab a).relabel tabVar) enc
      (encList (encClause encNat)) :=
    (CNF.computableInPolyTime_relabel htv).comp htab
  have hrange : ComputableInPolyTime (fun a => List.range (2 * w a)) enc (encList encUnary) :=
    range.comp (unary_mul.comp ((const 2).prod hw))
  have htvj : ComputableInPolyTime
      (fun p : α × ℕ => tabVar (CookLevin.Var.cert (k := k) (State := State) p.2))
      (encPair enc encUnary) encNat :=
    (htv.comp (hc.comp (snd enc encUnary))).of_enc_eq fun _ => rfl
  have hcvj : ComputableInPolyTime (fun p : α × ℕ => certVar (w p.1) p.2)
      (encPair enc encUnary) encNat :=
    computableInPolyTime_certVar (hw.comp (fst enc encUnary)) (snd enc encUnary)
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ =>
        linkClausesPair (tabVar (CookLevin.Var.cert (k := k) (State := State) p.2))
          (certVar (w p.1) p.2))
      (encPair enc encUnary) (encList (encClause encNat)) :=
    (computableInPolyTime_linkClausesPair.comp (htvj.prod hcvj)).of_enc_eq fun _ => rfl
  have hlinks : ComputableInPolyTime
      (fun a => (List.range (2 * w a)).flatMap fun j =>
        linkClausesPair (tabVar (CookLevin.Var.cert (k := k) (State := State) j))
          (certVar (w a) j))
      enc (encList (encClause encNat)) :=
    flatMapWithInput (encB := encClause encNat) hrange hbody
  exact ((listAppend (encClause encNat)).comp (hlinks.prod hrel)).of_enc_eq fun _ => rfl

/-- Explicit deduplicated list of all odd auxiliary variables that can appear in `toThreeSAT φ`. -/
private def splitAuxVars (φ : CNF ℕ) : List ℕ :=
  φ.zipIdx.flatMap fun x =>
    (List.range x.1.length).map fun j => splitVarToNat (.inr (x.2, j))

private theorem splitAuxVars_polyTime :
    ComputableInPolyTime splitAuxVars encCNF (encList encNat) := by
  unfold splitAuxVars
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx)
      encCNF (encList (encPair (encClause encNat) encUnary)) := by fun_prop
  refine flatMapWithInput hzip ?_
  have hrng : ComputableInPolyTime
      (fun p : CNF ℕ × (Clause ℕ × ℕ) => List.range p.2.1.length)
      (encPair encCNF (encPair (encClause encNat) encUnary)) (encList encUnary) := by fun_prop
  refine mapWithInput hrng ?_
  exact computableInPolyTime_splitAuxCode.comp
    ((by fun_prop : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × ℕ => (q.1.2.2, q.2))
        (encPair (encPair encCNF (encPair (encClause encNat) encUnary)) encUnary)
        (encPair encUnary encUnary)))

private theorem splitAuxVars_mod_two {φ : CNF ℕ} {v : ℕ} (hv : v ∈ splitAuxVars φ) :
    v % 2 = 1 := by
  obtain ⟨x, _, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  simp [splitVarToNat]

private theorem nodup_splitAuxVars (φ : CNF ℕ) : (splitAuxVars φ).Nodup := by
  have h1 : (φ.zipIdx.flatMap fun x => (List.range x.1.length).map fun j => (x.2, j)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · exact (List.nodup_range).map (fun _ _ h => congrArg Prod.snd h)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt p hp1 hp2
      simp only [List.length_zipIdx] at ha hb
      simp only [List.getElem_zipIdx, List.mem_map] at hp1 hp2
      obtain ⟨j1, _, rfl⟩ := hp1
      obtain ⟨j2, _, h2⟩ := hp2
      have := congrArg Prod.fst h2
      omega
  have hmap : splitAuxVars φ =
      (φ.zipIdx.flatMap fun x => (List.range x.1.length).map fun j => (x.2, j)).map
        (fun p => splitVarToNat (.inr p)) := by
    unfold splitAuxVars
    rw [List.map_flatMap]
    congr 1; funext x
    rw [List.map_map]; rfl
  rw [hmap]
  exact h1.map fun _ _ h => Sum.inr.inj (splitVarToNat_injective h)

private theorem mem_splitAux_inr_lt {V : Type*} (ci : ℕ) (j : ℕ)
    (carry : Literal (V ⊕ (ℕ × ℕ))) (rest : Clause (V ⊕ (ℕ × ℕ)))
    (hcarry : ∀ a b, carry.1 = .inr (a, b) → a = ci ∧ b < j)
    (hrest : ∀ l ∈ rest, ∀ a b, l.1 ≠ .inr (a, b)) :
    ∀ d ∈ Clause.splitAux (fun k => Sum.inr (ci, k)) j carry rest,
      ∀ l ∈ d, ∀ a b, l.1 = .inr (a, b) → a = ci ∧ b < j + rest.length := by
  fun_induction Clause.splitAux (fun k => Sum.inr (ci, k)) j carry rest with
  | case1 j carry b_lit c_lit d_lit rest ih =>
    intro e he l hl a b hab
    rcases List.mem_cons.mp he with rfl | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · obtain ⟨rfl, hlt⟩ := hcarry a b hab; exact ⟨rfl, by simp; omega⟩
      · exact absurd hab (hrest l List.mem_cons_self a b)
      · injection hab with hab'; injection hab' with ha hb
        exact ⟨ha.symm, by simp; omega⟩
    · have hih := ih (fun a' b' h' => by
        injection h' with h''; injection h'' with ha' hb'; exact ⟨ha'.symm, by omega⟩)
        (fun l' hl' => hrest l' (List.mem_cons_of_mem _ hl')) e he l hl a b hab
      exact ⟨hih.1, by simp only [List.length_cons] at hih ⊢; omega⟩
  | case2 j carry rest hnot =>
    intro e he l hl a b hab
    obtain rfl := List.mem_singleton.mp he
    rcases List.mem_cons.mp hl with rfl | hl
    · obtain ⟨rfl, hlt⟩ := hcarry a b hab; exact ⟨rfl, by omega⟩
    · exact absurd hab (hrest l hl a b)

private theorem mem_to3CNF_vars {φ : CNF ℕ} {c : Clause (ℕ ⊕ (ℕ × ℕ))}
    (hc : c ∈ φ.to3CNF) {l : Literal (ℕ ⊕ (ℕ × ℕ))} (hl : l ∈ c) :
    (∃ v, l.1 = .inl v ∧ v ∈ φ.vars) ∨
      (∃ ci ji, l.1 = .inr (ci, ji) ∧ splitVarToNat (.inr (ci, ji)) ∈ splitAuxVars φ) := by
  obtain ⟨⟨cl, ci⟩, hx, hc⟩ := List.mem_flatMap.mp hc
  cases hvar : l.1 with
  | inl v =>
    refine Or.inl ⟨v, rfl, ?_⟩
    have hcl_mem : cl ∈ φ :=
      List.mem_of_getElem? (by simpa using (List.mem_zipIdx_iff_getElem?.mp hx))
    have hv_in_cl : v ∈ cl.map Prod.fst := by
      have haux : ∀ (j : ℕ) (carry : Literal (ℕ ⊕ (ℕ × ℕ))) (rest : Clause (ℕ ⊕ (ℕ × ℕ))),
          (∀ u, carry.1 = .inl u → u ∈ cl.map Prod.fst) →
          (∀ lit ∈ rest, ∀ u, lit.1 = .inl u → u ∈ cl.map Prod.fst) →
          ∀ d ∈ Clause.splitAux (fun k => Sum.inr (ci, k)) j carry rest,
            ∀ lit ∈ d, ∀ u, lit.1 = .inl u → u ∈ cl.map Prod.fst := by
        intro j carry rest hca hre
        fun_induction Clause.splitAux (fun k => Sum.inr (ci, k)) j carry rest with
        | case1 j carry b_lit c_lit d_lit rest ih =>
          intro e he lit hlit u hu
          rcases List.mem_cons.mp he with rfl | he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
            rcases hlit with rfl | rfl | rfl
            · exact hca u hu
            · exact hre lit List.mem_cons_self u hu
            · cases hu
          · exact ih (fun _ h => by cases h)
              (fun lit' hlit' => hre lit' (List.mem_cons_of_mem _ hlit')) e he lit hlit u hu
        | case2 j carry rest _ =>
          intro e he lit hlit u hu
          obtain rfl := List.mem_singleton.mp he
          rcases List.mem_cons.mp hlit with rfl | hlit
          · exact hca u hu
          · exact hre lit hlit u hu
      cases cl with
      | nil =>
        simp only [Clause.relabel, List.map_nil, Clause.split3, List.mem_singleton] at hc
        subst hc; cases hl
      | cons head tail =>
        exact haux 0 (Prod.map Sum.inl id head) (Clause.relabel Sum.inl tail)
          (fun u hu => by
            injection hu with hu'; subst hu'
            exact List.mem_map.mpr ⟨head, List.mem_cons_self, rfl⟩)
          (fun lit hlit u hu => by
            obtain ⟨lit0, hlit0, rfl⟩ := List.mem_map.mp hlit
            injection hu with hu'; subst hu'
            exact List.mem_map.mpr ⟨lit0, List.mem_cons_of_mem _ hlit0, rfl⟩)
          c hc l hl v hvar
    obtain ⟨lit0, hlit0, rfl⟩ := List.mem_map.mp hv_in_cl
    simp only [CNF.vars, List.mem_map, List.mem_flatten]
    exact ⟨lit0, ⟨cl, hcl_mem, hlit0⟩, rfl⟩
  | inr p =>
    rcases p with ⟨a, b⟩
    refine Or.inr ⟨a, b, rfl, ?_⟩
    cases cl with
    | nil =>
      simp only [Clause.relabel, List.map_nil, Clause.split3, List.mem_singleton] at hc
      subst hc; cases hl
    | cons head tail =>
      have hres := mem_splitAux_inr_lt ci 0 (Prod.map Sum.inl id head) (Clause.relabel Sum.inl tail)
        (fun _ _ h => by cases h)
        (fun lit hlit _ _ h => by
          obtain ⟨lit0, _, rfl⟩ := List.mem_map.mp hlit; cases h)
        c hc l hl a b hvar
      obtain ⟨rfl, hlt⟩ := hres
      rw [Clause.length_relabel] at hlt
      refine List.mem_flatMap.mpr ⟨(head :: tail, a), hx, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
      exact List.mem_range.mpr (by simp only [List.length_cons]; omega)

/-! ### QBF evaluation helpers -/

private theorem not_iterate_odd (n : ℕ) : Bool.not^[2 * n + 1] true = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, Function.iterate_add_apply, ih]
    rfl

private theorem eval_exs_map {g : ℕ → ℕ} (hg : Function.Injective g)
    (vs : List ℕ) (φ ψ : QBF ℕ)
    (hψ : ∀ σ : ℕ → Bool, φ.eval σ = ψ.eval (σ ∘ g)) (σ : ℕ → Bool) :
    (QBF.exs (vs.map g) φ).eval σ = (QBF.exs vs ψ).eval (σ ∘ g) := by
  induction vs generalizing σ with
  | nil => simpa [QBF.exs] using hψ σ
  | cons v vs ih =>
    change (QBF.ex (g v) (QBF.exs (vs.map g) φ)).eval σ =
      (QBF.ex v (QBF.exs vs ψ)).eval (σ ∘ g)
    simp only [QBF.eval_ex]
    have hupd (b : Bool) : Function.update σ (g v) b ∘ g = Function.update (σ ∘ g) v b := by
      funext x
      by_cases hx : x = v
      · subst hx; simp
      · simp [Function.update, hx, hg.ne hx]
    rw [ih, ih, hupd false, hupd true]

private theorem eval_alls_map {g : ℕ → ℕ} (hg : Function.Injective g)
    (vs : List ℕ) (φ ψ : QBF ℕ)
    (hψ : ∀ σ : ℕ → Bool, φ.eval σ = ψ.eval (σ ∘ g)) (σ : ℕ → Bool) :
    (QBF.alls (vs.map g) φ).eval σ = (QBF.alls vs ψ).eval (σ ∘ g) := by
  induction vs generalizing σ with
  | nil => simpa [QBF.alls] using hψ σ
  | cons v vs ih =>
    change (QBF.all (g v) (QBF.alls (vs.map g) φ)).eval σ =
      (QBF.all v (QBF.alls vs ψ)).eval (σ ∘ g)
    simp only [QBF.eval_all]
    have hupd (b : Bool) : Function.update σ (g v) b ∘ g = Function.update (σ ∘ g) v b := by
      funext x
      by_cases hx : x = v
      · subst hx; simp
      · simp [Function.update, hx, hg.ne hx]
    rw [ih, ih, hupd false, hupd true]

private theorem eval_blocks_map {g : ℕ → ℕ} (hg : Function.Injective g)
    (q : Bool) (bs : List (List ℕ)) (φ ψ : QBF ℕ)
    (hψ : ∀ σ : ℕ → Bool, φ.eval σ = ψ.eval (σ ∘ g)) (σ : ℕ → Bool) :
    (QBF.blocks q (bs.map (List.map g)) φ).eval σ = (QBF.blocks q bs ψ).eval (σ ∘ g) := by
  induction bs generalizing q σ with
  | nil => simpa [QBF.blocks] using hψ σ
  | cons vs bs ih =>
    cases q with
    | true => exact eval_exs_map hg vs _ _ (fun τ => ih false τ) σ
    | false => exact eval_alls_map hg vs _ _ (fun τ => ih true τ) σ

private theorem eval_exs_congr_set {vs ws : List ℕ} (h : ∀ x, x ∈ vs ↔ x ∈ ws)
    (φ : QBF ℕ) (σ : ℕ → Bool) :
    (QBF.exs vs φ).eval σ = (QBF.exs ws φ).eval σ := by
  rw [Bool.eq_iff_iff, QBF.eval_exs_eq_true_iff, QBF.eval_exs_eq_true_iff]
  exact exists_congr fun σ' => and_congr_left' (forall_congr' fun x => by rw [h x])

private theorem eval_exs_splitAuxVars (φ : CNF ℕ) (σ : ℕ → Bool) :
    (QBF.exs (splitAuxVars φ) (QBF.ofCNF (toThreeSAT φ))).eval σ =
      φ.eval (fun v => σ (2 * v)) := by
  rw [Bool.eq_iff_iff, QBF.eval_exs_eq_true_iff]
  constructor
  · rintro ⟨σ', hσ', hsat⟩
    rw [QBF.eval_ofCNF, toThreeSAT, CNF.eval_relabel] at hsat
    have hcomp := CNF.eval_comp_inl_of_eval_to3CNF hsat
    rw [← hcomp]
    refine CNF.eval_congr fun v _ => ?_
    change σ (2 * v) = σ' (splitVarToNat (.inl v))
    have hnot : 2 * v ∉ splitAuxVars φ := fun hm => by
      have := splitAuxVars_mod_two hm; omega
    exact (hσ' (2 * v) hnot).symm
  · intro hsat
    let σ₀ : ℕ → Bool := fun v => σ (2 * v)
    let τ := φ.to3CNFAssignment σ₀
    let σ' : ℕ → Bool := fun x =>
      if x ∈ splitAuxVars φ then τ (.inr (Nat.unpair (x / 2))) else σ x
    refine ⟨σ', fun x hx => by simp [σ', hx], ?_⟩
    rw [QBF.eval_ofCNF, toThreeSAT, CNF.eval_relabel]
    have h3 : φ.to3CNF.eval τ = true := CNF.eval_to3CNF_to3CNFAssignment hsat
    rw [← h3]
    refine CNF.eval_congr fun w hw => ?_
    simp only [CNF.vars, List.mem_map, List.mem_flatten] at hw
    obtain ⟨l, ⟨c, hc, hl⟩, rfl⟩ := hw
    rcases mem_to3CNF_vars hc hl with ⟨v, hv, _⟩ | ⟨ci, ji, hv, hmem⟩
    · rw [hv]
      have hnot : 2 * v ∉ splitAuxVars φ := fun hm => by
        have := splitAuxVars_mod_two hm; omega
      simp [σ', splitVarToNat, hnot, τ, σ₀]
    · rw [hv]
      have hdiv : (2 * Nat.pair ci ji + 1) / 2 = Nat.pair ci ji := by omega
      change σ' (splitVarToNat (.inr (ci, ji))) = τ (.inr (ci, ji))
      simp only [σ', hmem, ↓reduceIte]
      simp only [splitVarToNat, Sum.elim_inr, hdiv, Nat.unpair_pair]

/-! ### `Σ_{2n+1}^P`-hardness and completeness of `SigmaThreeSAT n` -/

private theorem even_verifier {α : Type} {enc : α ↪ List Bool} {A : Set α} {i : ℕ}
    (hA : A ∈ SigmaP i enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      (∀ m, 1 ≤ p.eval m) ∧ ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ A ↔ Alternation true (List.replicate i (2 * p.eval (enc a).length))
        (fun w => V (a, w) = true) := by
  obtain ⟨p, V, hV, hAV⟩ := exists_replicate_of_mem_SigmaP hA
  let p' := p + 1
  let trim (x : α × List Bool) :=
    trimUniformBlocks (List.replicate i p) (enc x.1).length (2 * p'.eval (enc x.1).length) x.2
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encPair enc encBits) encUnary := (encoding_length enc).comp (fst _ _)
  refine ⟨p', fun x => V (x.1, trim x), fun _ => by simp [p'],
    hV.comp ((fst _ _).prod (computableInPolyTime_trimUniformBlocks _ hn
      (unary_mul.comp ((const 2).prod ((unary_eval p').comp hn))) (snd _ _))), fun a => ?_⟩
  rw [hAV a]
  simpa only [List.length_replicate, List.map_replicate, trim] using
    (alternation_trimUniformBlocks (q := true) (ps := List.replicate i p) (n := (enc a).length)
      (M := 2 * p'.eval (enc a).length) (P := fun w => V (a, w) = true) fun p₀ hp₀ => by
        obtain rfl := List.eq_of_mem_replicate hp₀
        simp [p']; omega).symm

private noncomputable def instance3CNF {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (w m i : ℕ) : Prenex3CNF :=
  let cnf := tabCNF tab w
  ⟨QBF.appendLast ((certBlocks w m i 0).map (List.map (2 * ·)))
      ((dedupList (baseVars tab w)).map (2 * ·) ++ splitAuxVars cnf),
    toThreeSAT cnf⟩

private theorem instance3CNF_polyTime {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] {tab : α → CNF (CookLevin.Var k State)} {w m : α → ℕ} (i : ℕ)
    (htab : ComputableInPolyTime tab enc
      (encList (encList (encPair CookLevin.encVar encBool))))
    (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => instance3CNF (tab a) (w a) (m a) i) enc encPrenex3CNF := by
  have hbs := certBlocks_polyTime i hw hm (const 0)
  have hmul2 := computableInPolyTime_mulTwo
  have hmap_row : ComputableInPolyTime (List.map (2 * ·)) (encList encNat) (encList encNat) :=
    mapWithInput id' (hmul2.comp (snd _ _))
  have hbs2 : ComputableInPolyTime
      (fun a => (certBlocks (w a) (m a) i 0).map (List.map (2 * ·)))
      enc (encList (encList encNat)) :=
    mapWithInput hbs (hmap_row.comp (snd _ _))
  have hc := CookLevin.computableInPolyTime_cert (k := k) (State := State)
  have hv := CNF.computableInPolyTime_vars (CookLevin.encVar (k := k) (State := State))
  have htv := computableInPolyTime_tabVar (k := k) (State := State)
  have hbv : ComputableInPolyTime (fun a => baseVars (tab a) (w a)) enc (encList encNat) := by
    unfold baseVars
    have h1 : ComputableInPolyTime (fun a => (tab a).vars.map tabVar) enc (encList encNat) :=
      mapWithInput (hv.comp htab) (htv.comp (snd _ _))
    have h2 : ComputableInPolyTime
        (fun a => (List.range (2 * w a)).map fun j =>
          tabVar (CookLevin.Var.cert (k := k) (State := State) j)) enc (encList encNat) :=
      mapWithInput (range.comp (unary_mul.comp ((const 2).prod hw)))
        (htv.comp (hc.comp (snd _ _)))
    exact (listAppend encNat).comp (h1.prod h2)
  have hcnf : ComputableInPolyTime (fun a => tabCNF (tab a) (w a)) enc encCNF :=
    tabCNF_polyTime htab hw
  have haux1 : ComputableInPolyTime
      (fun a => (dedupList (baseVars (tab a) (w a))).map (2 * ·)) enc (encList encNat) :=
    hmap_row.comp (computableInPolyTime_dedupList.comp hbv)
  have haux2 : ComputableInPolyTime (fun a => splitAuxVars (tabCNF (tab a) (w a)))
      enc (encList encNat) := splitAuxVars_polyTime.comp hcnf
  have happ : ComputableInPolyTime
      (fun a => (dedupList (baseVars (tab a) (w a))).map (2 * ·) ++
        splitAuxVars (tabCNF (tab a) (w a)))
      enc (encList encNat) := (listAppend encNat).comp (haux1.prod haux2)
  have hrev : ComputableInPolyTime
      (fun a => ((certBlocks (w a) (m a) i 0).map (List.map (2 * ·))).reverse)
      enc (encList (encList encNat)) := (listReverse (encList encNat)).comp hbs2
  have hhead : ComputableInPolyTime
      (fun a => (((certBlocks (w a) (m a) i 0).map (List.map (2 * ·))).reverse.headD []) ++
        ((dedupList (baseVars (tab a) (w a))).map (2 * ·) ++
          splitAuxVars (tabCNF (tab a) (w a))))
      enc (encList encNat) :=
    (listAppend encNat).comp ((listHeadDWithInput hrev (const [])).prod happ)
  have htail : ComputableInPolyTime
      (fun a => ((certBlocks (w a) (m a) i 0).map (List.map (2 * ·))).reverse.tail)
      enc (encList (encList encNat)) := (listTail (encList encNat)).comp hrev
  have hblocks : ComputableInPolyTime
      (fun a => QBF.appendLast ((certBlocks (w a) (m a) i 0).map (List.map (2 * ·)))
        ((dedupList (baseVars (tab a) (w a))).map (2 * ·) ++
          splitAuxVars (tabCNF (tab a) (w a))))
      enc (encList (encList encNat)) := by
    simp only [QBF.appendLast_eq_reverse]
    exact (listReverse (encList encNat)).comp ((cons (encList encNat)).comp (hhead.prod htail))
  have hclauses : ComputableInPolyTime (fun a => toThreeSAT (tabCNF (tab a) (w a))) enc encCNF :=
    computableInPolyTime_toThreeSAT.comp hcnf
  exact encPrenex3CNF_mk_polyTime hblocks hclauses

/-- `SigmaThreeSAT n` is `Σ_{2n+1}^P`-hard under polynomial-time many-one reductions. -/
theorem sigmaThreeSAT_sigmaPHard (n : ℕ) :
    SigmaPHard (2 * n + 1) encPrenex3CNF (SigmaThreeSAT n) := by
  intro α enc A hA
  obtain ⟨p, V, hp, hV, hAV⟩ := even_verifier hA
  obtain ⟨c, d, k, State, hfinite, tm, htm⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime hV
  have := Fintype.ofFinite State
  classical
  let i := 2 * n + 1
  let width (a : α) := i * p.eval (enc a).length
  let time (a : α) := c * (2 * (enc a).length + 2 * width a + 2) ^ d
  let tab (a : α) := CookLevin.tableau tm (frame (enc a)) (2 * width a) (time a)
  let cnf (a : α) := tabCNF (tab a) (width a)
  let blocks (a : α) : List (List ℕ) :=
    QBF.appendLast ((certBlocks (width a) (2 * p.eval (enc a).length) i 0).map (List.map (2 * ·)))
      ((dedupList (baseVars (tab a) (width a))).map (2 * ·) ++ splitAuxVars (cnf a))
  let f (a : α) : Prenex3CNF := instance3CNF (tab a) (width a) (2 * p.eval (enc a).length) i
  have hn : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary :=
    (unary_eval p).comp (encoding_length enc)
  have hw : ComputableInPolyTime width enc encUnary := unary_mul.comp ((const i).prod hn)
  have htab : ComputableInPolyTime tab enc
      (encList (encList (encPair CookLevin.encVar encBool))) := by
    have hc := CookLevin.computableInPolyTime_tableau tm
    have hframe := bitsFrame enc
    unfold tab time
    fun_prop
  have hf_poly : ComputableInPolyTime f enc encPrenex3CNF :=
    instance3CNF_polyTime i htab hw (unary_mul.comp ((const 2).prod hn))
  refine ⟨f, hf_poly, fun a => ?_⟩
  have hmul : i * (2 * p.eval (enc a).length) = 2 * width a := by dsimp only [width]; ring
  have hbs_len : (certBlocks (width a) (2 * p.eval (enc a).length) i 0).length = i := by
    have h := congrArg List.length
      (show ((certBlocks (width a) (2 * p.eval (enc a).length) i 0).map List.length) =
        List.replicate i (2 * p.eval (enc a).length) by
          clear hmul; generalize (0 : ℕ) = o
          induction i generalizing o with
          | zero => rfl
          | succ m ihm => simp [certBlocks, ihm, List.replicate_succ])
    simpa using h
  have hbs_ne : (certBlocks (width a) (2 * p.eval (enc a).length) i 0).map (List.map (2 * ·)) ≠
      [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [hbs_len, i] at this
  have hflat_cert : ((certBlocks (width a) (2 * p.eval (enc a).length) i 0).map
      (List.map (2 * ·))).flatten =
      (blockVars (width a) 0 0 ++ blockVars (width a) 1 0).map (2 * ·) := by
    rw [← flatten_certBlocks_eq (width a) (2 * p.eval (enc a).length) i hmul, List.map_flatten]
  have h2inj : Function.Injective (fun x : ℕ => 2 * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hwf : (f a).WellFormed (2 * n + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (QBF.length_appendLast hbs_ne _).trans (by simp [hbs_len, i])
    · change (blocks a).flatten.Nodup
      rw [QBF.flatten_appendLast, hflat_cert]
      have hnd1 : ((blockVars (width a) 0 0 ++ blockVars (width a) 1 0).map (2 * ·)).Nodup :=
        (nodup_blockVars_append (width a) 0).map h2inj
      have hnd2 : ((dedupList (baseVars (tab a) (width a))).map (2 * ·)).Nodup :=
        (nodup_dedupList _).map h2inj
      have hnd3 : (splitAuxVars (cnf a)).Nodup := nodup_splitAuxVars (cnf a)
      have hdisj12 : ∀ x ∈ (blockVars (width a) 0 0 ++ blockVars (width a) 1 0).map (2 * ·),
          ∀ y ∈ (dedupList (baseVars (tab a) (width a))).map (2 * ·), x ≠ y := by
        intro x hx1 y hx2 hxy
        subst hxy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hx2
        have huv : v = u := h2inj heq
        subst huv
        have hu_even : v % 2 = 0 := by
          rcases List.mem_append.mp hu with h0 | h1
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h0; exact blockVar_mod_two ..
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact blockVar_mod_two ..
        have hu_odd : v % 2 = 1 := by
          have hv' := mem_dedupList_iff.mp hv
          rcases List.mem_append.mp hv' with htv | hcv
          · obtain ⟨w0, _, rfl⟩ := List.mem_map.mp htv; exact tabVar_mod_two w0
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcv; exact tabVar_mod_two _
        omega
      have hnd12 : ((blockVars (width a) 0 0 ++ blockVars (width a) 1 0).map (2 * ·) ++
          (dedupList (baseVars (tab a) (width a))).map (2 * ·)).Nodup :=
        List.nodup_append.mpr ⟨hnd1, hnd2, hdisj12⟩
      rw [← List.append_assoc]
      refine List.nodup_append.mpr ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => ?_⟩
      subst hxy
      have hodd := splitAuxVars_mod_two hx3
      have heven : x % 2 = 0 := by
        rcases List.mem_append.mp hx12 with hx1 | hx2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx1; omega
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx2; omega
      omega
    · intro cl hcl
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hcl
      simpa using CNF.length_le_three_of_mem_to3CNF hd0
    · intro cl hcl l hl
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      change splitVarToNat l0.1 ∈ (blocks a).flatten
      rw [QBF.flatten_appendLast, hflat_cert]
      rcases mem_to3CNF_vars hd0 hl0 with ⟨v, hv, hv_mem⟩ | ⟨ci, ji, hv, hmem⟩
      · rw [hv]
        simp only [splitVarToNat, Sum.elim_inl]
        have hv_src : v ∈ blockVars (width a) 0 0 ++ blockVars (width a) 1 0 ∨
            v ∈ baseVars (tab a) (width a) := by
          simp only [tabCNF, linkClausesPair, CNF.vars, List.mem_map, List.mem_flatten] at hv_mem
          obtain ⟨lit, ⟨cl', hcl', hlit⟩, rfl⟩ := hv_mem
          rcases List.mem_append.mp hcl' with hlink | hrel'
          · obtain ⟨j, hj, hcl''⟩ := List.mem_flatMap.mp hlink
            have hj_lt : j < 2 * width a := List.mem_range.mp hj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl''
            rcases hcl'' with rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit <;>
              rcases hlit with rfl | rfl
            · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
            · refine Or.inl ?_
              unfold certVar
              split_ifs with hlt
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hlt, rfl⟩)
              · exact List.mem_append_right _
                  (List.mem_map.mpr ⟨j - width a, List.mem_range.mpr (by omega), rfl⟩)
            · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
            · refine Or.inl ?_
              unfold certVar
              split_ifs with hlt
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hlt, rfl⟩)
              · exact List.mem_append_right _
                  (List.mem_map.mpr ⟨j - width a, List.mem_range.mpr (by omega), rfl⟩)
          · obtain ⟨cl0, hcl0, rfl⟩ := List.mem_map.mp hrel'
            obtain ⟨lit0, hlit0, rfl⟩ := List.mem_map.mp hlit
            refine Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨lit0.1, ?_, rfl⟩))
            simp only [CNF.vars, List.mem_map, List.mem_flatten]
            exact ⟨lit0, ⟨cl0, hcl0, hlit0⟩, rfl⟩
        rcases hv_src with hcb | hbv
        · exact List.mem_append_left _ (List.mem_map_of_mem hcb)
        · exact List.mem_append_right _
            (List.mem_append_left _ (List.mem_map_of_mem (mem_dedupList_iff.mpr hbv)))
      · rw [hv]
        exact List.mem_append_right _ (List.mem_append_right _ hmem)
  simp only [SigmaThreeSAT, Set.mem_ofPred_eq, and_iff_right hwf, Prenex3CNF.eval]
  have heval_f :
      (QBF.blocks true (blocks a) (QBF.ofCNF (toThreeSAT (cnf a)))).eval (fun _ => false) =
        (QBF.blocks true (certBlocks (width a) (2 * p.eval (enc a).length) i 0)
          (baseFormula (tab a) (width a))).eval (fun _ => false) := by
    have hlen_map :
        ((certBlocks (width a) (2 * p.eval (enc a).length) i 0).map (List.map (2 * ·))).length =
          2 * n + 1 := by
      simp [hbs_len, i]
    rw [show blocks a = QBF.appendLast
        ((certBlocks (width a) (2 * p.eval (enc a).length) i 0).map (List.map (2 * ·)))
        ((dedupList (baseVars (tab a) (width a))).map (2 * ·) ++ splitAuxVars (cnf a)) from rfl,
      QBF.blocks_appendLast true true hbs_ne (by rw [hlen_map]; exact not_iterate_odd n)]
    simp only [↓reduceIte]
    refine (eval_blocks_map h2inj true _ _ (baseFormula (tab a) (width a)) (fun σ => ?_)
      (fun _ => false)).trans (by rfl)
    rw [QBF.exs_append, eval_exs_map h2inj _ _ (baseMatrix (tab a) (width a))
      (fun τ => by
        rw [eval_exs_splitAuxVars (cnf a) τ]
        exact eval_tabCNF (tab a) (width a) (τ ∘ (2 * ·))) σ]
    exact eval_exs_congr_set (fun x => mem_dedupList_iff) (baseMatrix (tab a) (width a)) _
  change a ∈ A ↔ (QBF.blocks true (blocks a) (QBF.ofCNF (toThreeSAT (cnf a)))).eval
    (fun _ => false) = true
  rw [heval_f, hAV a]
  refine (eval_certBlocks (width a) (2 * p.eval (enc a).length) i hmul true _ fun σ => ?_).symm
  let z := block σ (width a) 0 0 ++ block σ (width a) 1 0
  have hz : z.length = 2 * width a := by simp [z, length_block, two_mul]
  have hrun := (htm (a, z)).runFrom_initCfg
  have hlen : (encPair enc encBits (a, z)).length = 2 * (enc a).length + 2 * width a + 1 := by
    simp only [length_encPair, encBits_apply, hz]; omega
  rw [hlen, encPair_apply, encBits_apply] at hrun
  rw [eval_baseFormula]
  change (∃ τ, CookLevin.certWord τ (2 * width a) = z ∧ (tab a).eval τ = true) ↔ _
  rw [← hz, show tab a = CookLevin.tableau tm (frame (enc a)) z.length (time a) by rw [hz],
    CookLevin.exists_eval_tableau_iff,
    show time a = c * (2 * (enc a).length + 2 * width a + 1 + 1) ^ d from rfl, hrun.2]
  simpa only [encBool_apply, List.cons.injEq, and_true] using and_iff_right hrun.1

/-- `SigmaThreeSAT n` is `Σ_{2n+1}^P`-complete. -/
theorem sigmaThreeSAT_sigmaPComplete (n : ℕ) :
    SigmaPComplete (2 * n + 1) encPrenex3CNF (SigmaThreeSAT n) :=
  ⟨sigmaThreeSAT_mem_SigmaP n, sigmaThreeSAT_sigmaPHard n⟩

/-- Alternating evaluation equation for `Prenex3CNF.eval`. -/
theorem Prenex3CNF.eval_eq_blocks (ψ : Prenex3CNF) :
    ψ.eval = (QBF.blocks true ψ.blocks (QBF.ofCNF ψ.clauses)).eval (fun _ => false) := rfl

/-- Membership characterization of `SigmaThreeSAT n`. -/
theorem mem_sigmaThreeSAT_iff (n : ℕ) (ψ : Prenex3CNF) :
    ψ ∈ SigmaThreeSAT n ↔ ψ.WellFormed (2 * n + 1) ∧ ψ.eval = true := Iff.rfl

end Papers.arxiv_2401_05585
