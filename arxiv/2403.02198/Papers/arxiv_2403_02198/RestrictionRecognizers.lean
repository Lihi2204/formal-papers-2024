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

public import Papers.arxiv_2403_02198.CanonicalAndNP
public import Papers.arxiv_2403_02198.ThreeSatThreePrep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Reusable Formula Normalizer and Polynomial-Time Graph Restriction Recognizers

Formalizes **Theorem 1** (`thm:bankmin`, `tcs_idm.tex:641-739`): for each of the AoN, PP, and FP
variants, `BankruptcyMinimization` is NP-complete even when restricted to instances `(I, k)` where:
- `I.lifetime = 1` (`T = 1`);
- `I` is a DAG with longest directed path length at most 4 (`I.IsDAGWithMaxPathLen 4`);
- every bank has out-degree at most 2 and in-degree at most 3;
- every debt has monetary amount at most 3;
- every bank has initial external assets at most 3.

Also exports reusable helpers `cnf3RegValidBool`, `normalizeCNF3Reg`, and `isDAGWithMaxPathLenBool`
used across subsequent NP-completeness theorems.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable `CNF3Reg` Normalization -/

/-- Decidable polynomial-time validity checker for `CNF3Reg.IsValid`. -/
@[expose] def cnf3RegValidBool (Φ : CNF3Reg) : Bool :=
  !Φ.clauses.isEmpty && decide (1 ≤ Φ.numVars) &&
    (Φ.clauses.all fun c =>
      decide (c.length = 2 ∨ c.length = 3) &&
      ((c.map Prod.fst).all fun v => decide (v < Φ.numVars)) &&
      ((c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))) &&
    ((List.range Φ.numVars).all fun v =>
      decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
        1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v))

private lemma nodup_iff_all_count_eq_one {α : Type*} [DecidableEq α] (L : List α) :
    L.Nodup ↔ ∀ x ∈ L, L.count x = 1 := by
  constructor
  · intro hnd x hx
    exact List.count_eq_one_of_mem hnd hx
  · intro hall
    induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
      · intro ha
        have h1 := hall a List.mem_cons_self
        rw [List.count_cons_self] at h1
        have hpos : 0 < as.count a := List.count_pos_iff.mpr ha
        omega
      · intro x hx
        have h1 := hall x (List.mem_cons_of_mem _ hx)
        by_cases hxa : a = x
        · subst hxa
          rw [List.count_cons_self] at h1
          have hpos : 0 < as.count a := List.count_pos_iff.mpr hx
          omega
        · rw [List.count_cons_of_ne hxa] at h1
          exact h1

theorem cnf3RegValidBool_eq_true_iff (Φ : CNF3Reg) :
    cnf3RegValidBool Φ = true ↔ Φ.IsValid := by
  dsimp only [cnf3RegValidBool, CNF3Reg.IsValid_eq]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hne, hn1⟩, hcl⟩, hvar⟩
    refine ⟨hne, hn1, fun c hc => ?_, hvar⟩
    obtain ⟨⟨hlen, hlt⟩, hcnt⟩ := hcl c hc
    refine ⟨hlen, (nodup_iff_all_count_eq_one _).mpr ?_, fun l hl => hlt l.1 ⟨l, hl, rfl⟩⟩
    intro v hv
    exact hcnt v (List.mem_map.mp hv)
  · rintro ⟨hne, hn1, hcl, hvar⟩
    refine ⟨⟨⟨hne, hn1⟩, fun c hc => ?_⟩, hvar⟩
    obtain ⟨hlen, hnd, hlt⟩ := hcl c hc
    refine ⟨⟨hlen, fun v ⟨l, hl, hlv⟩ => hlv ▸ hlt l hl⟩, fun v ⟨l, hl, hlv⟩ => ?_⟩
    exact (nodup_iff_all_count_eq_one _).mp hnd v (hlv ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)

private lemma list_count_eq_filter_len {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    L.count x = (L.filter fun y => y == x).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = x
    · subst h; simp [ih]
    · simp [h, ih]

theorem computableInPolyTime_cnf3RegValidBool :
    ComputableInPolyTime cnf3RegValidBool encCNF3Reg encBool := by
  unfold cnf3RegValidBool
  have hclauses : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses) encCNF3Reg encCNF :=
    encCNF3Reg_clauses_polyTime (by fun_prop)
  have hnumVarsU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary :=
    encCNF3Reg_numVars_polyTime (by fun_prop)
  have hnumVarsB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
    unary_to_binary.comp hnumVarsU
  have h1 : ComputableInPolyTime (fun Φ : CNF3Reg => !Φ.clauses.isEmpty) encCNF3Reg encBool := by
    have he : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.isEmpty) encCNF3Reg encBool := by
      fun_prop
    exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp he
  have h2 : ComputableInPolyTime (fun Φ : CNF3Reg => decide (1 ≤ Φ.numVars))
      encCNF3Reg encBool := by
    fun_prop
  have h3 : ComputableInPolyTime
      (fun Φ : CNF3Reg => Φ.clauses.all fun c =>
        decide (c.length = 2 ∨ c.length = 3) &&
        ((c.map Prod.fst).all fun v => decide (v < Φ.numVars)) &&
        ((c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)))
      encCNF3Reg encBool := by
    refine ComputableInPolyTime.allWithInput hclauses ?_
    have hlen : ComputableInPolyTime
        (fun p : CNF3Reg × Clause ℕ => decide (p.2.length = 2 ∨ p.2.length = 3))
        (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by fun_prop
    have hvars : ComputableInPolyTime
        (fun p : CNF3Reg × Clause ℕ => p.2.map Prod.fst)
        (encPair encCNF3Reg (encList (encPair encNat encBool))) (encList encNat) := by fun_prop
    have hlt : ComputableInPolyTime
        (fun p : CNF3Reg × Clause ℕ => (p.2.map Prod.fst).all fun v => decide (v < p.1.numVars))
        (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by
      refine ComputableInPolyTime.allWithInput hvars ?_
      have hnv : ComputableInPolyTime
          (fun q : (CNF3Reg × Clause ℕ) × ℕ => q.1.1.numVars)
          (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encNat :=
        hnumVarsB.comp ((fst _ _).comp (fst _ _))
      have hv : ComputableInPolyTime (fun q : (CNF3Reg × Clause ℕ) × ℕ => q.2)
          (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encNat := snd _ _
      exact (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 < r.2))
        (encPair encNat encNat) encBool by fun_prop).comp (hv.prod hnv)
    have hnod : ComputableInPolyTime
        (fun p : CNF3Reg × Clause ℕ =>
          (p.2.map Prod.fst).all fun v => decide ((p.2.map Prod.fst).count v = 1))
        (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by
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
          fun_prop
        rw [show (fun q : (CNF3Reg × Clause ℕ) × ℕ => (q.1.2.map Prod.fst).count q.2) =
            (fun q => ((q.1.2.map Prod.fst).filter fun y => y == q.2).length) from
          funext fun q => list_count_eq_filter_len (q.1.2.map Prod.fst) q.2]
        exact (ComputableInPolyTime.length_list encNat).comp hflt
      have h1U : ComputableInPolyTime (fun _ : (CNF3Reg × Clause ℕ) × ℕ => (1 : ℕ))
          (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encUnary :=
        const 1
      exact (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
        (encPair encUnary encUnary) encBool by fun_prop).comp (hcnt.prod h1U)
    have hand : ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact (((hlen.prod hlt).trans hand).prod hnod).trans hand
  have h4 : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.numVars).all fun v =>
        decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
          1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v))
      encCNF3Reg encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hpos : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => CNF3Reg.posCount p.1.clauses p.2)
        (encPair encCNF3Reg encUnary) encUnary := by
      dsimp only [CNF3Reg.posCount_eq]
      have hf : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, true))
          (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
        have hl : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
            (encPair encNat encBool) := snd _ _
        have hvB : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
          unary_to_binary.comp ((snd _ _).comp (fst _ _))
        have hr : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, true))
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
            (encPair encNat encBool) := hvB.prod (const true)
        exact (show ComputableInPolyTime (fun r : Literal ℕ × Literal ℕ => r.1 == r.2)
          (encPair (encPair encNat encBool) (encPair encNat encBool)) encBool by fun_prop).comp
          (hl.prod hr)
      exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
    have hneg : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => CNF3Reg.negCount p.1.clauses p.2)
        (encPair encCNF3Reg encUnary) encUnary := by
      dsimp only [CNF3Reg.negCount_eq]
      have hf : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, false))
          (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
        have hl : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
            (encPair encNat encBool) := snd _ _
        have hvB : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
          unary_to_binary.comp ((snd _ _).comp (fst _ _))
        have hr : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, false))
            (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
            (encPair encNat encBool) := hvB.prod (const false)
        exact (show ComputableInPolyTime (fun r : Literal ℕ × Literal ℕ => r.1 == r.2)
          (encPair (encPair encNat encBool) (encPair encNat encBool)) encBool by fun_prop).comp
          (hl.prod hr)
      exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
    exact (show ComputableInPolyTime
        (fun r : ℕ × ℕ => decide (r.1 + r.2 = 3 ∧ 1 ≤ r.1 ∧ 1 ≤ r.2))
        (encPair encUnary encUnary) encBool by fun_prop).comp (hpos.prod hneg)
  have hand : ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact ((((h1.prod h2).trans hand).prod h3).trans hand).prod h4 |>.trans hand

/-- Normalize any `CNF3Reg` instance into a valid `CNF3Reg` preserving membership in
`ThreeSatThreeReg` (invalid inputs map to `CNF3Reg.unsatWitness`). -/
@[expose] def normalizeCNF3Reg (Φ : CNF3Reg) : CNF3Reg :=
  if cnf3RegValidBool Φ then Φ else CNF3Reg.unsatWitness

theorem normalizeCNF3Reg_isValid (Φ : CNF3Reg) : (normalizeCNF3Reg Φ).IsValid := by
  unfold normalizeCNF3Reg
  split_ifs with h
  · exact (cnf3RegValidBool_eq_true_iff Φ).mp h
  · exact CNF3Reg.unsatWitness_isValid

theorem normalizeCNF3Reg_mem_iff (Φ : CNF3Reg) :
    normalizeCNF3Reg Φ ∈ ThreeSatThreeReg ↔ Φ ∈ ThreeSatThreeReg := by
  unfold normalizeCNF3Reg
  split_ifs with h
  · rfl
  · constructor
    · intro hsat
      exact (CNF3Reg.unsatWitness_not_satisfiable hsat.2).elim
    · intro hmem
      exact (h ((cnf3RegValidBool_eq_true_iff Φ).mpr hmem.1)).elim

theorem computableInPolyTime_normalizeCNF3Reg :
    ComputableInPolyTime normalizeCNF3Reg encCNF3Reg encCNF3Reg :=
  ComputableInPolyTime.ite computableInPolyTime_cnf3RegValidBool
    (by fun_prop) (const CNF3Reg.unsatWitness)

/-! ### Polynomial-Time Recognizer for Bounded-Path DAGs and Theorem 1 Restrictions -/

/-- One backward-reachability step on `I`: `dagStep I active` marks node `u < I.initAssets.length`
as `true` iff there is a debt edge `u → w` with `active.getD w false = true`. -/
@[expose] def dagStep (I : IDMInstance) (active : List Bool) : List Bool :=
  (List.range I.initAssets.length).map fun u =>
    I.debts.any fun d => decide (d.debtor =
      u) && active.getD (min d.creditor I.initAssets.length) false

/-- `k`-fold backward-reachability vector starting from all `true` on `I.initAssets.length` nodes.
Entry `v` is `true` iff `I` has a directed walk of length `k` starting at `v`. -/
@[expose] def dagReachVec (I : IDMInstance) : ℕ → List Bool
  | 0 => List.replicate I.initAssets.length true
  | k + 1 => dagStep I (dagReachVec I k)

theorem dagStep_eq (I : IDMInstance) (active : List Bool) :
    dagStep I active =
      (List.range I.initAssets.length).map fun u =>
        I.debts.any fun d =>
          decide (d.debtor = u) && active.getD (min d.creditor I.initAssets.length) false := rfl

theorem dagReachVec_zero (I : IDMInstance) :
    dagReachVec I 0 = List.replicate I.initAssets.length true := rfl

theorem dagReachVec_succ (I : IDMInstance) (k : ℕ) :
    dagReachVec I (k + 1) = dagStep I (dagReachVec I k) := rfl

/-- Polynomial-time check for `I.IsDAGWithMaxPathLen L` (for fixed `L : ℕ` on well-formed `I`). -/
@[expose] def isDAGWithMaxPathLenBool (L : ℕ) (I : IDMInstance) : Bool :=
  (dagReachVec I (L + 1)).all fun b => !b

private lemma dagReachVec_length (I : IDMInstance) (k : ℕ) :
    (dagReachVec I k).length = I.initAssets.length := by
  cases k <;> simp [dagReachVec, dagStep]

private lemma dagReachVec_getD_succ {I : IDMInstance} (hI : I.IsWellFormed) (k u : ℕ) :
    (dagReachVec I (k + 1)).getD u false = true ↔
      u < I.numNodes ∧ ∃ d ∈ I.debts, d.debtor = u ∧
        (dagReachVec I k).getD d.creditor false = true := by
  have hlen : I.initAssets.length = I.numNodes := hI.1
  change (dagStep I (dagReachVec I k)).getD u false = true ↔ _
  unfold dagStep
  by_cases hu : u < I.numNodes
  · rw [List.getD_eq_getElem _ _ (by simp [hlen, hu])]
    simp only [List.getElem_map, List.getElem_range, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hu, true_and]
    constructor
    · rintro ⟨d, hd, hdeb, hact⟩
      have hcred : d.creditor < I.numNodes := (hI.2 d hd).2.1
      rw [hlen, Nat.min_eq_left hcred.le] at hact
      exact ⟨d, hd, hdeb, hact⟩
    · rintro ⟨d, hd, hdeb, hact⟩
      have hcred : d.creditor < I.numNodes := (hI.2 d hd).2.1
      exact ⟨d, hd, hdeb, by rwa [hlen, Nat.min_eq_left hcred.le]⟩
  · rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
    simp [hu]

theorem isDAGWithMaxPathLenBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) (L : ℕ) :
    isDAGWithMaxPathLenBool L I = true ↔ I.IsDAGWithMaxPathLen L := by
  have hlen : I.initAssets.length = I.numNodes := hI.1
  unfold isDAGWithMaxPathLenBool
  have hall_iff :
      ((dagReachVec I (L + 1)).all fun b => !b) = true ↔
        ∀ v, (dagReachVec I (L + 1)).getD v false = false := by
    rw [List.all_eq_true]
    constructor
    · intro h v
      by_cases hv : v < (dagReachVec I (L + 1)).length
      · rw [List.getD_eq_getElem _ _ hv]
        have hb := h _ (List.getElem_mem hv)
        simpa using hb
      · exact List.getD_eq_default _ _ (by omega)
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hget := h i
      rw [List.getD_eq_getElem _ _ hi] at hget
      simp [hget]
  rw [hall_iff]
  constructor
  · intro hall
    -- Define `walkLen v` as the maximum `k ≤ L` with `(dagReachVec I k).getD v false = true`.
    let hasWalk (v k : ℕ) : Bool := (dagReachVec I k).getD v false
    let maxWalk (v : ℕ) : ℕ :=
      ((List.range (L + 1)).filter fun k => hasWalk v k).foldl max 0
    have hfold_le : ∀ (xs : List ℕ) (acc b : ℕ), acc ≤ b → (∀ x ∈ xs, x ≤ b) →
        xs.foldl max acc ≤ b := by
      intro xs
      induction xs with
      | nil => intro acc b h _; exact h
      | cons a as ih =>
        intro acc b hacc hall'
        exact ih (max acc a) b (max_le hacc (hall' a List.mem_cons_self))
          (fun x hx => hall' x (List.mem_cons_of_mem _ hx))
    have hfold_ge : ∀ (xs : List ℕ) (acc x : ℕ), x ∈ xs → x ≤ xs.foldl max acc := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
        intro acc x hx
        simp only [List.foldl_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · suffices ∀ (ys : List ℕ) (m : ℕ), m ≤ ys.foldl max m by
            exact (le_max_right acc x).trans (this as (max acc x))
          intro ys
          induction ys with
          | nil => intro m; exact le_rfl
          | cons y ys ihy =>
            intro m; exact (le_max_left m y).trans (ihy (max m y))
        · exact ih (max acc a) x hx'
    have hfold_mem : ∀ (xs : List ℕ) (acc : ℕ), xs ≠ [] →
        (xs.foldl max acc = acc ∨ xs.foldl max acc ∈ xs) := by
      intro xs
      induction xs with
      | nil => intro _ h; exact (h rfl).elim
      | cons a as ih =>
        intro acc _
        cases as with
        | nil =>
          simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
          rcases max_choice acc a with h | h <;> simp [h]
        | cons b bs =>
          rcases ih (max acc a) (by simp) with h | h
          · simp only [List.foldl_cons] at h ⊢
            rcases max_choice acc a with hm | hm
            · left; rw [h, hm]
            · right; rw [h, hm]; exact List.mem_cons_self
          · right; exact List.mem_cons_of_mem _ h
    have hmax_le : ∀ v, maxWalk v ≤ L := fun v =>
      hfold_le _ 0 L (Nat.zero_le _) fun x hx => by
        have hx' := List.mem_range.mp (List.mem_filter.mp hx).1; omega
    have hmax_true : ∀ v < I.numNodes, hasWalk v (maxWalk v) = true := by
      intro v hv
      have h0 : 0 ∈ (List.range (L + 1)).filter fun k => hasWalk v k := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
        simp [hasWalk, dagReachVec, hlen, hv]
      have hne : ((List.range (L + 1)).filter fun k => hasWalk v k) ≠ [] :=
        List.ne_nil_of_mem h0
      rcases hfold_mem _ 0 hne with hzero | hmem
      · rw [show maxWalk v = 0 from hzero]
        simp [hasWalk, dagReachVec, hlen, hv]
      · exact (List.mem_filter.mp hmem).2
    refine ⟨fun v => L - maxWalk v, fun v _ => Nat.sub_le L (maxWalk v), fun d hd => ?_⟩
    have hdeb : d.debtor < I.numNodes := (hI.2 d hd).1
    have hcred : d.creditor < I.numNodes := (hI.2 d hd).2.1
    set k := maxWalk d.creditor
    have hk_le : k ≤ L := hmax_le d.creditor
    have hk_true : (dagReachVec I k).getD d.creditor false = true := hmax_true d.creditor hcred
    have hsucc : (dagReachVec I (k + 1)).getD d.debtor false = true :=
      (dagReachVec_getD_succ hI k d.debtor).mpr ⟨hdeb, d, hd, rfl, hk_true⟩
    have hk_lt : k < L := by
      by_contra hge
      have hkeq : k = L := by omega
      rw [hkeq, hall d.debtor] at hsucc
      cases hsucc
    have hk1_mem : k + 1 ∈ (List.range (L + 1)).filter fun j => hasWalk d.debtor j :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hsucc⟩
    have hge_deb : k + 1 ≤ maxWalk d.debtor := hfold_ge _ 0 (k + 1) hk1_mem
    have hle_deb : maxWalk d.debtor ≤ L := hmax_le d.debtor
    dsimp only; omega
  · rintro ⟨rank, hrank_le, hrank_lt⟩
    have hind : ∀ k v, (dagReachVec I k).getD v false = true → v < I.numNodes ∧ rank v + k ≤ L := by
      intro k
      induction k with
      | zero =>
        intro v hv
        unfold dagReachVec at hv
        by_cases hvn : v < I.numNodes
        · exact ⟨hvn, by simpa using hrank_le v hvn⟩
        · rw [List.getD_eq_default _ _ (by simp [hlen]; omega)] at hv
          cases hv
      | succ k ih =>
        intro v hv
        obtain ⟨hvn, d, hd, hdeb, hcred⟩ := (dagReachVec_getD_succ hI k v).mp hv
        obtain ⟨_, hrc⟩ := ih d.creditor hcred
        have hlt := hrank_lt d hd
        rw [hdeb] at hlt
        exact ⟨hvn, by omega⟩
    intro v
    cases h : (dagReachVec I (L + 1)).getD v false
    · rfl
    · have := (hind (L + 1) v h).2
      omega

private lemma computableInPolyTime_dagStep :
    ComputableInPolyTime (fun p : IDMInstance × List Bool => dagStep p.1 p.2)
      (encPair encIDM (encList encBool)) (encList encBool) := by
  unfold dagStep
  let encIn := encPair encIDM (encList encBool)
  have hI : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1) encIn encIDM :=
    fst encIDM (encList encBool)
  have hA : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.2) encIn (encList encBool) :=
    snd encIDM (encList encBool)
  have hassets : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1.initAssets)
      encIn (encList encNat) := encIDM_initAssets_polyTime hI
  have hnU : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1.initAssets.length)
      encIn encUnary := (ComputableInPolyTime.length_list encNat).comp hassets
  have hrange : ComputableInPolyTime
      (fun p : IDMInstance × List Bool => List.range p.1.initAssets.length)
      encIn (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
  refine ComputableInPolyTime.mapWithInput hrange ?_
  let encU := encPair encIn encUnary
  have hdebts : ComputableInPolyTime (fun q : (IDMInstance × List Bool) × ℕ => q.1.1.debts)
      encU (encList encDebt) := encIDM_debts_polyTime (hI.comp (fst encIn encUnary))
  refine ComputableInPolyTime.anyWithInput hdebts ?_
  let encD := encPair encU encDebt
  have hd : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.2)
      encD encDebt := snd encU encDebt
  have hdeb : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.2.debtor)
      encD encNat := encDebt_debtor_polyTime hd
  have hcred : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.2.creditor)
      encD encNat := encDebt_creditor_polyTime hd
  have huB : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.2)
      encD encNat := unary_to_binary.comp ((snd encIn encUnary).comp (fst encU encDebt))
  have heq : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => decide (r.2.debtor = r.1.2))
      encD encBool :=
    (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hdeb.prod huB)
  have hnU' : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.1.initAssets.length)
      encD encUnary := hnU.comp ((fst encIn encUnary).comp (fst encU encDebt))
  have hnB' : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.1.initAssets.length)
      encD encNat := unary_to_binary.comp hnU'
  have hleB : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        decide (r.2.creditor ≤ r.1.1.1.initAssets.length))
      encD encBool :=
    (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hcred.prod hnB')
  have hminB : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        min r.2.creditor r.1.1.1.initAssets.length)
      encD encNat := by
    have hite := ComputableInPolyTime.ite hleB hcred hnB'
    rwa [show (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
          if decide (r.2.creditor ≤ r.1.1.1.initAssets.length) = true then r.2.creditor
          else r.1.1.1.initAssets.length) =
        (fun r => min r.2.creditor r.1.1.1.initAssets.length) from
      funext fun r => by simp [Nat.min_def]] at hite
  have hminU : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        min r.2.creditor r.1.1.1.initAssets.length)
      encD encUnary := binary_to_unary_bounded hminB hnU' (fun _ => Nat.min_le_right _ _)
  have hact : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.2)
      encD (encList encBool) := hA.comp ((fst encIn encUnary).comp (fst encU encDebt))
  have hget : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        r.1.1.2.getD (min r.2.creditor r.1.1.1.initAssets.length) false)
      encD encBool :=
    (hact.prod hminU).trans (ComputableInPolyTime.listGetD false)
  exact (heq.prod hget).trans (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
    (encPair encBool encBool) encBool by fun_prop)

theorem computableInPolyTime_isDAGWithMaxPathLenBool (L : ℕ) :
    ComputableInPolyTime (isDAGWithMaxPathLenBool L) encIDM encBool := by
  have hvec : ∀ k, ComputableInPolyTime (fun I : IDMInstance => dagReachVec I k)
      encIDM (encList encBool) := by
    intro k
    induction k with
    | zero =>
      unfold dagReachVec
      have hnU : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length)
          encIDM encUnary :=
        (ComputableInPolyTime.length_list encNat).comp (encIDM_initAssets_polyTime (by fun_prop))
      have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n true)
          encUnary (encList encBool) := by
        have hmap : ComputableInPolyTime (fun n : ℕ => (List.range n).map fun _ => true)
            encUnary (encList encBool) :=
          ComputableInPolyTime.mapWithInput (by fun_prop) (const true)
        rwa [show (fun n : ℕ => (List.range n).map fun _ => true) =
            (fun n => List.replicate n true) from funext fun n => by simp] at hmap
      exact hrep.comp hnU
    | succ k ih =>
      have hid : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM := by fun_prop
      exact (hid.prod ih).trans
        computableInPolyTime_dagStep
  unfold isDAGWithMaxPathLenBool
  refine ComputableInPolyTime.allWithInput (hvec (L + 1)) ?_
  exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
    (snd encIDM encBool)

/-- Exact structural restriction from Theorem 1 (`thm:bankmin`, `tcs_idm.tex:643`). -/
@[expose] def BankruptcyMinDAGRestriction (I : IDMInstance) : Prop :=
  I.lifetime = 1 ∧
  I.IsDAGWithMaxPathLen 4 ∧
  ¬ I.IsDAGWithMaxPathLen 3 ∧
  (∀ v < I.numNodes, I.outDegree v ≤ 2) ∧
  (∀ v < I.numNodes, I.inDegree v ≤ 3) ∧
  (∀ d ∈ I.debts, d.amount ≤ 3) ∧
  (∀ a ∈ I.initAssets, a ≤ 3)

/-- Polynomial-time Boolean recognizer for `BankruptcyMinDAGRestriction` (on well-formed `I`). -/
@[expose] def bankruptcyMinDAGRestrictionBool (I : IDMInstance) : Bool :=
  !I.debts.isEmpty &&
  (I.debts.all fun d => decide (d.deadline = 1) && decide (d.amount ≤ 3)) &&
  (I.initAssets.all fun a => decide (a ≤ 3)) &&
  isDAGWithMaxPathLenBool 4 I &&
  !isDAGWithMaxPathLenBool 3 I &&
  ((List.range I.initAssets.length).all fun v =>
    decide (I.outDegree v ≤ 2) && decide (I.inDegree v ≤ 3))

theorem lifetime_eq_one_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    I.lifetime = 1 ↔ I.debts ≠ [] ∧ ∀ d ∈ I.debts, d.deadline = 1 := by
  constructor
  · intro hlife
    have hne : I.debts ≠ [] := by
      intro hempty
      simp [IDMInstance.lifetime_eq, hempty] at hlife
    refine ⟨hne, fun d hd => ?_⟩
    have hge : 1 ≤ d.deadline := by
      have h1 := (hI.2 d hd).2.2.2.1
      have h2 := (hI.2 d hd).2.2.2.2
      omega
    have hle : d.deadline ≤ 1 := hlife ▸ I.le_lifetime_of_mem hd
    omega
  · rintro ⟨hne, hall⟩
    have hle : I.lifetime ≤ 1 := by
      dsimp only [IDMInstance.lifetime_eq]
      suffices ∀ (ds : List Debt) (acc : ℕ), acc ≤ 1 → (∀ d ∈ ds, d.deadline = 1) →
          ds.foldl (fun acc d => max acc d.deadline) acc ≤ 1 from
        this I.debts 0 (by omega) hall
      intro ds
      induction ds with
      | nil => intro acc h _; exact h
      | cons d ds ih =>
        intro acc hacc hd
        have hd1 := hd d List.mem_cons_self
        exact ih (max acc d.deadline) (by omega) fun x hx => hd x (List.mem_cons_of_mem _ hx)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil I.debts hne
    have hge : 1 ≤ I.lifetime := by
      have := I.le_lifetime_of_mem hd
      have := hall d hd
      omega
    omega

theorem bankruptcyMinDAGRestrictionBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    bankruptcyMinDAGRestrictionBool I = true ↔ BankruptcyMinDAGRestriction I := by
  unfold bankruptcyMinDAGRestrictionBool BankruptcyMinDAGRestriction
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, hI.1,
    isDAGWithMaxPathLenBool_eq_true_iff hI 4,
    ← Bool.not_eq_true (isDAGWithMaxPathLenBool 3 I),
    isDAGWithMaxPathLenBool_eq_true_iff hI 3, lifetime_eq_one_iff hI]
  constructor
  · rintro ⟨⟨⟨⟨⟨hne, hda⟩, ha⟩, hdag⟩, hdag3⟩, hdeg⟩
    exact ⟨⟨hne, fun d hd => (hda d hd).1⟩, hdag, hdag3, fun v hv => (hdeg v hv).1,
      fun v hv => (hdeg v hv).2, fun d hd => (hda d hd).2, ha⟩
  · rintro ⟨⟨hne, hdl⟩, hdag, hdag3, hout, hin, hamt, ha⟩
    exact ⟨⟨⟨⟨⟨hne, fun d hd => ⟨hdl d hd, hamt d hd⟩⟩, ha⟩, hdag⟩, hdag3⟩,
      fun v hv => ⟨hout v hv, hin v hv⟩⟩

theorem computableInPolyTime_bankruptcyMinDAGRestrictionBool :
    ComputableInPolyTime bankruptcyMinDAGRestrictionBool encIDM encBool := by
  unfold bankruptcyMinDAGRestrictionBool
  have hdebts : ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDM (encList encDebt) :=
    encIDM_debts_polyTime (by fun_prop)
  have hassets : ComputableInPolyTime (fun I : IDMInstance => I.initAssets) encIDM (encList encNat)
    :=
    encIDM_initAssets_polyTime (by fun_prop)
  have h1 : ComputableInPolyTime (fun I : IDMInstance => !I.debts.isEmpty) encIDM encBool := by
    have he : ComputableInPolyTime (fun I : IDMInstance => I.debts.isEmpty) encIDM encBool :=
      (show ComputableInPolyTime (fun l : List Debt => l.isEmpty) (encList encDebt) encBool by
        fun_prop).comp hdebts
    exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp he
  have h2 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.deadline = 1) && decide (d.amount ≤ 3))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hdebts ?_
    have hd : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2)
        (encPair encIDM encDebt) encDebt := snd encIDM encDebt
    have hdl : ComputableInPolyTime (fun p : IDMInstance × Debt => decide (p.2.deadline = 1))
        (encPair encIDM encDebt) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n = 1)) encNat encBool by fun_prop).comp
        (encDebt_deadline_polyTime hd)
    have ham : ComputableInPolyTime (fun p : IDMInstance × Debt => decide (p.2.amount ≤ 3))
        (encPair encIDM encDebt) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encNat encBool by fun_prop).comp
        (encDebt_amount_polyTime hd)
    exact (hdl.prod ham).trans (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool by fun_prop)
  have h3 : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.all fun a => decide (a ≤ 3))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hassets ?_
    exact (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encNat encBool by fun_prop).comp
      (snd encIDM encNat)
  have h4 := computableInPolyTime_isDAGWithMaxPathLenBool 4
  have h4b : ComputableInPolyTime (fun I : IDMInstance => !isDAGWithMaxPathLenBool 3 I)
      encIDM encBool :=
    (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
      (computableInPolyTime_isDAGWithMaxPathLenBool 3)
  have h5 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun v =>
        decide (I.outDegree v ≤ 2) && decide (I.inDegree v ≤ 3))
      encIDM encBool := by
    have hr : ComputableInPolyTime (fun I : IDMInstance => List.range I.initAssets.length)
        encIDM (encList encUnary) :=
      (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp
        ((ComputableInPolyTime.length_list encNat).comp hassets)
    refine ComputableInPolyTime.allWithInput hr ?_
    have hout : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.outDegree p.2)
        (encPair encIDM encUnary) encUnary := by
      dsimp only [IDMInstance.outDegree_eq]
      have hflt : ComputableInPolyTime
          (fun p : IDMInstance × ℕ => p.1.debts.filter fun d => decide (d.debtor = p.2))
          (encPair encIDM encUnary) (encList encDebt) := by
        refine ComputableInPolyTime.filterWithInput (hdebts.comp (fst encIDM encUnary)) ?_
        have hdb : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × Debt => q.2.debtor)
            (encPair (encPair encIDM encUnary) encDebt) encNat :=
          encDebt_debtor_polyTime (snd _ _)
        have hvB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × Debt => q.1.2)
            (encPair (encPair encIDM encUnary) encDebt) encNat :=
          unary_to_binary.comp ((snd encIDM encUnary).comp (fst _ _))
        exact (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
          (encPair encNat encNat) encBool by fun_prop).comp (hdb.prod hvB)
      exact (ComputableInPolyTime.length_list encDebt).comp hflt
    have hin : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.inDegree p.2)
        (encPair encIDM encUnary) encUnary := by
      dsimp only [IDMInstance.inDegree_eq]
      have hflt : ComputableInPolyTime
          (fun p : IDMInstance × ℕ => p.1.debts.filter fun d => decide (d.creditor = p.2))
          (encPair encIDM encUnary) (encList encDebt) := by
        refine ComputableInPolyTime.filterWithInput (hdebts.comp (fst encIDM encUnary)) ?_
        have hcr : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × Debt => q.2.creditor)
            (encPair (encPair encIDM encUnary) encDebt) encNat :=
          encDebt_creditor_polyTime (snd _ _)
        have hvB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × Debt => q.1.2)
            (encPair (encPair encIDM encUnary) encDebt) encNat :=
          unary_to_binary.comp ((snd encIDM encUnary).comp (fst _ _))
        exact (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
          (encPair encNat encNat) encBool by fun_prop).comp (hcr.prod hvB)
      exact (ComputableInPolyTime.length_list encDebt).comp hflt
    have ho2 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.1.outDegree p.2 ≤ 2))
        (encPair encIDM encUnary) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤
        2)) encUnary encBool by fun_prop).comp hout
    have hi3 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.1.inDegree p.2 ≤ 3))
        (encPair encIDM encUnary) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤
        3)) encUnary encBool by fun_prop).comp hin
    exact (ho2.prod hi3).trans (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool by fun_prop)
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact (((((((h1.prod h2).trans hand).prod h3).trans hand).prod h4).trans hand).prod h4b
    |>.trans hand).prod h5 |>.trans hand

/-! ### Theorem 1 Reduction: `ThreeSatThreeReg` → Restricted `BankruptcyMinimization` -/

end Papers.arxiv_2403_02198
